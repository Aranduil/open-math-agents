import OMAStatements.S_mo_511475
-- Earlier partial proof by: gemini-4-neon-xhigh

open scoped TensorProduct
open OMA.S_mo_511475

namespace OMA.S_mo_511475_Proof

universe u

/-! ### Section 1: Reduced norm basic properties and splitting independence -/

section ReducedNormBasic

variable {K : Type*} [Field K]

/-- Column matrix with `x` in column `0` and zeros elsewhere. -/
private def colZero {n : ℕ} [NeZero n] (x : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j = 0 then x i else 0

private lemma mul_colZero {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    M * colZero x = colZero (M.mulVec x) := by
  ext i j
  simp only [Matrix.mul_apply, colZero, Matrix.of_apply, Matrix.mulVec, dotProduct]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

private lemma single_mul_colZero {n : ℕ} [NeZero n] (k : Fin n) (c : K) (x : Fin n → K) :
    Matrix.single (0 : Fin n) k c * colZero x = Matrix.single (0 : Fin n) 0 (c * x k) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single, colZero, Matrix.of_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; simp
  · subst hi; simp [hj, Ne.symm hj]
  · subst hj; simp [Ne.symm hi]
  · simp [hj, Ne.symm hi, Ne.symm hj]

/-- Every `K`-algebra automorphism of `Matrix (Fin n) (Fin n) K` preserves determinants. -/
theorem algEquiv_matrix_det {n : ℕ} (hn : 0 < n)
    (f : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K)
    (M : Matrix (Fin n) (Fin n) K) :
    (f M).det = M.det := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let e0 : Matrix (Fin n) (Fin n) K := Matrix.single (0 : Fin n) 0 (1 : K)
  have he0 : e0 ≠ 0 := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [e0] at h00
  have hfe0 : f e0 ≠ 0 := by
    intro h
    exact he0 (f.injective (by simpa using h))
  have hv0 : ∃ v0 : Fin n → K, (f e0).mulVec v0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hfe0
    ext i j
    have hj := congr_fun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using hj
  obtain ⟨v0, hv0⟩ := hv0
  let T : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x => (f (colZero x)).mulVec v0
      map_add' := fun x y => by
        have hcol : colZero (x + y) = colZero x + colZero y := by
          ext i j; by_cases hj : j = 0 <;> simp [colZero, hj]
        rw [hcol, map_add, Matrix.add_mulVec]
      map_smul' := fun c x => by
        have hcol : colZero (c • x) = c • colZero x := by
          ext i j; by_cases hj : j = 0 <;> simp [colZero, hj]
        rw [hcol, map_smul, RingHom.id_apply, Matrix.smul_mulVec] }
  have hT_comm : ∀ A : Matrix (Fin n) (Fin n) K, ∀ x : Fin n → K,
      T (A.mulVec x) = (f A).mulVec (T x) := by
    intro A x
    change (f (colZero (A.mulVec x))).mulVec v0 = (f A).mulVec ((f (colZero x)).mulVec v0)
    rw [← mul_colZero, map_mul, ← Matrix.mulVec_mulVec]
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hk : ∃ k : Fin n, x k ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (funext h)
    obtain ⟨k, hk⟩ := hk
    let R : Matrix (Fin n) (Fin n) K := Matrix.single (0 : Fin n) k (x k)⁻¹
    have hRe : R * colZero x = e0 := by
      rw [single_mul_colZero, inv_mul_cancel₀ hk]
    have h0 : (f e0).mulVec v0 = 0 := by
      rw [← hRe, map_mul, ← Matrix.mulVec_mulVec]
      change (f R).mulVec (T x) = 0
      rw [hx, Matrix.mulVec_zero]
    exact hv0 h0
  let Teq : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofBijective T ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  let P : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Teq.toLinearMap
  let Pinv : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Teq.symm.toLinearMap
  have hPP : P * Pinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hc : Teq.toLinearMap.comp Teq.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hc, LinearMap.toMatrix'_id]
  have hPM : P * M = f M * P := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    have hP : ∀ y, P.mulVec y = T y := fun y => by
      change (Matrix.toLin' (LinearMap.toMatrix' Teq.toLinearMap)) y = T y
      rw [Matrix.toLin'_toMatrix']
      rfl
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply]
    rw [hP, hP, hT_comm]
  have hfM : f M = P * M * Pinv := by
    rw [hPM, Matrix.mul_assoc, hPP, Matrix.mul_one]
  have hdetP : P.det * Pinv.det = 1 := by
    rw [← Matrix.det_mul, hPP, Matrix.det_one]
  rw [hfM, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetP, one_mul]

/-- The reduced norm of a unit is multiplicative. -/
theorem reducedNormInClosure_mul {F A : Type u} [Field F] [Ring A] [Algebra F A]
    {n : ℕ} (splitting : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F)) (a b : Aˣ) :
    reducedNormInClosure F A splitting (a * b) =
      reducedNormInClosure F A splitting a * reducedNormInClosure F A splitting b := by
  unfold reducedNormInClosure
  rw [Units.val_mul, map_mul, map_mul, Matrix.det_mul]

/-- The reduced norm of `1` is `1`. -/
theorem reducedNormInClosure_one {F A : Type u} [Field F] [Ring A] [Algebra F A]
    {n : ℕ} (splitting : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F)) :
    reducedNormInClosure F A splitting 1 = 1 := by
  unfold reducedNormInClosure
  rw [Units.val_one, map_one, map_one, Matrix.det_one]

/-- `reducedNormInClosure` is independent of the choice of matrix splitting. -/
theorem reducedNormInClosure_indep {F A : Type u} [Field F] [Ring A] [Algebra F A]
    {n : ℕ} (hn : 0 < n)
    (s₁ s₂ : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F)) (a : Aˣ) :
    reducedNormInClosure F A s₁ a = reducedNormInClosure F A s₂ a := by
  unfold reducedNormInClosure
  have h := algEquiv_matrix_det hn (s₁.symm.trans s₂)
    (s₁ (Algebra.TensorProduct.includeRight (R := F) (A := AlgebraicClosure F) (a : A)))
  simpa using h.symm

/-- Predicate: `b : Fˣ` is a reduced norm from `A` (with respect to `splitting`). -/
def IsReducedNorm {F A : Type u} [Field F] [Ring A] [Algebra F A]
    {n : ℕ} (splitting : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F)) (b : Fˣ) : Prop :=
  ∃ a : Aˣ, reducedNormInClosure F A splitting a = algebraMap F (AlgebraicClosure F) (b : F)

theorem IsReducedNorm.one {F A : Type u} [Field F] [Ring A] [Algebra F A]
    {n : ℕ} (splitting : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F)) :
    IsReducedNorm splitting 1 :=
  ⟨1, by simp [reducedNormInClosure_one]⟩

theorem IsReducedNorm.mul {F A : Type u} [Field F] [Ring A] [Algebra F A]
    {n : ℕ} (splitting : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F)) {b₁ b₂ : Fˣ}
    (h₁ : IsReducedNorm splitting b₁) (h₂ : IsReducedNorm splitting b₂) :
    IsReducedNorm splitting (b₁ * b₂) := by
  obtain ⟨a₁, ha₁⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := h₂
  refine ⟨a₁ * a₂, ?_⟩
  rw [reducedNormInClosure_mul, ha₁, ha₂, Units.val_mul, map_mul]

/-- Determinant of `1 + N` when `N * N = 0` over a field is `1`. -/
theorem det_one_add_sq_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) K) (hN : N * N = 0) :
    (1 + N).det = 1 := by
  classical
  let f : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.toLin' N
  have hf2 : f.comp f = 0 := by
    rw [← Matrix.toLin'_mul, hN, map_zero]
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    rintro y ⟨x, rfl⟩
    have := LinearMap.congr_fun hf2 x
    simpa [LinearMap.mem_ker] using this
  let W : Submodule K (Fin n → K) := LinearMap.ker f
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let bW := Module.Basis.ofVectorSpace K W
  let bU := Module.Basis.ofVectorSpace K U
  let e := Submodule.prodEquivOfIsCompl W U hWU
  let b := (bW.prod bU).map e
  have hdet : (1 + N).det = LinearMap.det (LinearMap.id + f) := by
    rw [← LinearMap.det_toLin', map_add, Matrix.toLin'_one]
  rw [hdet, ← LinearMap.det_toMatrix b]
  let M := LinearMap.toMatrix b b (LinearMap.id + f)
  have hM_left : ∀ i j, M i (Sum.inl j) = if i = Sum.inl j then 1 else 0 := by
    intro i j
    have hfj : f (b (Sum.inl j)) = 0 := by
      have hmem : b (Sum.inl j) ∈ W := by
        simp [b, e]
      exact LinearMap.mem_ker.mp hmem
    have hval : ((LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K)) + f) (b (Sum.inl j)) =
        b (Sum.inl j) := by
      simp [hfj]
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, hval, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = Sum.inl j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hM_rr : ∀ i j, M (Sum.inr i) (Sum.inr j) = if i = j then 1 else 0 := by
    intro i j
    have hmem : f (b (Sum.inr j)) ∈ W := hle ⟨b (Sum.inr j), rfl⟩
    have hcoord : b.repr (f (b (Sum.inr j))) (Sum.inr i) = 0 := by
      have heq : f (b (Sum.inr j)) = e (⟨f (b (Sum.inr j)), hmem⟩, 0) := by
        simp [e]
      rw [heq]
      change ((bW.prod bU).repr (e.symm (e (⟨f (b (Sum.inr j)), hmem⟩, 0)))) (Sum.inr i) = 0
      rw [e.symm_apply_apply]
      simp [Module.Basis.prod_repr_inr]
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, LinearMap.add_apply, LinearMap.id_apply, map_add,
      Finsupp.add_apply, hcoord, add_zero, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hblocks : M = Matrix.fromBlocks 1 (Matrix.toBlocks₁₂ M) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [hM_left (Sum.inl i) j]
      simp [Matrix.fromBlocks, Matrix.one_apply]
    · simp [Matrix.fromBlocks, Matrix.toBlocks₁₂]
    · rw [hM_left (Sum.inr i) j]
      simp [Matrix.fromBlocks]
    · rw [hM_rr i j]
      simp [Matrix.fromBlocks, Matrix.one_apply]
  change M.det = 1
  rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- Transport `IsReducedNorm` across an `F`-algebra equivalence `A ≃ₐ[F] B`. -/
theorem isReducedNorm_of_algEquiv {F A B : Type u} [Field F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] {n : ℕ}
    (e : A ≃ₐ[F] B)
    (sA : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (sB : (AlgebraicClosure F ⊗[F] B) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (hn : 0 < n) {b : Fˣ} :
    IsReducedNorm sB b → IsReducedNorm sA b := by
  rintro ⟨u, hu⟩
  let te : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F] (AlgebraicClosure F ⊗[F] B) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl) e
  let sA' := te.trans sB
  refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
  rw [reducedNormInClosure_indep hn sA sA']
  unfold reducedNormInClosure at hu ⊢
  have hinc : te (Algebra.TensorProduct.includeRight (R := F) (A := AlgebraicClosure F)
      ((Units.map e.symm.toMonoidHom u : Aˣ) : A)) =
      Algebra.TensorProduct.includeRight (R := F) (A := AlgebraicClosure F) (u : B) := by
    change te (1 ⊗ₜ[F] e.symm (u : B)) = 1 ⊗ₜ[F] (u : B)
    simp [te]
  change (sB (te (Algebra.TensorProduct.includeRight (R := F) (A := AlgebraicClosure F)
      ((Units.map e.symm.toMonoidHom u : Aˣ) : A)))).det = _
  rw [hinc]
  exact hu

/-- Base-change equivalence `S ⊗[R] Matrix n n R ≃ₐ[S] Matrix n n S`. -/
noncomputable def tensorMatrixAlgEquiv (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (m : Type*) [Fintype m] [DecidableEq m] :
    (S ⊗[R] Matrix m m R) ≃ₐ[S] Matrix m m S :=
  { (matrixEquivTensor m R S).symm.toRingEquiv with
    commutes' := fun r => by
      change (matrixEquivTensor m R S).symm (r ⊗ₜ 1) = Matrix.scalar m r
      rw [matrixEquivTensor_apply_symm]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij] }

/-- Every unit `b : Fˣ` is a reduced norm of a split matrix algebra `Matrix (Fin m) (Fin m) F`. -/
theorem isReducedNorm_matrix_self {F : Type u} [Field F] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : (AlgebraicClosure F ⊗[F] Matrix (Fin m) (Fin m) F) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (b : Fˣ) :
    IsReducedNorm s b := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let s₀ : (AlgebraicClosure F ⊗[F] Matrix (Fin m) (Fin m) F) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin m) (Fin m) (AlgebraicClosure F) :=
    tensorMatrixAlgEquiv F (AlgebraicClosure F) (Fin m)
  have hmn : m = n := by
    have h1 := LinearEquiv.finrank_eq s.toLinearEquiv
    have h2 := LinearEquiv.finrank_eq s₀.toLinearEquiv
    have h3 : Module.finrank (AlgebraicClosure F) (Matrix (Fin m) (Fin m) (AlgebraicClosure F)) =
        Module.finrank (AlgebraicClosure F) (Matrix (Fin n) (Fin n) (AlgebraicClosure F)) :=
      h2.symm.trans h1
    simp [Module.finrank_matrix, Fintype.card_fin] at h3
    nlinarith
  subst hmn
  let D : Matrix (Fin m) (Fin m) F :=
    Matrix.diagonal (fun i : Fin m => if i = 0 then (b : F) else 1)
  let Dinv : Matrix (Fin m) (Fin m) F :=
    Matrix.diagonal (fun i : Fin m => if i = 0 then ((b⁻¹ : Fˣ) : F) else 1)
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i : Fin m => (if i = 0 then (b : F) else 1) *
        (if i = 0 then ((b⁻¹ : Fˣ) : F) else 1)) = fun _ => 1 := by
      funext i; split_ifs <;> simp
    rw [hfun, Matrix.diagonal_one]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i : Fin m => (if i = 0 then ((b⁻¹ : Fˣ) : F) else 1) *
        (if i = 0 then (b : F) else 1)) = fun _ => 1 := by
      funext i; split_ifs <;> simp
    rw [hfun, Matrix.diagonal_one]
  let u : (Matrix (Fin m) (Fin m) F)ˣ := ⟨D, Dinv, hDD, hDinvD⟩
  refine ⟨u, ?_⟩
  rw [reducedNormInClosure_indep hm s s₀]
  unfold reducedNormInClosure
  have hs0 : s₀ (Algebra.TensorProduct.includeRight (R := F) (A := AlgebraicClosure F)
      (u : Matrix (Fin m) (Fin m) F)) =
      Matrix.diagonal (fun i : Fin m =>
        if i = 0 then algebraMap F (AlgebraicClosure F) (b : F) else 1) := by
    change (matrixEquivTensor (Fin m) F (AlgebraicClosure F)).symm (1 ⊗ₜ D) = _
    rw [matrixEquivTensor_apply_symm, one_smul]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = 0 <;> simp [D, hi]
    · simp [D, Matrix.diagonal, hij]
  rw [hs0, Matrix.det_diagonal]
  rw [Finset.prod_eq_single (0 : Fin m)]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ 0) h

end ReducedNormBasic

/-! ### Section 2: Gaussian elimination over a division ring -/

section DivisionRingGaussian

/-- Single-entry diagonal matrix: `u` at `(i, i)` and `1` elsewhere on the diagonal. -/
def singleDiag {D : Type*} [Ring D] {r : ℕ} (i : Fin r) (u : D) : Matrix (Fin r) (Fin r) D :=
  Matrix.diagonal (fun k => if k = i then u else 1)

/-- Transposition matrix swapping `a` and `b`. -/
def swapMat {D : Type*} [Ring D] {r : ℕ} (a b : Fin r) : Matrix (Fin r) (Fin r) D :=
  Matrix.of (fun i j => if i = Equiv.swap a b j then 1 else 0)

lemma swapMat_mul_self {D : Type*} [Ring D] {r : ℕ} (a b : Fin r) :
    (swapMat a b : Matrix (Fin r) (Fin r) D) * swapMat a b = 1 := by
  ext i j
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap a b i)]
  · simp [Equiv.swap_apply_self]
  · intro k _ hk
    have : i ≠ Equiv.swap a b k := fun h => hk (by rw [h, Equiv.swap_apply_self])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapMat_conj_singleDiag {D : Type*} [Ring D] {r : ℕ} (a b : Fin r) (u : D) :
    swapMat a b * singleDiag a u * swapMat a b = singleDiag b u := by
  ext i j
  simp only [Matrix.mul_apply, swapMat, singleDiag, Matrix.of_apply, Matrix.diagonal_apply]
  have hinner : ∀ k : Fin r, (∑ l : Fin r,
      (if i = Equiv.swap a b l then (1 : D) else 0) * (if l = k then (if l = a then u else 1) else 0)) =
      if i = Equiv.swap a b k then (if k = a then u else 1) else 0 := by
    intro k
    rw [Finset.sum_eq_single k]
    · by_cases h1 : i = Equiv.swap a b k <;> by_cases h2 : k = a <;> simp [h1, h2]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single (Equiv.swap a b i)]
  · simp only [Equiv.swap_apply_self, ↓reduceIte]
    have h1 : Equiv.swap a b i = a ↔ i = b := by
      constructor
      · intro h; have := congr_arg (Equiv.swap a b) h; simpa using this
      · intro h; subst h; simp
    have h2 : Equiv.swap a b i = Equiv.swap a b j ↔ i = j :=
      (Equiv.swap a b).injective.eq_iff
    by_cases hij : i = j <;> by_cases hib : i = b
    · rw [if_pos (h1.mpr hib), if_pos (h2.mpr hij), if_pos hij, if_pos hib, mul_one]
    · rw [if_neg (mt h1.mp hib), if_pos (h2.mpr hij), if_pos hij, if_neg hib, mul_one]
    · rw [if_pos (h1.mpr hib), if_neg (mt h2.mp hij), if_neg hij, mul_zero]
    · rw [if_neg (mt h1.mp hib), if_neg (mt h2.mp hij), if_neg hij, mul_zero]
  · intro k _ hk
    have : i ≠ Equiv.swap a b k := fun h => hk (by rw [h, Equiv.swap_apply_self])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Transvection matrix `1 + single i j c` over a general (possibly noncommutative) ring `D`. -/
def dTransv {D : Type*} [Ring D] {r : ℕ} (i j : Fin r) (c : D) : Matrix (Fin r) (Fin r) D :=
  1 + Matrix.single i j c

lemma single_mul_single_zero {D : Type*} [Ring D] {r : ℕ} {i j : Fin r} (hij : i ≠ j) (c d : D) :
    Matrix.single i j c * Matrix.single i j d = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hjk : j = k
  · subst hjk; simp [hij]
  · simp [hjk]

lemma dTransv_mul_inv {D : Type*} [Ring D] {r : ℕ} {i j : Fin r} (hij : i ≠ j) (c : D) :
    dTransv i j c * dTransv i j (-c) = 1 := by
  unfold dTransv
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, single_mul_single_zero hij, add_zero, add_assoc, ← Matrix.single_add,
    add_neg_cancel, Matrix.single_zero, add_zero]

/-- Unit transvection over a ring `D`. -/
def dTransvUnit {D : Type*} [Ring D] {r : ℕ} {i j : Fin r} (hij : i ≠ j) (c : D) :
    (Matrix (Fin r) (Fin r) D)ˣ :=
  ⟨dTransv i j c, dTransv i j (-c), dTransv_mul_inv hij c,
    by simpa using dTransv_mul_inv hij (-c)⟩

@[simp] lemma dTransvUnit_val {D : Type*} [Ring D] {r : ℕ} {i j : Fin r} (hij : i ≠ j) (c : D) :
    ((dTransvUnit hij c : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) = dTransv i j c :=
  rfl

lemma det_map_dTransv {D K : Type*} [Ring D] [Field K] {r N : ℕ}
    (φ : Matrix (Fin r) (Fin r) D →+* Matrix (Fin N) (Fin N) K)
    {i j : Fin r} (hij : i ≠ j) (c : D) :
    (φ (dTransv i j c)).det = 1 := by
  unfold dTransv
  rw [map_add, map_one]
  apply det_one_add_sq_zero
  rw [← map_mul, single_mul_single_zero hij, map_zero]

lemma dTransv_mul_apply {D : Type*} [Ring D] {r : ℕ} (i j : Fin r) (c : D)
    (M : Matrix (Fin r) (Fin r) D) (a b : Fin r) :
    (dTransv i j c * M) a b = M a b + if a = i then c * M j b else 0 := by
  unfold dTransv
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  by_cases ha : a = i
  · subst ha
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [ha, Ne.symm ha]

lemma mul_dTransv_apply {D : Type*} [Ring D] {r : ℕ} (i j : Fin r) (c : D)
    (M : Matrix (Fin r) (Fin r) D) (a b : Fin r) :
    (M * dTransv i j c) a b = M a b + if b = j then M a i * c else 0 := by
  unfold dTransv
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  by_cases hb : b = j
  · subst hb
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hb, Ne.symm hb]

/-- Gaussian elimination over a division ring `D`: any invertible `r × r` matrix over `D`
has the same determinant under any ring hom `φ : M_r(D) →+* M_N(K)` as `singleDiag 0 u` for some `u : Dˣ`. -/
theorem exists_singleDiag_zero_det_eq {D K : Type*} [DivisionRing D] [Field K] {r N : ℕ}
    (hr : 0 < r)
    (φ : Matrix (Fin r) (Fin r) D →+* Matrix (Fin N) (Fin N) K)
    (M : (Matrix (Fin r) (Fin r) D)ˣ) :
    ∃ u : Dˣ, (φ (M : Matrix (Fin r) (Fin r) D)).det = (φ (singleDiag ⟨0, hr⟩ (u : D))).det := by
  have hstep : ∀ k : ℕ, k ≤ r →
      ∃ A : (Matrix (Fin r) (Fin r) D)ˣ,
        (φ (A : Matrix (Fin r) (Fin r) D)).det = (φ (M : Matrix (Fin r) (Fin r) D)).det ∧
        (∀ i j : Fin r, (i.val < k ∨ j.val < k) → i ≠ j → (A : Matrix (Fin r) (Fin r) D) i j = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨M, rfl, fun _ _ h => by simp at h⟩
    | succ k ih =>
      intro hk
      obtain ⟨A₀, hdet₀, hinv₀⟩ := ih (Nat.le_of_succ_le hk)
      let p : Fin r := ⟨k, hk⟩
      have hpivot : ∃ A₁ : (Matrix (Fin r) (Fin r) D)ˣ,
          (φ (A₁ : Matrix (Fin r) (Fin r) D)).det = (φ (M : Matrix (Fin r) (Fin r) D)).det ∧
          (∀ i j : Fin r, (i.val < k ∨ j.val < k) → i ≠ j → (A₁ : Matrix (Fin r) (Fin r) D) i j = 0) ∧
          (A₁ : Matrix (Fin r) (Fin r) D) p p ≠ 0 := by
        by_cases hpp : (A₀ : Matrix (Fin r) (Fin r) D) p p ≠ 0
        · exact ⟨A₀, hdet₀, hinv₀, hpp⟩
        · push Not at hpp
          have hex : ∃ i j : Fin r, k ≤ i.val ∧ k ≤ j.val ∧ (A₀ : Matrix (Fin r) (Fin r) D) i j ≠ 0 := by
            by_contra hall
            push Not at hall
            have hrow : ∀ j : Fin r, (A₀ : Matrix (Fin r) (Fin r) D) p j = 0 := by
              intro j
              by_cases hj : j.val < k
              · exact hinv₀ p j (Or.inr hj)
                  (fun h => by subst h; exact Nat.lt_irrefl k hj)
              · exact hall p j (le_refl k) (Nat.le_of_not_lt hj)
            have h1 : ((A₀ : Matrix (Fin r) (Fin r) D) * (A₀⁻¹ : (Matrix (Fin r) (Fin r) D)ˣ)) p p = 1 := by
              rw [Units.mul_inv]; simp
            rw [Matrix.mul_apply] at h1
            have h0 : ∑ x : Fin r, (A₀ : Matrix (Fin r) (Fin r) D) p x *
                ((A₀⁻¹ : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) x p = 0 := by
              apply Finset.sum_eq_zero; intro x _; simp [hrow x]
            rw [h0] at h1
            exact zero_ne_one h1
          obtain ⟨i, j, hi, hj, hij⟩ := hex
          have left_pres : ∀ (B : (Matrix (Fin r) (Fin r) D)ˣ) (i' : Fin r) (hpi' : p ≠ i'), k ≤ i'.val →
              (∀ a b : Fin r, (a.val < k ∨ b.val < k) → a ≠ b → (B : Matrix (Fin r) (Fin r) D) a b = 0) →
              ∀ a b : Fin r, (a.val < k ∨ b.val < k) → a ≠ b →
                ((dTransvUnit hpi' (1 : D) * B : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) a b = 0 := by
            intro B i' hpi' hi' hinvB a b hab hne
            rw [Units.val_mul, dTransvUnit_val, dTransv_mul_apply, hinvB a b hab hne, zero_add]
            split_ifs with hap
            · subst hap
              have hb : b.val < k := hab.resolve_left (Nat.not_lt_of_ge (le_refl k))
              have hi'b : i' ≠ b := fun h => by rw [h] at hi'; exact Nat.not_lt_of_ge hi' hb
              rw [one_mul, hinvB i' b (Or.inr hb) hi'b]
            · rfl
          have right_pres : ∀ (B : (Matrix (Fin r) (Fin r) D)ˣ) (j' : Fin r) (hj'p : j' ≠ p), k ≤ j'.val →
              (∀ a b : Fin r, (a.val < k ∨ b.val < k) → a ≠ b → (B : Matrix (Fin r) (Fin r) D) a b = 0) →
              ∀ a b : Fin r, (a.val < k ∨ b.val < k) → a ≠ b →
                ((B * dTransvUnit hj'p (1 : D) : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) a b = 0 := by
            intro B j' hj'p hj' hinvB a b hab hne
            rw [Units.val_mul, dTransvUnit_val, mul_dTransv_apply, hinvB a b hab hne, zero_add]
            split_ifs with hbp
            · subst hbp
              have ha : a.val < k := hab.resolve_right (Nat.not_lt_of_ge (le_refl k))
              have haj' : a ≠ j' := fun h => by rw [← h] at hj'; exact Nat.not_lt_of_ge hj' ha
              rw [mul_one, hinvB a j' (Or.inl ha) haj']
            · rfl
          by_cases hip : (A₀ : Matrix (Fin r) (Fin r) D) i p ≠ 0
          · have hpi : p ≠ i := fun h => by subst h; exact hip hpp
            let A₁ := dTransvUnit hpi (1 : D) * A₀
            refine ⟨A₁, ?_, left_pres A₀ i hpi hi hinv₀, ?_⟩
            · rw [Units.val_mul, dTransvUnit_val, map_mul, Matrix.det_mul, det_map_dTransv φ hpi, one_mul, hdet₀]
            · change ((dTransvUnit hpi (1 : D) * A₀ : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) p p ≠ 0
              rw [Units.val_mul, dTransvUnit_val, dTransv_mul_apply, hpp, zero_add, if_pos rfl, one_mul]
              exact hip
          · push Not at hip
            have hjp : j ≠ p := fun h => by subst h; exact hij hip
            by_cases hpj : (A₀ : Matrix (Fin r) (Fin r) D) p j ≠ 0
            · let A₁ := A₀ * dTransvUnit hjp (1 : D)
              refine ⟨A₁, ?_, right_pres A₀ j hjp hj hinv₀, ?_⟩
              · rw [Units.val_mul, dTransvUnit_val, map_mul, Matrix.det_mul, det_map_dTransv φ hjp, mul_one, hdet₀]
              · change ((A₀ * dTransvUnit hjp (1 : D) : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) p p ≠ 0
                rw [Units.val_mul, dTransvUnit_val, mul_dTransv_apply, hpp, zero_add, if_pos rfl, mul_one]
                exact hpj
            · push Not at hpj
              have hpi : p ≠ i := fun h => by subst h; exact hij hpj
              let A' := dTransvUnit hpi (1 : D) * A₀
              have hinv' := left_pres A₀ i hpi hi hinv₀
              let A₁ := A' * dTransvUnit hjp (1 : D)
              refine ⟨A₁, ?_, right_pres A' j hjp hj hinv', ?_⟩
              · change (φ ((A' * dTransvUnit hjp (1 : D) : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D)).det = _
                rw [Units.val_mul, dTransvUnit_val, map_mul, Matrix.det_mul, det_map_dTransv φ hjp, mul_one]
                change (φ ((dTransvUnit hpi (1 : D) * A₀ : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D)).det = _
                rw [Units.val_mul, dTransvUnit_val, map_mul, Matrix.det_mul, det_map_dTransv φ hpi, one_mul, hdet₀]
              · have hA'pp : (A' : Matrix (Fin r) (Fin r) D) p p = 0 := by
                  change ((dTransvUnit hpi (1 : D) * A₀ : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) p p = 0
                  rw [Units.val_mul, dTransvUnit_val, dTransv_mul_apply, hpp, if_pos rfl, one_mul, hip, add_zero]
                have hA'pj : (A' : Matrix (Fin r) (Fin r) D) p j = (A₀ : Matrix (Fin r) (Fin r) D) i j := by
                  change ((dTransvUnit hpi (1 : D) * A₀ : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) p j = _
                  rw [Units.val_mul, dTransvUnit_val, dTransv_mul_apply, hpj, zero_add, if_pos rfl, one_mul]
                change ((A' * dTransvUnit hjp (1 : D) : (Matrix (Fin r) (Fin r) D)ˣ) : Matrix (Fin r) (Fin r) D) p p ≠ 0
                rw [Units.val_mul, dTransvUnit_val, mul_dTransv_apply, hA'pp, zero_add, if_pos rfl, mul_one, hA'pj]
                exact hij
      obtain ⟨A₁, hdet₁, hinv₁, hpp₁⟩ := hpivot
      have hclearCol : ∃ A₂ : (Matrix (Fin r) (Fin r) D)ˣ,
          (φ (A₂ : Matrix (Fin r) (Fin r) D)).det = (φ (M : Matrix (Fin r) (Fin r) D)).det ∧
          (∀ i j : Fin r, (i.val < k ∨ j.val < k) → i ≠ j → (A₂ : Matrix (Fin r) (Fin r) D) i j = 0) ∧
          (A₂ : Matrix (Fin r) (Fin r) D) p p ≠ 0 ∧
          (∀ i : Fin r, i ≠ p → (A₂ : Matrix (Fin r) (Fin r) D) i p = 0) := by
        suffices ∀ m : ℕ, ∃ A₂ : (Matrix (Fin r) (Fin r) D)ˣ,
            (φ (A₂ : Matrix (Fin r) (Fin r) D)).det = (φ (M : Matrix (Fin r) (Fin r) D)).det ∧
            (∀ i j : Fin r, (i.val < k ∨ j.val < k) → i ≠ j → (A₂ : Matrix (Fin r) (Fin r) D) i j = 0) ∧
            (A₂ : Matrix (Fin r) (Fin r) D) p p ≠ 0 ∧
            (∀ i : Fin r, i.val < m → i ≠ p → (A₂ : Matrix (Fin r) (Fin r) D) i p = 0) by
          obtain ⟨A₂, h1, h2, h3, h4⟩ := this r
          exact ⟨A₂, h1, h2, h3, fun i hi => h4 i i.isLt hi⟩
        intro m
        induction m with
        | zero => exact ⟨A₁, hdet₁, hinv₁, hpp₁, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ m ihm =>
          obtain ⟨B, hdB, hiB, hpB, hcB⟩ := ihm
          by_cases hm : m < r
          · let q : Fin r := ⟨m, hm⟩
            by_cases hqk : m ≤ k
            · refine ⟨B, hdB, hiB, hpB, fun i him hip => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | heq
              · exact hcB i hlt hip
              · have hik : i.val < k := lt_of_le_of_ne (heq ▸ hqk) (fun h => hip (Fin.ext h))
                exact hiB i p (Or.inl hik) hip
            · have hkq : k < m := Nat.lt_of_not_ge hqk
              have hqp : q ≠ p := fun h => by
                have := congr_arg Fin.val h; exact Nat.ne_of_gt hkq this
              let c : D := -((B : Matrix (Fin r) (Fin r) D) q p) * ((B : Matrix (Fin r) (Fin r) D) p p)⁻¹
              let B' := dTransvUnit hqp c * B
              refine ⟨B', ?_, ?_, ?_, ?_⟩
              · rw [Units.val_mul, dTransvUnit_val, map_mul, Matrix.det_mul, det_map_dTransv φ hqp, one_mul, hdB]
              · intro i j hij hne
                rw [Units.val_mul, dTransvUnit_val, dTransv_mul_apply, hiB i j hij hne, zero_add]
                split_ifs with hiq
                · subst hiq
                  have hj : j.val < k := hij.resolve_left (Nat.not_lt_of_gt hkq)
                  have hpj : p ≠ j := fun h => by subst h; exact Nat.lt_irrefl k hj
                  rw [hiB p j (Or.inr hj) hpj, mul_zero]
                · rfl
              · rw [Units.val_mul, dTransvUnit_val, dTransv_mul_apply, if_neg hqp.symm, add_zero]
                exact hpB
              · intro i him hip
                rw [Units.val_mul, dTransvUnit_val, dTransv_mul_apply]
                rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | heq
                · have hiq : i ≠ q := fun h => by rw [h] at hlt; exact Nat.lt_irrefl m hlt
                  rw [if_neg hiq, add_zero, hcB i hlt hip]
                · have hiq : i = q := Fin.ext heq
                  subst hiq
                  rw [if_pos rfl, mul_assoc, inv_mul_cancel₀ hpB, mul_one, add_neg_cancel]
          · exact ⟨B, hdB, hiB, hpB, fun i him hip =>
              hcB i (lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hm)) hip⟩
      obtain ⟨A₂, hdet₂, hinv₂, hpp₂, hcol₂⟩ := hclearCol
      have hclearRow : ∃ A₃ : (Matrix (Fin r) (Fin r) D)ˣ,
          (φ (A₃ : Matrix (Fin r) (Fin r) D)).det = (φ (M : Matrix (Fin r) (Fin r) D)).det ∧
          (∀ i j : Fin r, (i.val < k ∨ j.val < k) → i ≠ j → (A₃ : Matrix (Fin r) (Fin r) D) i j = 0) ∧
          (∀ i : Fin r, i ≠ p → (A₃ : Matrix (Fin r) (Fin r) D) i p = 0) ∧
          (∀ j : Fin r, j ≠ p → (A₃ : Matrix (Fin r) (Fin r) D) p j = 0) := by
        suffices ∀ m : ℕ, ∃ A₃ : (Matrix (Fin r) (Fin r) D)ˣ,
            (φ (A₃ : Matrix (Fin r) (Fin r) D)).det = (φ (M : Matrix (Fin r) (Fin r) D)).det ∧
            (∀ i j : Fin r, (i.val < k ∨ j.val < k) → i ≠ j → (A₃ : Matrix (Fin r) (Fin r) D) i j = 0) ∧
            (A₃ : Matrix (Fin r) (Fin r) D) p p ≠ 0 ∧
            (∀ i : Fin r, i ≠ p → (A₃ : Matrix (Fin r) (Fin r) D) i p = 0) ∧
            (∀ j : Fin r, j.val < m → j ≠ p → (A₃ : Matrix (Fin r) (Fin r) D) p j = 0) by
          obtain ⟨A₃, h1, h2, _, h4, h5⟩ := this r
          exact ⟨A₃, h1, h2, h4, fun j hj => h5 j j.isLt hj⟩
        intro m
        induction m with
        | zero => exact ⟨A₂, hdet₂, hinv₂, hpp₂, hcol₂, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ m ihm =>
          obtain ⟨B, hdB, hiB, hpB, hcolB, hrowB⟩ := ihm
          by_cases hm : m < r
          · let q : Fin r := ⟨m, hm⟩
            by_cases hqk : m ≤ k
            · refine ⟨B, hdB, hiB, hpB, hcolB, fun j hjm hjp => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
              · exact hrowB j hlt hjp
              · have hjk : j.val < k := lt_of_le_of_ne (heq ▸ hqk) (fun h => hjp (Fin.ext h))
                exact hiB p j (Or.inr hjk) hjp.symm
            · have hkq : k < m := Nat.lt_of_not_ge hqk
              have hpq : p ≠ q := fun h => by
                have := congr_arg Fin.val h; exact Nat.ne_of_lt hkq this
              let c : D := -(((B : Matrix (Fin r) (Fin r) D) p p)⁻¹ * (B : Matrix (Fin r) (Fin r) D) p q)
              let B' := B * dTransvUnit hpq c
              refine ⟨B', ?_, ?_, ?_, ?_, ?_⟩
              · rw [Units.val_mul, dTransvUnit_val, map_mul, Matrix.det_mul, det_map_dTransv φ hpq, mul_one, hdB]
              · intro i j hij hne
                rw [Units.val_mul, dTransvUnit_val, mul_dTransv_apply, hiB i j hij hne, zero_add]
                split_ifs with hjq
                · subst hjq
                  have hi : i.val < k := hij.resolve_right (Nat.not_lt_of_gt hkq)
                  have hip : i ≠ p := fun h => by subst h; exact Nat.lt_irrefl k hi
                  rw [hcolB i hip, zero_mul]
                · rfl
              · rw [Units.val_mul, dTransvUnit_val, mul_dTransv_apply, if_neg hpq, add_zero]
                exact hpB
              · intro i hip
                rw [Units.val_mul, dTransvUnit_val, mul_dTransv_apply, if_neg hpq, add_zero, hcolB i hip]
              · intro j hjm hjp
                rw [Units.val_mul, dTransvUnit_val, mul_dTransv_apply]
                rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
                · have hjq : j ≠ q := fun h => by rw [h] at hlt; exact Nat.lt_irrefl m hlt
                  rw [if_neg hjq, add_zero, hrowB j hlt hjp]
                · have hjq : j = q := Fin.ext heq
                  subst hjq
                  rw [if_pos rfl, mul_neg, ← mul_assoc, mul_inv_cancel₀ hpB, one_mul, add_neg_cancel]
          · exact ⟨B, hdB, hiB, hpB, hcolB, fun j hjm hjp =>
              hrowB j (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hm)) hjp⟩
      obtain ⟨A₃, hdet₃, hinv₃, hcol₃, hrow₃⟩ := hclearRow
      refine ⟨A₃, hdet₃, fun i j hij hne => ?_⟩
      rcases hij with hi | hj
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact hinv₃ i j (Or.inl hlt) hne
        · have hip : i = p := Fin.ext heq
          subst hip; exact hrow₃ j hne.symm
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hinv₃ i j (Or.inr hlt) hne
        · have hjp : j = p := Fin.ext heq
          subst hjp; exact hcol₃ i hne
  obtain ⟨A, hdetA, hdiagA⟩ := hstep r (le_refl r)
  have hAdiag : (A : Matrix (Fin r) (Fin r) D) = Matrix.diagonal (fun i => (A : Matrix (Fin r) (Fin r) D) i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, hdiagA i j (Or.inl i.isLt) hij]
  have hAnz : ∀ i : Fin r, (A : Matrix (Fin r) (Fin r) D) i i ≠ 0 := by
    intro i h0
    have h1 : ((A : Matrix (Fin r) (Fin r) D) * (A⁻¹ : (Matrix (Fin r) (Fin r) D)ˣ)) i i = 1 := by
      rw [Units.mul_inv]; simp
    rw [hAdiag, Matrix.diagonal_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  let d : Fin r → Dˣ := fun i => Units.mk0 ((A : Matrix (Fin r) (Fin r) D) i i) (hAnz i)
  have hprod : (Matrix.diagonal (fun i => (d i : D)) : Matrix (Fin r) (Fin r) D) =
      ((List.finRange r).map (fun i => singleDiag i (d i : D))).prod := by
    suffices ∀ l : List (Fin r), l.Nodup →
        (l.map (fun i => singleDiag i (d i : D))).prod =
        Matrix.diagonal (fun k => if k ∈ l then (d k : D) else 1) by
      rw [this (List.finRange r) (List.nodup_finRange r)]
      congr; funext k; simp
    intro l
    induction l with
    | nil =>
      intro _; simp [Matrix.diagonal_one]
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons, ih hnd.2]
      unfold singleDiag
      rw [Matrix.diagonal_mul_diagonal]
      congr; funext k
      by_cases hka : k = a
      · subst hka; simp [hnd.1]
      · simp [hka]
  have hswap_det : ∀ i : Fin r, ∀ u : Dˣ,
      (φ (singleDiag i (u : D))).det = (φ (singleDiag ⟨0, hr⟩ (u : D))).det := by
    intro i u
    rw [← swapMat_conj_singleDiag ⟨0, hr⟩ i (u : D), map_mul, map_mul,
      Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← map_mul,
      swapMat_mul_self, map_one, Matrix.det_one, one_mul]
  let uProd : Dˣ := ((List.finRange r).map d).prod
  refine ⟨uProd, ?_⟩
  rw [← hdetA, hAdiag]
  have hdeq : (fun i => (A : Matrix (Fin r) (Fin r) D) i i) = fun i => (d i : D) := rfl
  rw [hdeq, hprod]
  suffices ∀ l : List (Fin r),
      (φ ((l.map (fun i => singleDiag i (d i : D))).prod)).det =
      (φ (singleDiag ⟨0, hr⟩ (((l.map d).prod : Dˣ) : D))).det from this (List.finRange r)
  intro l
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Units.val_one]
    have h1 : singleDiag ⟨0, hr⟩ (1 : D) = 1 := by
      unfold singleDiag
      have : (fun k : Fin r => if k = ⟨0, hr⟩ then (1 : D) else 1) = fun _ => 1 := by
        funext k; split_ifs <;> rfl
      rw [this, Matrix.diagonal_one]
    rw [h1]
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Matrix.det_mul, ih, hswap_det a (d a),
      ← Matrix.det_mul, ← map_mul]
    congr 2
    unfold singleDiag
    rw [Matrix.diagonal_mul_diagonal]
    congr; funext k
    split_ifs <;> simp

end DivisionRingGaussian

/-! ### Section 3: Explicit Quadratic Extension `QuadExt F d` -/

/-- Explicit quadratic extension `F(√d)` in the SAME universe `u` as `F`. -/
structure QuadExt (F : Type u) (d : F) where
  re : F
  im : F

namespace QuadExt

variable {F : Type u} {d : F}

lemma ext {a b : QuadExt F d} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

def norm [Ring F] (x : QuadExt F d) : F :=
  x.re * x.re - d * x.im * x.im

instance [Zero F] : Zero (QuadExt F d) := ⟨⟨0, 0⟩⟩
instance [Zero F] [One F] : One (QuadExt F d) := ⟨⟨1, 0⟩⟩
instance [Add F] : Add (QuadExt F d) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance [Neg F] : Neg (QuadExt F d) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance [Sub F] : Sub (QuadExt F d) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance [Add F] [Mul F] : Mul (QuadExt F d) :=
  ⟨fun a b => ⟨a.re * b.re + d * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

@[simp] lemma zero_re [Zero F] : (0 : QuadExt F d).re = 0 := rfl
@[simp] lemma zero_im [Zero F] : (0 : QuadExt F d).im = 0 := rfl
@[simp] lemma one_re [Zero F] [One F] : (1 : QuadExt F d).re = 1 := rfl
@[simp] lemma one_im [Zero F] [One F] : (1 : QuadExt F d).im = 0 := rfl
@[simp] lemma add_re [Add F] (a b : QuadExt F d) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im [Add F] (a b : QuadExt F d) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re [Neg F] (a : QuadExt F d) : (-a).re = -a.re := rfl
@[simp] lemma neg_im [Neg F] (a : QuadExt F d) : (-a).im = -a.im := rfl
@[simp] lemma sub_re [Sub F] (a b : QuadExt F d) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im [Sub F] (a b : QuadExt F d) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re [Add F] [Mul F] (a b : QuadExt F d) :
    (a * b).re = a.re * b.re + d * a.im * b.im := rfl
@[simp] lemma mul_im [Add F] [Mul F] (a b : QuadExt F d) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl

instance [CommRing F] : CommRing (QuadExt F d) where
  add_assoc a b c := ext (by simp; ring) (by simp; ring)
  zero_add a := ext (by simp) (by simp)
  add_zero a := ext (by simp) (by simp)
  nsmul := nsmulRec
  neg_add_cancel a := ext (by simp) (by simp)
  sub_eq_add_neg a b := ext (by simp [sub_eq_add_neg]) (by simp [sub_eq_add_neg])
  zsmul := zsmulRec
  add_comm a b := ext (by simp; ring) (by simp; ring)
  mul_assoc a b c := ext (by simp; ring) (by simp; ring)
  one_mul a := ext (by simp) (by simp)
  mul_one a := ext (by simp) (by simp)
  left_distrib a b c := ext (by simp; ring) (by simp; ring)
  right_distrib a b c := ext (by simp; ring) (by simp; ring)
  zero_mul a := ext (by simp) (by simp)
  mul_zero a := ext (by simp) (by simp)
  mul_comm a b := ext (by simp; ring) (by simp; ring)

lemma norm_mul [CommRing F] (a b : QuadExt F d) : norm (a * b) = norm a * norm b := by
  simp [norm]; ring

lemma norm_ne_zero [Field F] (hd : ∀ x : F, x ^ 2 ≠ d) {a : QuadExt F d} (ha : a ≠ 0) :
    norm a ≠ 0 := by
  intro h
  unfold norm at h
  by_cases him : a.im = 0
  · simp [him] at h
    exact ha (ext h him)
  · apply hd (a.re / a.im)
    field_simp
    linear_combination h

noncomputable instance [Field F] : Inv (QuadExt F d) :=
  ⟨fun a => ⟨a.re / norm a, -a.im / norm a⟩⟩

noncomputable def field [Field F] (hd : ∀ x : F, x ^ 2 ≠ d) : Field (QuadExt F d) where
  __ := (inferInstance : CommRing (QuadExt F d))
  inv := Inv.inv
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congr_arg QuadExt.re h)⟩
  mul_inv_cancel a ha := by
    have hn : norm a ≠ 0 := norm_ne_zero hd ha
    apply ext
    · change a.re * (a.re / norm a) + d * a.im * (-a.im / norm a) = 1
      have h1 : a.re * (a.re / norm a) + d * a.im * (-a.im / norm a) =
          (a.re * a.re - d * a.im * a.im) / norm a := by ring
      rw [h1]
      exact div_self hn
    · change a.re * (-a.im / norm a) + a.im * (a.re / norm a) = 0
      ring
  inv_zero := by
    apply ext
    · change (0 : F) / norm (0 : QuadExt F d) = 0; simp [norm]
    · change -(0 : F) / norm (0 : QuadExt F d) = 0; simp [norm]
  nnqsmul := _
  qsmul := _

def ofBase [CommRing F] : F →+* QuadExt F d where
  toFun x := ⟨x, 0⟩
  map_one' := rfl
  map_mul' x y := ext (by simp) (by simp)
  map_zero' := rfl
  map_add' x y := ext (by simp) (by simp)

instance [CommRing F] : Algebra F (QuadExt F d) :=
  ofBase.toAlgebra

@[simp] lemma algebraMap_re [CommRing F] (x : F) : (algebraMap F (QuadExt F d) x).re = x := rfl
@[simp] lemma algebraMap_im [CommRing F] (x : F) : (algebraMap F (QuadExt F d) x).im = 0 := rfl

lemma two_ne_zero [Field F] (h2 : (2 : F) ≠ 0) : (2 : QuadExt F d) ≠ 0 := by
  intro h
  have hre : (2 : QuadExt F d).re = (0 : QuadExt F d).re := congr_arg QuadExt.re h
  have h2re : (2 : QuadExt F d).re = (2 : F) := by
    rw [← one_add_one_eq_two, add_re, one_re, one_add_one_eq_two]
  rw [h2re, zero_re] at hre
  exact h2 hre

def sqrt [Zero F] [One F] : QuadExt F d := ⟨0, 1⟩

@[simp] lemma sqrt_mul_sqrt [CommRing F] :
    (sqrt : QuadExt F d) * sqrt = algebraMap F (QuadExt F d) d :=
  ext (by simp [sqrt]) (by simp [sqrt])

/-- If `δ ^ 2 = algebraMap F K d`, we get an `F`-algebra hom `QuadExt F d →ₐ[F] K`. -/
def toAlgHomOfSq {K : Type*} [CommRing F] [CommRing K] [Algebra F K]
    (δ : K) (hδ : δ ^ 2 = algebraMap F K d) : QuadExt F d →ₐ[F] K where
  toFun q := algebraMap F K q.re + δ * algebraMap F K q.im
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_re, mul_im, map_add, map_mul]
    calc algebraMap F K a.re * algebraMap F K b.re +
            algebraMap F K d * algebraMap F K a.im * algebraMap F K b.im +
            δ * (algebraMap F K a.re * algebraMap F K b.im + algebraMap F K a.im * algebraMap F K b.re)
        = algebraMap F K a.re * algebraMap F K b.re +
            δ ^ 2 * algebraMap F K a.im * algebraMap F K b.im +
            δ * (algebraMap F K a.re * algebraMap F K b.im + algebraMap F K a.im * algebraMap F K b.re) := by
          rw [hδ]
      _ = (algebraMap F K a.re + δ * algebraMap F K a.im) *
            (algebraMap F K b.re + δ * algebraMap F K b.im) := by ring
  map_zero' := by simp
  map_add' a b := by simp only [add_re, add_im, map_add]; ring
  commutes' x := by simp

end QuadExt

/-- Wrapper around `QuadExt F d` carrying `hd` so `Field` is an automatic instance! -/
def QuadExtField (F : Type u) [Field F] (d : F) (_ : ∀ x : F, x ^ 2 ≠ d) : Type u :=
  QuadExt F d

namespace QuadExtField

variable {F : Type u} [Field F] {d : F} {hd : ∀ x : F, x ^ 2 ≠ d}

noncomputable instance : Field (QuadExtField F d hd) := QuadExt.field hd
instance : Algebra F (QuadExtField F d hd) := inferInstanceAs (Algebra F (QuadExt F d))

def re (x : QuadExtField F d hd) : F := QuadExt.re x
def im (x : QuadExtField F d hd) : F := QuadExt.im x

@[simp] lemma zero_re : re (0 : QuadExtField F d hd) = 0 := rfl
@[simp] lemma zero_im : im (0 : QuadExtField F d hd) = 0 := rfl
@[simp] lemma one_re : re (1 : QuadExtField F d hd) = 1 := rfl
@[simp] lemma one_im : im (1 : QuadExtField F d hd) = 0 := rfl
@[simp] lemma add_re (a b : QuadExtField F d hd) : re (a + b) = re a + re b := rfl
@[simp] lemma add_im (a b : QuadExtField F d hd) : im (a + b) = im a + im b := rfl
@[simp] lemma mul_re (a b : QuadExtField F d hd) :
    re (a * b) = re a * re b + d * im a * im b := rfl
@[simp] lemma mul_im (a b : QuadExtField F d hd) :
    im (a * b) = re a * im b + im a * re b := rfl
@[simp] lemma algebraMap_re (x : F) : re (algebraMap F (QuadExtField F d hd) x) = x := rfl
@[simp] lemma algebraMap_im (x : F) : im (algebraMap F (QuadExtField F d hd) x) = 0 := rfl

def norm (x : QuadExtField F d hd) : F := QuadExt.norm x

lemma norm_eq (x : QuadExtField F d hd) : norm x = re x * re x - d * im x * im x := rfl

@[simp] lemma norm_zero : norm (0 : QuadExtField F d hd) = 0 := by simp [norm_eq]

@[simp] lemma norm_one : norm (1 : QuadExtField F d hd) = 1 := by simp [norm_eq]

lemma norm_mul (a b : QuadExtField F d hd) : norm (a * b) = norm a * norm b :=
  QuadExt.norm_mul a b

lemma norm_ne_zero {a : QuadExtField F d hd} (ha : a ≠ 0) : norm a ≠ 0 :=
  QuadExt.norm_ne_zero hd ha

lemma two_ne_zero (h2 : (2 : F) ≠ 0) : (2 : QuadExtField F d hd) ≠ 0 :=
  QuadExt.two_ne_zero h2

def sqrt (F : Type u) [Field F] (d : F) (_ : ∀ x : F, x ^ 2 ≠ d) : QuadExtField F d ‹_› :=
  ⟨0, 1⟩

@[simp] lemma sqrt_re : re (sqrt F d hd) = 0 := rfl
@[simp] lemma sqrt_im : im (sqrt F d hd) = 1 := rfl

lemma sqrt_sq : (sqrt F d hd) ^ 2 = algebraMap F (QuadExtField F d hd) d := by
  rw [sq]
  apply QuadExt.ext
  · change re (sqrt F d hd * sqrt F d hd) = re (algebraMap F (QuadExtField F d hd) d)
    simp
  · change im (sqrt F d hd * sqrt F d hd) = im (algebraMap F (QuadExtField F d hd) d)
    simp

def toAlgHomOfSq {K : Type*} [CommRing K] [Algebra F K]
    (δ : K) (hδ : δ ^ 2 = algebraMap F K d) : QuadExtField F d hd →ₐ[F] K :=
  QuadExt.toAlgHomOfSq δ hδ

@[simp] lemma toAlgHomOfSq_apply {K : Type*} [CommRing K] [Algebra F K]
    (δ : K) (hδ : δ ^ 2 = algebraMap F K d) (q : QuadExtField F d hd) :
    toAlgHomOfSq δ hδ q = algebraMap F K (re q) + δ * algebraMap F K (im q) := rfl

end QuadExtField

/-! ### Section 3b: The Quadratic Norm Principle -/

section QuadraticNormPrinciple

/-- Block matrix flattening `Matrix I I (Matrix J J D) ≃ₐ[F] Matrix (I × J) (I × J) D`
for ANY (possibly noncommutative) `F`-algebra `D`. -/
def nonCommCompAlgEquiv (I J F D : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [CommSemiring F] [Semiring D] [Algebra F D] :
    Matrix I I (Matrix J J D) ≃ₐ[F] Matrix (I × J) (I × J) D where
  toFun M p q := M p.1 q.1 p.2 q.2
  invFun M i j r c := M (i, r) (j, c)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' A B := by
    let fA : Matrix (I × J) (I × J) D := fun p q => A p.1 q.1 p.2 q.2
    let fB : Matrix (I × J) (I × J) D := fun p q => B p.1 q.1 p.2 q.2
    ext ⟨i, r⟩ ⟨j, c⟩
    change (A * B) i j r c = (fA * fB) (i, r) (j, c)
    rw [Matrix.mul_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    congr 1
  map_add' A B := by ext ⟨i, r⟩ ⟨j, c⟩; rfl
  commutes' x := by
    ext ⟨i, r⟩ ⟨j, c⟩
    by_cases h1 : i = j
    · subst h1
      by_cases h2 : r = c
      · subst h2; simp [Matrix.algebraMap_matrix_apply]
      · simp [Matrix.algebraMap_matrix_apply, h2]
    · simp [Matrix.algebraMap_matrix_apply, h1]

@[simp] lemma nonCommCompAlgEquiv_apply (I J F D : Type*) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [CommSemiring F] [Semiring D] [Algebra F D]
    (M : Matrix I I (Matrix J J D)) (p q : I × J) :
    nonCommCompAlgEquiv I J F D M p q = M p.1 q.1 p.2 q.2 := rfl

/-- Base change commutes with forming matrices: `S ⊗[R] Matrix m m A ≃ₐ[S] Matrix m m (S ⊗[R] A)`. -/
noncomputable def tensorMatrixRightAlgEquiv (R S A : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Ring A] [Algebra R A] (m : Type*) [Fintype m] [DecidableEq m] :
    (S ⊗[R] Matrix m m A) ≃ₐ[S] Matrix m m (S ⊗[R] A) := by
  let fS : S →ₐ[R] Matrix m m (S ⊗[R] A) :=
    { toFun := fun s => Matrix.scalar m (s ⊗ₜ[R] (1 : A))
      map_one' := by simp; rfl
      map_mul' := fun s1 s2 => by
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by simp
      map_add' := fun s1 s2 => by rw [TensorProduct.add_tmul, map_add]
      commutes' := fun r => by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.algebraMap_matrix_apply]
          rfl
        · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij,
            Matrix.algebraMap_matrix_apply, hij] }
  let fM : Matrix m m A →ₐ[R] Matrix m m (S ⊗[R] A) :=
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := A)).mapMatrix
  let fwd₀ : (S ⊗[R] Matrix m m A) →ₐ[R] Matrix m m (S ⊗[R] A) :=
    Algebra.TensorProduct.lift fS fM (fun s M => by
      unfold Commute SemiconjBy
      ext i j
      simp only [fS, fM, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        AlgHom.mapMatrix_apply, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.map_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
  let fwd : (S ⊗[R] Matrix m m A) →ₐ[S] Matrix m m (S ⊗[R] A) :=
    { fwd₀ with
      commutes' := fun s => by
        change fwd₀ (s ⊗ₜ[R] 1) = Matrix.scalar m (s ⊗ₜ[R] (1 : A))
        simp [fwd₀, fS] }
  let singleLM (i j : m) : A →ₗ[R] Matrix m m A :=
    { toFun := Matrix.single i j
      map_add' := fun a b => Matrix.single_add i j a b
      map_smul' := fun r a => by
        ext x y; by_cases h : i = x ∧ j = y
        · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single]
        · simp [Matrix.single, h] }
  let invFun : Matrix m m (S ⊗[R] A) → S ⊗[R] Matrix m m A := fun M =>
    ∑ p : m × m, LinearMap.lTensor S (singleLM p.1 p.2) (M p.1 p.2)
  have hleft : Function.LeftInverse invFun fwd := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp [invFun]
    | add x y hx hy =>
      simp only [map_add, invFun, Matrix.add_apply, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
    | tmul s M =>
      simp only [invFun]
      have hterm : ∀ p : m × m,
          LinearMap.lTensor S (singleLM p.1 p.2) (fwd (s ⊗ₜ[R] M) p.1 p.2) =
            s ⊗ₜ[R] Matrix.single p.1 p.2 (M p.1 p.2) := by
        intro ⟨i, j⟩
        have hentry : fwd (s ⊗ₜ[R] M) i j = s ⊗ₜ[R] M i j := by
          change (Matrix.scalar m (s ⊗ₜ[R] (1 : A)) * M.map (fun a => (1 : S) ⊗ₜ[R] a)) i j = _
          simp [Matrix.scalar_apply, Matrix.diagonal_mul, Algebra.TensorProduct.tmul_mul_tmul]
        rw [hentry]
        rfl
      simp_rw [hterm, ← TensorProduct.tmul_sum]
      congr 1
      ext i j
      simp only [Matrix.sum_apply, Matrix.single]
      rw [Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp
        have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hright : Function.RightInverse invFun fwd := by
    intro M
    ext i j
    simp only [invFun, map_sum, Matrix.sum_apply]
    have hterm : ∀ (a b : m) (t : S ⊗[R] A),
        fwd (LinearMap.lTensor S (singleLM a b) t) i j =
          if (a, b) = (i, j) then t else 0 := by
      intro a b t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add, Matrix.add_apply, hx, hy]
        split_ifs <;> simp
      | tmul s x =>
        change fwd (s ⊗ₜ[R] Matrix.single a b x) i j = _
        have hentry : fwd (s ⊗ₜ[R] Matrix.single a b x) i j = s ⊗ₜ[R] Matrix.single a b x i j := by
          change (Matrix.scalar m (s ⊗ₜ[R] (1 : A)) *
            (Matrix.single a b x).map (fun c => (1 : S) ⊗ₜ[R] c)) i j = _
          simp [Matrix.scalar_apply, Matrix.diagonal_mul, Algebra.TensorProduct.tmul_mul_tmul]
        rw [hentry]
        by_cases h : (a, b) = (i, j)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simp [Matrix.single]
        · have hne : ¬ (a = i ∧ b = j) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
          simp [h, Matrix.single, hne]
    simp_rw [hterm]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact { fwd with invFun := invFun, left_inv := hleft, right_inv := hright }

lemma tensorMatrixRightAlgEquiv_includeRight (R S A : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Ring A] [Algebra R A] (m : Type*) [Fintype m] [DecidableEq m]
    (M : Matrix m m A) :
    tensorMatrixRightAlgEquiv R S A m (1 ⊗ₜ[R] M) = M.map (fun a => (1 : S) ⊗ₜ[R] a) := by
  ext i j
  change (Matrix.scalar m ((1 : S) ⊗ₜ[R] (1 : A)) * M.map (fun a => (1 : S) ⊗ₜ[R] a)) i j = _
  simp [Matrix.scalar_apply, Matrix.diagonal_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- Reduction of reduced norm from `Matrix (Fin 2) (Fin 2) A` down to `A` when `A ≃ₐ[F] M_m(D)`. -/
theorem exists_unit_of_matrix_two {F A D : Type u} [Field F] [Ring A] [Algebra F A]
    [DivisionRing D] [Algebra F D] {m n : ℕ} (hm : 0 < m)
    (eD : A ≃ₐ[F] Matrix (Fin m) (Fin m) D)
    (sA : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (M : (Matrix (Fin 2) (Fin 2) A)ˣ) :
    ∃ a : Aˣ,
      reducedNormInClosure F A sA a =
        (nonCommCompAlgEquiv (Fin 2) (Fin n) (AlgebraicClosure F) (AlgebraicClosure F)
          ((M : Matrix (Fin 2) (Fin 2) A).map (fun x =>
            sA (Algebra.TensorProduct.includeRight (R := F) (A := AlgebraicClosure F) x)))).det := by
  let Kbar := AlgebraicClosure F
  let s₂ : (Kbar ⊗[F] Matrix (Fin 2) (Fin 2) A) ≃ₐ[Kbar] Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) Kbar :=
    (tensorMatrixRightAlgEquiv F Kbar A (Fin 2)).trans
      ((sA.mapMatrix).trans (nonCommCompAlgEquiv (Fin 2) (Fin n) Kbar Kbar))
  have hs₂_apply : ∀ X : Matrix (Fin 2) (Fin 2) A,
      s₂ (Algebra.TensorProduct.includeRight (R := F) (A := Kbar) X) =
        nonCommCompAlgEquiv (Fin 2) (Fin n) Kbar Kbar
          (X.map (fun x => sA (Algebra.TensorProduct.includeRight (R := F) (A := Kbar) x))) := by
    intro X
    change nonCommCompAlgEquiv (Fin 2) (Fin n) Kbar Kbar
      (sA.mapMatrix (tensorMatrixRightAlgEquiv F Kbar A (Fin 2) (1 ⊗ₜ[F] X))) = _
    rw [tensorMatrixRightAlgEquiv_includeRight]
    rfl
  let e₂ : Matrix (Fin 2) (Fin 2) A ≃ₐ[F] Matrix (Fin (2 * m)) (Fin (2 * m)) D :=
    (eD.mapMatrix).trans
      ((nonCommCompAlgEquiv (Fin 2) (Fin m) F D).trans
        (Matrix.reindexAlgEquiv F D finProdFinEquiv))
  let φ : Matrix (Fin (2 * m)) (Fin (2 * m)) D →+* Matrix (Fin (2 * n)) (Fin (2 * n)) Kbar :=
    (((Matrix.reindexAlgEquiv Kbar Kbar finProdFinEquiv).toRingHom.comp s₂.toRingHom).comp
      ((Algebra.TensorProduct.includeRight (R := F) (A := Kbar)).toRingHom.comp e₂.symm.toRingHom))
  have h2m : 0 < 2 * m := Nat.mul_pos (by decide) hm
  obtain ⟨u, hu⟩ := exists_singleDiag_zero_det_eq h2m φ (Units.map e₂.toMonoidHom M)
  let aD : (Matrix (Fin m) (Fin m) D)ˣ :=
    ⟨singleDiag ⟨0, hm⟩ (u : D), singleDiag ⟨0, hm⟩ ((u⁻¹ : Dˣ) : D),
      by
        unfold singleDiag; rw [Matrix.diagonal_mul_diagonal]
        have : (fun k : Fin m => (if k = ⟨0, hm⟩ then (u : D) else 1) *
            (if k = ⟨0, hm⟩ then ((u⁻¹ : Dˣ) : D) else 1)) = fun _ => 1 := by
          funext k; split_ifs <;> simp
        rw [this, Matrix.diagonal_one],
      by
        unfold singleDiag; rw [Matrix.diagonal_mul_diagonal]
        have : (fun k : Fin m => (if k = ⟨0, hm⟩ then ((u⁻¹ : Dˣ) : D) else 1) *
            (if k = ⟨0, hm⟩ then (u : D) else 1)) = fun _ => 1 := by
          funext k; split_ifs <;> simp
        rw [this, Matrix.diagonal_one]⟩
  let a : Aˣ := Units.map eD.symm.toMonoidHom aD
  refine ⟨a, ?_⟩
  let Dblk : Matrix (Fin 2) (Fin 2) A := Matrix.diagonal ![(a : A), 1]
  have hDblk : e₂ Dblk = singleDiag ⟨0, h2m⟩ (u : D) := by
    ext i j
    obtain ⟨⟨i1, i2⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := finProdFinEquiv.surjective j
    have h0 : finProdFinEquiv ((0 : Fin 2), (⟨0, hm⟩ : Fin m)) = ⟨0, h2m⟩ := by
      ext; simp [finProdFinEquiv]
    have he₂_apply : e₂ Dblk (finProdFinEquiv (i1, i2)) (finProdFinEquiv (j1, j2)) =
        eD (Dblk i1 j1) i2 j2 := by
      simp [e₂, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [he₂_apply, ← h0]
    unfold singleDiag
    by_cases h1 : i1 = j1
    · subst h1
      have h01 : i1 = 0 ∨ i1 = 1 := by omega
      rcases h01 with rfl | rfl
      · have he : eD (Dblk 0 0) = singleDiag ⟨0, hm⟩ (u : D) := by
          simp [Dblk, a, aD]
        rw [he]
        unfold singleDiag
        by_cases h2 : i2 = j2
        · subst h2
          by_cases hz : i2 = ⟨0, hm⟩
          · subst hz; simp
          · have hne : finProdFinEquiv ((0 : Fin 2), i2) ≠ finProdFinEquiv ((0 : Fin 2), ⟨0, hm⟩) := by
              intro h; exact hz (congr_arg Prod.snd (finProdFinEquiv.injective h))
            simp [hz, hne]
        · have hne : finProdFinEquiv ((0 : Fin 2), i2) ≠ finProdFinEquiv ((0 : Fin 2), j2) := by
            intro h; exact h2 (congr_arg Prod.snd (finProdFinEquiv.injective h))
          simp [Matrix.diagonal_apply_ne _ h2, Matrix.diagonal_apply_ne _ hne]
      · have he : eD (Dblk 1 1) = 1 := by simp [Dblk]
        rw [he]
        by_cases h2 : i2 = j2
        · subst h2
          have hne : finProdFinEquiv ((1 : Fin 2), i2) ≠ finProdFinEquiv ((0 : Fin 2), ⟨0, hm⟩) := by
            intro h
            have := congr_arg Prod.fst (finProdFinEquiv.injective h)
            exact one_ne_zero this
          simp [hne]
        · have hne : finProdFinEquiv ((1 : Fin 2), i2) ≠ finProdFinEquiv ((1 : Fin 2), j2) := by
            intro h; exact h2 (congr_arg Prod.snd (finProdFinEquiv.injective h))
          simp [Matrix.one_apply_ne h2, Matrix.diagonal_apply_ne _ hne]
    · have hzero : Dblk i1 j1 = 0 := Matrix.diagonal_apply_ne _ h1
      rw [hzero, map_zero]
      have hne : finProdFinEquiv (i1, i2) ≠ finProdFinEquiv (j1, j2) := by
        intro h; exact h1 (congr_arg Prod.fst (finProdFinEquiv.injective h))
      simp [Matrix.diagonal_apply_ne _ hne]
  have hφ_det : ∀ X : Matrix (Fin 2) (Fin 2) A,
      (φ (e₂ X)).det = (s₂ (Algebra.TensorProduct.includeRight (R := F) (A := Kbar) X)).det := by
    intro X
    change (Matrix.reindexAlgEquiv Kbar Kbar finProdFinEquiv
      (s₂ (Algebra.TensorProduct.includeRight (R := F) (A := Kbar) (e₂.symm (e₂ X))))).det = _
    rw [e₂.symm_apply_apply]
    exact Matrix.det_reindex_self finProdFinEquiv _
  have hM_eq : (s₂ (Algebra.TensorProduct.includeRight (R := F) (A := Kbar) (M : Matrix (Fin 2) (Fin 2) A))).det =
      (s₂ (Algebra.TensorProduct.includeRight (R := F) (A := Kbar) Dblk)).det := by
    rw [← hφ_det (M : Matrix (Fin 2) (Fin 2) A), ← hφ_det Dblk, hDblk]
    exact hu
  rw [← hs₂_apply (M : Matrix (Fin 2) (Fin 2) A), hM_eq, hs₂_apply Dblk]
  let eqSum : Fin n ⊕ Fin n ≃ Fin 2 × Fin n :=
    { toFun := fun s => s.elim (fun i => (0, i)) (fun i => (1, i))
      invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      left_inv := fun s => by cases s <;> simp
      right_inv := fun ⟨k, i⟩ => by fin_cases k <;> simp }
  rw [← Matrix.det_reindex_self eqSum.symm]
  have hblk : Matrix.reindex eqSum.symm eqSum.symm
      (nonCommCompAlgEquiv (Fin 2) (Fin n) Kbar Kbar
        (Dblk.map (fun x => sA (Algebra.TensorProduct.includeRight (R := F) (A := Kbar) x)))) =
      Matrix.fromBlocks (sA (Algebra.TensorProduct.includeRight (R := F) (A := Kbar) (a : A))) 0 0 1 := by
    have hs1 : sA ((1 : Kbar) ⊗ₜ[F] (1 : A)) = 1 := map_one sA
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [eqSum, Dblk, Matrix.fromBlocks, Matrix.reindex_apply, Matrix.submatrix_apply, hs1]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rfl

/-- Cancel base change `K ⊗[E] (E ⊗[F] A) ≃ₐ[K] K ⊗[F] A`. -/
noncomputable def cancelBaseChangeAlgEquiv (F E K A : Type*) [CommRing F] [CommRing E] [CommRing K]
    [Ring A] [Algebra F E] [Algebra F K] [Algebra E K] [IsScalarTower F E K] [Algebra F A] :
    (K ⊗[E] (E ⊗[F] A)) ≃ₐ[K] (K ⊗[F] A) := by
  let toF₀ : (E ⊗[F] A) →ₐ[F] (K ⊗[F] A) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft (R := F) (S := F) (A := K) (B := A)).comp
        (IsScalarTower.toAlgHom F E K))
      (Algebra.TensorProduct.includeRight (R := F) (A := K) (B := A))
      (fun e a => by
        unfold Commute SemiconjBy
        simp [Algebra.TensorProduct.tmul_mul_tmul])
  let toF : (E ⊗[F] A) →ₐ[E] (K ⊗[F] A) :=
    { toF₀ with
      commutes' := fun e => by
        change toF₀ (e ⊗ₜ[F] 1) = (algebraMap E K e) ⊗ₜ[F] (1 : A)
        simp [toF₀] }
  let inclK : K →ₐ[E] (K ⊗[F] A) :=
    { toFun := fun k => k ⊗ₜ[F] (1 : A)
      map_one' := rfl
      map_mul' := fun k1 k2 => by simp [Algebra.TensorProduct.tmul_mul_tmul]
      map_zero' := by simp
      map_add' := fun k1 k2 => by simp [TensorProduct.add_tmul]
      commutes' := fun e => rfl }
  let fwd₀ : (K ⊗[E] (E ⊗[F] A)) →ₐ[E] (K ⊗[F] A) :=
    Algebra.TensorProduct.lift inclK toF (fun k x => by
      unfold Commute SemiconjBy
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul e a =>
        have ht : toF (e ⊗ₜ[F] a) = (algebraMap E K e) ⊗ₜ[F] a := by
          simp [toF, toF₀, Algebra.TensorProduct.tmul_mul_tmul]
        rw [ht]
        change (k ⊗ₜ[F] (1 : A)) * ((algebraMap E K e) ⊗ₜ[F] a) =
          ((algebraMap E K e) ⊗ₜ[F] a) * (k ⊗ₜ[F] (1 : A))
        simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
      | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy])
  let fwd : (K ⊗[E] (E ⊗[F] A)) →ₐ[K] (K ⊗[F] A) :=
    { fwd₀ with
      commutes' := fun k => by
        change fwd₀ (k ⊗ₜ[E] 1) = k ⊗ₜ[F] (1 : A)
        simp only [fwd₀, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  let inv₀ : (K ⊗[F] A) →ₐ[F] (K ⊗[E] (E ⊗[F] A)) :=
    Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft (R := E) (S := F) (A := K) (B := E ⊗[F] A))
      ((Algebra.TensorProduct.includeRight (R := E) (A := K) (B := E ⊗[F] A)).restrictScalars F
        |>.comp (Algebra.TensorProduct.includeRight (R := F) (A := E) (B := A)))
      (fun k a => by
        unfold Commute SemiconjBy
        simp [Algebra.TensorProduct.tmul_mul_tmul])
  let inv : (K ⊗[F] A) →ₐ[K] (K ⊗[E] (E ⊗[F] A)) :=
    { inv₀ with
      commutes' := fun k => by
        change inv₀ (k ⊗ₜ[F] 1) = k ⊗ₜ[E] (1 : E ⊗[F] A)
        simp [inv₀]; rfl }
  exact AlgEquiv.ofAlgHom fwd inv
    (by
      apply Algebra.TensorProduct.ext'
      intro k a
      change fwd (inv (k ⊗ₜ[F] a)) = k ⊗ₜ[F] a
      have hinv : inv (k ⊗ₜ[F] a) = k ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a) := by
        change inv₀ (k ⊗ₜ[F] a) = _
        simp [inv₀, Algebra.TensorProduct.tmul_mul_tmul]
      rw [hinv]
      change fwd₀ (k ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a)) = k ⊗ₜ[F] a
      simp only [fwd₀, Algebra.TensorProduct.lift_tmul]
      have h1 : inclK k = k ⊗ₜ[F] (1 : A) := rfl
      have h2 : toF ((1 : E) ⊗ₜ[F] a) = (1 : K) ⊗ₜ[F] a := by
        change toF₀ ((1 : E) ⊗ₜ[F] a) = _
        simp [toF₀]
      rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    (by
      apply Algebra.TensorProduct.ext'
      intro k x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul e a =>
        change inv (fwd (k ⊗ₜ[E] (e ⊗ₜ[F] a))) = k ⊗ₜ[E] (e ⊗ₜ[F] a)
        have h1 : fwd (k ⊗ₜ[E] (e ⊗ₜ[F] a)) = (k * algebraMap E K e) ⊗ₜ[F] a := by
          change fwd₀ (k ⊗ₜ[E] (e ⊗ₜ[F] a)) = _
          simp only [fwd₀, Algebra.TensorProduct.lift_tmul]
          have hi : inclK k = k ⊗ₜ[F] (1 : A) := rfl
          have ht : toF (e ⊗ₜ[F] a) = algebraMap E K e ⊗ₜ[F] a := by
            change toF₀ (e ⊗ₜ[F] a) = _
            simp [toF₀, Algebra.TensorProduct.tmul_mul_tmul]
          rw [hi, ht, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [h1]
        have h2 : inv ((k * algebraMap E K e) ⊗ₜ[F] a) =
            (k * algebraMap E K e) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a) := by
          change inv₀ _ = _
          simp [inv₀, Algebra.TensorProduct.tmul_mul_tmul]
        rw [h2]
        have hsmul : (k * algebraMap E K e) = e • k := by
          rw [Algebra.smul_def, mul_comm]
        rw [hsmul, TensorProduct.smul_tmul]
        congr 1
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy => simp [TensorProduct.tmul_add, map_add, hx, hy])

private lemma scalar_commute_matrix {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (M : Matrix (Fin n) (Fin n) K) :
    Commute (Matrix.scalar (Fin n) c) M := by
  unfold Commute SemiconjBy
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

private lemma scalar_mul_eq_smul {K : Type*} [CommRing K] {n : ℕ} (c : K)
    (M : Matrix (Fin n) (Fin n) K) :
    Matrix.scalar (Fin n) c * M = c • M := by
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_mul]

/-- **The Quadratic Norm Principle**:
If `u` is a reduced norm from `QuadExtField F d hd ⊗[F] A`, then `QuadExtField.norm u`
is a reduced norm from `A`. -/
theorem isReducedNorm_quadExt_norm {F A D : Type u} [Field F] [Ring A] [Algebra F A]
    [DivisionRing D] [Algebra F D]
    (h2 : (2 : F) ≠ 0) (d : F) (hd : ∀ x : F, x ^ 2 ≠ d)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (eD : A ≃ₐ[F] Matrix (Fin m) (Fin m) D)
    (sA : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (sE : (AlgebraicClosure (QuadExtField F d hd) ⊗[QuadExtField F d hd]
        (QuadExtField F d hd ⊗[F] A)) ≃ₐ[AlgebraicClosure (QuadExtField F d hd)]
      Matrix (Fin n) (Fin n) (AlgebraicClosure (QuadExtField F d hd)))
    (u : (QuadExtField F d hd)ˣ) :
    IsReducedNorm (F := QuadExtField F d hd) (A := QuadExtField F d hd ⊗[F] A) sE u →
    IsReducedNorm sA (Units.mk0 (QuadExtField.norm (u : QuadExtField F d hd))
      (QuadExtField.norm_ne_zero u.ne_zero)) := by
  rintro ⟨z, hz⟩
  let E := QuadExtField F d hd
  let Kbar := AlgebraicClosure F
  let fE : QuadExtField F d hd →ₐ[F] Matrix (Fin 2) (Fin 2) A :=
    { toFun := fun q => !![algebraMap F A (QuadExtField.re q), algebraMap F A (d * QuadExtField.im q);
                           algebraMap F A (QuadExtField.im q), algebraMap F A (QuadExtField.re q)]
      map_one' := Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩)
      map_mul' := fun a b => by
        refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
          Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, QuadExtField.mul_re, QuadExtField.mul_im] <;>
          rw [← map_mul, ← map_mul, ← map_add] <;> congr 1 <;> ring
      map_zero' := Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩)
      map_add' := fun a b => by
        refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
          Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
          simp [mul_add]
      commutes' := fun x => by
        refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
          Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
          simp [Matrix.algebraMap_matrix_apply] }
  let fA : A →ₐ[F] Matrix (Fin 2) (Fin 2) A :=
    { toFun := Matrix.scalar (Fin 2)
      map_one' := by simp
      map_mul' := fun a b => by simp
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun x => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply, Matrix.algebraMap_matrix_apply] }
  let M2Embed : (E ⊗[F] A) →ₐ[F] Matrix (Fin 2) (Fin 2) A :=
    Algebra.TensorProduct.lift fE fA (fun q a => by
      unfold Commute SemiconjBy
      have hfA : fA a = Matrix.scalar (Fin 2) a := rfl
      rw [hfA]
      have hcomm : ∀ c : F, algebraMap F A c * a = a * algebraMap F A c :=
        fun c => Algebra.commutes c a
      refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
        simp [fE, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] <;>
        first | exact hcomm _ | (rw [← map_mul]; exact hcomm _))
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Kbar d) (by decide : 0 < 2)
  have hd_ne : d ≠ 0 := fun h0 => hd 0 (by simp [h0])
  have hδ_ne : δ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hδ
    exact hd_ne ((algebraMap F Kbar).injective (by simpa using hδ.symm))
  have h2K : (2 : Kbar) ≠ 0 := by
    intro h
    apply h2
    exact (algebraMap F Kbar).injective (by rw [map_ofNat, map_zero]; exact h)
  have h2inv : (2 : Kbar)⁻¹ + (2 : Kbar)⁻¹ = 1 := by
    rw [← two_mul, mul_inv_cancel₀ h2K]
  have hδinv : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ_ne
  let σp : E →ₐ[F] Kbar := QuadExtField.toAlgHomOfSq δ hδ
  let σm : E →ₐ[F] Kbar := QuadExtField.toAlgHomOfSq (-δ) (by simpa using hδ)
  have hdet_of_emb : ∀ (σ : E →ₐ[F] Kbar),
      (Algebra.TensorProduct.lift
        ((Matrix.scalarAlgHom (Fin n) F).comp σ)
        ((sA.toAlgHom.restrictScalars F).comp
          (Algebra.TensorProduct.includeRight (R := F) (A := Kbar)))
        (fun q a => scalar_commute_matrix (σ q) _) (z : E ⊗[F] A)).det = σ (u : E) := by
    intro σ
    letI : Algebra E Kbar := σ.toRingHom.toAlgebra
    have : IsScalarTower F E Kbar :=
      IsScalarTower.of_algebraMap_eq (fun x => by
        change algebraMap F Kbar x = σ (algebraMap F E x)
        exact (σ.commutes x).symm)
    have : Algebra.IsAlgebraic E Kbar := Algebra.IsAlgebraic.tower_top (K := F) E
    have : IsAlgClosure E Kbar := ⟨inferInstance, inferInstance⟩
    let τ : AlgebraicClosure E ≃ₐ[E] Kbar := IsAlgClosure.equiv E (AlgebraicClosure E) Kbar
    let s1 : (Kbar ⊗[E] (E ⊗[F] A)) ≃ₐ[Kbar] Matrix (Fin n) (Fin n) Kbar :=
      (cancelBaseChangeAlgEquiv F E Kbar A).trans sA
    let τTen : (AlgebraicClosure E ⊗[E] (E ⊗[F] A)) ≃ₐ[E] (Kbar ⊗[E] (E ⊗[F] A)) :=
      Algebra.TensorProduct.congr τ AlgEquiv.refl
    let s2 : (Kbar ⊗[E] (E ⊗[F] A)) ≃ₐ[Kbar] Matrix (Fin n) (Fin n) Kbar :=
      { (τTen.symm.trans ((sE.restrictScalars E).trans τ.mapMatrix)).toRingEquiv with
        commutes' := fun k => by
          change τ.mapMatrix (sE (τTen.symm (k ⊗ₜ[E] 1))) = Matrix.scalar (Fin n) k
          have h1 : τTen.symm (k ⊗ₜ[E] (1 : E ⊗[F] A)) = τ.symm k ⊗ₜ[E] 1 := by
            simp [τTen]
          rw [h1]
          have h2 : sE (τ.symm k ⊗ₜ[E] (1 : E ⊗[F] A)) = Matrix.scalar (Fin n) (τ.symm k) :=
            sE.commutes (τ.symm k)
          rw [h2]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.scalar_apply]
          · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij] }
    have hs1_eq : ∀ w : E ⊗[F] A,
        s1 (Algebra.TensorProduct.includeRight (R := E) (A := Kbar) w) =
        Algebra.TensorProduct.lift
          ((Matrix.scalarAlgHom (Fin n) F).comp σ)
          ((sA.toAlgHom.restrictScalars F).comp
            (Algebra.TensorProduct.includeRight (R := F) (A := Kbar)))
          (fun q a => scalar_commute_matrix (σ q) _) w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul q a =>
        change sA (cancelBaseChangeAlgEquiv F E Kbar A (1 ⊗ₜ[E] (q ⊗ₜ[F] a))) =
          Matrix.scalar (Fin n) (σ q) * sA (1 ⊗ₜ[F] a)
        have hc : cancelBaseChangeAlgEquiv F E Kbar A (1 ⊗ₜ[E] (q ⊗ₜ[F] a)) = (σ q) ⊗ₜ[F] a := by
          simp [cancelBaseChangeAlgEquiv, Algebra.TensorProduct.tmul_mul_tmul]
          rfl
        rw [hc]
        have hsm : (σ q) ⊗ₜ[F] a = (σ q) • ((1 : Kbar) ⊗ₜ[F] a) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsm, map_smul, scalar_mul_eq_smul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    rw [← hs1_eq (z : E ⊗[F] A)]
    have hsimp : (s2.symm.trans s1) (s2 (Algebra.TensorProduct.includeRight (R := E) (A := Kbar) (z : E ⊗[F] A))) =
        s1 (Algebra.TensorProduct.includeRight (R := E) (A := Kbar) (z : E ⊗[F] A)) := by
      simp
    have hdet12 : (s1 (Algebra.TensorProduct.includeRight (R := E) (A := Kbar) (z : E ⊗[F] A))).det =
        (s2 (Algebra.TensorProduct.includeRight (R := E) (A := Kbar) (z : E ⊗[F] A))).det := by
      rw [← hsimp]
      exact algEquiv_matrix_det hn (s2.symm.trans s1) _
    rw [hdet12]
    have hs2_z : s2 (Algebra.TensorProduct.includeRight (R := E) (A := Kbar) (z : E ⊗[F] A)) =
        τ.mapMatrix (sE (Algebra.TensorProduct.includeRight (R := E) (A := AlgebraicClosure E) (z : E ⊗[F] A))) := by
      change τ.mapMatrix (sE (τTen.symm (1 ⊗ₜ[E] (z : E ⊗[F] A)))) = _
      have : τTen.symm (1 ⊗ₜ[E] (z : E ⊗[F] A)) = 1 ⊗ₜ[E] (z : E ⊗[F] A) := by
        simp [τTen]
      rw [this]; rfl
    rw [hs2_z]
    change (τ.toRingHom.mapMatrix (sE (Algebra.TensorProduct.includeRight (R := E)
      (A := AlgebraicClosure E) (z : E ⊗[F] A)))).det = σ (u : E)
    rw [← RingHom.map_det]
    change τ (reducedNormInClosure E (E ⊗[F] A) sE z) = σ (u : E)
    rw [hz]
    exact τ.commutes (u : E)
  let Ψp := Algebra.TensorProduct.lift
    ((Matrix.scalarAlgHom (Fin n) F).comp σp)
    ((sA.toAlgHom.restrictScalars F).comp
      (Algebra.TensorProduct.includeRight (R := F) (A := Kbar)))
    (fun q a => scalar_commute_matrix (σp q) _)
  let Ψm := Algebra.TensorProduct.lift
    ((Matrix.scalarAlgHom (Fin n) F).comp σm)
    ((sA.toAlgHom.restrictScalars F).comp
      (Algebra.TensorProduct.includeRight (R := F) (A := Kbar)))
    (fun q a => scalar_commute_matrix (σm q) _)
  let Φ : (E ⊗[F] A) →ₐ[F] Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) Kbar) :=
    ((sA.toAlgHom.restrictScalars F).comp
      (Algebra.TensorProduct.includeRight (R := F) (A := Kbar))).mapMatrix.comp M2Embed
  let P : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) Kbar) :=
    !![1, 1; Matrix.scalar (Fin n) δ⁻¹, Matrix.scalar (Fin n) (-δ⁻¹)]
  let Pinv : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) Kbar) :=
    !![Matrix.scalar (Fin n) (2 : Kbar)⁻¹, Matrix.scalar (Fin n) ((2 : Kbar)⁻¹ * δ);
       Matrix.scalar (Fin n) (2 : Kbar)⁻¹, Matrix.scalar (Fin n) (-((2 : Kbar)⁻¹ * δ))]
  -- Pure scalar `2 × 2` identities in `Kbar` (instant, zero heartbeat cost!).
  have hS00 : (2 : Kbar)⁻¹ * 1 + ((2 : Kbar)⁻¹ * δ) * δ⁻¹ = 1 := by
    calc (2 : Kbar)⁻¹ * 1 + ((2 : Kbar)⁻¹ * δ) * δ⁻¹
        = (2 : Kbar)⁻¹ + (2 : Kbar)⁻¹ * (δ * δ⁻¹) := by ring
      _ = (2 : Kbar)⁻¹ + (2 : Kbar)⁻¹ := by rw [hδinv, mul_one]
      _ = 1 := h2inv
  have hS01 : (2 : Kbar)⁻¹ * 1 + ((2 : Kbar)⁻¹ * δ) * (-δ⁻¹) = 0 := by
    calc (2 : Kbar)⁻¹ * 1 + ((2 : Kbar)⁻¹ * δ) * (-δ⁻¹)
        = (2 : Kbar)⁻¹ - (2 : Kbar)⁻¹ * (δ * δ⁻¹) := by ring
      _ = 0 := by rw [hδinv]; ring
  have hS10 : (2 : Kbar)⁻¹ * 1 + (-((2 : Kbar)⁻¹ * δ)) * δ⁻¹ = 0 := by
    calc (2 : Kbar)⁻¹ * 1 + (-((2 : Kbar)⁻¹ * δ)) * δ⁻¹
        = (2 : Kbar)⁻¹ - (2 : Kbar)⁻¹ * (δ * δ⁻¹) := by ring
      _ = 0 := by rw [hδinv]; ring
  have hS11 : (2 : Kbar)⁻¹ * 1 + (-((2 : Kbar)⁻¹ * δ)) * (-δ⁻¹) = 1 := by
    calc (2 : Kbar)⁻¹ * 1 + (-((2 : Kbar)⁻¹ * δ)) * (-δ⁻¹)
        = (2 : Kbar)⁻¹ + (2 : Kbar)⁻¹ * (δ * δ⁻¹) := by ring
      _ = (2 : Kbar)⁻¹ + (2 : Kbar)⁻¹ := by rw [hδinv, mul_one]
      _ = 1 := h2inv
  have hPinvP : Pinv * P = 1 := by
    have h1 : (1 : Matrix (Fin n) (Fin n) Kbar) = Matrix.scalar (Fin n) 1 := by simp
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    · simp only [Pinv, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
      rw [h1, ← map_mul, ← map_mul, ← map_add, hS00, map_one]
    · simp only [Pinv, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      rw [h1, ← map_mul, ← map_mul, ← map_add, hS01, map_zero]
    · simp only [Pinv, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [h1, ← map_mul, ← map_mul, ← map_add, hS10, map_zero]
    · simp only [Pinv, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq]
      rw [h1, ← map_mul, ← map_mul, ← map_add, hS11, map_one]
  have hdiag : ∀ w : E ⊗[F] A, Pinv * Φ w * P = !![Ψp w, 0; 0, Ψm w] := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, Matrix.mul_zero, Matrix.zero_mul, map_zero, map_zero]
      refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)
    | add x y hx hy =>
      rw [map_add, Matrix.mul_add, Matrix.add_mul, hx, hy, map_add, map_add]
      refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, rfl⟩⟩)
    | tmul q a =>
      let B : Matrix (Fin n) (Fin n) Kbar := sA (1 ⊗ₜ[F] a)
      let r := algebraMap F Kbar (QuadExtField.re q)
      let t := algebraMap F Kbar (QuadExtField.im q)
      have hdt : algebraMap F Kbar (d * QuadExtField.im q) = δ ^ 2 * t := by
        rw [map_mul, ← hδ]
      have hsc : ∀ c : F, sA ((1 : Kbar) ⊗ₜ[F] algebraMap F A c) =
          Matrix.scalar (Fin n) (algebraMap F Kbar c) := fun c => by
        have : ((1 : Kbar) ⊗ₜ[F] algebraMap F A c) = algebraMap F Kbar c ⊗ₜ[F] (1 : A) := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            Algebra.smul_def, mul_one]
        rw [this]
        exact sA.commutes (algebraMap F Kbar c)
      have hΦ_entry : ∀ c : F, sA ((1 : Kbar) ⊗ₜ[F] (algebraMap F A c * a)) =
          Matrix.scalar (Fin n) (algebraMap F Kbar c) * B := fun c => by
        have htm : (1 : Kbar) ⊗ₜ[F] (algebraMap F A c * a) =
            ((1 : Kbar) ⊗ₜ[F] algebraMap F A c) * ((1 : Kbar) ⊗ₜ[F] a) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [htm, map_mul, hsc]
      have hΦ : Φ (q ⊗ₜ[F] a) =
          !![Matrix.scalar (Fin n) r * B, Matrix.scalar (Fin n) (δ ^ 2 * t) * B;
             Matrix.scalar (Fin n) t * B, Matrix.scalar (Fin n) r * B] := by
        have hM2 : M2Embed (q ⊗ₜ[F] a) =
            !![algebraMap F A (QuadExtField.re q) * a, algebraMap F A (d * QuadExtField.im q) * a;
               algebraMap F A (QuadExtField.im q) * a, algebraMap F A (QuadExtField.re q) * a] := by
          simp only [M2Embed, Algebra.TensorProduct.lift_tmul]
          have hfA : fA a = Matrix.scalar (Fin 2) a := rfl
          rw [hfA]
          refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
            simp [fE, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
        refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
          (change sA ((1 : Kbar) ⊗ₜ[F] (M2Embed (q ⊗ₜ[F] a) _ _)) = _; rw [hM2])
        · simpa [r] using hΦ_entry (QuadExtField.re q)
        · simpa [hdt] using hΦ_entry (d * QuadExtField.im q)
        · simpa [t] using hΦ_entry (QuadExtField.im q)
        · simpa [r] using hΦ_entry (QuadExtField.re q)
      have hΨp : Ψp (q ⊗ₜ[F] a) = Matrix.scalar (Fin n) (r + δ * t) * B := by
        change Matrix.scalar (Fin n) (σp q) * B = _
        rw [show σp q = r + δ * t from QuadExtField.toAlgHomOfSq_apply δ hδ q]
      have hΨm : Ψm (q ⊗ₜ[F] a) = Matrix.scalar (Fin n) (r + (-δ) * t) * B := by
        change Matrix.scalar (Fin n) (σm q) * B = _
        rw [show σm q = r + (-δ) * t from QuadExtField.toAlgHomOfSq_apply (-δ) (by simpa using hδ) q]
      have hD00 : ((2 : Kbar)⁻¹ * r + ((2 : Kbar)⁻¹ * δ) * t) +
          ((2 : Kbar)⁻¹ * (δ ^ 2 * t) + ((2 : Kbar)⁻¹ * δ) * r) * δ⁻¹ = r + δ * t := by
        calc ((2 : Kbar)⁻¹ * r + ((2 : Kbar)⁻¹ * δ) * t) +
              ((2 : Kbar)⁻¹ * (δ ^ 2 * t) + ((2 : Kbar)⁻¹ * δ) * r) * δ⁻¹
            = (2 : Kbar)⁻¹ * r + (2 : Kbar)⁻¹ * (δ * δ⁻¹) * r +
              (2 : Kbar)⁻¹ * δ * t + (2 : Kbar)⁻¹ * δ * (δ * δ⁻¹) * t := by ring
          _ = ((2 : Kbar)⁻¹ + (2 : Kbar)⁻¹) * (r + δ * t) := by rw [hδinv]; ring
          _ = r + δ * t := by rw [h2inv, one_mul]
      have hD01 : ((2 : Kbar)⁻¹ * r + ((2 : Kbar)⁻¹ * δ) * t) +
          ((2 : Kbar)⁻¹ * (δ ^ 2 * t) + ((2 : Kbar)⁻¹ * δ) * r) * (-δ⁻¹) = 0 := by
        calc ((2 : Kbar)⁻¹ * r + ((2 : Kbar)⁻¹ * δ) * t) +
              ((2 : Kbar)⁻¹ * (δ ^ 2 * t) + ((2 : Kbar)⁻¹ * δ) * r) * (-δ⁻¹)
            = (2 : Kbar)⁻¹ * r - (2 : Kbar)⁻¹ * (δ * δ⁻¹) * r +
              (2 : Kbar)⁻¹ * δ * t - (2 : Kbar)⁻¹ * δ * (δ * δ⁻¹) * t := by ring
          _ = 0 := by rw [hδinv]; ring
      have hD10 : ((2 : Kbar)⁻¹ * r + (-((2 : Kbar)⁻¹ * δ)) * t) +
          ((2 : Kbar)⁻¹ * (δ ^ 2 * t) + (-((2 : Kbar)⁻¹ * δ)) * r) * δ⁻¹ = 0 := by
        calc ((2 : Kbar)⁻¹ * r + (-((2 : Kbar)⁻¹ * δ)) * t) +
              ((2 : Kbar)⁻¹ * (δ ^ 2 * t) + (-((2 : Kbar)⁻¹ * δ)) * r) * δ⁻¹
            = (2 : Kbar)⁻¹ * r - (2 : Kbar)⁻¹ * (δ * δ⁻¹) * r -
              (2 : Kbar)⁻¹ * δ * t + (2 : Kbar)⁻¹ * δ * (δ * δ⁻¹) * t := by ring
          _ = 0 := by rw [hδinv]; ring
      have hD11 : ((2 : Kbar)⁻¹ * r + (-((2 : Kbar)⁻¹ * δ)) * t) +
          ((2 : Kbar)⁻¹ * (δ ^ 2 * t) + (-((2 : Kbar)⁻¹ * δ)) * r) * (-δ⁻¹) = r + (-δ) * t := by
        calc ((2 : Kbar)⁻¹ * r + (-((2 : Kbar)⁻¹ * δ)) * t) +
              ((2 : Kbar)⁻¹ * (δ ^ 2 * t) + (-((2 : Kbar)⁻¹ * δ)) * r) * (-δ⁻¹)
            = (2 : Kbar)⁻¹ * r + (2 : Kbar)⁻¹ * (δ * δ⁻¹) * r -
              (2 : Kbar)⁻¹ * δ * t - (2 : Kbar)⁻¹ * δ * (δ * δ⁻¹) * t := by ring
          _ = ((2 : Kbar)⁻¹ + (2 : Kbar)⁻¹) * (r + (-δ) * t) := by rw [hδinv]; ring
          _ = r + (-δ) * t := by rw [h2inv, one_mul]
      have hsc_comm : ∀ c : Kbar, B * Matrix.scalar (Fin n) c = Matrix.scalar (Fin n) c * B :=
        fun c => (scalar_commute_matrix c B).symm
      rw [hΦ, hΨp, hΨm]
      have hstep : ∀ a1 a2 c1 c2 c3 c4 e : Kbar,
          (Matrix.scalar (Fin n) a1 * (Matrix.scalar (Fin n) c1 * B) +
            Matrix.scalar (Fin n) a2 * (Matrix.scalar (Fin n) c2 * B)) * 1 +
          (Matrix.scalar (Fin n) a1 * (Matrix.scalar (Fin n) c3 * B) +
            Matrix.scalar (Fin n) a2 * (Matrix.scalar (Fin n) c4 * B)) * Matrix.scalar (Fin n) e =
          Matrix.scalar (Fin n) ((a1 * c1 + a2 * c2) + (a1 * c3 + a2 * c4) * e) * B := by
        intro a1 a2 c1 c2 c3 c4 e
        rw [Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
          ← Matrix.add_mul, ← Matrix.add_mul, ← map_add, ← map_add,
          Matrix.mul_assoc, hsc_comm e, ← Matrix.mul_assoc, ← map_mul, ← Matrix.add_mul, ← map_add]
      refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
        simp only [Pinv, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · rw [hstep, hD00]
      · rw [hstep, hD01, map_zero, Matrix.zero_mul]
      · rw [hstep, hD10, map_zero, Matrix.zero_mul]
      · rw [hstep, hD11]
  let M : (Matrix (Fin 2) (Fin 2) A)ˣ := Units.map M2Embed.toMonoidHom z
  obtain ⟨a, ha⟩ := exists_unit_of_matrix_two hm eD sA M
  refine ⟨a, ?_⟩
  rw [ha]
  have hΦz : (M : Matrix (Fin 2) (Fin 2) A).map (fun x =>
      sA (Algebra.TensorProduct.includeRight (R := F) (A := Kbar) x)) = Φ (z : E ⊗[F] A) := rfl
  rw [hΦz]
  let C := nonCommCompAlgEquiv (Fin 2) (Fin n) Kbar Kbar
  have hCdet : (C (Pinv * Φ (z : E ⊗[F] A) * P)).det = (C (Φ (z : E ⊗[F] A))).det := by
    rw [map_mul, map_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      ← map_mul, hPinvP, map_one, Matrix.det_one, one_mul]
  rw [← hCdet, hdiag (z : E ⊗[F] A)]
  let eqSum : Fin n ⊕ Fin n ≃ Fin 2 × Fin n :=
    { toFun := fun s => s.elim (fun i => (0, i)) (fun i => (1, i))
      invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
      left_inv := fun s => by cases s <;> simp
      right_inv := fun ⟨k, i⟩ => by fin_cases k <;> simp }
  rw [← Matrix.det_reindex_self eqSum.symm]
  have hblk : Matrix.reindex eqSum.symm eqSum.symm (C !![Ψp (z : E ⊗[F] A), 0; 0, Ψm (z : E ⊗[F] A)]) =
      Matrix.fromBlocks (Ψp (z : E ⊗[F] A)) 0 0 (Ψm (z : E ⊗[F] A)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [C, eqSum, Matrix.fromBlocks, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, hdet_of_emb σp, hdet_of_emb σm]
  change (algebraMap F Kbar (QuadExtField.re (u : E)) + δ * algebraMap F Kbar (QuadExtField.im (u : E))) *
      (algebraMap F Kbar (QuadExtField.re (u : E)) + (-δ) * algebraMap F Kbar (QuadExtField.im (u : E))) =
      algebraMap F Kbar (QuadExtField.re (u : E) * QuadExtField.re (u : E) -
        d * QuadExtField.im (u : E) * QuadExtField.im (u : E))
  simp only [map_sub, map_mul, ← hδ]
  ring

end QuadraticNormPrinciple

/-! ### Section 4: Quaternion Algebras and Splitting under I3Vanishes -/

section QuaternionSplitting

/-- The reduced norm (norm form) on a quaternion algebra `QuaternionAlgebra F a 0 c`. -/
def quatNorm {F : Type*} [CommRing F] (a c : F) (q : QuaternionAlgebra F a 0 c) : F :=
  q.re ^ 2 - a * q.imI ^ 2 - c * q.imJ ^ 2 + a * c * q.imK ^ 2

lemma quatNorm_mul {F : Type*} [CommRing F] (a c : F) (x y : QuaternionAlgebra F a 0 c) :
    quatNorm a c (x * y) = quatNorm a c x * quatNorm a c y := by
  simp only [quatNorm, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

lemma quatNorm_star {F : Type*} [CommRing F] (a c : F) (x : QuaternionAlgebra F a 0 c) :
    quatNorm a c (star x) = quatNorm a c x := by
  simp only [quatNorm, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

lemma quatNorm_smul {F : Type*} [CommRing F] (a c r : F) (x : QuaternionAlgebra F a 0 c) :
    quatNorm a c (r • x) = r ^ 2 * quatNorm a c x := by
  simp only [quatNorm, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
  ring

lemma star_mul_self_eq_quatNorm {F : Type*} [CommRing F] (a c : F)
    (x : QuaternionAlgebra F a 0 c) :
    star x * x = algebraMap F (QuaternionAlgebra F a 0 c) (quatNorm a c x) := by
  ext <;> simp [quatNorm, QuaternionAlgebra.algebraMap_eq] <;> ring

lemma quat_isCentral {F : Type*} [Field F] {a c : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) :
    Algebra.IsCentral F (QuaternionAlgebra F a 0 c) where
  out x hx := by
    rw [Subalgebra.mem_center_iff] at hx
    have hi := hx (⟨0, 1, 0, 0⟩ : QuaternionAlgebra F a 0 c)
    have hj := hx (⟨0, 0, 1, 0⟩ : QuaternionAlgebra F a 0 c)
    have hiJ : (⟨0, 1, 0, 0⟩ * x : QuaternionAlgebra F a 0 c).imJ = (x * ⟨0, 1, 0, 0⟩).imJ :=
      congrArg QuaternionAlgebra.imJ hi
    have hiK : (⟨0, 1, 0, 0⟩ * x : QuaternionAlgebra F a 0 c).imK = (x * ⟨0, 1, 0, 0⟩).imK :=
      congrArg QuaternionAlgebra.imK hi
    have hjK : (⟨0, 0, 1, 0⟩ * x : QuaternionAlgebra F a 0 c).imK = (x * ⟨0, 0, 1, 0⟩).imK :=
      congrArg QuaternionAlgebra.imK hj
    simp only [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, zero_mul, mul_zero,
      one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub] at hiJ hiK hjK
    have hxK : x.imK = 0 := by
      have h : (2 : F) * a * x.imK = 0 := by linear_combination hiJ
      rcases mul_eq_zero.mp h with h2a | hK
      · rcases mul_eq_zero.mp h2a with h20 | ha0
        · exact absurd h20 h2
        · exact absurd ha0 ha
      · exact hK
    have hxJ : x.imJ = 0 := by
      have h : (2 : F) * x.imJ = 0 := by linear_combination hiK
      exact (mul_eq_zero.mp h).resolve_left h2
    have hxI : x.imI = 0 := by
      have h : (2 : F) * x.imI = 0 := by linear_combination -hjK
      exact (mul_eq_zero.mp h).resolve_left h2
    rw [Algebra.mem_bot]
    refine ⟨x.re, ?_⟩
    ext <;> simp [QuaternionAlgebra.algebraMap_eq, hxI, hxJ, hxK]

lemma quat_isSimple {F : Type*} [Field F] {a c : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) :
    IsSimpleRing (QuaternionAlgebra F a 0 c) := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hac : a * c ≠ 0 := mul_ne_zero ha hc
    let qi : QuaternionAlgebra F a 0 c := ⟨0, 1, 0, 0⟩
    let qii : QuaternionAlgebra F a 0 c := ⟨0, a⁻¹, 0, 0⟩
    let qj : QuaternionAlgebra F a 0 c := ⟨0, 0, 1, 0⟩
    let qjj : QuaternionAlgebra F a 0 c := ⟨0, 0, c⁻¹, 0⟩
    let qk : QuaternionAlgebra F a 0 c := ⟨0, 0, 0, 1⟩
    let qkk : QuaternionAlgebra F a 0 c := ⟨0, 0, 0, -(a * c)⁻¹⟩
    have hre_top : ∀ w : QuaternionAlgebra F a 0 c, w ∈ I → w.re ≠ 0 → I = ⊤ := fun w hw hre => by
      let s : QuaternionAlgebra F a 0 c :=
        w + qi * w * qii + qj * w * qjj + qk * w * qkk
      have hsI : s ∈ I :=
        I.add_mem (I.add_mem (I.add_mem hw
          (I.mul_mem_right _ _ (I.mul_mem_left _ _ hw)))
          (I.mul_mem_right _ _ (I.mul_mem_left _ _ hw)))
          (I.mul_mem_right _ _ (I.mul_mem_left _ _ hw))
      have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
      have hc1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
      have hac1 : a * c * (a * c)⁻¹ = 1 := mul_inv_cancel₀ hac
      have hs_eq : s = algebraMap F (QuaternionAlgebra F a 0 c) (4 * w.re) := by
        ext
        · simp only [s, qi, qii, qj, qjj, qk, qkk, QuaternionAlgebra.re_add,
            QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
            QuaternionAlgebra.imK_mul, QuaternionAlgebra.algebraMap_eq,
            zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
          calc w.re + a * w.re * a⁻¹ + c * w.re * c⁻¹ + -(a * c * w.re * -(a * c)⁻¹)
              = w.re + (a * a⁻¹) * w.re + (c * c⁻¹) * w.re + (a * c * (a * c)⁻¹) * w.re := by ring
            _ = 4 * w.re := by rw [ha1, hc1, hac1]; ring
        · simp only [s, qi, qii, qj, qjj, qk, qkk, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
            QuaternionAlgebra.imK_mul, QuaternionAlgebra.algebraMap_eq,
            zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
          calc w.imI + a * w.imI * a⁻¹ + c * -w.imI * c⁻¹ + -(c * -(a * w.imI) * -(a * c)⁻¹)
              = w.imI + (a * a⁻¹) * w.imI - (c * c⁻¹) * w.imI - (a * c * (a * c)⁻¹) * w.imI := by ring
            _ = 0 := by rw [ha1, hc1, hac1]; ring
        · simp only [s, qi, qii, qj, qjj, qk, qkk, QuaternionAlgebra.imJ_add,
            QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
            QuaternionAlgebra.imK_mul, QuaternionAlgebra.algebraMap_eq,
            zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
          calc w.imJ + -(a * w.imJ * a⁻¹) + c * w.imJ * c⁻¹ + a * (c * w.imJ) * -(a * c)⁻¹
              = w.imJ - (a * a⁻¹) * w.imJ + (c * c⁻¹) * w.imJ - (a * c * (a * c)⁻¹) * w.imJ := by ring
            _ = 0 := by rw [ha1, hc1, hac1]; ring
        · simp only [s, qi, qii, qj, qjj, qk, qkk, QuaternionAlgebra.imK_add,
            QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
            QuaternionAlgebra.imK_mul, QuaternionAlgebra.algebraMap_eq,
            zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub]
          calc w.imK + -(a * w.imK * a⁻¹) + -(c * w.imK) * c⁻¹ + -(a * c * w.imK) * -(a * c)⁻¹
              = w.imK - (a * a⁻¹) * w.imK - (c * c⁻¹) * w.imK + (a * c * (a * c)⁻¹) * w.imK := by ring
            _ = 0 := by rw [ha1, hc1, hac1]; ring
      have h1I : (1 : QuaternionAlgebra F a 0 c) ∈ I := by
        have hmul := I.mul_mem_left (algebraMap F (QuaternionAlgebra F a 0 c) (4 * w.re)⁻¹) s hsI
        rw [hs_eq, ← map_mul, inv_mul_cancel₀ (mul_ne_zero h4 hre), map_one] at hmul
        exact hmul
      exact eq_top_iff.mpr fun x _ => by simpa using I.mul_mem_left x 1 h1I
    obtain ⟨q, hqI, hq0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
    by_cases hre : q.re ≠ 0
    · exact hre_top q hqI hre
    · by_cases hi : q.imI ≠ 0
      · exact hre_top (qi * q) (I.mul_mem_left qi q hqI) (by
          simp [qi]; exact ⟨ha, hi⟩)
      · by_cases hj : q.imJ ≠ 0
        · exact hre_top (qj * q) (I.mul_mem_left qj q hqI) (by
            simp [qj]; exact ⟨hc, hj⟩)
        · by_cases hk : q.imK ≠ 0
          · exact hre_top (qk * q) (I.mul_mem_left qk q hqI) (by
              simp [qk]; exact ⟨⟨ha, hc⟩, hk⟩)
          · push Not at hre hi hj hk
            exact absurd (QuaternionAlgebra.ext hre hi hj hk) hq0

lemma quat_split_of_isotropic {F : Type u} [Field F] {a c : F}
    (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (q : QuaternionAlgebra F a 0 c) (hq : q ≠ 0) (hnorm : quatNorm a c q = 0) :
    Nonempty (QuaternionAlgebra F a 0 c ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
  haveI : IsSimpleRing (QuaternionAlgebra F a 0 c) := quat_isSimple h2 ha hc
  haveI : IsArtinianRing (QuaternionAlgebra F a 0 c) := IsArtinianRing.of_finite F _
  obtain ⟨m, hm, D, _, _, _, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F (QuaternionAlgebra F a 0 c)
  have hdim : 4 = m * m * Module.finrank F D := by
    have h1 : Module.finrank F (QuaternionAlgebra F a 0 c) = 4 :=
      QuaternionAlgebra.finrank_eq_four a 0 c
    have h2' : Module.finrank F (QuaternionAlgebra F a 0 c) =
        Module.finrank F (Matrix (Fin m) (Fin m) D) := e.toLinearEquiv.finrank_eq
    have h3 : Module.finrank F (Matrix (Fin m) (Fin m) D) = m * m * Module.finrank F D := by
      rw [Module.finrank_matrix, Fintype.card_fin]
    omega
  have hm_ne_zero : m ≠ 0 := hm.ne
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    subst hm1
    have hmul0 : star q * q = 0 := by
      rw [star_mul_self_eq_quatNorm, hnorm, map_zero]
    have hstar : star q ≠ 0 := fun h => hq (by simpa using congrArg star h)
    have hM0 : e (star q) * e q = 0 := by rw [← map_mul, hmul0, map_zero]
    have h00 : (e (star q) * e q) 0 0 = 0 := by rw [hM0]; rfl
    simp only [Matrix.mul_apply, Fin.sum_univ_one] at h00
    rcases mul_eq_zero.mp h00 with hL | hR
    · apply hstar
      exact e.injective (by
        rw [map_zero]
        ext i j; fin_cases i; fin_cases j; exact hL)
    · apply hq
      exact e.injective (by
        rw [map_zero]
        ext i j; fin_cases i; fin_cases j; exact hR)
  have hDpos : 0 < Module.finrank F D := Module.finrank_pos
  have hm_ge2 : 2 ≤ m := by omega
  have hm2 : m = 2 := by nlinarith
  have hD1 : Module.finrank F D = 1 := by nlinarith
  subst hm2
  have hbij : Function.Bijective (Algebra.ofId F D) := by
    refine ⟨(algebraMap F D).injective, ?_⟩
    have htop : LinearMap.range (Algebra.linearMap F D) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (algebraMap F D).injective,
        Module.finrank_self, hD1]
    intro d
    have hd : d ∈ LinearMap.range (Algebra.linearMap F D) := htop.symm ▸ Submodule.mem_top
    exact hd
  let eD : F ≃ₐ[F] D := AlgEquiv.ofBijective (Algebra.ofId F D) hbij
  exact ⟨e.trans eD.symm.mapMatrix⟩

/-- Base change of a quaternion algebra along a field/ring extension. -/
noncomputable def quatBaseChangeEquiv (F E : Type*) [CommRing F] [CommRing E] [Algebra F E]
    (a c : F) :
    (E ⊗[F] QuaternionAlgebra F a 0 c) ≃ₐ[E]
      QuaternionAlgebra E (algebraMap F E a) 0 (algebraMap F E c) := by
  let fE : E →ₐ[F] QuaternionAlgebra E (algebraMap F E a) 0 (algebraMap F E c) :=
    { toFun := fun e => ⟨e, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun _ _ => by ext <;> simp
      map_zero' := rfl
      map_add' := fun _ _ => by ext <;> simp
      commutes' := fun _ => rfl }
  let fQ : QuaternionAlgebra F a 0 c →ₐ[F]
      QuaternionAlgebra E (algebraMap F E a) 0 (algebraMap F E c) :=
    { toFun := fun q => ⟨algebraMap F E q.re, algebraMap F E q.imI,
        algebraMap F E q.imJ, algebraMap F E q.imK⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y => by ext <;> simp <;> ring
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp
      commutes' := fun x => by ext <;> simp [QuaternionAlgebra.algebraMap_eq] <;> rfl }
  let fwd : (E ⊗[F] QuaternionAlgebra F a 0 c) →ₐ[F]
      QuaternionAlgebra E (algebraMap F E a) 0 (algebraMap F E c) :=
    Algebra.TensorProduct.lift fE fQ (fun e q => by
      unfold Commute SemiconjBy
      change (⟨e, 0, 0, 0⟩ : QuaternionAlgebra E (algebraMap F E a) 0 (algebraMap F E c)) *
          ⟨algebraMap F E q.re, algebraMap F E q.imI, algebraMap F E q.imJ, algebraMap F E q.imK⟩ =
        ⟨algebraMap F E q.re, algebraMap F E q.imI, algebraMap F E q.imJ, algebraMap F E q.imK⟩ *
          ⟨e, 0, 0, 0⟩
      ext <;> simp <;> ring)
  let fwdE : (E ⊗[F] QuaternionAlgebra F a 0 c) →ₐ[E]
      QuaternionAlgebra E (algebraMap F E a) 0 (algebraMap F E c) :=
    { fwd with
      commutes' := fun e => by
        change fwd (e ⊗ₜ[F] 1) = ⟨e, 0, 0, 0⟩
        simp only [fwd, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  let inv : QuaternionAlgebra E (algebraMap F E a) 0 (algebraMap F E c) →
      (E ⊗[F] QuaternionAlgebra F a 0 c) :=
    fun q =>
      q.re ⊗ₜ[F] (⟨1, 0, 0, 0⟩ : QuaternionAlgebra F a 0 c) +
      q.imI ⊗ₜ[F] ⟨0, 1, 0, 0⟩ +
      q.imJ ⊗ₜ[F] ⟨0, 0, 1, 0⟩ +
      q.imK ⊗ₜ[F] ⟨0, 0, 0, 1⟩
  have hleft : Function.LeftInverse inv fwdE := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp [inv]
    | tmul e q =>
      have hq : q = q.re • (⟨1, 0, 0, 0⟩ : QuaternionAlgebra F a 0 c) +
          q.imI • ⟨0, 1, 0, 0⟩ + q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by
        ext <;> simp
      have hfwd : fwdE (e ⊗ₜ[F] q) =
          ⟨e * algebraMap F E q.re, e * algebraMap F E q.imI,
           e * algebraMap F E q.imJ, e * algebraMap F E q.imK⟩ := by
        change (⟨e, 0, 0, 0⟩ : QuaternionAlgebra E (algebraMap F E a) 0 (algebraMap F E c)) *
          ⟨algebraMap F E q.re, algebraMap F E q.imI, algebraMap F E q.imJ, algebraMap F E q.imK⟩ = _
        ext <;> simp
      have hsm : ∀ (r : F) (x : QuaternionAlgebra F a 0 c),
          (e * algebraMap F E r) ⊗ₜ[F] x = e ⊗ₜ[F] (r • x) := fun r x => by
        rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
      rw [hfwd]
      simp only [inv, hsm, ← TensorProduct.tmul_add, ← hq]
    | add x y hx hy =>
      rw [map_add]
      have hinv_add : ∀ u v, inv (u + v) = inv u + inv v := fun u v => by
        simp only [inv, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
          QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, TensorProduct.add_tmul]
        abel
      rw [hinv_add, hx, hy]
  have hright : Function.RightInverse inv fwdE := fun q => by
    change fwd (inv q) = q
    simp only [inv, map_add, fwd, Algebra.TensorProduct.lift_tmul]
    change (⟨q.re, 0, 0, 0⟩ : QuaternionAlgebra E (algebraMap F E a) 0 (algebraMap F E c)) *
        ⟨algebraMap F E 1, algebraMap F E 0, algebraMap F E 0, algebraMap F E 0⟩ +
      ⟨q.imI, 0, 0, 0⟩ * ⟨algebraMap F E 0, algebraMap F E 1, algebraMap F E 0, algebraMap F E 0⟩ +
      ⟨q.imJ, 0, 0, 0⟩ * ⟨algebraMap F E 0, algebraMap F E 0, algebraMap F E 1, algebraMap F E 0⟩ +
      ⟨q.imK, 0, 0, 0⟩ * ⟨algebraMap F E 0, algebraMap F E 0, algebraMap F E 0, algebraMap F E 1⟩ = q
    ext <;> simp
  exact AlgEquiv.ofBijective fwdE ⟨hleft.injective, hright.surjective⟩

/-- Subgroup of `Fˣ` generated by norms from quadratic field extensions splitting `Q`. -/
inductive IsQuadNormProd (F : Type u) [Field F] (Q : Type u) [Ring Q] [Algebra F Q] : Fˣ → Prop
  | one : IsQuadNormProd F Q 1
  | single (d : F) (hd : ∀ x : F, x ^ 2 ≠ d) (u : (QuadExtField F d hd)ˣ)
      (hsplit : Nonempty ((QuadExtField F d hd ⊗[F] Q) ≃ₐ[QuadExtField F d hd]
        Matrix (Fin 2) (Fin 2) (QuadExtField F d hd))) :
      IsQuadNormProd F Q (Units.mk0 (QuadExtField.norm (u : QuadExtField F d hd))
        (QuadExtField.norm_ne_zero u.ne_zero))
  | mul {x y : Fˣ} : IsQuadNormProd F Q x → IsQuadNormProd F Q y → IsQuadNormProd F Q (x * y)

lemma isQuadNormProd_single_eq {F : Type u} [Field F] {Q : Type u} [Ring Q] [Algebra F Q]
    (d : F) (hd : ∀ x : F, x ^ 2 ≠ d) (u : (QuadExtField F d hd)ˣ)
    (hsplit : Nonempty ((QuadExtField F d hd ⊗[F] Q) ≃ₐ[QuadExtField F d hd]
      Matrix (Fin 2) (Fin 2) (QuadExtField F d hd)))
    {b : Fˣ} (hb : QuadExtField.norm (u : QuadExtField F d hd) = (b : F)) :
    IsQuadNormProd F Q b := by
  have hbu : Units.mk0 (QuadExtField.norm (u : QuadExtField F d hd))
      (QuadExtField.norm_ne_zero u.ne_zero) = b := Units.ext hb
  rw [← hbu]
  exact IsQuadNormProd.single d hd u hsplit

/-- Key `s = 1` quaternion splitting lemma under `I3Vanishes`:
for any quaternion algebra `Q = (a, c)_F` and any `b ∈ Fˣ`, either `Q` splits over `F`,
or `b` is a product of at most two norms from quadratic extensions splitting `Q`. -/
lemma quat_split_or_norm_decomp {F : Type u} [Field F] (h2 : (2 : F) ≠ 0)
    (hI3 : I3Vanishes F) (a c b : Fˣ) :
    Nonempty (QuaternionAlgebra F (a : F) 0 (c : F) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ∨
    IsQuadNormProd F (QuaternionAlgebra F (a : F) 0 (c : F)) b := by
  by_cases hsplit : Nonempty (QuaternionAlgebra F (a : F) 0 (c : F) ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)
  · exact Or.inl hsplit
  · right
    have haniso : ∀ q : QuaternionAlgebra F (a : F) 0 (c : F),
        quatNorm (a : F) (c : F) q = 0 → q = 0 := by
      intro q hq0
      by_contra hqne
      exact hsplit (quat_split_of_isotropic h2 a.ne_zero c.ne_zero q hqne hq0)
    have ha_nsq : ∀ x : F, x ^ 2 ≠ (a : F) := by
      intro x hx
      have h0 : quatNorm (a : F) (c : F) (⟨x, 1, 0, 0⟩ : QuaternionAlgebra F (a : F) 0 (c : F)) = 0 := by
        simp [quatNorm, hx]
      have hq := haniso ⟨x, 1, 0, 0⟩ h0
      exact one_ne_zero (congrArg QuaternionAlgebra.imI hq)
    have hc_nsq : ∀ x : F, x ^ 2 ≠ (c : F) := by
      intro x hx
      have h0 : quatNorm (a : F) (c : F) (⟨x, 0, 1, 0⟩ : QuaternionAlgebra F (a : F) 0 (c : F)) = 0 := by
        simp [quatNorm, hx]
      have hq := haniso ⟨x, 0, 1, 0⟩ h0
      exact one_ne_zero (congrArg QuaternionAlgebra.imJ hq)
    -- Extract an isotropic vector of the 3-fold Pfister form `⟨⟨a, c, b⟩⟩` from `I3Vanishes`.
    let e := Classical.choice (hI3 a c b)
    let v₀ : Fin 8 → F := ![1, 1, 0, 0, 0, 0, 0, 0]
    have hv₀_ne : v₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hv₀_zero : QuadraticMap.weightedSumSquares F (![1, -1, 1, -1, 1, -1, 1, -1] : Fin 8 → F) v₀ = 0 := by
      simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_eight, v₀]
    let x : Fin 8 → F := e.symm v₀
    have hx_ne : x ≠ 0 := by
      intro hx0
      apply hv₀_ne
      have : e (e.symm v₀) = e 0 := congrArg e hx0
      simpa using this
    have hx_zero : QuadraticMap.weightedSumSquares F (pfisterCoefficients (a : F) (c : F) (b : F)) x = 0 := by
      have hmap := e.symm.map_app v₀
      simpa [x, hv₀_zero] using hmap
    let q₁ : QuaternionAlgebra F (a : F) 0 (c : F) := ⟨x 0, x 1, x 2, x 3⟩
    let q₂ : QuaternionAlgebra F (a : F) 0 (c : F) := ⟨x 4, x 5, x 6, x 7⟩
    have hq_rel : quatNorm (a : F) (c : F) q₁ = (b : F) * quatNorm (a : F) (c : F) q₂ := by
      have hexp : quatNorm (a : F) (c : F) q₁ - (b : F) * quatNorm (a : F) (c : F) q₂ = 0 := by
        rw [← hx_zero]
        simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_eight,
          pfisterCoefficients, quatNorm, q₁, q₂, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      exact sub_eq_zero.mp hexp
    have hq₂_ne : q₂ ≠ 0 := by
      intro hq₂0
      have h2n : quatNorm (a : F) (c : F) q₂ = 0 := by rw [hq₂0]; simp [quatNorm]
      have h1n : quatNorm (a : F) (c : F) q₁ = 0 := by rw [hq_rel, h2n, mul_zero]
      have hq₁0 : q₁ = 0 := haniso q₁ h1n
      apply hx_ne
      funext i
      fin_cases i
      · exact congrArg QuaternionAlgebra.re hq₁0
      · exact congrArg QuaternionAlgebra.imI hq₁0
      · exact congrArg QuaternionAlgebra.imJ hq₁0
      · exact congrArg QuaternionAlgebra.imK hq₁0
      · exact congrArg QuaternionAlgebra.re hq₂0
      · exact congrArg QuaternionAlgebra.imI hq₂0
      · exact congrArg QuaternionAlgebra.imJ hq₂0
      · exact congrArg QuaternionAlgebra.imK hq₂0
    have hq₂_norm_ne : quatNorm (a : F) (c : F) q₂ ≠ 0 := fun h0 => hq₂_ne (haniso q₂ h0)
    let u : QuaternionAlgebra F (a : F) 0 (c : F) :=
      q₁ * ((quatNorm (a : F) (c : F) q₂)⁻¹ • star q₂)
    have hu_norm : quatNorm (a : F) (c : F) u = (b : F) := by
      rw [quatNorm_mul, quatNorm_smul, quatNorm_star, hq_rel]
      have hinv : quatNorm (a : F) (c : F) q₂ * (quatNorm (a : F) (c : F) q₂)⁻¹ = 1 :=
        mul_inv_cancel₀ hq₂_norm_ne
      calc (b : F) * quatNorm (a : F) (c : F) q₂ *
            ((quatNorm (a : F) (c : F) q₂)⁻¹ ^ 2 * quatNorm (a : F) (c : F) q₂)
          = (b : F) * (quatNorm (a : F) (c : F) q₂ * (quatNorm (a : F) (c : F) q₂)⁻¹) ^ 2 := by ring
        _ = (b : F) := by rw [hinv]; ring
    have hsplit_of_quad : ∀ (d : F) (hd : ∀ r : F, r ^ 2 ≠ d)
        (q : QuaternionAlgebra (QuadExtField F d hd) (algebraMap F (QuadExtField F d hd) (a : F))
          0 (algebraMap F (QuadExtField F d hd) (c : F))),
        q ≠ 0 →
        quatNorm (algebraMap F (QuadExtField F d hd) (a : F))
          (algebraMap F (QuadExtField F d hd) (c : F)) q = 0 →
        Nonempty ((QuadExtField F d hd ⊗[F] QuaternionAlgebra F (a : F) 0 (c : F)) ≃ₐ[QuadExtField F d hd]
          Matrix (Fin 2) (Fin 2) (QuadExtField F d hd)) := fun d hd q hq hqn => by
      have haE : algebraMap F (QuadExtField F d hd) (a : F) ≠ 0 :=
        map_ne_zero_iff _ (algebraMap F (QuadExtField F d hd)).injective |>.mpr a.ne_zero
      have hcE : algebraMap F (QuadExtField F d hd) (c : F) ≠ 0 :=
        map_ne_zero_iff _ (algebraMap F (QuadExtField F d hd)).injective |>.mpr c.ne_zero
      obtain ⟨eQ⟩ := quat_split_of_isotropic (QuadExtField.two_ne_zero h2) haE hcE q hq hqn
      exact ⟨(quatBaseChangeEquiv F (QuadExtField F d hd) (a : F) (c : F)).trans eQ⟩
    have hsplit_a : Nonempty ((QuadExtField F (a : F) ha_nsq ⊗[F]
        QuaternionAlgebra F (a : F) 0 (c : F)) ≃ₐ[QuadExtField F (a : F) ha_nsq]
        Matrix (Fin 2) (Fin 2) (QuadExtField F (a : F) ha_nsq)) := by
      refine hsplit_of_quad (a : F) ha_nsq ⟨QuadExtField.sqrt F (a : F) ha_nsq, 1, 0, 0⟩ ?_ ?_
      · intro h0; exact one_ne_zero (congrArg QuaternionAlgebra.imI h0)
      · simp [quatNorm, QuadExtField.sqrt_sq]
    have hsplit_c : Nonempty ((QuadExtField F (c : F) hc_nsq ⊗[F]
        QuaternionAlgebra F (a : F) 0 (c : F)) ≃ₐ[QuadExtField F (c : F) hc_nsq]
        Matrix (Fin 2) (Fin 2) (QuadExtField F (c : F) hc_nsq)) := by
      refine hsplit_of_quad (c : F) hc_nsq ⟨QuadExtField.sqrt F (c : F) hc_nsq, 0, 1, 0⟩ ?_ ?_
      · intro h0; exact one_ne_zero (congrArg QuaternionAlgebra.imJ h0)
      · simp [quatNorm, QuadExtField.sqrt_sq]
    let α : F := u.re ^ 2 - (a : F) * u.imI ^ 2
    let β : F := u.imJ ^ 2 - (a : F) * u.imK ^ 2
    have hb_eq : (b : F) = α - (c : F) * β := by
      rw [← hu_norm]; simp only [quatNorm, α, β]; ring
    by_cases hβ : β = 0
    · have hα_eq : α = (b : F) := by rw [hb_eq, hβ]; ring
      let z₁ : QuadExtField F (a : F) ha_nsq := ⟨u.re, u.imI⟩
      have hz₁_norm : QuadExtField.norm z₁ = (b : F) := by
        rw [← hα_eq, QuadExtField.norm_eq]; simp only [α]; change u.re * u.re - (a : F) * u.imI * u.imI = _; ring
      have hz₁_ne : z₁ ≠ 0 := by
        intro h0; rw [h0, QuadExtField.norm_zero] at hz₁_norm
        exact b.ne_zero hz₁_norm.symm
      exact isQuadNormProd_single_eq (a : F) ha_nsq (Units.mk0 z₁ hz₁_ne) hsplit_a hz₁_norm
    · by_cases hα : α = 0
      · have hβ_eq : (-(c : F)) * β = (b : F) := by rw [hb_eq, hα]; ring
        let zc : QuadExtField F (c : F) hc_nsq := ⟨0, 1⟩
        have hzc_norm : QuadExtField.norm zc = -(c : F) := by
          rw [QuadExtField.norm_eq]; change 0 * 0 - (c : F) * 1 * 1 = _; ring
        have hzc_ne : zc ≠ 0 := by
          intro h0; exact one_ne_zero (congrArg QuadExtField.im h0)
        let z₂ : QuadExtField F (a : F) ha_nsq := ⟨u.imJ, u.imK⟩
        have hz₂_norm : QuadExtField.norm z₂ = β := by
          rw [QuadExtField.norm_eq]; simp only [β]; change u.imJ * u.imJ - (a : F) * u.imK * u.imK = _; ring
        have hz₂_ne : z₂ ≠ 0 := by
          intro h0; rw [h0, QuadExtField.norm_zero] at hz₂_norm
          exact hβ hz₂_norm.symm
        have h1 := isQuadNormProd_single_eq (c : F) hc_nsq (Units.mk0 zc hzc_ne) hsplit_c
          (b := Units.mk0 (-(c : F)) (neg_ne_zero.mpr c.ne_zero)) hzc_norm
        have h2' := isQuadNormProd_single_eq (a : F) ha_nsq (Units.mk0 z₂ hz₂_ne) hsplit_a
          (b := Units.mk0 β hβ) hz₂_norm
        have hmul_eq : Units.mk0 (-(c : F)) (neg_ne_zero.mpr c.ne_zero) * Units.mk0 β hβ = b :=
          Units.ext hβ_eq
        rw [← hmul_eq]
        exact IsQuadNormProd.mul h1 h2'
      · let z₁ : QuadExtField F (a : F) ha_nsq := ⟨u.re, u.imI⟩
        let z₂ : QuadExtField F (a : F) ha_nsq := ⟨u.imJ, u.imK⟩
        have hz₁_norm : QuadExtField.norm z₁ = α := by
          rw [QuadExtField.norm_eq]; simp only [α]; change u.re * u.re - (a : F) * u.imI * u.imI = _; ring
        have hz₂_norm : QuadExtField.norm z₂ = β := by
          rw [QuadExtField.norm_eq]; simp only [β]; change u.imJ * u.imJ - (a : F) * u.imK * u.imK = _; ring
        have hz₁_ne : z₁ ≠ 0 := by
          intro h0; rw [h0, QuadExtField.norm_zero] at hz₁_norm
          exact hα hz₁_norm.symm
        have hz₂_ne : z₂ ≠ 0 := by
          intro h0; rw [h0, QuadExtField.norm_zero] at hz₂_norm
          exact hβ hz₂_norm.symm
        let w : QuadExtField F (a : F) ha_nsq := z₂ * z₁⁻¹
        have hw_norm : QuadExtField.norm w = β * α⁻¹ := by
          have hinv : QuadExtField.norm z₁ * QuadExtField.norm z₁⁻¹ = 1 := by
            rw [← QuadExtField.norm_mul, mul_inv_cancel₀ hz₁_ne, QuadExtField.norm_one]
          have hzi : QuadExtField.norm z₁⁻¹ = α⁻¹ := by
            rw [hz₁_norm] at hinv
            exact eq_inv_of_mul_eq_one_right hinv
          rw [QuadExtField.norm_mul, hz₂_norm, hzi]
        let γ : F := QuadExtField.norm w
        have hγ_ne : γ ≠ 0 := by
          rw [show γ = β * α⁻¹ from hw_norm]
          exact mul_ne_zero hβ (inv_ne_zero hα)
        have hγ_expr : γ = (QuadExtField.re w) ^ 2 - (a : F) * (QuadExtField.im w) ^ 2 := by
          change QuadExtField.norm w = _
          rw [QuadExtField.norm_eq]; ring
        have hcγ_nsq : ∀ r : F, r ^ 2 ≠ (c : F) * γ := by
          intro r hr
          have hqn : quatNorm (a : F) (c : F)
              (⟨r, 0, QuadExtField.re w, QuadExtField.im w⟩ : QuaternionAlgebra F (a : F) 0 (c : F)) = 0 := by
            simp only [quatNorm, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
            rw [hr, hγ_expr]; ring
          have hq0 := haniso ⟨r, 0, QuadExtField.re w, QuadExtField.im w⟩ hqn
          have hwre : QuadExtField.re w = 0 := congrArg QuaternionAlgebra.imJ hq0
          have hwim : QuadExtField.im w = 0 := congrArg QuaternionAlgebra.imK hq0
          rw [hwre, hwim] at hγ_expr
          simp at hγ_expr
          exact hγ_ne hγ_expr
        have hsplit_cγ : Nonempty ((QuadExtField F ((c : F) * γ) hcγ_nsq ⊗[F]
            QuaternionAlgebra F (a : F) 0 (c : F)) ≃ₐ[QuadExtField F ((c : F) * γ) hcγ_nsq]
            Matrix (Fin 2) (Fin 2) (QuadExtField F ((c : F) * γ) hcγ_nsq)) := by
          refine hsplit_of_quad ((c : F) * γ) hcγ_nsq
            ⟨QuadExtField.sqrt F ((c : F) * γ) hcγ_nsq, 0,
             algebraMap F _ (QuadExtField.re w), algebraMap F _ (QuadExtField.im w)⟩ ?_ ?_
          · intro h0
            have hre0 : QuadExtField.sqrt F ((c : F) * γ) hcγ_nsq = 0 :=
              congrArg QuaternionAlgebra.re h0
            have h1 : (1 : F) = 0 := by
              have := congrArg QuadExtField.im hre0
              simpa using this
            exact one_ne_zero h1
          · simp only [quatNorm, QuadExtField.sqrt_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
            rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add]
            have hzero : (c : F) * γ - (c : F) * (QuadExtField.re w) ^ 2 +
                (a : F) * (c : F) * (QuadExtField.im w) ^ 2 = 0 := by
              rw [hγ_expr]; ring
            rw [hzero, map_zero]
        let v₂ : QuadExtField F ((c : F) * γ) hcγ_nsq := ⟨1, 1⟩
        have hv₂_norm : QuadExtField.norm v₂ = 1 - (c : F) * γ := by
          rw [QuadExtField.norm_eq]; change 1 * 1 - (c : F) * γ * 1 * 1 = _; ring
        have hv₂_ne : v₂ ≠ 0 := by
          intro h0; exact one_ne_zero (congrArg QuadExtField.re h0)
        have h1cγ_ne : 1 - (c : F) * γ ≠ 0 := by
          rw [← hv₂_norm]; exact QuadExtField.norm_ne_zero hv₂_ne
        have hprod_eq : α * (1 - (c : F) * γ) = (b : F) := by
          rw [show γ = β * α⁻¹ from hw_norm, hb_eq]
          have hαinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
          calc α * (1 - (c : F) * (β * α⁻¹))
              = α - (c : F) * β * (α * α⁻¹) := by ring
            _ = α - (c : F) * β := by rw [hαinv, mul_one]
        have h1 := isQuadNormProd_single_eq (a : F) ha_nsq (Units.mk0 z₁ hz₁_ne) hsplit_a
          (b := Units.mk0 α hα) hz₁_norm
        have h2' := isQuadNormProd_single_eq ((c : F) * γ) hcγ_nsq (Units.mk0 v₂ hv₂_ne) hsplit_cγ
          (b := Units.mk0 (1 - (c : F) * γ) h1cγ_ne) hv₂_norm
        have hmul_eq : Units.mk0 α hα * Units.mk0 (1 - (c : F) * γ) h1cγ_ne = b :=
          Units.ext hprod_eq
        rw [← hmul_eq]
        exact IsQuadNormProd.mul h1 h2'

end QuaternionSplitting

/-! ### Section 5: Tensor Products of CSAs, Brauer Equivalence, and the Double Induction Engine -/

section TensorCSAAndInduction

/-- Every element of a tensor product `B ⊗[F] A` is a finite sum of pure tensors. -/
lemma exists_tmul_sum {F B A : Type*} [CommRing F] [AddCommGroup B] [Module F B]
    [AddCommGroup A] [Module F A] (x : B ⊗[F] A) :
    ∃ (n : ℕ) (b : Fin n → B) (a : Fin n → A), x = ∑ i, b i ⊗ₜ[F] a i := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul b a => exact ⟨1, fun _ => b, fun _ => a, by simp⟩
  | add x y hx hy =>
    rcases hx with ⟨n₁, b₁, a₁, rfl⟩
    rcases hy with ⟨n₂, b₂, a₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append b₁ b₂, Fin.append a₁ a₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.append_right]

/-- If `b : Fin n → B` is `F`-linearly independent over a field `F`, then
`∑ i, b i ⊗ₜ[F] a i = 0` forces `a i = 0` for all `i`. -/
lemma tmul_sum_eq_zero_of_linearIndependent {F B A : Type*} [Field F] [AddCommGroup B] [Module F B]
    [AddCommGroup A] [Module F A] {n : ℕ} {b : Fin n → B} (hb : LinearIndependent F b)
    {a : Fin n → A} (hsum : ∑ i, b i ⊗ₜ[F] a i = 0) (j : Fin n) : a j = 0 := by
  let S : Submodule F B := Submodule.span F (Set.range b)
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let p : B →ₗ[F] S := Submodule.linearProjOfIsCompl S T hST
  let bas : Module.Basis (Fin n) F S := Module.Basis.span hb
  let φ : B →ₗ[F] F := (bas.coord j).comp p
  have hφ : ∀ i : Fin n, φ (b i) = if i = j then 1 else 0 := fun i => by
    have hbi : b i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hp : p (b i) = ⟨b i, hbi⟩ := Submodule.linearProjOfIsCompl_apply_left hST ⟨b i, hbi⟩
    have hbas : (⟨b i, hbi⟩ : S) = bas i := (Module.Basis.span_apply hb i).symm
    change bas.coord j (p (b i)) = _
    rw [hp, hbas, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  let ψ : (B ⊗[F] A) →ₗ[F] A := (TensorProduct.lid F A).toLinearMap.comp (LinearMap.rTensor A φ)
  have h0 : ψ (∑ i, b i ⊗ₜ[F] a i) = 0 := by rw [hsum, map_zero]
  rw [map_sum] at h0
  have hterm : ∀ i : Fin n, ψ (b i ⊗ₜ[F] a i) = if i = j then a i else 0 := fun i => by
    change φ (b i) • a i = _
    rw [hφ i]
    split_ifs <;> simp
  simp_rw [hterm] at h0
  simpa using h0

/-- Any element `x : B ⊗[F] A` can be written as `∑ i : Fin n, b i ⊗ₜ[F] a i` with
`b` linearly independent over `F`. -/
lemma exists_tmul_sum_linearIndependent {F B A : Type*} [Field F] [AddCommGroup B] [Module F B]
    [AddCommGroup A] [Module F A] (x : B ⊗[F] A) :
    ∃ (n : ℕ) (b : Fin n → B) (a : Fin n → A),
      LinearIndependent F b ∧ x = ∑ i, b i ⊗ₜ[F] a i := by
  classical
  let P : ℕ → Prop := fun n => ∃ (b : Fin n → B) (a : Fin n → A), x = ∑ i, b i ⊗ₜ[F] a i
  have hP : ∃ n, P n := exists_tmul_sum x
  let n := Nat.find hP
  obtain ⟨b, a, hx⟩ := Nat.find_spec hP
  refine ⟨n, b, a, ?_, hx⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  by_contra hcj
  have hn_pos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    exact Fin.elim0 (hn0 ▸ j)
  have hbj : b j = ∑ i ∈ Finset.univ.erase j, (-(c j)⁻¹ * c i) • b i := by
    have hsplit : c j • b j + ∑ i ∈ Finset.univ.erase j, c i • b i = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i => c i • b i) (Finset.mem_univ j)]
      exact hc
    have h1 : c j • b j = -(∑ i ∈ Finset.univ.erase j, c i • b i) := eq_neg_of_add_eq_zero_left hsplit
    calc b j = (c j)⁻¹ • (c j • b j) := by rw [smul_smul, inv_mul_cancel₀ hcj, one_smul]
      _ = (c j)⁻¹ • (-(∑ i ∈ Finset.univ.erase j, c i • b i)) := by rw [h1]
      _ = ∑ i ∈ Finset.univ.erase j, (-(c j)⁻¹ * c i) • b i := by
        rw [smul_neg, ← neg_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  have hx' : x = ∑ i ∈ Finset.univ.erase j,
      b i ⊗ₜ[F] (a i + (-(c j)⁻¹ * c i) • a j) := by
    rw [hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hbj, TensorProduct.sum_tmul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul, TensorProduct.tmul_add, add_comm]
  have hcard : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  let e := (Finset.univ.erase j).equivFinOfCardEq hcard
  have hP_lt : P (n - 1) := by
    refine ⟨fun k => b (e.symm k).1,
      fun k => a (e.symm k).1 + (-(c j)⁻¹ * c (e.symm k).1) • a j, ?_⟩
    rw [hx']
    refine Finset.sum_bij (fun i hi => e ⟨i, hi⟩) (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have := e.injective h
        exact congrArg Subtype.val this)
      (fun k _ => ⟨(e.symm k).1, (e.symm k).2, by simp⟩)
      (fun i hi => by simp)
  exact Nat.find_min hP (by omega : n - 1 < n) hP_lt

/-- In a simple ring, every nonzero element generates `1` as a finite sum `∑ u_t * a * v_t`. -/
lemma exists_twoSided_unit_decomp {A : Type*} [Ring A] [IsSimpleRing A] {a : A} (ha : a ≠ 0) :
    ∃ (m : ℕ) (u v : Fin m → A), (1 : A) = ∑ t, u t * a * v t := by
  let S : Set A := {y | ∃ (m : ℕ) (u v : Fin m → A), y = ∑ t, u t * a * v t}
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk' S
    ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    (fun {x y} hx hy => by
      rcases hx with ⟨m₁, u₁, v₁, rfl⟩
      rcases hy with ⟨m₂, u₂, v₂, rfl⟩
      refine ⟨m₁ + m₂, Fin.append u₁ u₂, Fin.append v₁ v₂, ?_⟩
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_right])
    (fun {x} hx => by
      rcases hx with ⟨m, u, v, rfl⟩
      refine ⟨m, fun t => -u t, v, ?_⟩
      simp [Finset.sum_neg_distrib])
    (fun {x y} hy => by
      rcases hy with ⟨m, u, v, rfl⟩
      refine ⟨m, fun t => x * u t, v, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by simp [mul_assoc])
    (fun {x y} hx => by
      rcases hx with ⟨m, u, v, rfl⟩
      refine ⟨m, u, fun t => v t * y, ?_⟩
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by simp [mul_assoc])
  have haJ : a ∈ J := by
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨1, fun _ => 1, fun _ => 1, by simp⟩
  have h1J : (1 : A) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J ha haJ
  rw [TwoSidedIdeal.mem_mk'] at h1J
  exact h1J

/-- Tensor product of a simple `F`-algebra `B` with a central simple `F`-algebra `A`
is simple (Jacobson / Gille-Szamuely Lemma 2.2.2). -/
lemma isSimpleRing_tensorProduct {F B A : Type*} [Field F] [Ring B] [Algebra F B]
    [IsSimpleRing B] [Ring A] [Algebra F A] [IsSimpleRing A] [Algebra.IsCentral F A] :
    IsSimpleRing (B ⊗[F] A) := by
  classical
  haveI : Nontrivial (B ⊗[F] A) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have hli : LinearIndependent F (fun _ : Fin 1 => (1 : B)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i; fin_cases i
      simp only [Finset.univ_unique, Finset.sum_singleton] at hc
      exact (smul_eq_zero.mp hc).resolve_right one_ne_zero
    have hsum : ∑ _ : Fin 1, (1 : B) ⊗ₜ[F] (1 : A) = 0 := by
      simpa [Algebra.TensorProduct.one_def] using h10
    exact one_ne_zero (tmul_sum_eq_zero_of_linearIndependent hli hsum 0)
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    let P : ℕ → Prop := fun n => ∃ x ∈ I, x ≠ 0 ∧ ∃ (b : Fin n → B) (a : Fin n → A),
      x = ∑ i, b i ⊗ₜ[F] a i
    have hP : ∃ n, P n := by
      obtain ⟨x, hxI, hx0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
      obtain ⟨n, b, a, hxe⟩ := exists_tmul_sum x
      exact ⟨n, x, hxI, hx0, b, a, hxe⟩
    let r := Nat.find hP
    obtain ⟨x, hxI, hx0, b, a, hx⟩ := Nat.find_spec hP
    have hr_pos : 0 < r := by
      by_contra h
      have hr0 : r = 0 := by omega
      apply hx0; rw [hx]
      exact Finset.sum_eq_zero fun i _ => Fin.elim0 (hr0 ▸ i)
    have hb_li : LinearIndependent F b := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      by_contra hcj
      have hbj : b j = ∑ i ∈ Finset.univ.erase j, (-(c j)⁻¹ * c i) • b i := by
        have hsplit : c j • b j + ∑ i ∈ Finset.univ.erase j, c i • b i = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun i => c i • b i) (Finset.mem_univ j)]
          exact hc
        have h1 : c j • b j = -(∑ i ∈ Finset.univ.erase j, c i • b i) := eq_neg_of_add_eq_zero_left hsplit
        calc b j = (c j)⁻¹ • (c j • b j) := by rw [smul_smul, inv_mul_cancel₀ hcj, one_smul]
          _ = (c j)⁻¹ • (-(∑ i ∈ Finset.univ.erase j, c i • b i)) := by rw [h1]
          _ = ∑ i ∈ Finset.univ.erase j, (-(c j)⁻¹ * c i) • b i := by
            rw [smul_neg, ← neg_smul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
      have hx' : x = ∑ i ∈ Finset.univ.erase j,
          b i ⊗ₜ[F] (a i + (-(c j)⁻¹ * c i) • a j) := by
        rw [hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hbj, TensorProduct.sum_tmul,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.smul_tmul, TensorProduct.tmul_add, add_comm]
      have hcard : (Finset.univ.erase j : Finset (Fin r)).card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      let e := (Finset.univ.erase j).equivFinOfCardEq hcard
      have hPlt : P (r - 1) := ⟨x, hxI, hx0, fun k => b (e.symm k).1,
        fun k => a (e.symm k).1 + (-(c j)⁻¹ * c (e.symm k).1) • a j, by
          rw [hx']
          refine Finset.sum_bij (fun i hi => e ⟨i, hi⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val (e.injective h))
            (fun k _ => ⟨(e.symm k).1, (e.symm k).2, by simp⟩) (fun _ _ => by simp)⟩
      exact Nat.find_min hP (by omega : r - 1 < r) hPlt
    let i0 : Fin r := ⟨0, hr_pos⟩
    have ha0 : a i0 ≠ 0 := by
      intro h0
      have hx' : x = ∑ i ∈ Finset.univ.erase i0, b i ⊗ₜ[F] a i := by
        rw [hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), h0, TensorProduct.tmul_zero, zero_add]
      have hcard : (Finset.univ.erase i0 : Finset (Fin r)).card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
      let e := (Finset.univ.erase i0).equivFinOfCardEq hcard
      have hPlt : P (r - 1) := ⟨x, hxI, hx0, fun k => b (e.symm k).1, fun k => a (e.symm k).1, by
        rw [hx']
        refine Finset.sum_bij (fun i hi => e ⟨i, hi⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val (e.injective h))
          (fun k _ => ⟨(e.symm k).1, (e.symm k).2, by simp⟩) (fun _ _ => by simp)⟩
      exact Nat.find_min hP (by omega : r - 1 < r) hPlt
    obtain ⟨m, u, v, huv⟩ := exists_twoSided_unit_decomp ha0
    let x' : B ⊗[F] A := ∑ t : Fin m, (1 ⊗ₜ[F] u t) * x * (1 ⊗ₜ[F] v t)
    have hx'I : x' ∈ I :=
      sum_mem fun t _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ hxI)
    let a' : Fin r → A := fun i => ∑ t : Fin m, u t * a i * v t
    have ha'0 : a' i0 = 1 := huv.symm
    have hx'_eq : x' = ∑ i : Fin r, b i ⊗ₜ[F] a' i := by
      simp only [x', hx, Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [← TensorProduct.tmul_sum]
    have ha'_center : ∀ i : Fin r, a' i ∈ Subalgebra.center F A := by
      intro i
      rw [Subalgebra.mem_center_iff]
      intro w
      let y : B ⊗[F] A := (1 ⊗ₜ[F] w) * x' - x' * (1 ⊗ₜ[F] w)
      have hyI : y ∈ I := I.sub_mem (I.mul_mem_left _ _ hx'I) (I.mul_mem_right _ _ hx'I)
      have hy_eq : y = ∑ k : Fin r, b k ⊗ₜ[F] (w * a' k - a' k * w) := by
        simp only [y, hx'_eq, Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, ← Finset.sum_sub_distrib, TensorProduct.tmul_sub]
      have hy_erase : y = ∑ k ∈ Finset.univ.erase i0, b k ⊗ₜ[F] (w * a' k - a' k * w) := by
        rw [hy_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ha'0, mul_one, one_mul,
          sub_self, TensorProduct.tmul_zero, zero_add]
      have hy0 : y = 0 := by
        by_contra hyne
        have hcard : (Finset.univ.erase i0 : Finset (Fin r)).card = r - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
        let e := (Finset.univ.erase i0).equivFinOfCardEq hcard
        have hPlt : P (r - 1) := ⟨y, hyI, hyne, fun k => b (e.symm k).1,
          fun k => w * a' (e.symm k).1 - a' (e.symm k).1 * w, by
            rw [hy_erase]
            refine Finset.sum_bij (fun k hk => e ⟨k, hk⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val (e.injective h))
              (fun k _ => ⟨(e.symm k).1, (e.symm k).2, by simp⟩) (fun _ _ => by simp)⟩
        exact Nat.find_min hP (by omega : r - 1 < r) hPlt
      rw [hy0] at hy_eq
      exact sub_eq_zero.mp (tmul_sum_eq_zero_of_linearIndependent hb_li hy_eq.symm i)
    have hc_exists : ∀ i : Fin r, ∃ c : F, algebraMap F A c = a' i := fun i => by
      have hmem : a' i ∈ (⊥ : Subalgebra F A) := Algebra.IsCentral.out (ha'_center i)
      exact Algebra.mem_bot.mp hmem
    choose c hc using hc_exists
    have hc0 : c i0 = 1 := (algebraMap F A).injective (by rw [hc i0, ha'0, map_one])
    let b' : B := ∑ i : Fin r, c i • b i
    have hb'_ne : b' ≠ 0 := by
      intro hb'0
      have h0 := (Fintype.linearIndependent_iff.mp hb_li) c hb'0 i0
      exact one_ne_zero (hc0.symm.trans h0)
    have hx'_pure : x' = b' ⊗ₜ[F] (1 : A) := by
      rw [hx'_eq]
      simp only [b', TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc i, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    obtain ⟨m', p, q, hpq⟩ := exists_twoSided_unit_decomp hb'_ne
    have h1I : (1 : B ⊗[F] A) ∈ I := by
      have hsumI : (∑ s : Fin m', (p s ⊗ₜ[F] (1 : A)) * x' * (q s ⊗ₜ[F] (1 : A))) ∈ I :=
        sum_mem fun s _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ hx'I)
      have hsum1 : (∑ s : Fin m', (p s ⊗ₜ[F] (1 : A)) * x' * (q s ⊗ₜ[F] (1 : A))) = 1 := by
        simp only [hx'_pure, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.sum_tmul,
          ← hpq, Algebra.TensorProduct.one_def]
      rwa [hsum1] at hsumI
    exact eq_top_iff.mpr fun z _ => by simpa using I.mul_mem_left z 1 h1I

/-- Base change of a central algebra over `F` to a field extension `E` is central over `E`. -/
lemma isCentral_baseChange {F E A : Type*} [Field F] [Field E] [Algebra F E]
    [Ring A] [Algebra F A] [Algebra.IsCentral F A] :
    Algebra.IsCentral E (E ⊗[F] A) where
  out z hz := by
    rw [Subalgebra.mem_center_iff] at hz
    obtain ⟨n, e, a, he_li, rfl⟩ := exists_tmul_sum_linearIndependent z
    have ha_center : ∀ i : Fin n, a i ∈ Subalgebra.center F A := fun i => by
      rw [Subalgebra.mem_center_iff]
      intro w
      have hcomm := hz (1 ⊗ₜ[F] w)
      have hsub : (1 ⊗ₜ[F] w) * (∑ k, e k ⊗ₜ[F] a k) - (∑ k, e k ⊗ₜ[F] a k) * (1 ⊗ₜ[F] w) = 0 :=
        sub_eq_zero.mpr hcomm
      have hsum : ∑ k, e k ⊗ₜ[F] (w * a k - a k * w) = 0 := by
        rw [← hsub]
        simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, ← Finset.sum_sub_distrib, TensorProduct.tmul_sub]
      exact sub_eq_zero.mp (tmul_sum_eq_zero_of_linearIndependent he_li hsum i)
    choose c hc using fun i => Algebra.mem_bot.mp (Algebra.IsCentral.out (ha_center i))
    rw [Algebra.mem_bot]
    refine ⟨∑ i, c i • e i, ?_⟩
    change (∑ i, c i • e i) ⊗ₜ[F] (1 : A) = ∑ i, e i ⊗ₜ[F] a i
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc i, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Tensor product of two central `F`-algebras (with `Nontrivial A`) is central over `F`. -/
lemma isCentral_tensorProduct {F B A : Type*} [Field F] [Ring B] [Algebra F B]
    [Algebra.IsCentral F B] [Ring A] [Algebra F A] [Algebra.IsCentral F A] [Nontrivial A] :
    Algebra.IsCentral F (B ⊗[F] A) where
  out z hz := by
    rw [Subalgebra.mem_center_iff] at hz
    obtain ⟨n, b, a, hb_li, rfl⟩ := exists_tmul_sum_linearIndependent z
    have ha_center : ∀ i : Fin n, a i ∈ Subalgebra.center F A := fun i => by
      rw [Subalgebra.mem_center_iff]
      intro w
      have hcomm := hz (1 ⊗ₜ[F] w)
      have hsub : (1 ⊗ₜ[F] w) * (∑ k, b k ⊗ₜ[F] a k) - (∑ k, b k ⊗ₜ[F] a k) * (1 ⊗ₜ[F] w) = 0 :=
        sub_eq_zero.mpr hcomm
      have hsum : ∑ k, b k ⊗ₜ[F] (w * a k - a k * w) = 0 := by
        rw [← hsub]
        simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, ← Finset.sum_sub_distrib, TensorProduct.tmul_sub]
      exact sub_eq_zero.mp (tmul_sum_eq_zero_of_linearIndependent hb_li hsum i)
    choose c hc using fun i => Algebra.mem_bot.mp (Algebra.IsCentral.out (ha_center i))
    let b' : B := ∑ i, c i • b i
    have hz_eq : ∑ i, b i ⊗ₜ[F] a i = b' ⊗ₜ[F] (1 : A) := by
      simp only [b', TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hc i, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [hz_eq] at hz ⊢
    have hb'_center : b' ∈ Subalgebra.center F B := by
      rw [Subalgebra.mem_center_iff]
      intro w
      have hcomm := hz (w ⊗ₜ[F] (1 : A))
      have hsub : (w * b' - b' * w) ⊗ₜ[F] (1 : A) = 0 := by
        rw [TensorProduct.sub_tmul]
        exact sub_eq_zero.mpr (by simpa [Algebra.TensorProduct.tmul_mul_tmul] using hcomm)
      have hcomm_sym : (1 : A) ⊗ₜ[F] (w * b' - b' * w) = 0 := by
        have := congrArg (TensorProduct.comm F B A) hsub
        simpa using this
      have hli1 : LinearIndependent F (fun _ : Fin 1 => (1 : A)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i; fin_cases i
        simp only [Finset.univ_unique, Finset.sum_singleton] at hc
        exact (smul_eq_zero.mp hc).resolve_right one_ne_zero
      have hsum : ∑ _ : Fin 1, (1 : A) ⊗ₜ[F] (w * b' - b' * w) = 0 := by simpa using hcomm_sym
      exact sub_eq_zero.mp (tmul_sum_eq_zero_of_linearIndependent hli1 hsum 0)
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hb'_center)
    rw [Algebra.mem_bot]
    refine ⟨r, ?_⟩
    rw [← hr, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']

/-- Brauer equivalence between arbitrary `F`-algebras in the same universe. -/
def BrauerEq (F A B : Type u) [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B] : Prop :=
  ∃ (m n : ℕ), 0 < m ∧ 0 < n ∧ Nonempty (Matrix (Fin m) (Fin m) A ≃ₐ[F] Matrix (Fin n) (Fin n) B)

lemma BrauerEq.refl (F A : Type u) [Field F] [Ring A] [Algebra F A] : BrauerEq F A A :=
  ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one, ⟨AlgEquiv.refl⟩⟩

lemma BrauerEq.symm {F A B : Type u} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (h : BrauerEq F A B) : BrauerEq F B A :=
  let ⟨m, n, hm, hn, ⟨e⟩⟩ := h
  ⟨n, m, hn, hm, ⟨e.symm⟩⟩

lemma BrauerEq.of_algEquiv {F A B : Type u} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (e : A ≃ₐ[F] B) : BrauerEq F A B :=
  ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one, ⟨e.mapMatrix⟩⟩

lemma BrauerEq.matrix_self {F A : Type u} [Field F] [Ring A] [Algebra F A] {m : ℕ} (hm : 0 < m) :
    BrauerEq F (Matrix (Fin m) (Fin m) A) A := by
  refine ⟨1, m, Nat.zero_lt_one, hm, ?_⟩
  let eq1 : Fin 1 × Fin m ≃ Fin m :=
    { toFun := fun p => p.2
      invFun := fun i => (0, i)
      left_inv := fun ⟨a, b⟩ => by fin_cases a; rfl
      right_inv := fun _ => rfl }
  exact ⟨(nonCommCompAlgEquiv (Fin 1) (Fin m) F A).trans (Matrix.reindexAlgEquiv F A eq1)⟩

lemma BrauerEq.trans {F A B C : Type u} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] [Ring C] [Algebra F C]
    (h1 : BrauerEq F A B) (h2 : BrauerEq F B C) : BrauerEq F A C := by
  obtain ⟨m, n, hm, hn, ⟨e1⟩⟩ := h1
  obtain ⟨p, q, hp, hq, ⟨e2⟩⟩ := h2
  refine ⟨p * m, n * q, Nat.mul_pos hp hm, Nat.mul_pos hn hq, ?_⟩
  exact ⟨(Matrix.reindexAlgEquiv F A finProdFinEquiv).symm.trans <|
    (nonCommCompAlgEquiv (Fin p) (Fin m) F A).symm.trans <|
    (e1.mapMatrix (m := Fin p)).trans <|
    (nonCommCompAlgEquiv (Fin p) (Fin n) F B).trans <|
    (Matrix.reindexAlgEquiv F B (Equiv.prodComm (Fin p) (Fin n))).trans <|
    (nonCommCompAlgEquiv (Fin n) (Fin p) F B).symm.trans <|
    (e2.mapMatrix (m := Fin n)).trans <|
    (nonCommCompAlgEquiv (Fin n) (Fin q) F C).trans <|
    (Matrix.reindexAlgEquiv F C finProdFinEquiv)⟩

lemma BrauerEq.tensor {F A₁ A₂ B₁ B₂ : Type u} [Field F]
    [Ring A₁] [Algebra F A₁] [Ring A₂] [Algebra F A₂]
    [Ring B₁] [Algebra F B₁] [Ring B₂] [Algebra F B₂]
    (h1 : BrauerEq F A₁ B₁) (h2 : BrauerEq F A₂ B₂) :
    BrauerEq F (A₁ ⊗[F] A₂) (B₁ ⊗[F] B₂) := by
  obtain ⟨m₁, n₁, hm₁, hn₁, ⟨e1⟩⟩ := h1
  obtain ⟨m₂, n₂, hm₂, hn₂, ⟨e2⟩⟩ := h2
  refine ⟨m₁ * m₂, n₁ * n₂, Nat.mul_pos hm₁ hm₂, Nat.mul_pos hn₁ hn₂, ?_⟩
  let f1 : Matrix (Fin (m₁ * m₂)) (Fin (m₁ * m₂)) (A₁ ⊗[F] A₂) ≃ₐ[F]
      (Matrix (Fin m₁) (Fin m₁) A₁ ⊗[F] Matrix (Fin m₂) (Fin m₂) A₂) :=
    (Matrix.reindexAlgEquiv F (A₁ ⊗[F] A₂) finProdFinEquiv).symm.trans
      (Matrix.kroneckerTMulAlgEquiv (Fin m₁) (Fin m₂) F F A₁ A₂).symm
  let f2 : (Matrix (Fin m₁) (Fin m₁) A₁ ⊗[F] Matrix (Fin m₂) (Fin m₂) A₂) ≃ₐ[F]
      (Matrix (Fin n₁) (Fin n₁) B₁ ⊗[F] Matrix (Fin n₂) (Fin n₂) B₂) :=
    Algebra.TensorProduct.congr e1 e2
  let f3 : (Matrix (Fin n₁) (Fin n₁) B₁ ⊗[F] Matrix (Fin n₂) (Fin n₂) B₂) ≃ₐ[F]
      Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) (B₁ ⊗[F] B₂) :=
    (Matrix.kroneckerTMulAlgEquiv (Fin n₁) (Fin n₂) F F B₁ B₂).trans
      (Matrix.reindexAlgEquiv F (B₁ ⊗[F] B₂) finProdFinEquiv)
  exact ⟨f1.trans (f2.trans f3)⟩

lemma BrauerEq.baseChange {F E A B : Type u} [Field F] [Field E] [Algebra F E]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (h : BrauerEq F A B) : BrauerEq E (E ⊗[F] A) (E ⊗[F] B) := by
  obtain ⟨m, n, hm, hn, ⟨e⟩⟩ := h
  refine ⟨m, n, hm, hn, ?_⟩
  let eqF : (E ⊗[F] Matrix (Fin m) (Fin m) A) ≃ₐ[F] (E ⊗[F] Matrix (Fin n) (Fin n) B) :=
    Algebra.TensorProduct.congr AlgEquiv.refl e
  let eqE : (E ⊗[F] Matrix (Fin m) (Fin m) A) ≃ₐ[E] (E ⊗[F] Matrix (Fin n) (Fin n) B) :=
    { eqF.toRingEquiv with
      commutes' := fun x => by
        change eqF (x ⊗ₜ[F] 1) = x ⊗ₜ[F] 1
        simp [eqF] }
  exact ⟨(tensorMatrixRightAlgEquiv F E A (Fin m)).symm.trans <|
    eqE.trans (tensorMatrixRightAlgEquiv F E B (Fin n))⟩

/-- A finite-dimensional simple algebra Brauer-equivalent to `F` is split (`≃ₐ[F] Matrix (Fin r) (Fin r) F`). -/
lemma isSplit_of_brauerEq_self {F A : Type u} [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [FiniteDimensional F A] (h : BrauerEq F A F) :
    ∃ (r : ℕ), 0 < r ∧ Nonempty (A ≃ₐ[F] Matrix (Fin r) (Fin r) F) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  obtain ⟨r, hr, D, _, _, _, ⟨eA⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr.ne
  obtain ⟨m, n, hm, hn, ⟨e⟩⟩ := h
  have hmr : 0 < m * r := Nat.mul_pos hm hr_pos
  let e' : Matrix (Fin (m * r)) (Fin (m * r)) D ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
    (Matrix.reindexAlgEquiv F D finProdFinEquiv).symm.trans <|
    (nonCommCompAlgEquiv (Fin m) (Fin r) F D).symm.trans <|
    (eA.symm.mapMatrix (m := Fin m)).trans e
  have hdim : (m * r) * (m * r) * Module.finrank F D = n * n := by
    have h1 := e'.toLinearEquiv.finrank_eq
    rw [Module.finrank_matrix, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_self, mul_one] at h1
    exact h1
  let i0 : Fin (m * r) := ⟨0, hmr⟩
  let E : Fin (m * r) → Fin (m * r) → Matrix (Fin n) (Fin n) F :=
    fun i j => e' (Matrix.single i j (1 : D))
  have hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0 := fun i j k l => by
    simp only [E, ← map_mul]
    by_cases hjk : j = k
    · subst hjk; simp [Matrix.single_mul_single_same]
    · rw [if_neg hjk]
      have h0 : Matrix.single i j (1 : D) * Matrix.single k l (1 : D) = 0 := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases h1 : i = p ∧ j = t
        · rcases h1 with ⟨rfl, rfl⟩
          simp only [Matrix.single_apply, true_and, ↓reduceIte, one_mul]
          rw [if_neg (fun h => hjk h.1.symm)]
        · simp [Matrix.single_apply, h1]
      rw [h0, map_zero]
  have hE_sum : ∑ i : Fin (m * r), E i i = 1 := by
    rw [← map_sum]
    have h1 : ∑ i : Fin (m * r), Matrix.single i i (1 : D) = 1 := by
      ext p q
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · rw [if_neg hpq]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hpi : i = p
        · subst hpi; simp [hpq]
        · simp [hpi]
    rw [h1, map_one]
  let V0 : Submodule F (Fin n → F) := LinearMap.range (Matrix.mulVecLin (E i0 i0))
  let fwdV : (Fin n → F) →ₗ[F] (Fin (m * r) → V0) :=
    { toFun := fun v i => ⟨(E i0 i).mulVec v, by
        refine ⟨(E i0 i).mulVec v, ?_⟩
        change (E i0 i0).mulVec ((E i0 i).mulVec v) = (E i0 i).mulVec v
        rw [Matrix.mulVec_mulVec, hE_mul, if_pos rfl]⟩
      map_add' := fun u v => by ext i j; simp [Matrix.mulVec_add]
      map_smul' := fun c v => by ext i j; simp [Matrix.mulVec_smul] }
  let invV : (Fin (m * r) → V0) →ₗ[F] (Fin n → F) :=
    { toFun := fun f => ∑ i : Fin (m * r), (E i i0).mulVec (f i).1
      map_add' := fun f g => by
        change ∑ i, (E i i0).mulVec ((f i).1 + (g i).1) =
          (∑ i, (E i i0).mulVec (f i).1) + (∑ i, (E i i0).mulVec (g i).1)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Matrix.mulVec_add _ _ _
      map_smul' := fun c f => by
        change ∑ i, (E i i0).mulVec (c • (f i).1) = c • ∑ i, (E i i0).mulVec (f i).1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => Matrix.mulVec_smul _ _ _ }
  have hV_left : ∀ v, invV (fwdV v) = v := fun v => by
    change ∑ i : Fin (m * r), (E i i0).mulVec ((E i0 i).mulVec v) = v
    have hmul : ∀ i : Fin (m * r), (E i i0).mulVec ((E i0 i).mulVec v) = (E i i).mulVec v := fun i => by
      rw [Matrix.mulVec_mulVec, hE_mul, if_pos rfl]
    simp_rw [hmul]
    have hsum_mv : ∑ i : Fin (m * r), (E i i).mulVec v = (∑ i : Fin (m * r), E i i).mulVec v := by
      ext k
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum_mv, hE_sum, Matrix.one_mulVec]
  have hV_right : ∀ f, fwdV (invV f) = f := fun f => by
    ext j k
    change ((E i0 j).mulVec (∑ i : Fin (m * r), (E i i0).mulVec (f i).1)) k = (f j).1 k
    rw [Matrix.mulVec_sum]
    have hterm : ∀ i : Fin (m * r), (E i0 j).mulVec ((E i i0).mulVec (f i).1) =
        if i = j then (f j).1 else 0 := fun i => by
      rw [Matrix.mulVec_mulVec, hE_mul]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl]
        obtain ⟨u, hu⟩ := (f i).2
        change (E i0 i0).mulVec (f i).1 = (f i).1
        rw [← hu]
        change (E i0 i0).mulVec ((E i0 i0).mulVec u) = (E i0 i0).mulVec u
        rw [Matrix.mulVec_mulVec, hE_mul, if_pos rfl]
      · rw [if_neg (Ne.symm hij), if_neg hij, Matrix.zero_mulVec]
    simp only [Finset.sum_apply]
    simp_rw [hterm]
    simp only [apply_ite (fun v : Fin n → F => v k), Pi.zero_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  let eV : (Fin n → F) ≃ₗ[F] (Fin (m * r) → V0) := LinearEquiv.ofLinear fwdV invV
    (LinearMap.ext hV_right) (LinearMap.ext hV_left)
  have hV0_dim : n = (m * r) * Module.finrank F V0 := by
    have h1 := eV.finrank_eq
    rw [Module.finrank_pi, Module.finrank_pi_fintype, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact h1
  have hV0_ne : ∃ v0 : V0, v0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : Module.finrank F V0 = 0 := by
      haveI : Subsingleton V0 := ⟨fun x y => by rw [hall x, hall y]⟩
      exact Module.finrank_zero_of_subsingleton
    rw [h0, mul_zero] at hV0_dim
    omega
  obtain ⟨v0, hv0⟩ := hV0_ne
  let actD : D →ₗ[F] V0 :=
    { toFun := fun d => ⟨(e' (Matrix.single i0 i0 d)).mulVec v0.1, by
        refine ⟨(e' (Matrix.single i0 i0 d)).mulVec v0.1, ?_⟩
        change (E i0 i0).mulVec ((e' (Matrix.single i0 i0 d)).mulVec v0.1) = _
        rw [Matrix.mulVec_mulVec, ← map_mul, Matrix.single_mul_single_same, one_mul]⟩
      map_add' := fun d1 d2 => by
        ext k; simp [Matrix.single_add, map_add, Matrix.add_mulVec]
      map_smul' := fun c d => by
        ext k
        have hsm : Matrix.single i0 i0 (c • d) = c • Matrix.single i0 i0 d := by
          ext p q
          by_cases h : p = i0 ∧ q = i0
          · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single_apply]
          · simp [Matrix.single_apply, h]
        change (e' (Matrix.single i0 i0 (c • d))).mulVec v0.1 k = c • (e' (Matrix.single i0 i0 d)).mulVec v0.1 k
        rw [hsm, map_smul, Matrix.smul_mulVec]; rfl }
  have hact_inj : Function.Injective actD := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    by_contra hd0
    have h0 : (e' (Matrix.single i0 i0 d)).mulVec v0.1 = 0 := congrArg Subtype.val hd
    have h1 : (E i0 i0).mulVec v0.1 = 0 := by
      have := congrArg (e' (Matrix.single i0 i0 d⁻¹)).mulVec h0
      rw [Matrix.mulVec_mulVec, ← map_mul, Matrix.single_mul_single_same, inv_mul_cancel₀ hd0,
        Matrix.mulVec_zero] at this
      exact this
    obtain ⟨u, hu⟩ := v0.2
    apply hv0
    apply Subtype.ext
    rw [← hu] at h1 ⊢
    change (E i0 i0).mulVec ((E i0 i0).mulVec u) = 0 at h1
    rw [Matrix.mulVec_mulVec, hE_mul, if_pos rfl] at h1
    exact h1
  have hD_le_V0 : Module.finrank F D ≤ Module.finrank F V0 :=
    LinearMap.finrank_le_finrank_of_injective hact_inj
  have hle_n : m * r * Module.finrank F D ≤ n := by
    rw [hV0_dim]
    exact Nat.mul_le_mul_left (m * r) hD_le_V0
  have hsq : (m * r) * (m * r) * (Module.finrank F D * Module.finrank F D) ≤ n * n := by
    calc (m * r) * (m * r) * (Module.finrank F D * Module.finrank F D)
        = (m * r * Module.finrank F D) * (m * r * Module.finrank F D) := by ring
      _ ≤ n * n := Nat.mul_le_mul hle_n hle_n
  rw [← hdim] at hsq
  have hD_pos : 0 < Module.finrank F D := Module.finrank_pos
  have hD1 : Module.finrank F D = 1 := by nlinarith
  have hbij : Function.Bijective (Algebra.ofId F D) := by
    refine ⟨(algebraMap F D).injective, ?_⟩
    have htop : LinearMap.range (Algebra.linearMap F D) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (algebraMap F D).injective,
        Module.finrank_self, hD1]
    intro d
    have hd : d ∈ LinearMap.range (Algebra.linearMap F D) := htop.symm ▸ Submodule.mem_top
    exact hd
  let eD : F ≃ₐ[F] D := AlgEquiv.ofBijective (Algebra.ofId F D) hbij
  exact ⟨r, hr_pos, ⟨eA.trans eD.symm.mapMatrix⟩⟩

/-- Base change of a tensor product of two `F`-algebras along `E / F`. -/
noncomputable def baseChangeTensorAlgEquiv (F E B A : Type u) [Field F] [Field E] [Algebra F E]
    [Ring B] [Algebra F B] [Ring A] [Algebra F A] :
    (E ⊗[F] (B ⊗[F] A)) ≃ₐ[E] ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) := by
  let fE0 : E →ₐ[F] ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) :=
    { toFun := fun e => (e ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A))
      map_one' := rfl
      map_mul' := fun e1 e2 => by simp [Algebra.TensorProduct.tmul_mul_tmul]
      map_zero' := by simp
      map_add' := fun e1 e2 => by simp [TensorProduct.add_tmul]
      commutes' := fun r => by
        change (algebraMap F E r ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A)) =
          algebraMap F ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) r
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul',
          Algebra.TensorProduct.one_def] }
  let fB : B →ₐ[F] ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) :=
    { toFun := fun b => ((1 : E) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A))
      map_one' := rfl
      map_mul' := fun b1 b2 => by simp [Algebra.TensorProduct.tmul_mul_tmul]
      map_zero' := by simp
      map_add' := fun b1 b2 => by simp [TensorProduct.tmul_add, TensorProduct.add_tmul]
      commutes' := fun r => by
        change ((1 : E) ⊗ₜ[F] algebraMap F B r) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A)) =
          algebraMap F ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) r
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', Algebra.TensorProduct.one_def] }
  let fA : A →ₐ[F] ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) :=
    { toFun := fun a => ((1 : E) ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a)
      map_one' := rfl
      map_mul' := fun a1 a2 => by simp [Algebra.TensorProduct.tmul_mul_tmul]
      map_zero' := by simp
      map_add' := fun a1 a2 => by simp [TensorProduct.tmul_add]
      commutes' := fun r => by
        change ((1 : E) ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] algebraMap F A r) =
          algebraMap F ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) r
        have hR : ((1 : E) ⊗ₜ[F] algebraMap F A r) =
            algebraMap F E r • ((1 : E) ⊗ₜ[F] (1 : A)) := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            ← Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hR, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
        exact fE0.commutes r }
  let fBA : (B ⊗[F] A) →ₐ[F] ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) :=
    Algebra.TensorProduct.lift fB fA (fun b a => by
      unfold Commute SemiconjBy
      change (((1 : E) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A))) *
          (((1 : E) ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a)) =
        (((1 : E) ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a)) *
          (((1 : E) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A)))
      simp [Algebra.TensorProduct.tmul_mul_tmul])
  let f1 : (E ⊗[F] (B ⊗[F] A)) →ₐ[F] ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) :=
    Algebra.TensorProduct.lift fE0 fBA (fun e ba => by
      unfold Commute SemiconjBy
      induction ba using TensorProduct.induction_on with
      | zero => simp
      | tmul b a =>
        have hba : fBA (b ⊗ₜ[F] a) = ((1 : E) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a) := by
          change (((1 : E) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A))) *
              (((1 : E) ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a)) = _
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hba]
        change ((e ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A))) *
            (((1 : E) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a)) =
          (((1 : E) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a)) *
            ((e ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A)))
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy])
  let fE : (E ⊗[F] (B ⊗[F] A)) →ₐ[E] ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) :=
    { toFun := f1
      map_one' := f1.map_one
      map_mul' := f1.map_mul
      map_zero' := f1.map_zero
      map_add' := f1.map_add
      commutes' := fun e => by
        change f1 (e ⊗ₜ[F] 1) = (e ⊗ₜ[F] (1 : B)) ⊗ₜ[E] (1 : E ⊗[F] A)
        simp only [f1, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.one_def]
        rw [← Algebra.TensorProduct.one_def, map_one, mul_one]
        rfl }
  let gL0 : (E ⊗[F] B) →ₐ[F] (E ⊗[F] (B ⊗[F] A)) :=
    Algebra.TensorProduct.map (AlgHom.id F E)
      (Algebra.TensorProduct.includeLeft (R := F) (A := B) (B := A))
  let gL : (E ⊗[F] B) →ₐ[E] (E ⊗[F] (B ⊗[F] A)) :=
    { toFun := gL0
      map_one' := gL0.map_one
      map_mul' := gL0.map_mul
      map_zero' := gL0.map_zero
      map_add' := gL0.map_add
      commutes' := fun e => by change e ⊗ₜ[F] ((1 : B) ⊗ₜ[F] (1 : A)) = _; rfl }
  let gR0 : (E ⊗[F] A) →ₐ[F] (E ⊗[F] (B ⊗[F] A)) :=
    Algebra.TensorProduct.map (AlgHom.id F E)
      (Algebra.TensorProduct.includeRight (R := F) (A := B) (B := A))
  let gR : (E ⊗[F] A) →ₐ[E] (E ⊗[F] (B ⊗[F] A)) :=
    { toFun := gR0
      map_one' := gR0.map_one
      map_mul' := gR0.map_mul
      map_zero' := gR0.map_zero
      map_add' := gR0.map_add
      commutes' := fun e => by change e ⊗ₜ[F] ((1 : B) ⊗ₜ[F] (1 : A)) = _; rfl }
  let gE : ((E ⊗[F] B) ⊗[E] (E ⊗[F] A)) →ₐ[E] (E ⊗[F] (B ⊗[F] A)) :=
    Algebra.TensorProduct.lift gL gR (fun eb ea => by
      unfold Commute SemiconjBy
      induction eb using TensorProduct.induction_on with
      | zero => simp
      | tmul e1 b =>
        induction ea using TensorProduct.induction_on with
        | zero => simp
        | tmul e2 a =>
          change (e1 ⊗ₜ[F] (b ⊗ₜ[F] (1 : A))) * (e2 ⊗ₜ[F] ((1 : B) ⊗ₜ[F] a)) =
            (e2 ⊗ₜ[F] ((1 : B) ⊗ₜ[F] a)) * (e1 ⊗ₜ[F] (b ⊗ₜ[F] (1 : A)))
          simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm e1 e2]
        | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
      | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy])
  refine AlgEquiv.ofAlgHom fE gE ?_ ?_
  · apply Algebra.TensorProduct.ext'
    intro eb ea
    induction eb using TensorProduct.induction_on with
    | zero => simp
    | tmul e1 b =>
      induction ea using TensorProduct.induction_on with
      | zero => simp
      | tmul e2 a =>
        change fE (gE ((e1 ⊗ₜ[F] b) ⊗ₜ[E] (e2 ⊗ₜ[F] a))) = (e1 ⊗ₜ[F] b) ⊗ₜ[E] (e2 ⊗ₜ[F] a)
        have hg : gE ((e1 ⊗ₜ[F] b) ⊗ₜ[E] (e2 ⊗ₜ[F] a)) = (e1 * e2) ⊗ₜ[F] (b ⊗ₜ[F] a) := by
          change (e1 ⊗ₜ[F] (b ⊗ₜ[F] (1 : A))) * (e2 ⊗ₜ[F] ((1 : B) ⊗ₜ[F] a)) = _
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hg]
        have hf : fE ((e1 * e2) ⊗ₜ[F] (b ⊗ₜ[F] a)) =
            ((e1 * e2) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a) := by
          change (((e1 * e2) ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A))) *
            ((((1 : E) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A))) *
             (((1 : E) ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a))) = _
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hf]
        have hsm : (e1 * e2) ⊗ₜ[F] b = e2 • (e1 ⊗ₜ[F] b) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
        rw [hsm, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, AlgHom.coe_comp, Function.comp_apply,
          AlgHom.id_apply] at hx hy ⊢
        rw [hx, hy]
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add, AlgHom.coe_comp, Function.comp_apply,
        AlgHom.id_apply] at hx hy ⊢
      rw [hx, hy]
  · apply AlgHom.ext; intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul e ba =>
      induction ba using TensorProduct.induction_on with
      | zero => simp
      | tmul b a =>
        change gE (fE (e ⊗ₜ[F] (b ⊗ₜ[F] a))) = e ⊗ₜ[F] (b ⊗ₜ[F] a)
        have hf : fE (e ⊗ₜ[F] (b ⊗ₜ[F] a)) = (e ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a) := by
          change ((e ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A))) *
            ((((1 : E) ⊗ₜ[F] b) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] (1 : A))) *
             (((1 : E) ⊗ₜ[F] (1 : B)) ⊗ₜ[E] ((1 : E) ⊗ₜ[F] a))) = _
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [hf]
        change (e ⊗ₜ[F] (b ⊗ₜ[F] (1 : A))) * ((1 : E) ⊗ₜ[F] ((1 : B) ⊗ₜ[F] a)) = _
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add, AlgHom.coe_comp, Function.comp_apply,
          AlgHom.id_apply] at hx hy ⊢
        rw [hx, hy]
    | add x y hx hy =>
      simp only [map_add, AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply] at hx hy ⊢
      rw [hx, hy]

/-- Iterated tensor power of an `F`-algebra bundled in `AlgCat.{u} F` so `Ring`/`Algebra`
instances are automatic and definitional. -/
noncomputable def tensorPowAlg (F A : Type u) [Field F] [Ring A] [Algebra F A] : ℕ → AlgCat.{u} F
  | 0 => AlgCat.of F F
  | k + 1 => AlgCat.of F ((tensorPowAlg F A k).carrier ⊗[F] A)

abbrev tensorPow (F A : Type u) [Field F] [Ring A] [Algebra F A] (k : ℕ) : Type u :=
  (tensorPowAlg F A k).carrier

lemma tensorPow_isSimple (F A : Type u) [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [Algebra.IsCentral F A] :
    ∀ k, IsSimpleRing (tensorPow F A k)
  | 0 => inferInstanceAs (IsSimpleRing F)
  | k + 1 => by
    haveI := tensorPow_isSimple F A k
    exact isSimpleRing_tensorProduct

lemma tensorPow_isCentral (F A : Type u) [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [Algebra.IsCentral F A] :
    ∀ k, Algebra.IsCentral F (tensorPow F A k)
  | 0 => inferInstanceAs (Algebra.IsCentral F F)
  | k + 1 => by
    haveI := tensorPow_isCentral F A k
    exact isCentral_tensorProduct

lemma tensorPow_finiteDimensional (F A : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    ∀ k, FiniteDimensional F (tensorPow F A k)
  | 0 => inferInstanceAs (FiniteDimensional F F)
  | k + 1 => by
    haveI := tensorPow_finiteDimensional F A k
    exact inferInstanceAs (FiniteDimensional F (tensorPow F A k ⊗[F] A))

noncomputable def tensorPowOneEquiv (F A : Type u) [Field F] [Ring A] [Algebra F A] :
    tensorPow F A 1 ≃ₐ[F] A :=
  Algebra.TensorProduct.lid F A

noncomputable def tensorPowAddEquiv (F A : Type u) [Field F] [Ring A] [Algebra F A] (a : ℕ) :
    ∀ b, tensorPow F A (a + b) ≃ₐ[F] (tensorPow F A a ⊗[F] tensorPow F A b)
  | 0 => (Algebra.TensorProduct.rid F F (tensorPow F A a)).symm
  | b + 1 =>
    (Algebra.TensorProduct.congr (tensorPowAddEquiv F A a b) AlgEquiv.refl).trans
      (Algebra.TensorProduct.assoc F F F (tensorPow F A a) (tensorPow F A b) A)

/-- Base change commutes with tensor powers. -/
noncomputable def baseChangeTensorPowEquiv (F E A : Type u) [Field F] [Field E] [Algebra F E]
    [Ring A] [Algebra F A] :
    ∀ k, (E ⊗[F] tensorPow F A k) ≃ₐ[E] tensorPow E (E ⊗[F] A) k
  | 0 => Algebra.TensorProduct.rid F E E
  | k + 1 =>
    (baseChangeTensorAlgEquiv F E (tensorPow F A k) A).trans
      (Algebra.TensorProduct.congr (baseChangeTensorPowEquiv F E A k) AlgEquiv.refl)

/-- Tensor product of a list of quaternion algebras bundled in `AlgCat.{u} F`. -/
noncomputable def quatProdAlg (F : Type u) [Field F] : List (Fˣ × Fˣ) → AlgCat.{u} F
  | [] => AlgCat.of F F
  | (a, c) :: L => AlgCat.of F (QuaternionAlgebra F (a : F) 0 (c : F) ⊗[F] (quatProdAlg F L).carrier)

abbrev quatProd (F : Type u) [Field F] (L : List (Fˣ × Fˣ)) : Type u :=
  (quatProdAlg F L).carrier

/-- Base change of `quatProd F L` along `E / F`. -/
noncomputable def baseChangeQuatProdEquiv (F E : Type u) [Field F] [Field E] [Algebra F E] :
    ∀ (L : List (Fˣ × Fˣ)),
      (E ⊗[F] quatProd F L) ≃ₐ[E]
        quatProd E (L.map fun p => (Units.map (algebraMap F E).toMonoidHom p.1,
          Units.map (algebraMap F E).toMonoidHom p.2))
  | [] => Algebra.TensorProduct.rid F E E
  | (a, c) :: L =>
    (baseChangeTensorAlgEquiv F E (QuaternionAlgebra F (a : F) 0 (c : F)) (quatProd F L)).trans
      (Algebra.TensorProduct.congr
        (quatBaseChangeEquiv F E (a : F) (c : F))
        (baseChangeQuatProdEquiv F E L))

/-- If `Q ≃ₐ[F] Matrix (Fin 2) (Fin 2) F`, then `Q ⊗[F] B` is Brauer-equivalent to `B`. -/
lemma brauerEq_tensor_split_left {F Q B : Type u} [Field F] [Ring Q] [Algebra F Q]
    [Ring B] [Algebra F B] (hQ : Nonempty (Q ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)) :
    BrauerEq F (Q ⊗[F] B) B := by
  obtain ⟨eQ⟩ := hQ
  have h1 : BrauerEq F Q F :=
    (BrauerEq.of_algEquiv eQ).trans (BrauerEq.matrix_self (by decide : 0 < 2))
  exact (h1.tensor (BrauerEq.refl F B)).trans (BrauerEq.of_algEquiv (Algebra.TensorProduct.lid F B))

/-- Double induction engine: assuming
(1) stability of `I3Vanishes` under quadratic extensions, and
(2) Merkurjev's theorem that every 2-torsion CSA is Brauer-equivalent to a product of quaternions,
every CSA of 2-power exponent over a field with `2 ≠ 0` and `I3Vanishes` has surjective reduced norm! -/
theorem reducedNorm_surj_of_exp_two_pow
    (hI3_quad : ∀ (F : Type u) [Field F] (d : F) (hd : ∀ x : F, x ^ 2 ≠ d),
      (2 : F) ≠ 0 → I3Vanishes F → I3Vanishes (QuadExtField F d hd))
    (hMerk : ∀ (F B : Type u) [Field F] [Ring B] [Algebra F B]
      [Algebra.IsCentral F B] [IsSimpleRing B] [FiniteDimensional F B],
      (2 : F) ≠ 0 → I3Vanishes F → BrauerEq F (B ⊗[F] B) F →
      ∃ L : List (Fˣ × Fˣ), BrauerEq F B (quatProd F L)) :
    ∀ (r : ℕ) (F A : Type u) [Field F] [Ring A] [Algebra F A]
      [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A],
      (2 : F) ≠ 0 → I3Vanishes F →
      BrauerEq F (tensorPow F A (2 ^ r)) F →
      ∀ {n : ℕ} (_ : 0 < n)
        (sA : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
          Matrix (Fin n) (Fin n) (AlgebraicClosure F))
        (b : Fˣ),
        IsReducedNorm sA b := by
  intro r
  induction r with
  | zero =>
    intro F A _ _ _ _ _ _ _ _ hsplit n hn sA b
    have hA_split : BrauerEq F A F :=
      (BrauerEq.of_algEquiv (tensorPowOneEquiv F A).symm).trans hsplit
    obtain ⟨m, hm, ⟨eM⟩⟩ := isSplit_of_brauerEq_self hA_split
    have hmn : m = n := by
      have h1 : Module.finrank F A = m * m := by
        rw [eM.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
          Module.finrank_self, mul_one]
      have h2' : Module.finrank (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] A) = n * n := by
        rw [sA.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
          Module.finrank_self, mul_one]
      have h3 : Module.finrank (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] A) =
          Module.finrank F A := Module.finrank_baseChange
      have hsq : m * m = n * n := by omega
      nlinarith
    subst hmn
    have hsm : IsReducedNorm (F := F) (A := Matrix (Fin m) (Fin m) F)
        (tensorMatrixAlgEquiv F (AlgebraicClosure F) (Fin m)) b :=
      isReducedNorm_matrix_self hm hm (tensorMatrixAlgEquiv F (AlgebraicClosure F) (Fin m)) b
    exact isReducedNorm_of_algEquiv eM sA (tensorMatrixAlgEquiv F (AlgebraicClosure F) (Fin m)) hm hsm
  | succ r ihr =>
    -- Prove by inner induction on `s = L.length` for `tensorPow F A (2^r) ~ quatProd F L`.
    have hinner : ∀ (s : ℕ) (F A : Type u) [Field F] [Ring A] [Algebra F A]
        [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A],
        (2 : F) ≠ 0 → I3Vanishes F →
        ∀ (L : List (Fˣ × Fˣ)), L.length = s →
        BrauerEq F (tensorPow F A (2 ^ r)) (quatProd F L) →
        ∀ {n : ℕ} (_ : 0 < n)
          (sA : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
            Matrix (Fin n) (Fin n) (AlgebraicClosure F))
          (b : Fˣ),
          IsReducedNorm sA b := by
      intro s
      induction s with
      | zero =>
        intro F A _ _ _ _ _ _ h2 hI3 L hlen hB n hn sA b
        cases L with
        | nil => exact ihr F A h2 hI3 hB hn sA b
        | cons _ _ => simp at hlen
      | succ s ihs =>
        intro F A _ _ _ _ _ _ h2 hI3 L hlen hB n hn sA b
        cases L with
        | nil => simp at hlen
        | cons ac L' =>
          rcases ac with ⟨a, c⟩
          have hlen' : L'.length = s := by simpa using hlen
          rcases quat_split_or_norm_decomp h2 hI3 a c b with hQsplit | hNormProd
          · have hB' : BrauerEq F (tensorPow F A (2 ^ r)) (quatProd F L') :=
              hB.trans (brauerEq_tensor_split_left hQsplit)
            exact ihs F A h2 hI3 L' hlen' hB' hn sA b
          · have : IsArtinianRing A := IsArtinianRing.of_finite F A
            obtain ⟨m, hm, D, _, _, _, ⟨eD⟩⟩ :=
              IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
            have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne
            induction hNormProd with
            | one => exact IsReducedNorm.one sA
            | mul _ _ ihx ihy => exact IsReducedNorm.mul sA ihx ihy
            | single d hd u hQsplitE =>
              let E := QuadExtField F d hd
              have : Algebra.IsCentral E (E ⊗[F] A) := isCentral_baseChange
              have : IsSimpleRing (E ⊗[F] A) := isSimpleRing_tensorProduct
              have : FiniteDimensional E (E ⊗[F] A) := inferInstance
              have : IsSimpleRing (AlgebraicClosure E ⊗[E] (E ⊗[F] A)) :=
                isSimpleRing_tensorProduct
              have : FiniteDimensional (AlgebraicClosure E) (AlgebraicClosure E ⊗[E] (E ⊗[F] A)) :=
                inferInstance
              obtain ⟨nE, hnE, ⟨sE⟩⟩ :=
                IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed (AlgebraicClosure E)
                  (AlgebraicClosure E ⊗[E] (E ⊗[F] A))
              have hnE_pos : 0 < nE := Nat.pos_of_ne_zero hnE.ne
              have hnE_eq : nE = n := by
                have h1 : Module.finrank (AlgebraicClosure E) (AlgebraicClosure E ⊗[E] (E ⊗[F] A)) =
                    nE * nE := by
                  rw [sE.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
                    Module.finrank_self, mul_one]
                have h2' : Module.finrank (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] A) =
                    n * n := by
                  rw [sA.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
                    Module.finrank_self, mul_one]
                have h3 : Module.finrank (AlgebraicClosure E) (AlgebraicClosure E ⊗[E] (E ⊗[F] A)) =
                    Module.finrank E (E ⊗[F] A) := Module.finrank_baseChange
                have h4 : Module.finrank E (E ⊗[F] A) = Module.finrank F A :=
                  Module.finrank_baseChange
                have h5 : Module.finrank (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] A) =
                    Module.finrank F A := Module.finrank_baseChange
                have hsq : nE * nE = n * n := by omega
                nlinarith
              subst hnE_eq
              let L'_E := L'.map fun p => (Units.map (algebraMap F E).toMonoidHom p.1,
                Units.map (algebraMap F E).toMonoidHom p.2)
              have hlen_E : L'_E.length = s := by simp [L'_E, hlen']
              have hBE_1 : BrauerEq E (tensorPow E (E ⊗[F] A) (2 ^ r))
                  (E ⊗[F] quatProd F ((a, c) :: L')) :=
                (BrauerEq.of_algEquiv (baseChangeTensorPowEquiv F E A (2 ^ r)).symm).trans
                  (hB.baseChange (E := E))
              have hBE_2 : BrauerEq E (E ⊗[F] quatProd F ((a, c) :: L'))
                  ((E ⊗[F] QuaternionAlgebra F (a : F) 0 (c : F)) ⊗[E] (E ⊗[F] quatProd F L')) :=
                BrauerEq.of_algEquiv (baseChangeTensorAlgEquiv F E
                  (QuaternionAlgebra F (a : F) 0 (c : F)) (quatProd F L'))
              have hBE_3 : BrauerEq E
                  ((E ⊗[F] QuaternionAlgebra F (a : F) 0 (c : F)) ⊗[E] (E ⊗[F] quatProd F L'))
                  (E ⊗[F] quatProd F L') :=
                brauerEq_tensor_split_left hQsplitE
              have hBE_4 : BrauerEq E (E ⊗[F] quatProd F L') (quatProd E L'_E) :=
                BrauerEq.of_algEquiv (baseChangeQuatProdEquiv F E L')
              have hBE : BrauerEq E (tensorPow E (E ⊗[F] A) (2 ^ r)) (quatProd E L'_E) :=
                hBE_1.trans (hBE_2.trans (hBE_3.trans hBE_4))
              have hu_red : IsReducedNorm (F := E) (A := E ⊗[F] A) sE u :=
                ihs E (E ⊗[F] A) (QuadExtField.two_ne_zero h2) (hI3_quad F d hd h2 hI3)
                  L'_E hlen_E hBE hn sE u
              exact isReducedNorm_quadExt_norm h2 d hd hm_pos hn eD sA sE u hu_red
    intro F A _ _ _ _ _ _ h2 hI3 hsplit n hn sA b
    let B := tensorPow F A (2 ^ r)
    haveI : IsSimpleRing B := tensorPow_isSimple F A (2 ^ r)
    haveI : Algebra.IsCentral F B := tensorPow_isCentral F A (2 ^ r)
    haveI : FiniteDimensional F B := tensorPow_finiteDimensional F A (2 ^ r)
    have hB_sq : BrauerEq F (B ⊗[F] B) F := by
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
      have heq : tensorPow F A (2 ^ (r + 1)) ≃ₐ[F] (B ⊗[F] B) := by
        rw [hpow]
        exact tensorPowAddEquiv F A (2 ^ r) (2 ^ r)
      exact (BrauerEq.of_algEquiv heq.symm).trans hsplit
    obtain ⟨L, hL⟩ := hMerk F B h2 hI3 hB_sq
    exact hinner L.length F A h2 hI3 L rfl hL hn sA b

end TensorCSAAndInduction

/-! ### Section 6: Exponent Divides Index for 2-Primary CSAs via Galois Descent -/

section ExpDividesIndex

/-- Skolem-Noether for `Matrix (Fin n) (Fin n) K`: every `K`-algebra automorphism is inner. -/
lemma exists_conj_of_matrix_algEquiv {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (f : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    ∃ P : (Matrix (Fin n) (Fin n) K)ˣ,
      ∀ M : Matrix (Fin n) (Fin n) K,
        f M = (P : Matrix (Fin n) (Fin n) K) * M * ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let colZ : (Fin n → K) → Matrix (Fin n) (Fin n) K :=
    fun x => Matrix.of fun i j => if j = 0 then x i else 0
  have hmul_colZ : ∀ (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K),
      M * colZ x = colZ (M.mulVec x) := fun M x => by
    ext i j
    simp only [Matrix.mul_apply, colZ, Matrix.of_apply, Matrix.mulVec, dotProduct]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  have hsingle_colZ : ∀ (k : Fin n) (c : K) (x : Fin n → K),
      Matrix.single (0 : Fin n) k c * colZ x = Matrix.single (0 : Fin n) 0 (c * x k) := fun k c x => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.single, colZ, Matrix.of_apply]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj; simp
    · subst hi; simp [hj, Ne.symm hj]
    · subst hj; simp [Ne.symm hi]
    · simp [hj, Ne.symm hi, Ne.symm hj]
  let e0 : Matrix (Fin n) (Fin n) K := Matrix.single (0 : Fin n) 0 (1 : K)
  have he0 : e0 ≠ 0 := by
    intro h; have h00 := congr_fun (congr_fun h 0) 0; simp [e0] at h00
  have hfe0 : f e0 ≠ 0 := fun h => he0 (f.injective (by simpa using h))
  have hv0 : ∃ v0 : Fin n → K, (f e0).mulVec v0 ≠ 0 := by
    by_contra h; push Not at h; apply hfe0
    ext i j
    have hj := congr_fun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using hj
  obtain ⟨v0, hv0⟩ := hv0
  let T : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x => (f (colZ x)).mulVec v0
      map_add' := fun x y => by
        have hcol : colZ (x + y) = colZ x + colZ y := by
          ext i j; by_cases hj : j = 0 <;> simp [colZ, hj]
        rw [hcol, map_add, Matrix.add_mulVec]
      map_smul' := fun c x => by
        have hcol : colZ (c • x) = c • colZ x := by
          ext i j; by_cases hj : j = 0 <;> simp [colZ, hj]
        rw [hcol, map_smul, RingHom.id_apply, Matrix.smul_mulVec] }
  have hT_comm : ∀ (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K),
      T (A.mulVec x) = (f A).mulVec (T x) := fun A x => by
    change (f (colZ (A.mulVec x))).mulVec v0 = (f A).mulVec ((f (colZ x)).mulVec v0)
    rw [← hmul_colZ, map_mul, ← Matrix.mulVec_mulVec]
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx; by_contra hx0
    have hk : ∃ k : Fin n, x k ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    obtain ⟨k, hk⟩ := hk
    let R : Matrix (Fin n) (Fin n) K := Matrix.single (0 : Fin n) k (x k)⁻¹
    have hRe : R * colZ x = e0 := by rw [hsingle_colZ, inv_mul_cancel₀ hk]
    have h0 : (f e0).mulVec v0 = 0 := by
      rw [← hRe, map_mul, ← Matrix.mulVec_mulVec]
      change (f R).mulVec (T x) = 0
      rw [hx, Matrix.mulVec_zero]
    exact hv0 h0
  let Teq : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofBijective T ⟨hT_inj, LinearMap.injective_iff_surjective.mp hT_inj⟩
  let Pmat : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Teq.toLinearMap
  let Pinv : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' Teq.symm.toLinearMap
  have hPP : Pmat * Pinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hc : Teq.toLinearMap.comp Teq.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.toMatrix'_id]
  have hPP' : Pinv * Pmat = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hc : Teq.symm.toLinearMap.comp Teq.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.toMatrix'_id]
  refine ⟨⟨Pmat, Pinv, hPP, hPP'⟩, fun M => ?_⟩
  have hPM : Pmat * M = f M * Pmat := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro x
    have hP : ∀ y, Pmat.mulVec y = T y := fun y => by
      change (Matrix.toLin' (LinearMap.toMatrix' Teq.toLinearMap)) y = Teq y
      simp
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hP]
    exact hT_comm M x
  calc f M = f M * (Pmat * Pinv) := by rw [hPP, Matrix.mul_one]
    _ = (f M * Pmat) * Pinv := by rw [Matrix.mul_assoc]
    _ = (Pmat * M) * Pinv := by rw [← hPM]

/-- Speiser's Lemma / Hilbert's Theorem 90 for `GL_N(K)`:
every continuous 1-cocycle `Q : Gal(K/F) → GL_N(K)` is a coboundary `Q σ * σ(R) = R`. -/
lemma speiser_gl_cocycle {F K : Type u} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] {N : ℕ}
    (Q : (K ≃ₐ[F] K) → (Matrix (Fin N) (Fin N) K)ˣ)
    (hQ : ∀ σ τ : K ≃ₐ[F] K,
      (Q (σ * τ) : Matrix (Fin N) (Fin N) K) =
        (Q σ : Matrix (Fin N) (Fin N) K) * (Q τ : Matrix (Fin N) (Fin N) K).map σ) :
    ∃ R : (Matrix (Fin N) (Fin N) K)ˣ,
      ∀ σ : K ≃ₐ[F] K,
        (Q σ : Matrix (Fin N) (Fin N) K) * (R : Matrix (Fin N) (Fin N) K).map σ =
          (R : Matrix (Fin N) (Fin N) K) := by
  classical
  haveI : Fintype (K ≃ₐ[F] K) := Fintype.ofFinite (K ≃ₐ[F] K)
  have hQ1 : (Q 1 : Matrix (Fin N) (Fin N) K) = 1 := by
    have h1 := hQ 1 1
    rw [mul_one] at h1
    have hmap1 : (Q 1 : Matrix (Fin N) (Fin N) K).map (1 : K ≃ₐ[F] K) = (Q 1 : Matrix (Fin N) (Fin N) K) := by
      ext i j; rfl
    rw [hmap1] at h1
    have hmul := congrArg (fun X => ((Q 1)⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ).1 * X) h1
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at hmul
    exact hmul.symm
  have hmap_mulVec : ∀ (σ : K ≃ₐ[F] K) (M : Matrix (Fin N) (Fin N) K) (v : Fin N → K),
      (fun i => σ (M.mulVec v i)) = (M.map σ).mulVec (fun i => σ (v i)) := fun σ M v => by
    ext i
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  let act : (K ≃ₐ[F] K) → (Fin N → K) → (Fin N → K) :=
    fun σ v => (Q σ : Matrix (Fin N) (Fin N) K).mulVec (fun i => σ (v i))
  have hact_one : ∀ v, act 1 v = v := fun v => by
    simp only [act, hQ1, Matrix.one_mulVec]; rfl
  have hact_mul : ∀ σ τ v, act (σ * τ) v = act σ (act τ v) := fun σ τ v => by
    simp only [act, hQ σ τ, ← Matrix.mulVec_mulVec]
    rw [hmap_mulVec]
    rfl
  have hact_add : ∀ σ u v, act σ (u + v) = act σ u + act σ v := fun σ u v => by
    simp only [act, Pi.add_apply, map_add]
    exact Matrix.mulVec_add _ _ _
  have hact_smul : ∀ σ (c : K) v, act σ (c • v) = σ c • act σ v := fun σ c v => by
    change (Q σ : Matrix (Fin N) (Fin N) K).mulVec (fun i => σ (c * v i)) = _
    have hsm : (fun i => σ (c * v i)) = σ c • (fun i => σ (v i)) := by
      ext i; simp [map_mul]
    rw [hsm]
    exact Matrix.mulVec_smul _ _ _
  let W : Set (Fin N → K) := {v | ∀ σ : K ≃ₐ[F] K, act σ v = v}
  have hspan_top : Submodule.span K W = ⊤ := by
    by_contra hne
    let S := Submodule.span K W
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    have hT_ne : T ≠ ⊥ := by
      intro hT0; apply hne
      have hsup := hST.sup_eq_top
      rw [hT0, sup_bot_eq] at hsup
      exact hsup
    obtain ⟨v0, hv0T, hv0_ne⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hT_ne : ⊥ < T)
    have hi0 : ∃ i0 : Fin N, v0 i0 ≠ 0 := by
      by_contra h; push Not at h; exact hv0_ne (funext h)
    obtain ⟨i0, hi0⟩ := hi0
    let p : (Fin N → K) →ₗ[K] T := Submodule.linearProjOfIsCompl T S hST.symm
    let φ : (Fin N → K) →ₗ[K] K := (LinearMap.proj i0).comp (T.subtype.comp p)
    have hφ_S : ∀ v ∈ S, φ v = 0 := fun v hv => by
      change (p v).1 i0 = 0
      have hp0 : p v = 0 := Submodule.linearProjOfIsCompl_apply_right hST.symm ⟨v, hv⟩
      rw [hp0]; rfl
    have hφ_v0 : φ v0 = v0 i0 := by
      change (p v0).1 i0 = v0 i0
      have hpv : p v0 = ⟨v0, hv0T⟩ := Submodule.linearProjOfIsCompl_apply_left hST.symm ⟨v0, hv0T⟩
      rw [hpv]
    have htr_mem : ∀ (a : K) (w : Fin N → K), (∑ τ : K ≃ₐ[F] K, act τ (a • w)) ∈ W := fun a w σ => by
      have hact_sum : ∀ (s : Finset (K ≃ₐ[F] K)) (f : (K ≃ₐ[F] K) → Fin N → K),
          act σ (∑ τ ∈ s, f τ) = ∑ τ ∈ s, act σ (f τ) := fun s f => by
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty, act]
          have h0 : (fun i : Fin N => σ ((0 : Fin N → K) i)) = 0 := funext fun _ => map_zero σ
          rw [h0, Matrix.mulVec_zero]
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, hact_add, ih]
      rw [hact_sum]
      simp_rw [← hact_mul]
      exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
    have hφ_zero : ∀ w : Fin N → K, ∀ τ : K ≃ₐ[F] K, φ (act τ w) = 0 := fun w => by
      have hlin_comb : ∑ τ : K ≃ₐ[F] K, φ (act τ w) • (τ.toAlgHom.toLinearMap : K →ₗ[F] K) = 0 := by
        apply LinearMap.ext; intro a
        have h0 : φ (∑ τ : K ≃ₐ[F] K, act τ (a • w)) = 0 :=
          hφ_S _ (Submodule.subset_span (htr_mem a w))
        rw [map_sum] at h0
        have hterm : ∀ τ : K ≃ₐ[F] K, φ (act τ (a • w)) = φ (act τ w) * τ a := fun τ => by
          rw [hact_smul, map_smul, smul_eq_mul, mul_comm]
        simp_rw [hterm] at h0
        simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h0
      have hli : LinearIndependent K (fun τ : K ≃ₐ[F] K => (τ.toAlgHom.toLinearMap : K →ₗ[F] K)) :=
        (linearIndependent_algHom_toLinearMap F K K).comp (fun τ : K ≃ₐ[F] K => τ.toAlgHom)
          AlgEquiv.coe_toAlgHom_injective
      exact Fintype.linearIndependent_iff.mp hli _ hlin_comb
    have hcontra := hφ_zero v0 1
    rw [hact_one, hφ_v0] at hcontra
    exact hi0 hcontra
  obtain ⟨b, hbW, hb_span, hb_li⟩ := exists_linearIndependent K W
  let bas : Module.Basis b K (Fin N → K) :=
    Module.Basis.mk hb_li (by rw [Subtype.range_coe, hb_span, hspan_top])
  haveI : Finite b := Module.Finite.finite_basis bas
  haveI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = N := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun]
  let e : Fin N ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  let basN : Module.Basis (Fin N) K (Fin N → K) := bas.reindex e.symm
  let L : (Fin N → K) ≃ₗ[K] (Fin N → K) := basN.equivFun.symm
  let Rmat : Matrix (Fin N) (Fin N) K := LinearMap.toMatrix' L.toLinearMap
  let Rinv : Matrix (Fin N) (Fin N) K := LinearMap.toMatrix' L.symm.toLinearMap
  have hRR : Rmat * Rinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hc : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.toMatrix'_id]
  have hRR' : Rinv * Rmat = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hc : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.toMatrix'_id]
  have hR_col : ∀ j : Fin N, (fun i => Rmat i j) = (e j).1 := fun j => by
    ext i
    have h1 : Rmat.mulVec (Pi.single j 1) = L (Pi.single j 1) := by
      change (Matrix.toLin' (LinearMap.toMatrix' L.toLinearMap)) (Pi.single j 1) = L (Pi.single j 1)
      simp
    have h2 : L (Pi.single j 1) = basN j := by
      change basN.equivFun.symm (Pi.single j 1) = basN j
      apply basN.equivFun.injective
      ext k
      simp [Module.Basis.equivFun_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    have h3 : Rmat i j = (Rmat.mulVec (Pi.single j 1)) i := by
      simp [Matrix.mulVec_single]
    rw [h3, h1, h2, Module.Basis.reindex_apply]
    simp [bas]
  refine ⟨⟨Rmat, Rinv, hRR, hRR'⟩, fun σ => ?_⟩
  ext i j
  have hcol_σ : (fun k => (Rmat.map σ) k j) = (fun k => σ ((e j).1 k)) := by
    ext k; simp [← hR_col j]
  have hmul_j : ((Q σ : Matrix (Fin N) (Fin N) K) * Rmat.map σ) i j =
      ((Q σ : Matrix (Fin N) (Fin N) K).mulVec (fun k => (Rmat.map σ) k j)) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul_j, hcol_σ]
  change (act σ (e j).1) i = Rmat i j
  have heW : (e j).1 ∈ W := hbW (e j).2
  rw [heW σ, ← hR_col j]

/-- Coordinatewise `k`-fold Kronecker power of a matrix `M : Matrix (Fin n) (Fin n) K`. -/
def kronPow (k n : ℕ) {K : Type*} [CommRing K] (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) K :=
  fun f g => ∏ i : Fin k, M (f i) (g i)

lemma kronPow_one (k n : ℕ) {K : Type*} [CommRing K] :
    kronPow k n (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext f g
  simp only [kronPow, Matrix.one_apply]
  by_cases h : f = g
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ i : Fin k, f i ≠ g i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma kronPow_mul (k n : ℕ) {K : Type*} [CommRing K]
    (A B : Matrix (Fin n) (Fin n) K) :
    kronPow k n (A * B) = kronPow k n A * kronPow k n B := by
  ext f g
  simp only [kronPow, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_mul_distrib]

lemma kronPow_smul (k n : ℕ) {K : Type*} [CommRing K]
    (c : K) (M : Matrix (Fin n) (Fin n) K) :
    kronPow k n (c • M) = (c ^ k) • kronPow k n M := by
  ext f g
  simp only [kronPow, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma kronPow_map (k n : ℕ) {K L : Type*} [CommRing K] [CommRing L]
    (σ : K →+* L) (M : Matrix (Fin n) (Fin n) K) :
    (kronPow k n M).map σ = kronPow k n (M.map σ) := by
  ext f g
  simp [kronPow, map_prod]

/-- Equivalence `(Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n)` appending one coordinate. -/
def finFunSnocEquiv (k n : ℕ) : (Fin k → Fin n) × Fin n ≃ (Fin (k + 1) → Fin n) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f

/-- Equivariant Galois splitting of `tensorPow F A k` from a Galois splitting of `A`. -/
lemma exists_galois_tensorPow_splitting {F K A : Type u} [Field F] [Field K] [Algebra F K]
    [Ring A] [Algebra F A] {n : ℕ}
    (φ : (K ⊗[F] A) ≃ₐ[K] Matrix (Fin n) (Fin n) K)
    (P : (K ≃ₐ[F] K) → (Matrix (Fin n) (Fin n) K)ˣ)
    (hP : ∀ (σ : K ≃ₐ[F] K) (x : K ⊗[F] A),
      φ (Algebra.TensorProduct.congr σ AlgEquiv.refl x) =
        (P σ : Matrix (Fin n) (Fin n) K) * (φ x).map σ *
          ((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1) :
    ∀ k : ℕ, ∃ (φk : (K ⊗[F] tensorPow F A k) ≃ₐ[K] Matrix (Fin k → Fin n) (Fin k → Fin n) K),
      ∀ (σ : K ≃ₐ[F] K) (x : K ⊗[F] tensorPow F A k),
        φk (Algebra.TensorProduct.congr σ AlgEquiv.refl x) =
          kronPow k n (P σ : Matrix (Fin n) (Fin n) K) * (φk x).map σ *
            kronPow k n (((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) := by
  intro k
  induction k with
  | zero =>
    let eq0 : K ≃ₐ[K] Matrix (Fin 0 → Fin n) (Fin 0 → Fin n) K :=
      { toFun := fun c _ _ => c
        invFun := fun M => M Fin.elim0 Fin.elim0
        left_inv := fun _ => rfl
        right_inv := fun M => by
          ext f g
          have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
          have hg : g = Fin.elim0 := funext fun i => Fin.elim0 i
          subst hf; subst hg; rfl
        map_mul' := fun c1 c2 => by
          ext f g
          change c1 * c2 = ∑ x : Fin 0 → Fin n, c1 * c2
          have huniv : (Finset.univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} := by
            ext h
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact funext fun i => Fin.elim0 i
          rw [huniv, Finset.sum_singleton]
        map_add' := fun _ _ => rfl
        commutes' := fun c => by
          ext f g
          have hf : f = g := funext fun i => Fin.elim0 i
          subst hf; simp [Matrix.algebraMap_matrix_apply] }
    refine ⟨(Algebra.TensorProduct.rid F K K).trans eq0, fun σ x => ?_⟩
    have hk1 : kronPow 0 n (P σ : Matrix (Fin n) (Fin n) K) = 1 := by
      ext p q; have : p = q := funext fun i => Fin.elim0 i; subst this; simp [kronPow]
    have hk2 : kronPow 0 n (((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) = 1 := by
      ext p q; have : p = q := funext fun i => Fin.elim0 i; subst this; simp [kronPow]
    rw [hk1, hk2, Matrix.one_mul, Matrix.mul_one]
    have h0 : ∀ y : K ⊗[F] F,
        ((Algebra.TensorProduct.rid F K K).trans eq0) (Algebra.TensorProduct.congr σ AlgEquiv.refl y) =
        (((Algebra.TensorProduct.rid F K K).trans eq0) y).map σ := fun y => by
      induction y using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero]
        ext f g; exact (map_zero σ).symm
      | add u v hu hv =>
        have hma : ∀ U V : Matrix (Fin 0 → Fin n) (Fin 0 → Fin n) K,
            (U + V).map σ = U.map σ + V.map σ := fun U V => by ext i j; exact map_add σ _ _
        rw [map_add, map_add, map_add, hma, hu, hv]
      | tmul c r =>
        ext f g
        change (Algebra.TensorProduct.rid F K K (σ c ⊗ₜ[F] r)) =
          σ (Algebra.TensorProduct.rid F K K (c ⊗ₜ[F] r))
        rw [Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul,
          Algebra.smul_def, Algebra.smul_def, map_mul, σ.commutes]
    exact h0 x
  | succ k ih =>
    obtain ⟨φk, hφk⟩ := ih
    let step : (K ⊗[F] (tensorPow F A k ⊗[F] A)) ≃ₐ[K]
        Matrix (Fin (k + 1) → Fin n) (Fin (k + 1) → Fin n) K :=
      (baseChangeTensorAlgEquiv F K (tensorPow F A k) A).trans <|
      (Algebra.TensorProduct.congr φk φ).trans <|
      (Matrix.kroneckerTMulAlgEquiv (Fin k → Fin n) (Fin n) K K K K).trans <|
      (AlgEquiv.mapMatrix (Algebra.TensorProduct.lid K K)).trans <|
      (Matrix.reindexAlgEquiv K K (finFunSnocEquiv k n))
    refine ⟨step, fun σ x => ?_⟩
    have hstep_tmul : ∀ (c : K) (bk : tensorPow F A k) (a : A),
        step (c ⊗ₜ[F] (bk ⊗ₜ[F] a)) =
          Matrix.reindex (finFunSnocEquiv k n) (finFunSnocEquiv k n)
            (Matrix.kroneckerMap (· * ·) (φk (c ⊗ₜ[F] bk)) (φ (1 ⊗ₜ[F] a))) := fun c bk a => by
      have hbc : baseChangeTensorAlgEquiv F K (tensorPow F A k) A (c ⊗ₜ[F] (bk ⊗ₜ[F] a)) =
          (c ⊗ₜ[F] bk) ⊗ₜ[K] (1 ⊗ₜ[F] a) := by
        apply (baseChangeTensorAlgEquiv F K (tensorPow F A k) A).symm.injective
        rw [AlgEquiv.symm_apply_apply]
        symm
        change (c ⊗ₜ[F] (bk ⊗ₜ[F] (1 : A))) * ((1 : K) ⊗ₜ[F] ((1 : tensorPow F A k) ⊗ₜ[F] a)) = _
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      change (Matrix.reindexAlgEquiv K K (finFunSnocEquiv k n))
        ((AlgEquiv.mapMatrix (Algebra.TensorProduct.lid K K))
          ((Matrix.kroneckerTMulAlgEquiv (Fin k → Fin n) (Fin n) K K K K)
            ((Algebra.TensorProduct.congr φk φ)
              ((baseChangeTensorAlgEquiv F K (tensorPow F A k) A) (c ⊗ₜ[F] (bk ⊗ₜ[F] a)))))) = _
      rw [hbc]
      change (Matrix.reindex (finFunSnocEquiv k n) (finFunSnocEquiv k n))
        ((Matrix.kroneckerMap (· ⊗ₜ[K] ·) (φk (c ⊗ₜ[F] bk)) (φ (1 ⊗ₜ[F] a))).map
          (Algebra.TensorProduct.lid K K)) = _
      ext f g
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    have hkron_snoc : ∀ (M : Matrix (Fin n) (Fin n) K),
        kronPow (k + 1) n M =
          Matrix.reindex (finFunSnocEquiv k n) (finFunSnocEquiv k n)
            (Matrix.kroneckerMap (· * ·) (kronPow k n M) M) := fun M => by
      ext f g
      simp only [kronPow, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        finFunSnocEquiv, Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc, Fin.init]
    have hstep_main : ∀ y : K ⊗[F] (tensorPow F A k ⊗[F] A),
        step (Algebra.TensorProduct.congr σ AlgEquiv.refl y) =
          kronPow (k + 1) n (P σ : Matrix (Fin n) (Fin n) K) * (step y).map σ *
            kronPow (k + 1) n (((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero]
        have h0 : (0 : Matrix (Fin (k + 1) → Fin n) (Fin (k + 1) → Fin n) K).map σ = 0 := by
          ext f g; exact map_zero σ
        rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      | add u v hu hv =>
        have hma : ∀ U V : Matrix (Fin (k + 1) → Fin n) (Fin (k + 1) → Fin n) K,
            (U + V).map σ = U.map σ + V.map σ := fun U V => by ext i j; exact map_add σ _ _
        rw [map_add, map_add, map_add, hma, Matrix.mul_add, Matrix.add_mul, hu, hv]
      | tmul c bka =>
        induction bka using TensorProduct.induction_on with
        | zero =>
          rw [TensorProduct.tmul_zero, map_zero, map_zero]
          have h0 : (0 : Matrix (Fin (k + 1) → Fin n) (Fin (k + 1) → Fin n) K).map σ = 0 := by
            ext f g; exact map_zero σ
          rw [h0, Matrix.mul_zero, Matrix.zero_mul]
        | add u v hu hv =>
          have hma : ∀ U V : Matrix (Fin (k + 1) → Fin n) (Fin (k + 1) → Fin n) K,
              (U + V).map σ = U.map σ + V.map σ := fun U V => by ext i j; exact map_add σ _ _
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, hma,
            Matrix.mul_add, Matrix.add_mul, hu, hv]
        | tmul bk a =>
          have hcongr : Algebra.TensorProduct.congr σ
              (AlgEquiv.refl (R := F) (A₁ := tensorPow F A k ⊗[F] A))
              (c ⊗ₜ[F] (bk ⊗ₜ[F] a)) = σ c ⊗ₜ[F] (bk ⊗ₜ[F] a) := rfl
          rw [hcongr, hstep_tmul (σ c) bk a, hstep_tmul c bk a]
          have h1 : φk (σ c ⊗ₜ[F] bk) =
              kronPow k n (P σ : Matrix (Fin n) (Fin n) K) * (φk (c ⊗ₜ[F] bk)).map σ *
                kronPow k n (((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) :=
            hφk σ (c ⊗ₜ[F] bk)
          have h2 : φ ((1 : K) ⊗ₜ[F] a) =
              (P σ : Matrix (Fin n) (Fin n) K) * (φ ((1 : K) ⊗ₜ[F] a)).map σ *
                (((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) := by
            have := hP σ ((1 : K) ⊗ₜ[F] a)
            have hσ1 : Algebra.TensorProduct.congr σ (AlgEquiv.refl (R := F) (A₁ := A)) ((1 : K) ⊗ₜ[F] a) =
                (1 : K) ⊗ₜ[F] a := by
              change σ 1 ⊗ₜ[F] a = 1 ⊗ₜ[F] a; rw [map_one]
            rwa [hσ1] at this
          have hmap_kr : (Matrix.reindex (finFunSnocEquiv k n) (finFunSnocEquiv k n)
              (Matrix.kroneckerMap (· * ·) (φk (c ⊗ₜ[F] bk)) (φ ((1 : K) ⊗ₜ[F] a)))).map σ =
              Matrix.reindex (finFunSnocEquiv k n) (finFunSnocEquiv k n)
                (Matrix.kroneckerMap (· * ·) ((φk (c ⊗ₜ[F] bk)).map σ) ((φ ((1 : K) ⊗ₜ[F] a)).map σ)) := by
            ext f g
            simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul]
          rw [hmap_kr, hkron_snoc (P σ : Matrix (Fin n) (Fin n) K),
            hkron_snoc (((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)]
          conv_lhs => rw [h1, h2]
          have hre_mul : ∀ U V : Matrix ((Fin k → Fin n) × Fin n) ((Fin k → Fin n) × Fin n) K,
              Matrix.reindex (finFunSnocEquiv k n) (finFunSnocEquiv k n) U *
                Matrix.reindex (finFunSnocEquiv k n) (finFunSnocEquiv k n) V =
              Matrix.reindex (finFunSnocEquiv k n) (finFunSnocEquiv k n) (U * V) := fun U V =>
            ((Matrix.reindexAlgEquiv K K (finFunSnocEquiv k n)).map_mul U V).symm
          rw [hre_mul, hre_mul, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    exact hstep_main x

/-- Main Galois descent theorem: if `A` splits over a finite Galois extension `K/F` of matrix size `n > 0`,
then `tensorPow F A n` is split over `F`! -/
theorem tensorPow_split_of_galois_splitting {F K A : Type u} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    [Ring A] [Algebra F A] [IsSimpleRing A] [FiniteDimensional F A]
    {n : ℕ} (hn : 0 < n)
    (φ : (K ⊗[F] A) ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    BrauerEq F (tensorPow F A n) F := by
  classical
  have hmap_mul_any : ∀ {m : ℕ} (σ : K ≃ₐ[F] K) (U V : Matrix (Fin m) (Fin m) K),
      (U * V).map σ = U.map σ * V.map σ := fun σ U V => by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  -- Step 1: For each `σ ∈ Gal(K/F)`, extract `P σ ∈ GL_n(K)` via Skolem-Noether.
  have hP_ex : ∀ σ : K ≃ₐ[F] K, ∃ P : (Matrix (Fin n) (Fin n) K)ˣ,
      ∀ x : K ⊗[F] A,
        φ (Algebra.TensorProduct.congr σ AlgEquiv.refl x) =
          (P : Matrix (Fin n) (Fin n) K) * (φ x).map σ *
            ((P⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) := by
    intro σ
    let fσ : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
      { toFun := fun X => φ (Algebra.TensorProduct.congr σ AlgEquiv.refl (φ.symm (X.map σ.symm)))
        invFun := fun Y => (φ (Algebra.TensorProduct.congr σ.symm AlgEquiv.refl (φ.symm Y))).map σ
        left_inv := fun X => by
          dsimp only
          have h1 : Algebra.TensorProduct.congr σ.symm (AlgEquiv.refl (R := F) (A₁ := A))
              (Algebra.TensorProduct.congr σ AlgEquiv.refl (φ.symm (X.map σ.symm))) =
              φ.symm (X.map σ.symm) := by
            generalize φ.symm (X.map σ.symm) = w
            induction w using TensorProduct.induction_on with
            | zero => simp
            | tmul c a => change (σ.symm (σ c)) ⊗ₜ[F] a = c ⊗ₜ[F] a; simp
            | add u v hu hv => rw [map_add, map_add, hu, hv]
          rw [AlgEquiv.symm_apply_apply, h1, AlgEquiv.apply_symm_apply]
          ext i j; simp
        right_inv := fun Y => by
          dsimp only
          have hmap : ((φ (Algebra.TensorProduct.congr σ.symm AlgEquiv.refl (φ.symm Y))).map σ).map σ.symm =
              φ (Algebra.TensorProduct.congr σ.symm AlgEquiv.refl (φ.symm Y)) := by
            ext i j; simp
          rw [hmap, AlgEquiv.symm_apply_apply]
          have h2 : Algebra.TensorProduct.congr σ (AlgEquiv.refl (R := F) (A₁ := A))
              (Algebra.TensorProduct.congr σ.symm AlgEquiv.refl (φ.symm Y)) = φ.symm Y := by
            generalize φ.symm Y = w
            induction w using TensorProduct.induction_on with
            | zero => simp
            | tmul c a => change (σ (σ.symm c)) ⊗ₜ[F] a = c ⊗ₜ[F] a; simp
            | add u v hu hv => rw [map_add, map_add, hu, hv]
          rw [h2, AlgEquiv.apply_symm_apply]
        map_mul' := fun X Y => by
          rw [hmap_mul_any σ.symm X Y, map_mul, map_mul, map_mul]
        map_add' := fun X Y => by
          have ha : (X + Y).map σ.symm = X.map σ.symm + Y.map σ.symm := by ext i j; simp
          rw [ha, map_add, map_add, map_add]
        commutes' := fun c => by
          have hs : (algebraMap K (Matrix (Fin n) (Fin n) K) c).map σ.symm =
              algebraMap K (Matrix (Fin n) (Fin n) K) (σ.symm c) := by
            ext i j; by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
          rw [hs, φ.symm.commutes]
          change φ (Algebra.TensorProduct.congr σ AlgEquiv.refl (σ.symm c ⊗ₜ[F] 1)) = _
          have hcg : Algebra.TensorProduct.congr σ (AlgEquiv.refl (R := F) (A₁ := A)) (σ.symm c ⊗ₜ[F] 1) =
              c ⊗ₜ[F] 1 := by
            change σ (σ.symm c) ⊗ₜ[F] 1 = c ⊗ₜ[F] 1; simp
          rw [hcg]
          exact φ.commutes c }
    obtain ⟨P, hP⟩ := exists_conj_of_matrix_algEquiv hn fσ
    refine ⟨P, fun x => ?_⟩
    have hX := hP ((φ x).map σ)
    have hmap : ((φ x).map σ).map σ.symm = φ x := by ext i j; simp
    simpa [fσ, hmap] using hX
  choose P hP using hP_ex
  -- Step 2: 2-cocycle scalar `c σ τ` from `P σ * (P τ).map σ = c σ τ • P (σ * τ)`.
  have hc_ex : ∀ σ τ : K ≃ₐ[F] K, ∃ c : K, c ≠ 0 ∧
      (P σ : Matrix (Fin n) (Fin n) K) * (P τ : Matrix (Fin n) (Fin n) K).map σ =
        c • (P (σ * τ) : Matrix (Fin n) (Fin n) K) := by
    intro σ τ
    let M : Matrix (Fin n) (Fin n) K :=
      (((P (σ * τ))⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
        ((P σ : Matrix (Fin n) (Fin n) K) * (P τ : Matrix (Fin n) (Fin n) K).map σ)
    have hM_center : M ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) K) := by
      rw [Subalgebra.mem_center_iff]
      intro Y
      let x : K ⊗[F] A := φ.symm (Y.map (σ * τ).symm)
      have hφx : (φ x).map (σ * τ) = Y := by
        rw [AlgEquiv.apply_symm_apply]; ext i j; simp
      have h1 := hP (σ * τ) x
      have h2 := hP σ (Algebra.TensorProduct.congr τ AlgEquiv.refl x)
      have h3 := hP τ x
      have hcomp : Algebra.TensorProduct.congr (σ * τ) (AlgEquiv.refl (R := F) (A₁ := A)) x =
          Algebra.TensorProduct.congr σ AlgEquiv.refl (Algebra.TensorProduct.congr τ AlgEquiv.refl x) := by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul k a => rfl
        | add u v hu hv => simp [map_add, hu, hv]
      rw [hcomp] at h1
      have heq := h1.symm.trans h2
      rw [h3] at heq
      have hmap_mul : ((P τ : Matrix (Fin n) (Fin n) K) * (φ x).map τ *
          (((P τ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)).map σ =
          (P τ : Matrix (Fin n) (Fin n) K).map σ * Y *
          (((P τ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K).map σ := by
        rw [hmap_mul_any σ, hmap_mul_any σ]
        have hY : ((φ x).map τ).map σ = Y := by rw [← hφx]; ext i j; rfl
        rw [hY]
      rw [hφx, hmap_mul] at heq
      have hAB : (P (σ * τ) : Matrix (Fin n) (Fin n) K) * Y *
          (((P (σ * τ))⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
          ((P σ : Matrix (Fin n) (Fin n) K) * (P τ : Matrix (Fin n) (Fin n) K).map σ) =
          (P σ : Matrix (Fin n) (Fin n) K) * (P τ : Matrix (Fin n) (Fin n) K).map σ * Y := by
        rw [heq]
        calc (P σ : Matrix (Fin n) (Fin n) K) *
              ((P τ : Matrix (Fin n) (Fin n) K).map σ * Y *
                (((P τ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K).map σ) *
              (((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
              ((P σ : Matrix (Fin n) (Fin n) K) * (P τ : Matrix (Fin n) (Fin n) K).map σ)
            = (P σ : Matrix (Fin n) (Fin n) K) * (P τ : Matrix (Fin n) (Fin n) K).map σ * Y *
              ((((P τ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K).map σ *
                ((((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *
                  (P σ : Matrix (Fin n) (Fin n) K)) *
                (P τ : Matrix (Fin n) (Fin n) K).map σ) := by simp only [Matrix.mul_assoc]
          _ = (P σ : Matrix (Fin n) (Fin n) K) * (P τ : Matrix (Fin n) (Fin n) K).map σ * Y := by
              have hinv2 : (((P τ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K).map σ *
                  (P τ : Matrix (Fin n) (Fin n) K).map σ = 1 := by
                rw [← hmap_mul_any σ, Units.inv_mul]
                ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
              rw [Units.inv_mul, Matrix.mul_one, hinv2, Matrix.mul_one]
      have hleft := congrArg (fun Z => (((P (σ * τ))⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) * Z) hAB
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at hleft
      simpa only [M, Matrix.mul_assoc] using hleft
    have hbot : M ∈ (⊥ : Subalgebra K (Matrix (Fin n) (Fin n) K)) :=
      Algebra.IsCentral.out hM_center
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hbot
    have hPM : (P σ : Matrix (Fin n) (Fin n) K) * (P τ : Matrix (Fin n) (Fin n) K).map σ =
        c • (P (σ * τ) : Matrix (Fin n) (Fin n) K) := by
      have h1 := congrArg (fun Z => (P (σ * τ) : Matrix (Fin n) (Fin n) K) * Z) hc.symm
      simp only [M, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at h1
      rw [h1, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hPM
      have hdet := congrArg Matrix.det hPM
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      rw [Matrix.det_mul, Matrix.det_zero] at hdet
      have hd1 : (P σ : Matrix (Fin n) (Fin n) K).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp (P σ).isUnit |>.ne_zero
      have hd2 : ((P τ : Matrix (Fin n) (Fin n) K).map σ).det ≠ 0 := by
        change (σ.toRingHom.mapMatrix (P τ : Matrix (Fin n) (Fin n) K)).det ≠ 0
        rw [← RingHom.map_det σ.toRingHom]
        exact map_ne_zero_iff _ σ.injective |>.mpr ((Matrix.isUnit_iff_isUnit_det _).mp (P τ).isUnit |>.ne_zero)
      exact mul_ne_zero hd1 hd2 hdet
    exact ⟨c, hc_ne, hPM⟩
  choose c hc_ne hc_eq using hc_ex
  -- Step 3: Build the 1-cocycle `Q σ := (det (P σ))⁻¹ • kronPow n n (P σ)` reindexed to `Fin (n ^ n)`.
  let eqIdx : (Fin n → Fin n) ≃ Fin (n ^ n) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
  have hre_mul : ∀ U V : Matrix (Fin n → Fin n) (Fin n → Fin n) K,
      Matrix.reindex eqIdx eqIdx U * Matrix.reindex eqIdx eqIdx V =
      Matrix.reindex eqIdx eqIdx (U * V) := fun U V =>
    ((Matrix.reindexAlgEquiv K K eqIdx).map_mul U V).symm
  have hre_one : Matrix.reindex eqIdx eqIdx (1 : Matrix (Fin n → Fin n) (Fin n → Fin n) K) = 1 :=
    (Matrix.reindexAlgEquiv K K eqIdx).map_one
  let detP : (K ≃ₐ[F] K) → K := fun σ => (P σ : Matrix (Fin n) (Fin n) K).det
  have hdetP_ne : ∀ σ, detP σ ≠ 0 := fun σ =>
    ((Matrix.isUnit_iff_isUnit_det _).mp (P σ).isUnit).ne_zero
  have hdet_coc : ∀ σ τ, detP σ * σ (detP τ) = (c σ τ) ^ n * detP (σ * τ) := fun σ τ => by
    have h1 := congrArg Matrix.det (hc_eq σ τ)
    have hdet_map : ((P τ : Matrix (Fin n) (Fin n) K).map σ).det = σ (detP τ) := by
      change (σ.toRingHom.mapMatrix (P τ : Matrix (Fin n) (Fin n) K)).det = _
      rw [← RingHom.map_det σ.toRingHom]; rfl
    rw [Matrix.det_mul, hdet_map, Matrix.det_smul, Fintype.card_fin] at h1
    exact h1
  let Qmat : (K ≃ₐ[F] K) → Matrix (Fin (n ^ n)) (Fin (n ^ n)) K :=
    fun σ => Matrix.reindex eqIdx eqIdx ((detP σ)⁻¹ • kronPow n n (P σ : Matrix (Fin n) (Fin n) K))
  let Qinv : (K ≃ₐ[F] K) → Matrix (Fin (n ^ n)) (Fin (n ^ n)) K :=
    fun σ => Matrix.reindex eqIdx eqIdx ((detP σ) • kronPow n n (((P σ)⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K))
  have hQ_unit : ∀ σ, Qmat σ * Qinv σ = 1 ∧ Qinv σ * Qmat σ = 1 := fun σ => by
    constructor <;>
    · simp only [Qmat, Qinv]
      rw [hre_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← kronPow_mul]
      first | rw [inv_mul_cancel₀ (hdetP_ne σ), Units.mul_inv]
            | rw [mul_inv_cancel₀ (hdetP_ne σ), Units.inv_mul]
      rw [one_smul, kronPow_one, hre_one]
  let Q : (K ≃ₐ[F] K) → (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ :=
    fun σ => ⟨Qmat σ, Qinv σ, (hQ_unit σ).1, (hQ_unit σ).2⟩
  have hQ_coc : ∀ σ τ : K ≃ₐ[F] K,
      (Q (σ * τ) : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) =
        (Q σ : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) * (Q τ : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K).map σ := by
    intro σ τ
    change Qmat (σ * τ) = Qmat σ * (Qmat τ).map σ
    have hmapQ : (Qmat τ).map σ =
        Matrix.reindex eqIdx eqIdx ((σ (detP τ))⁻¹ • kronPow n n ((P τ : Matrix (Fin n) (Fin n) K).map σ)) := by
      ext i j
      simp [Qmat, Matrix.reindex_apply, Matrix.submatrix_apply, kronPow, map_mul, map_inv₀, map_prod]
    rw [hmapQ]
    simp only [Qmat]
    rw [hre_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← kronPow_mul, hc_eq σ τ,
      kronPow_smul, smul_smul]
    congr 2
    have hd1 : detP σ * σ (detP τ) ≠ 0 := mul_ne_zero (hdetP_ne σ) (map_ne_zero_iff _ σ.injective |>.mpr (hdetP_ne τ))
    have hinv_eq : (detP σ)⁻¹ * (σ (detP τ))⁻¹ * (c σ τ) ^ n = (detP (σ * τ))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      calc (detP σ)⁻¹ * (σ (detP τ))⁻¹ * (c σ τ) ^ n * detP (σ * τ)
          = (detP σ * σ (detP τ))⁻¹ * ((c σ τ) ^ n * detP (σ * τ)) := by rw [mul_inv]; ring
        _ = (detP σ * σ (detP τ))⁻¹ * (detP σ * σ (detP τ)) := by rw [hdet_coc σ τ]
        _ = 1 := inv_mul_cancel₀ hd1
    calc (detP (σ * τ))⁻¹ = (detP σ)⁻¹ * (σ (detP τ))⁻¹ * (c σ τ) ^ n := hinv_eq.symm
      _ = (detP σ)⁻¹ * (σ (detP τ))⁻¹ * (c σ τ) ^ n := rfl
      _ = ((detP σ)⁻¹ * (σ (detP τ))⁻¹) * (c σ τ) ^ n := rfl
  -- Step 4: Apply Speiser's Lemma to get `R ∈ GL_{n^n}(K)` with `Q σ * R.map σ = R`.
  obtain ⟨R, hR⟩ := speiser_gl_cocycle Q hQ_coc
  -- Step 5: Equivariant splitting `φn` of `tensorPow F A n`, conjugate by `R⁻¹`, descend to `F`.
  obtain ⟨φn, hφn⟩ := exists_galois_tensorPow_splitting φ P hP n
  let φn' : (K ⊗[F] tensorPow F A n) ≃ₐ[K] Matrix (Fin (n ^ n)) (Fin (n ^ n)) K :=
    φn.trans (Matrix.reindexAlgEquiv K K eqIdx)
  have hφn'_eq : ∀ (σ : K ≃ₐ[F] K) (x : K ⊗[F] tensorPow F A n),
      φn' (Algebra.TensorProduct.congr σ AlgEquiv.refl x) =
        (Q σ : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) * (φn' x).map σ *
          ((Q σ)⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 := fun σ x => by
    change Matrix.reindex eqIdx eqIdx (φn (Algebra.TensorProduct.congr σ AlgEquiv.refl x)) =
      Qmat σ * (Matrix.reindex eqIdx eqIdx (φn x)).map σ * Qinv σ
    rw [hφn σ x]
    have hmap_re : (Matrix.reindex eqIdx eqIdx (φn x)).map σ =
        Matrix.reindex eqIdx eqIdx ((φn x).map σ) := by
      ext i j; rfl
    rw [hmap_re]
    simp only [Qmat, Qinv]
    rw [hre_mul, hre_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (hdetP_ne σ), one_smul]
  let conjR : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K ≃ₐ[K] Matrix (Fin (n ^ n)) (Fin (n ^ n)) K :=
    { toFun := fun M => (R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 * M * (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)
      invFun := fun M => (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) * M * (R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1
      left_inv := fun M => by simp [Matrix.mul_assoc]
      right_inv := fun M => by simp [Matrix.mul_assoc]
      map_mul' := fun M1 M2 => by simp [Matrix.mul_assoc]
      map_add' := fun M1 M2 => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun k => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Units.inv_mul] }
  let Ψ : (K ⊗[F] tensorPow F A n) ≃ₐ[K] Matrix (Fin (n ^ n)) (Fin (n ^ n)) K := φn'.trans conjR
  have hΨ_fixed : ∀ (a : tensorPow F A n) (σ : K ≃ₐ[F] K),
      (Ψ (1 ⊗ₜ[F] a)).map σ = Ψ (1 ⊗ₜ[F] a) := fun a σ => by
    have h1 : φn' (1 ⊗ₜ[F] a) =
        (Q σ : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) * (φn' (1 ⊗ₜ[F] a)).map σ *
          ((Q σ)⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 := by
      have := hφn'_eq σ (1 ⊗ₜ[F] a)
      simpa using this
    have hRinv : (R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 *
        (Q σ : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) =
        ((R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1).map σ := by
      have hRinvR : (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K).map σ *
          ((R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1).map σ = 1 := by
        rw [← hmap_mul_any σ, Units.mul_inv]
        ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      calc (R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 * (Q σ : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)
          = (R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 *
              ((Q σ : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) * (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K).map σ) *
              ((R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1).map σ := by
            simp only [Matrix.mul_assoc, hRinvR, Matrix.mul_one]
        _ = (R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 * (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) *
              ((R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1).map σ := by rw [hR σ]
        _ = ((R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1).map σ := by
            rw [Units.inv_mul, Matrix.one_mul]
    have hQinvR : ((Q σ)⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 *
        (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) =
        (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K).map σ := by
      have := congrArg (fun Z => ((Q σ)⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 * Z) (hR σ)
      simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
      exact this.symm
    change ((R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 * φn' (1 ⊗ₜ[F] a) *
        (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)).map σ =
      (R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 * φn' (1 ⊗ₜ[F] a) *
        (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)
    rw [hmap_mul_any σ, hmap_mul_any σ]
    conv_rhs => rw [h1]
    calc ((R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1).map σ * (φn' (1 ⊗ₜ[F] a)).map σ *
          (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K).map σ
        = ((R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 * (Q σ : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)) *
          (φn' (1 ⊗ₜ[F] a)).map σ *
          (((Q σ)⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 * (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)) := by
          rw [hRinv, hQinvR]
      _ = (R⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1 *
          ((Q σ : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) * (φn' (1 ⊗ₜ[F] a)).map σ *
            ((Q σ)⁻¹ : (Matrix (Fin (n ^ n)) (Fin (n ^ n)) K)ˣ).1) *
          (R : Matrix (Fin (n ^ n)) (Fin (n ^ n)) K) := by simp only [Matrix.mul_assoc]
  have hΨ_mem : ∀ (a : tensorPow F A n) (i j : Fin (n ^ n)),
      ∃ r : F, algebraMap F K r = Ψ (1 ⊗ₜ[F] a) i j := fun a i j => by
    rw [← Set.mem_range, IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    exact congrFun (congrFun (hΨ_fixed a σ) i) j
  choose ψFun hψFun using hΨ_mem
  let ψ : tensorPow F A n →ₐ[F] Matrix (Fin (n ^ n)) (Fin (n ^ n)) F :=
    { toFun := fun a i j => ψFun a i j
      map_one' := by
        ext i j; apply (algebraMap F K).injective
        change algebraMap F K (ψFun 1 i j) = algebraMap F K ((1 : Matrix (Fin (n ^ n)) (Fin (n ^ n)) F) i j)
        rw [hψFun]
        have h1 : Ψ (1 ⊗ₜ[F] (1 : tensorPow F A n)) = 1 := by
          rw [← Algebra.TensorProduct.one_def, map_one]
        rw [h1]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      map_mul' := fun a b => by
        ext i j; apply (algebraMap F K).injective
        change algebraMap F K (ψFun (a * b) i j) =
          algebraMap F K (∑ k : Fin (n ^ n), ψFun a i k * ψFun b k j)
        rw [hψFun, map_sum]
        have htm : (1 : K) ⊗ₜ[F] (a * b) = ((1 : K) ⊗ₜ[F] a) * ((1 : K) ⊗ₜ[F] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [htm, map_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul, hψFun, hψFun]
      map_zero' := by
        ext i j; apply (algebraMap F K).injective
        change algebraMap F K (ψFun 0 i j) = algebraMap F K 0
        rw [hψFun, TensorProduct.tmul_zero, map_zero, map_zero]; rfl
      map_add' := fun a b => by
        ext i j; apply (algebraMap F K).injective
        change algebraMap F K (ψFun (a + b) i j) = algebraMap F K (ψFun a i j + ψFun b i j)
        rw [map_add, hψFun, hψFun, hψFun, TensorProduct.tmul_add, map_add]
        rfl
      commutes' := fun r => by
        ext i j; apply (algebraMap F K).injective
        change algebraMap F K (ψFun (algebraMap F (tensorPow F A n) r) i j) =
          algebraMap F K (algebraMap F (Matrix (Fin (n ^ n)) (Fin (n ^ n)) F) r i j)
        rw [hψFun]
        have hr : (1 : K) ⊗ₜ[F] algebraMap F (tensorPow F A n) r =
            algebraMap K (K ⊗[F] tensorPow F A n) (algebraMap F K r) := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            ← Algebra.algebraMap_eq_smul_one]
          rfl
        rw [hr, Ψ.commutes]
        by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij] }
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have hΨab : Ψ ((1 : K) ⊗ₜ[F] a) = Ψ ((1 : K) ⊗ₜ[F] b) := by
      ext i j
      rw [← hψFun a i j, ← hψFun b i j]
      exact congrArg (algebraMap F K) (congrFun (congrFun hab i) j)
    have htm : (1 : K) ⊗ₜ[F] (a - b) = 0 := by
      rw [TensorProduct.tmul_sub]
      exact sub_eq_zero.mpr (Ψ.injective hΨab)
    have hli : LinearIndependent F (fun _ : Fin 1 => (1 : K)) := by
      rw [Fintype.linearIndependent_iff]
      intro d hd i; fin_cases i
      simp only [Finset.univ_unique, Finset.sum_singleton] at hd
      exact (smul_eq_zero.mp hd).resolve_right one_ne_zero
    have hsum : ∑ _ : Fin 1, (1 : K) ⊗ₜ[F] (a - b) = 0 := by simpa using htm
    exact sub_eq_zero.mp (tmul_sum_eq_zero_of_linearIndependent hli hsum 0)
  have hfinA : Module.finrank F A = n * n := by
    have h1 : Module.finrank K (K ⊗[F] A) = n * n := by
      rw [φ.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
        Module.finrank_self, mul_one]
    rw [Module.finrank_baseChange] at h1
    exact h1
  have hfin_pow : ∀ k : ℕ, Module.finrank F (tensorPow F A k) = (n * n) ^ k := by
    intro k
    induction k with
    | zero => exact Module.finrank_self F
    | succ k ih =>
      change Module.finrank F (tensorPow F A k ⊗[F] A) = (n * n) ^ (k + 1)
      haveI : FiniteDimensional F (tensorPow F A k) := tensorPow_finiteDimensional F A k
      rw [Module.finrank_tensorProduct, ih, hfinA, pow_succ]
  have hfin_eq : Module.finrank F (tensorPow F A n) =
      Module.finrank F (Matrix (Fin (n ^ n)) (Fin (n ^ n)) F) := by
    rw [hfin_pow n, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one,
      mul_pow, ← pow_add, ← two_mul]
  haveI : FiniteDimensional F (tensorPow F A n) := tensorPow_finiteDimensional F A n
  have hψ_surj : Function.Surjective ψ := by
    have hlin_inj : Function.Injective ψ.toLinearMap := hψ_inj
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hlin_inj
  let eSplit : tensorPow F A n ≃ₐ[F] Matrix (Fin (n ^ n)) (Fin (n ^ n)) F :=
    AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  exact (BrauerEq.of_algEquiv eSplit).trans (BrauerEq.matrix_self (pow_pos hn n))

end ExpDividesIndex


section Common

/-- `E = F(δ)`, `δ² = d`, a quadratic field extension. -/
structure QData (F E : Type u) [Field F] [Field E] [Algebra F E] (d : Fˣ) where
  δ : E
  sq : δ ^ 2 = algebraMap F E (d : F)
  nsq : ∀ x : F, x ^ 2 ≠ (d : F)
  gen : ∀ e : E, ∃ x y : F, e = algebraMap F E x + algebraMap F E y * δ

/-- `A` is split by a finite tower of quadratic extensions of `F`. -/
inductive TowSplit : ∀ (F : Type u) [Field F] (A : Type u) [Ring A] [Algebra F A], Prop
  | base {F A : Type u} [Field F] [Ring A] [Algebra F A] (h : BrauerEq F A F) : TowSplit F A
  | step {F E A : Type u} [Field F] [Field E] [Algebra F E] [Ring A] [Algebra F A]
      (d : Fˣ) (h : QData F E d) (ht : TowSplit E (E ⊗[F] A)) : TowSplit F A

end Common
section AlgLemmas

lemma al_dvd_of_action {F D V : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [AddCommGroup V] [Module F V] (ρ : D →ₐ[F] Module.End F V) :
    Module.finrank F D ∣ Module.finrank F V := by
  let _ : Module D V := Module.compHom V ρ.toRingHom
  have hs : ∀ (d : D) (v : V), d • v = ρ d v := fun _ _ => rfl
  have : IsScalarTower F D V := ⟨fun c d v => by rw [hs, hs, map_smul]; rfl⟩
  exact ⟨_, (Module.finrank_mul_finrank F D V).symm⟩

lemma al_act_bij {F D V : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [AddCommGroup V] [Module F V] [FiniteDimensional F D] [FiniteDimensional F V]
    (ρ : D →ₐ[F] Module.End F V) (h : Module.finrank F D = Module.finrank F V)
    {v : V} (hv : v ≠ 0) : Function.Bijective (fun d : D => ρ d v) := by
  let f : D →ₗ[F] V := (LinearMap.applyₗ v).comp ρ.toLinearMap
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    by_contra hne
    apply hv
    have h1 : ρ d⁻¹ (ρ d v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel₀ hne, map_one, Module.End.one_apply]
    have hd' : ρ d v = 0 := hd
    rw [← h1, hd', map_zero]
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hf⟩

lemma al_exists_anti {F D V C : Type*} [Field F] [DivisionRing D] [Algebra F D]
    [AddCommGroup V] [Module F V] [FiniteDimensional F D] [FiniteDimensional F V]
    [Ring C] [Algebra F C]
    (ρ : D →ₐ[F] Module.End F V) (σ : C →ₐ[F] Module.End F V)
    (hc : ∀ d c, ρ d * σ c = σ c * ρ d) (h : Module.finrank F D = Module.finrank F V)
    {v : V} (hv : v ≠ 0) :
    ∃ τ : C →ₗ[F] D, (∀ c, ρ (τ c) v = σ c v) ∧ τ 1 = 1 ∧ ∀ c c', τ (c * c') = τ c' * τ c := by
  have hb := al_act_bij ρ h hv
  have hinj : ∀ x y, ρ x v = ρ y v → x = y := fun x y hxy => hb.1 hxy
  choose t ht using fun c => hb.2 (σ c v)
  have ht' : ∀ c, ρ (t c) v = σ c v := ht
  refine ⟨{ toFun := t, map_add' := fun x y => hinj _ _ ?_, map_smul' := fun r x => hinj _ _ ?_ },
    ht', hinj _ _ ?_, fun x y => hinj _ _ ?_⟩
  · rw [ht', map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ht', ht']
  · rw [RingHom.id_apply, ht', map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ht']
  · exact (ht' 1).trans (by rw [map_one, map_one])
  · show ρ (t (x * y)) v = ρ (t y * t x) v
    have e : σ x (ρ (t y) v) = ρ (t y) (σ x v) := (LinearMap.congr_fun (hc (t y) x) v).symm
    rw [ht', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ht' x, ← ht' y, e]

lemma al_wedd {F A : Type u} [Field F] [Ring A] [Algebra F A] [Algebra.IsCentral F A]
    [IsSimpleRing A] [FiniteDimensional F A] :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra F D), FiniteDimensional F D ∧
      Algebra.IsCentral F D ∧ BrauerEq F A D := by
  have := IsArtinianRing.of_finite F A
  obtain ⟨n, hn, D, i1, i2, i3, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  refine ⟨D, i1, i2, i3, ⟨fun x hx => ?_⟩,
    (BrauerEq.of_algEquiv e).trans (BrauerEq.matrix_self (NeZero.pos n))⟩
  have hc : Algebra.IsCentral F (Matrix (Fin n) (Fin n) D) := Algebra.IsCentral.of_algEquiv F A _ e
  have h1 : Matrix.scalar (Fin n) x ∈ Subalgebra.center F (Matrix (Fin n) (Fin n) D) := by
    rw [Subalgebra.mem_center_iff] at hx ⊢
    intro M
    exact (Matrix.scalar_commute x (fun r => (hx r).symm) M).symm
  obtain ⟨c, hc⟩ := Algebra.IsCentral.mem_center_iff F |>.1 h1
  rw [Algebra.mem_bot]
  refine ⟨c, ?_⟩
  have h2 := congrFun (congrFun hc 0) 0
  simpa [Matrix.scalar_apply, Matrix.algebraMap_matrix_apply] using h2.symm

lemma al_dim_sq {F D : Type u} [Field F] [Ring D] [Algebra F D] [Algebra.IsCentral F D]
    [IsSimpleRing D] [FiniteDimensional F D] : ∃ n, 0 < n ∧ Module.finrank F D = n * n := by
  have := isSimpleRing_tensorProduct (F := F) (B := AlgebraicClosure F) (A := D)
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed
    (AlgebraicClosure F) (AlgebraicClosure F ⊗[F] D)
  refine ⟨n, NeZero.pos n, ?_⟩
  have h1 := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_matrix] at h1
  simpa using h1

/-- matrices over `K` acting on `K^n`, as `F`-linear maps -/
noncomputable def al_matAct (F K : Type*) [Field F] [Field K] [Algebra F K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K →ₐ[F] Module.End F (Fin n → K) where
  toFun M := (Matrix.mulVecLin M).restrictScalars F
  map_one' := by ext; simp
  map_mul' M N := by ext; simp
  map_zero' := by ext; simp
  map_add' M N := by ext; simp
  commutes' r := by
    refine LinearMap.ext fun v => ?_
    show ((algebraMap F (Matrix (Fin n) (Fin n) K)) r).mulVec v = r • v
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

@[simp] lemma al_matAct_apply (F K : Type*) [Field F] [Field K] [Algebra F K] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : al_matAct F K n M v = M.mulVec v := by
  rfl

lemma al_finrank_vec (F K : Type*) [Field F] [Field K] [Algebra F K] (n : ℕ) :
    Module.finrank F (Fin n → K) = n * Module.finrank F K := by
  rw [← Module.finrank_mul_finrank F K (Fin n → K), Module.finrank_fin_fun, mul_comm]

lemma splitting_degree_dvd {F K D : Type u} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [DivisionRing D] [Algebra F D] [FiniteDimensional F D] {n : ℕ}
    (hn0 : 0 < n) (hn : Module.finrank F D = n * n)
    (φ : D →ₐ[F] Matrix (Fin n) (Fin n) K) : n ∣ Module.finrank F K := by
  have h := al_dvd_of_action ((al_matAct F K n).comp φ)
  rw [hn, al_finrank_vec] at h
  exact Nat.dvd_of_mul_dvd_mul_left hn0 h

lemma minpoly_degree_le {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] {n : ℕ} (hn : Module.finrank F D = n * n)
    (z : D) : (minpoly F z).natDegree ≤ n := by
  have hint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hirr : Fact (Irreducible (minpoly F z)) := ⟨minpoly.irreducible hint⟩
  let L := AdjoinRoot (minpoly F z)
  let f : L →ₐ[F] D := Ideal.Quotient.liftₐ (Ideal.span {minpoly F z}) (Polynomial.aeval z)
    (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, minpoly.aeval, mul_zero])
  have hcom : ∀ x y : L, Commute (f x) (f y) := fun x y => by
    show f x * f y = f y * f x
    rw [← map_mul, mul_comm, map_mul]
  have hL : Module.finrank F L = (minpoly F z).natDegree := finrank_quotient_span_eq_natDegree
  let _ : Module L D := Module.compHom D (RingHom.toOpposite f.toRingHom hcom)
  have hs : ∀ (l : L) (d : D), l • d = d * f l := fun _ _ => rfl
  have ht : IsScalarTower F L D := ⟨fun c l d => by rw [hs, hs, map_smul, mul_smul_comm]⟩
  have hfin : Module.Finite L D := Module.Finite.of_restrictScalars_finite F L D
  let lam : D →ₐ[F] Module.End L D := AlgHom.ofLinearMap
    { toFun := fun d =>
        { toFun := fun x => d * x
          map_add' := fun x y => mul_add _ _ _
          map_smul' := fun l x => by rw [hs, RingHom.id_apply, hs, mul_assoc] }
      map_add' := fun x y => LinearMap.ext fun t => add_mul _ _ _
      map_smul' := fun c x => LinearMap.ext fun t => smul_mul_assoc _ _ _ }
    (LinearMap.ext fun t => one_mul _) (fun x y => LinearMap.ext fun t => mul_assoc _ _ _)
  let Φ : (L ⊗[F] D) →ₐ[L] Module.End L D := Algebra.TensorProduct.lift (Algebra.ofId L _) lam
    (fun x y => Algebra.commutes x (lam y))
  have hsimp : IsSimpleRing (L ⊗[F] D) := isSimpleRing_tensorProduct
  have hinj : Function.Injective Φ := RingHom.injective Φ.toRingHom
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := Φ.toLinearMap) hinj
  rw [Module.finrank_baseChange, hn, Module.finrank_linearMap] at h1
  have h2 := Module.finrank_mul_finrank F L D
  rw [hL, hn] at h2
  have h3 : n ≤ Module.finrank L D := Nat.mul_self_le_mul_self_iff.1 h1
  have h4 : 0 < Module.finrank F D := Module.finrank_pos
  rw [hn] at h4
  have h5 : 0 < n := Nat.pos_of_mul_pos_left h4
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

lemma al_inv_of_swap {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] {N : ℕ} (hN : Module.finrank F D = N)
    (e : (D ⊗[F] D) ≃ₐ[F] Matrix (Fin N) (Fin N) F) (g : D ⊗[F] D) (l : F) (hl : l ≠ 0)
    (h1 : ∀ x : D, (x ⊗ₜ[F] (1:D)) * g = g * ((1:D) ⊗ₜ[F] x))
    (h2 : ∀ x : D, ((1:D) ⊗ₜ[F] x) * g = g * (x ⊗ₜ[F] (1:D)))
    (h3 : g * g = algebraMap F _ (l * l)) :
    ∃ J : D →ₗ[F] D, (∀ x y, J (x * y) = J y * J x) ∧ (∀ x, J (J x) = x) := by
  let ψ : (D ⊗[F] D) →ₐ[F] Module.End F (Fin N → F) := (al_matAct F F N).comp e.toAlgHom
  let ρ : D →ₐ[F] Module.End F (Fin N → F) := ψ.comp Algebra.TensorProduct.includeLeft
  let σ : D →ₐ[F] Module.End F (Fin N → F) := ψ.comp Algebra.TensorProduct.includeRight
  have hρ : ∀ x, ρ x = ψ (x ⊗ₜ 1) := fun _ => rfl
  have hσ : ∀ x, σ x = ψ (1 ⊗ₜ x) := fun _ => rfl
  have hc : ∀ d c, ρ d * σ c = σ c * ρ d := fun d c => by
    rw [hρ, hσ, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]
  have hfr : Module.finrank F D = Module.finrank F (Fin N → F) := by
    rw [Module.finrank_fin_fun, hN]
  have hpos : 0 < N := hN ▸ Module.finrank_pos
  have hG2 : ∀ v, ψ g (ψ g v) = (l * l) • v := fun v => by
    rw [← Module.End.mul_apply, ← map_mul, h3, AlgHom.commutes, Module.algebraMap_end_apply]
  obtain ⟨v, m, hv, hm, hmv⟩ : ∃ v : Fin N → F, ∃ m : F, v ≠ 0 ∧ m ≠ 0 ∧ ψ g v = m • v := by
    have : Nonempty (Fin N) := ⟨⟨0, hpos⟩⟩
    obtain ⟨w, hw⟩ := exists_ne (0 : Fin N → F)
    by_cases h : ψ g w - l • w = 0
    · exact ⟨w, l, hw, hl, sub_eq_zero.1 h⟩
    · refine ⟨_, -l, h, neg_ne_zero.2 hl, ?_⟩
      rw [map_sub, hG2, map_smul, smul_sub, smul_smul, neg_mul, neg_smul, neg_smul]
      abel
  obtain ⟨J, hJ, -, hJm⟩ := al_exists_anti ρ σ hc hfr hv
  refine ⟨J, hJm, fun x => (al_act_bij ρ hfr hv).1 ?_⟩
  show ρ (J (J x)) v = ρ x v
  rw [hJ]
  have e1 := congrArg (ψ g) (hJ x)
  rw [hρ, hσ, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← h2, ← h1,
    map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hmv, map_smul, map_smul] at e1
  exact smul_right_injective _ hm e1

lemma al_gg_central {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] (g : D ⊗[F] D)
    (h1 : ∀ x : D, (x ⊗ₜ[F] (1:D)) * g = g * ((1:D) ⊗ₜ[F] x))
    (h2 : ∀ x : D, ((1:D) ⊗ₜ[F] x) * g = g * (x ⊗ₜ[F] (1:D))) :
    ∃ c : F, g * g = algebraMap F _ c := by
  have hcen : Algebra.IsCentral F (D ⊗[F] D) := isCentral_tensorProduct
  refine (Algebra.IsCentral.mem_center_iff F).1 (Subalgebra.mem_center_iff.2 fun t => ?_)
  have k1 : ∀ x : D, (x ⊗ₜ[F] (1:D)) * (g * g) = (g * g) * (x ⊗ₜ[F] (1:D)) := fun x => by
    rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  have k2 : ∀ x : D, ((1:D) ⊗ₜ[F] x) * (g * g) = (g * g) * ((1:D) ⊗ₜ[F] x) := fun x => by
    rw [← mul_assoc, h2, mul_assoc, h1, mul_assoc]
  induction t using TensorProduct.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | tmul x y =>
    have : x ⊗ₜ[F] y = (x ⊗ₜ[F] (1:D)) * ((1:D) ⊗ₜ[F] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [this, mul_assoc, k2, ← mul_assoc, k1, mul_assoc]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]

lemma al_swap_closed {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] {N : ℕ} (hN : 0 < N)
    (e : (D ⊗[F] D) ≃ₐ[F] Matrix (Fin N) (Fin N) F) (hq : ∀ x : F, ∃ y : F, y ^ 2 = x) :
    ∃ (g : D ⊗[F] D) (l : F), l ≠ 0 ∧ (∀ x : D, (x ⊗ₜ[F] (1:D)) * g = g * ((1:D) ⊗ₜ[F] x)) ∧
      (∀ x : D, ((1:D) ⊗ₜ[F] x) * g = g * (x ⊗ₜ[F] (1:D))) ∧
      g * g = algebraMap F _ (l * l) := by
  let s : (D ⊗[F] D) ≃ₐ[F] (D ⊗[F] D) := Algebra.TensorProduct.comm F D D
  obtain ⟨P, hP⟩ := exists_conj_of_matrix_algEquiv hN ((e.symm.trans s).trans e)
  have key : ∀ t, s t * e.symm P = e.symm P * t := fun t => by
    apply e.injective
    have h := hP (e t)
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, h, mul_assoc, Units.inv_mul, mul_one]
  have h1 : ∀ x : D, (x ⊗ₜ[F] (1:D)) * e.symm P = e.symm P * ((1:D) ⊗ₜ[F] x) := fun x =>
    key (1 ⊗ₜ x)
  have h2 : ∀ x : D, ((1:D) ⊗ₜ[F] x) * e.symm P = e.symm P * (x ⊗ₜ[F] (1:D)) := fun x =>
    key (x ⊗ₜ 1)
  obtain ⟨c, hc⟩ := al_gg_central _ h1 h2
  obtain ⟨l, rfl⟩ := hq c
  refine ⟨_, l, ?_, h1, h2, by rw [hc, sq]⟩
  rintro rfl
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hu : IsUnit ((P * P : (Matrix (Fin N) (Fin N) F)ˣ) : Matrix (Fin N) (Fin N) F) :=
    Units.isUnit _
  have h0 := congrArg e hc
  rw [map_mul, AlgEquiv.apply_symm_apply, zero_pow two_ne_zero, map_zero, map_zero] at h0
  rw [Units.val_mul, h0] at hu
  exact not_isUnit_zero hu

lemma al_goldman {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] {ι : Type*} [Fintype ι]
    (tr : D →ₗ[F] F) (htr : ∀ x y, tr (x * y) = tr (y * x)) (b b' : ι → D)
    (h1 : ∀ x, x = ∑ i, tr (b' i * x) • b i) (h2 : ∀ x, x = ∑ i, tr (x * b i) • b' i) :
    (∀ x : D, (x ⊗ₜ[F] (1:D)) * (∑ i, b i ⊗ₜ[F] b' i)
        = (∑ i, b i ⊗ₜ[F] b' i) * ((1:D) ⊗ₜ[F] x)) ∧
      (∀ x : D, ((1:D) ⊗ₜ[F] x) * (∑ i, b i ⊗ₜ[F] b' i)
        = (∑ i, b i ⊗ₜ[F] b' i) * (x ⊗ₜ[F] (1:D))) := by
  constructor
  · intro x
    simp_rw [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have e1 : ∀ i, (x * b i) ⊗ₜ[F] b' i = ∑ j, tr (b' j * x * b i) • (b j ⊗ₜ[F] b' i) := by
      intro i
      conv_lhs => rw [h1 (x * b i)]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun j _ => by rw [TensorProduct.smul_tmul', mul_assoc]
    have e2 : ∀ j, b j ⊗ₜ[F] (b' j * x) = ∑ i, tr (b' j * x * b i) • (b j ⊗ₜ[F] b' i) := by
      intro j
      conv_lhs => rw [h2 (b' j * x)]
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [TensorProduct.tmul_smul]
    simp_rw [e1, e2]
    exact Finset.sum_comm
  · intro x
    simp_rw [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have e1 : ∀ i, b i ⊗ₜ[F] (x * b' i) = ∑ j, tr (x * b' i * b j) • (b i ⊗ₜ[F] b' j) := by
      intro i
      conv_lhs => rw [h2 (x * b' i)]
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [TensorProduct.tmul_smul]
    have e2 : ∀ j, (b j * x) ⊗ₜ[F] b' j = ∑ i, tr (x * b' i * b j) • (b i ⊗ₜ[F] b' j) := by
      intro j
      conv_lhs => rw [h1 (b j * x)]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [TensorProduct.smul_tmul', ← mul_assoc, htr, ← mul_assoc]
    simp_rw [e1, e2]
    exact Finset.sum_comm

lemma al_goldman_sq {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] {ι : Type*} [Fintype ι]
    (tr : D →ₗ[F] F) (htr : ∀ x y, tr (x * y) = tr (y * x)) (b b' : ι → D)
    (h1 : ∀ x, x = ∑ i, tr (b' i * x) • b i) (h2 : ∀ x, x = ∑ i, tr (x * b i) • b' i)
    (h3 : ∀ i, tr (b' i * b i) = 1) (c : F)
    (hc : (∑ i, b i ⊗ₜ[F] b' i) * (∑ i, b i ⊗ₜ[F] b' i) = algebraMap F (D ⊗[F] D) c) :
    c * (tr 1 * tr 1) = Fintype.card ι := by
  let T : D ⊗[F] D →ₗ[F] F := TensorProduct.lift ((LinearMap.mul F F).compl₁₂ tr tr)
  have hT : ∀ x y, T (x ⊗ₜ y) = tr x * tr y := fun x y => by
    simp [T, TensorProduct.lift.tmul]
  have h := (al_goldman tr htr b b' h1 h2).2
  have e1 : (∑ i, b i ⊗ₜ[F] b' i) * (∑ i, b i ⊗ₜ[F] b' i)
      = ∑ j, ∑ i, b i ⊗ₜ[F] (b j * b' i * b' j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : b j ⊗ₜ[F] b' j = (b j ⊗ₜ[F] (1:D)) * ((1:D) ⊗ₜ[F] b' j) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [this, ← mul_assoc, ← h (b j), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have e2 := congrArg T hc
  rw [e1, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, map_smul, hT,
    smul_eq_mul, map_sum] at e2
  rw [← e2]
  have e3 : ∀ j, T (∑ i, b i ⊗ₜ[F] (b j * b' i * b' j)) = 1 := by
    intro j
    rw [map_sum]
    simp_rw [hT]
    have e4 : tr (b j * (∑ i, tr (1 * b i) • b' i) * b' j) = 1 := by
      rw [← h2, mul_one, htr, h3]
    rw [← e4, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  simp_rw [e3]
  simp

lemma al_dual_bases {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (tr : D →ₗ[F] F) (htr : ∀ x y, tr (x * y) = tr (y * x)) (h1 : tr 1 ≠ 0) :
    ∃ b b' : Fin (Module.finrank F D) → D, (∀ x, x = ∑ i, tr (b' i * x) • b i) ∧
      (∀ x, x = ∑ i, tr (x * b i) • b' i) ∧ ∀ i, tr (b' i * b i) = 1 := by
  let B : LinearMap.BilinForm F D := (LinearMap.mul F D).compr₂ tr
  have hB : ∀ x y, B x y = tr (x * y) := fun _ _ => rfl
  have hl : ∀ x, (∀ y, B x y = 0) → x = 0 := fun x hx => by
    by_contra h0
    have := hx x⁻¹
    rw [hB, mul_inv_cancel₀ h0] at this
    exact h1 this
  have hnd : B.Nondegenerate := by
    refine ⟨hl, fun y hy => hl y fun x => ?_⟩
    rw [hB, htr]
    exact hy x
  let b := Module.finBasis F D
  let b' := B.dualBasis hnd b
  have hd : ∀ i j, tr (b' i * b j) = if j = i then 1 else 0 := fun i j =>
    LinearMap.BilinForm.apply_dualBasis_left hnd b i j
  refine ⟨b, b', fun x => ?_, fun x => ?_, fun i => by rw [hd, if_pos rfl]⟩
  · have e : ∀ i, tr (b' i * x) = b.repr x i := fun i => by
      conv_lhs => rw [← b.sum_repr x]
      rw [Finset.mul_sum, map_sum]
      simp_rw [mul_smul_comm, map_smul, hd]
      simp
    simp_rw [e]
    exact (b.sum_repr x).symm
  · have e : ∀ i, tr (x * b i) = b'.repr x i := fun i =>
      (LinearMap.BilinForm.dualBasis_repr_apply hnd b x i).symm
    simp_rw [e]
    exact (b'.sum_repr x).symm

lemma al_swap_goldman {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D]
    (hc : ((Module.finrank F D : ℕ) : F) ≠ 0) :
    ∃ (g : D ⊗[F] D) (l : F), l ≠ 0 ∧ (∀ x : D, (x ⊗ₜ[F] (1:D)) * g = g * ((1:D) ⊗ₜ[F] x)) ∧
      (∀ x : D, ((1:D) ⊗ₜ[F] x) * g = g * (x ⊗ₜ[F] (1:D))) ∧
      g * g = algebraMap F _ (l * l) := by
  let tr : D →ₗ[F] F := (LinearMap.trace F D).comp (Algebra.lmul F D).toLinearMap
  have htr : ∀ x y, tr (x * y) = tr (y * x) := fun x y => by
    show LinearMap.trace F D (Algebra.lmul F D (x * y)) = LinearMap.trace F D (Algebra.lmul F D (y * x))
    rw [map_mul (Algebra.lmul F D) x y, map_mul (Algebra.lmul F D) y x, LinearMap.trace_mul_comm]
  have ht1 : tr 1 = (Module.finrank F D : F) := by
    show LinearMap.trace F D (Algebra.lmul F D 1) = _
    rw [map_one, LinearMap.trace_one]
  obtain ⟨b, b', h1, h2, h3⟩ := al_dual_bases tr htr (by rw [ht1]; exact hc)
  obtain ⟨g1, g2⟩ := al_goldman tr htr b b' h1 h2
  obtain ⟨c, hcc⟩ := al_gg_central _ g1 g2
  have h := al_goldman_sq tr htr b b' h1 h2 h3 c hcc
  obtain ⟨n, hn, hnn⟩ := al_dim_sq (F := F) (D := D)
  rw [ht1, Fintype.card_fin, hnn, Nat.cast_mul] at h
  rw [hnn, Nat.cast_mul] at hc
  have hn0 : (n : F) ≠ 0 := left_ne_zero_of_mul hc
  refine ⟨_, (n : F)⁻¹, inv_ne_zero hn0, g1, g2, ?_⟩
  rw [hcc]
  congr 1
  field_simp
  have h' : (c * (n * n)) * ((n : F) * n) = 1 * (n * n) := by rw [one_mul]; linear_combination h
  have := mul_right_cancel₀ hc h'
  linear_combination this

lemma exists_involution {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] (h2 : (2 : F) ≠ 0)
    (hsplit : BrauerEq F (D ⊗[F] D) F)
    (hc : (∀ x : F, ∃ y : F, y ^ 2 = x) ∨ ((Module.finrank F D : ℕ) : F) ≠ 0) :
    ∃ J : D →ₗ[F] D, (∀ x y, J (x * y) = J y * J x) ∧ (∀ x, J (J x) = x) := by
  have hs : IsSimpleRing (D ⊗[F] D) := isSimpleRing_tensorProduct
  obtain ⟨N, hN, ⟨e⟩⟩ := isSplit_of_brauerEq_self hsplit
  have h1 := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one] at h1
  have hN' : Module.finrank F D = N := Nat.mul_self_inj.1 h1
  obtain ⟨g, l, hl, g1, g2, g3⟩ : ∃ (g : D ⊗[F] D) (l : F), l ≠ 0 ∧
      (∀ x : D, (x ⊗ₜ[F] (1:D)) * g = g * ((1:D) ⊗ₜ[F] x)) ∧
      (∀ x : D, ((1:D) ⊗ₜ[F] x) * g = g * (x ⊗ₜ[F] (1:D))) ∧
      g * g = algebraMap F _ (l * l) := by
    rcases hc with hc | hc
    · exact al_swap_closed hN e hc
    · exact al_swap_goldman hc
  exact al_inv_of_swap hN' e g l hl g1 g2 g3

lemma al_neg_eq {F D : Type*} [Field F] [AddCommGroup D] [Module F D] (h2 : (2:F) ≠ 0) {x : D}
    (h : x = -x) : x = 0 := by
  have h1 : (2:F) • x = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel x
  exact (smul_eq_zero.1 h1).resolve_left h2

lemma al_split {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] (h2 : (2:F) ≠ 0)
    (W W' : Submodule F D) (u z : D) (hu : u ≠ 0) (hz : z ≠ 0) (huz : u * z = -(z * u))
    (hW' : ∀ w, w ∈ W' ↔ w ∈ W ∧ u * w = w * u) (hconj : ∀ w ∈ W, u * w * u⁻¹ ∈ W)
    (hzz : ∀ w, w * z ∈ W → w ∈ W) (hsq : ∀ w ∈ W, u * u * w = w * (u * u)) :
    ∀ w ∈ W, ∃ a ∈ W', ∃ b ∈ W', w = a + b * z := by
  intro w hw
  have hm := hconj w hw
  have e1 : u * (u * w * u⁻¹) = w * u := by
    rw [← mul_assoc, ← mul_assoc, hsq w hw, mul_assoc, mul_assoc, mul_inv_cancel₀ hu, mul_one]
  have e2 : (u * w * u⁻¹) * u = u * w := by rw [inv_mul_cancel_right₀ hu]
  generalize u * w * u⁻¹ = w' at hm e1 e2
  refine ⟨(2:F)⁻¹ • (w + w'), (hW' _).2 ⟨W.smul_mem _ (W.add_mem hw hm), ?_⟩,
    ((2:F)⁻¹ • (w - w')) * z⁻¹, (hW' _).2 ⟨hzz _ ?_, ?_⟩, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, e1, e2, add_comm]
  · rw [inv_mul_cancel_right₀ hz]
    exact W.smul_mem _ (W.sub_mem hw hm)
  · have e0 : z * u = -(u * z) := by rw [huz, neg_neg]
    have e3 : z⁻¹ * u = -(u * z⁻¹) := by
      apply mul_left_cancel₀ hz
      rw [mul_inv_cancel_left₀ hz, mul_neg, ← mul_assoc, e0, neg_mul, neg_neg,
        mul_inv_cancel_right₀ hz]
    have e4 : u * (w - w') = -((w - w') * u) := by
      rw [mul_sub, sub_mul, e1, e2, neg_sub]
    rw [mul_assoc _ z⁻¹ u, e3, ← mul_assoc, mul_smul_comm, e4, mul_neg, smul_neg, neg_mul,
      smul_mul_assoc, smul_mul_assoc, mul_assoc]
  · rw [inv_mul_cancel_right₀ hz, ← smul_add]
    have : w + w' + (w - w') = (2:F) • w := by rw [two_smul]; abel
    rw [this, inv_smul_smul₀ h2]

lemma al_half {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (h2 : (2:F) ≠ 0)
    (W W' : Submodule F D) (u z : D) (hu : u ≠ 0) (hz : z ≠ 0) (huz : u * z = -(z * u))
    (hW' : ∀ w, w ∈ W' ↔ w ∈ W ∧ u * w = w * u) (hconj : ∀ w ∈ W, u * w * u⁻¹ ∈ W)
    (hzz : ∀ w, w * z ∈ W ↔ w ∈ W) (hsq : ∀ w ∈ W, u * u * w = w * (u * u)) :
    Module.finrank F W = 2 * Module.finrank F W' := by
  let f : (W' × W') →ₗ[F] D :=
    (W'.subtype).coprod ((LinearMap.mulRight F z).comp W'.subtype)
  have hf : ∀ a b : W', f (a, b) = a + b * z := fun a b => by simp [f]
  have hr : LinearMap.range f = W := by
    ext w
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      rw [hf]
      exact W.add_mem ((hW' _).1 a.2).1 ((hzz _).2 ((hW' _).1 b.2).1)
    · intro hw
      obtain ⟨a, ha, b, hb, h⟩ := al_split h2 W W' u z hu hz huz hW' hconj
        (fun w => (hzz w).1) hsq w hw
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), by rw [hf]; exact h.symm⟩
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
    rw [hf] at h
    have h' : b * z = -a := eq_neg_of_add_eq_zero_right h
    have ha' := ((hW' _).1 ha).2
    have hb' := ((hW' _).1 hb).2
    have e1 : u * (b * z) = -((b * z) * u) := by
      rw [← mul_assoc, hb', mul_assoc, huz, mul_neg, mul_assoc]
    have e2 : a * u = -(a * u) := by
      rw [h', mul_neg, neg_mul, neg_neg, ha'] at e1
      exact e1.symm
    have ha0 : a = 0 := (mul_eq_zero.1 (al_neg_eq h2 e2)).resolve_right hu
    have hb0 : b = 0 := by
      rw [ha0, neg_zero] at h'
      exact (mul_eq_zero.1 h').resolve_right hz
    subst ha0 hb0
    rfl
  rw [← hr, LinearMap.finrank_range_of_inj hi, Module.finrank_prod, two_mul]

lemma al_indep {F D : Type*} [Field F] [Ring D] [Nontrivial D] [Algebra F D] {x : D}
    (hx : ∀ c : F, algebraMap F D c ≠ x) : LinearIndependent F ![(1:D), x] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have ht : t = 0 := by
    by_contra ht
    apply hx (-(t⁻¹ * s))
    have h1 : t • x = -(s • (1:D)) := eq_neg_of_add_eq_zero_right h
    rw [Algebra.algebraMap_eq_smul_one, ← inv_smul_smul₀ ht x, h1, neg_smul, smul_neg, smul_smul]
  subst ht
  rw [zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right one_ne_zero, rfl⟩

lemma al_two {F D : Type*} [Field F] [Ring D] [Nontrivial D] [Algebra F D] [FiniteDimensional F D]
    (W : Submodule F D) (hW : Module.finrank F W = 2) {x : D} (h1 : (1:D) ∈ W) (hxW : x ∈ W)
    (hx : ∀ c : F, algebraMap F D c ≠ x) : ∀ w ∈ W, ∃ r s : F, w = r • 1 + s • x := by
  have hs : Submodule.span F (Set.range ![(1:D), x]) = W := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact h1
      · exact hxW
    · rw [finrank_span_eq_card (al_indep hx), hW, Fintype.card_fin]
  intro w hw
  rw [← hs, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at hw
  obtain ⟨r, s, h⟩ := hw
  exact ⟨r, s, h.symm⟩

lemma al_qdata_fin {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ} (h : QData F E d) :
    Module.finrank F E = 2 ∧ FiniteDimensional F E := by
  have hx : ∀ c : F, algebraMap F E c ≠ h.δ := fun c hc => h.nsq c (by
    apply (algebraMap F E).injective
    rw [map_pow, hc, h.sq])
  have hs : Submodule.span F (Set.range ![(1:E), h.δ]) = ⊤ := by
    rw [eq_top_iff]
    intro e _
    obtain ⟨x, y, rfl⟩ := h.gen e
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair]
    exact ⟨x, y, by rw [Algebra.smul_def, mul_one, Algebra.smul_def]⟩
  have h1 := finrank_span_eq_card (al_indep hx)
  rw [hs, finrank_top, Fintype.card_fin] at h1
  exact ⟨h1, FiniteDimensional.of_finrank_pos (by rw [h1]; norm_num)⟩

lemma al_quat_hom {F A : Type*} [Field F] [Ring A] [Algebra F A] (d b : F) (x y : A)
    (hx : x * x = algebraMap F A d) (hy : y * y = algebraMap F A b) (hxy : x * y = -(y * x)) :
    ∃ f : QuaternionAlgebra F d 0 b →ₐ[F] A, f ⟨0, 1, 0, 0⟩ = x ∧ f ⟨0, 0, 1, 0⟩ = y ∧
      ∀ q, f q = algebraMap F A q.re + q.imI • x + q.imJ • y + q.imK • (x * y) := by
  let B : QuaternionAlgebra.Basis A d (0:F) b :=
    { i := x
      j := y
      k := x * y
      i_mul_i := by rw [hx, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]
      j_mul_j := by rw [hy, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [hxy, zero_smul, zero_sub, neg_neg] }
  refine ⟨B.liftHom, ?_, ?_, fun q => rfl⟩
  · show B.lift _ = _
    simp [QuaternionAlgebra.Basis.lift, B]
  · show B.lift _ = _
    simp [QuaternionAlgebra.Basis.lift, B]

lemma al_quat_iso {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (h2 : (2:F) ≠ 0) (h4 : Module.finrank F D = 4) (d b : Fˣ) (x y : D)
    (hx : x * x = algebraMap F D d) (hy : y * y = algebraMap F D b) (hxy : x * y = -(y * x)) :
    Nonempty (D ≃ₐ[F] QuaternionAlgebra F (d:F) 0 (b:F)) := by
  obtain ⟨f, -, -, -⟩ := al_quat_hom (d:F) (b:F) x y hx hy hxy
  have hs : IsSimpleRing (QuaternionAlgebra F (d:F) 0 (b:F)) := quat_isSimple h2 d.ne_zero b.ne_zero
  have hi : Function.Injective f := RingHom.injective f.toRingHom
  have hfr : Module.finrank F (QuaternionAlgebra F (d:F) 0 (b:F)) = Module.finrank F D := by
    rw [QuaternionAlgebra.finrank_eq_four, h4]
  have hfd : FiniteDimensional F (QuaternionAlgebra F (d:F) 0 (b:F)) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr, h4]; norm_num)
  exact ⟨(AlgEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hfr).1 hi⟩).symm⟩

lemma al_anti {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
    {d : F} {x : D} (hx : x * x = algebraMap F D d) (hxF : ∀ c : F, algebraMap F D c ≠ x) :
    ∃ y : D, y ≠ 0 ∧ x * y = -(y * x) := by
  obtain ⟨v, hv⟩ : ∃ v, x * v ≠ v * x := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff F).1
      (Subalgebra.mem_center_iff.2 fun t => (h t).symm)
    exact hxF c hc.symm
  refine ⟨x * v - v * x, sub_ne_zero.2 hv, ?_⟩
  rw [mul_sub, sub_mul, neg_sub, ← mul_assoc, hx, mul_assoc v x x, hx, Algebra.commutes, mul_assoc]

/-- centralizer as a subspace -/
def al_C (F : Type*) {D : Type*} [Field F] [DivisionRing D] [Algebra F D] (S : Set D) :
    Submodule F D := Subalgebra.toSubmodule (Subalgebra.centralizer F S)

lemma al_mem_C {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] {S : Set D} {w : D} :
    w ∈ al_C F S ↔ ∀ g ∈ S, g * w = w * g := Iff.rfl

lemma al_dim_C1 {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (h2 : (2:F) ≠ 0) (d : Fˣ) (x y : D) (hx : x * x = algebraMap F D d) (hy : y ≠ 0)
    (hxy : x * y = -(y * x)) : Module.finrank F D = 2 * Module.finrank F (al_C F {x}) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hx
    exact d.ne_zero ((algebraMap F D).injective (by rw [← hx, map_zero]))
  rw [← al_half h2 ⊤ (al_C F {x}) x y hx0 hy hxy (fun w => by simp [al_mem_C])
    (fun _ _ => trivial) (fun _ => by simp) (fun w _ => by rw [hx, Algebra.commutes]), finrank_top]

lemma al_scalar_sq {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] (h2 : (2:F) ≠ 0)
    {x y : D} (hx0 : x ≠ 0) (hy : y ≠ 0) (hxy : x * y = -(y * x)) {r s : F}
    (h : y * y = r • 1 + s • x) : ∃ b : Fˣ, y * y = algebraMap F D b := by
  have h1 : y * (y * y) = (y * y) * y := (mul_assoc _ _ _).symm
  rw [h, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one,
    one_mul, add_right_inj, hxy, smul_neg] at h1
  have h3 := (smul_eq_zero.1 (al_neg_eq h2 h1)).resolve_right (mul_ne_zero hy hx0)
  rw [h3, zero_smul, add_zero] at h
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    exact mul_ne_zero hy hy h
  exact ⟨Units.mk0 r hr, by rw [h, Units.val_mk0, Algebra.algebraMap_eq_smul_one]⟩

lemma al_notF {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] (h2 : (2:F) ≠ 0)
    {x y : D} (hx0 : x ≠ 0) (hy : y ≠ 0) (hxy : x * y = -(y * x)) (c : F) :
    algebraMap F D c ≠ x := by
  rintro rfl
  rw [← Algebra.commutes] at hxy
  exact mul_ne_zero hx0 hy (al_neg_eq h2 hxy)

lemma al_quat_of_sq {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    [Algebra.IsCentral F D] (h2 : (2:F) ≠ 0) (h4 : Module.finrank F D = 4) (d : Fˣ) (x : D)
    (hx : x * x = algebraMap F D d) (hxF : ∀ c : F, algebraMap F D c ≠ x) :
    ∃ b : Fˣ, Nonempty (D ≃ₐ[F] QuaternionAlgebra F (d:F) 0 (b:F)) := by
  obtain ⟨y, hy, hxy⟩ := al_anti hx hxF
  have hx0 : x ≠ 0 := fun h => hxF 0 (by rw [map_zero, h])
  have hd := al_dim_C1 h2 d x y hx hy hxy
  have hC : Module.finrank F (al_C F {x}) = 2 := by omega
  obtain ⟨r, s, hrs⟩ := al_two (al_C F {x}) hC (x := x) (al_mem_C.2 fun g _ => by simp)
    (al_mem_C.2 fun g hg => by rw [Set.mem_singleton_iff.1 hg]) hxF (y * y)
    (al_mem_C.2 fun g hg => by
      rw [Set.mem_singleton_iff.1 hg, ← mul_assoc, hxy, neg_mul, mul_assoc, hxy, mul_neg, neg_neg,
        mul_assoc])
  obtain ⟨b, hb⟩ := al_scalar_sq h2 hx0 hy hxy hrs
  exact ⟨b, al_quat_iso h2 h4 d b x y hx hb hxy⟩

lemma al_dim1 {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (h : Module.finrank F D = 1) : BrauerEq F D F := by
  have hi : Function.Injective (Algebra.ofId F D) := (algebraMap F D).injective
  have hs : Function.Surjective (Algebra.ofId F D) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (Algebra.ofId F D).toLinearMap)
      (by rw [h, Module.finrank_self])).1 hi
  exact (BrauerEq.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId F D) ⟨hi, hs⟩)).symm

lemma al_quat_one {F : Type u} [Field F] (h2 : (2:F) ≠ 0) (d : Fˣ) :
    BrauerEq F (QuaternionAlgebra F (d:F) 0 ((1:Fˣ):F)) F := by
  obtain ⟨e⟩ := quat_split_of_isotropic (a := (d:F)) (c := ((1:Fˣ):F)) h2 d.ne_zero
    (1:Fˣ).ne_zero ⟨1, 0, 1, 0⟩ (fun h => one_ne_zero (congrArg QuaternionAlgebra.re h))
    (by simp [quatNorm])
  exact (BrauerEq.of_algEquiv e).trans (BrauerEq.matrix_self two_pos)

lemma quat_of_quadratic_split {F E A : Type u} [Field F] [Field E] [Algebra F E]
    [Ring A] [Algebra F A] [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A]
    (h2 : (2 : F) ≠ 0) {d : Fˣ} (h : QData F E d) (hA : BrauerEq E (E ⊗[F] A) E) :
    ∃ b : Fˣ, BrauerEq F A (QuaternionAlgebra F (d : F) 0 (b : F)) := by
  obtain ⟨hE, hEf⟩ := al_qdata_fin h
  obtain ⟨D, i1, i2, i3, i4, hAD⟩ := al_wedd (F := F) (A := A)
  have hED : BrauerEq E (E ⊗[F] D) E := (hAD.baseChange (E := E)).symm.trans hA
  have : IsSimpleRing (E ⊗[F] D) := isSimpleRing_tensorProduct
  obtain ⟨n, hn, ⟨e⟩⟩ := isSplit_of_brauerEq_self hED
  have hd := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one] at hd
  let φ : D →ₐ[F] Matrix (Fin n) (Fin n) E :=
    (e.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight
  have hdvd := splitting_degree_dvd hn hd φ
  rw [hE] at hdvd
  rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with rfl | rfl
  · exact ⟨1, hAD.trans ((al_dim1 hd).trans (al_quat_one h2 d).symm)⟩
  · let ρ : D →ₐ[F] Module.End F (Fin 2 → E) := (al_matAct F E 2).comp φ
    let σ : E →ₐ[F] Module.End F (Fin 2 → E) :=
      (al_matAct F E 2).comp (IsScalarTower.toAlgHom F E (Matrix (Fin 2) (Fin 2) E))
    have hv : (fun _ => 1 : Fin 2 → E) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hfr : Module.finrank F D = Module.finrank F (Fin 2 → E) := by
      rw [al_finrank_vec, hE, hd]
    obtain ⟨τ, -, h1, hm⟩ := al_exists_anti ρ σ (fun x c => by
      show al_matAct F E 2 (φ x) * al_matAct F E 2 (algebraMap E _ c)
        = al_matAct F E 2 (algebraMap E _ c) * al_matAct F E 2 (φ x)
      rw [← map_mul, ← Algebra.commutes, map_mul]) hfr hv
    have hx : τ h.δ * τ h.δ = algebraMap F D d := by
      rw [← hm, ← sq, h.sq, Algebra.algebraMap_eq_smul_one, map_smul, h1,
        ← Algebra.algebraMap_eq_smul_one]
    obtain ⟨b, ⟨e'⟩⟩ := al_quat_of_sq h2 (by omega) d (τ h.δ) hx (fun c hc => h.nsq c (by
      apply (algebraMap F D).injective
      rw [← hx, ← hc, ← map_mul, sq]))
    exact ⟨b, hAD.trans (BrauerEq.of_algEquiv e')⟩

lemma al_quat_of_dim4 {F D : Type u} [Field F] [DivisionRing D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] (h2 : (2:F) ≠ 0)
    (h4 : Module.finrank F D = 4) :
    ∃ d b : Fˣ, Nonempty (D ≃ₐ[F] QuaternionAlgebra F (d:F) 0 (b:F)) := by
  obtain ⟨x, hx⟩ : ∃ x : D, ∀ c : F, algebraMap F D c ≠ x := by
    by_contra h
    push Not at h
    have hs : LinearMap.range (Algebra.linearMap F D) = ⊤ := LinearMap.range_eq_top.2 h
    have h1 := LinearMap.finrank_range_le (Algebra.linearMap F D)
    rw [hs, finrank_top, h4, Module.finrank_self] at h1
    omega
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hle := minpoly_degree_le (n := 2) h4 x
  have hge := (minpoly.two_le_natDegree_iff hint).2 (fun ⟨c, hc⟩ => hx c hc)
  have hdeg : (minpoly F x).natDegree = 2 := le_antisymm hle hge
  have h0 := minpoly.aeval F x
  have hc2 : (minpoly F x).coeff 2 = 1 := by
    rw [← hdeg]
    exact minpoly.monic hint
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, hc2, zero_add, pow_zero, pow_one, one_smul,
    sq] at h0
  generalize (minpoly F x).coeff 0 = p at h0
  generalize (minpoly F x).coeff 1 = q at h0
  have hxx : x * x = -(p • 1 + q • x) := eq_neg_of_add_eq_zero_right h0
  let e : F := q / 2
  have he : q = 2 * e := by simp only [e]; field_simp
  have hy : (x + e • 1) * (x + e • 1) = algebraMap F D (e * e - p) := by
    rw [mul_add, add_mul, add_mul, hxx, Algebra.algebraMap_eq_smul_one, he]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have hyF : ∀ c : F, algebraMap F D c ≠ x + e • 1 := fun c hc => hx (c - e) (by
    rw [map_sub, hc, Algebra.algebraMap_eq_smul_one e, add_sub_cancel_right])
  have hne : e * e - p ≠ 0 := by
    intro h
    rw [h, map_zero, mul_self_eq_zero] at hy
    exact hyF 0 (by rw [hy, map_zero])
  exact ⟨Units.mk0 _ hne, al_quat_of_sq h2 h4 (Units.mk0 _ hne) _ hy hyF⟩

lemma al_dr {F R : Type*} [Field F] [i : Ring R] [IsDomain R] [Algebra F R]
    [FiniteDimensional F R] : ∃ j : DivisionRing R, j.toRing = i :=
  ⟨divisionRingOfFiniteDimensional F R, rfl⟩

lemma al_quat_of_dim4' {F D : Type u} [Field F] [i : Ring D] [IsDomain D] [Algebra F D]
    [FiniteDimensional F D] [Algebra.IsCentral F D] (h2 : (2:F) ≠ 0)
    (h4 : Module.finrank F D = 4) :
    ∃ d b : Fˣ, Nonempty (D ≃ₐ[F] QuaternionAlgebra F (d:F) 0 (b:F)) := by
  obtain ⟨j, rfl⟩ := al_dr (F := F) (R := D)
  exact al_quat_of_dim4 h2 h4

lemma al_simple' {F D : Type*} [Field F] [i : Ring D] [IsDomain D] [Algebra F D]
    [FiniteDimensional F D] : IsSimpleRing D := by
  obtain ⟨j, rfl⟩ := al_dr (F := F) (R := D)
  infer_instance

lemma al_mem_C1 {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] {x w : D} :
    w ∈ al_C F {x} ↔ x * w = w * x := by simp [al_mem_C]

lemma al_mem_C2 {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] {x y w : D} :
    w ∈ al_C F {x, y} ↔ x * w = w * x ∧ y * w = w * y := by simp [al_mem_C]

lemma al_mem_C3 {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] {x y z w : D} :
    w ∈ al_C F {x, y, z} ↔ x * w = w * x ∧ y * w = w * y ∧ z * w = w * z := by simp [al_mem_C]

lemma al_C_mul {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] {S : Set D} {z : D}
    (hz : z ≠ 0) (hzS : z ∈ al_C F S) (w : D) : w * z ∈ al_C F S ↔ w ∈ al_C F S := by
  rw [al_mem_C] at hzS ⊢
  rw [al_mem_C]
  constructor
  · intro h g hg
    apply mul_right_cancel₀ hz
    rw [mul_assoc, h g hg, mul_assoc, ← hzS g hg, mul_assoc]
  · intro h g hg
    rw [← mul_assoc, h g hg, mul_assoc, hzS g hg, mul_assoc]

lemma al_conj_comm {D : Type*} [DivisionRing D] {g u w : D} (hu : u ≠ 0)
    (h : g * u = u * g ∨ g * u = -(u * g)) (hw : g * w = w * g) :
    g * (u * w * u⁻¹) = (u * w * u⁻¹) * g := by
  apply mul_right_cancel₀ hu
  have e0 : g * (u * w * u⁻¹) * u = g * u * w := by
    rw [mul_assoc, inv_mul_cancel_right₀ hu, mul_assoc]
  rw [e0]
  rcases h with h | h
  · rw [h, mul_assoc _ g u, h, ← mul_assoc, inv_mul_cancel_right₀ hu, mul_assoc, mul_assoc, hw]
  · rw [h, mul_assoc _ g u, h, mul_neg, ← mul_assoc, inv_mul_cancel_right₀ hu, neg_mul, mul_assoc,
      mul_assoc, hw]

/-- anti-involution -/
def al_AI (F : Type*) {D : Type*} [Field F] [DivisionRing D] [Algebra F D] (J : D →ₗ[F] D) : Prop :=
  (∀ x y, J (x * y) = J y * J x) ∧ (∀ x, J (J x) = x)

lemma al_J_one {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] {J : D →ₗ[F] D}
    (hJ : al_AI F J) : J 1 = 1 := by
  have h := hJ.1 1 1
  rw [mul_one] at h
  have h0 : J 1 ≠ 0 := fun h0 => by
    have := hJ.2 1
    rw [h0, map_zero] at this
    exact one_ne_zero this.symm
  exact (mul_left_cancel₀ h0 (by rw [mul_one]; exact h)).symm

lemma al_J_scalar {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] {J : D →ₗ[F] D}
    (hJ : al_AI F J) (c : F) : J (algebraMap F D c) = algebraMap F D c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, al_J_one hJ]

lemma al_twist {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] {J : D →ₗ[F] D}
    (hJ : al_AI F J) {h : D} (hh : h ≠ 0) (hs : J h = h ∨ J h = -h) :
    ∃ J' : D →ₗ[F] D, al_AI F J' ∧ ∀ x, J' x = h⁻¹ * J x * h := by
  let J' : D →ₗ[F] D := (LinearMap.mulRight F h).comp ((LinearMap.mulLeft F h⁻¹).comp J)
  have hJ' : ∀ x, J' x = h⁻¹ * J x * h := fun x => rfl
  have hi : J h⁻¹ = (J h)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hJ.1, mul_inv_cancel₀ hh, al_J_one hJ]
  refine ⟨J', ⟨fun x y => ?_, fun x => ?_⟩, hJ'⟩
  · rw [hJ', hJ', hJ', hJ.1]
    simp only [mul_assoc]
    rw [mul_inv_cancel_left₀ hh]
  · rw [hJ', hJ', hJ.1, hJ.1, hJ.2, hi]
    rcases hs with hs | hs
    · rw [hs]
      simp only [mul_assoc]
      rw [inv_mul_cancel₀ hh, mul_one, inv_mul_cancel_left₀ hh]
    · rw [hs, inv_neg]
      simp only [mul_assoc, neg_mul, mul_neg, neg_neg]
      rw [inv_mul_cancel₀ hh, mul_one, inv_mul_cancel_left₀ hh]

lemma al_pm {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] (h2 : (2:F) ≠ 0)
    {J : D →ₗ[F] D} (hJ : al_AI F J) (W : Submodule F D) (hW : ∀ w ∈ W, J w ∈ W) (T : D →ₗ[F] D)
    {z : D} (hz : z ∈ W) (hT : T z ≠ 0) :
    ∃ y ∈ W, (J y = y ∨ J y = -y) ∧ T y ≠ 0 := by
  by_cases h : T (z + J z) = 0
  · refine ⟨z - J z, W.sub_mem hz (hW z hz), Or.inr (by rw [map_sub, hJ.2, neg_sub]), fun h' => ?_⟩
    have h3 : T (z + J z) + T (z - J z) = (2:F) • T z := by
      rw [← map_add, ← map_smul, two_smul]
      congr 1
      abel
    rw [h, h', add_zero] at h3
    exact hT ((smul_eq_zero.1 h3.symm).resolve_left h2)
  · exact ⟨z + J z, W.add_mem hz (hW z hz), Or.inl (by rw [map_add, hJ.2, add_comm]), h⟩

lemma al_step1 {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
    (h2 : (2:F) ≠ 0) {J : D →ₗ[F] D} (hJ : al_AI F J) {d : F} {x : D}
    (hx : x * x = algebraMap F D d) (hxF : ∀ c : F, algebraMap F D c ≠ x) :
    ∃ J' : D →ₗ[F] D, al_AI F J' ∧ J' x = x := by
  have hx0 : x ≠ 0 := fun h => hxF 0 (by rw [map_zero, h])
  let T : D →ₗ[F] D := LinearMap.mulLeft F (J x) + LinearMap.mulRight F x
  have hT : ∀ y, T y = J x * y + y * x := fun y => rfl
  have hJx : J x * J x = algebraMap F D d := by rw [← hJ.1, hx, al_J_scalar hJ]
  obtain ⟨z, hz⟩ : ∃ z, T z ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := h 1
    rw [hT, mul_one, one_mul] at h1
    have h1' : J x = -x := eq_neg_of_add_eq_zero_left h1
    obtain ⟨y, hy, hxy⟩ := al_anti hx hxF
    have h3 := h y
    rw [hT, h1', neg_mul, hxy, neg_neg] at h3
    have h4 : y * x = -(y * x) := eq_neg_of_add_eq_zero_left h3
    exact mul_ne_zero hy hx0 (al_neg_eq h2 h4)
  obtain ⟨y, -, hy, hTy⟩ := al_pm h2 hJ ⊤ (fun _ _ => trivial) T trivial hz
  have hJT : J (T y) = T (J y) := by
    rw [hT, hT, map_add, hJ.1, hJ.1, hJ.2, add_comm]
  obtain ⟨J', h1, h3⟩ := al_twist hJ hTy (by
    rw [hJT]
    rcases hy with hy | hy
    · exact Or.inl (by rw [hy])
    · exact Or.inr (by rw [hy, map_neg]))
  refine ⟨J', h1, ?_⟩
  have h4 : J x * T y = T y * x := by
    rw [hT, mul_add, add_mul, ← mul_assoc, hJx, mul_assoc y x x, hx, Algebra.commutes, mul_assoc,
      add_comm]
  rw [h3, mul_assoc, h4, inv_mul_cancel_left₀ hTy]

/-- common part of steps 2 and 3: make `J x = -x` using `y` from a stable subspace `W` -/
lemma al_step2 {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    (h2 : (2:F) ≠ 0) {J : D →ₗ[F] D} (hJ : al_AI F J) {x : D} (W : Submodule F D)
    (hW : ∀ w ∈ W, J w ∈ W) (hWx : ∀ w ∈ W, J x * J x * w = w * (x * x))
    {z : D} (hz : z ∈ W) (hzT : J x * z ≠ z * x) :
    ∃ (J' : D →ₗ[F] D) (y : D), y ∈ W ∧ J x * y - y * x ≠ 0 ∧ al_AI F J' ∧ J' x = -x ∧
      ∀ t, J' t = (J x * y - y * x)⁻¹ * J t * (J x * y - y * x) := by
  let T : D →ₗ[F] D := LinearMap.mulLeft F (J x) - LinearMap.mulRight F x
  have hT : ∀ y, T y = J x * y - y * x := fun y => rfl
  obtain ⟨y, hyW, hy, hTy⟩ := al_pm h2 hJ W hW T hz (by rw [hT]; exact sub_ne_zero.2 hzT)
  have hJT : J (T y) = -T (J y) := by
    rw [hT, hT, map_sub, hJ.1, hJ.1, hJ.2, neg_sub]
  obtain ⟨J', h1, h3⟩ := al_twist hJ hTy (by
    rw [hJT]
    rcases hy with hy | hy
    · exact Or.inr (by rw [hy])
    · exact Or.inl (by rw [hy, map_neg, neg_neg]))
  refine ⟨J', y, hyW, by rw [← hT]; exact hTy, h1, ?_, h3⟩
  have h4 : J x * T y = -(T y * x) := by
    rw [hT, mul_sub, sub_mul, ← mul_assoc, hWx y hyW, neg_sub]
    simp only [mul_assoc]
  rw [h3, mul_assoc, h4, mul_neg, inv_mul_cancel_left₀ hTy]

lemma al_conj_fix {D : Type*} [DivisionRing D] {h x : D} (hh : h ≠ 0) (hc : x * h = h * x) :
    h⁻¹ * x * h = x := by
  rw [mul_assoc, hc, inv_mul_cancel_left₀ hh]

lemma al_goodJ {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
    (h2 : (2:F) ≠ 0) {J0 : D →ₗ[F] D} (hJ0 : al_AI F J0) {d a : F} {δ p s : D}
    (hδ : δ * δ = algebraMap F D d) (hδF : ∀ c : F, algebraMap F D c ≠ δ)
    (hp : p * p = algebraMap F D a) (hp0 : p ≠ 0) {r t : F} (hs : s * s = r • 1 + t • δ)
    (hs0 : s ≠ 0) (hδp : δ * p = p * δ) (hδs : δ * s = s * δ) (hps : p * s = -(s * p)) :
    ∃ J : D →ₗ[F] D, al_AI F J ∧ J δ = δ ∧ J p = -p ∧ J s = -s := by
  obtain ⟨J1, hJ1, h1δ⟩ := al_step1 h2 hJ0 hδ hδF
  have stab1 : ∀ w, δ * w = w * δ → δ * J1 w = J1 w * δ := fun w hw => by
    have := congrArg J1 hw
    rw [hJ1.1, hJ1.1, h1δ] at this
    exact this.symm
  have hne : s * p ≠ 0 := mul_ne_zero hs0 hp0
  -- make J p = -p
  obtain ⟨J2, h2J, h2δ, h2p⟩ : ∃ J : D →ₗ[F] D, al_AI F J ∧ J δ = δ ∧ J p = -p := by
    obtain ⟨z, hz, hzT⟩ : ∃ z ∈ al_C F {δ}, J1 p * z ≠ z * p := by
      by_contra h
      push Not at h
      have k1 := h 1 (al_mem_C1.2 (by rw [mul_one, one_mul]))
      rw [mul_one, one_mul] at k1
      have k2 := h s (al_mem_C1.2 hδs)
      rw [k1, hps] at k2
      exact hne (al_neg_eq h2 k2.symm)
    obtain ⟨J, y, hy, hh, hJ, hJp, hJt⟩ := al_step2 h2 hJ1 (x := p) (al_C F {δ})
      (fun w hw => al_mem_C1.2 (stab1 w (al_mem_C1.1 hw)))
      (fun w hw => by rw [← hJ1.1, hp, al_J_scalar hJ1, Algebra.commutes]) hz hzT
    refine ⟨J, hJ, ?_, hJp⟩
    have hy' := al_mem_C1.1 hy
    rw [hJt, h1δ]
    apply al_conj_fix hh
    rw [mul_sub, sub_mul, ← mul_assoc, stab1 p hδp, mul_assoc, hy', ← mul_assoc, ← mul_assoc, hy',
      mul_assoc y δ p, hδp, mul_assoc, mul_assoc y p δ]
  have stab2 : ∀ w, δ * w = w * δ → δ * J2 w = J2 w * δ := fun w hw => by
    have := congrArg J2 hw
    rw [h2J.1, h2J.1, h2δ] at this
    exact this.symm
  have stab3 : ∀ w, p * w = -(w * p) → p * J2 w = -(J2 w * p) := fun w hw => by
    have := congrArg J2 hw
    rw [h2J.1, map_neg, h2J.1, h2p, mul_neg, neg_mul, neg_neg] at this
    exact this.symm
  let W : Submodule F D := al_C F {δ} ⊓
    LinearMap.ker (LinearMap.mulLeft F p + LinearMap.mulRight F p)
  have hW : ∀ w, w ∈ W ↔ δ * w = w * δ ∧ p * w = -(w * p) := fun w => by
    rw [Submodule.mem_inf, al_mem_C1, LinearMap.mem_ker, LinearMap.add_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, add_eq_zero_iff_eq_neg]
  have hsW : s ∈ W := (hW s).2 ⟨hδs, hps⟩
  have hpsW : p * s ∈ W := (hW _).2 ⟨by rw [← mul_assoc, hδp, mul_assoc, hδs, mul_assoc], by
    rw [hps, mul_neg, ← mul_assoc, hps, neg_mul, mul_assoc]⟩
  obtain ⟨z, hz, hzT⟩ : ∃ z ∈ W, J2 s * z ≠ z * s := by
    by_contra h
    push Not at h
    have k1 := mul_right_cancel₀ hs0 (h s hsW)
    have k2 := h _ hpsW
    rw [k1, ← mul_assoc, hps, neg_mul] at k2
    exact mul_ne_zero hne hs0 (al_neg_eq h2 k2)
  obtain ⟨J, y, hy, hh, hJ, hJs, hJt⟩ := al_step2 h2 h2J (x := s) W
    (fun w hw => (hW _).2 ⟨stab2 w ((hW w).1 hw).1, stab3 w ((hW w).1 hw).2⟩)
    (fun w hw => by
      rw [← h2J.1, hs, map_add, map_smul, map_smul, al_J_one h2J, h2δ, add_mul, mul_add,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
        ((hW w).1 hw).1]) hz hzT
  obtain ⟨hy1, hy2⟩ := (hW y).1 hy
  refine ⟨J, hJ, ?_, ?_, hJs⟩
  · rw [hJt, h2δ]
    apply al_conj_fix hh
    rw [mul_sub, sub_mul, ← mul_assoc, stab2 s hδs, mul_assoc, hy1, ← mul_assoc, ← mul_assoc, hy1,
      mul_assoc y δ s, hδs, mul_assoc, mul_assoc y s δ]
  · rw [hJt, h2p, mul_neg, neg_mul]
    congr 1
    apply al_conj_fix hh
    rw [mul_sub, sub_mul, ← mul_assoc, stab3 s hps, neg_mul, mul_assoc, hy2, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, hy2, neg_mul, mul_assoc y p s, hps, mul_neg, neg_neg, ← mul_assoc]

/-- a symmetric element commuting with `δ` lies in the centralizer of `δ, p, s` -/
lemma al_sym_in {F D : Type*} [Field F] [DivisionRing D] [Algebra F D]
    (h2 : (2:F) ≠ 0) {J : D →ₗ[F] D} (hJ : al_AI F J) {a : F} {δ p s : D}
    (hp : p * p = algebraMap F D a) (hp0 : p ≠ 0) {r t : F} (hs : s * s = r • 1 + t • δ)
    (hs0 : s ≠ 0) (hδp : δ * p = p * δ) (hδs : δ * s = s * δ) (hps : p * s = -(s * p))
    (hJp : J p = -p) (hJs : J s = -s) (hJK : ∀ k ∈ al_C F {δ, p, s}, J k = k)
    {c : D} (hc : δ * c = c * δ) (hJc : J c = c) : c ∈ al_C F {δ, p, s} := by
  have hsp : s * p = -(p * s) := by rw [hps, neg_neg]
  obtain ⟨A, hA, B, hB, hAB⟩ := al_split h2 (al_C F {δ}) (al_C F {δ, p}) p s hp0 hs0 hps
    (fun w => by rw [al_mem_C1, al_mem_C2])
    (fun w hw => al_mem_C1.2 (al_conj_comm hp0 (Or.inl hδp) (al_mem_C1.1 hw)))
    (fun w => (al_C_mul hs0 (al_mem_C1.2 hδs) w).1)
    (fun w _ => by rw [hp, Algebra.commutes]) c (al_mem_C1.2 hc)
  have key := al_split h2 (al_C F {δ, p}) (al_C F {δ, p, s}) s p hs0 hp0 hsp
    (fun w => by rw [al_mem_C2, al_mem_C3, and_assoc])
    (fun w hw => al_mem_C2.2 ⟨al_conj_comm hs0 (Or.inl hδs) (al_mem_C2.1 hw).1,
      al_conj_comm hs0 (Or.inr hps) (al_mem_C2.1 hw).2⟩)
    (fun w => (al_C_mul hp0 (al_mem_C2.2 ⟨hδp, rfl⟩) w).1)
    (fun w hw => by
      rw [hs, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        one_mul, mul_one, (al_mem_C2.1 hw).1])
  obtain ⟨k0, h0, k1, h1, hA'⟩ := key A hA
  obtain ⟨k2, h2', k3, h3, hB'⟩ := key B hB
  have e1 : J (k1 * p) = -(k1 * p) := by
    rw [hJ.1, hJK _ h1, hJp, neg_mul, (al_mem_C3.1 h1).2.1]
  have e2 : J (k2 * s) = -(k2 * s) := by
    rw [hJ.1, hJK _ h2', hJs, neg_mul, (al_mem_C3.1 h2').2.2]
  have e3 : J (k3 * p * s) = -(k3 * p * s) := by
    rw [hJ.1, hJ.1, hJK _ h3, hJp, hJs, neg_mul, neg_mul, mul_neg, neg_neg,
      (al_mem_C3.1 h3).2.1, ← mul_assoc, (al_mem_C3.1 h3).2.2, mul_assoc, hsp, mul_neg, mul_assoc]
  have hcs : c = k0 + (k1 * p + k2 * s + k3 * p * s) := by
    rw [hAB, hA', hB', add_mul]
    abel
  have e4 : J (k1 * p + k2 * s + k3 * p * s) = -(k1 * p + k2 * s + k3 * p * s) := by
    rw [map_add, map_add, e1, e2, e3]
    abel
  rw [hcs, map_add, hJK _ h0, e4, add_right_inj] at hJc
  rw [hcs, al_neg_eq h2 hJc.symm, add_zero]
  exact h0

lemma al_ne_zero_of_sq {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] {x : D} (d : Fˣ)
    (hx : x * x = algebraMap F D d) : x ≠ 0 := by
  rintro rfl
  rw [zero_mul] at hx
  exact d.ne_zero ((algebraMap F D).injective (by rw [← hx, map_zero]))

lemma al_dims {F D : Type*} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    (h2 : (2:F) ≠ 0) (d a : Fˣ) {δ p s x : D} (hδ : δ * δ = algebraMap F D d)
    (hp : p * p = algebraMap F D a) {r t : F} (hs : s * s = r • 1 + t • δ)
    (hs0 : s ≠ 0) (hδp : δ * p = p * δ) (hδs : δ * s = s * δ) (hps : p * s = -(s * p))
    (hx0 : x ≠ 0) (hδx : δ * x = -(x * δ)) :
    Module.finrank F D = 8 * Module.finrank F (al_C F {δ, p, s}) := by
  have hp0 := al_ne_zero_of_sq a hp
  have hsp : s * p = -(p * s) := by rw [hps, neg_neg]
  have e1 := al_dim_C1 h2 d δ x hδ hx0 hδx
  have e2 := al_half h2 (al_C F {δ}) (al_C F {δ, p}) p s hp0 hs0 hps
    (fun w => by rw [al_mem_C1, al_mem_C2])
    (fun w hw => al_mem_C1.2 (al_conj_comm hp0 (Or.inl hδp) (al_mem_C1.1 hw)))
    (fun w => (al_C_mul hs0 (al_mem_C1.2 hδs) w))
    (fun w _ => by rw [hp, Algebra.commutes])
  have e3 := al_half h2 (al_C F {δ, p}) (al_C F {δ, p, s}) s p hs0 hp0 hsp
    (fun w => by rw [al_mem_C2, al_mem_C3, and_assoc])
    (fun w hw => al_mem_C2.2 ⟨al_conj_comm hs0 (Or.inl hδs) (al_mem_C2.1 hw).1,
      al_conj_comm hs0 (Or.inr hps) (al_mem_C2.1 hw).2⟩)
    (fun w => (al_C_mul hp0 (al_mem_C2.2 ⟨hδp, rfl⟩) w))
    (fun w hw => by
      rw [hs, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        one_mul, mul_one, (al_mem_C2.1 hw).1])
  omega

/-- a quaternion algebra inside a central division algebra of dimension 16 splits off -/
lemma al_split_off {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    [Algebra.IsCentral F D] (h2 : (2:F) ≠ 0) (h16 : Module.finrank F D = 16) (d b : Fˣ) {x y : D}
    (hx : x * x = algebraMap F D d) (hy : y * y = algebraMap F D b) (hxy : x * y = -(y * x)) :
    ∃ d' b' : Fˣ, Nonempty (D ≃ₐ[F]
      (QuaternionAlgebra F (d':F) 0 (b':F) ⊗[F] QuaternionAlgebra F (d:F) 0 (b:F))) := by
  have hx0 := al_ne_zero_of_sq d hx
  have hy0 := al_ne_zero_of_sq b hy
  have hyx : y * x = -(x * y) := by rw [hxy, neg_neg]
  have e1 := al_dim_C1 h2 d x y hx hy0 hxy
  have e2 := al_half h2 (al_C F {x}) (al_C F {x, y}) y x hy0 hx0 hyx
    (fun w => by rw [al_mem_C1, al_mem_C2])
    (fun w hw => al_mem_C1.2 (al_conj_comm hy0 (Or.inr hxy) (al_mem_C1.1 hw)))
    (fun w => (al_C_mul hx0 (al_mem_C1.2 rfl) w))
    (fun w _ => by rw [hy, Algebra.commutes])
  let M : Subalgebra F D := Subalgebra.centralizer F {x, y}
  have hM : Module.finrank F M = 4 := by
    have : Module.finrank F M = Module.finrank F (al_C F {x, y}) := rfl
    omega
  have hMc : ∀ m : M, x * (m:D) = m * x ∧ y * (m:D) = m * y := fun m =>
    (al_mem_C2 (F := F)).1 m.2
  obtain ⟨f, -, -, hf⟩ := al_quat_hom (d:F) (b:F) x y hx hy hxy
  have hcom : ∀ (m : M) (q : QuaternionAlgebra F (d:F) 0 (b:F)), Commute (M.val m) (f q) := by
    intro m q
    obtain ⟨hm1, hm2⟩ := hMc m
    have c1 : Commute (m:D) x := hm1.symm
    have c2 : Commute (m:D) y := hm2.symm
    rw [hf]
    have c0 : Commute (m:D) (algebraMap F D q.re) := (Algebra.commutes q.re (m:D)).symm
    exact ((c0.add_right (c1.smul_right _)).add_right
      (c2.smul_right _)).add_right ((c1.mul_right c2).smul_right _)
  let g : (M ⊗[F] QuaternionAlgebra F (d:F) 0 (b:F)) →ₐ[F] D := Algebra.TensorProduct.lift M.val f hcom
  have hQs : IsSimpleRing (QuaternionAlgebra F (d:F) 0 (b:F)) := quat_isSimple h2 d.ne_zero b.ne_zero
  have hQc : Algebra.IsCentral F (QuaternionAlgebra F (d:F) 0 (b:F)) := quat_isCentral h2 d.ne_zero
  have hMs : IsSimpleRing M := al_simple' (F := F)
  have hs : IsSimpleRing (M ⊗[F] QuaternionAlgebra F (d:F) 0 (b:F)) := isSimpleRing_tensorProduct
  have hi : Function.Injective g := RingHom.injective g.toRingHom
  have hfr : Module.finrank F (M ⊗[F] QuaternionAlgebra F (d:F) 0 (b:F)) = Module.finrank F D := by
    rw [Module.finrank_tensorProduct, hM, QuaternionAlgebra.finrank_eq_four, h16]
  have hfd : FiniteDimensional F (M ⊗[F] QuaternionAlgebra F (d:F) 0 (b:F)) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr, h16]; norm_num)
  have hsur : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g.toLinearMap) hfr).1 hi
  have hMcen : Algebra.IsCentral F M := by
    refine ⟨fun m hm => ?_⟩
    rw [Subalgebra.mem_center_iff] at hm
    have h1 : ∀ T, g T * (m:D) = m * g T := by
      intro T
      induction T using TensorProduct.induction_on with
      | zero => rw [map_zero, zero_mul, mul_zero]
      | tmul u q =>
        have k1 : g (u ⊗ₜ q) = (u:D) * f q := Algebra.TensorProduct.lift_tmul _ _ _ _ _
        have k2 : (u:D) * m = m * u := congrArg Subtype.val (hm u)
        have k3 : (m:D) * f q = f q * m := hcom m q
        rw [k1, mul_assoc, ← k3, ← mul_assoc, k2, mul_assoc]
      | add u v hu hv => rw [map_add, add_mul, mul_add, hu, hv]
    obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff F (x := (m:D))).1
      (Subalgebra.mem_center_iff.2 fun z => by
        obtain ⟨T, rfl⟩ := hsur z
        exact h1 T)
    exact Algebra.mem_bot.2 ⟨c, Subtype.ext hc.symm⟩
  obtain ⟨d', b', ⟨e⟩⟩ := al_quat_of_dim4' (F := F) (D := M) h2 hM
  exact ⟨d', b', ⟨(AlgEquiv.ofBijective g ⟨hi, hsur⟩).symm.trans
    (Algebra.TensorProduct.congr e AlgEquiv.refl)⟩⟩

lemma al_deg4 {F D : Type u} [Field F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    [Algebra.IsCentral F D] (h2 : (2:F) ≠ 0) (h16 : Module.finrank F D = 16) (d a : Fˣ) {δ p s : D}
    {J0 : D →ₗ[F] D} (hJ0 : al_AI F J0)
    (hδ : δ * δ = algebraMap F D d) (hδF : ∀ c : F, algebraMap F D c ≠ δ)
    (hp : p * p = algebraMap F D a) {r t : F} (hs : s * s = r • 1 + t • δ)
    (hs0 : s ≠ 0) (hδp : δ * p = p * δ) (hδs : δ * s = s * δ) (hps : p * s = -(s * p)) :
    ∃ b d' b' : Fˣ, Nonempty (D ≃ₐ[F]
      (QuaternionAlgebra F (d':F) 0 (b':F) ⊗[F] QuaternionAlgebra F (d:F) 0 (b:F))) := by
  have hp0 := al_ne_zero_of_sq a hp
  have hδ0 := al_ne_zero_of_sq d hδ
  obtain ⟨J, hJ, hJδ, hJp, hJs⟩ := al_goodJ h2 hJ0 hδ hδF hp hp0 hs hs0 hδp hδs hps
  obtain ⟨z, hz0, hδz⟩ := al_anti hδ hδF
  let W : Submodule F D := LinearMap.ker (LinearMap.mulLeft F δ + LinearMap.mulRight F δ)
  have hW : ∀ w, w ∈ W ↔ δ * w = -(w * δ) := fun w => by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      add_eq_zero_iff_eq_neg]
  obtain ⟨x, hxW, hJx, hx0⟩ := al_pm h2 hJ W (fun w hw => (hW _).2 (by
    have := congrArg J ((hW w).1 hw)
    rw [map_neg, hJ.1, hJ.1, hJδ] at this
    rw [this, neg_neg])) LinearMap.id ((hW z).2 hδz) hz0
  have hδx := (hW x).1 hxW
  rw [LinearMap.id_apply] at hx0
  have hdim := al_dims h2 d a hδ hp hs hs0 hδp hδs hps hx0 hδx
  have hK : Module.finrank F (al_C F {δ, p, s}) = 2 := by omega
  have hK' := al_two (al_C F {δ, p, s}) hK (x := δ)
    (al_mem_C3.2 ⟨by rw [mul_one, one_mul], by rw [mul_one, one_mul], by rw [mul_one, one_mul]⟩)
    (al_mem_C3.2 ⟨rfl, hδp.symm, hδs.symm⟩) hδF
  have hxx := al_sym_in h2 hJ hp hp0 hs hs0 hδp hδs hps hJp hJs (fun k hk => by
      obtain ⟨u, v, rfl⟩ := hK' k hk
      rw [map_add, map_smul, map_smul, al_J_one hJ, hJδ]) (c := x * x)
    (by rw [← mul_assoc, hδx, neg_mul, mul_assoc, hδx, mul_neg, neg_neg, mul_assoc])
    (by rw [hJ.1]; rcases hJx with h | h <;> rw [h]; rw [neg_mul_neg])
  obtain ⟨u, v, huv⟩ := hK' _ hxx
  obtain ⟨b, hb⟩ := al_scalar_sq h2 hδ0 hx0 hδx huv
  obtain ⟨d', b', h⟩ := al_split_off h2 h16 d b hδ hb hδx
  exact ⟨b, d', b', h⟩

lemma al_qI {R : Type*} [CommRing R] (a c : R) :
    (⟨0, 1, 0, 0⟩ : QuaternionAlgebra R a 0 c) * ⟨0, 1, 0, 0⟩ = ⟨a, 0, 0, 0⟩ := by
  ext <;> simp

lemma al_qJ {R : Type*} [CommRing R] (a c : R) :
    (⟨0, 0, 1, 0⟩ : QuaternionAlgebra R a 0 c) * ⟨0, 0, 1, 0⟩ = ⟨c, 0, 0, 0⟩ := by
  ext <;> simp

lemma al_qJI {R : Type*} [CommRing R] (a c : R) :
    (⟨0, 0, 1, 0⟩ : QuaternionAlgebra R a 0 c) * ⟨0, 1, 0, 0⟩
      = -((⟨0, 1, 0, 0⟩ : QuaternionAlgebra R a 0 c) * ⟨0, 0, 1, 0⟩) := by
  ext <;> simp

theorem albert4 {F E A : Type u} [Field F] [Field E] [Algebra F E] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] (h2 : (2:F) ≠ 0) {d : Fˣ}
    (h : QData F E d) (hA : BrauerEq F (A ⊗[F] A) F) (a : Fˣ) (w : Eˣ)
    (hw : BrauerEq E (E ⊗[F] A) (QuaternionAlgebra E (algebraMap F E a) 0 (w : E))) :
    ∃ L : List (Fˣ × Fˣ), BrauerEq F A (quatProd F L) := by
  obtain ⟨hE, hEf⟩ := al_qdata_fin h
  obtain ⟨D, i1, i2, i3, i4, hAD⟩ := al_wedd (F := F) (A := A)
  have hDD : BrauerEq F (D ⊗[F] D) F := (hAD.tensor hAD).symm.trans hA
  have h2E : (2:E) ≠ 0 := fun h0 => h2 ((algebraMap F E).injective (by rw [map_ofNat, h0, map_zero]))
  have ha0 : algebraMap F E a ≠ 0 := (map_ne_zero _).2 a.ne_zero
  let C := QuaternionAlgebra E (algebraMap F E a) 0 (w : E)
  have hCs : IsSimpleRing C := quat_isSimple h2E ha0 w.ne_zero
  have hCc : Algebra.IsCentral E C := quat_isCentral h2E ha0
  have hC4 : Module.finrank E C = 4 := QuaternionAlgebra.finrank_eq_four _ _ _
  have hCf : FiniteDimensional E C := FiniteDimensional.of_finrank_pos (by rw [hC4]; norm_num)
  have hEDs : IsSimpleRing (E ⊗[F] D) := isSimpleRing_tensorProduct
  have hCD : BrauerEq E C (E ⊗[F] D) := hw.symm.trans hAD.baseChange
  have hX : BrauerEq E ((E ⊗[F] D) ⊗[E] C) E :=
    ((BrauerEq.refl E (E ⊗[F] D)).tensor hCD).trans
      ((BrauerEq.of_algEquiv (baseChangeTensorAlgEquiv F E D D)).symm.trans
        ((hDD.baseChange (E := E)).trans (BrauerEq.of_algEquiv (Algebra.TensorProduct.rid F E E))))
  have hXs : IsSimpleRing ((E ⊗[F] D) ⊗[E] C) := isSimpleRing_tensorProduct
  obtain ⟨m, hm, ⟨e⟩⟩ := isSplit_of_brauerEq_self hX
  obtain ⟨n, hn, hnn⟩ := al_dim_sq (F := F) (D := D)
  have hr := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_baseChange, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one, hC4, hnn] at hr
  have hm2 : m = 2 * n := Nat.mul_self_inj.1 (by rw [← hr]; ring)
  let φD : D →ₐ[F] Matrix (Fin m) (Fin m) E :=
    ((e.toAlgHom.comp Algebra.TensorProduct.includeLeft).restrictScalars F).comp
      Algebra.TensorProduct.includeRight
  let φC : C →ₐ[E] Matrix (Fin m) (Fin m) E :=
    e.toAlgHom.comp Algebra.TensorProduct.includeRight
  have hcom : ∀ x c, φD x * φC c = φC c * φD x := fun x c => by
    show e ((1 ⊗ₜ x) ⊗ₜ 1) * e (1 ⊗ₜ c) = e (1 ⊗ₜ c) * e ((1 ⊗ₜ x) ⊗ₜ 1)
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]
  let ρ : D →ₐ[F] Module.End F (Fin m → E) := (al_matAct F E m).comp φD
  let σ : C →ₐ[F] Module.End F (Fin m → E) := (al_matAct F E m).comp (φC.restrictScalars F)
  have hdvd := al_dvd_of_action ρ
  rw [al_finrank_vec, hE, hnn, hm2] at hdvd
  have hn4 : n ∣ 4 := Nat.dvd_of_mul_dvd_mul_left hn (by
    have : n * 4 = 2 * n * 2 := by ring
    rw [this]; exact hdvd)
  have hle := Nat.le_of_dvd (by norm_num) hn4
  have hcases : n = 1 ∨ n = 2 ∨ n = 4 := by
    interval_cases n <;> omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨[], hAD.trans (al_dim1 hnn)⟩
  · obtain ⟨d', b', ⟨e'⟩⟩ := al_quat_of_dim4 (F := F) (D := D) h2 hnn
    exact ⟨[(d', b')], hAD.trans (BrauerEq.of_algEquiv
      (e'.trans (Algebra.TensorProduct.rid F F (QuaternionAlgebra F (d':F) 0 (b':F))).symm))⟩
  · have h16 : Module.finrank F D = 16 := hnn
    subst hm2
    have hv : (fun _ => 1 : Fin (2 * 4) → E) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hfr : Module.finrank F D = Module.finrank F (Fin (2 * 4) → E) := by
      rw [al_finrank_vec, hE, h16]
    obtain ⟨τ, -, h1, hτ⟩ := al_exists_anti ρ σ (fun x c => by
      show al_matAct F E _ (φD x) * al_matAct F E _ (φC c)
        = al_matAct F E _ (φC c) * al_matAct F E _ (φD x)
      rw [← map_mul, hcom, map_mul]) hfr hv
    have h16' : ((Module.finrank F D : ℕ) : F) ≠ 0 := by
      rw [h16]
      have : ((16 : ℕ) : F) = 2 ^ 4 := by norm_num
      rw [this]
      exact pow_ne_zero _ h2
    obtain ⟨J0, hJ1, hJ2⟩ := exists_involution h2 hDD (Or.inr h16')
    let I : C := ⟨0, 1, 0, 0⟩
    let K : C := ⟨0, 0, 1, 0⟩
    let G : C := algebraMap E C h.δ
    have hτs : ∀ c : F, τ (algebraMap F C c) = algebraMap F D c := fun c => by
      rw [Algebra.algebraMap_eq_smul_one (R := F) (A := C) c, map_smul, h1,
        ← Algebra.algebraMap_eq_smul_one]
    have hG : G * G = algebraMap F C d := by
      show algebraMap E C h.δ * algebraMap E C h.δ = _
      rw [← map_mul, ← sq, h.sq, ← IsScalarTower.algebraMap_apply]
    have hI : I * I = algebraMap F C a := al_qI _ _
    have hIK : K * I = -(I * K) := al_qJI _ _
    obtain ⟨r, t, hrt⟩ := h.gen (w:E)
    have hKw : K * K = algebraMap E C w := al_qJ _ _
    have hK : K * K = r • 1 + t • G := by
      have hrt' := congrArg (algebraMap E C) hrt
      rw [hKw, hrt', map_add, map_mul, ← Algebra.smul_def, algebraMap_smul,
        ← IsScalarTower.algebraMap_apply,
        Algebra.algebraMap_eq_smul_one (R := F) (A := C) r]
    have hδ : τ G * τ G = algebraMap F D d := by rw [← hτ, hG, hτs]
    have hp : τ I * τ I = algebraMap F D a := by rw [← hτ, hI, hτs]
    have hs : τ K * τ K = r • 1 + t • τ G := by
      rw [← hτ, hK, map_add, map_smul, map_smul, h1]
    have hs0 : τ K ≠ 0 := fun h0 => by
      have k1 : (K * K) * algebraMap E C (w:E)⁻¹ = 1 := by
        rw [hKw, ← map_mul, mul_inv_cancel₀ w.ne_zero, map_one]
      have k2 := congrArg τ k1
      rw [hτ, hτ, h0, zero_mul, mul_zero, h1] at k2
      exact zero_ne_one k2
    have hδF : ∀ c : F, algebraMap F D c ≠ τ G := fun c hc => h.nsq c (by
      apply (algebraMap F D).injective
      rw [← hδ, ← hc, ← map_mul, sq])
    obtain ⟨b, d', b', ⟨e'⟩⟩ := al_deg4 h2 h16 d a (δ := τ G) (p := τ I) (s := τ K) ⟨hJ1, hJ2⟩
      hδ hδF hp hs hs0
      (by rw [← hτ, ← hτ]; exact congrArg τ (Algebra.commutes h.δ I).symm)
      (by rw [← hτ, ← hτ]; exact congrArg τ (Algebra.commutes h.δ K).symm)
      (by rw [← hτ, ← hτ, hIK, map_neg])
    exact ⟨[(d', b'), (d, b)], hAD.trans (BrauerEq.of_algEquiv (e'.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl
        (Algebra.TensorProduct.rid F F (QuaternionAlgebra F (d:F) 0 (b:F))).symm)))⟩

end AlgLemmas
section Becher

section BecherR

lemma two_ne_zero_map (K L : Type u) [Field K] [Field L] [Algebra K L] (h2 : (2 : K) ≠ 0) :
    (2 : L) ≠ 0 := by
  intro h
  apply h2
  apply (algebraMap K L).injective
  rw [map_ofNat, map_zero, h]

/-- `b` is represented by the form `<1,-a>`. -/
def NR (K : Type u) [Field K] (a b : K) : Prop := ∃ x y : K, b = x ^ 2 - a * y ^ 2

/-- All quaternion algebras over `K` are split. -/
def A2 (K : Type u) [Field K] : Prop := ∀ a b : K, a ≠ 0 → b ≠ 0 → NR K a b

lemma NR.of_sq {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {a : K} (s b : K) (hs : s ^ 2 = a)
    (ha : a ≠ 0) : NR K a b := by
  have hs0 : s ≠ 0 := by rintro rfl; exact ha (by rw [← hs]; ring)
  refine ⟨(b + 1) / 2, (b - 1) / (2 * s), ?_⟩
  rw [← hs]; field_simp; ring

lemma NR.mul {K : Type u} [Field K] {a b c : K} (h : NR K a b) (h' : NR K a c) :
    NR K a (b * c) := by
  obtain ⟨x, y, rfl⟩ := h
  obtain ⟨u, v, rfl⟩ := h'
  exact ⟨x * u + a * y * v, x * v + y * u, by ring⟩

lemma NR.cancel {K : Type u} [Field K] {a b c : K} (h : NR K a (b * c)) (h' : NR K a c)
    (hc : c ≠ 0) : NR K a b := by
  obtain ⟨x, y, hxy⟩ := h.mul h'
  refine ⟨x / c, y / c, ?_⟩
  have : b * c * c = x ^ 2 - a * y ^ 2 := hxy
  field_simp
  linear_combination this

lemma NR.symm {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) {a b : K} (hb : b ≠ 0)
    (h : NR K a b) : NR K b a := by
  obtain ⟨x, y, hxy⟩ := h
  by_cases hy : y = 0
  · subst hy
    exact NR.of_sq h2 x a (by rw [hxy]; ring) hb
  · refine ⟨x / y, 1 / y, ?_⟩
    field_simp
    linear_combination hxy

lemma NR.map {K L : Type u} [Field K] [Field L] [Algebra K L] {a b : K} (h : NR K a b) :
    NR L (algebraMap K L a) (algebraMap K L b) := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨algebraMap K L x, algebraMap K L y, by simp⟩

lemma A2.quad_aux {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ} (h : QData F E d)
    (h2 : (2 : F) ≠ 0) (hA : A2 F) (a : F) (ha : a ≠ 0) (w : E) (hw : w ≠ 0) :
    NR E (algebraMap F E a) w := by
  have h2E : (2 : E) ≠ 0 := two_ne_zero_map F E h2
  have haE : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha
  obtain ⟨x, y, rfl⟩ := h.gen w
  have hn : x ^ 2 - (d : F) * y ^ 2 ≠ 0 := by
    intro h0
    by_cases hy : y = 0
    · subst hy
      have : x = 0 := by simpa using h0
      subst this
      simp at hw
    · refine h.nsq (x / y) ?_
      field_simp
      linear_combination h0
  have key : ∀ p r : F, x ^ 2 - (d : F) * y ^ 2 = p ^ 2 - a * r ^ 2 → x + p ≠ 0 →
      NR E (algebraMap F E a) (algebraMap F E x + algebraMap F E y * h.δ) := by
    intro p r hpr hxp
    have hc : 2 * (x + p) ≠ 0 := mul_ne_zero h2 hxp
    refine NR.cancel (c := algebraMap F E (2 * (x + p))) ?_ (hA a _ ha hc).map
      ((map_ne_zero _).2 hc)
    refine ⟨algebraMap F E x + algebraMap F E y * h.δ + algebraMap F E p, algebraMap F E r, ?_⟩
    have h1 := congrArg (algebraMap F E) hpr
    simp only [map_sub, map_mul, map_pow, map_add, map_ofNat] at h1 ⊢
    linear_combination -(algebraMap F E y) ^ 2 * h.sq + h1
  obtain ⟨p, r, hpr⟩ := hA a _ ha hn
  by_cases h1 : x + p = 0
  · by_cases h3 : x + -p = 0
    · have hx : x = 0 := by
        have : 2 * x = 0 := by linear_combination h1 + h3
        exact (mul_eq_zero.1 this).resolve_left h2
      have hp : p = 0 := by rw [hx] at h1; simpa using h1
      subst hx; subst hp
      have hr : r ≠ 0 := by rintro rfl; apply hn; rw [hpr]; ring
      refine NR.of_sq h2E (h.δ * algebraMap F E y / algebraMap F E r) _ ?_ haE
      have hrE : algebraMap F E r ≠ 0 := (map_ne_zero _).2 hr
      have h4 := congrArg (algebraMap F E) hpr
      simp only [map_sub, map_mul, map_pow, map_zero] at h4
      field_simp
      linear_combination (algebraMap F E y) ^ 2 * h.sq - h4
    · exact key (-p) r (by rw [hpr]; ring) h3
  · exact key p r hpr h1

lemma A2.quad {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ} (h : QData F E d)
    (h2 : (2 : F) ≠ 0) (hA : A2 F) : A2 E := by
  have h2E : (2 : E) ≠ 0 := two_ne_zero_map F E h2
  have aux := A2.quad_aux h h2 hA
  have aux' : ∀ (a : F), a ≠ 0 → ∀ w : E, w ≠ 0 → NR E w (algebraMap F E a) :=
    fun a ha w hw => (aux a ha w hw).symm h2E hw
  intro u w hu hw
  have dep : ∀ c : F, w = algebraMap F E c * u → NR E u w := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; apply hw; rw [hc]; simp
    have h1 : NR E u (-u) := ⟨0, 1, by ring⟩
    have h3 := h1.mul (aux' (-c) (neg_ne_zero.2 hc0) u hu)
    rw [hc]
    convert h3 using 1
    simp [mul_comm]
  obtain ⟨x, y, hxy⟩ := h.gen u
  obtain ⟨x', y', hxy'⟩ := h.gen w
  by_cases hD : x * y' - x' * y = 0
  · have hDE := congrArg (algebraMap F E) hD
    simp only [map_sub, map_mul, map_zero] at hDE
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by rintro rfl; apply hu; rw [hxy, hx]; simp
      have hyE : algebraMap F E y ≠ 0 := (map_ne_zero _).2 hy
      refine dep (y' / y) ?_
      rw [hxy, hxy', map_div₀]
      field_simp
      linear_combination -hDE
    · have hxE : algebraMap F E x ≠ 0 := (map_ne_zero _).2 hx
      refine dep (x' / x) ?_
      rw [hxy, hxy', map_div₀]
      field_simp
      linear_combination h.δ * hDE
  · have hDE : algebraMap F E x * algebraMap F E y' - algebraMap F E x' * algebraMap F E y ≠ 0 := by
      have := (map_ne_zero (algebraMap F E)).2 hD
      simpa using this
    have hs : algebraMap F E (y' / (x * y' - x' * y)) * u
        + algebraMap F E (-y / (x * y' - x' * y)) * w = 1 := by
      rw [hxy, hxy']
      simp only [map_div₀, map_neg, map_sub, map_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hDE]
      ring
    generalize y' / (x * y' - x' * y) = α at hs
    generalize -y / (x * y' - x' * y) = β at hs
    by_cases hα : α = 0
    · subst hα
      by_cases hβ : β = 0
      · subst hβ; simp at hs
      · have : w = algebraMap F E β⁻¹ := by
          have hβE : algebraMap F E β ≠ 0 := (map_ne_zero _).2 hβ
          rw [map_inv₀]; field_simp
          linear_combination hs - u * (map_zero (algebraMap F E))
        rw [this]
        exact aux' _ (inv_ne_zero hβ) u hu
    · have hαE : algebraMap F E α ≠ 0 := (map_ne_zero _).2 hα
      by_cases hβ : β = 0
      · subst hβ
        have : u = algebraMap F E α⁻¹ := by
          rw [map_inv₀]; field_simp
          linear_combination hs - w * (map_zero (algebraMap F E))
        rw [this]
        exact aux _ (inv_ne_zero hα) w hw
      · have hβE : algebraMap F E β ≠ 0 := (map_ne_zero _).2 hβ
        have h1 : NR E (algebraMap F E α * u) (w * algebraMap F E β) :=
          ⟨1, 1, by linear_combination hs⟩
        have h3 : NR E (algebraMap F E α * u) w :=
          h1.cancel (aux' β hβ _ (mul_ne_zero hαE hu)) hβE
        have h4 : NR E w (u * algebraMap F E α) := by
          have := h3.symm h2E hw
          rwa [mul_comm] at this
        exact (h4.cancel (aux' α hα w hw) hαE).symm h2E hu

lemma quat_split_of_A2 {K : Type u} [Field K] (h2 : (2 : K) ≠ 0) (hA : A2 K) (a b : Kˣ) :
    BrauerEq K (QuaternionAlgebra K (a : K) 0 (b : K)) K := by
  obtain ⟨x, y, hxy⟩ := hA a b a.ne_zero b.ne_zero
  obtain ⟨e⟩ := quat_split_of_isotropic h2 a.ne_zero b.ne_zero
    (⟨x, y, 1, 0⟩ : QuaternionAlgebra K (a : K) 0 (b : K))
    (fun h => one_ne_zero (congrArg QuaternionAlgebra.imJ h))
    (by simp only [quatNorm]; linear_combination -hxy)
  exact (BrauerEq.of_algEquiv e).trans (BrauerEq.matrix_self (by norm_num))

/-- `A2` for a simple extension `K = L(t)` of minimal degree. -/
lemma A2.of_generator {L K : Type u} [Field L] [Field K] [Algebra L K] (h2 : (2 : L) ≠ 0)
    (hsq : ∀ x : L, ∃ y : L, y ^ 2 = x) {N : ℕ} (t : K)
    (hroot : ∀ f : Polynomial L, 0 < f.natDegree → f.natDegree < N → ∃ x, f.IsRoot x)
    (hgen : ∀ x : K, ∃ f : Polynomial L, f.natDegree < N ∧ Polynomial.aeval t f = x)
    (ht : ∀ a : L, t ≠ algebraMap L K a) : A2 K := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero_map L K h2
  have ind : ∀ P : K → Prop, (∀ x y, P x → P y → P (x * y)) →
      (∀ c : L, c ≠ 0 → P (algebraMap L K c)) → (∀ a : L, P (t - algebraMap L K a)) →
      ∀ x : K, x ≠ 0 → P x := by
    intro P hm hc hl
    have main : ∀ m : ℕ, ∀ f : Polynomial L, f.natDegree = m → m < N →
        Polynomial.aeval t f ≠ 0 → P (Polynomial.aeval t f) := by
      intro m
      induction m with
      | zero =>
        intro f hf _ h0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hf] at h0 ⊢
        rw [Polynomial.aeval_C] at h0 ⊢
        exact hc _ (fun h => h0 (by rw [h, map_zero]))
      | succ m ih =>
        intro f hf hm' h0
        obtain ⟨x, hx⟩ := hroot f (by omega) (by omega)
        obtain ⟨g, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hx
        have hg : g ≠ 0 := by rintro rfl; simp at h0
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hg,
          Polynomial.natDegree_X_sub_C] at hf
        rw [map_mul] at h0 ⊢
        refine hm _ _ ?_ (ih g (by omega) (by omega) (right_ne_zero_of_mul h0))
        simpa using hl x
    intro x hx
    obtain ⟨f, hf, rfl⟩ := hgen x
    exact main _ f rfl hf hx
  have hcl : ∀ c : L, c ≠ 0 → ∀ b : K, NR K (algebraMap L K c) b := by
    intro c hc b
    obtain ⟨s, hs⟩ := hsq c
    exact NR.of_sq h2K (algebraMap L K s) b (by rw [← map_pow, hs]) ((map_ne_zero _).2 hc)
  have hcr : ∀ c : L, c ≠ 0 → ∀ b : K, b ≠ 0 → NR K b (algebraMap L K c) :=
    fun c hc b hb => (hcl c hc b).symm h2K hb
  have hne : ∀ a : L, t - algebraMap L K a ≠ 0 := fun a => sub_ne_zero.2 (ht a)
  have h1 : ∀ (a : L) (x : K), x ≠ 0 → NR K (t - algebraMap L K a) x := by
    intro a
    refine ind _ (fun x y => NR.mul) (fun c hc => hcr c hc _ (hne a)) ?_
    intro b
    obtain ⟨i, hi⟩ := hsq (-1)
    obtain ⟨s, hs⟩ := hsq (a - b)
    refine ⟨algebraMap L K s, algebraMap L K i, ?_⟩
    rw [← map_pow, ← map_pow, hi, hs]
    simp
  intro a b ha hb
  refine NR.symm h2K ha ?_
  refine ind (fun x => NR K b x) (fun x y => NR.mul) (fun c hc => hcr c hc _ hb) ?_ a ha
  intro c
  exact (h1 c b hb).symm h2K hb

end BecherR

section BecherI

lemma involution_absurd {L D : Type u} [Field L] [DivisionRing D] [Algebra L D]
    [FiniteDimensional L D] [Algebra.IsCentral L D] (h2 : (2 : L) ≠ 0)
    (hsq : ∀ x : L, ∃ y : L, y ^ 2 = x) {n N : ℕ} (hn : Module.finrank L D = n * n)
    (hn1 : 1 < n) (hnN : n ≤ N)
    (hroot : ∀ f : Polynomial L, 0 < f.natDegree → f.natDegree < N → ∃ x, f.IsRoot x)
    (hs : BrauerEq L (D ⊗[L] D) L) : False := by
  classical
  obtain ⟨J, hJm, hJJ⟩ := exists_involution h2 hs (Or.inl hsq)
  have h2D : (2 : D) ≠ 0 := by
    intro h
    apply h2
    apply (algebraMap L D).injective
    rw [map_ofNat, map_zero, h]
  have low : ∀ w : D, (minpoly L w).natDegree < N → ∃ c : L, algebraMap L D c = w := by
    intro w hw
    have hi : IsIntegral L w := IsIntegral.of_finite L w
    obtain ⟨x, hx⟩ := hroot _ (minpoly.natDegree_pos hi) hw
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible hi) hx
    exact minpoly.mem_range_of_degree_eq_one L w h1
  have hJ1 : J 1 = 1 := by
    have h1 : J 1 ≠ 0 := by
      intro h
      have := hJJ 1
      rw [h, map_zero] at this
      exact zero_ne_one this
    have h3 := hJm 1 1
    rw [mul_one] at h3
    exact (mul_eq_left₀ h1).1 h3.symm
  have hJc : ∀ c : L, J (algebraMap L D c) = algebraMap L D c := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hJ1]
  have hx : ∃ x, J x ≠ x := by
    by_contra hcon
    push Not at hcon
    have hbot : (⊥ : Subalgebra L D) = ⊤ := by
      refine top_le_iff.1 (le_trans ?_ (Algebra.IsCentral.out (K := L) (D := D)))
      intro x _
      rw [Subalgebra.mem_center_iff]
      intro y
      have := hJm x y
      rw [hcon, hcon, hcon] at this
      exact this.symm
    have := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 hbot
    rw [hn] at this
    nlinarith
  obtain ⟨x, hx⟩ := hx
  obtain ⟨z, hz⟩ : ∃ z, z = x - J x := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by rw [hz]; exact sub_ne_zero.2 (Ne.symm hx)
  have hJz : J z = -z := by rw [hz, map_sub, hJJ]; abel
  have hzz : J z ≠ z := by
    intro h
    rw [hJz] at h
    have : 2 * z = 0 := by rw [two_mul]; nth_rewrite 1 [← h]; simp
    exact (mul_ne_zero h2D hz0) this
  have hzi : IsIntegral L z := IsIntegral.of_finite L z
  have hdz := minpoly_degree_le hn z
  have hlt : (minpoly L (z * z)).natDegree < (minpoly L z).natDegree := by
    by_contra hge
    push Not at hge
    have hli := linearIndependent_pow (K := L) (z * z)
    have hZ := Submodule.span_range_natDegree_eq_adjoin (minpoly.monic hzi) (minpoly.aeval L z)
    have hWZ : Submodule.span L (Set.range fun i : Fin (minpoly L (z * z)).natDegree =>
        (z * z) ^ (i : ℕ)) = Subalgebra.toSubmodule (Algebra.adjoin L {z}) := by
      refine Submodule.eq_of_le_of_finrank_le ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hzm : z ∈ Algebra.adjoin L {z} := Algebra.self_mem_adjoin_singleton L z
        exact pow_mem (mul_mem hzm hzm) _
      · rw [finrank_span_eq_card hli, Fintype.card_fin, ← hZ]
        refine le_trans (finrank_span_finset_le_card _) (le_trans Finset.card_image_le ?_)
        simpa using hge
    have hzW : z ∈ Submodule.span L (Set.range fun i : Fin (minpoly L (z * z)).natDegree =>
        (z * z) ^ (i : ℕ)) := by
      rw [hWZ]; exact Algebra.self_mem_adjoin_singleton L z
    have hfix : ∀ i : ℕ, J ((z * z) ^ i) = (z * z) ^ i := by
      intro i
      induction i with
      | zero => simpa using hJ1
      | succ i ih => rw [pow_succ, hJm, ih, hJm, hJz, neg_mul_neg, ← pow_succ', pow_succ]
    apply hzz
    refine Submodule.span_induction (p := fun w _ => J w = w) ?_ ?_ ?_ ?_ hzW
    · rintro _ ⟨i, rfl⟩; exact hfix i
    · exact map_zero J
    · intro a b _ _ ha hb; rw [map_add, ha, hb]
    · intro c a _ ha; rw [map_smul, ha]
  obtain ⟨c, hc⟩ := low (z * z) (by omega)
  obtain ⟨y, hy⟩ := hsq c
  have hcomm : algebraMap L D y * z = z * algebraMap L D y := Algebra.commutes y z
  have h0 : (z - algebraMap L D y) * (z + algebraMap L D y) = 0 := by
    have : algebraMap L D y * algebraMap L D y = z * z := by rw [← map_mul, ← hc, ← hy, sq]
    rw [sub_mul, mul_add, mul_add, hcomm, this]; abel
  rcases mul_eq_zero.1 h0 with h | h
  · apply hzz; rw [sub_eq_zero.1 h, hJc]
  · apply hzz; rw [eq_neg_of_add_eq_zero_left h, map_neg, hJc]

end BecherI

section BecherT

lemma TowSplit.congr {F A : Type u} [Field F] [Ring A] [Algebra F A] (h : TowSplit F A) :
    ∀ (B : Type u) [Ring B] [Algebra F B], (A ≃ₐ[F] B) → TowSplit F B := by
  induction h with
  | base h => intro B _ _ e; exact .base ((BrauerEq.of_algEquiv e.symm).trans h)
  | step d q _ ih =>
    intro B _ _ e
    exact .step d q (ih _ (Algebra.TensorProduct.congr AlgEquiv.refl e))

lemma exists_hom_of_split {F A K : Type u} [Field F] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] [Field K] [Algebra F K]
    (h : BrauerEq K (K ⊗[F] A) K) :
    ∃ n : ℕ, 0 < n ∧ Module.finrank F A = n * n ∧
      Nonempty (A →ₐ[F] Matrix (Fin n) (Fin n) K) := by
  have : IsSimpleRing (K ⊗[F] A) := isSimpleRing_tensorProduct
  obtain ⟨r, hr, ⟨e⟩⟩ := isSplit_of_brauerEq_self h
  refine ⟨r, hr, ?_, ⟨(e.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight⟩⟩
  rw [← Module.finrank_baseChange (R := K) (S := F) (M' := A), e.toLinearEquiv.finrank_eq,
    Module.finrank_matrix]
  simp

lemma split_of_hom {F A K : Type u} [Field F] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] [Field K] [Algebra F K]
    {n : ℕ} (hn : 0 < n) (hfr : Module.finrank F A = n * n)
    (φ : A →ₐ[F] Matrix (Fin n) (Fin n) K) : BrauerEq K (K ⊗[F] A) K := by
  have : IsSimpleRing (K ⊗[F] A) := isSimpleRing_tensorProduct
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ψ : K ⊗[F] A →ₐ[K] Matrix (Fin n) (Fin n) K :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) φ (fun x y => Algebra.commutes x (φ y))
  have hinj : Function.Injective ψ := ψ.toRingHom.injective
  have hfr' : Module.finrank K (K ⊗[F] A) = Module.finrank K (Matrix (Fin n) (Fin n) K) := by
    rw [Module.finrank_baseChange, hfr, Module.finrank_matrix]
    simp
  have hsurj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ.toLinearMap) hfr').1 hinj
  exact (BrauerEq.of_algEquiv (AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩)).trans
    (BrauerEq.matrix_self hn)

lemma exists_quad {K E : Type u} [Field K] [Field E] [Algebra K E] (d : Kˣ)
    (hd : ∀ x : K, x ^ 2 ≠ (d : K)) (δ : E) (hδ : δ ^ 2 = algebraMap K E d) :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Algebra K' E)
      (_ : IsScalarTower K K' E) (_ : QData K K' d),
      ∀ x y : K, ∃ z : K', algebraMap K' E z = algebraMap K E x + algebraMap K E y * δ := by
  let f : QuadExtField K (d : K) hd →ₐ[K] E := QuadExtField.toAlgHomOfSq δ hδ
  letI : Algebra (QuadExtField K (d : K) hd) E := f.toRingHom.toAlgebra
  refine ⟨QuadExtField K (d : K) hd, inferInstance, inferInstance, this,
    IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm),
    ⟨QuadExtField.sqrt K d hd, QuadExtField.sqrt_sq, hd, ?_⟩, ?_⟩
  · intro e
    exact ⟨QuadExtField.re e, QuadExtField.im e, QuadExt.ext
      (by change QuadExtField.re e = QuadExtField.re _; simp)
      (by change QuadExtField.im e = QuadExtField.im _; simp)⟩
  · intro x y
    refine ⟨algebraMap K _ x + algebraMap K _ y * QuadExtField.sqrt K d hd, ?_⟩
    change f _ = _
    rw [map_add, map_mul, f.commutes, f.commutes]
    congr 2
    change QuadExtField.toAlgHomOfSq δ hδ _ = _
    rw [QuadExtField.toAlgHomOfSq_apply]
    simp

lemma TowSplit.descend {L B : Type u} [Field L] [Ring B] [Algebra L B] (h : TowSplit L B) :
    ∀ (F A : Type u) [Field F] [Ring A] [Algebra F A] [Algebra.IsCentral F A] [IsSimpleRing A]
      [FiniteDimensional F A] [Algebra F L], (B ≃ₐ[L] L ⊗[F] A) →
      ∃ s : Finset L, ∀ (K : Type u) [Field K] [Algebra F K] [Algebra K L] [IsScalarTower F K L],
        (∀ x ∈ s, ∃ y : K, algebraMap K L y = x) → TowSplit K (K ⊗[F] A) := by
  classical
  induction h with
  | @base L B _ _ _ h =>
    intro F A _ _ _ _ _ _ _ e
    obtain ⟨n, hn, hfr, ⟨φ⟩⟩ := exists_hom_of_split ((BrauerEq.of_algEquiv e.symm).trans h)
    let b := Module.finBasis F A
    refine ⟨Finset.univ.image fun p : Fin (Module.finrank F A) × Fin n × Fin n =>
      φ (b p.1) p.2.1 p.2.2, ?_⟩
    intro K _ _ _ _ hK
    let ι : Matrix (Fin n) (Fin n) K →ₐ[F] Matrix (Fin n) (Fin n) L :=
      (IsScalarTower.toAlgHom F K L).mapMatrix
    have hι : Function.Injective ι := by
      intro M N hMN
      ext i j
      apply (algebraMap K L).injective
      exact congrFun (congrFun hMN i) j
    have hr : ∀ a : A, φ a ∈ ι.range := by
      intro a
      have : ∀ i, φ (b i) ∈ ι.range := by
        intro i
        have hy : ∀ r c, ∃ y : K, algebraMap K L y = φ (b i) r c := fun r c =>
          hK _ (Finset.mem_image.2 ⟨(i, r, c), Finset.mem_univ _, rfl⟩)
        choose y hy using hy
        exact ⟨Matrix.of y, by ext r c; exact hy r c⟩
      rw [← b.sum_repr a, map_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Subalgebra.smul_mem _ (this i) _
    exact .base (split_of_hom hn hfr
      ((AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (φ.codRestrict ι.range hr)))
  | @step L E B _ _ _ _ _ d q _ ih =>
    intro F A _ _ _ _ _ _ _ e
    letI : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
    have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨s, hs⟩ := ih F A ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
      (cancelBaseChangeAlgEquiv F L E A))
    choose x y hxy using q.gen
    refine ⟨insert (d : L) (s.image x ∪ s.image y), ?_⟩
    intro K _ _ _ _ hK
    obtain ⟨d0, hd0⟩ := hK d (Finset.mem_insert_self _ _)
    have hd00 : d0 ≠ 0 := by
      rintro rfl
      exact d.ne_zero (by rw [← hd0, map_zero])
    letI : Algebra K E := ((algebraMap L E).comp (algebraMap K L)).toAlgebra
    have hKLE : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨K', _, _, _, _, q', hq'⟩ := exists_quad (E := E) (Units.mk0 d0 hd00)
      (fun z hz => q.nsq (algebraMap K L z) (by rw [← map_pow, hz, ← hd0]; rfl)) q.δ
      (by rw [q.sq, ← hd0]; rfl)
    letI : Algebra F K' := ((algebraMap K K').comp (algebraMap F K)).toAlgebra
    have : IsScalarTower F K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower F K' E := IsScalarTower.of_algebraMap_eq (fun z => by
      change algebraMap L E (algebraMap F L z) = algebraMap K' E (algebraMap K K' (algebraMap F K z))
      rw [← IsScalarTower.algebraMap_apply K K' E, IsScalarTower.algebraMap_apply F K L]
      rfl)
    refine .step (Units.mk0 d0 hd00) q' ((hs K' ?_).congr _
      (cancelBaseChangeAlgEquiv F K K' A).symm)
    intro w hw
    obtain ⟨x0, hx0⟩ := hK (x w) (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem x hw)))
    obtain ⟨y0, hy0⟩ := hK (y w) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem y hw)))
    obtain ⟨z, hz⟩ := hq' x0 y0
    refine ⟨z, ?_⟩
    rw [hz, hxy w, ← hx0, ← hy0]
    rfl

lemma TowSplit.split_of_A2 {K B : Type u} [Field K] [Ring B] [Algebra K B] (h : TowSplit K B) :
    (2 : K) ≠ 0 → A2 K → Algebra.IsCentral K B → IsSimpleRing B → FiniteDimensional K B →
      BrauerEq K B K := by
  induction h with
  | base h => intros; exact h
  | @step K E B _ _ _ _ _ d q _ ih =>
    intro h2 hA _ _ _
    have hE := ih (two_ne_zero_map K E h2) (hA.quad q h2) isCentral_baseChange
      isSimpleRing_tensorProduct inferInstance
    obtain ⟨b, hb⟩ := quat_of_quadratic_split h2 q hE
    exact hb.trans (quat_split_of_A2 h2 hA d b)

end BecherT

section BecherC

open scoped IntermediateField

lemma aeval_gen_low {L Ω : Type u} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)
    (ht : IsIntegral L t) (x : L⟮t⟯) :
    ∃ f : Polynomial L, f.natDegree < (minpoly L t).natDegree ∧
      Polynomial.aeval (IntermediateField.AdjoinSimple.gen L t) f = x := by
  obtain ⟨f, hf, hx⟩ := (IntermediateField.adjoin.powerBasis ht).exists_eq_aeval x
  rw [IntermediateField.adjoin.powerBasis_dim] at hf
  rw [IntermediateField.adjoin.powerBasis_gen] at hx
  exact ⟨f, hf, hx.symm⟩

noncomputable def qdata_adjoin {L Ω : Type u} [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (d : Lˣ)
    (hd : ∀ x : L, x ^ 2 ≠ (d : L)) (ht : t ^ 2 = algebraMap L Ω d) : QData L L⟮t⟯ d where
  δ := IntermediateField.AdjoinSimple.gen L t
  sq := Subtype.ext ht
  nsq := hd
  gen := by
    have hp : (Polynomial.X ^ 2 - Polynomial.C (d : L)).Monic :=
      Polynomial.monic_X_pow_sub_C _ two_ne_zero
    have h0 : Polynomial.aeval t (Polynomial.X ^ 2 - Polynomial.C (d : L)) = 0 := by
      simp [ht]
    have hi : IsIntegral L t := ⟨_, hp, h0⟩
    intro e
    obtain ⟨f, hf, rfl⟩ := aeval_gen_low t hi e
    have h1 := Polynomial.natDegree_le_of_dvd (minpoly.dvd L t h0) hp.ne_zero
    rw [Polynomial.natDegree_X_pow_sub_C] at h1
    obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
      (show f.natDegree ≤ 1 by omega)
    refine ⟨b, a, ?_⟩
    rw [hab]
    simp [add_comm]

lemma central_of_matrix {L B D : Type u} [Field L] [Ring B] [Algebra L B] [Algebra.IsCentral L B]
    [DivisionRing D] [Algebra L D] {m : ℕ} (hm : 0 < m)
    (e : B ≃ₐ[L] Matrix (Fin m) (Fin m) D) : Algebra.IsCentral L D := by
  constructor
  intro c hc
  rw [Subalgebra.mem_center_iff] at hc
  have h1 : e.symm (Matrix.scalar (Fin m) c) ∈ Subalgebra.center L B := by
    rw [Subalgebra.mem_center_iff]
    intro b
    apply e.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    exact (Matrix.scalar_commute c (fun r => (hc r).symm) (e b)).symm
  obtain ⟨l, hl⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out (K := L) (D := B) h1)
  refine Algebra.mem_bot.2 ⟨l, ?_⟩
  have h3 := congrArg e hl
  rw [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] at h3
  have h4 := congrFun (congrFun h3 ⟨0, hm⟩) ⟨0, hm⟩
  simpa [Matrix.algebraMap_matrix_apply] using h4

lemma becher_core {L Ω B : Type u} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic L Ω] [Ring B] [Algebra L B] [Algebra.IsCentral L B] [IsSimpleRing B]
    [FiniteDimensional L B] (h2 : (2 : L) ≠ 0) (hB : BrauerEq L (B ⊗[L] B) L)
    (hmax : ∀ t : Ω, (∀ a : L, t ≠ algebraMap L Ω a) → TowSplit L⟮t⟯ (L⟮t⟯ ⊗[L] B)) :
    TowSplit L B := by
  classical
  by_contra hno
  have hsq : ∀ d : L, ∃ y : L, y ^ 2 = d := by
    intro d
    by_contra hd
    push Not at hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hd 0 (by simp)
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω d) (n := 2) two_pos
    refine hno (.step (Units.mk0 d hd0) (qdata_adjoin t (Units.mk0 d hd0) hd ht) (hmax t ?_))
    rintro a rfl
    exact hd a ((algebraMap L Ω).injective (by rw [map_pow, ht]))
  have hroots : ∀ N : ℕ, (∀ x : Ω, (minpoly L x).natDegree < N → ∃ a : L, x = algebraMap L Ω a) →
      ∀ f : Polynomial L, 0 < f.natDegree → f.natDegree < N → ∃ x, f.IsRoot x := by
    intro N hN f hf0 hfN
    have hdeg : f.degree ≠ 0 := fun h => by
      rw [Polynomial.natDegree_eq_of_degree_eq_some h] at hf0; exact lt_irrefl _ hf0
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω f hdeg
    have hf : f ≠ 0 := by rintro rfl; simp at hf0
    have h1 := Polynomial.natDegree_le_of_dvd (minpoly.dvd L x hx) hf
    obtain ⟨a, rfl⟩ := hN x (by omega)
    refine ⟨a, (algebraMap L Ω).injective ?_⟩
    rw [map_zero, ← hx, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
  have hex : ∃ m : ℕ, ∃ x : Ω, (∀ a : L, x ≠ algebraMap L Ω a) ∧ (minpoly L x).natDegree = m := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ x : Ω, ∃ a : L, x = algebraMap L Ω a := by
      intro x
      by_contra hx
      push Not at hx
      exact hcon _ x hx rfl
    have : IsAlgClosed L := by
      refine IsAlgClosed.of_exists_root L fun p _ hp => ?_
      exact hroots (p.natDegree + 1) (fun x _ => hall x) p hp.natDegree_pos (Nat.lt_succ_self _)
    obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed L B
    exact hno (.base ((BrauerEq.of_algEquiv e).trans (BrauerEq.matrix_self (Nat.pos_of_neZero n))))
  obtain ⟨t, htL, htN⟩ := Nat.find_spec hex
  have hlow : ∀ x : Ω, (minpoly L x).natDegree < (minpoly L t).natDegree →
      ∃ a : L, x = algebraMap L Ω a := by
    intro x hx
    by_contra hcon
    push Not at hcon
    rw [htN] at hx
    exact Nat.find_min hex hx ⟨x, hcon, rfl⟩
  have hroot := hroots _ hlow
  have hti : IsIntegral L t := Algebra.IsIntegral.isIntegral t
  have h2K : (2 : L⟮t⟯) ≠ 0 := two_ne_zero_map L L⟮t⟯ h2
  have hA2 : A2 L⟮t⟯ := A2.of_generator h2 hsq (IntermediateField.AdjoinSimple.gen L t) hroot
    (aeval_gen_low t hti) (fun a ha => htL a (congrArg Subtype.val ha))
  have hKB : BrauerEq L⟮t⟯ (L⟮t⟯ ⊗[L] B) L⟮t⟯ :=
    (hmax t htL).split_of_A2 h2K hA2 isCentral_baseChange isSimpleRing_tensorProduct inferInstance
  have : IsArtinianRing B := IsArtinianRing.of_finite L B
  obtain ⟨m, hm, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite L B
  have hm0 : 0 < m := Nat.pos_of_neZero m
  have : Algebra.IsCentral L D := central_of_matrix hm0 e
  have hBD : BrauerEq L B D := (BrauerEq.of_algEquiv e).trans (BrauerEq.matrix_self hm0)
  have hDD : BrauerEq L (D ⊗[L] D) L := (hBD.tensor hBD).symm.trans hB
  have hKD : BrauerEq L⟮t⟯ (L⟮t⟯ ⊗[L] D) L⟮t⟯ := hBD.baseChange.symm.trans hKB
  obtain ⟨n, hn, hfr, ⟨φ⟩⟩ := exists_hom_of_split hKD
  have : FiniteDimensional L L⟮t⟯ := IntermediateField.adjoin.finiteDimensional hti
  have hdvd := splitting_degree_dvd hn hfr φ
  rw [IntermediateField.adjoin.finrank hti] at hdvd
  have hnN := Nat.le_of_dvd (minpoly.natDegree_pos hti) hdvd
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · exact involution_absurd h2 hsq hfr hn1 hnN hroot hDD
  · obtain rfl : n = 1 := by omega
    have hbot := Subalgebra.bot_eq_top_iff_finrank_eq_one.2 (hfr.trans (one_mul 1))
    have hsurj : Function.Surjective (Algebra.ofId L D) := by
      intro x
      have : x ∈ (⊥ : Subalgebra L D) := by rw [hbot]; trivial
      exact Algebra.mem_bot.1 this
    have hinj : Function.Injective (Algebra.ofId L D) := (algebraMap L D).injective
    exact hno (.base (hBD.trans
      (BrauerEq.of_algEquiv (AlgEquiv.ofBijective (Algebra.ofId L D) ⟨hinj, hsurj⟩)).symm))

theorem towSplit_of_exponent_two {F A : Type u} [Field F] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] (h2 : (2 : F) ≠ 0)
    (hA : BrauerEq F (A ⊗[F] A) F) : TowSplit F A := by
  classical
  by_contra hno
  let Ω := AlgebraicClosure F
  let S : Set (IntermediateField F Ω) := {K | ¬ TowSplit K (K ⊗[F] A)}
  have hbot : (⊥ : IntermediateField F Ω) ∈ S := by
    intro h
    obtain ⟨s, hs⟩ := h.descend F A AlgEquiv.refl
    refine hno ((hs F ?_).congr _ (Algebra.TensorProduct.lid F A))
    intro x _
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 x.2
    exact ⟨y, Subtype.ext hy⟩
  obtain ⟨L, _, hL⟩ := zorn_le_nonempty₀ S (by
    intro c hcS hc y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro h
    obtain ⟨s, hs⟩ := h.descend F A AlgEquiv.refl
    have hmem : ∀ x : Ω, x ∈ sSup c → ∃ K ∈ c, x ∈ K := by
      intro x hx
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      rw [sSup_eq_iSup', ← SetLike.mem_coe,
        IntermediateField.coe_iSup_of_directed hc.directedOn.directed_val] at hx
      obtain ⟨K, hK⟩ := Set.mem_iUnion.1 hx
      exact ⟨K, K.2, hK⟩
    have hfin : ∀ s : Finset (sSup c : IntermediateField F Ω),
        ∃ K ∈ c, ∀ x ∈ s, (x : Ω) ∈ K := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨y, hy, by simp⟩
      | insert a s _ ih =>
        obtain ⟨K, hK, hKs⟩ := ih
        obtain ⟨K', hK', ha⟩ := hmem a a.2
        obtain ⟨K'', hK'', h1, h3⟩ := hc.directedOn K hK K' hK'
        refine ⟨K'', hK'', fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact h3 ha
        · exact h1 (hKs x hx)
    obtain ⟨K, hK, hKs⟩ := hfin s
    letI : Algebra K (sSup c : IntermediateField F Ω) :=
      (IntermediateField.inclusion (le_sSup hK)).toRingHom.toAlgebra
    have : IsScalarTower F K (sSup c : IntermediateField F Ω) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact hcS hK (hs K fun x hx => ⟨⟨x, hKs x hx⟩, rfl⟩)) ⊥ hbot
  apply hL.prop
  have : Algebra.IsCentral L (L ⊗[F] A) := isCentral_baseChange
  have : IsSimpleRing (L ⊗[F] A) := isSimpleRing_tensorProduct
  refine becher_core (Ω := Ω) (two_ne_zero_map F L h2) ?_ ?_
  · exact (BrauerEq.of_algEquiv (baseChangeTensorAlgEquiv F L A A).symm).trans
      (hA.baseChange.trans (BrauerEq.of_algEquiv (Algebra.TensorProduct.rid F L L)))
  · intro t ht
    have hK : (L⟮t⟯).restrictScalars F ∉ S := by
      intro hKS
      have hle : L ≤ (L⟮t⟯).restrictScalars F := by
        intro x hx
        exact (L⟮t⟯).algebraMap_mem ⟨x, hx⟩
      have h1 := hL.le_of_ge hKS hle
      have h3 : t ∈ L := h1 (IntermediateField.mem_adjoin_simple_self L t)
      exact ht ⟨t, h3⟩ rfl
    have h1 : TowSplit L⟮t⟯ (L⟮t⟯ ⊗[F] A) := not_not.1 hK
    exact h1.congr _ (cancelBaseChangeAlgEquiv F L L⟮t⟯ A).symm

end BecherC

end Becher

section SymA

lemma algEquiv_of_simple_finrank {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B]
    [Algebra F B] [IsSimpleRing A] [Nontrivial B] [FiniteDimensional F A] [FiniteDimensional F B]
    (f : A →ₐ[F] B) (h : Module.finrank F A = Module.finrank F B) : Nonempty (A ≃ₐ[F] B) := by
  have hi : Function.Injective f := RingHom.injective (f : A →+* B)
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) h).mp hi
  exact ⟨AlgEquiv.ofBijective f ⟨hi, hs⟩⟩

lemma quat_split_of_rep {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) {x y : F} (h : b = x ^ 2 - a * y ^ 2) :
    Nonempty (QuaternionAlgebra F a 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) := by
  refine quat_split_of_isotropic h2 ha hb ⟨x, y, 1, 0⟩ ?_ ?_
  · intro h0
    have := congrArg QuaternionAlgebra.imJ h0
    simp at this
  · simp only [quatNorm]
    rw [h]; ring

lemma rep_of_isSquare {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {a : F} (r b : F) (hr : a = r ^ 2)
    (ha : a ≠ 0) : ∃ x y : F, b = x ^ 2 - a * y ^ 2 := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact ha hr
  refine ⟨(b + 1) / 2, (b - 1) / (2 * r), ?_⟩
  rw [hr]; field_simp; ring

lemma rep_of_quatNorm_zero {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) (q : QuaternionAlgebra F a 0 b) (hq : q ≠ 0) (hn : quatNorm a b q = 0) :
    ∃ x y : F, b = x ^ 2 - a * y ^ 2 := by
  obtain ⟨x, y, z, t⟩ := q
  simp only [quatNorm] at hn
  by_cases hv : z ^ 2 - a * t ^ 2 = 0
  · have hu : x ^ 2 - a * y ^ 2 = 0 := by linear_combination hn + b * hv
    by_cases ht : t = 0
    · have hz : z = 0 := by simpa [ht] using hv
      by_cases hy : y = 0
      · have hx : x = 0 := by simpa [hy] using hu
        exact absurd (by subst ht hz hy hx; rfl) hq
      · exact rep_of_isSquare h2 (x / y) b (by field_simp; linear_combination -hu) ha
    · exact rep_of_isSquare h2 (z / t) b (by field_simp; linear_combination -hv) ha
  · refine ⟨(x * z + a * y * t) / (z ^ 2 - a * t ^ 2), (x * t + y * z) / (z ^ 2 - a * t ^ 2), ?_⟩
    field_simp
    linear_combination (-(z ^ 2 - a * t ^ 2)) * hn

lemma rep_of_quat_split {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : Nonempty (QuaternionAlgebra F a 0 b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F)) :
    ∃ x y : F, b = x ^ 2 - a * y ^ 2 := by
  obtain ⟨e⟩ := h
  let m : Matrix (Fin 2) (Fin 2) F := Matrix.single 0 1 1
  have hm0 : m ≠ 0 := by
    intro h0; have := congrFun (congrFun h0 0) 1; simp [m] at this
  have hmm : m * m = 0 := by simp [m]
  refine rep_of_quatNorm_zero h2 ha hb (e.symm m) (by simpa using hm0) ?_
  have h1 : quatNorm a b (e.symm m) * quatNorm a b (e.symm m) = 0 := by
    rw [← quatNorm_mul, ← map_mul, hmm, map_zero]; simp [quatNorm]
  simpa using h1

lemma basis_lift_commute {F A : Type*} [Field F] [Ring A] [Algebra F A] {a b a' b' : F}
    (p : QuaternionAlgebra.Basis A a 0 b) (q : QuaternionAlgebra.Basis A a' 0 b')
    (hii : Commute p.i q.i) (hij : Commute p.i q.j) (hji : Commute p.j q.i)
    (hjj : Commute p.j q.j) (x : QuaternionAlgebra F a 0 b) (y : QuaternionAlgebra F a' 0 b') :
    Commute (p.liftHom x) (q.liftHom y) := by
  have hpi : Commute p.i q.k := by rw [← q.i_mul_j]; exact hii.mul_right hij
  have hpj : Commute p.j q.k := by rw [← q.i_mul_j]; exact hji.mul_right hjj
  have key : ∀ z : A, Commute z q.i → Commute z q.j → Commute z q.k → Commute z (q.liftHom y) := by
    intro z h1 h2 h3
    change Commute z (q.lift y)
    unfold QuaternionAlgebra.Basis.lift
    exact (((Algebra.commute_algebraMap_right y.re z).add_right (h1.smul_right _)).add_right
      (h2.smul_right _)).add_right (h3.smul_right _)
  have h1 := key _ hii hij hpi
  have h2 := key _ hji hjj hpj
  have h3 : Commute p.k (q.liftHom y) := by rw [← p.i_mul_j]; exact h1.mul_left h2
  change Commute (p.lift x) _
  unfold QuaternionAlgebra.Basis.lift
  exact (((Algebra.commute_algebraMap_left x.re _).add_left (h1.smul_left _)).add_left
      (h2.smul_left _)).add_left (h3.smul_left _)

lemma quat_swap {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty (QuaternionAlgebra F a 0 b ≃ₐ[F] QuaternionAlgebra F b 0 a) := by
  let p : QuaternionAlgebra.Basis (QuaternionAlgebra F b 0 a) a 0 b :=
    { i := ⟨0, 0, 1, 0⟩
      j := ⟨0, 1, 0, 0⟩
      k := ⟨0, 0, 0, -1⟩
      i_mul_i := by ext <;> simp
      j_mul_j := by ext <;> simp
      i_mul_j := by ext <;> simp
      j_mul_i := by ext <;> simp }
  have := quat_isSimple (F := F) h2 ha hb
  exact algEquiv_of_simple_finrank p.liftHom
    (by rw [QuaternionAlgebra.finrank_eq_four, QuaternionAlgebra.finrank_eq_four])

lemma quat_mul_right {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {a b b' : F} (ha : a ≠ 0)
    (hb : b ≠ 0) (hb' : b' ≠ 0) :
    BrauerEq F (QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F a 0 b')
      (QuaternionAlgebra F a 0 (b * b')) := by
  let i₁ : QuaternionAlgebra F a 0 b := ⟨0, 1, 0, 0⟩
  let j₁ : QuaternionAlgebra F a 0 b := ⟨0, 0, 1, 0⟩
  let i₂ : QuaternionAlgebra F a 0 b' := ⟨0, 1, 0, 0⟩
  let j₂ : QuaternionAlgebra F a 0 b' := ⟨0, 0, 1, 0⟩
  have hi₁ : i₁ * i₁ = a • 1 := by ext <;> simp [i₁]
  have hj₁ : j₁ * j₁ = b • 1 := by ext <;> simp [j₁]
  have hi₂ : i₂ * i₂ = a • 1 := by ext <;> simp [i₂]
  have hj₂ : j₂ * j₂ = b' • 1 := by ext <;> simp [j₂]
  have h₁ : j₁ * i₁ = -(i₁ * j₁) := by ext <;> simp [i₁, j₁]
  have h₂ : j₂ * i₂ = -(i₂ * j₂) := by ext <;> simp [i₂, j₂]
  let p : QuaternionAlgebra.Basis
      (QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F a 0 b') (a ^ 2) 0 b' :=
    { i := i₁ ⊗ₜ i₂
      j := 1 ⊗ₜ j₂
      k := i₁ ⊗ₜ (i₂ * j₂)
      i_mul_i := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, hi₁, hi₂, TensorProduct.smul_tmul_smul, pow_two,
          zero_smul, add_zero, Algebra.TensorProduct.one_def]
      j_mul_j := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, hj₂, one_mul, TensorProduct.tmul_smul,
          Algebra.TensorProduct.one_def]
      i_mul_j := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      j_mul_i := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, h₂, one_mul, TensorProduct.tmul_neg, zero_smul,
          zero_sub] }
  let q : QuaternionAlgebra.Basis
      (QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F a 0 b') a 0 (b * b') :=
    { i := i₁ ⊗ₜ 1
      j := j₁ ⊗ₜ j₂
      k := (i₁ * j₁) ⊗ₜ j₂
      i_mul_i := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, hi₁, one_mul, ← TensorProduct.smul_tmul',
          zero_smul, add_zero, Algebra.TensorProduct.one_def]
      j_mul_j := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, hj₁, hj₂, TensorProduct.smul_tmul_smul,
          Algebra.TensorProduct.one_def]
      i_mul_j := by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      j_mul_i := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, h₁, mul_one, TensorProduct.neg_tmul, zero_smul,
          zero_sub] }
  have hcomm : ∀ x y, Commute (p.liftHom x) (q.liftHom y) := by
    apply basis_lift_commute p q
    · change (i₁ ⊗ₜ[F] i₂) * (i₁ ⊗ₜ[F] 1) = (i₁ ⊗ₜ[F] 1) * (i₁ ⊗ₜ[F] i₂)
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    · change (i₁ ⊗ₜ[F] i₂) * (j₁ ⊗ₜ[F] j₂) = (j₁ ⊗ₜ[F] j₂) * (i₁ ⊗ₜ[F] i₂)
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, h₁, h₂,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    · change (1 ⊗ₜ[F] j₂) * (i₁ ⊗ₜ[F] 1) = (i₁ ⊗ₜ[F] 1) * (1 ⊗ₜ[F] j₂)
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    · change (1 ⊗ₜ[F] j₂) * (j₁ ⊗ₜ[F] j₂) = (j₁ ⊗ₜ[F] j₂) * (1 ⊗ₜ[F] j₂)
      simp [Algebra.TensorProduct.tmul_mul_tmul]
  let f := Algebra.TensorProduct.lift p.liftHom q.liftHom hcomm
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hbb : b * b' ≠ 0 := mul_ne_zero hb hb'
  have := quat_isSimple (F := F) h2 ha2 hb'
  have := quat_isSimple (F := F) h2 ha hbb
  have := quat_isSimple (F := F) h2 ha hb
  have := quat_isSimple (F := F) h2 ha hb'
  have := quat_isCentral (F := F) (a := a) (c := b * b') h2 ha
  have := quat_isCentral (F := F) (a := a) (c := b') h2 ha
  have hS : IsSimpleRing (QuaternionAlgebra F (a ^ 2) 0 b' ⊗[F] QuaternionAlgebra F a 0 (b * b')) :=
    isSimpleRing_tensorProduct
  have hS2 : IsSimpleRing (QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F a 0 b') :=
    isSimpleRing_tensorProduct
  obtain ⟨e⟩ := algEquiv_of_simple_finrank f (by
    simp only [Module.finrank_tensorProduct, QuaternionAlgebra.finrank_eq_four])
  obtain ⟨x, y, hxy⟩ := rep_of_isSquare h2 a b' rfl ha2
  exact (BrauerEq.of_algEquiv e.symm).trans
    (brauerEq_tensor_split_left (quat_split_of_rep h2 ha2 hb' hxy))

end SymA

section SymB

lemma quatProd_facts {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) : ∀ L : List (Fˣ × Fˣ),
    IsSimpleRing (quatProd F L) ∧ Algebra.IsCentral F (quatProd F L) ∧
      FiniteDimensional F (quatProd F L)
  | [] => ⟨inferInstanceAs (IsSimpleRing F), inferInstanceAs (Algebra.IsCentral F F),
      inferInstanceAs (FiniteDimensional F F)⟩
  | (a, c) :: L => by
    obtain ⟨h1, h3, h4⟩ := quatProd_facts h2 L
    have := quat_isSimple (F := F) h2 a.ne_zero c.ne_zero
    have := quat_isCentral (F := F) (c := (c : F)) h2 a.ne_zero
    exact ⟨isSimpleRing_tensorProduct (F := F) (B := QuaternionAlgebra F (a : F) 0 (c : F))
        (A := quatProd F L),
      isCentral_tensorProduct (F := F) (B := QuaternionAlgebra F (a : F) 0 (c : F))
        (A := quatProd F L),
      inferInstanceAs (FiniteDimensional F
        (QuaternionAlgebra F (a : F) 0 (c : F) ⊗[F] quatProd F L))⟩

lemma quatProd_append {F : Type u} [Field F] : ∀ L L' : List (Fˣ × Fˣ),
    BrauerEq F (quatProd F (L ++ L')) (quatProd F L ⊗[F] quatProd F L')
  | [], L' => (BrauerEq.of_algEquiv (Algebra.TensorProduct.lid F (quatProd F L'))).symm
  | (a, c) :: L, L' =>
    ((BrauerEq.refl F (QuaternionAlgebra F (a : F) 0 (c : F))).tensor (quatProd_append L L')).trans
      (BrauerEq.of_algEquiv (Algebra.TensorProduct.assoc F F F
        (QuaternionAlgebra F (a : F) 0 (c : F)) (quatProd F L) (quatProd F L')).symm)

def symSetoid (F : Type u) [Field F] : Setoid (List (Fˣ × Fˣ)) where
  r L L' := BrauerEq F (quatProd F L) (quatProd F L')
  iseqv := ⟨fun _ => BrauerEq.refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Brauer classes of products of quaternion algebras. -/
def QB (F : Type u) [Field F] : Type u := Quotient (symSetoid F)

def QB.mk {F : Type u} [Field F] (L : List (Fˣ × Fˣ)) : QB F := Quotient.mk (symSetoid F) L

lemma QB.mk_eq {F : Type u} [Field F] {L L' : List (Fˣ × Fˣ)} :
    QB.mk L = QB.mk L' ↔ BrauerEq F (quatProd F L) (quatProd F L') :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

instance (F : Type u) [Field F] : Add (QB F) :=
  ⟨Quotient.map₂ (· ++ ·) fun a b h c d h' =>
    (quatProd_append a c).trans ((BrauerEq.tensor h h').trans (quatProd_append b d).symm)⟩

instance (F : Type u) [Field F] : Zero (QB F) := ⟨QB.mk []⟩

lemma QB.mk_append {F : Type u} [Field F] (L L' : List (Fˣ × Fˣ)) :
    QB.mk (L ++ L') = QB.mk L + QB.mk L' := rfl

instance (F : Type u) [Field F] : AddCommMonoid (QB F) where
  add_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    change QB.mk ((a ++ b) ++ c) = QB.mk (a ++ (b ++ c))
    rw [List.append_assoc]
  zero_add := by rintro ⟨a⟩; rfl
  add_zero := by
    rintro ⟨a⟩
    change QB.mk (a ++ []) = QB.mk a
    rw [List.append_nil]
  add_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact QB.mk_eq.mpr ((quatProd_append a b).trans
      ((BrauerEq.of_algEquiv (Algebra.TensorProduct.comm F (quatProd F a) (quatProd F b))).trans
        (quatProd_append b a).symm))
  nsmul := nsmulRec

/-- the class of the quaternion algebra `(a,b)` -/
def qs {F : Type u} [Field F] (a b : Fˣ) : QB F := QB.mk [(a, b)]

lemma quatProd_single {F : Type u} [Field F] (a b : Fˣ) :
    BrauerEq F (quatProd F [(a, b)]) (QuaternionAlgebra F (a : F) 0 (b : F)) :=
  BrauerEq.of_algEquiv (Algebra.TensorProduct.rid F F (QuaternionAlgebra F (a : F) 0 (b : F)))

lemma QB.mk_sum {F : Type u} [Field F] (L : List (Fˣ × Fˣ)) :
    QB.mk L = (L.map fun p => qs p.1 p.2).sum := by
  induction L with
  | nil => rfl
  | cons p L ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

lemma qs_eq_zero_iff {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a b : Fˣ) :
    qs a b = 0 ↔ ∃ x y : F, (b : F) = x ^ 2 - a * y ^ 2 := by
  constructor
  · intro h
    have h1 : BrauerEq F (QuaternionAlgebra F (a : F) 0 (b : F)) F :=
      (quatProd_single a b).symm.trans (QB.mk_eq.mp h)
    have := quat_isSimple (F := F) h2 a.ne_zero b.ne_zero
    obtain ⟨r, hr, ⟨e⟩⟩ := isSplit_of_brauerEq_self h1
    have hf := e.toLinearEquiv.finrank_eq
    rw [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one] at hf
    have : r = 2 := by nlinarith
    subst this
    exact rep_of_quat_split h2 a.ne_zero b.ne_zero ⟨e⟩
  · rintro ⟨x, y, h⟩
    obtain ⟨e⟩ := quat_split_of_rep h2 a.ne_zero b.ne_zero h
    exact QB.mk_eq.mpr ((quatProd_single a b).trans
      ((BrauerEq.of_algEquiv e).trans (BrauerEq.matrix_self (F := F) (A := F) (by decide : 0 < 2))))

lemma qs_comm {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a b : Fˣ) : qs a b = qs b a := by
  obtain ⟨e⟩ := quat_swap (F := F) h2 a.ne_zero b.ne_zero
  exact QB.mk_eq.mpr ((quatProd_single a b).trans
    ((BrauerEq.of_algEquiv e).trans (quatProd_single b a).symm))

lemma qs_mul_right {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a b b' : Fˣ) :
    qs a (b * b') = qs a b + qs a b' := by
  refine QB.mk_eq.mpr ((quatProd_single a (b * b')).trans ?_)
  rw [Units.val_mul]
  refine (quat_mul_right h2 a.ne_zero b.ne_zero b'.ne_zero).symm.trans ?_
  exact ((quatProd_single a b).symm.tensor (quatProd_single a b').symm).trans
    (quatProd_append [(a, b)] [(a, b')]).symm

lemma qs_mul_left {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a a' b : Fˣ) :
    qs (a * a') b = qs a b + qs a' b := by
  rw [qs_comm h2, qs_mul_right h2, qs_comm h2 b, qs_comm h2 b]

lemma qs_sq_right {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a s : Fˣ) : qs a (s ^ 2) = 0 :=
  (qs_eq_zero_iff h2 _ _).mpr ⟨s, 0, by simp⟩

lemma qs_add_self {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a b : Fˣ) : qs a b + qs a b = 0 := by
  rw [← qs_mul_right h2, ← pow_two, qs_sq_right h2]

lemma qs_neg_self {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a : Fˣ) : qs a (-a) = 0 :=
  (qs_eq_zero_iff h2 _ _).mpr ⟨0, 1, by simp⟩

lemma QB.add_self {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (x : QB F) : x + x = 0 := by
  obtain ⟨L⟩ := x
  change QB.mk L + QB.mk L = 0
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h1 : QB.mk (p :: L) = qs p.1 p.2 + QB.mk L := rfl
    rw [h1, add_add_add_comm, ih, qs_add_self h2, add_zero]

instance (F : Type u) [Field F] [NeZero (2 : F)] : Neg (QB F) := ⟨fun x => x⟩

instance (F : Type u) [Field F] [h2 : NeZero (2 : F)] : AddCommGroup (QB F) :=
  { (inferInstance : AddCommMonoid (QB F)) with
    neg := fun x => x
    zsmul := zsmulRec
    neg_add_cancel := fun x => QB.add_self h2.out x }

lemma qs_steinberg {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a b s : Fˣ) (hs : (s : F) = a + b) :
    qs a b = qs s (a * b * s) := by
  have h1 : qs (a * s⁻¹) (b * s⁻¹) = 0 := (qs_eq_zero_iff h2 _ _).mpr ⟨1, 1, by
    have := s.ne_zero
    push_cast
    field_simp
    linear_combination -hs⟩
  have : NeZero (2 : F) := ⟨h2⟩
  have inv : ∀ x : Fˣ, qs s x⁻¹ = qs s x := by
    intro x
    have h3 : qs s x⁻¹ + qs s x = 0 := by
      rw [← qs_mul_right h2, inv_mul_cancel]
      simpa using qs_sq_right h2 s 1
    have h4 := qs_add_self h2 s x
    exact add_right_cancel (h3.trans h4.symm)
  have invr : ∀ x y : Fˣ, qs x y⁻¹ = qs x y := by
    intro x y
    have h3 : qs x y⁻¹ + qs x y = 0 := by
      rw [← qs_mul_right h2, inv_mul_cancel]
      simpa using qs_sq_right h2 x 1
    exact add_right_cancel (h3.trans (qs_add_self h2 x y).symm)
  rw [qs_mul_left h2, qs_mul_right h2, qs_mul_right h2, invr, invr, qs_comm h2 s⁻¹,
    qs_comm h2 s⁻¹, invr, invr] at h1
  have e1 := qs_add_self h2 a s
  have e2 := qs_add_self h2 b s
  have e3 := qs_add_self h2 s s
  rw [qs_mul_right h2, qs_mul_right h2, qs_comm h2 s a, qs_comm h2 s b]
  have h5 : qs a b + (qs a s + qs b s + qs s s) = (qs a s + qs b s + qs s s) + (qs a s + qs b s + qs s s) := by
    rw [QB.add_self h2, ← h1]; abel_nf
  exact add_right_cancel h5

end SymB

section I3Stability

/-- `c` is a value of the norm form of the quaternion algebra `(a,b)`. -/
def P3 {F : Type u} [Field F] (a b c : F) : Prop :=
  ∃ x y z t : F, x ^ 2 - a * y ^ 2 - b * z ^ 2 + a * b * t ^ 2 = c

lemma P3.mul {F : Type u} [Field F] {a b c c' : F} (h : P3 a b c) (h' : P3 a b c') :
    P3 a b (c * c') := by
  obtain ⟨x, y, z, t, h⟩ := h
  obtain ⟨x', y', z', t', h'⟩ := h'
  have h1 := quatNorm_mul a b ⟨x, y, z, t⟩ ⟨x', y', z', t'⟩
  let q : QuaternionAlgebra F a 0 b := ⟨x, y, z, t⟩ * ⟨x', y', z', t'⟩
  exact ⟨q.re, q.imI, q.imJ, q.imK, by rw [← h, ← h']; exact h1⟩

lemma P3.sq {F : Type u} [Field F] (a b s : F) : P3 a b (s ^ 2) := ⟨s, 0, 0, 0, by ring⟩

lemma P3.inv {F : Type u} [Field F] {a b c : F} (h : P3 a b c) (hc : c ≠ 0) : P3 a b c⁻¹ := by
  have h1 := h.mul (P3.sq a b c⁻¹)
  have h2 : c * c⁻¹ ^ 2 = c⁻¹ := by field_simp
  rwa [h2] at h1

lemma P3.swap12 {F : Type u} [Field F] {a b c : F} (h : P3 a b c) : P3 b a c := by
  obtain ⟨x, y, z, t, h⟩ := h
  exact ⟨x, z, y, t, by rw [← h]; ring⟩

lemma P3.of_rep {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {a b x y : F} (hb : b ≠ 0)
    (h : b = x ^ 2 - a * y ^ 2) (c : F) : P3 a b c := by
  refine ⟨(c + 1) / 2, 0, (c - 1) / 2 * x / b, (c - 1) / 2 * y / b, ?_⟩
  have h3 : ((c + 1) / 2) ^ 2 - a * 0 ^ 2 - b * ((c - 1) / 2 * x / b) ^ 2 +
      a * b * ((c - 1) / 2 * y / b) ^ 2 =
      ((c + 1) / 2) ^ 2 - ((c - 1) / 2) ^ 2 * (x ^ 2 - a * y ^ 2) / b := by
    field_simp; ring
  rw [h3, ← h]; field_simp; ring

lemma P3.swap23 {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {a b c : F} (hc : c ≠ 0)
    (h : P3 a b c) : P3 a c b := by
  obtain ⟨x, y, z, t, h⟩ := h
  by_cases hv : z ^ 2 - a * t ^ 2 = 0
  · exact P3.of_rep h2 hc (x := x) (y := y) (by linear_combination -h - b * hv) b
  · refine ⟨(x * z + a * y * t) / (z ^ 2 - a * t ^ 2), (x * t + y * z) / (z ^ 2 - a * t ^ 2),
      z / (z ^ 2 - a * t ^ 2), t / (z ^ 2 - a * t ^ 2), ?_⟩
    field_simp
    linear_combination (z ^ 2 - a * t ^ 2) * h

lemma P3.of_isotropic {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) {x y z t : F} (h0 : ¬ (x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0))
    (h : x ^ 2 - a * y ^ 2 - b * z ^ 2 + a * b * t ^ 2 = 0) (c : F) : P3 a b c := by
  obtain ⟨u, v, huv⟩ := rep_of_quatNorm_zero h2 ha hb ⟨x, y, z, t⟩
    (by
      intro hq
      refine h0 ⟨congrArg QuaternionAlgebra.re hq, congrArg QuaternionAlgebra.imI hq,
        congrArg QuaternionAlgebra.imJ hq, congrArg QuaternionAlgebra.imK hq⟩) h
  exact P3.of_rep h2 hb huv c

lemma P3.of_I3 {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (hI : I3Vanishes F) (a b c : Fˣ) :
    P3 (a : F) (b : F) (c : F) := by
  obtain ⟨e⟩ := hI a b c
  let v : Fin 8 → F := e.symm ![1, 1, 0, 0, 0, 0, 0, 0]
  have hv0 : v ≠ 0 := by
    intro h
    have h1 : (![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → F) = 0 := by
      have := congrArg e h
      simpa [v] using this
    simpa using congrFun h1 0
  have hv : QuadraticMap.weightedSumSquares F (pfisterCoefficients (a : F) (b : F) (c : F)) v = 0 := by
    have h1 := e.symm.map_app ![1, 1, 0, 0, 0, 0, 0, 0]
    have h2 : QuadraticMap.weightedSumSquares F (![1, -1, 1, -1, 1, -1, 1, -1] : Fin 8 → F)
        ![1, 1, 0, 0, 0, 0, 0, 0] = 0 := by
      simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]
    rw [h2] at h1
    exact h1
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_eight, pfisterCoefficients,
    smul_eq_mul, Matrix.cons_val] at hv
  have ha := a.ne_zero
  have hb := b.ne_zero
  have hc := c.ne_zero
  by_cases hy : v 4 ^ 2 - a * v 5 ^ 2 - b * v 6 ^ 2 + a * b * v 7 ^ 2 = 0
  · by_cases h4 : v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0
    · obtain ⟨h4, h5, h6, h7⟩ := h4
      refine P3.of_isotropic h2 ha hb (x := v 0) (y := v 1) (z := v 2) (t := v 3) ?_ ?_ c
      · rintro ⟨h0, h1, h2, h3⟩
        apply hv0
        ext i
        fin_cases i <;> simpa
      · rw [h4, h5, h6, h7] at hv
        linear_combination hv
    · exact P3.of_isotropic h2 ha hb h4 hy c
  · have hx : P3 (a : F) (b : F) (v 0 ^ 2 - a * v 1 ^ 2 - b * v 2 ^ 2 + a * b * v 3 ^ 2) :=
      ⟨_, _, _, _, rfl⟩
    have hy' : P3 (a : F) (b : F) (v 4 ^ 2 - a * v 5 ^ 2 - b * v 6 ^ 2 + a * b * v 7 ^ 2) :=
      ⟨_, _, _, _, rfl⟩
    have h3 := hx.mul (hy'.inv hy)
    have h4 : (v 0 ^ 2 - a * v 1 ^ 2 - b * v 2 ^ 2 + a * b * v 3 ^ 2) *
        (v 4 ^ 2 - a * v 5 ^ 2 - b * v 6 ^ 2 + a * b * v 7 ^ 2)⁻¹ = (c : F) := by
      rw [← div_eq_mul_inv, div_eq_iff hy]
      linear_combination hv
    rwa [h4] at h3

lemma weighted_iso_of_map {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) {n : ℕ} (w w' : Fin n → F)
    (hw : ∀ i, w i ≠ 0) (f : (Fin n → F) →ₗ[F] (Fin n → F))
    (hval : ∀ v, QuadraticMap.weightedSumSquares F w' (f v) =
      QuadraticMap.weightedSumSquares F w v) :
    Nonempty ((QuadraticMap.weightedSumSquares F w).IsometryEquiv
      (QuadraticMap.weightedSumSquares F w')) := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    ext i
    have h1 : QuadraticMap.weightedSumSquares F w (v + Pi.single i 1) =
        QuadraticMap.weightedSumSquares F w (v - Pi.single i 1) := by
      rw [← hval, ← hval, map_add, map_sub, hv, zero_add, zero_sub, QuadraticMap.map_neg]
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply] at h1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single i] at h1
    · simp only [Pi.single_eq_same] at h1
      have h3 : 2 * (2 * (w i * v i)) = 0 := by linear_combination h1
      simpa [h2, hw i] using h3
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨{ LinearEquiv.ofInjectiveEndo f hinj with map_app' := fun v => hval v }⟩

lemma hyp_pair {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (w u p : F) :
    (((w + 1) * u + (w - 1) * p) / 2) * (((w + 1) * u + (w - 1) * p) / 2) -
      (((w - 1) * u + (w + 1) * p) / 2) * (((w - 1) * u + (w + 1) * p) / 2) =
      w * (u * u) - w * (p * p) := by
  field_simp; ring

lemma I3_of_P3 {F : Type u} [Field F] (h2 : (2 : F) ≠ 0)
    (h : ∀ a b c : Fˣ, P3 (a : F) (b : F) (c : F)) : I3Vanishes F := by
  intro a b c
  obtain ⟨x, y, z, t, hc⟩ := h a b c
  have hw : ∀ i, pfisterCoefficients (a : F) (b : F) (c : F) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [pfisterCoefficients]
  generalize hA : (a : F) = A at *
  generalize hB : (b : F) = B at *
  generalize hC : (c : F) = C at *
  let π : Fin 8 → (Fin 8 → F) →ₗ[F] F := fun i => LinearMap.proj i
  let p0 := x • π 4 + (A * y) • π 5 + (B * z) • π 6 - (A * B * t) • π 7
  let p1 := x • π 5 + y • π 4 - (B * z) • π 7 + (B * t) • π 6
  let p2 := x • π 6 + (A * y) • π 7 + z • π 4 - (A * t) • π 5
  let p3 := x • π 7 + y • π 6 - z • π 5 + t • π 4
  let α : F → ((Fin 8 → F) →ₗ[F] F) → ((Fin 8 → F) →ₗ[F] F) → ((Fin 8 → F) →ₗ[F] F) :=
    fun w u p => (2 : F)⁻¹ • ((w + 1) • u + (w - 1) • p)
  let β : F → ((Fin 8 → F) →ₗ[F] F) → ((Fin 8 → F) →ₗ[F] F) → ((Fin 8 → F) →ₗ[F] F) :=
    fun w u p => (2 : F)⁻¹ • ((w - 1) • u + (w + 1) • p)
  refine weighted_iso_of_map h2 _ _ hw (LinearMap.pi
    ![α 1 (π 0) p0, β 1 (π 0) p0, α (-A) (π 1) p1, β (-A) (π 1) p1,
      α (-B) (π 2) p2, β (-B) (π 2) p2, α (A * B) (π 3) p3, β (A * B) (π 3) p3]) ?_
  intro v
  have hαβ : ∀ (w : F) (u p : (Fin 8 → F) →ₗ[F] F),
      α w u p v * α w u p v - β w u p v * β w u p v = w * (u v * u v) - w * (p v * p v) := by
    intro w u p
    rw [← hyp_pair h2]
    simp only [α, β, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    ring
  have e0 := hαβ 1 (π 0) p0
  have e1 := hαβ (-A) (π 1) p1
  have e2 := hαβ (-B) (π 2) p2
  have e3 := hαβ (A * B) (π 3) p3
  have hp : 1 * (p0 v * p0 v) + (-A) * (p1 v * p1 v) + (-B) * (p2 v * p2 v) +
      A * B * (p3 v * p3 v) = C * (v 4 * v 4) - A * C * (v 5 * v 5) - B * C * (v 6 * v 6) +
      A * B * C * (v 7 * v 7) := by
    rw [← hc]
    simp only [p0, p1, p2, p3, π, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, smul_eq_mul]
    ring
  simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_eight, pfisterCoefficients,
    smul_eq_mul, LinearMap.pi_apply, Matrix.cons_val]
  have g0 : π 0 v = v 0 := rfl
  have g1 : π 1 v = v 1 := rfl
  have g2 : π 2 v = v 2 := rfl
  have g3 : π 3 v = v 3 := rfl
  rw [g0] at e0
  rw [g1] at e1
  rw [g2] at e2
  rw [g3] at e3
  linear_combination e0 + e1 + e2 + e3 - hp

/-- Closure principle: a relation on `Eˣ`, multiplicative in both slots, containing the Steinberg
pairs, the pairs `(x,-x)` and all pairs with one entry in `F`, holds everywhere. -/
lemma quad_symbol_gen {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ} (h : QData F E d)
    (R : Eˣ → Eˣ → Prop) (mr : ∀ x y y', R x y → R x y' → R x (y * y'))
    (ml : ∀ x x' y, R x y → R x' y → R (x * x') y)
    (st : ∀ x y : Eˣ, (x : E) + y = 1 → R x y) (ng : ∀ x, R x (-x))
    (hl : ∀ (f : Fˣ) (y : Eˣ), R (Units.map (algebraMap F E).toMonoidHom f) y)
    (hr : ∀ (x : Eˣ) (f : Fˣ), R x (Units.map (algebraMap F E).toMonoidHom f)) (x y : Eˣ) :
    R x y := by
  let ι : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hι : ∀ f : Fˣ, ((ι f : Eˣ) : E) = algebraMap F E f := fun _ => rfl
  obtain ⟨x0, x1, hx⟩ := h.gen x
  obtain ⟨y0, y1, hy⟩ := h.gen y
  by_cases hx1 : x1 = 0
  · have hx0 : x0 ≠ 0 := by
      rintro rfl; exact x.ne_zero (by rw [hx, hx1]; simp)
    have : x = ι (Units.mk0 x0 hx0) := Units.ext (by rw [hx, hx1, hι]; simp)
    rw [this]; exact hl _ _
  by_cases hy1 : y1 = 0
  · have hy0 : y0 ≠ 0 := by
      rintro rfl; exact y.ne_zero (by rw [hy, hy1]; simp)
    have : y = ι (Units.mk0 y0 hy0) := Units.ext (by rw [hy, hy1, hι]; simp)
    rw [this]; exact hr _ _
  by_cases hD : x0 * y1 - x1 * y0 = 0
  · let l : Fˣ := Units.mk0 (-(y1 / x1)) (neg_ne_zero.mpr (div_ne_zero hy1 hx1))
    have : y = -x * ι l := by
      apply Units.ext
      rw [Units.val_mul, Units.val_neg, hι, hx, hy]
      have h1 : x1 * (y1 / x1) = y1 := by field_simp
      have h0 : x0 * (y1 / x1) = y0 := by field_simp; linear_combination hD
      simp only [l, Units.val_mk0, map_neg]
      have h1' := congrArg (algebraMap F E) h1
      have h0' := congrArg (algebraMap F E) h0
      rw [map_mul] at h1' h0'
      linear_combination -h0' - h.δ * h1'
    rw [this]; exact mr _ _ _ (ng x) (hr _ _)
  · let α : Fˣ := Units.mk0 (y1 / (x0 * y1 - x1 * y0)) (div_ne_zero hy1 hD)
    let β : Fˣ := Units.mk0 (-x1 / (x0 * y1 - x1 * y0)) (div_ne_zero (neg_ne_zero.mpr hx1) hD)
    have h1 : R (ι α * x) (ι β * y) := by
      apply st
      rw [Units.val_mul, Units.val_mul, hι, hι, hx, hy]
      have e1 : (α : F) * x0 + β * y0 = 1 := by
        simp only [α, β, Units.val_mk0]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hD]; ring
      have e2 : (α : F) * x1 + β * y1 = 0 := by
        simp only [α, β, Units.val_mk0]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; left; ring
      have e1' := congrArg (algebraMap F E) e1
      have e2' := congrArg (algebraMap F E) e2
      simp only [map_add, map_mul, map_one, map_zero] at e1' e2'
      linear_combination e1' + h.δ * e2'
    have h2 : R x (ι β * y) := by
      have := ml _ _ _ (hl α⁻¹ (ι β * y)) h1
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at this
    have h3 := mr _ _ _ (hr x β⁻¹) h2
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at h3

lemma QData.two {F E : Type u} [Field F] [Field E] [Algebra F E] (h2 : (2 : F) ≠ 0) :
    (2 : E) ≠ 0 := by
  have := (map_ne_zero (algebraMap F E)).mpr h2
  rwa [map_ofNat] at this

lemma P3_base {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ} (h2 : (2 : F) ≠ 0)
    (h : QData F E d) (hI : I3Vanishes F) (a b : Fˣ) (w : E) (hw : w ≠ 0) :
    P3 (algebraMap F E a) (algebraMap F E b) w := by
  have hF : ∀ c : F, c ≠ 0 → P3 (algebraMap F E a) (algebraMap F E b) (algebraMap F E c) := by
    intro c hc
    obtain ⟨x, y, z, t, hh⟩ := P3.of_I3 h2 hI a b (Units.mk0 c hc)
    refine ⟨algebraMap F E x, algebraMap F E y, algebraMap F E z, algebraMap F E t, ?_⟩
    have := congrArg (algebraMap F E) hh
    simpa using this
  -- the case of nonzero rational part
  have key : ∀ x y : F, x ≠ 0 → y ≠ 0 →
      P3 (algebraMap F E a) (algebraMap F E b) (algebraMap F E x + algebraMap F E y * h.δ) := by
    intro x y hx hy
    have hn : x ^ 2 - d * y ^ 2 ≠ 0 := by
      intro h0
      exact h.nsq (x / y) (by field_simp; linear_combination h0)
    obtain ⟨r, s, t, u, hq⟩ := P3.of_I3 h2 hI a b (Units.mk0 _ hn)
    simp only [Units.val_mk0] at hq
    have main : ∀ e : F, e ^ 2 = 1 → 2 * x + 2 * (e * r) ≠ 0 →
        P3 (algebraMap F E a) (algebraMap F E b) (algebraMap F E x + algebraMap F E y * h.δ) := by
      intro e he hne
      have h1 : P3 (algebraMap F E a) (algebraMap F E b)
          ((algebraMap F E x + algebraMap F E y * h.δ) * algebraMap F E (2 * x + 2 * (e * r))) := by
        refine ⟨algebraMap F E x + algebraMap F E y * h.δ + algebraMap F E (e * r),
          algebraMap F E s, algebraMap F E t, algebraMap F E u, ?_⟩
        have hq' := congrArg (algebraMap F E) hq
        have he' := congrArg (algebraMap F E) he
        simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat] at hq' he' ⊢
        linear_combination hq' + algebraMap F E r ^ 2 * he' + (algebraMap F E y) ^ 2 * h.sq
      have hne' : algebraMap F E (2 * x + 2 * (e * r)) ≠ 0 := (map_ne_zero _).mpr hne
      have h3 := h1.mul ((hF _ hne).inv hne')
      rwa [mul_assoc, mul_inv_cancel₀ hne', mul_one] at h3
    by_cases h0 : 2 * x + 2 * (1 * r) = 0
    · refine main (-1) (by ring) ?_
      intro h0'
      have : 2 * (2 * x) = 0 := by linear_combination h0 + h0'
      simp [h2, hx] at this
    · exact main 1 (by ring) h0
  obtain ⟨x, y, hxy⟩ := h.gen w
  by_cases hy : y = 0
  · have : w = algebraMap F E x := by rw [hxy, hy]; simp
    rw [this]
    exact hF x (by rintro rfl; exact hw (by rw [this]; simp))
  by_cases hx : x = 0
  · have hd1 : (1 : F) - d ≠ 0 := by
      intro h0; exact h.nsq 1 (by linear_combination h0)
    have h1 := key y y hy hy
    have h3 := key (-d / (1 - d)) (1 / (1 - d))
      (div_ne_zero (neg_ne_zero.mpr d.ne_zero) hd1) (div_ne_zero one_ne_zero hd1)
    have h4 := h1.mul h3
    have h5 : (algebraMap F E y + algebraMap F E y * h.δ) *
        (algebraMap F E (-d / (1 - d)) + algebraMap F E (1 / (1 - d)) * h.δ) = w := by
      have hd1' : (1 : E) - algebraMap F E d ≠ 0 := by
        have := (map_ne_zero (algebraMap F E)).mpr hd1
        simpa using this
      rw [hxy, hx]
      simp only [map_div₀, map_neg, map_sub, map_one, map_zero]
      field_simp
      linear_combination algebraMap F E y * h.sq
    rwa [h5] at h4
  · rw [hxy]; exact key x y hx hy

theorem I3Vanishes_quad {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h2 : (2 : F) ≠ 0) (h : QData F E d) (hI : I3Vanishes F) : I3Vanishes E := by
  have h2E : (2 : E) ≠ 0 := QData.two (F := F) h2
  have mr : ∀ z x y y' : Eˣ, P3 (z : E) (x : E) (y : E) → P3 (z : E) (x : E) (y' : E) →
      P3 (z : E) (x : E) ((y * y' : Eˣ) : E) := fun z x y y' h h' => by
    rw [Units.val_mul]; exact h.mul h'
  have sw : ∀ z x y : Eˣ, P3 (z : E) (x : E) (y : E) → P3 (z : E) (y : E) (x : E) :=
    fun z x y h => h.swap23 h2E y.ne_zero
  have ml : ∀ z x x' y : Eˣ, P3 (z : E) (x : E) (y : E) → P3 (z : E) (x' : E) (y : E) →
      P3 (z : E) ((x * x' : Eˣ) : E) (y : E) := fun z x x' y h h' =>
    sw _ _ _ (mr _ _ _ _ (sw _ _ _ h) (sw _ _ _ h'))
  have st : ∀ z x y : Eˣ, (x : E) + y = 1 → P3 (z : E) (x : E) (y : E) := fun z x y h => by
    exact ((P3.of_rep h2E y.ne_zero (x := 1) (y := 1)
      (by linear_combination h) (z : E)).swap23 h2E z.ne_zero).swap12
  have ng : ∀ z x : Eˣ, P3 (z : E) (x : E) ((-x : Eˣ) : E) := fun z x => by
    refine P3.swap12 ?_
    exact ⟨0, 1, 0, 0, by rw [Units.val_neg]; ring⟩
  -- first round: one entry in `F`
  have r1 : ∀ (f : Fˣ) (x y : Eˣ), P3 (algebraMap F E f) (x : E) (y : E) := by
    intro f x y
    exact quad_symbol_gen h (fun x y => P3 (algebraMap F E f) (x : E) (y : E))
      (mr (Units.map (algebraMap F E).toMonoidHom f)) (ml (Units.map (algebraMap F E).toMonoidHom f))
      (st (Units.map (algebraMap F E).toMonoidHom f)) (ng (Units.map (algebraMap F E).toMonoidHom f))
      (fun g y => P3_base h2 h hI f g y y.ne_zero)
      (fun x g => (P3_base h2 h hI f g x x.ne_zero).swap23 h2E x.ne_zero) x y
  refine I3_of_P3 h2E fun z x y => ?_
  exact quad_symbol_gen h (fun x y => P3 (z : E) (x : E) (y : E)) (mr z) (ml z) (st z) (ng z)
    (fun g y => (r1 g z y).swap12)
    (fun x g => ((r1 g z x).swap12).swap23 h2E x.ne_zero) x y

end I3Stability
section Forms

/-- relations of the Grothendieck-Witt group -/
def GWrel (F : Type u) [Field F] : Set (FreeAbelianGroup Fˣ) :=
  {x | (∃ a b : Fˣ, x = FreeAbelianGroup.of (a*b^2) - FreeAbelianGroup.of a) ∨
    (∃ a b s : Fˣ, (s:F) = a + b ∧ x = FreeAbelianGroup.of a + FreeAbelianGroup.of b
      - FreeAbelianGroup.of s - FreeAbelianGroup.of (a*b*s))}

/-- Grothendieck-Witt group by generators and relations -/
def GW (F : Type u) [Field F] : Type u := FreeAbelianGroup Fˣ ⧸ AddSubgroup.closure (GWrel F)

noncomputable instance instGWGroup (F : Type u) [Field F] : AddCommGroup (GW F) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup Fˣ ⧸ AddSubgroup.closure (GWrel F)))

/-- the quotient map -/
noncomputable def gwmk (F : Type u) [Field F] : FreeAbelianGroup Fˣ →+ GW F :=
  QuotientAddGroup.mk' (AddSubgroup.closure (GWrel F))

/-- the class of the form `<a>` -/
noncomputable def gq {F : Type u} [Field F] (a : Fˣ) : GW F := gwmk F (FreeAbelianGroup.of a)

lemma gwmk_surj (F : Type u) [Field F] : Function.Surjective (gwmk F) :=
  QuotientAddGroup.mk'_surjective _

lemma gwmk_eq_zero {F : Type u} [Field F] (x : FreeAbelianGroup Fˣ) :
    gwmk F x = 0 ↔ x ∈ AddSubgroup.closure (GWrel F) :=
  QuotientAddGroup.eq_zero_iff (N := AddSubgroup.closure (GWrel F)) x

lemma gq_mul_sq {F : Type u} [Field F] (a b : Fˣ) : gq (a*b^2) = gq a := by
  rw [← sub_eq_zero, gq, gq, ← map_sub, gwmk_eq_zero]
  exact AddSubgroup.subset_closure (Or.inl ⟨a, b, rfl⟩)

lemma gq_rel {F : Type u} [Field F] (a b s : Fˣ) (h : (s:F) = a + b) :
    gq a + gq b = gq s + gq (a*b*s) := by
  rw [← sub_eq_zero, ← sub_sub, gq, gq, gq, gq, ← map_add, ← map_sub, ← map_sub, gwmk_eq_zero]
  exact AddSubgroup.subset_closure (Or.inr ⟨a, b, s, h, rfl⟩)

/-- universal property -/
noncomputable def GW.lift {F : Type u} [Field F] {G : Type*} [AddCommGroup G] (f : Fˣ → G)
    (h1 : ∀ a b : Fˣ, f (a*b^2) = f a)
    (h2 : ∀ a b s : Fˣ, (s:F) = a + b → f a + f b = f s + f (a*b*s)) : GW F →+ G :=
  QuotientAddGroup.lift (AddSubgroup.closure (GWrel F)) (FreeAbelianGroup.lift f) (by
    rw [AddSubgroup.closure_le]
    rintro x (⟨a, b, rfl⟩ | ⟨a, b, s, h, rfl⟩)
    · simp [h1]
    · simp [h2 a b s h])

lemma GW.lift_gq {F : Type u} [Field F] {G : Type*} [AddCommGroup G] (f : Fˣ → G)
    (h1 : ∀ a b : Fˣ, f (a*b^2) = f a)
    (h2 : ∀ a b s : Fˣ, (s:F) = a + b → f a + f b = f s + f (a*b*s)) (a : Fˣ) :
    GW.lift f h1 h2 (gq a) = f a := by
  change FreeAbelianGroup.lift f (FreeAbelianGroup.of a) = f a
  simp

lemma GW.induction {F : Type u} [Field F] {P : GW F → Prop} (h0 : P 0) (h1 : ∀ a, P (gq a))
    (hneg : ∀ a, P (gq a) → P (-gq a)) (hadd : ∀ x y, P x → P y → P (x + y)) (x : GW F) : P x := by
  obtain ⟨y, rfl⟩ := gwmk_surj F x
  induction y using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact h0
  | of a => exact h1 a
  | neg a h => rw [map_neg]; exact hneg a h
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

lemma GW.hom_ext {F : Type u} [Field F] {G : Type*} [AddCommGroup G] {f g : GW F →+ G}
    (h : ∀ a, f (gq a) = g (gq a)) : f = g := by
  ext x
  induction x using GW.induction with
  | h0 => simp
  | h1 a => exact h a
  | hneg a h => rw [map_neg, map_neg, h]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]

/-- restriction to a field extension -/
noncomputable def GW.res (F E : Type u) [Field F] [Field E] [Algebra F E] : GW F →+ GW E :=
  GW.lift (fun a => gq (Units.map (algebraMap F E).toMonoidHom a))
    (fun a b => by rw [map_mul, map_pow, gq_mul_sq])
    (fun a b s h => by
      rw [map_mul, map_mul]
      exact gq_rel _ _ _ (by
        change algebraMap F E s = algebraMap F E a + algebraMap F E b
        rw [h, map_add]))

lemma GW.res_gq {F E : Type u} [Field F] [Field E] [Algebra F E] (a : Fˣ) :
    GW.res F E (gq a) = gq (Units.map (algebraMap F E).toMonoidHom a) :=
  GW.lift_gq _ _ _ a

/-- dimension -/
noncomputable def gdim (F : Type u) [Field F] : GW F →+ ℤ :=
  GW.lift (fun _ => 1) (fun _ _ => rfl) (fun _ _ _ _ => rfl)

lemma gdim_gq {F : Type u} [Field F] (a : Fˣ) : gdim F (gq a) = 1 := GW.lift_gq _ _ _ a

lemma gq_hyp {F : Type u} [Field F] (h2 : (2:F) ≠ 0) (b : Fˣ) :
    gq b + gq (-b) = gq 1 + gq (-1) := by
  have hb := b.ne_zero
  by_cases hp : (b:F) + 1 = 0
  · have : b = -1 := by ext; push_cast; linear_combination hp
    subst this; rw [neg_neg, add_comm]
  by_cases hq : (b:F) - 1 = 0
  · have : b = 1 := by ext; push_cast; linear_combination hq
    subst this; rfl
  have hp' : ((b:F) + 1) / (2 * b) ≠ 0 := div_ne_zero hp (mul_ne_zero h2 hb)
  have hq' : ((b:F) - 1) / (2 * b) ≠ 0 := div_ne_zero hq (mul_ne_zero h2 hb)
  have e := gq_rel (b * (Units.mk0 _ hp')^2) (-b * (Units.mk0 _ hq')^2) 1 (by
    push_cast; rw [Units.val_mk0, Units.val_mk0]; field_simp; ring)
  rw [gq_mul_sq, gq_mul_sq] at e
  rw [e, ← gq_mul_sq (-1) (b * Units.mk0 _ hp' * Units.mk0 _ hq')]
  congr 2
  ext; push_cast; ring

/-- the class of a diagonal form -/
noncomputable def gs {F : Type u} [Field F] (l : List Fˣ) : GW F := (l.map gq).sum

lemma gs_nil {F : Type u} [Field F] : gs ([] : List Fˣ) = 0 := rfl

lemma gs_cons {F : Type u} [Field F] (a : Fˣ) (l : List Fˣ) : gs (a :: l) = gq a + gs l := by
  simp [gs]

lemma gs_append {F : Type u} [Field F] (l l' : List Fˣ) : gs (l ++ l') = gs l + gs l' := by
  simp [gs]

lemma gdim_gs {F : Type u} [Field F] (l : List Fˣ) : gdim F (gs l) = l.length := by
  induction l with
  | nil => simp [gs_nil]
  | cons a l ih => rw [gs_cons, map_add, gdim_gq, ih, List.length_cons]; push_cast; ring

/-- `W` has an orthogonal basis with values `l` -/
def OB {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) : List Fˣ → Submodule F V → Prop
  | [], W => W = ⊥
  | a :: l, W => ∃ v ∈ W, B v v = (a : F) ∧ OB B l (W ⊓ LinearMap.ker (B v))

lemma OB_map {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {V' : Type u} [AddCommGroup V'] [Module F V']
    (B : V →ₗ[F] V →ₗ[F] F) (B' : V' →ₗ[F] V' →ₗ[F] F) (f : V →ₗ[F] V') :
    ∀ (l : List Fˣ) (W : Submodule F V), (∀ x ∈ W, ∀ y ∈ W, B' (f x) (f y) = B x y) →
      OB B l W → OB B' l (W.map f)
  | [], W, _, h => by
    simp only [OB] at h ⊢
    rw [h, Submodule.map_bot]
  | a :: l, W, hf, ⟨v, hv, hva, h⟩ => by
    refine ⟨f v, Submodule.mem_map_of_mem hv, by rw [hf v hv v hv, hva], ?_⟩
    have := OB_map B B' f l _ (fun x hx y hy => hf x (Submodule.mem_inf.mp hx).1 y (Submodule.mem_inf.mp hy).1) h
    convert this using 1
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h2⟩
      exact ⟨x, ⟨hx, by rw [SetLike.mem_coe, LinearMap.mem_ker, ← hf v hv x hx]; exact h2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rw [SetLike.mem_coe, LinearMap.mem_ker, hf v hv x hx]; exact h2⟩

lemma OB_scale {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} {l : List Fˣ} {W : Submodule F V} {a : Fˣ} (c : Fˣ) (t : F)
    (hc : (c:F) = t^2*a) (h : OB B (a :: l) W) : OB B (c :: l) W := by
  obtain ⟨v, hv, hva, h⟩ := h
  have ht : t ≠ 0 := by
    rintro rfl
    exact c.ne_zero (by rw [hc]; ring)
  refine ⟨t • v, W.smul_mem t hv, ?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hva, hc]; ring
  · rw [map_smul, LinearMap.ker_smul _ _ ht]; exact h

lemma OB_two {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l : List Fˣ} {W : Submodule F V}
    {a b : Fˣ} (c e : Fˣ) (p q r t : F)
    (hc : (c:F) = p^2*a+q^2*b) (he : (e:F) = r^2*a+t^2*b) (h0 : p*r*a+q*t*b = 0)
    (hd : p*t-q*r ≠ 0) (h : OB B (a :: b :: l) W) : OB B (c :: e :: l) W := by
  obtain ⟨v, hv, hva, w, ⟨hw, hvw⟩, hwb, h⟩ := h
  have hvw : B v w = 0 := hvw
  have hwv : B w v = 0 := by rw [hB]; exact hvw
  refine ⟨p • v + q • w, W.add_mem (W.smul_mem _ hv) (W.smul_mem _ hw), ?_,
    r • v + t • w, ⟨W.add_mem (W.smul_mem _ hv) (W.smul_mem _ hw), ?_⟩, ?_, ?_⟩
  · simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hva, hwb, hvw, hwv, hc]; ring
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hva, hwb, hvw, hwv]; linear_combination h0
  · simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hva, hwb, hvw, hwv, he]; ring
  · convert h using 1
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, map_smul, map_add, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨⟨hx, h1⟩, h3⟩
      refine ⟨⟨hx, ?_⟩, ?_⟩
      · refine (mul_eq_zero.mp ?_).resolve_left hd
        linear_combination t * h1 - q * h3
      · refine (mul_eq_zero.mp ?_).resolve_left hd
        linear_combination p * h3 - r * h1
    · rintro ⟨⟨hx, h1⟩, h3⟩
      rw [h1, h3]; simp [hx]

lemma OB_swap {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l : List Fˣ} {W : Submodule F V}
    {a b : Fˣ} (h : OB B (a :: b :: l) W) : OB B (b :: a :: l) W :=
  OB_two hB b a 0 1 1 0 (by ring) (by ring) (by ring) (by norm_num) h

lemma OB_add {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l : List Fˣ} {W : Submodule F V}
    {a b : Fˣ} (s : Fˣ) (hs : (s:F) = a + b) (h : OB B (a :: b :: l) W) :
    OB B (s :: (a*b*s) :: l) W :=
  OB_two hB _ _ 1 1 b (-a) (by rw [hs]; ring) (by push_cast; rw [hs]; ring) (by ring)
    (by
      have := s.ne_zero
      intro h; apply this; rw [hs]; linear_combination -h) h

lemma OB_add' {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l : List Fˣ} {W : Submodule F V}
    {a b : Fˣ} (s : Fˣ) (hs : (s:F) = a + b) (h : OB B (s :: (a*b*s) :: l) W) :
    OB B (a :: b :: l) W := by
  have h0 := s.ne_zero
  have hs' : (a:F) + b ≠ 0 := by rw [← hs]; exact h0
  refine OB_two hB _ _ (a/s) (1/s) (b/s) (-1/s) ?_ ?_ ?_ ?_ h
  · push_cast; rw [hs]; field_simp
  · push_cast; rw [hs]; field_simp; ring
  · push_cast; rw [hs]; field_simp; ring
  · rw [hs]
    have : (a:F)/(a+b) * (-1/(a+b)) - 1/(a+b)*(b/(a+b)) = -1/(a+b) := by field_simp; ring
    rw [this]; exact div_ne_zero (by norm_num) hs'

lemma OB_perm {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l l' : List Fˣ} (hl : l.Perm l') :
    ∀ {W : Submodule F V}, OB B l W → OB B l' W := by
  induction hl with
  | nil => exact fun h => h
  | cons a _ ih => rintro W ⟨v, hv, hva, h⟩; exact ⟨v, hv, hva, ih h⟩
  | swap a b l => intro W h; exact OB_swap hB h
  | trans _ _ ih1 ih2 => intro W h; exact ih2 (ih1 h)

lemma OB_refl {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l : List Fˣ} {W : Submodule F V}
    {v u : V} (hv : v ∈ W) (hu : u ∈ W) (hvu : B u u = B v v) (hz : B (u - v) (u - v) ≠ 0)
    (h : OB B l (W ⊓ LinearMap.ker (B v))) : OB B l (W ⊓ LinearMap.ker (B u)) := by
  obtain ⟨z, rfl⟩ : ∃ z, v = u - z := ⟨u - v, by abel⟩
  have e0 : u - (u - z) = z := by abel
  rw [e0] at hz
  have hzW : z ∈ W := by rw [← e0]; exact W.sub_mem hu hv
  have e1 : B z z = 2 * B u z := by
    simp only [map_sub, LinearMap.sub_apply] at hvu
    linear_combination -hvu - hB u z
  let σ : V →ₗ[F] V := LinearMap.id - ((2 / B z z) • (B z)).smulRight z
  have hσ : ∀ x, σ x = x - (2 / B z z * B z x) • z := fun x => by simp [σ]
  have hσW : ∀ x ∈ W, σ x ∈ W := fun x hx => by
    rw [hσ]; exact W.sub_mem hx (W.smul_mem _ hzW)
  have hBσ : ∀ w x, B w (σ x) = B w x - 2 / B z z * B z x * B w z := fun w x => by
    rw [hσ, map_sub, map_smul, smul_eq_mul]
  have hzσ : ∀ x, B z (σ x) = - B z x := fun x => by
    rw [hBσ]; field_simp; ring
  have huσ : ∀ x, B u (σ x) = B u x - B z x := fun x => by
    rw [hBσ]
    have : 2 / B z z * B z x * B u z = B z x := by
      rw [show 2 / B z z * B z x * B u z = (2 * B u z) / B z z * B z x by ring, ← e1,
        div_self hz, one_mul]
    rw [this]
  have hσσ : ∀ x, σ (σ x) = x := fun x => by
    rw [hσ (σ x), hzσ, hσ x]; module
  have hiso : ∀ x y, B (σ x) (σ y) = B x y := fun x y => by
    rw [hσ x, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hzσ, hBσ, smul_eq_mul,
      hB x z]
    ring
  have := OB_map B B σ l _ (fun x _ y _ => hiso x y) h
  convert this using 1
  ext y
  constructor
  · rintro ⟨hy, h1⟩
    have h1 : B u y = 0 := h1
    refine ⟨σ y, ⟨hσW y hy, ?_⟩, hσσ y⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, LinearMap.sub_apply, huσ, hzσ, h1]; ring
  · rintro ⟨x, ⟨hx, h1⟩, rfl⟩
    refine ⟨hσW x hx, ?_⟩
    have h1 : B (u - z) x = 0 := h1
    rw [SetLike.mem_coe, LinearMap.mem_ker, huσ, ← h1, map_sub, LinearMap.sub_apply]

lemma OB_cancel {F : Type u} [Field F] (h2 : (2:F) ≠ 0) {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l : List Fˣ} {W : Submodule F V}
    {a : Fˣ} (h : OB B (a :: l) W) {u : V} (hu : u ∈ W) (hua : B u u = a) :
    OB B l (W ⊓ LinearMap.ker (B u)) := by
  obtain ⟨v, hv, hva, h⟩ := h
  by_cases h1 : B (u - v) (u - v) = 0
  · refine OB_refl hB (v := -v) (W.neg_mem hv) hu (by simp [hua, hva]) ?_ ?_
    · intro h3
      simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hua, hva] at h1 h3
      have : (2:F) * (2 * a) = 0 := by linear_combination h1 + h3
      simp [h2] at this
    · have : LinearMap.ker (B (-v)) = LinearMap.ker (B v) := by
        ext x; simp
      rw [this]; exact h
  · exact OB_refl hB hv hu (by rw [hua, hva]) h1 h

/-- representation lemma -/
lemma OB_rep {F : Type u} [Field F] (h2 : (2:F) ≠ 0) {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) :
    ∀ (l : List Fˣ) (W : Submodule F V) (u : V) (c : Fˣ), OB B l W → u ∈ W → B u u = c →
      ∃ l', gs l = gq c + gs l' ∧ l.length = l'.length + 1 ∧ OB B l' (W ⊓ LinearMap.ker (B u))
  | [], W, u, c, h, hu, hc => by
    simp only [OB] at h
    rw [h, Submodule.mem_bot] at hu
    rw [hu] at hc
    exact absurd (by simpa using hc.symm) c.ne_zero
  | a :: M, W, u, c, h, hu, hc => by
    suffices H : ∃ l', gs (a :: M) = gq c + gs l' ∧ (a :: M).length = l'.length + 1 ∧
        OB B (c :: l') W by
      obtain ⟨l', h1, h3, h4⟩ := H
      exact ⟨l', h1, h3, OB_cancel h2 hB h4 hu hc⟩
    obtain ⟨v, hv, hva, h⟩ := id h
    have ha := a.ne_zero
    obtain ⟨α, hα⟩ : ∃ α, α = B v u / a := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = u - α • v := ⟨_, rfl⟩
    have hmW : m ∈ W ⊓ LinearMap.ker (B v) := by
      refine ⟨hm ▸ W.sub_mem hu (W.smul_mem _ hv), ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hm, map_sub, map_smul, hva, hα, smul_eq_mul]
      field_simp; ring
    have hvm : B v m = 0 := hmW.2
    have hum : u = α • v + m := by rw [hm]; abel
    have hcm : (c:F) = α^2 * a + B m m := by
      rw [← hc, hum]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hva,
        hvm, hB m v]
      ring
    by_cases hQ : B m m = 0
    · rw [hQ, add_zero] at hcm
      have hα0 : α ≠ 0 := by
        rintro rfl
        exact c.ne_zero (by rw [hcm]; ring)
      refine ⟨M, ?_, rfl, OB_scale c α hcm ⟨v, hv, hva, h⟩⟩
      rw [gs_cons, ← gq_mul_sq a (Units.mk0 α hα0)]
      congr 2
      ext; push_cast; rw [hcm, Units.val_mk0]; ring
    · obtain ⟨M', h3, h4, h5⟩ := OB_rep h2 hB M _ m (Units.mk0 _ hQ) h hmW rfl
      have h6 : OB B (a :: Units.mk0 _ hQ :: M') W := ⟨v, hv, hva, m, hmW, rfl, h5⟩
      by_cases hα0 : α = 0
      · have : c = Units.mk0 _ hQ := by ext; rw [hcm, hα0, Units.val_mk0]; ring
        rw [← this] at h3 h6
        refine ⟨a :: M', ?_, by rw [List.length_cons, h4, List.length_cons], OB_swap hB h6⟩
        rw [gs_cons, gs_cons, h3]; abel
      · have h7 := OB_scale (a * (Units.mk0 α hα0)^2) α
          (by push_cast; rw [Units.val_mk0]; ring) h6
        have hcs : (c:F) = ((a * (Units.mk0 α hα0)^2 : Fˣ) : F) + (Units.mk0 _ hQ : Fˣ) := by
          push_cast; rw [Units.val_mk0, Units.val_mk0, hcm]; ring
        refine ⟨_, ?_, ?_, OB_add hB c hcs h7⟩
        · rw [gs_cons, gs_cons, h3, ← gq_mul_sq a (Units.mk0 α hα0), ← add_assoc, ← add_assoc,
            gq_rel _ _ c hcs]
        · rw [List.length_cons, h4, List.length_cons]

/-- chain theorem -/
lemma OB_gs {F : Type u} [Field F] (h2 : (2:F) ≠ 0) {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) :
    ∀ (l l' : List Fˣ) (W : Submodule F V), OB B l W → OB B l' W → gs l = gs l'
  | [], [], _, _, _ => rfl
  | [], b :: l', W, h, ⟨v, hv, hvb, _⟩ => by
    simp only [OB] at h
    rw [h, Submodule.mem_bot] at hv
    rw [hv] at hvb
    exact absurd (by simpa using hvb.symm) b.ne_zero
  | a :: M, l', W, ⟨v, hv, hva, h⟩, h' => by
    obtain ⟨l'', h3, _, h5⟩ := OB_rep h2 hB l' W v a h' hv hva
    rw [gs_cons, h3, OB_gs h2 hB M l'' _ h h5]

/-- any space with an orthogonal basis of type `l` has one of type `l'` -/
def Eqv {F : Type u} [Field F] (l l' : List Fˣ) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module F V] (B : V →ₗ[F] V →ₗ[F] F),
    (∀ x y, B x y = B y x) → ∀ W : Submodule F V, OB B l W → OB B l' W

lemma Eqv.trans {F : Type u} [Field F] {l l' l'' : List Fˣ} (h : Eqv l l') (h' : Eqv l' l'') :
    Eqv l l'' := fun V _ _ B hB W hW => h' V B hB W (h V B hB W hW)

lemma Eqv.perm {F : Type u} [Field F] {l l' : List Fˣ} (h : l.Perm l') : Eqv l l' :=
  fun _ _ _ _ hB _ hW => OB_perm hB h hW

lemma Eqv.append_left {F : Type u} [Field F] {l l' : List Fˣ} (h : Eqv l l') :
    ∀ r : List Fˣ, Eqv (r ++ l) (r ++ l')
  | [] => h
  | a :: r => fun V _ _ B hB W ⟨v, hv, hva, hW⟩ =>
    ⟨v, hv, hva, Eqv.append_left h r V B hB _ hW⟩

lemma Eqv.append {F : Type u} [Field F] {l l' r r' : List Fˣ} (h : Eqv l l') (h' : Eqv r r') :
    Eqv (l ++ r) (l' ++ r') :=
  (h'.append_left l).trans ((Eqv.perm List.perm_append_comm).trans
    ((h.append_left r').trans (Eqv.perm List.perm_append_comm)))

lemma Eqv.cancel_cons {F : Type u} [Field F] (h2 : (2:F) ≠ 0) {a : Fˣ} {l l' : List Fˣ}
    (h : Eqv (a :: l) (a :: l')) : Eqv l l' := by
  intro V _ _ B hB W hW
  let B' : (V × F) →ₗ[F] (V × F) →ₗ[F] F :=
    LinearMap.mk₂ F (fun x y => B x.1 y.1 + a * (x.2 * y.2))
      (fun x y z => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
      (fun c x y => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun x y z => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
      (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)
  have hB'a : ∀ x y, B' x y = B x.1 y.1 + a * (x.2 * y.2) := fun x y => rfl
  have hB' : ∀ x y, B' x y = B' y x := fun x y => by rw [hB'a, hB'a, hB]; ring
  have hk : W.prod ⊤ ⊓ LinearMap.ker (B' (0, 1)) = W.map (LinearMap.inl F V F) := by
    ext ⟨x, t⟩
    simp only [Submodule.mem_inf, Submodule.mem_prod, LinearMap.mem_ker, hB'a, Submodule.mem_map,
      LinearMap.inl_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, -⟩, ht⟩
      have : t = 0 := by simpa using ht
      exact ⟨x, hx, rfl, this.symm⟩
    · rintro ⟨y, hy, rfl, rfl⟩
      simp [hy]
  have hv : ((0:V), (1:F)) ∈ W.prod (⊤ : Submodule F F) := ⟨W.zero_mem, trivial⟩
  have hva : B' (0, 1) (0, 1) = a := by simp [hB'a]
  have h3 : OB B' (a :: l) (W.prod ⊤) := by
    refine ⟨(0, 1), hv, hva, ?_⟩
    rw [hk]
    exact OB_map B B' _ l W (fun x _ y _ => by simp [hB'a]) hW
  have h4 := OB_cancel h2 hB' (h _ B' hB' _ h3) hv hva
  rw [hk] at h4
  have h5 := OB_map B' B (LinearMap.fst F V F) l' _ (by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
    simp [hB'a]) h4
  rw [← Submodule.map_comp] at h5
  simpa using h5

lemma Eqv.cancel_append {F : Type u} [Field F] (h2 : (2:F) ≠ 0) {l l' : List Fˣ} :
    ∀ r : List Fˣ, Eqv (r ++ l) (r ++ l') → Eqv l l'
  | [], h => h
  | _ :: r, h => Eqv.cancel_append h2 r (Eqv.cancel_cons h2 h)

/-- formal sum -/
def fs {F : Type u} [Field F] (l : List Fˣ) : FreeAbelianGroup Fˣ :=
  (l.map FreeAbelianGroup.of).sum

lemma fs_append {F : Type u} [Field F] (l l' : List Fˣ) : fs (l ++ l') = fs l + fs l' := by
  simp [fs]

lemma gwmk_fs {F : Type u} [Field F] (l : List Fˣ) : gwmk F (fs l) = gs l := by
  rw [fs, gs, map_list_sum, List.map_map]; rfl

lemma fs_perm {F : Type u} [Field F] {l l' : List Fˣ} (h : fs l = fs l') : l.Perm l' := by
  classical
  rw [List.perm_iff_count]
  intro u
  have key : ∀ l : List Fˣ,
      FreeAbelianGroup.lift (fun v => if v = u then (1:ℤ) else 0) (fs l) = (List.count u l : ℤ) := by
    intro l
    induction l with
    | nil => simp [fs]
    | cons a l ih =>
      have : fs (a :: l) = FreeAbelianGroup.of a + fs l := by simp [fs]
      rw [this, map_add, ih, List.count_cons, FreeAbelianGroup.lift_apply_of]
      by_cases hau : a = u <;> simp [hau]; ring
  have := congrArg (FreeAbelianGroup.lift (fun v => if v = u then (1:ℤ) else 0)) h
  rw [key, key] at this
  exact_mod_cast this

lemma closure_eqv {F : Type u} [Field F] {x : FreeAbelianGroup Fˣ}
    (hx : x ∈ AddSubgroup.closure (GWrel F)) :
    ∃ p q : List Fˣ, x + fs q = fs p ∧ Eqv p q ∧ Eqv q p := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, b, rfl⟩ | ⟨a, b, s, hs, rfl⟩
    · refine ⟨[a*b^2], [a], by simp [fs], fun V _ _ B hB W h => ?_, fun V _ _ B hB W h => ?_⟩
      · exact OB_scale a (b:F)⁻¹ (by push_cast; field_simp) h
      · exact OB_scale (a*b^2) (b:F) (by push_cast; ring) h
    · exact ⟨[a, b], [s, a*b*s], by simp [fs], fun V _ _ B hB W h => OB_add hB s hs h,
        fun V _ _ B hB W h => OB_add' hB s hs h⟩
  | zero => exact ⟨[], [], by simp, fun V _ _ B hB W h => h, fun V _ _ B hB W h => h⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨p, q, e, h3, h4⟩ := h1
    obtain ⟨p', q', e', h3', h4'⟩ := h2
    refine ⟨p ++ p', q ++ q', ?_, h3.append h3', h4.append h4'⟩
    rw [fs_append, fs_append, ← e, ← e']; abel
  | neg x _ h1 =>
    obtain ⟨p, q, e, h3, h4⟩ := h1
    exact ⟨q, p, by rw [← e]; abel, h4, h3⟩

theorem gs_eqv {F : Type u} [Field F] (h2 : (2:F) ≠ 0) {l l' : List Fˣ} (h : gs l = gs l') :
    Eqv l l' := by
  rw [← gwmk_fs, ← gwmk_fs, ← sub_eq_zero, ← map_sub, gwmk_eq_zero] at h
  obtain ⟨p, q, e, h3, _⟩ := closure_eqv h
  have h5 : (l ++ q).Perm (p ++ l') := by
    apply fs_perm
    rw [fs_append, fs_append, ← e]; abel
  refine Eqv.cancel_append h2 q ?_
  exact (Eqv.perm (List.perm_append_comm.trans h5)).trans
    (h3.append (fun V _ _ B hB W h => h))

/-- standard diagonal form -/
noncomputable def stdB {F : Type u} [Field F] {m : ℕ} (a : Fin m → Fˣ) :
    (Fin m → F) →ₗ[F] (Fin m → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => ∑ i, (a i : F) * (x i * y i))
    (fun x y z => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun x y z => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

lemma stdB_apply {F : Type u} [Field F] {m : ℕ} (a : Fin m → Fˣ) (x y : Fin m → F) :
    stdB a x y = ∑ i, (a i : F) * (x i * y i) := rfl

lemma stdB_symm {F : Type u} [Field F] {m : ℕ} (a : Fin m → Fˣ) (x y : Fin m → F) :
    stdB a x y = stdB a y x := by
  rw [stdB_apply, stdB_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma OB_std {F : Type u} [Field F] : ∀ {m : ℕ} (a : Fin m → Fˣ), OB (stdB a) (List.ofFn a) ⊤
  | 0, a => by
    simp only [List.ofFn_zero, OB]
    exact Subsingleton.elim _ _
  | m + 1, a => by
    rw [List.ofFn_succ]
    let f : (Fin m → F) →ₗ[F] (Fin (m+1) → F) :=
      { toFun := fun x => Fin.cons 0 x
        map_add' := fun x y => by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := fun c x => by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    have hf : ∀ x, f x = Fin.cons 0 x := fun x => rfl
    refine ⟨Fin.cons 1 0, trivial, ?_, ?_⟩
    · rw [stdB_apply, Fin.sum_univ_succ]; simp
    · have := OB_map (stdB fun i => a i.succ) (stdB a) f _ ⊤ (fun x _ y _ => by
        rw [hf, hf, stdB_apply, stdB_apply, Fin.sum_univ_succ]; simp) (OB_std fun i => a i.succ)
      convert this using 1
      ext x
      have hx : stdB a (Fin.cons 1 0) x = a 0 * x 0 := by
        rw [stdB_apply, Fin.sum_univ_succ]; simp
      simp only [Submodule.mem_inf, Submodule.mem_top, true_and, LinearMap.mem_ker, hx,
        Submodule.mem_map, hf]
      constructor
      · intro h0
        have h0 : x 0 = 0 := by simpa using h0
        exact ⟨Fin.tail x, by rw [← h0]; exact Fin.cons_self_tail x⟩
      · rintro ⟨y, rfl⟩
        simp

lemma list_ofFn {α : Type*} (l : List α) : ∃ (m : ℕ) (a : Fin m → α), l = List.ofFn a :=
  ⟨_, l.get, (List.ofFn_get l).symm⟩

lemma OB_iso {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l : List Fˣ} {W : Submodule F V}
    (h : OB B (1 :: -1 :: l) W) : ∃ u ∈ W, u ≠ 0 ∧ B u u = 0 := by
  obtain ⟨v, hv, hva, w, ⟨hw, hvw⟩, hwb, _⟩ := h
  have hvw : B v w = 0 := hvw
  refine ⟨v + w, W.add_mem hv hw, ?_, ?_⟩
  · intro h0
    have : B v (v + w) = 0 := by rw [h0, map_zero]
    rw [map_add, hva, hvw] at this
    simp at this
  · simp only [map_add, LinearMap.add_apply, hva, hvw, hwb, hB w v]
    push_cast; ring

lemma OB_nondeg {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) :
    ∀ (l : List Fˣ) (W : Submodule F V), OB B l W → ∀ u ∈ W, (∀ x ∈ W, B u x = 0) → u = 0
  | [], W, h, u, hu, _ => by
    simp only [OB] at h
    rwa [h, Submodule.mem_bot] at hu
  | a :: l, W, ⟨v, hv, _, h⟩, u, hu, hx =>
    OB_nondeg hB l _ h u ⟨hu, by rw [SetLike.mem_coe, LinearMap.mem_ker, hB]; exact hx v hv⟩
      (fun x hxW => hx x (Submodule.mem_inf.mp hxW).1)

lemma OB_split_two {F : Type u} [Field F] (h2 : (2:F) ≠ 0) {V : Type u} [AddCommGroup V]
    [Module F V] {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l : List Fˣ}
    {W : Submodule F V} (h : OB B l W) {v u : V} (hv : v ∈ W) (hu : u ∈ W) (hvu : B v u = 0)
    (c e : Fˣ) (hc : B v v = c) (he : B u u = e) :
    ∃ l', gs l = gq c + gq e + gs l' ∧ l.length = l'.length + 2 := by
  obtain ⟨l1, h3, h4, h5⟩ := OB_rep h2 hB l W v c h hv hc
  obtain ⟨l2, h6, h7, _⟩ := OB_rep h2 hB l1 _ u e h5 ⟨hu, hvu⟩ he
  exact ⟨l2, by rw [h3, h6, add_assoc], by rw [h4, h7]⟩

lemma OB_split_hyp {F : Type u} [Field F] (h2 : (2:F) ≠ 0) {V : Type u} [AddCommGroup V]
    [Module F V] {B : V →ₗ[F] V →ₗ[F] F} (hB : ∀ x y, B x y = B y x) {l : List Fˣ}
    {W : Submodule F V} (h : OB B l W) {u : V} (hu : u ∈ W) (hu0 : u ≠ 0) (huu : B u u = 0) :
    ∃ l', gs l = gq 1 + gq (-1) + gs l' ∧ l.length = l'.length + 2 := by
  obtain ⟨x, hx, hux⟩ : ∃ x ∈ W, B u x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu0 (OB_nondeg hB l W h u hu hcon)
  obtain ⟨y, hy⟩ : ∃ y, y = x + ((1 - B x x) / (2 * B u x)) • u := ⟨_, rfl⟩
  have hyW : y ∈ W := hy ▸ W.add_mem hx (W.smul_mem _ hu)
  have hyu : B y u = B u x := by
    rw [hy]; simp [huu, hB x u]
  have huy : B u y = B u x := by rw [hB, hyu]
  have hyy : B y y = 1 := by
    rw [hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, huu,
      hB x u]
    field_simp; ring
  refine OB_split_two h2 hB h hyW (u := y - (1 / B u x) • u)
    (W.sub_mem hyW (W.smul_mem _ hu)) ?_ 1 (-1) (by rw [hyy]; simp) ?_
  · rw [map_sub, map_smul, hyy, hyu, smul_eq_mul]; field_simp; ring
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, huu,
      hyy, hyu, huy]
    push_cast; field_simp; ring

/-- hyperbolic form -/
def hl (F : Type u) [Field F] : ℕ → List Fˣ
  | 0 => []
  | n + 1 => 1 :: -1 :: hl F n

lemma gs_hl {F : Type u} [Field F] (n : ℕ) : gs (hl F n) = n • (gq (1:Fˣ) + gq (-1)) := by
  induction n with
  | zero => simp [hl, gs_nil]
  | succ n ih => rw [hl, gs_cons, gs_cons, ih, succ_nsmul]; abel

lemma Eqv.nil {F : Type u} [Field F] {l : List Fˣ} (h : Eqv l []) : l = [] := by
  obtain ⟨m, a, rfl⟩ := list_ofFn l
  have h1 := OB_std a
  have h3 := h _ _ (stdB_symm a) _ h1
  simp only [OB] at h3
  generalize List.ofFn a = l at h1
  cases l with
  | nil => rfl
  | cons b l =>
    obtain ⟨v, hv, hvb, _⟩ := h1
    rw [h3, Submodule.mem_bot] at hv
    rw [hv] at hvb
    exact absurd (by simpa using hvb.symm) b.ne_zero

lemma gw_form {F : Type u} [Field F] (h2 : (2:F) ≠ 0) (φ : GW F) :
    ∃ (l : List Fˣ) (n : ℕ), φ = gs l - n • (gq (1:Fˣ) + gq (-1)) := by
  induction φ using GW.induction with
  | h0 => exact ⟨[], 0, by simp [gs_nil]⟩
  | h1 a => exact ⟨[a], 0, by simp [gs]⟩
  | hneg a _ => exact ⟨[-a], 1, by rw [← gq_hyp h2 a]; simp [gs]⟩
  | hadd x y hx hy =>
    obtain ⟨l, n, rfl⟩ := hx
    obtain ⟨l', n', rfl⟩ := hy
    exact ⟨l ++ l', n + n', by rw [gs_append, add_nsmul]; abel⟩

theorem gq_sum_eq_of_isometry {F : Type u} [Field F] (h2 : (2:F) ≠ 0) {m : ℕ} (a b : Fin m → Fˣ)
    (e : (QuadraticMap.weightedSumSquares F (fun i => (a i : F))).IsometryEquiv
      (QuadraticMap.weightedSumSquares F (fun i => (b i : F)))) :
    ∑ i, gq (a i) = ∑ i, gq (b i) := by
  have ha : ∀ x, stdB a x x = QuadraticMap.weightedSumSquares F (fun i => (a i : F)) x := fun x => by
    rw [stdB_apply, QuadraticMap.weightedSumSquares_apply]; rfl
  have hb : ∀ x, stdB b x x = QuadraticMap.weightedSumSquares F (fun i => (b i : F)) x := fun x => by
    rw [stdB_apply, QuadraticMap.weightedSumSquares_apply]; rfl
  have hQ : ∀ x, stdB b (e.toLinearEquiv x) (e.toLinearEquiv x) = stdB a x x := fun x => by
    rw [ha, hb]; exact e.map_app x
  have h1 := OB_map (stdB a) (stdB b) e.toLinearEquiv.toLinearMap _ ⊤ (fun x _ y _ => by
    have h3 := hQ (x + y)
    simp only [map_add, LinearMap.add_apply, hQ] at h3
    rw [stdB_symm a y x, stdB_symm b (e.toLinearEquiv y)] at h3
    refine mul_left_cancel₀ h2 ?_
    simp only [LinearEquiv.coe_coe]
    linear_combination h3) (OB_std a)
  rw [Submodule.map_top, LinearEquiv.range] at h1
  have := OB_gs h2 (stdB_symm b) _ _ _ h1 (OB_std b)
  simpa [gs, List.sum_ofFn, List.map_ofFn] using this

lemma QData.indep {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ} (h : QData F E d)
    {x y : F} (e : algebraMap F E x + algebraMap F E y * h.δ = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hy
    have h1 : algebraMap F E (x^2) = algebraMap F E (y^2 * d) := by
      rw [map_mul, map_pow, map_pow, ← h.sq]
      linear_combination (algebraMap F E x - algebraMap F E y * h.δ) * e
    have h3 := (algebraMap F E).injective h1
    exact h.nsq (x/y) (by rw [div_pow, h3]; field_simp)
  subst hy
  refine ⟨?_, rfl⟩
  rw [map_zero, zero_mul, add_zero] at e
  exact (map_eq_zero _).mp e

lemma two_ne_ext {F : Type u} (E : Type u) [Field F] [Field E] [Algebra F E] (h2 : (2:F) ≠ 0) :
    (2:E) ≠ 0 := by
  have := (map_ne_zero (algebraMap F E)).mpr h2
  rwa [map_ofNat] at this

lemma res_gs {F E : Type u} [Field F] [Field E] [Algebra F E] (l : List Fˣ) :
    GW.res F E (gs l) = gs (l.map (Units.map (algebraMap F E).toMonoidHom)) := by
  induction l with
  | nil => simp [gs_nil]
  | cons a l ih => rw [gs_cons, map_add, ih, GW.res_gq, List.map_cons, gs_cons]

lemma um_neg {F E : Type u} [Field F] [Field E] [Algebra F E] (a : Fˣ) :
    Units.map (algebraMap F E).toMonoidHom (-a) = -Units.map (algebraMap F E).toMonoidHom a := by
  ext
  change algebraMap F E ((-a : Fˣ) : F) = -(algebraMap F E a)
  rw [Units.val_neg, map_neg]

lemma res_H (F E : Type u) [Field F] [Field E] [Algebra F E] :
    GW.res F E (gq 1 + gq (-1)) = gq 1 + gq (-1) := by
  rw [map_add, GW.res_gq, GW.res_gq, um_neg, map_one]

lemma gs_res_ker_aux {F E : Type u} [Field F] [Field E] [Algebra F E] (h2 : (2:F) ≠ 0) {d : Fˣ}
    (h : QData F E d) : ∀ (n : ℕ) (l : List Fˣ), GW.res F E (gs l) = n • (gq 1 + gq (-1)) →
      gs l - n • (gq 1 + gq (-1)) ∈ AddSubgroup.closure {x | ∃ c : Fˣ, x = gq c - gq (d*c)}
  | 0, l, hl0 => by
    have h2E := two_ne_ext E h2
    rw [res_gs, zero_nsmul, ← gs_nil] at hl0
    have := (gs_eqv h2E hl0).nil
    rw [List.map_eq_nil_iff] at this
    rw [this, gs_nil, zero_nsmul, sub_zero]
    exact AddSubgroup.zero_mem _
  | n + 1, l, hln => by
    have h2E := two_ne_ext E h2
    obtain ⟨m, a, rfl⟩ := list_ofFn l
    have hln' := hln
    rw [res_gs, ← gs_hl, List.map_ofFn] at hln
    obtain ⟨w, -, hw0, hww⟩ := OB_iso (stdB_symm _) (gs_eqv h2E hln _ _ (stdB_symm _) _ (OB_std _))
    choose x y hxy using fun i => h.gen (w i)
    have key : algebraMap F E (stdB a x x + d * stdB a y y)
        + algebraMap F E (2 * stdB a x y) * h.δ = 0 := by
      rw [← hww]
      simp only [stdB_apply, map_add, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hxy i]
      change _ = algebraMap F E (a i) * _
      rw [map_ofNat]
      linear_combination -(algebraMap F E (a i) * algebraMap F E (y i)^2) * h.sq
    obtain ⟨k1, k2⟩ := h.indep key
    have hxy0 : stdB a x y = 0 := (mul_eq_zero.mp k2).resolve_left h2
    by_cases hy : stdB a y y = 0
    · have hx : stdB a x x = 0 := by rw [hy] at k1; simpa using k1
      obtain ⟨u, hu0, huu⟩ : ∃ u, u ≠ 0 ∧ stdB a u u = 0 := by
        by_cases hx0 : x = 0
        · refine ⟨y, ?_, hy⟩
          rintro rfl
          apply hw0
          ext i
          rw [hxy i, hx0]; simp
        · exact ⟨x, hx0, hx⟩
      obtain ⟨l', h3, -⟩ := OB_split_hyp h2 (stdB_symm a) (OB_std a) trivial hu0 huu
      rw [h3, succ_nsmul]
      rw [h3, map_add, res_H, succ_nsmul, add_comm] at hln'
      have := gs_res_ker_aux h2 h n l' (add_right_cancel hln')
      convert this using 1
      abel
    · obtain ⟨l', h3, -⟩ := OB_split_two h2 (stdB_symm a) (OB_std a) (v := y) (u := x) trivial
        trivial (by rw [stdB_symm]; exact hxy0) (Units.mk0 _ hy) (-(d * Units.mk0 _ hy)) rfl
        (by push_cast; rw [Units.val_mk0]; linear_combination k1)
      generalize Units.mk0 _ hy = c at h3
      have hδ : h.δ ≠ 0 := by
        intro h0
        have := h.sq
        rw [h0] at this
        exact d.ne_zero ((map_eq_zero (algebraMap F E)).mp (by rw [← this]; ring))
      have h4 : GW.res F E (gq c + gq (-(d * c))) = gq 1 + gq (-1) := by
        rw [map_add, GW.res_gq, GW.res_gq, um_neg,
          ← gq_hyp h2E (Units.map (algebraMap F E).toMonoidHom c),
          ← gq_mul_sq (-(Units.map (algebraMap F E).toMonoidHom c)) (Units.mk0 _ hδ)]
        congr 2
        ext
        change -(algebraMap F E (d * c)) = -(algebraMap F E c) * h.δ^2
        rw [h.sq, map_mul]; ring
      rw [h3, map_add, h4, succ_nsmul, add_comm] at hln'
      have := gs_res_ker_aux h2 h n l' (add_right_cancel hln')
      have h5 : gs (List.ofFn a) - (n+1) • (gq 1 + gq (-1))
          = (gq c - gq (d*c)) + (gs l' - n • (gq 1 + gq (-1))) := by
        rw [h3, succ_nsmul]
        nth_rewrite 2 [← gq_hyp h2 (d*c)]
        abel
      rw [h5]
      exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨c, rfl⟩) this

theorem GW_res_ker {F E : Type u} [Field F] [Field E] [Algebra F E] (h2 : (2:F) ≠ 0) {d : Fˣ}
    (h : QData F E d) (φ : GW F) (hφ : GW.res F E φ = 0) :
    φ ∈ AddSubgroup.closure {x | ∃ c : Fˣ, x = gq c - gq (d*c)} := by
  obtain ⟨l, n, rfl⟩ := gw_form h2 φ
  rw [map_sub, map_nsmul, res_H, sub_eq_zero] at hφ
  exact gs_res_ker_aux h2 h n l hφ

/-- coordinates -/
noncomputable def QData.re {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) (e : E) : F := (h.gen e).choose

/-- coordinates -/
noncomputable def QData.im {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) (e : E) : F := (h.gen e).choose_spec.choose

lemma QData.spec {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) (e : E) : e = algebraMap F E (h.re e) + algebraMap F E (h.im e) * h.δ :=
  (h.gen e).choose_spec.choose_spec

lemma QData.uniq {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) {e : E} {x y : F} (he : e = algebraMap F E x + algebraMap F E y * h.δ) :
    h.re e = x ∧ h.im e = y := by
  have h1 := h.spec e
  have : algebraMap F E (h.re e - x) + algebraMap F E (h.im e - y) * h.δ = 0 := by
    rw [map_sub, map_sub]; linear_combination he - h1
  obtain ⟨h3, h4⟩ := h.indep this
  exact ⟨sub_eq_zero.mp h3, sub_eq_zero.mp h4⟩

/-- the functional `x + y δ ↦ y` -/
noncomputable def QData.s {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) : E →ₗ[F] F where
  toFun := h.im
  map_add' x y := (h.uniq (x := h.re x + h.re y) (by
    rw [map_add, map_add]; linear_combination h.spec x + h.spec y)).2
  map_smul' c x := (h.uniq (x := c * h.re x) (by
    rw [Algebra.smul_def, RingHom.id_apply, smul_eq_mul, map_mul, map_mul]
    linear_combination algebraMap F E c * h.spec x)).2

lemma QData.s_eq {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) {e : E} (x y : F) (he : e = algebraMap F E x + algebraMap F E y * h.δ) :
    h.s e = y := (h.uniq he).2

lemma QData.norm_ne {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) (w : Eˣ) : h.re w ^ 2 - d * h.im w ^ 2 ≠ 0 := by
  intro h0
  have hy : h.im w = 0 := by
    by_contra hy
    refine h.nsq (h.re w / h.im w) ?_
    rw [div_pow]; field_simp; linear_combination h0
  have hx : h.re w = 0 := by
    rw [hy] at h0
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linear_combination h0)
  exact w.ne_zero (by rw [h.spec w, hx, hy]; simp)

open Classical in
/-- transfer of a one-dimensional form -/
noncomputable def QData.trl {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) (w : Eˣ) : List Fˣ :=
  if h0 : h.im w = 0 then [1, -1]
  else [Units.mk0 _ h0, -(Units.mk0 _ h0 * Units.mk0 _ (h.norm_ne w))]

/-- transfer of a bilinear form -/
noncomputable def QData.trB {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) {V : Type u} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (B : V →ₗ[E] V →ₗ[E] E) : V →ₗ[F] V →ₗ[F] F :=
  LinearMap.mk₂ F (fun x y => h.s (B x y))
    (fun x y z => by simp only [map_add, LinearMap.add_apply])
    (fun c x y => by
      rw [← algebraMap_smul E c x, map_smul, LinearMap.smul_apply, smul_eq_mul, ← Algebra.smul_def,
        map_smul])
    (fun x y z => by simp only [map_add])
    (fun c x y => by
      rw [← algebraMap_smul E c y, map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul])

lemma QData.trB_apply {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) {V : Type u} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (B : V →ₗ[E] V →ₗ[E] E) (x y : V) : h.trB B x y = h.s (B x y) := rfl

lemma QData.OB_tr_aux {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) {V : Type u} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (B : V →ₗ[E] V →ₗ[E] E) (W : Submodule E V) (v : V) (hv : v ∈ W) (z1 z2 : E) (c1 c2 : Fˣ)
    (l : List Fˣ) (h1 : h.s (z1 * (z1 * B v v)) = c1) (h2 : h.s (z2 * (z2 * B v v)) = c2)
    (h3 : h.s (z1 * (z2 * B v v)) = 0)
    (h4 : ∀ e, h.s (z1 * e) = 0 → h.s (z2 * e) = 0 → e = 0)
    (hl : OB (h.trB B) l ((W ⊓ LinearMap.ker (B v)).restrictScalars F)) :
    OB (h.trB B) (c1 :: c2 :: l) (W.restrictScalars F) := by
  refine ⟨z1 • v, W.smul_mem _ hv, ?_, z2 • v, ⟨W.smul_mem _ hv, ?_⟩, ?_, ?_⟩
  · rw [h.trB_apply]; simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using h1
  · rw [SetLike.mem_coe, LinearMap.mem_ker, h.trB_apply]
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm] using h3
  · rw [h.trB_apply]; simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using h2
  · convert hl using 1
    ext x
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, LinearMap.mem_ker, h.trB_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨⟨hx, h5⟩, h6⟩
      exact ⟨hx, h4 _ h5 h6⟩
    · rintro ⟨hx, h5⟩
      simp [hx, h5]

lemma QData.OB_tr {F E : Type u} [Field F] [Field E] [Algebra F E] (h2 : (2:F) ≠ 0) {d : Fˣ}
    (h : QData F E d) {V : Type u} [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (B : V →ₗ[E] V →ₗ[E] E) : ∀ (l : List Eˣ) (W : Submodule E V), OB B l W →
      OB (h.trB B) (l.flatMap h.trl) (W.restrictScalars F)
  | [], W, hW => by
    simp only [OB] at hW
    simp only [List.flatMap_nil, OB, hW, Submodule.restrictScalars_bot]
  | w :: l, W, ⟨v, hv, hvw, hW⟩ => by
    have ih := QData.OB_tr h2 h B l _ hW
    have hw := h.spec w
    rw [List.flatMap_cons, QData.trl]
    split_ifs with h0
    · rw [h0, map_zero, zero_mul, add_zero] at hw
      have hx : h.re w ≠ 0 := by
        intro hx
        exact w.ne_zero (by rw [hw, hx, map_zero])
      generalize h.re w = x at hw hx
      obtain ⟨k, hk⟩ : ∃ k, k = 1 / (2 * x) := ⟨_, rfl⟩
      have hk1 : 2 * x * k = 1 := by rw [hk]; field_simp
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk1
      have hkE : 2 * algebraMap F E x * algebraMap F E k = 1 := by
        rw [← map_one (algebraMap F E), ← hk1, map_mul, map_mul, map_ofNat]
      refine h.OB_tr_aux B W v hv (1 + algebraMap F E k * h.δ) (1 - algebraMap F E k * h.δ) 1 (-1) _
        ?_ ?_ ?_ ?_ ih
      · refine h.s_eq (x + x * k^2 * d) _ ?_
        rw [hvw, hw, Units.val_one]; simp only [map_add, map_mul, map_pow, map_one]
        linear_combination (algebraMap F E x * algebraMap F E k ^ 2) * h.sq + h.δ * hkE
      · refine h.s_eq (x + x * k^2 * d) _ ?_
        rw [hvw, hw, Units.val_neg, Units.val_one]; simp only [map_add, map_mul, map_pow, map_one, map_neg]
        linear_combination (algebraMap F E x * algebraMap F E k ^ 2) * h.sq - h.δ * hkE
      · refine h.s_eq (x - x * k^2 * d) _ ?_
        rw [hvw, hw]; simp only [map_sub, map_mul, map_pow, map_zero]
        linear_combination -(algebraMap F E x * algebraMap F E k ^ 2) * h.sq
      · intro e h5 h6
        have he := h.spec e
        rw [h.s_eq (h.re e + k * h.im e * d) (h.im e + k * h.re e) (by
          simp only [map_add, map_mul]
          linear_combination (1 + algebraMap F E k * h.δ) * he
            + (algebraMap F E k * algebraMap F E (h.im e)) * h.sq)] at h5
        rw [h.s_eq (h.re e - k * h.im e * d) (h.im e - k * h.re e) (by
          simp only [map_sub, map_mul]
          linear_combination (1 - algebraMap F E k * h.δ) * he
            - (algebraMap F E k * algebraMap F E (h.im e)) * h.sq)] at h6
        have h7 : h.im e = 0 := (mul_eq_zero.mp (show 2 * h.im e = 0 by
          linear_combination h5 + h6)).resolve_left h2
        have h8 : h.re e = 0 := (mul_eq_zero.mp (show k * h.re e = 0 by
          linear_combination h5 - h7)).resolve_left hk0
        rw [he, h7, h8]; simp
    · have hn := h.norm_ne w
      refine h.OB_tr_aux B W v hv 1 (algebraMap F E (h.re w) - algebraMap F E (h.im w) * h.δ)
        _ _ _ ?_ ?_ ?_ ?_ ih
      · rw [one_mul, one_mul, hvw]; rfl
      · refine h.s_eq ((h.re w ^ 2 - d * h.im w ^ 2) * h.re w) _ ?_
        rw [hvw, Units.val_neg, Units.val_mul, Units.val_mk0, Units.val_mk0]
        simp only [map_sub, map_mul, map_pow, map_neg]
        generalize algebraMap F E (h.re w) = x at *
        generalize algebraMap F E (h.im w) = y at *
        linear_combination (x - y * h.δ)^2 * hw - y^2 * (x - y * h.δ) * h.sq
      · refine h.s_eq (h.re w ^ 2 - d * h.im w ^ 2) _ ?_
        rw [hvw]
        simp only [map_sub, map_mul, map_pow, map_zero]
        generalize algebraMap F E (h.re w) = x at *
        generalize algebraMap F E (h.im w) = y at *
        linear_combination (x - y * h.δ) * hw - y^2 * h.sq
      · intro e h5 h6
        have he := h.spec e
        rw [one_mul] at h5
        have h5 : h.im e = 0 := h5
        rw [h5, map_zero, zero_mul, add_zero] at he
        rw [h.s_eq (h.re w * h.re e) (-(h.im w * h.re e)) (by
          simp only [map_mul, map_neg]
          linear_combination (algebraMap F E (h.re w) - algebraMap F E (h.im w) * h.δ) * he)] at h6
        have h8 := (mul_eq_zero.mp (neg_eq_zero.mp h6)).resolve_left h0
        rw [he, h8, map_zero]

lemma QData.gs_tr {F E : Type u} [Field F] [Field E] [Algebra F E] (h2 : (2:F) ≠ 0) {d : Fˣ}
    (h : QData F E d) {l l' : List Eˣ} (hl : gs l = gs l') :
    gs (l.flatMap h.trl) = gs (l'.flatMap h.trl) := by
  have h2E := two_ne_ext E h2
  obtain ⟨m, a, rfl⟩ := list_ofFn l
  have h1 := OB_std a
  have h3 := gs_eqv h2E hl _ _ (stdB_symm a) _ h1
  refine OB_gs h2 (B := h.trB (stdB a)) (fun x y => ?_) _ _ _ (h.OB_tr h2 _ _ _ h1)
    (h.OB_tr h2 _ _ _ h3)
  rw [h.trB_apply, h.trB_apply, stdB_symm]

lemma QData.trl_alg {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) (a : Fˣ) :
    h.trl (Units.map (algebraMap F E).toMonoidHom a) = [1, -1] := by
  have : h.im ((Units.map (algebraMap F E).toMonoidHom a : Eˣ) : E) = 0 :=
    (h.uniq (x := a) (y := 0) (by
      change algebraMap F E a = _
      rw [map_zero, zero_mul, add_zero])).2
  rw [QData.trl, dif_pos this]

lemma QData.trl_ne {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) (w : Eˣ) (x : F) (y n : Fˣ)
    (hw : (w:E) = algebraMap F E x + algebraMap F E y * h.δ) (hn : (n:F) = x^2 - d*y^2) :
    h.trl w = [y, -(y*n)] := by
  obtain ⟨h1, h3⟩ := h.uniq hw
  have h0 : h.im w ≠ 0 := by rw [h3]; exact y.ne_zero
  have e1 : Units.mk0 _ h0 = y := by ext; exact h3
  have e2 : Units.mk0 _ (h.norm_ne w) = n := by ext; rw [Units.val_mk0, h1, h3, hn]
  rw [QData.trl, dif_neg h0, e1, e2]

lemma QData.gs_tr_ker {F E : Type u} [Field F] [Field E] [Algebra F E] (h2 : (2:F) ≠ 0) {d : Fˣ}
    (h : QData F E d) (tr : GW E →+ GW F) (htr : ∀ l, tr (gs l) = gs (l.flatMap h.trl))
    (htr1 : ∀ a : Fˣ, tr (gq (Units.map (algebraMap F E).toMonoidHom a)) = gq 1 + gq (-1)) :
    ∀ (m : ℕ) (l : List Eˣ), l.length = m → tr (gs l) = m • (gq 1 + gq (-1)) →
      ∃ ψ, GW.res F E ψ = gs l := by
  have h2E := two_ne_ext E h2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro l hlm hl0
  rcases m with _ | k
  · rw [List.length_eq_zero_iff] at hlm
    exact ⟨0, by rw [hlm, map_zero, gs_nil]⟩
  obtain ⟨r, a, rfl⟩ := list_ofFn l
  have hl1 := hl0
  rw [htr, ← gs_hl] at hl0
  have hsym : ∀ x y, h.trB (stdB a) x y = h.trB (stdB a) y x := fun x y => by
    rw [h.trB_apply, h.trB_apply, stdB_symm]
  obtain ⟨v, -, hv0, hvv⟩ :=
    OB_iso hsym (gs_eqv h2 hl0 _ _ hsym _ (h.OB_tr h2 _ _ _ (OB_std a)))
  have hvv : h.im (stdB a v v) = 0 := hvv
  have hc := h.spec (stdB a v v)
  rw [hvv, map_zero, zero_mul, add_zero] at hc
  by_cases hc0 : h.re (stdB a v v) = 0
  · rw [hc0, map_zero] at hc
    obtain ⟨l', h3, h4⟩ := OB_split_hyp h2E (stdB_symm a) (OB_std a) trivial hv0 hc
    have h5 : k + 1 = l'.length + 2 := by rw [← hlm, h4]
    have h6 : tr (gq 1 + gq (-1)) = 2 • (gq 1 + gq (-1)) := by
      rw [← res_H F E, map_add, map_add, GW.res_gq, GW.res_gq, htr1, htr1, two_nsmul]
    rw [h3, map_add, h6, h5, add_comm _ 2, add_nsmul] at hl1
    obtain ⟨ψ, hψ⟩ := ih l'.length (by omega) l' rfl (add_left_cancel hl1)
    exact ⟨gq 1 + gq (-1) + ψ, by rw [map_add, res_H, hψ, h3]⟩
  · obtain ⟨l', h3, h4, -⟩ := OB_rep h2E (stdB_symm a) _ _ v
      (Units.map (algebraMap F E).toMonoidHom (Units.mk0 _ hc0)) (OB_std a) trivial hc
    have h5 : k + 1 = l'.length + 1 := by rw [← hlm, h4]
    rw [h3, map_add, htr1, h5, add_comm _ 1, add_nsmul, one_nsmul] at hl1
    obtain ⟨ψ, hψ⟩ := ih l'.length (by omega) l' rfl (add_left_cancel hl1)
    exact ⟨gq (Units.mk0 _ hc0) + ψ, by rw [map_add, GW.res_gq, hψ, h3]⟩

theorem GW_transfer {F E : Type u} [Field F] [Field E] [Algebra F E] (h2 : (2:F) ≠ 0) {d : Fˣ}
    (h : QData F E d) : ∃ tr : GW E →+ GW F,
      (∀ a : Fˣ, tr (gq (Units.map (algebraMap F E).toMonoidHom a)) = gq 1 + gq (-1)) ∧
      (∀ (w : Eˣ) (x : F) (y n : Fˣ), (w:E) = algebraMap F E x + algebraMap F E y * h.δ →
        (n:F) = x^2 - d*y^2 → tr (gq w) = gq y + gq (-(y*n))) ∧
      (∀ Φ, tr Φ = 0 → ∃ ψ, GW.res F E ψ = Φ) := by
  let tr : GW E →+ GW F := GW.lift (fun w => gs (h.trl w))
    (fun a b => by
      have := h.gs_tr h2 (l := [a*b^2]) (l' := [a]) (by simp only [gs_cons, gq_mul_sq])
      simpa using this)
    (fun a b s hs => by
      have := h.gs_tr h2 (l := [a, b]) (l' := [s, a*b*s]) (by
        simp only [gs_cons, gs_nil, add_zero]; exact gq_rel a b s hs)
      simpa [gs_append] using this)
  have ht : ∀ w, tr (gq w) = gs (h.trl w) := fun w => GW.lift_gq _ _ _ w
  have htr : ∀ l, tr (gs l) = gs (l.flatMap h.trl) := by
    intro l
    induction l with
    | nil => simp [gs_nil]
    | cons a l ih => rw [gs_cons, map_add, ih, ht, List.flatMap_cons, gs_append]
  have htr1 : ∀ a : Fˣ, tr (gq (Units.map (algebraMap F E).toMonoidHom a)) = gq 1 + gq (-1) := by
    intro a
    rw [ht, h.trl_alg, gs_cons, gs_cons, gs_nil, add_zero]
  refine ⟨tr, htr1, ?_, ?_⟩
  · intro w x y n hw hn
    rw [ht, h.trl_ne w x y n hw hn, gs_cons, gs_cons, gs_nil, add_zero]
  · intro Φ hΦ
    obtain ⟨l, n, rfl⟩ := gw_form (two_ne_ext E h2) Φ
    have h6 : tr (gq 1 + gq (-1)) = 2 • (gq 1 + gq (-1)) := by
      rw [← res_H F E, map_add, map_add, GW.res_gq, GW.res_gq, htr1, htr1, two_nsmul]
    rw [map_sub, map_nsmul, h6, sub_eq_zero] at hΦ
    have hlen : l.length = n * 2 := by
      have hd : ∀ l : List Eˣ, gdim F (tr (gs l)) = 2 * l.length := by
        intro l
        induction l with
        | nil => simp [gs_nil]
        | cons a l ih =>
          have : gdim F (tr (gq a)) = 2 := by
            rw [ht, gdim_gs, QData.trl]; split_ifs <;> simp
          rw [gs_cons, map_add, map_add, ih, this, List.length_cons]; push_cast; ring
      have h7 := hd l
      rw [hΦ, map_nsmul, map_nsmul, map_add, gdim_gq, gdim_gq] at h7
      simp only [nsmul_eq_mul] at h7
      push_cast at h7
      omega
    rw [← mul_nsmul'] at hΦ
    obtain ⟨ψ, hψ⟩ := h.gs_tr_ker h2 tr htr htr1 _ l hlen hΦ
    exact ⟨ψ - n • (gq 1 + gq (-1)), by rw [map_sub, map_nsmul, res_H, hψ]⟩

end Forms

section MainA

/-- the two-fold form `1 - a - b + ab` -/
noncomputable def pf {F : Type u} [Field F] (a b : Fˣ) : GW F := gq 1 - gq a - gq b + gq (a * b)

structure SW (F : Type u) [Field F] where
  a : Fˣ
  b : QB F

instance (F : Type u) [Field F] : Add (SW F) := ⟨fun x y => ⟨x.a * y.a, x.b + y.b + qs x.a y.a⟩⟩
instance (F : Type u) [Field F] : Zero (SW F) := ⟨⟨1, 0⟩⟩
instance (F : Type u) [Field F] : Neg (SW F) := ⟨fun x => ⟨x.a⁻¹, x.b + qs x.a x.a⟩⟩

lemma SW.add_def {F : Type u} [Field F] (x y : SW F) :
    x + y = ⟨x.a * y.a, x.b + y.b + qs x.a y.a⟩ := rfl
lemma SW.zero_def {F : Type u} [Field F] : (0 : SW F) = ⟨1, 0⟩ := rfl
lemma SW.neg_def {F : Type u} [Field F] (x : SW F) : -x = ⟨x.a⁻¹, x.b + qs x.a x.a⟩ := rfl

lemma qs_one_left {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a : Fˣ) : qs 1 a = 0 := by
  rw [qs_comm h2]; simpa using qs_sq_right h2 a 1

lemma qs_one_right {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a : Fˣ) : qs a 1 = 0 := by
  simpa using qs_sq_right h2 a 1

instance (F : Type u) [Field F] [h2 : NeZero (2 : F)] : AddCommGroup (SW F) where
  add_assoc x y z := by
    simp only [SW.add_def, qs_mul_left h2.out, qs_mul_right h2.out, mul_assoc]
    congr 1; abel
  zero_add x := by simp [SW.add_def, SW.zero_def, qs_one_left h2.out]
  add_zero x := by simp [SW.add_def, SW.zero_def, qs_one_right h2.out]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by
    simp only [SW.add_def, SW.zero_def, SW.neg_def, inv_mul_cancel]
    congr 1
    have h1 : qs x.a⁻¹ x.a + qs x.a x.a = 0 := by
      rw [← qs_mul_left h2.out, inv_mul_cancel, qs_one_left h2.out]
    calc x.b + qs x.a x.a + x.b + qs x.a⁻¹ x.a
        = (x.b + x.b) + (qs x.a⁻¹ x.a + qs x.a x.a) := by abel
      _ = 0 := by rw [h1, QB.add_self h2.out, add_zero]
  add_comm x y := by
    simp only [SW.add_def]
    rw [mul_comm, add_comm x.b, qs_comm h2.out]

/-- square classes are killed -/
def SWK (F : Type u) [Field F] [h2 : NeZero (2 : F)] : AddSubgroup (SW F) where
  carrier := {x | ∃ s : Fˣ, x = ⟨s ^ 2, 0⟩}
  zero_mem' := ⟨1, by rw [SW.zero_def, one_pow]⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s * t, by simp [SW.add_def, mul_pow, qs_sq_right h2.out]⟩
  neg_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s⁻¹, by simp [SW.neg_def, qs_sq_right h2.out]⟩

lemma SWmk_eq {F : Type u} [Field F] [h2 : NeZero (2 : F)] {x y : SW F}
    (h : (QuotientAddGroup.mk x : SW F ⧸ SWK F) = QuotientAddGroup.mk y) :
    ∃ r : Fˣ, y.a = x.a * r ^ 2 ∧ y.b = x.b := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.eq.mp h
  have h1 : y = x + ⟨r ^ 2, 0⟩ := by rw [← hr]; abel
  refine ⟨r, ?_, ?_⟩
  · rw [h1]; rfl
  · rw [h1, SW.add_def]; simp [qs_sq_right h2.out]

/-- discriminant and Clifford-type invariant -/
noncomputable def wF (F : Type u) [Field F] [h2 : NeZero (2 : F)] : GW F →+ SW F ⧸ SWK F :=
  GW.lift (fun a => QuotientAddGroup.mk ⟨a, 0⟩)
    (fun a b => by
      apply QuotientAddGroup.eq.mpr
      refine ⟨b⁻¹, ?_⟩
      rw [neg_add_eq_iff_eq_add, SW.add_def]
      simp only [qs_sq_right h2.out, add_zero]
      rw [inv_pow, mul_inv_cancel_right])
    (fun a b s hs => by
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
      apply QuotientAddGroup.eq.mpr
      refine ⟨s, ?_⟩
      rw [neg_add_eq_iff_eq_add, SW.add_def, SW.add_def, SW.add_def]
      simp only [add_zero, zero_add, qs_sq_right h2.out]
      rw [← qs_steinberg h2.out a b s hs]
      congr 1
      rw [pow_two]; ac_rfl)

lemma wF_gq {F : Type u} [Field F] [NeZero (2 : F)] (a : Fˣ) :
    wF F (gq a) = QuotientAddGroup.mk ⟨a, 0⟩ := GW.lift_gq _ _ _ a

lemma wF_pf {F : Type u} [Field F] [h2 : NeZero (2 : F)] (a b : Fˣ) :
    wF F (pf a b) = QuotientAddGroup.mk ⟨1, qs a b⟩ := by
  have h : wF F (pf a b) + wF F (gq a) + wF F (gq b) =
      QuotientAddGroup.mk ⟨1, qs a b⟩ + wF F (gq a) + wF F (gq b) := by
    rw [← map_add, ← map_add]
    have : pf a b + gq a + gq b = gq 1 + gq (a * b) := by unfold pf; abel
    rw [this, map_add]
    simp only [wF_gq, ← QuotientAddGroup.mk_add, SW.add_def]
    congr 2
    · simp
    · simp only [one_mul, qs_one_left h2.out, add_zero]
      exact (QB.add_self h2.out _).symm
  exact add_right_cancel (add_right_cancel h)

lemma wF_sum {F : Type u} [Field F] [h2 : NeZero (2 : F)] (L : List (Fˣ × Fˣ)) :
    wF F (L.map fun p => pf p.1 p.2).sum = QuotientAddGroup.mk ⟨1, QB.mk L⟩ := by
  induction L with
  | nil => rw [List.map_nil, List.sum_nil, map_zero]; rfl
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, wF_pf, ← QuotientAddGroup.mk_add, SW.add_def]
    simp only [mul_one, qs_one_left h2.out, add_zero]
    rfl

/-- restriction of Brauer classes -/
def QB.res (F E : Type u) [Field F] [Field E] [Algebra F E] : QB F →+ QB E where
  toFun := Quotient.map
    (fun L : List (Fˣ × Fˣ) => L.map fun p : Fˣ × Fˣ =>
      (Units.map (algebraMap F E).toMonoidHom p.1, Units.map (algebraMap F E).toMonoidHom p.2))
    (fun L L' h => (BrauerEq.of_algEquiv (baseChangeQuatProdEquiv F E L)).symm.trans
      ((BrauerEq.baseChange (E := E) h).trans
        (BrauerEq.of_algEquiv (baseChangeQuatProdEquiv F E L'))))
  map_zero' := rfl
  map_add' := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg QB.mk (List.map_append (l₁ := a) (l₂ := b))

lemma QB.res_mk {F E : Type u} [Field F] [Field E] [Algebra F E] (L : List (Fˣ × Fˣ)) :
    QB.res F E (QB.mk L) = QB.mk (L.map fun p => (Units.map (algebraMap F E).toMonoidHom p.1,
      Units.map (algebraMap F E).toMonoidHom p.2)) := rfl

lemma QB.res_qs {F E : Type u} [Field F] [Field E] [Algebra F E] (a b : Fˣ) :
    QB.res F E (qs a b) = qs (Units.map (algebraMap F E).toMonoidHom a)
      (Units.map (algebraMap F E).toMonoidHom b) := rfl

/-- restriction on `SW` -/
def SW.res (F E : Type u) [Field F] [Field E] [Algebra F E] [NeZero (2 : F)] [NeZero (2 : E)] :
    SW F →+ SW E where
  toFun x := ⟨Units.map (algebraMap F E).toMonoidHom x.a, QB.res F E x.b⟩
  map_zero' := by simp [SW.zero_def]
  map_add' x y := by simp only [SW.add_def, map_mul, map_add, QB.res_qs]

lemma wF_res {F E : Type u} [Field F] [Field E] [Algebra F E] [NeZero (2 : F)] [NeZero (2 : E)]
    (ψ : GW F) : ∃ s : SW F, wF F ψ = QuotientAddGroup.mk s ∧
      wF E (GW.res F E ψ) = QuotientAddGroup.mk (SW.res F E s) := by
  let r : SW F ⧸ SWK F →+ SW E ⧸ SWK E := QuotientAddGroup.map _ _ (SW.res F E) (by
    rintro _ ⟨s, rfl⟩
    exact ⟨Units.map (algebraMap F E).toMonoidHom s, by simp [SW.res]⟩)
  have h : (wF E).comp (GW.res F E) = r.comp (wF F) := GW.hom_ext fun a => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, GW.res_gq, wF_gq, wF_gq]
    change _ = (QuotientAddGroup.mk (SW.res F E ⟨a, 0⟩) : SW E ⧸ SWK E)
    simp [SW.res]
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (wF F ψ)
  refine ⟨s, hs.symm, ?_⟩
  have h1 := DFunLike.congr_fun h ψ
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← hs] at h1
  exact h1

lemma key_w {F E : Type u} [Field F] [Field E] [Algebra F E] (h2 : (2 : F) ≠ 0)
    (M : List (Eˣ × Eˣ)) (ψ : GW F)
    (h : GW.res F E ψ = (M.map fun p => pf p.1 p.2).sum) : ∃ β : QB F, QB.res F E β = QB.mk M := by
  have : NeZero (2 : F) := ⟨h2⟩
  have : NeZero (2 : E) := ⟨QData.two (F := F) h2⟩
  obtain ⟨s, _, hs⟩ := wF_res (E := E) ψ
  rw [h, wF_sum] at hs
  obtain ⟨r, _, hr⟩ := SWmk_eq hs
  exact ⟨s.b, hr⟩

lemma gq_pf3 {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (hI : I3Vanishes F) (a b c : Fˣ) :
    pf a b + pf a c = pf a (b * c) := by
  let u : Fin 8 → Fˣ := ![1, -a, -b, a * b, -c, a * c, b * c, -(a * b * c)]
  let v : Fin 8 → Fˣ := ![1, -1, 1, -1, 1, -1, 1, -1]
  have hu : (fun i => (u i : F)) = pfisterCoefficients (a : F) (b : F) (c : F) := by
    ext i; fin_cases i <;> simp [u, pfisterCoefficients]
  have hv : (fun i => (v i : F)) = ![1, -1, 1, -1, 1, -1, 1, -1] := by
    ext i; fin_cases i <;> simp [v]
  obtain ⟨e⟩ := hI a b c
  rw [← hu, ← hv] at e
  have h1 := gq_sum_eq_of_isometry h2 u v e
  simp only [Fin.sum_univ_eight, u, v, Matrix.cons_val] at h1
  have ha := gq_hyp h2 a
  have hb := gq_hyp h2 b
  have hc := gq_hyp h2 c
  have hd := gq_hyp h2 (a * b * c)
  unfold pf
  rw [← mul_assoc]
  have ha' : gq (-a) = gq 1 + gq (-1) - gq a := by rw [← ha]; abel
  have hb' : gq (-b) = gq 1 + gq (-1) - gq b := by rw [← hb]; abel
  have hc' : gq (-c) = gq 1 + gq (-1) - gq c := by rw [← hc]; abel
  have hd' : gq (-(a * b * c)) = gq 1 + gq (-1) - gq (a * b * c) := by rw [← hd]; abel
  rw [ha', hb', hc', hd', ← sub_eq_zero] at h1
  rw [← sub_eq_zero, ← h1]
  abel

lemma pf_zero {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (a b : Fˣ) (h : qs a b = 0) :
    pf a b = 0 := by
  obtain ⟨x, y, hxy⟩ := (qs_eq_zero_iff h2 a b).mp h
  have ha := gq_hyp h2 a
  unfold pf
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by rintro rfl; exact b.ne_zero (by rw [hxy, hy]; simp)
    have hb : b = 1 * Units.mk0 x hx ^ 2 := Units.ext (by rw [hxy, hy]; simp)
    have hab : a * b = a * Units.mk0 x hx ^ 2 := by rw [hb, one_mul]
    rw [hab, gq_mul_sq, hb, gq_mul_sq]; abel
  by_cases hx : x = 0
  · have hb : b = -a * Units.mk0 y hy ^ 2 := Units.ext (by rw [hxy, hx]; simp)
    have hab : a * b = -1 * (a * Units.mk0 y hy) ^ 2 := by
      apply Units.ext; rw [hb]; push_cast; ring
    rw [hab, gq_mul_sq, hb, gq_mul_sq, ← sub_eq_zero.mpr ha.symm]; abel
  · have h1 := gq_rel (1 * Units.mk0 x hx ^ 2) (-a * Units.mk0 y hy ^ 2) b (by
      rw [hxy]; push_cast; simp only [Units.val_mk0]; ring)
    have h3 : 1 * Units.mk0 x hx ^ 2 * (-a * Units.mk0 y hy ^ 2) * b =
        -(a * b) * (Units.mk0 x hx * Units.mk0 y hy) ^ 2 := by
      apply Units.ext; push_cast; ring
    rw [h3, gq_mul_sq, gq_mul_sq, gq_mul_sq] at h1
    have hab := gq_hyp h2 (a * b)
    have ha' : gq (-a) = gq 1 + gq (-1) - gq a := by rw [← ha]; abel
    have hb' : gq (-(a * b)) = gq 1 + gq (-1) - gq (a * b) := by rw [← hab]; abel
    rw [ha', hb', ← sub_eq_zero] at h1
    rw [← h1]; abel

lemma pf_self {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (hI : I3Vanishes F) (a b : Fˣ) :
    pf a b + pf a b = 0 := by
  rw [gq_pf3 h2 hI, ← pow_two]; exact pf_zero h2 _ _ (qs_sq_right h2 _ _)

end MainA

section SepSplit

lemma split_over_sepClosed {S A : Type u} [Field S] [IsSepClosed S] [Ring A] [Algebra S A]
    [Algebra.IsCentral S A] [IsSimpleRing A] [FiniteDimensional S A] {n : ℕ}
    (hn : Module.finrank S A = n * n) : Nonempty (A ≃ₐ[S] Matrix (Fin n) (Fin n) S) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite S A
  obtain ⟨r, hr, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite S A
  have hr0 : 0 < r := Nat.pos_of_ne_zero hr.ne
  have : NeZero r := ⟨hr0.ne'⟩
  have hcM : Algebra.IsCentral S (Matrix (Fin r) (Fin r) D) := Algebra.IsCentral.of_algEquiv S A _ e
  have hcD : Algebra.IsCentral S D := by
    constructor
    intro x hx
    have h1 : Matrix.scalar (Fin r) x ∈ Subalgebra.center S (Matrix (Fin r) (Fin r) D) := by
      rw [Subalgebra.mem_center_iff]
      intro M
      ext i j
      simp only [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact (Subalgebra.mem_center_iff.mp hx) (M i j)
    obtain ⟨s, hs⟩ := (Algebra.IsCentral.mem_center_iff S).mp h1
    have h2 := congrFun (congrFun hs ⟨0, hr0⟩) ⟨0, hr0⟩
    simp [Matrix.algebraMap_matrix_apply] at h2
    exact ⟨s, h2.symm⟩
  have hbot : (⊥ : Subalgebra S D) = ⊤ := by
    by_contra hne
    obtain ⟨x, hx, hsep⟩ := JacobsonNoether.exists_separable_and_not_isCentral' hne
    apply hx
    have hint : IsIntegral S x := Algebra.IsIntegral.isIntegral x
    have h1 := IsSepClosed.degree_eq_one_of_irreducible S (minpoly.irreducible hint) hsep
    obtain ⟨s, hs⟩ := minpoly.mem_range_of_degree_eq_one S x h1
    exact Algebra.mem_bot.mpr ⟨s, hs⟩
  let eS : S ≃ₐ[S] D := (Algebra.botEquiv S D).symm.trans
    ((Subalgebra.equivOfEq _ _ hbot).trans Subalgebra.topEquiv)
  have e2 := e.trans eS.symm.mapMatrix
  have hf := e2.toLinearEquiv.finrank_eq
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, hn] at hf
  have : r = n := by nlinarith
  subst this
  exact ⟨e2⟩

theorem exists_galois_splitting {F A : Type u} [Field F] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] {n : ℕ} (hn0 : 0 < n)
    (hn : Module.finrank F A = n * n) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K) (_ : IsGalois F K),
      Nonempty ((K ⊗[F] A) ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  classical
  let S := SeparableClosure F
  have : Algebra.IsCentral S (S ⊗[F] A) := isCentral_baseChange
  have : IsSimpleRing (S ⊗[F] A) := isSimpleRing_tensorProduct
  obtain ⟨e⟩ := split_over_sepClosed (S := S) (A := S ⊗[F] A) (n := n)
    (by rw [Module.finrank_baseChange, hn])
  let φ : A →ₐ[F] Matrix (Fin n) (Fin n) S :=
    (e.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight
  let b := Module.finBasis F A
  let T : Set S := Set.range fun p : Fin (Module.finrank F A) × Fin n × Fin n => φ (b p.1) p.2.1 p.2.2
  have hT : Finite T := Set.finite_range _
  let K := FiniteGaloisIntermediateField.adjoin F T
  have hTK : ∀ t ∈ T, t ∈ (K : IntermediateField F S) := fun t ht =>
    FiniteGaloisIntermediateField.subset_adjoin F T ht
  have : FiniteDimensional F K := K.finiteDimensional
  have : IsGalois F K := K.isGalois
  let ι : Matrix (Fin n) (Fin n) K →ₐ[F] Matrix (Fin n) (Fin n) S :=
    (IntermediateField.val (K : IntermediateField F S)).mapMatrix
  have hι : Function.Injective ι := by
    intro M N h
    funext i j
    exact Subtype.ext (congrFun (congrFun h i) j)
  have hφ : ∀ a : A, φ a ∈ ι.range := by
    intro a
    have hmem : ∀ i j, φ a i j ∈ (K : IntermediateField F S) := by
      intro i j
      rw [← b.sum_repr a, map_sum, Matrix.sum_apply]
      refine sum_mem fun k _ => ?_
      rw [map_smul, Matrix.smul_apply]
      exact (K : IntermediateField F S).smul_mem (hTK _ ⟨(k, i, j), rfl⟩)
    exact ⟨Matrix.of fun i j => ⟨φ a i j, hmem i j⟩, by ext i j; rfl⟩
  let ψ : A →ₐ[F] Matrix (Fin n) (Fin n) K :=
    (AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (φ.codRestrict ι.range hφ)
  let f : (K ⊗[F] A) →ₐ[K] Matrix (Fin n) (Fin n) K :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) ψ (fun x y => Algebra.commutes x (ψ y))
  have : IsSimpleRing (K ⊗[F] A) := isSimpleRing_tensorProduct
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact algEquiv_of_simple_finrank f (by
    rw [Module.finrank_baseChange, hn, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one])

end SepSplit

section MainB

/-- `QuadExtField F d` as a `QData`. -/
def quadQ {F : Type u} [Field F] (d : Fˣ) (hd : ∀ x : F, x ^ 2 ≠ (d : F)) :
    QData F (QuadExtField F (d : F) hd) d where
  δ := QuadExtField.sqrt F (d : F) hd
  sq := QuadExtField.sqrt_sq
  nsq := hd
  gen e := ⟨QuadExtField.re e, QuadExtField.im e, by
    have h : (algebraMap F (QuadExtField F (d : F) hd) (QuadExtField.re e) +
        algebraMap F (QuadExtField F (d : F) hd) (QuadExtField.im e) *
          QuadExtField.sqrt F (d : F) hd : QuadExtField F (d : F) hd) =
        (⟨e.re + (e.im * 0 + d * 0 * 1), 0 + (e.im * 1 + 0 * 0)⟩ : QuadExt F (d : F)) := rfl
    rw [h]
    exact QuadExt.ext (by simp; rfl) (by simp; rfl)⟩

lemma GW.res_pf {F E : Type u} [Field F] [Field E] [Algebra F E] (a b : Fˣ) :
    GW.res F E (pf a b) = pf (Units.map (algebraMap F E).toMonoidHom a)
      (Units.map (algebraMap F E).toMonoidHom b) := by
  unfold pf
  rw [map_add, map_sub, map_sub, GW.res_gq, GW.res_gq, GW.res_gq, GW.res_gq, map_one, map_mul]

/-- S6: the Clifford-type invariant is injective on sums of two-fold forms when `I³ = 0`. -/
theorem inj6 : ∀ (n : ℕ) (F : Type u) [Field F], (2 : F) ≠ 0 → I3Vanishes F →
    ∀ L : List (Fˣ × Fˣ), L.length = n → QB.mk L = 0 → (L.map fun p => pf p.1 p.2).sum = 0 := by
  intro n
  induction n with
  | zero =>
    intro F _ h2 hI L hL h0
    rw [List.length_eq_zero_iff] at hL; subst hL; rfl
  | succ n ih =>
    intro F _ h2 hI L hL h0
    cases L with
    | nil => rfl
    | cons p L' =>
    obtain ⟨x, y⟩ := p
    have hL' : L'.length = n := by simpa using hL
    have hs : QB.mk ((x, y) :: L') = qs x y + QB.mk L' := rfl
    rw [hs] at h0
    have hN : NeZero (2 : F) := ⟨h2⟩
    have hq : QB.mk L' = qs x y := by
      have h3 := qs_add_self h2 x y
      exact add_left_cancel (h0.trans h3.symm)
    rw [List.map_cons, List.sum_cons]
    by_cases hx : ∃ r : F, r ^ 2 = (x : F)
    · obtain ⟨r, hr⟩ := hx
      have h1 : qs x y = 0 := (qs_eq_zero_iff h2 x y).mpr (rep_of_isSquare h2 r y hr.symm x.ne_zero)
      rw [ih F h2 hI L' hL' (hq.trans h1), add_zero]
      exact pf_zero h2 x y h1
    · have hd : ∀ r : F, r ^ 2 ≠ (x : F) := fun r hr => hx ⟨r, hr⟩
      let E := QuadExtField F (x : F) hd
      let Q : QData F E x := quadQ x hd
      have h2E : (2 : E) ≠ 0 := QData.two (F := F) h2
      have hIE : I3Vanishes E := I3Vanishes_quad h2 Q hI
      let ι := Units.map (algebraMap F E).toMonoidHom
      have hx0 : qs (ι x) (ι y) = 0 := by
        have hδ : ((ι x : Eˣ) : E) = Q.δ ^ 2 := Q.sq.symm
        exact (qs_eq_zero_iff h2E _ _).mpr (rep_of_isSquare h2E Q.δ _ hδ (ι x).ne_zero)
      have h1 : QB.mk (L'.map fun p => (ι p.1, ι p.2)) = 0 := by
        rw [← QB.res_mk (E := E) L', hq, QB.res_qs]; exact hx0
      have h3 := ih E h2E hIE (L'.map fun p => (ι p.1, ι p.2)) (by simpa using hL') h1
      have h4 : GW.res F E (L'.map fun p => pf p.1 p.2).sum = 0 := by
        rw [map_list_sum, List.map_map, ← h3, List.map_map]
        congr 1
        apply List.map_congr_left
        intro p _
        exact GW.res_pf p.1 p.2
      have h5 := GW_res_ker h2 Q _ h4
      have hT : (gq 1 - gq x) + (gq 1 - gq x) = pf x (-1) := by
        have e1 := gq_hyp h2 x
        have e2 : gq (-x) = gq 1 + gq (-1) - gq x := by rw [← e1]; abel
        unfold pf
        rw [mul_neg, mul_one, e2]; abel
      have key : ∀ φ ∈ AddSubgroup.closure {φ : GW F | ∃ c : Fˣ, φ = gq c - gq (x * c)},
          ∃ z, φ = pf x z ∨ φ = (gq 1 - gq x) + pf x z := by
        intro φ hφ
        induction hφ using AddSubgroup.closure_induction with
        | mem φ h =>
          obtain ⟨c, rfl⟩ := h
          refine ⟨c, Or.inr ?_⟩
          rw [← sub_eq_zero, ← neg_eq_zero, ← pf_self h2 hI x c]
          unfold pf; abel
        | zero => exact ⟨1, Or.inl (pf_zero h2 _ _ (qs_one_right h2 _)).symm⟩
        | add φ φ' _ _ h h' =>
          obtain ⟨z, h | h⟩ := h <;> obtain ⟨z', h' | h'⟩ := h'
          · exact ⟨z * z', Or.inl (by rw [h, h', gq_pf3 h2 hI])⟩
          · exact ⟨z * z', Or.inr (by rw [h, h', ← gq_pf3 h2 hI]; abel)⟩
          · exact ⟨z * z', Or.inr (by rw [h, h', ← gq_pf3 h2 hI]; abel)⟩
          · refine ⟨-1 * (z * z'), Or.inl ?_⟩
            rw [h, h', ← gq_pf3 h2 hI, ← gq_pf3 h2 hI, ← hT]; abel
        | neg φ _ h =>
          have hn : ∀ z, -pf x z = pf x z := fun z => neg_eq_of_add_eq_zero_left (pf_self h2 hI x z)
          obtain ⟨z, h | h⟩ := h
          · exact ⟨z, Or.inl (by rw [h, hn])⟩
          · refine ⟨-1 * z, Or.inr ?_⟩
            rw [h, neg_add, hn, ← gq_pf3 h2 hI, ← hn (-1), ← hT]; abel
      obtain ⟨z, h6 | h6⟩ := key _ h5
      · have h7 := wF_sum L'
        rw [h6, wF_pf] at h7
        obtain ⟨r, _, hr⟩ := SWmk_eq h7
        simp only at hr
        rw [h6, gq_pf3 h2 hI]
        apply pf_zero h2
        rw [qs_mul_right h2, ← hr, hq, qs_add_self h2]
      · exfalso
        have h7 := wF_sum L'
        have h8 : wF F (gq x) + wF F (L'.map fun p => pf p.1 p.2).sum = wF F (gq 1) + wF F (pf x z) := by
          rw [← map_add, ← map_add, h6]; congr 1; abel
        rw [h7, wF_gq, wF_gq, wF_pf, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add] at h8
        obtain ⟨r, hr, _⟩ := SWmk_eq h8
        simp only [SW.add_def, mul_one, one_mul] at hr
        exact hd (r⁻¹ : Fˣ) (by
          have : x = r⁻¹ ^ 2 := by
            rw [inv_pow, eq_inv_iff_mul_eq_one]; exact hr.symm
          rw [this]; push_cast; rfl)

lemma conj_class {F E E' A : Type u} [Field F] [Field E] [Field E'] [Algebra F E] [Algebra F E']
    [Algebra E E'] [IsScalarTower F E E'] [Ring A] [Algebra F A] (M : List (Eˣ × Eˣ))
    (hM : BrauerEq E (E ⊗[F] A) (quatProd E M)) :
    BrauerEq E' (E' ⊗[F] A) (quatProd E' (M.map fun p =>
      (Units.map (algebraMap E E').toMonoidHom p.1, Units.map (algebraMap E E').toMonoidHom p.2))) :=
  (BrauerEq.of_algEquiv (cancelBaseChangeAlgEquiv F E E' A)).symm.trans
    ((hM.baseChange (E := E')).trans (BrauerEq.of_algEquiv (baseChangeQuatProdEquiv E E' M)))

lemma QData.coord_unique {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) {x y x' y' : F}
    (e : algebraMap F E x + algebraMap F E y * h.δ = algebraMap F E x' + algebraMap F E y' * h.δ) :
    x = x' ∧ y = y' := by
  have hi := (algebraMap F E).injective
  by_cases hy : y = y'
  · subst hy; exact ⟨hi (add_right_cancel e), rfl⟩
  · exfalso
    have h0 : y' - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    have h0' : algebraMap F E y' - algebraMap F E y ≠ 0 := by
      rw [← map_sub]; exact (map_ne_zero _).mpr h0
    apply h.nsq ((x - x') / (y' - y))
    apply hi
    rw [← h.sq, map_pow, map_div₀, map_sub, map_sub]
    congr 1
    rw [div_eq_iff h0']; linear_combination e

/-- the nontrivial automorphism -/
lemma QData.exists_conj {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) : ∃ σ : E →ₐ[F] E, σ h.δ = -h.δ := by
  choose X Y hXY using h.gen
  have hu : ∀ (e : E) (x y : F), e = algebraMap F E x + algebraMap F E y * h.δ →
      X e = x ∧ Y e = y := fun e x y he => h.coord_unique ((hXY e).symm.trans he)
  let s : E → E := fun e => algebraMap F E (X e) - algebraMap F E (Y e) * h.δ
  have hs : ∀ (e : E) (x y : F), e = algebraMap F E x + algebraMap F E y * h.δ →
      s e = algebraMap F E x - algebraMap F E y * h.δ := by
    intro e x y he
    obtain ⟨h1, h3⟩ := hu e x y he
    simp only [s]; rw [h1, h3]
  have hsF : ∀ r : F, s (algebraMap F E r) = algebraMap F E r := by
    intro r; rw [hs _ r 0 (by simp)]; simp
  refine ⟨{ toFun := s, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_,
            commutes' := hsF }, ?_⟩
  · simpa using hsF 1
  · intro u v
    rw [hs (u * v) (X u * X v + d * (Y u * Y v)) (X u * Y v + Y u * X v) (by
      conv_lhs => rw [hXY u, hXY v]
      simp only [map_add, map_mul]
      linear_combination algebraMap F E (Y u) * algebraMap F E (Y v) * h.sq)]
    simp only [s, map_add, map_mul]
    linear_combination -(algebraMap F E (Y u) * algebraMap F E (Y v) * h.sq)
  · simpa using hsF 0
  · intro u v
    rw [hs (u + v) (X u + X v) (Y u + Y v) (by
      conv_lhs => rw [hXY u, hXY v]
      simp only [map_add]; ring)]
    simp only [s, map_add]; ring
  · change s h.δ = _
    rw [hs h.δ 0 1 (by simp)]; simp

end MainB

section MainC

lemma exists_half {F E : Type u} [Field F] [Field E] [Algebra F E] (h2 : (2 : F) ≠ 0) {d : Fˣ}
    (h : QData F E d) (M : List (Eˣ × Eˣ)) : ∃ N : List (Fˣ × Eˣ),
      QB.mk M = QB.mk (N.map fun p : Fˣ × Eˣ => (Units.map (algebraMap F E).toMonoidHom p.1, p.2)) := by
  have h2E : (2 : E) ≠ 0 := QData.two (F := F) h2
  have one : ∀ x y : Eˣ, ∃ N : List (Fˣ × Eˣ), qs x y =
      QB.mk (N.map fun p : Fˣ × Eˣ => (Units.map (algebraMap F E).toMonoidHom p.1, p.2)) := by
    apply quad_symbol_gen h
    · rintro x y y' ⟨N, hN⟩ ⟨N', hN'⟩
      exact ⟨N ++ N', by rw [qs_mul_right h2E, hN, hN', List.map_append]; rfl⟩
    · rintro x x' y ⟨N, hN⟩ ⟨N', hN'⟩
      exact ⟨N ++ N', by rw [qs_mul_left h2E, hN, hN', List.map_append]; rfl⟩
    · intro x y hxy
      exact ⟨[], (qs_eq_zero_iff h2E x y).mpr ⟨1, 1, by linear_combination hxy⟩⟩
    · intro x
      exact ⟨[], qs_neg_self h2E x⟩
    · intro f y
      exact ⟨[(f, y)], rfl⟩
    · intro x f
      exact ⟨[(f, x)], qs_comm h2E _ _⟩
  induction M with
  | nil => exact ⟨[], rfl⟩
  | cons p M ih =>
    obtain ⟨N, hN⟩ := one p.1 p.2
    obtain ⟨N', hN'⟩ := ih
    refine ⟨N ++ N', ?_⟩
    have h1 : QB.mk (p :: M) = qs p.1 p.2 + QB.mk M := rfl
    rw [h1, hN, hN', List.map_append]; rfl

lemma QData.exists_norm {F E : Type u} [Field F] [Field E] [Algebra F E] {d : Fˣ}
    (h : QData F E d) (w : Eˣ) : ∃ (x y : F) (n : Fˣ),
      (w : E) = algebraMap F E x + algebraMap F E y * h.δ ∧ (n : F) = x ^ 2 - d * y ^ 2 := by
  obtain ⟨x, y, hw⟩ := h.gen w
  have hn : x ^ 2 - d * y ^ 2 ≠ 0 := by
    intro h0
    by_cases hy : y = 0
    · have hx : x = 0 := by simpa [hy] using h0
      exact w.ne_zero (by rw [hw, hx, hy]; simp)
    · exact h.nsq (x / y) (by field_simp; linear_combination h0)
  exact ⟨x, y, Units.mk0 _ hn, hw, rfl⟩

lemma common_slot {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (hI : I3Vanishes F) (d g : Fˣ)
    (hd : ∀ x : F, x ^ 2 ≠ (d : F)) :
    ∃ (a n : Fˣ) (x : F), (n : F) = x ^ 2 - d * 1 ^ 2 ∧ qs d g = qs a n := by
  obtain ⟨x, y, z, t, hh⟩ := P3.of_I3 h2 hI d g d
  have hn : x ^ 2 - d * 1 ^ 2 ≠ 0 := by
    intro h0; exact hd x (by linear_combination h0)
  let n : Fˣ := Units.mk0 _ hn
  have hnv : (n : F) = x ^ 2 - d * 1 ^ 2 := rfl
  have hsq : ∀ (a b s : Fˣ), qs (a * s ^ 2) b = qs a b := fun a b s => by
    rw [qs_mul_left h2, qs_comm h2 (s ^ 2), qs_sq_right h2, add_zero]
  by_cases hm : z ^ 2 - d * t ^ 2 = 0
  · have hy : y ≠ 0 := by
      rintro rfl
      exact hn (by linear_combination hh + g * hm)
    refine ⟨g, n, x, hnv, ?_⟩
    have : n = d * Units.mk0 y hy ^ 2 := Units.ext (by
      rw [hnv]; push_cast; simp only [Units.val_mk0]; linear_combination hh + g * hm)
    rw [this, qs_comm h2 g, hsq]
  · let m : Fˣ := Units.mk0 _ hm
    have hmv : (m : F) = z ^ 2 - d * t ^ 2 := rfl
    have h1 : qs d g = qs d (g * m) := by
      rw [qs_mul_right h2, (qs_eq_zero_iff h2 d m).mpr ⟨z, t, hmv⟩, add_zero]
    by_cases hy : y = 0
    · refine ⟨d, n, x, hnv, ?_⟩
      have : n = g * m := Units.ext (by
        rw [hnv, Units.val_mul, hmv]; rw [hy] at hh; linear_combination hh)
      rw [h1, this]
    · let y' : Fˣ := Units.mk0 y hy
      refine ⟨d * y' ^ 2 * (g * m) * n, n, x, hnv, ?_⟩
      rw [h1, ← hsq d (g * m) y', qs_steinberg h2 (d * y' ^ 2) (g * m) n (by
        rw [hnv]; push_cast; rw [hmv]; simp only [y', Units.val_mk0]; linear_combination hh),
        qs_comm h2]

lemma tensor_self_exp {F A B : Type u} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (hA : BrauerEq F (A ⊗[F] A) F) (hB : BrauerEq F (B ⊗[F] B) F) :
    BrauerEq F ((A ⊗[F] B) ⊗[F] (A ⊗[F] B)) F :=
  (BrauerEq.of_algEquiv (Algebra.TensorProduct.tensorTensorTensorComm F F F F A B A B)).trans
    ((hA.tensor hB).trans (BrauerEq.of_algEquiv (Algebra.TensorProduct.lid F F)))

lemma quatProd_self {F : Type u} [Field F] (h2 : (2 : F) ≠ 0) (B : List (Fˣ × Fˣ)) :
    BrauerEq F (quatProd F B ⊗[F] quatProd F B) F :=
  (quatProd_append B B).symm.trans ((QB.mk_eq (L' := [])).mp (QB.add_self h2 (QB.mk B)))

/-- S7 -/
theorem descent {F E A : Type u} [Field F] [Field E] [Algebra F E] [Ring A] [Algebra F A]
    [Algebra.IsCentral F A] [IsSimpleRing A] [FiniteDimensional F A] (h2 : (2 : F) ≠ 0)
    (hI : I3Vanishes F) {d : Fˣ} (h : QData F E d) (hA : BrauerEq F (A ⊗[F] A) F)
    (M : List (Eˣ × Eˣ)) (hM : BrauerEq E (E ⊗[F] A) (quatProd E M)) :
    ∃ L : List (Fˣ × Fˣ), BrauerEq F A (quatProd F L) := by
  have h2E : (2 : E) ≠ 0 := QData.two (F := F) h2
  let ι : Fˣ →* Eˣ := Units.map (algebraMap F E).toMonoidHom
  have hι : ∀ f : Fˣ, ((ι f : Eˣ) : E) = algebraMap F E f := fun _ => rfl
  obtain ⟨N, hN⟩ := exists_half h2 h M
  choose X Y nr hX hnr using h.exists_norm
  obtain ⟨σ, hσ⟩ := h.exists_conj
  let σ' : Eˣ →* Eˣ := Units.map (σ : E →ₐ[F] E).toRingHom.toMonoidHom
  have hσ' : ∀ w : Eˣ, ((σ' w : Eˣ) : E) = σ w := fun _ => rfl
  have hnorm : ∀ w : Eˣ, ι (nr w) = w * σ' w := by
    intro w
    apply Units.ext
    rw [hι, Units.val_mul, hσ', hnr, hX w, map_add, map_mul, hσ, AlgHom.commutes, AlgHom.commutes]
    simp only [map_sub, map_mul, map_pow]
    linear_combination (algebraMap F E (Y w)) ^ 2 * h.sq
  let NE := N.map fun p : Fˣ × Eˣ => (ι p.1, p.2)
  let NC := N.map fun p : Fˣ × Eˣ => (ι p.1, σ' p.2)
  have hMN : BrauerEq E (E ⊗[F] A) (quatProd E NE) := hM.trans (QB.mk_eq.mp hN)
  have hMC : BrauerEq E (E ⊗[F] A) (quatProd E NC) := by
    have hc := @conj_class F E E A _ _ _ _ _ σ.toRingHom.toAlgebra
      (@IsScalarTower.of_algebraMap_eq F E E _ _ _ _ σ.toRingHom.toAlgebra _
        (fun x => (σ.commutes x).symm)) _ _ NE hMN
    have hl : NE.map (fun p => (σ' p.1, σ' p.2)) = NC := by
      simp only [NE, NC, List.map_map]
      apply List.map_congr_left
      intro p _
      have : σ' (ι p.1) = ι p.1 := Units.ext (by rw [hσ', hι]; exact σ.commutes _)
      simp only [Function.comp, this]
    rw [← hl]
    exact hc
  have hCN : QB.mk NC = QB.mk NE := QB.mk_eq.mpr (hMC.symm.trans hMN)
  -- the norm of the class is split by `E`
  let T : List (Fˣ × Fˣ) := N.map fun p : Fˣ × Eˣ => (p.1, nr p.2)
  have hT0 : ∀ N : List (Fˣ × Eˣ),
      QB.res F E (QB.mk (N.map fun p : Fˣ × Eˣ => (p.1, nr p.2))) =
        QB.mk (N.map fun p : Fˣ × Eˣ => (ι p.1, p.2)) +
        QB.mk (N.map fun p : Fˣ × Eˣ => (ι p.1, σ' p.2)) := by
    intro N
    induction N with
    | nil => rfl
    | cons p N ih =>
      have e1 : QB.mk ((p :: N).map fun p : Fˣ × Eˣ => (p.1, nr p.2)) =
        qs p.1 (nr p.2) + QB.mk (N.map fun p : Fˣ × Eˣ => (p.1, nr p.2)) := rfl
      have e2 : QB.mk ((p :: N).map fun p : Fˣ × Eˣ => (ι p.1, p.2)) =
        qs (ι p.1) p.2 + QB.mk (N.map fun p : Fˣ × Eˣ => (ι p.1, p.2)) := rfl
      have e3 : QB.mk ((p :: N).map fun p : Fˣ × Eˣ => (ι p.1, σ' p.2)) =
        qs (ι p.1) (σ' p.2) + QB.mk (N.map fun p : Fˣ × Eˣ => (ι p.1, σ' p.2)) := rfl
      have e4 : qs (ι p.1) (ι (nr p.2)) = qs (ι p.1) p.2 + qs (ι p.1) (σ' p.2) := by
        rw [hnorm, qs_mul_right h2E]
      rw [e1, e2, e3, map_add, ih, QB.res_qs]
      exact (congrArg (· + _) e4).trans (add_add_add_comm _ _ _ _)
  have hres : QB.res F E (QB.mk T) = 0 := by
    rw [hT0 N]
    change QB.mk NE + QB.mk NC = 0
    rw [hCN, QB.add_self h2E]
  obtain ⟨hs1, hs2, hs3⟩ := quatProd_facts h2 T
  obtain ⟨g, hg⟩ := quat_of_quadratic_split (A := quatProd F T) h2 h
    ((BrauerEq.of_algEquiv (baseChangeQuatProdEquiv F E T)).trans
      ((QB.mk_eq (L' := [])).mp hres))
  have hTg : QB.mk T = qs d g := QB.mk_eq.mpr (hg.trans (quatProd_single d g).symm)
  obtain ⟨a, n, x, hn, hag⟩ := common_slot h2 hI d g h.nsq
  have hw0 : algebraMap F E x + algebraMap F E 1 * h.δ ≠ 0 := by
    intro h0
    have := h.coord_unique (x := x) (y := 1) (x' := 0) (y' := 0) (by rw [h0]; simp)
    exact one_ne_zero this.2
  let w : Eˣ := Units.mk0 _ hw0
  have hnw : nr w = n := by
    obtain ⟨h3, h4⟩ := h.coord_unique ((hX w).symm.trans
      (show (w : E) = algebraMap F E x + algebraMap F E 1 * h.δ from rfl))
    exact Units.ext (by rw [hnr, hn, h3, h4])
  let N' := (a, w) :: N
  have hT' : QB.mk (N'.map fun p : Fˣ × Eˣ => (p.1, nr p.2)) = 0 := by
    have : QB.mk (N'.map fun p : Fˣ × Eˣ => (p.1, nr p.2)) = qs a (nr w) + QB.mk T := rfl
    rw [this, hTg, hag, hnw, qs_add_self h2]
  have hz := inj6 _ F h2 hI _ rfl hT'
  obtain ⟨tr, t1, t2, t3⟩ := GW_transfer h2 h
  have tpf : ∀ (a : Fˣ) (w : Eˣ), tr (pf (ι a) w) = pf a (nr w) := by
    intro a w
    have e0 : tr (gq 1) = gq 1 + gq (-1) := by
      have := t1 1
      rwa [map_one] at this
    have hpf : tr (pf (ι a) w) = tr (gq 1) - tr (gq (ι a)) - tr (gq w) + tr (gq (ι a * w)) := by
      unfold pf; rw [map_add, map_sub, map_sub]
    by_cases hy : Y w = 0
    · have hx : X w ≠ 0 := by
        intro hx; exact w.ne_zero (by rw [hX w, hx, hy]; simp)
      have e1 : w = ι (Units.mk0 _ hx) := Units.ext (by rw [hι, hX w, hy]; simp)
      have e2 : nr w = Units.mk0 _ hx ^ 2 := Units.ext (by rw [hnr, hy]; simp)
      rw [e2, pf_zero h2 _ _ (qs_sq_right h2 _ _), hpf, e1, ← map_mul, e0]
      rw [t1, t1, t1]; abel
    · let y : Fˣ := Units.mk0 _ hy
      have e1 := t2 w (X w) y (nr w) (hX w) (hnr w)
      have e2 := t2 (ι a * w) (a * X w) (a * y) (a ^ 2 * nr w)
        (by rw [Units.val_mul, hι, hX w]; push_cast; simp only [y, Units.val_mk0, map_mul]; ring)
        (by push_cast; rw [hnr w]; simp only [y, Units.val_mk0]; ring)
      have e3 : -(a * y * (a ^ 2 * nr w)) = -(a * y * nr w) * a ^ 2 := by
        apply Units.ext; push_cast; ring
      rw [e3, gq_mul_sq] at e2
      have e4 := gq_pf3 h2 hI a (-y) (nr w)
      have e5 := gq_hyp h2 y
      have e6 := gq_hyp h2 (a * y)
      rw [hpf, e0, t1, e1, e2]
      have e7 : pf a (nr w) = pf a (-y * nr w) - pf a (-y) := by rw [← e4]; abel
      rw [e7]
      unfold pf
      have e8 : a * (-y * nr w) = -(a * y * nr w) := by apply Units.ext; push_cast; ring
      have e9 : -y * nr w = -(y * nr w) := by apply Units.ext; push_cast; ring
      have e10 : a * -y = -(a * y) := by apply Units.ext; push_cast; ring
      have e5' : gq (-y) = gq 1 + gq (-1) - gq y := by rw [← e5]; abel
      have e6' : gq (-(a * y)) = gq 1 + gq (-1) - gq (a * y) := by rw [← e6]; abel
      rw [e8, e9, e10, e5', e6']; abel
  have htr : tr ((N'.map fun p : Fˣ × Eˣ => (ι p.1, p.2)).map fun p => pf p.1 p.2).sum = 0 := by
    rw [← hz, map_list_sum, List.map_map, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    exact tpf p.1 p.2
  obtain ⟨ψ, hψ⟩ := t3 _ htr
  obtain ⟨β, hβ⟩ := key_w h2 _ ψ hψ
  obtain ⟨B, rfl⟩ : ∃ B, QB.mk B = β := Quotient.exists_rep β
  have hβ' : QB.res F E (QB.mk B) = qs (ι a) w + QB.mk NE := hβ
  obtain ⟨hb1, hb2, hb3⟩ := quatProd_facts h2 B
  have : Algebra.IsCentral F (A ⊗[F] quatProd F B) := isCentral_tensorProduct
  have : IsSimpleRing (A ⊗[F] quatProd F B) := isSimpleRing_tensorProduct
  have hcl : BrauerEq E (E ⊗[F] (A ⊗[F] quatProd F B))
      (QuaternionAlgebra E (algebraMap F E a) 0 (w : E)) := by
    refine (BrauerEq.of_algEquiv (baseChangeTensorAlgEquiv F E A (quatProd F B))).trans ?_
    refine (hMN.tensor (BrauerEq.of_algEquiv (baseChangeQuatProdEquiv F E B))).trans ?_
    refine (quatProd_append _ _).symm.trans ?_
    refine ((QB.mk_eq (L' := [(ι a, w)])).mp ?_).trans (quatProd_single (ι a) w)
    change QB.mk NE + QB.res F E (QB.mk B) = qs (ι a) w
    rw [hβ', add_left_comm, QB.add_self h2E, add_zero]
  obtain ⟨L, hL⟩ := albert4 h2 h (tensor_self_exp hA (quatProd_self h2 B)) a w hcl
  refine ⟨L ++ B, ?_⟩
  refine BrauerEq.trans ?_ (quatProd_append L B).symm
  refine BrauerEq.trans ?_ (hL.tensor (BrauerEq.refl F (quatProd F B)))
  refine (BrauerEq.of_algEquiv (Algebra.TensorProduct.rid F F A)).symm.trans ?_
  exact ((BrauerEq.refl F A).tensor (quatProd_self h2 B).symm).trans
    (BrauerEq.of_algEquiv (Algebra.TensorProduct.assoc F F F A (quatProd F B) (quatProd F B)).symm)

/-- S10: exponent two over an `I³ = 0` field is a product of quaternion algebras. -/
theorem quat_of_tower {F A : Type u} [Field F] [Ring A] [Algebra F A] (t : TowSplit F A) :
    (2 : F) ≠ 0 → I3Vanishes F → Algebra.IsCentral F A → IsSimpleRing A → FiniteDimensional F A →
      BrauerEq F (A ⊗[F] A) F → ∃ L : List (Fˣ × Fˣ), BrauerEq F A (quatProd F L) := by
  induction t with
  | base h => intro _ _ _ _ _ _; exact ⟨[], h⟩
  | @step F E A _ _ _ _ _ d h ht ih =>
    intro h2 hI _ _ _ hA
    have h2E : (2 : E) ≠ 0 := QData.two (F := F) h2
    obtain ⟨M, hM⟩ := ih h2E (I3Vanishes_quad h2 h hI) isCentral_baseChange
      isSimpleRing_tensorProduct inferInstance
      ((BrauerEq.of_algEquiv (baseChangeTensorAlgEquiv F E A A)).symm.trans
        ((hA.baseChange (E := E)).trans (BrauerEq.of_algEquiv (Algebra.TensorProduct.rid F E E))))
    exact descent h2 hI h hA M hM

end MainC

section Final

lemma tensorPow_brauer {F A B : Type u} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    (h : BrauerEq F A B) : ∀ k, BrauerEq F (tensorPow F A k) (tensorPow F B k)
  | 0 => BrauerEq.refl F F
  | k + 1 => (tensorPow_brauer h k).tensor h

theorem nrd_surjective {F A D : Type u} [Field F] [Ring A] [Algebra F A] [Algebra.IsCentral F A]
    [IsSimpleRing A] [FiniteDimensional F A] [DivisionRing D] [Algebra F D] [Algebra.IsCentral F D]
    [FiniteDimensional F D] (h2 : (2 : F) ≠ 0) (hI : I3Vanishes F) {k m n : ℕ} (hm : 0 < m)
    (hD : Module.finrank F D = (2 ^ k) ^ 2) (e : A ≃ₐ[F] Matrix (Fin m) (Fin m) D) (hn : 0 < n)
    (s : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F)) (b : Fˣ) : IsReducedNorm s b := by
  obtain ⟨K, _, _, _, _, ⟨φ⟩⟩ := exists_galois_splitting (F := F) (A := D) (n := 2 ^ k)
    (by positivity) (by rw [hD, pow_two])
  have h1 : BrauerEq F (tensorPow F D (2 ^ k)) F :=
    tensorPow_split_of_galois_splitting (by positivity) φ
  have h3 : BrauerEq F A D := (BrauerEq.of_algEquiv e).trans (BrauerEq.matrix_self hm)
  exact reducedNorm_surj_of_exp_two_pow
    (fun F _ d hd h2 hI => by
      have hd0 : d ≠ 0 := by rintro rfl; exact hd 0 (by simp)
      exact I3Vanishes_quad (d := Units.mk0 d hd0) h2 (quadQ (Units.mk0 d hd0) hd) hI)
    (fun F B _ _ _ _ _ _ h2 hI hB =>
      quat_of_tower (towSplit_of_exponent_two h2 hB) h2 hI inferInstance inferInstance
        inferInstance hB)
    k F A h2 hI ((tensorPow_brauer h3 _).trans h1) hn s b

end Final

end OMA.S_mo_511475_Proof

open OMA.S_mo_511475 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511475.main) := by
  rintro ⟨F, _, h2, hI, A, ⟨D, _, _, hcD, hfD, k, m, hm, hD, ⟨e⟩⟩, n, hn, s, hs⟩
  exact hs fun b => OMA.S_mo_511475_Proof.nrd_surjective h2 hI hm hD e hn s b
