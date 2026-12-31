import OMAReductions.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
OpenAI, openai/math (Apache-2.0), lean/OAI/NumberTheory/Transcendence
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
Lean port by laurilehtinen, https://github.com/lefttosolve2/open-math-agents/pull/383012
Modified for this result. Modules are regrouped by their mathematical dependencies.
-/

-- Curves.Integrals.Shuffle
section
section
namespace OAI.NumberTheory.Transcendence.Curves
variable {α β M N R : Type*}
public def shufflesStep (a : α) (u : List α) (tail : List α → List (List α)) :
    List α → List (List α)
  | [] => [a :: u]
  | b :: v => (tail (b :: v)).map (a :: ·) ++ (shufflesStep a u tail v).map (b :: ·)
public def shuffles : List α → List α → List (List α)
  | [] => fun v => [v]
  | a :: u => shufflesStep a u (shuffles u)
@[simp] theorem shuffles_nil_left (v : List α) : shuffles [] v = [v] := rfl
@[simp] theorem shuffles_nil_right (u : List α) : shuffles u [] = [u] := by cases u <;> rfl
theorem shuffles_cons_cons (a b : α) (u v : List α) : shuffles (a :: u) (b :: v) =
    ((shuffles u (b :: v)).map (a :: ·)) ++ ((shuffles (a :: u) v).map (b :: ·)) := rfl
variable {u v w : List α}
theorem shuffles_induction {motive : List α → List β → Prop}
    (nil_left : ∀ v, motive [] v)
    (nil_right : ∀ u, motive u [])
    (cons : ∀ a u b v, motive u (b :: v) → motive (a :: u) v → motive (a :: u) (b :: v))
    (u v) : motive u v := by
  induction u generalizing v with
  | nil => exact nil_left _
  | cons a u hu =>
    induction v with
    | nil => exact nil_right _
    | cons b v hv => exact cons _ _ _ _ (hu _) hv
theorem shuffles_comm (u v : List α) : (shuffles u v).Perm (shuffles v u) := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons, shuffles_cons_cons]
    exact ((h.map _).append (h'.map _)).trans List.perm_append_comm
theorem shuffles_map (f : α → β) (u v : List α) :
    shuffles (u.map f) (v.map f) = (shuffles u v).map (List.map f) := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    simp only [List.map_cons] at h h' ⊢
    rw [shuffles_cons_cons, shuffles_cons_cons, h, h']
    simp [Function.comp_def]
theorem perm_of_mem_shuffles (h : w ∈ shuffles u v) : w.Perm (u ++ v) := by
  induction u, v using shuffles_induction generalizing w with
  | nil_left => simp_all
  | nil_right => simp_all
  | cons a u b v hu hv =>
    simp only [shuffles_cons_cons, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩
    · exact List.Perm.cons a (hu h)
    · exact (List.Perm.cons b (hv h)).trans List.perm_middle.symm
theorem length_of_mem_shuffles (h : w ∈ shuffles u v) :
    w.length = u.length + v.length := by
  rw [(perm_of_mem_shuffles h).length_eq, List.length_append]
theorem length_shuffles (u v : List α) :
    (shuffles u v).length = (u.length + v.length).choose u.length := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons, List.length_append, List.length_map, List.length_map, h, h']
    simp only [List.length_cons]
    rw [show u.length + (v.length + 1) = u.length + 1 + v.length by omega]
    exact (Nat.choose_succ_succ _ _).symm
theorem shuffles_replicate (a : α) (m n : ℕ) :
    shuffles (List.replicate m a) (List.replicate n a) =
    List.replicate ((m + n).choose m) (List.replicate (m + n) a) := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [length_shuffles], ?_⟩
  intro w hw
  have h := perm_of_mem_shuffles hw
  rw [← List.replicate_add] at h
  rw [List.eq_replicate_iff]
  simp [h.length_eq, h.mem_iff]
section
variable [AddMonoid M] {f g : List α → M}
public def shuffleSum (f : List α → M) (u v : List α) : M :=
  ((shuffles u v).map f).sum
@[simp] theorem shuffleSum_nil_left (f : List α → M) (v : List α) :
    shuffleSum f [] v = f v := by simp [shuffleSum]
@[simp] theorem shuffleSum_nil_right (f : List α → M) (u : List α) :
    shuffleSum f u [] = f u := by simp [shuffleSum]
theorem shuffleSum_cons_cons (f : List α → M) (a b : α) (u v : List α) :
    shuffleSum f (a :: u) (b :: v) =
    shuffleSum (fun w => f (a :: w)) u (b :: v) +
    shuffleSum (fun w => f (b :: w)) (a :: u) v := by
  simp [shuffleSum, shuffles_cons_cons, Function.comp_def]
theorem shuffleSum_congr (h : ∀ w ∈ shuffles u v, f w = g w) :
    shuffleSum f u v = shuffleSum g u v := by
  unfold shuffleSum
  rw [List.map_congr_left h]
theorem map_shuffleSum [AddMonoid N] {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (g : F) (f : List α → M) (u v : List α) :
    g (shuffleSum f u v) = shuffleSum (fun w => g (f w)) u v := by
  simp [shuffleSum, map_list_sum, Function.comp_def]
theorem shuffleSum_map (f : List β → M) (g : α → β) (u v : List α) :
    shuffleSum f (u.map g) (v.map g) = shuffleSum (fun w => f (w.map g)) u v := by
  simp [shuffleSum, shuffles_map, Function.comp_def]
@[simp] theorem shuffleSum_zero (u v : List α) : shuffleSum (fun _ => (0 : M)) u v = 0 :=
  List.sum_map_zero
theorem shuffleSum_replicate (f : List α → M) (a : α) (m n : ℕ) :
    shuffleSum f (List.replicate m a) (List.replicate n a) =
      (m + n).choose m • f (List.replicate (m + n) a) := by
  simp [shuffleSum, shuffles_replicate]
end
theorem shuffleSum_comm [AddCommMonoid M] (f : List α → M) (u v : List α) :
    shuffleSum f u v = shuffleSum f v u := ((shuffles_comm u v).map f).sum_eq
theorem shuffleSum_add [AddCommMonoid M] (f g : List α → M) (u v : List α) :
    shuffleSum (fun w => f w + g w) u v = shuffleSum f u v + shuffleSum g u v :=
  List.sum_map_add
theorem shuffleSum_mul_left [Semiring R] (a : R) (f : List α → R) (u v : List α) :
    shuffleSum (fun w => a * f w) u v = a * shuffleSum f u v :=
  List.sum_map_mul_left _ _ _
theorem shuffleSum_mul_right [Semiring R] (f : List α → R) (a : R) (u v : List α) :
    shuffleSum (fun w => f w * a) u v = shuffleSum f u v * a :=
  List.sum_map_mul_right _ _ _
variable [Semiring R]
public structure IsShuffle (f : List α → R) : Prop where
  nil : f [] = 1
  shuffle (u v : List α) : shuffleSum f u v = f u * f v
theorem IsShuffle.map {f : List α → R} (hf : IsShuffle f)
    {S F : Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S] (g : F) :
    IsShuffle (fun w => g (f w)) where
  nil := by rw [hf.nil, map_one]
  shuffle u v := by rw [← map_shuffleSum, hf.shuffle, map_mul]
theorem IsShuffle.pull {f : List β → R} (hf : IsShuffle f) (g : α → β) :
    IsShuffle (fun w => f (w.map g)) where
  nil := hf.nil
  shuffle u v := by rw [← shuffleSum_map, hf.shuffle]
theorem IsShuffle.factorial_mul_replicate {f : List α → R} (hf : IsShuffle f) (a : α) (n : ℕ) :
    n.factorial * f (List.replicate n a) = f [a] ^ n := by
  induction n with
  | zero => simp [hf.nil]
  | succ n ih =>
    have h := hf.shuffle (List.replicate n a) (List.replicate 1 a)
    rw [shuffleSum_replicate, nsmul_eq_mul, Nat.choose_succ_self_right, List.replicate_one] at h
    rw [pow_succ, ← ih, Nat.factorial_succ, Nat.mul_comm, Nat.cast_mul, mul_assoc, h, mul_assoc]
end OAI.NumberTheory.Transcendence.Curves
end
end

-- Geo.Gauge.Basis
section
section
noncomputable section
open Function Matrix Module
open scoped TensorProduct Kronecker
variable {i : Type*} [DecidableEq i] [Fintype i]
variable {j : Type*} [DecidableEq j] [Fintype j]
variable {k : Type*} [DecidableEq k] [Fintype k]
variable {l : Type*} [DecidableEq l] [Fintype l]
section Ring
variable {R S : Type*} [CommRing R] [CommRing S]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {Q : Type*} [AddCommGroup Q] [Module R Q]
namespace LinearMap
variable (σ : R →+* S) (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (e : Basis l R Q)
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
public def toMatrixOver : Matrix j i S := (toMatrix b c f).map σ
omit [DecidableEq j] in
lemma toMatrixOver_apply (y : j) (x : i) :
    toMatrixOver σ b c f y x = σ (c.repr (f (b x)) y) := by
  rw [toMatrixOver, Matrix.map_apply, toMatrix_apply]
@[simp] lemma toMatrixOver_id :
    toMatrixOver σ b b LinearMap.id = 1 := by
  rw [toMatrixOver, toMatrix_id]
  exact Matrix.map_one _ (map_zero σ) (map_one σ)
omit [DecidableEq k] in
lemma toMatrixOver_comp :
    toMatrixOver σ b d (g ∘ₗ f) = toMatrixOver σ c d g * toMatrixOver σ b c f := by
  unfold toMatrixOver
  rw [toMatrix_comp b c d, Matrix.map_mul]
omit [DecidableEq j] in
lemma toMatrix_bc [Algebra R S] :
    toMatrix (b.baseChange S) (c.baseChange S) (f.baseChange S) =
      toMatrixOver (algebraMap R S) b c f := by
  ext y x
  rw [toMatrix_apply, Basis.baseChange_apply, baseChange_tmul,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, toMatrixOver_apply]
omit [DecidableEq l] in
lemma toMatrix_square_iff (f₁ : M →ₗ[R] N) (f₂ : N →ₗ[R] Q)
    (g₁ : M →ₗ[R] P) (g₂ : P →ₗ[R] Q) :
    toMatrix c e f₂ * toMatrix b c f₁ = toMatrix d e g₂ * toMatrix b d g₁ ↔
      ∀ x, f₂ (f₁ x) = g₂ (g₁ x) := by
  rw [← toMatrix_comp, ← toMatrix_comp, (toMatrix b e).injective.eq_iff]
  exact DFunLike.ext_iff
omit [DecidableEq j] in
lemma toMatrix_mulVec_equivFun (x : M) :
    toMatrix b c f *ᵥ b.equivFun x = c.equivFun (f x) :=
  toMatrix_mulVec_repr b c f x
omit [DecidableEq j] in
lemma toMatrix_equivFun_comp :
    (toMatrix b c f).mulVecLin ∘ₗ b.equivFun = c.equivFun.toLinearMap ∘ₗ f :=
  DFunLike.ext _ _ (toMatrix_mulVec_equivFun b c f)
omit [DecidableEq k] in
lemma exact_toMatrix_mulVec :
    Exact (toMatrix b c f).mulVec (toMatrix c d g).mulVec ↔ Exact f g :=
  Exact.iff_of_ladder_linearEquiv
    (toMatrix_equivFun_comp b c f) (toMatrix_equivFun_comp c d g)
omit [DecidableEq j] in
private lemma toMatrix_comp_equivFun :
    (toMatrix b c f).mulVec ∘ b.equivFun.toEquiv = c.equivFun.toEquiv ∘ f :=
  funext (toMatrix_mulVec_equivFun b c f)
omit [DecidableEq j] in
lemma injective_toMatrix_mulVec : Injective (toMatrix b c f).mulVec ↔ Injective f := by
  rw [← b.equivFun.toEquiv.injective_comp, toMatrix_comp_equivFun, Equiv.comp_injective]
omit [DecidableEq j] in
lemma surjective_toMatrix_mulVec : Surjective (toMatrix b c f).mulVec ↔ Surjective f := by
  rw [← b.equivFun.toEquiv.surjective_comp, toMatrix_comp_equivFun, Equiv.comp_surjective]
end LinearMap
namespace LinearEquiv
open LinearMap
variable (b : Basis i R M) (c : Basis i R N) (d : Basis i R P)
  (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P)
public def toGL : GL i R where
  val := toMatrix b c e.toLinearMap
  inv := toMatrix c b e.symm.toLinearMap
  val_inv := by rw [← toMatrix_comp]; simp [toMatrix_id]
  inv_val := by rw [← toMatrix_comp]; simp [toMatrix_id]
lemma val_toGL : (toGL b c e).val = toMatrix b c e.toLinearMap := rfl
@[simp] lemma toGL_refl : toGL b b (LinearEquiv.refl R M) = 1 :=
  Units.ext (toMatrix_id b)
@[simp] lemma toGL_symm : toGL c b e.symm = (toGL b c e)⁻¹ :=
  Units.ext rfl
lemma toGL_trans : toGL b d (e.trans e') = toGL c d e' * toGL b c e :=
  Units.ext (toMatrix_comp b c d e'.toLinearMap e.toLinearMap)
public def ofGL (u : GL i R) : M ≃ₗ[R] N :=
  .ofLinearMap (Matrix.toLin b c u.val) (Matrix.toLin c b u.inv)
    (by rw [← Matrix.toLin_mul, u.val_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, u.inv_val, Matrix.toLin_one])
@[simp] lemma toGL_ofGL (u : GL i R) : toGL b c (ofGL b c u) = u :=
  Units.ext (toMatrix_toLin b c u.val)
@[simp] lemma ofGL_toGL : ofGL b c (toGL b c e) = e :=
  LinearEquiv.toLinearMap_injective (Matrix.toLin_toMatrix b c e.toLinearMap)
end LinearEquiv
variable (S) [Algebra R S]
namespace TensorProduct
variable (R M N)
public def baseChangeTensor :
    ((S ⊗[R] M) ⊗[S] (S ⊗[R] N)) ≃ₗ[S] S ⊗[R] (M ⊗[R] N) :=
  AlgebraTensorModule.tensorTensorTensorComm R R S S S M S N ≪≫ₗ
    AlgebraTensorModule.congr (TensorProduct.lid S S) (.refl R _)
variable {S M N}
@[simp] lemma baseChangeTensor_tmul (s t : S) (m : M) (n : N) :
    baseChangeTensor R S M N ((s ⊗ₜ[R] m) ⊗ₜ[S] (t ⊗ₜ[R] n)) =
      (s * t) ⊗ₜ[R] (m ⊗ₜ[R] n) :=
  rfl
end TensorProduct
namespace LinearMap
variable (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (μ : M →ₗ[R] N →ₗ[R] P)
public def baseChange₂ :
    (S ⊗[R] M) →ₗ[S] (S ⊗[R] N) →ₗ[S] (S ⊗[R] P) :=
  TensorProduct.curry
    ((TensorProduct.lift μ).baseChange S ∘ₗ TensorProduct.baseChangeTensor R S M N)
@[simp] lemma baseChange₂_tmul (s t : S) (m : M) (n : N) :
    baseChange₂ S μ (s ⊗ₜ[R] m) (t ⊗ₜ[R] n) = (s * t) ⊗ₜ[R] μ m n :=
  rfl
lemma lift_baseChange₂ :
    TensorProduct.lift (baseChange₂ S μ) =
      (TensorProduct.lift μ).baseChange S ∘ₗ TensorProduct.baseChangeTensor R S M N :=
  TensorProduct.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)
omit [DecidableEq k] in
lemma toMatrix_lift_bc :
    toMatrix ((b.baseChange S).tensorProduct (c.baseChange S)) (d.baseChange S)
        (TensorProduct.lift (baseChange₂ S μ)) =
      toMatrixOver (algebraMap R S) (b.tensorProduct c) d (TensorProduct.lift μ) := by
  ext z ⟨x, y⟩
  rw [toMatrix_apply, Basis.tensorProduct_apply, TensorProduct.lift.tmul,
    Basis.baseChange_apply, Basis.baseChange_apply, baseChange₂_tmul, mul_one,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, toMatrixOver_apply,
    Basis.tensorProduct_apply, TensorProduct.lift.tmul]
variable {M' : Type*} [AddCommGroup M'] [Module R M']
variable {N' : Type*} [AddCommGroup N'] [Module R N']
variable {P' : Type*} [AddCommGroup P'] [Module R P']
variable {i' : Type*} [DecidableEq i'] [Fintype i']
variable {j' : Type*} [DecidableEq j'] [Fintype j']
variable {k' : Type*} [DecidableEq k'] [Fintype k']
omit [DecidableEq k'] in
lemma toMatrix_bilinear_square_iff
    (b' : Basis i' R M') (c' : Basis j' R N') (d' : Basis k' R P')
    (μ' : M' →ₗ[R] N' →ₗ[R] P')
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : P →ₗ[R] P') :
    toMatrix d d' h * toMatrix (b.tensorProduct c) d (TensorProduct.lift μ) =
      toMatrix (b'.tensorProduct c') d' (TensorProduct.lift μ') *
        (toMatrix b b' f ⊗ₖ toMatrix c c' g) ↔
    ∀ x y, h (μ x y) = μ' (f x) (g y) := by
  have hm : toMatrix b b' f ⊗ₖ toMatrix c c' g =
      toMatrix (b.tensorProduct c) (b'.tensorProduct c') (TensorProduct.map f g) :=
    (TensorProduct.toMatrix_map ..).symm
  rw [hm, toMatrix_square_iff]
  constructor
  · intro hf x y
    simpa only [TensorProduct.map_tmul, TensorProduct.lift.tmul] using hf (x ⊗ₜ y)
  · intro hf z
    induction z with
    | zero => simp
    | tmul => rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hf]
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
end LinearMap
end Ring
namespace LinearMap
variable {R S : Type*} [Field R] [Field S]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable (σ : R →+* S) (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
omit [DecidableEq k] in
lemma exact_toMatrixOver_mulVec :
    Exact (toMatrixOver σ b c f).mulVec (toMatrixOver σ c d g).mulVec ↔ Exact f g := by
  let := σ.toAlgebra
  change Exact (toMatrixOver (algebraMap R S) b c f).mulVec
    (toMatrixOver (algebraMap R S) c d g).mulVec ↔ _
  rw [← toMatrix_bc, ← toMatrix_bc, exact_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact ..
omit [DecidableEq j] in
lemma injective_toMatrixOver_mulVec :
    Injective (toMatrixOver σ b c f).mulVec ↔ Injective f := by
  let := σ.toAlgebra
  change Injective (toMatrixOver (algebraMap R S) b c f).mulVec ↔ _
  rw [← toMatrix_bc, injective_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_injective_iff_injective ..
omit [DecidableEq j] in
lemma surjective_toMatrixOver_mulVec :
    Surjective (toMatrixOver σ b c f).mulVec ↔ Surjective f := by
  let := σ.toAlgebra
  change Surjective (toMatrixOver (algebraMap R S) b c f).mulVec ↔ _
  rw [← toMatrix_bc, surjective_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_surjective_iff_surjective ..
omit [DecidableEq j] in
lemma bijective_toMatrixOver_mulVec :
    Bijective (toMatrixOver σ b c f).mulVec ↔ Bijective f :=
  and_congr (injective_toMatrixOver_mulVec ..) (surjective_toMatrixOver_mulVec ..)
end LinearMap
end
end
end

-- Shared.Matrix.BlockUnitriangular
section
section
namespace Matrix
variable {m n α β R S : Type*}
public def BlockStrictTriangular [Zero R] [Preorder α] (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0
public def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1 : Matrix m m R) i j
section Depth
variable [Preorder α]
open scoped Classical in
public noncomputable def blockDepth [Fintype m] (b : m → α) (i : m) : ℕ :=
  Finset.card {j | b j < b i}
theorem blockDepth_lt_card [Fintype m] (b : m → α) (i : m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
theorem blockDepth_lt [Fintype m] {b : m → α} {i j : m} (h : b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2
end Depth
section Strict
variable {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockStrictTriangular_zero [Preorder α] [Zero R] :
    BlockStrictTriangular (0 : Matrix m m R) b := fun _ _ _ => rfl
namespace BlockStrictTriangular
section
variable [Preorder α] [Zero R]
theorem lt (h : M.BlockStrictTriangular b) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)
theorem blockTriangular (h : M.BlockStrictTriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockStrictTriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockStrictTriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockStrictTriangular b) :
    M.transpose.BlockStrictTriangular (OrderDual.toDual ∘ b) := fun _ _ hij => h hij
protected theorem submatrix (h : M.BlockStrictTriangular b) (f : n → m) :
    (M.submatrix f f).BlockStrictTriangular (b ∘ f) := fun _ _ hij => h hij
protected theorem map [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S]
    (h : M.BlockStrictTriangular b) (f : F) : (M.map f).BlockStrictTriangular b :=
  fun _ _ hij => by rw [map_apply, h hij, map_zero]
protected theorem smul [SMulZeroClass S R] (h : M.BlockStrictTriangular b) (a : S) :
    (a • M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [smul_apply, h hij, smul_zero]
end
protected theorem add [Preorder α] [AddZeroClass R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
protected theorem neg [Preorder α] [NegZeroClass R] (h : M.BlockStrictTriangular b) :
    (-M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [neg_apply, h hij, neg_zero]
protected theorem sub [Preorder α] [SubNegZeroMonoid R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M - N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [sub_apply, h hij, k hij, sub_eq_add_neg, neg_zero, add_zero]
protected theorem sum {ι : Type*} [Preorder α] [AddCommMonoid R] {s : Finset ι}
    {f : ι → Matrix m m R} (h : ∀ i ∈ s, (f i).BlockStrictTriangular b) :
    (∑ i ∈ s, f i).BlockStrictTriangular b := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij
section
variable [Fintype m] [NonUnitalNonAssocSemiring R]
theorem mul_of_le [Preorder α] (h : M.BlockStrictTriangular b)
    (k : ∀ ⦃i j⦄, N i j ≠ 0 → b i ≤ b j) :
    (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  exact hij ((h.lt (left_ne_zero_of_mul hne)).trans_le (k (right_ne_zero_of_mul hne)))
protected theorem mul [Preorder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => (k.lt hn).le
theorem mul_blockTriangular [LinearOrder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => le_of_not_gt fun hij => hn (k hij)
theorem blockTriangular_mul [LinearOrder α] (h : N.BlockStrictTriangular b)
    (k : M.BlockTriangular b) : (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  have hm : b i ≤ b l := le_of_not_gt fun hi => left_ne_zero_of_mul hne (k hi)
  exact hij (hm.trans_lt (h.lt (right_ne_zero_of_mul hne)))
end
variable [DecidableEq m] [Preorder α] [Fintype m] [Semiring R]
protected theorem pow (h : M.BlockStrictTriangular b) (k : ℕ) :
    (M ^ (k+1)).BlockStrictTriangular b := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem depth_add_length_le {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hne : l.prod i j ≠ 0) :
    blockDepth b i + l.length ≤ blockDepth b j := by
  induction l generalizing i with
  | nil =>
    simp [one_apply] at hne
    obtain ⟨rfl, _⟩ := hne
    simp
  | cons M l ih =>
    rw [List.prod_cons, mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi := blockDepth_lt ((h M List.mem_cons_self).lt (left_ne_zero_of_mul hk))
    have hj := ih (fun N hn => h _ (List.mem_cons_of_mem _ hn)) (right_ne_zero_of_mul hk)
    rw [List.length_cons]
    omega
theorem prod_eq_zero {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hlen : Fintype.card m ≤ l.length) : l.prod = 0 := by
  ext i j
  rw [zero_apply]
  by_contra hne
  exact (blockDepth_lt_card b j).not_ge
    (hlen.trans (le_add_self.trans (depth_add_length_le h hne)))
theorem pow_card_eq_zero (h : M.BlockStrictTriangular b) :
    M ^ Fintype.card m = 0 := by
  rw [← List.prod_replicate]
  exact prod_eq_zero (b := b) (by simpa using fun _ => h) (by simp)
theorem isNilpotent (h : M.BlockStrictTriangular b) : IsNilpotent M :=
  ⟨_, h.pow_card_eq_zero⟩
end BlockStrictTriangular
end Strict
section Unit
variable [DecidableEq m] [Preorder α] {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockUnitriangular_one [Zero R] [One R] :
    BlockUnitriangular (1 : Matrix m m R) b := fun _ _ _ => rfl
theorem blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular, BlockStrictTriangular, sub_apply, sub_eq_zero]
namespace BlockUnitriangular
theorem sub_one [AddGroup R] [One R] (h : M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h
section
variable [Zero R] [One R]
protected theorem diag (h : M.BlockUnitriangular b) (i : m) : M i i = 1 := by
  rw [h (lt_irrefl _), one_apply_eq]
theorem eq_zero (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : ¬ b i < b j) : M i j = 0 := by
  rw [h hij, one_apply_ne hne]
theorem lt (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h.eq_zero hne hb)
theorem le (h : M.BlockUnitriangular b) (hij : M i j ≠ 0) : b i ≤ b j := by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h.lt hne hij).le
theorem mk (hd : ∀ i, M i i = 1) (hlt : ∀ ⦃i j⦄, i ≠ j → M i j ≠ 0 → b i < b j) :
    M.BlockUnitriangular b := by
  intro i j hij
  rw [one_apply]
  split_ifs with hij'
  · subst j; exact hd _
  · exact of_not_not fun h => hij (hlt hij' h)
theorem blockTriangular (h : M.BlockUnitriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h.eq_zero (fun e => hij.ne' (congrArg b e)) hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockUnitriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockUnitriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockUnitriangular b) :
    M.transpose.BlockUnitriangular (OrderDual.toDual ∘ b) :=
  mk h.diag fun _ _ hne hij => h.lt hne.symm hij
protected theorem submatrix [DecidableEq n] (h : M.BlockUnitriangular b)
    {f : n → m} (hf : Function.Injective f) :
    (M.submatrix f f).BlockUnitriangular (b ∘ f) :=
  mk (fun _ => h.diag _) fun _ _ hne hij => h.lt (hf.ne hne) hij
protected theorem map [Zero S] [One S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S]
    (h : M.BlockUnitriangular b) (f : F) : (M.map f).BlockUnitriangular b := by
  intro i j hij
  rw [map_apply, h hij, one_apply, one_apply]
  split <;> simp
protected theorem fromBlocks [DecidableEq n] {c : n → α} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M.fromBlocks 0 0 P).BlockUnitriangular (Sum.elim b c) := by
  rintro (i|i) (j|j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
  · simp [h hij, one_apply]
  · simp
  · simp
  · simp [k hij, one_apply]
end
open scoped Kronecker in
protected theorem kronecker [DecidableEq n] [Preorder β] [MulZeroOneClass R]
    {c : n → β} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M ⊗ₖ P).BlockUnitriangular (Prod.map b c) := by
  refine mk (by simp [kroneckerMap_apply, h.diag, k.diag]) ?_
  rintro ⟨i,j⟩ ⟨l,p⟩ hne hij
  have hM : M i l ≠ 0 := left_ne_zero_of_mul hij
  have hP : P j p ≠ 0 := right_ne_zero_of_mul hij
  refine lt_of_le_not_ge ⟨h.le hM, k.le hP⟩ fun hle => hne (Prod.ext ?_ ?_)
  · exact of_not_not fun hn => (h.lt hn hM).not_ge hle.1
  · exact of_not_not fun hn => (k.lt hn hP).not_ge hle.2
theorem add [AddZeroClass R] [One R] (h : M.BlockUnitriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockUnitriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
variable [Fintype m]
protected theorem mul [NonAssocSemiring R] (h : M.BlockUnitriangular b)
    (k : N.BlockUnitriangular b) : (M * N).BlockUnitriangular b := by
  intro i j hij
  rw [mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag, k hij, one_mul]
  intro l _ hne
  by_contra hn
  exact hij ((h.lt hne.symm (left_ne_zero_of_mul hn)).trans_le (k.le (right_ne_zero_of_mul hn)))
protected theorem pow [Semiring R] (h : M.BlockUnitriangular b) (k : ℕ) :
    (M ^ k).BlockUnitriangular b := by
  induction k with
  | zero => rw [pow_zero]; exact blockUnitriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul h
protected theorem list_prod [Semiring R] {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockUnitriangular b) : l.prod.BlockUnitriangular b := by
  induction l with
  | nil => exact blockUnitriangular_one
  | cons M l ih =>
    simp only [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)
section
variable [Ring R]
theorem isUnit (h : M.BlockUnitriangular b) : IsUnit M := by
  simpa using h.sub_one.isNilpotent.isUnit_one_add
theorem left_inverse_eq (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N = ∑ i ∈ Finset.range (Fintype.card m + 1), (1 - M) ^ i := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  have he := mul_neg_geom_sum (1 - M) (Fintype.card m + 1)
  rw [sub_sub_cancel, pow_succ, hw.pow_card_eq_zero, zero_mul, sub_zero] at he
  exact left_inv_eq_right_inv k he
theorem left_inverse (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N.BlockUnitriangular b := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  rw [h.left_inverse_eq k, Finset.sum_range_succ', pow_zero, add_comm]
  exact blockUnitriangular_one.add (.sum fun i _ => hw.pow i)
end
variable [CommRing R]
protected theorem det (h : M.BlockUnitriangular b) : M.det = 1 := by
  have h' := h.mono (@blockDepth_lt _ _ _ _ b)
  rw [h'.blockTriangular.det]
  apply Finset.prod_eq_one
  intro a _
  have he : M.toSquareBlock (blockDepth b) a = 1 := by
    ext i j
    have hb : blockDepth b i = blockDepth b j := i.prop.trans j.prop.symm
    change M i j = _
    simp only [h' (not_lt_of_ge hb.ge), one_apply, Subtype.val_inj]
  rw [he, det_one]
theorem inv_mul (h : M.BlockUnitriangular b) : M⁻¹ * M = 1 := nonsing_inv_mul _ (by simp [h.det])
theorem mul_inv (h : M.BlockUnitriangular b) : M * M⁻¹ = 1 := mul_nonsing_inv _ (by simp [h.det])
protected theorem inv (h : M.BlockUnitriangular b) : M⁻¹.BlockUnitriangular b :=
  h.left_inverse h.inv_mul
protected theorem conj [LinearOrder β] {c : m → β} (h : M.BlockUnitriangular c)
    (k : N.BlockTriangular c) (hu : IsUnit N) :
    (N * M * N⁻¹).BlockUnitriangular c := by
  let := hu.invertible
  have hinv := blockTriangular_inv_of_blockTriangular k
  rw [blockUnitriangular_iff]
  simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, mul_inv_of_invertible] using
    (h.sub_one.blockTriangular_mul k).mul_blockTriangular hinv
end BlockUnitriangular
end Unit
end Matrix
end
end

-- Geo.Topos.OverSite
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {Z : ι → C} {X : C} {P : MorphismProperty C}
public structure OverPoint (Z : ι → C) (X : C) where
  idx : ι
  hom : Z idx ⟶ X
public structure OverChart (P : MorphismProperty C) (X : C) where
  left : C
  hom : left ⟶ X
  prop : P hom
namespace OverChart
public structure Hom (U V : OverChart P X) where
  left : U.left ⟶ V.left
  w : (left ≫ V.hom) = U.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverChart.Hom.ext.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_su0} P X} {x y : OAI.NumberTheory.Transcendence.OverChart.Hom.{_su0} U V} : Eq.{1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} x) (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} y) → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.OverChart.Hom.ext_iff.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_su0} P X} {x y : OAI.NumberTheory.Transcendence.OverChart.Hom.{_su0} U V} : Eq.{1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} x) (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} y) := by cases x; cases y; simp
public instance : Category (OverChart P X) where
  Hom := Hom
  id U := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨(f.left ≫ g.left), by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)
@[simp] theorem id_left (U : OverChart P X) : Hom.left (𝟙 U) = 𝟙 _ := rfl
@[simp] theorem comp_left {U V W : OverChart P X} (f : U ⟶ V) (g : V ⟶ W) :
    ((f ≫ g)).left = (f.left ≫ g.left) := rfl
theorem ext {U V : OverChart P X} (f g : U ⟶ V) (h : f.left = g.left) : f = g :=
  Hom.ext h
@[simp] theorem _simp_43aa_w_1.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_su0} P X} (self : OAI.NumberTheory.Transcendence.OverChart.Hom.{_su0} U V), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} self) (OAI.NumberTheory.Transcendence.OverChart.hom.{_su0} V)) (OAI.NumberTheory.Transcendence.OverChart.hom.{_su0} U) := @_root_.OAI.NumberTheory.Transcendence.OverChart.Hom.w.{_su0}
@[simp] theorem Hom.w_assoc.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {X : C} {P : CategoryTheory.MorphismProperty.{0, _su0} C} {U V : OAI.NumberTheory.Transcendence.OverChart.{_su0} P X} (self : OAI.NumberTheory.Transcendence.OverChart.Hom.{_su0} U V) {Z : C} (h : Quiver.Hom.{0, _su0} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{_su0} self) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverChart.hom.{_su0} V) h)) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverChart.hom.{_su0} U) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverChart.Hom.w]
end OverChart
namespace OverPoint
public abbrev push {Y : C} (p : OverPoint Z X) (f : X ⟶ Y) : OverPoint Z Y :=
  ⟨p.idx, (p.hom ≫ f)⟩
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.push_idx.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} (p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X) (f : Quiver.Hom.{0, _su0} X Y), Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.OverPoint.idx.{_su0} (OAI.NumberTheory.Transcendence.OverPoint.push.{_su0} p f)) (OAI.NumberTheory.Transcendence.OverPoint.idx.{_su0} p) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.push_hom.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} (p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X) (f : Quiver.Hom.{0, _su0} X Y), Eq.{1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{_su0} (OAI.NumberTheory.Transcendence.OverPoint.push.{_su0} p f)) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverPoint.hom.{_su0} p) f) := by intros; rfl
@[simp] theorem push_id (p : OverPoint Z X) : p.push (𝟙 _) = p := by
  simp [push]
@[simp] theorem push_comp (p : OverPoint Z X) {Y W : C} (f : X ⟶ Y) (g : Y ⟶ W) :
    p.push ((f ≫ g)) = (p.push f).push g := by
  simp [push]
public structure Lift {Y : C} (p : OverPoint Z X) (f : Y ⟶ X) where
  hom : Z p.idx ⟶ Y
  fac : (hom ≫ f) = p.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.ext_iff.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} {x y : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_su0} p f} : Eq.{1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} x) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.ext.{_su0} {C : Type _su0} {inst : CategoryTheory.Category.{0, _su0} C} {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} {x y : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_su0} p f} : Eq.{1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} x) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} y) → Eq.{1} x y := by cases x; cases y; intros; simp_all
@[simp] theorem _simp_43aa_fac_2.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} (self : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_su0} p f), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} self) f) (OAI.NumberTheory.Transcendence.OverPoint.hom.{_su0} p) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.fac.{_su0}
@[simp] theorem Lift.fac_assoc.{_su0} : ∀ {C : Type _su0} [inst : CategoryTheory.Category.{0, _su0} C] {ι : Type _su0} {Z : ι → C} {X Y : C} {p : OAI.NumberTheory.Transcendence.OverPoint.{_su0} Z X} {f : Quiver.Hom.{0, _su0} Y X} (self : OAI.NumberTheory.Transcendence.OverPoint.Lift.{_su0} p f) {Z_1 : C} (h : Quiver.Hom.{0, _su0} X Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{_su0} self) (CategoryTheory.CategoryStruct.comp.{0, _su0} f h)) (CategoryTheory.CategoryStruct.comp.{0, _su0} (OAI.NumberTheory.Transcendence.OverPoint.hom.{_su0} p) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.fac]
public def Lift.res {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom) (f : U ⟶ V) :
    p.Lift V.hom :=
  ⟨(x.hom ≫ f.left), by simp⟩
end OverPoint
variable [HasPullbacks C] [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P]
theorem OverPoint.refineEqual {U V : OverChart P X} (f g : U ⟶ V) {p : OverPoint Z X}
    (x : p.Lift U.hom) (h : x.res f = x.res g) :
    ∃ (W : OverChart P X) (z : p.Lift W.hom) (i : W ⟶ U),
      z.res i = x ∧ (i ≫ f) = (i ≫ g) := by
  let d : _ ⟶ pullback V.hom V.hom := pullback.lift (𝟙 _) (𝟙 _) rfl
  have hd : P d := by
    apply P.of_postcomp (W' := P) d (pullback.fst _ _)
      (MorphismProperty.pullback_fst _ _ V.prop)
    simpa [d, pullback.lift_fst] using P.id_mem V.left
  let a := pullback.lift f.left g.left (f.w.trans g.w.symm)
  let W : OverChart P X :=
    ⟨_, (pullback.fst a d ≫ U.hom),
      P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ hd) U.prop⟩
  let i : W ⟶ U := ⟨pullback.fst a d, rfl⟩
  have hx : (x.hom ≫ a) = (((x.hom ≫ f.left)) ≫ d) := by
    apply pullback.hom_ext
    · simp [a,d, pullback.lift_fst]
    · simp [a,d, pullback.lift_snd]
      exact congrArg OverPoint.Lift.hom h.symm
  refine ⟨W, ⟨pullback.lift _ _ hx,
    by simp [W, pullback.lift_fst_assoc]⟩, i, OverPoint.Lift.ext (pullback.lift_fst ..), OverChart.ext _ _ ?_⟩
  change (pullback.fst a d ≫ f.left) = (_ ≫ g.left)
  trans pullback.snd a d
  · simpa [a,d,pullback.lift_fst] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.fst _ _))
  · symm
    simpa [a,d,pullback.lift_snd] using
      (pullback.condition_assoc (f := a) (g := d) (pullback.snd _ _))
public abbrev OverSite (P : MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P] (Z : ι → C) (X : C) : Site where
  Obj := OverChart P X
  pt := OverPoint Z X
  ptOver U p := p.Lift U.hom
  map f _ x := x.res f
  map_id _ _ := OverPoint.Lift.ext (Category.comp_id _)
  map_comp f g _ _ := OverPoint.Lift.ext (Category.assoc _ f.left g.left).symm
  inhabited p := ⟨⟨X, 𝟙 _, P.id_mem _⟩, ⟨⟨p.hom, Category.comp_id _⟩⟩⟩
  refine_pair {p U V} x y := by
    let W : OverChart P X :=
      ⟨_, (pullback.fst U.hom V.hom ≫ U.hom),
        P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ V.prop) U.prop⟩
    exact ⟨W, ⟨pullback.lift x.hom y.hom (x.fac.trans y.fac.symm), by simp [W, pullback.lift_fst_assoc]⟩,
      ⟨pullback.fst .., rfl⟩, ⟨pullback.snd .., pullback.condition.symm⟩,
      OverPoint.Lift.ext (pullback.lift_fst ..), OverPoint.Lift.ext (pullback.lift_snd ..)⟩
  refine_eq f g _ x h := OverPoint.refineEqual f g x h
end OAI.NumberTheory.Transcendence
end
end

-- Curves.Paths.TWordsTopology
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Series
variable {α β R S : Type*} {b c : Bound} {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y]
section
variable [TopologicalSpace R]
public instance : TopologicalSpace (Series R α b) := .induced coeff inferInstance
public def coeffHomeomorph : Series R α b ≃ₜ (BWord α b → R) where
  __ := coeffEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
theorem continuous_coeff : Continuous (coeff : Series R α b → _) :=
  continuous_induced_dom
theorem continuous_get [Zero R] (l : List α) :
    Continuous (fun f : Series R α b => f l) := by
  by_cases h : b.Allows l.length
  · simp only [get, dif_pos h]
    exact (continuous_apply _).comp continuous_coeff
  · simp only [apply_long _ h]; exact continuous_const
theorem continuous_iff [Zero R] {f : Y → Series R α b} :
    Continuous f ↔ ∀ l : List α, b.Allows l.length → Continuous (fun y => f y l) := by
  refine ⟨fun h l _ => (continuous_get l).comp h,
    fun h => continuous_induced_rng.mpr (continuous_pi fun w => ?_)⟩
  simpa [Function.comp_def] using h w w.isLe
public instance [T2Space R] : T2Space (Series R α b) :=
  coeffHomeomorph.symm.t2Space
public instance [CompactSpace R] : CompactSpace (Series R α b) :=
  coeffHomeomorph.symm.compactSpace
public instance [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (Series R α b) :=
  coeffHomeomorph.symm.totallyDisconnectedSpace
public instance [DiscreteTopology R] [Finite α] : DiscreteTopology (TWords R α n) :=
  coeffHomeomorph.symm.discreteTopology
public instance [Add R] [ContinuousAdd R] : ContinuousAdd (Series R α b) where
  continuous_add := continuous_induced_rng.mpr
    ((continuous_coeff.comp continuous_fst).add (continuous_coeff.comp continuous_snd))
public instance [Neg R] [ContinuousNeg R] : ContinuousNeg (Series R α b) where
  continuous_neg := continuous_induced_rng.mpr continuous_coeff.neg
public instance [AddCommGroup R] [IsTopologicalAddGroup R] :
    IsTopologicalAddGroup (Series R α b) := ⟨⟩
public instance [TopologicalSpace S] [SMul S R] [ContinuousSMul S R] :
    ContinuousSMul S (Series R α b) where
  continuous_smul := continuous_induced_rng.mpr
    (continuous_fst.smul (continuous_coeff.comp continuous_snd))
public instance [SMul S R] [ContinuousConstSMul S R] :
    ContinuousConstSMul S (Series R α b) where
  continuous_const_smul s := continuous_induced_rng.mpr (continuous_coeff.const_smul s)
public instance [Semiring R] [IsTopologicalSemiring R] :
    IsTopologicalSemiring (Series R α b) where
  continuous_mul := by
    refine continuous_iff.mpr fun l h => ?_
    simp only [mul_apply _ _ h]
    exact continuous_finset_sum _ fun p _ => ((continuous_get p.1).comp continuous_fst).mul ((continuous_get p.2).comp continuous_snd)
public instance [Ring R] [IsTopologicalRing R] :
    IsTopologicalRing (Series R α b) := ⟨⟩
theorem continuous_of :
    Continuous (of : (List α → R) → Series R α b) :=
  continuous_induced_rng.mpr (continuous_pi fun w => continuous_apply w.val)
theorem continuous_aug [CommSemiring R] :
    Continuous (aug : Series R α b → R) := continuous_get []
theorem continuous_trunc [CommSemiring R] (h : b ≤ c) :
    Continuous (trunc h : Series R α c → _) := continuous_iff.mpr fun l hl => by
  simp only [trunc_apply _ _ hl]
  exact continuous_get _
theorem continuous_map [Semiring R] [Semiring S] [TopologicalSpace S]
    {φ : R →+* S} (h : Continuous φ) : Continuous (map φ : Series R α b → _) := by
  rw [continuous_iff]; intro l _
  simp only [map_apply]
  exact h.comp (continuous_get _)
theorem continuous_iff_trunc [CommSemiring R] {f : Y → Series R α b} :
    Continuous f ↔ ∀ n (h : Bound.fin n ≤ b), Continuous (fun y => trunc h (f y)) := by
  refine ⟨fun hf _ h => (continuous_trunc h).comp hf, fun hf =>
    continuous_iff.mpr fun l hl => ?_⟩
  simpa [Function.comp_def] using
    (continuous_get l).comp (hf _ (Bound.fin_le.mpr hl))
theorem continuous_linear_family [Semiring R] [Finite α]
    {M : Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M]
    {f : Y → TWords R α n} (hf : Continuous f)
    (g : Y → TWords R α n →ₗ[R] M)
    (hg : ∀ l : List α, l.length ≤ n → Continuous (fun y => g y (W l))) :
    Continuous (fun y => g y (f y)) := by
  have he y : g y (f y) = ∑ w : Word α n, f y w • g y (W w) := by
    conv_lhs => rw [← sum_W (f y)]
    simp only [map_sum, map_smul]
  simp only [he]
  exact continuous_finsetSum _ fun w _ => ((continuous_get _).comp hf).smul (hg _ w.isLe)
theorem continuous_linear [Semiring R] [Finite α]
    {M : Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M] (g : TWords R α n →ₗ[R] M) :
    Continuous g := continuous_linear_family continuous_id (fun _ => g) (by intros; fun_prop)
theorem continuous_eval_family [CommSemiring R] [Finite α]
    [Semiring S] [Algebra R S] [TopologicalSpace S] [IsTopologicalSemiring S]
    [ContinuousSMul R S]
    {f : Y → TWords R α n} (hf : Continuous f)
    {x : Y → α → S} (hx : Continuous x)
    (hz : ∀ y (l : List α), n < l.length → (l.map (x y)).prod = 0) :
    Continuous (fun y => eval (x y) (hz y) (f y)) := by
  refine continuous_linear_family hf (fun y => (eval (x y) (hz y)).toLinearMap) ?_
  intro l _
  simp only [AlgHom.toLinearMap_apply, eval_W]
  fun_prop
theorem continuous_subst [CommSemiring R] [IsTopologicalSemiring R] [Finite α]
    {f : Y → Series R α b} (hf : Continuous f)
    {x : Y → α → Series R β b} (hx : Continuous x)
    (hz : ∀ y i, aug (x y i) = 0) :
    Continuous (fun y => subst (x y) (hz y) (f y)) := by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [trunc_subst, subst_fin]
  exact continuous_eval_family ((continuous_trunc _).comp hf)
    (continuous_pi fun i => (continuous_trunc _).comp ((continuous_apply i).comp hx)) _
section
variable [CommRing R] [IsTopologicalRing R]
theorem continuous_inverse_of_aug_one {f : Y → Series R α b} (hf : Continuous f)
    (ha : ∀ y, aug (f y) = 1) : Continuous (fun y => Ring.inverse (f y)) := by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp [inverse_eq_sum, ha]
  exact continuous_finset_sum _ fun i _ => (continuous_const.sub ((continuous_trunc h).comp hf)).pow i
public instance : IsTopologicalGroup (principal R α b) where
  continuous_inv := continuous_induced_rng.mpr
    (continuous_inverse_of_aug_one continuous_subtype_val (fun y => y.property))
end
public instance [CommRing R] [CompactSpace R] [T2Space R] : CompactSpace (principal R α b) :=
  isCompact_iff_compactSpace.mp (isClosed_eq continuous_aug continuous_const).isCompact
end
public instance [UniformSpace R] : UniformSpace (Series R α b) :=
  UniformSpace.comap coeff inferInstance
public instance [UniformSpace R] [CompleteSpace R] : CompleteSpace (Series R α b) := by
  apply IsUniformInducing.completeSpace
    (f := (coeff : Series R α b → _)) ⟨rfl⟩
  change IsComplete (Set.range (coeffEquiv : Series R α b ≃ _))
  rw [Set.range_eq_univ.mpr coeffEquiv.surjective]
  exact isClosed_univ.isComplete
end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

-- Deep.ProjectiveLine.Global
section
section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}
variable {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
lemma Scheme.Hom.comp_appTop_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z : Γ(Z, ⊤)) :
    ((f ≫ g)).appTop z = f.appTop (g.appTop z) := rfl
lemma Scheme.Hom.id_appTop_apply (x : Γ(X, ⊤)) :
    (𝟙 X :).appTop x = x := rfl
namespace Sp
@[simp] lemma appTop_map_global (f : R →+* S) (r : R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r
@[simp] lemma global_symm_appTop_map (f : R →+* S) (x : Γ(Sp R, ⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x
public def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))
lemma adj_apply (f : X ⟶ Sp R) (r : R) : adj f r = f.appTop (global r) := rfl
lemma adj_symm_eq (f : R →+* Γ(X, ⊤)) :
    adj.symm f = (X.toSpecΓ ≫ map f) := rfl
@[simp] lemma adj_id (r : R) : adj (𝟙 (Sp R)) r = global r := rfl
@[simp] lemma adj_symm_appTop (f : R →+* Γ(X, ⊤)) (r : R) :
    (adj.symm f).appTop (global r) = f r := by
  rw [← adj_apply, Equiv.apply_symm_apply]
@[simp] lemma adj_map (f : R →+* S) (r : R) :
    adj (map f) r = global (f r) := by
  rw [adj_apply, appTop_map_global]
lemma adj_comp (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    adj ((f ≫ g)) r = f.appTop (adj g r) := rfl
@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj ((f ≫ map g)) r = adj f (g r) := by
  rw [adj_comp, adj_map, adj_apply]
@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply, adj_symm_eq, map_id]
  exact (Category.comp_id X.toSpecΓ).symm
lemma adj_pre (f : Sp S ⟶ Sp R) (r : R) :
    adj f r = global (pre f r) := by
  rw [← adj_map, map_pre]
end Sp
namespace Scheme.pt
public def evalΓ (x : X.pt A) : Γ(X, ⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom
lemma evalΓ_def (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s) := rfl
lemma global_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _
@[simp] lemma evalΓ_map (x : X.pt A) (f : A →+* B) (s : Γ(X, ⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)
lemma evalΓ_pt (f : X ⟶ Y) (x : X.pt A) (s : Γ(Y, ⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s) := rfl
@[simp] lemma evalΓ_global (x : (Sp R).pt A) (r : R) :
    x.evalΓ (Sp.global r) = x.toRingHom r := by
  rw [evalΓ_def, ← Sp.adj_apply, Sp.adj_pre, RingEquiv.symm_apply_apply]
  rfl
@[simp] lemma evalΓ_adj (x : X.pt A) (f : X ⟶ Sp R) (r : R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r := by
  rw [Sp.adj_apply, ← evalΓ_pt, evalΓ_global]
@[simp] lemma toRingHom_pt_toSpecΓ (x : X.pt A) :
    toRingHom (R := Γ(X, ⊤)) (X.toSpecΓ.pt x) = x.evalΓ := by
  ext s
  rw [← evalΓ_adj, Sp.adj_toSpecΓ, RingHom.id_apply]
variable [IsLocalRing A]
@[simp] lemma evalΓ_ptOs (x : X) (s : Γ(X, ⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s := by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R := Γ(X, ⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)
lemma evalOs'_germOs_top (x : X.pt A) (y : X) (h : x.support = y) (s : Γ(X, ⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s := by
  rw [← evalΓ_ptOs, ← evalΓ_map, ptOs_map_evalOs']
lemma evalOs_germOs_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.evalOs (X.germOs ⊤ _ trivial s) = x.evalΓ s :=
  x.evalOs'_germOs_top _ rfl _
lemma eval_rawOf_top (x : X.pt A) (s : Γ(X, ⊤)) :
    x.eval (X.rawOf ⊤ s) = x.evalΓ s := by
  rw [eval_def, X.rawOf_apply s trivial, evalOs_germOs_top]
lemma support_basicOpen_iff_evalΓ (x : X.pt A) (s : Γ(X, ⊤)) :
    x.support ∈ X.basicOpen s ↔ IsUnit (x.evalΓ s) := by
  rw [← x.evalOs_germOs_top, isUnit_map_iff]
  exact X.mem_basicOpen_top _ _
end Scheme.pt
lemma Scheme.Hom.germOs_adj (f : X ⟶ Sp R) (r : R) (x : X) :
    X.germOs ⊤ x trivial (Sp.adj f r) = f.spCoord r x := by
  rw [← pt.evalΓ_ptOs, pt.evalΓ_adj, spCoord_apply]
lemma Scheme.Hom.rawOf_adj (f : X ⟶ Sp R) (r : R) :
    X.rawOf ⊤ (Sp.adj f r) = f.spCoord r := by
  funext x
  rw [X.rawOf_apply (Sp.adj f r) trivial, germOs_adj]
lemma Scheme.ext_evalΓ_local {s t : Γ(X, ⊤)}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A),
      x.evalΓ s = x.evalΓ t) : s = t := by
  apply X.germOs_ext
  intro x _
  rw [← Scheme.pt.evalΓ_ptOs, h, Scheme.pt.evalΓ_ptOs]
namespace Scheme.Hom
public def unitMap (f : X ⟶ Y) : (Γ(Y, ⊤))ˣ →* (Γ(X, ⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom
@[simp] lemma val_unitMap (f : X ⟶ Y) (u : (Γ(Y, ⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u := rfl
@[simp] lemma id_unitMap (u : (Γ(X, ⊤))ˣ) :
    (𝟙 X :).unitMap u = u := rfl
@[simp] lemma comp_unitMap (f : X ⟶ Y) (g : Y ⟶ Z) (u : (Γ(Z, ⊤))ˣ) :
    ((f ≫ g)).unitMap u = f.unitMap (g.unitMap u) := rfl
end Scheme.Hom
namespace Scheme.pt
public def evalUnit (x : X.pt A) : (Γ(X, ⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom
@[simp] lemma val_evalUnit (x : X.pt A) (u : (Γ(X, ⊤))ˣ) :
    (x.evalUnit u : A) = x.evalΓ ↑u := rfl
@[simp] lemma evalUnit_map (x : X.pt A) (f : A →+* B) (u : (Γ(X, ⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)
lemma evalUnit_pt (f : X ⟶ Y) (x : X.pt A) (u : (Γ(Y, ⊤))ˣ) :
    (f.pt x).evalUnit u = x.evalUnit (f.unitMap u) := rfl
end Scheme.pt
end AlgebraicGeometry
end
end
end

-- Geo.Topos.OverPoint
section
section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence.OverPoint
universe u
variable {C : Type u} [Category.{0} C]
variable {ι : Type u} {A : ι → C} {X Y Z : C}
variable (x : OverPoint A X)
theorem push_eq_iff (f g : X ⟶ Y) :
    x.push f = x.push g ↔ (x.hom ≫ f) = (x.hom ≫ g) := by
  simp [push]
public abbrev taut (f : X ⟶ Y) : (x.push f).Lift f := ⟨x.hom, rfl⟩
namespace Lift
variable {x} {f : Y ⟶ X} (t : x.Lift f)
public abbrev up : OverPoint A Y := ⟨x.idx, t.hom⟩
@[simp] lemma push_up : t.up.push f = x := congrArg (OverPoint.mk x.idx) t.fac
@[simp] lemma hom_taut (y : OverPoint A Y) : (y.taut f).hom = y.hom := rfl
@[simp] lemma up_taut (y : OverPoint A Y) : (y.taut f).up = y := rfl
public def induction {motive : (x : OverPoint A X) → (t : x.Lift f) → Sort*}
    (taut : ∀ y : OverPoint A Y, motive _ (y.taut f))
    (x : OverPoint A X) (t : x.Lift f) : motive x t := by
  cases x with | mk Ω hom =>
  cases t with | mk g fac =>
  change A Ω ⟶ Y at g
  change (g ≫ f) = hom at fac
  subst hom
  exact taut ⟨Ω, g⟩
public def sigmaEquiv (f : Y ⟶ X) : (Σ x : OverPoint A X, Lift x f) ≃ OverPoint A Y where
  toFun p := p.2.up
  invFun y := ⟨_, y.taut f⟩
  left_inv := by
    rintro ⟨x, t⟩
    induction x, t using Lift.induction with | taut y => rfl
  right_inv _ := rfl
lemma up_injective : Function.Injective (up (x := x) (f := f)) := by
  intro t s h
  exact Sigma.mk.inj_iff.mp ((sigmaEquiv f).injective (a₁ := ⟨_, t⟩) (a₂ := ⟨_, s⟩) h)
    |>.2 |> eq_of_heq
public instance [Mono f] : Subsingleton (x.Lift f) :=
  ⟨fun t s => Lift.ext ((cancel_mono f).mp (t.fac.trans s.fac.symm))⟩
public def post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) : x.Lift i where
  hom := (t.hom ≫ g)
  fac := by rw [Category.assoc, w, t.fac]
@[simp] lemma hom_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) :
    (t.post g w).hom = (t.hom ≫ g) := rfl
@[simp] lemma up_post (g : Y ⟶ Z) {i : Z ⟶ X} (w : (g ≫ i) = f) :
    (t.post g w).up = t.up.push g := rfl
variable {W : C} {i : Y ⟶ Z} {g : X ⟶ W} {p : Z ⟶ W}
public def map (w : CommSq i f p g) : (x.push g).Lift p where
  hom := (t.hom ≫ i)
  fac := by rw [Category.assoc, w.w, t.fac_assoc, push_hom]
@[simp] lemma hom_map (w : CommSq i f p g) : (t.map w).hom = (t.hom ≫ i) := rfl
@[simp] lemma up_map (w : CommSq i f p g) : (t.map w).up = t.up.push i := rfl
lemma map_bijective (h : IsPullback i f p g) :
    Function.Bijective (fun t : x.Lift f => t.map h.toCommSq) := by
  constructor
  · intro t s e
    exact Lift.ext (h.hom_ext (congrArg Lift.hom e) (by simp))
  · intro s
    obtain ⟨l, h₁, h₂⟩ := h.exists_lift s.hom x.hom s.fac
    exact ⟨⟨l, h₂⟩, Lift.ext h₁⟩
public def equiv (x : OverPoint A X) (h : IsPullback i f p g) : x.Lift f ≃ (x.push g).Lift p :=
  Equiv.ofBijective _ (map_bijective h)
@[simp] lemma equiv_apply (h : IsPullback i f p g) :
    equiv _ h t = t.map h.toCommSq := rfl
end Lift
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- Groups.RSys.Defs
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
open Function (Injective Surjective)
section
variable {R n : Type*} [CommSemiring R] [Fintype n]
public def MatStable (A : Matrix n n R) (S : Submodule R (n → R)) : Prop :=
  ∀ ⦃v⦄, v ∈ S → A *ᵥ v ∈ S
lemma matStable_iff (A : Matrix n n R) (S : Submodule R (n → R)) :
    MatStable A S ↔ S ∈ Module.End.invtSubmodule A.mulVecLin := Iff.rfl
end
public structure RSys (K : IntermediateField ℚ ℂ) (I : Type*) (n : Type)
    [DecidableEq n] [Fintype n] where
  P : GL n ℂ
  T : I → GL n ℂ
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.ext_iff.{_su0} {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n} : Eq.{_su0 + 1} x y ↔ Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} y) ∧ Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} y) := by cases x; cases y; simp
theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.ext.{_su0} {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} {inst : DecidableEq.{1} n} {inst_1 : Fintype.{0} n} {x y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n} : Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} y) → Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} x) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)
public def dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  Y.P.val * f * (X.P⁻¹).val
public structure IsHom (f : Matrix m n ℂ) : Prop where
  rat : IsRationalPoint ℚ f
  rat_dR : IsRationalPoint K (X.dR Y f)
  comm (i : I) : f * (X.T i).val = (Y.T i).val * f
public def dRSub (S : Submodule ℂ (n → ℂ)) : Submodule ℂ (n → ℂ) :=
  S.map X.P.val.mulVecLin
public structure IsSub (S : Submodule ℂ (n → ℂ)) : Prop where
  defined : DefinedOver ℚ (SetLike.coe S)
  defined_dR : DefinedOver K (SetLike.coe (X.dRSub S))
  stable (i : I) : MatStable (X.T i).val S
public def Subquotient : Prop :=
  ∃ (u : FI) (Z : RSys K I u) (i : Matrix m u ℂ) (p : Matrix n u ℂ),
    Z.IsHom Y i ∧ Injective i.mulVec ∧ Z.IsHom X p ∧ Surjective p.mulVec
variable (K I n) in
public def trivialSys : RSys K I n where
  P := 1
  T _ := 1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys_P.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0) (n : Type) [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n], Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys.{_su0} K I n)) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys_T.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0) (n : Type) [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (x : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.trivialSys.{_su0} K I n) x) 1 := by intros; rfl
variable (K I) in
public def unit : RSys K I Unit where
  P := 1
  T _ := 1
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.unit_P.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.unit.{_su0} K I)) 1 := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.unit_T.{_su0} : ∀ (K : IntermediateField.{0, 0} ℚ ℂ) (I : Type _su0) (x : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.unit.{_su0} K I) x) 1 := by intros; rfl
public def sum : RSys K I (n ⊕ m) where
  P := glSum (X.P, Y.P)
  T i := glSum (X.T i, Y.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.sum_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.sum.{_su0} X Y) i) (OAI.NumberTheory.Transcendence.Groups.glSum.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} Y i))) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.sum_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.sum.{_su0} X Y)) (OAI.NumberTheory.Transcendence.Groups.glSum.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} Y))) := by intros; rfl
public def tens : RSys K I (n × m) where
  P := glTens (X.P, Y.P)
  T i := glTens (X.T i, Y.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.tens_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.tens.{_su0} X Y) i) (OAI.NumberTheory.Transcendence.Groups.glTens.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} Y i))) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.tens_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (Y : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.tens.{_su0} X Y)) (OAI.NumberTheory.Transcendence.Groups.glTens.{0, 0, 0} (Prod.mk.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} Y))) := by intros; rfl
public def dual : RSys K I n where
  P := glDual X.P
  T i := glDual (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.dual_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.dual.{_su0} X)) (OAI.NumberTheory.Transcendence.Groups.glDual.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.dual_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.dual.{_su0} X) i) (OAI.NumberTheory.Transcendence.Groups.glDual.{0, 0} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
public def eval (e : TensorExpr) : RSys K I (e.idx n) where
  P := e.eval X.P
  T i := e.eval (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.eval_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : OAI.NumberTheory.Transcendence.Groups.TensorExpr) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.eval.{_su0} X e) i) ((OAI.NumberTheory.Transcendence.Groups.TensorExpr.eval.{0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.eval_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : OAI.NumberTheory.Transcendence.Groups.TensorExpr), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.eval.{_su0} X e)) ((OAI.NumberTheory.Transcendence.Groups.TensorExpr.eval.{0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
lemma eval_x : X.eval .x = X := rfl
lemma eval_one : X.eval .one = unit K I := rfl
lemma eval_plus (e f : TensorExpr) :
    X.eval (e.plus f) = (X.eval e).sum (X.eval f) := rfl
lemma eval_tens (e f : TensorExpr) :
    X.eval (e.tens f) = (X.eval e).tens (X.eval f) := rfl
lemma eval_dual (e : TensorExpr) :
    X.eval e.dual = (X.eval e).dual := rfl
public def GeneratedBy : Prop :=
  ∃ e : TensorExpr, X.Subquotient (Y.eval e)
public def reindex (e : n ≃ m) : RSys K I m where
  P := glReindex e X.P
  T i := glReindex e (X.T i)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.reindex_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : Equiv.{1, 1} n m) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.reindex.{_su0} X e) i) ((OAI.NumberTheory.Transcendence.Groups.glReindex.{0, 0, 0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.reindex_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n m : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] [inst_2 : DecidableEq.{1} m] [inst_3 : Fintype.{0} m] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (e : Equiv.{1, 1} n m), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.reindex.{_su0} X e)) ((OAI.NumberTheory.Transcendence.Groups.glReindex.{0, 0, 0} e) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) := by intros; rfl
public def changeFrames (b d : GL n ℂ) : RSys K I n where
  P := d * X.P * b⁻¹
  T i := b * X.T i * b⁻¹
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames_T.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (b d : Matrix.GeneralLinearGroup.{0, 0} n ℂ) (i : I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames.{_su0} X b d) i) (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} b (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X i)) (Inv.inv.{0} b)) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames_P.{_su0} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (b d : Matrix.GeneralLinearGroup.{0, 0} n ℂ), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} (OAI.NumberTheory.Transcendence.Groups.RSys.changeFrames.{_su0} X b d)) (HMul.hMul.{0, 0, 0} (HMul.hMul.{0, 0, 0} d (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X)) (Inv.inv.{0} b)) := by intros; rfl
public def restrict (L : IntermediateField ℚ ℂ) {J : Type*} (r : J → I) : RSys L J n where
  P := X.P
  T j := X.T (r j)
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.restrict_P.{_su0, _su1} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (L : IntermediateField.{0, 0} ℚ ℂ) {J : Type _su1} (r : J → I), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su1} (OAI.NumberTheory.Transcendence.Groups.RSys.restrict.{_su0, _su1} X L r)) (OAI.NumberTheory.Transcendence.Groups.RSys.P.{_su0} X) := by intros; rfl
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.Groups.RSys.restrict_T.{_su0, _su1} : ∀ {K : IntermediateField.{0, 0} ℚ ℂ} {I : Type _su0} {n : Type} [inst : DecidableEq.{1} n] [inst_1 : Fintype.{0} n] (X : OAI.NumberTheory.Transcendence.Groups.RSys.{_su0} K I n) (L : IntermediateField.{0, 0} ℚ ℂ) {J : Type _su1} (r : J → I) (j : J), Eq.{1} (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su1} (OAI.NumberTheory.Transcendence.Groups.RSys.restrict.{_su0, _su1} X L r) j) (OAI.NumberTheory.Transcendence.Groups.RSys.T.{_su0} X (r j)) := by intros; rfl
variable (K I) in
public abbrev Pred :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a], RSys K I a → Prop
public structure Pred.TensorClosed (p : Pred K I) : Prop where
  unit : p (unit K I)
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.sum B)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p A → p B → p (A.tens B)
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p A.dual
  subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : p B → A.Subquotient B → p A
public inductive Pred.Generate (p : Pred K I) : Pred K I where
  | of ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ : p A → p.Generate A
  | unit : p.Generate (unit K I)
  | sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.sum B)
  | tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate A → p.Generate B → p.Generate (A.tens B)
  | dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    p.Generate A → p.Generate A.dual
  | subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ :
    p.Generate B → A.Subquotient B → p.Generate A
namespace Pred
variable {X Y}
lemma tensorClosed_generate (p : Pred K I) : p.Generate.TensorClosed where
  unit := .unit
  sum := .sum
  tens := .tens
  dual := .dual
  subquotient := .subquotient
variable {p q : Pred K I}
lemma le_generate (p : Pred K I) : p ≤ p.Generate :=
  fun _ _ _ _ h => Generate.of h
lemma generate_le (h : p ≤ q) (hq : q.TensorClosed) : p.Generate ≤ q := by
  intro a _ _ X hX
  induction hX with
  | of hX => exact h _ _ _ _ hX
  | unit => exact hq.unit
  | sum _ _ ih jh => exact hq.sum ih jh
  | tens _ _ ih jh => exact hq.tens ih jh
  | dual _ ih => exact hq.dual ih
  | subquotient _ hsub ih => exact hq.subquotient ih hsub
lemma TensorClosed.eval (hp : p.TensorClosed) (hX : p X) (e : TensorExpr) :
    p (X.eval e) := by
  induction e with
  | x => exact hX
  | one => exact hp.unit
  | plus _ _ ih jh => exact hp.sum ih jh
  | tens _ _ ih jh => exact hp.tens ih jh
  | dual _ ih => exact hp.dual ih
lemma TensorClosed.generatedBy (hp : p.TensorClosed) (hY : p Y) (h : X.GeneratedBy Y) :
    p X := by
  obtain ⟨e, he⟩ := h
  exact hp.subquotient (hp.eval hY e) he
end Pred
public def jump (σ : GalC) : GL n ℂ :=
  X.P⁻¹ * twist σ X.P
public abbrev Gen (K : IntermediateField ℚ ℂ) (I : Type*) :=
  I ⊕ {σ : GalC // Fixes σ K}
public def gen : Gen K I → GL n ℂ :=
  Sum.elim X.T (fun σ => X.jump σ.val)
@[simp]
lemma gen_inl (i : I) : X.gen (.inl i) = X.T i := rfl
@[simp]
lemma gen_inr (σ : {σ : GalC // Fixes σ K}) : X.gen (.inr σ) = X.jump σ.val := rfl
public def «group» : Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range X.gen)
public def torsor : Set (GL n ℂ) :=
  {q | X.P⁻¹ * q ∈ X.group}
public def Generic : Prop :=
  zClosureOver K {X.P} = X.torsor
lemma gen_mem_group (i : Gen K I) : X.gen i ∈ X.group :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)
lemma T_mem_group (i : I) : X.T i ∈ X.group :=
  X.gen_mem_group (.inl i)
lemma jump_mem_group {σ : GalC} (hσ : Fixes σ K) : X.jump σ ∈ X.group :=
  X.gen_mem_group (.inr ⟨σ, hσ⟩)
lemma zClosed_group : ZClosed (SetLike.coe X.group) :=
  zClosed_zSubgroupClosureOver ..
lemma definedOver_group : DefinedOver ℚ (SetLike.coe X.group) :=
  definedOver_zSubgroupClosureOver ℚ _
lemma group_minimal {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (h : ∀ i, X.gen i ∈ G) :
    X.group ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ
lemma group_le {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (SetLike.coe G)) (hQ : DefinedOver ℚ (SetLike.coe G))
    (hT : ∀ i, X.T i ∈ G) (hj : ∀ σ, Fixes σ K → X.jump σ ∈ G) :
    X.group ≤ G :=
  X.group_minimal hG hQ (Sum.rec hT (fun σ => hj σ.val σ.property))
public def genElt (i : Gen K I) : X.group :=
  ⟨X.gen i, X.gen_mem_group i⟩
@[simp]
lemma genElt_val (i : Gen K I) : (X.genElt i).val = X.gen i := rfl
lemma mem_torsor {q : GL n ℂ} : q ∈ X.torsor ↔ X.P⁻¹ * q ∈ X.group := Iff.rfl
lemma P_mem_torsor : X.P ∈ X.torsor := by
  rw [mem_torsor, inv_mul_cancel]
  exact X.group.one_mem
lemma P_mul_mem_torsor (g : GL n ℂ) : X.P * g ∈ X.torsor ↔ g ∈ X.group := by
  rw [mem_torsor, inv_mul_cancel_left]
lemma torsor_eq_image : X.torsor = (X.P * ·) '' SetLike.coe X.group := by
  ext q
  exact ⟨fun h => ⟨_, (X.mem_torsor.mp h), mul_inv_cancel_left ..⟩, by
    rintro ⟨_, hg, rfl⟩
    exact (X.P_mul_mem_torsor _).mpr hg⟩
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end
end

-- Curves.Paths.Matrices
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Function Matrix
variable {R S α β γ : Type*} {b : Bound} {m n k : ℕ}
namespace Series
variable [CommRing R]
section
variable [Finite α] [Finite β] [Finite γ] [DecidableEq α]
public abbrev toMatrix :
    (TWords R α n →ₗ[R] TWords R β m) ≃ₗ[R] Matrix (Word β m) (Word α n) R :=
  LinearMap.toMatrix (basis R α n) (basis R β m)
variable (f : TWords R α n →ₗ[R] TWords R β m)
theorem toMatrix_apply (v : Word β m) (w : Word α n) :
    toMatrix f v w = f (W w) v := by
  simp [toMatrix, LinearMap.toMatrix_apply]
theorem toMatrix_mulVec (x : TWords R α n) :
    toMatrix f *ᵥ x.coeff = (f x).coeff := by
  simpa using LinearMap.toMatrix_mulVec_equivFun (basis R α n) (basis R β m) f x
theorem toMatrix_ofFn (x : Word α n → R) :
    toMatrix f *ᵥ x = (f (ofFn x)).coeff :=
  toMatrix_mulVec _ _
theorem toMatrix_comp [DecidableEq β] (g : TWords R β m →ₗ[R] TWords R γ k) :
    toMatrix (g.comp f) = toMatrix g * toMatrix f :=
  LinearMap.toMatrix_comp ..
theorem toMatrix_id :
    toMatrix (LinearMap.id : TWords R α n →ₗ[R] TWords R α n) = 1 := LinearMap.toMatrix_id _
theorem isUnit_toMatrix (g : TWords R α n →ₗ[R] TWords R α n) :
    IsUnit (toMatrix g) ↔ Bijective g :=
  (LinearMap.isUnit_toMatrix_iff _).trans (Module.End.isUnit_iff _)
theorem toMatrix_symm_apply (A : Matrix (Word β m) (Word α n) R) (x : TWords R α n) :
    toMatrix.symm A x = ofFn (A *ᵥ x.coeff) := by
  apply coeff_injective
  rw [← toMatrix_mulVec, LinearEquiv.apply_symm_apply]
theorem toMatrix_map_iff [CommRing S] (g : TWords S α n →ₗ[S] TWords S β m)
    (φ : R →+* S) :
    (toMatrix f).map φ = toMatrix g ↔
      ∀ x, map φ (f x) = g (map φ x) := by
  constructor
  · intro h x
    induction x using Series.induction with
    | zero => simp
    | add _ _ i j => simp [i, j]
    | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
    | word l hl =>
      apply Series.ext; intro q hq
      rw [map_W, map_apply]
      simpa [toMatrix_apply] using Matrix.ext_iff.mpr h ⟨q, hq⟩ ⟨l, hl⟩
  · intro h
    ext v w
    rw [Matrix.map_apply, toMatrix_apply, toMatrix_apply, ← map_apply, h, map_W]
public abbrev toGL (e : TWords R α n ≃ₗ[R] TWords R α n) : GL (Word α n) R :=
  LinearEquiv.toGL (basis R α n) (basis R α n) e
variable (e d : TWords R α n ≃ₗ[R] TWords R α n)
theorem toGL_val : (toGL e).val = toMatrix e.toLinearMap := rfl
theorem toGL_symm : toGL e.symm = (toGL e)⁻¹ := LinearEquiv.toGL_symm ..
theorem toGL_refl :
    toGL (.refl R (TWords R α n)) = 1 := LinearEquiv.toGL_refl _
theorem toGL_trans : toGL (e.trans d) = toGL d * toGL e :=
  LinearEquiv.toGL_trans _ _ _ e d
theorem toGL_map_iff [CommRing S] (e' : TWords S α n ≃ₗ[S] TWords S α n)
    (φ : R →+* S) :
    GeneralLinearGroup.map φ (toGL e) = toGL e' ↔
      ∀ x, map φ (e x) = e' (map φ x) :=
  Units.ext_iff.trans (toMatrix_map_iff e.toLinearMap e'.toLinearMap φ)
theorem toMatrix_triangular_iff :
    (∀ v w, v.val.length < w.val.length → toMatrix f v w = 0) ↔
      (∀ x i, x.OrderGE i → (f x).OrderGE i) := by
  constructor
  · intro h x i hx v hv
    rw [← sum_W x, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_smul, smul_apply]
    by_cases hw : w.val.length < i
    · rw [hx _ hw, zero_smul]
    by_cases hm : v.length ≤ m
    · rw [← toMatrix_apply f ⟨v, hm⟩ w, h _ _ (hv.trans_le (not_lt.mp hw)), smul_zero]
    · rw [apply_of_length_gt _ (not_le.mp hm), smul_zero]
  · intro h v w hvw
    rw [toMatrix_apply]
    exact h _ _ (orderGE_W _) _ hvw
end
theorem OrderGE.mul_append {f g : Series R α b} {l q : List α}
    (hf : f.OrderGE l.length) (hg : g.OrderGE q.length)
    (h : b.Allows (l ++ q).length) :
    (f * g) (l ++ q) = f l * g q := by
  rw [mul_apply _ _ h, sum_splits]
  rw [Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp
  · intro i hi hne
    simp only [Finset.mem_range, List.length_append] at hi
    rcases lt_or_gt_of_ne hne with hi' | hi'
    · rw [hf _ (by rw [List.length_take]; omega), zero_mul]
    · rw [hg _ (by rw [List.length_drop, List.length_append]; omega), mul_zero]
theorem OrderGE.leading_mul_left {f : Series R α b} {l : List α}
    (hf : f.OrderGE l.length) (g : Series R α b) :
    (g * f) l = aug g * f l := by
  by_cases h : b.Allows l.length
  · exact OrderGE.mul_append (l := []) (orderGE_zero _) hf h
  · rw [apply_long _ h, apply_long _ h, mul_zero]
theorem OrderGE.leading_mul_right {f : Series R α b} {l : List α}
    (hf : f.OrderGE l.length) (g : Series R α b) :
    (f * g) l = f l * aug g := by
  by_cases h : b.Allows l.length
  · simpa [aug_apply] using hf.mul_append (q := []) (orderGE_zero g) (by simpa)
  · rw [apply_long _ h, apply_long _ h, zero_mul]
theorem mul_single_letter (f g : Series R α b) (i : α) :
    (f * g) [i] = aug f * g [i] + f [i] * aug g := by
  by_cases h : b.Allows [i].length
  · simp [mul_apply _ _ h, sum_splits_cons, aug_apply]
  · simp [apply_long _ h]
theorem prod_leading {x : α → Series R β b} (hx : ∀ i, aug (x i) = 0)
    {l : List α} {q : List β} (he : q.length = l.length)
    (hq : b.Allows q.length) :
    (l.map x).prod q = (List.zipWith (fun j i => x i [j]) q l).prod := by
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    simp only [List.map_cons, List.prod_cons, List.zipWith_cons_cons]
    rw [← ih he (hq.mono (by simp))]
    exact OrderGE.mul_append (l := [j]) (orderGE_one.mpr (hx _))
      (he.symm ▸ orderGE_prod hx l) hq
section
variable [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
theorem subst_leading {l : List α} {q : List β} (he : q.length = l.length)
    (hq : b.Allows q.length) :
    subst x hx (W l) q = (List.zipWith (fun j i => x i [j]) q l).prod := by
  rw [subst_W, prod_leading hx he hq]
end
theorem prod_triangle [DecidableEq α]
    {x : α → Series R α b} (hx : ∀ i, aug (x i) = 0)
    {r : R} (hd : b.Allows 1 → ∀ j i, x i [j] = if j = i then r else 0)
    {l q : List α} (he : q.length ≤ l.length) (hq : b.Allows q.length) :
    (l.map x).prod q = if q = l then r ^ l.length else 0 := by
  rcases he.lt_or_eq with he | he
  · rw [orderGE_prod hx l q he, if_neg (by rintro rfl; exact lt_irrefl _ he)]
  rw [prod_leading hx he hq]
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    rw [List.zipWith_cons_cons, List.prod_cons, hd (hq.mono (by simp))]
    rw [ih he.le (hq.mono (by simp)) he]
    by_cases h : j = i <;> simp [h, pow_succ']
theorem subst_single [Fintype α]
    (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (j : β) :
    subst x hx f [j] = ∑ i, x i [j] * f [i] := by
  have ht (i : α) : aug (tail i f) = f [i] := tail_apply i f []
  conv_lhs => rw [← split_tail f]
  simp [mul_single_letter, hx, ht]
theorem bijective_subst_id_linear [DecidableEq α] [Finite α]
    (x : α → TWords R α n) (hx : ∀ i, aug (x i) = 0)
    (hd : 1 ≤ n → ∀ j i, x i [j] = if j = i then 1 else 0) :
    Bijective (subst x hx) := by
  apply (isUnit_toMatrix (subst x hx).toLinearMap).mp
  apply BlockUnitriangular.isUnit (b := fun w => OrderDual.toDual w.val.length)
  intro v w hvw
  rw [toMatrix_apply, AlgHom.toLinearMap_apply, subst_W, Matrix.one_apply]
  rw [prod_triangle hx hd (le_of_not_gt hvw) v.isLe]
  simp [BWord.ext_iff]
section
variable [Fintype α] [Finite β] [DecidableEq β]
private theorem bijective_subst_comp
    (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (y : β → TWords R α n) (hy : ∀ i, aug (y i) = 0)
    (h : 1 ≤ n →
      Matrix.of (fun j i => x i [j]) * Matrix.of (fun j i => y i [j]) = 1) :
    Bijective (subst x hx ∘ subst y hy) := by
  simp only [Function.comp_def, subst_subst]
  apply bijective_subst_id_linear
  intro hn j i
  rw [subst_single, ← Matrix.one_apply, ← h hn]
  rfl
end
theorem bijective_subst [Fintype α] [Finite β]
    (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (h : 1 ≤ n → Bijective (Matrix.of (fun j i => x i [j])).mulVec) :
    Bijective (subst x hx) := by
  classical
  let := Fintype.ofFinite β
  let M := Matrix.of (fun j i => x i [j])
  obtain ⟨N, hN⟩ : ∃ N : Matrix α β R, 1 ≤ n → M * N = 1 ∧ N * M = 1 := by
    by_cases hn : 1 ≤ n
    · have hM : Bijective M.mulVec := h hn
      obtain ⟨N,hN⟩ := mulVec_surjective_iff_exists_right_inverse.mp hM.2
      refine ⟨N, fun _ => ⟨hN, Matrix.ext_of_mulVec_single fun i => hM.1 ?_⟩⟩
      rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hN, Matrix.one_mul, Matrix.mul_one]
    · exact ⟨0, fun h => (hn h).elim⟩
  let y (j : β) : TWords R α n := ∑ i, N i j • X i
  have hy : ∀ j, aug (y j) = 0 := by simp [y]
  have hy' (hn : 1 ≤ n) : Matrix.of (fun i j => y j [i]) = N := by
    ext; simp [y, hn]
  constructor
  · exact (bijective_subst_comp y hy x hx (fun hn => by rw [hy' hn]; exact (hN hn).2)).1.of_comp
  · exact (bijective_subst_comp x hx y hy (fun hn => by rw [hy' hn]; exact (hN hn).1)).2.of_comp
section
variable [Finite α] [DecidableEq α]
public abbrev leftMatrix : TWords R α n →ₐ[R] Matrix (Word α n) (Word α n) R :=
  Algebra.leftMulMatrix (basis R α n)
variable (f : TWords R α n)
theorem leftMatrix_eq : leftMatrix f = toMatrix (LinearMap.mulLeft R f) := rfl
theorem leftMatrix_apply (v w : Word α n) :
    leftMatrix f v w = (f * W w : TWords R α n) v :=
  toMatrix_apply (LinearMap.mulLeft R f) _ _
theorem leftMatrix_mulVec (g : TWords R α n) :
    leftMatrix f *ᵥ g.coeff = (f * g).coeff :=
  toMatrix_mulVec (LinearMap.mulLeft R f) _
theorem map_leftMatrix [CommRing S] (φ : R →+* S) :
    (leftMatrix f).map φ = leftMatrix (map φ f) := by
  ext; simp [leftMatrix_apply, ← map_apply]
theorem blockUnitriangular_leftMatrix (hf : aug f = 1) :
    (leftMatrix f).BlockUnitriangular (fun w => OrderDual.toDual w.val.length) := by
  intro v w h
  rw [leftMatrix_apply,
      ((orderGE_W (R := R) w.val).mono (le_of_not_gt h)).leading_mul_left]
  simp [hf, Matrix.one_apply, BWord.ext_iff, eq_comm]
end
end Series
open Series
variable {C : Type*} [TopologicalSpace C] [CommRing R]
theorem PathSeries.app_trans_single (s : PathSeries C R β n)
    {x y z : C} (p : πpath x y) (q : πpath y z) (j : β) :
    s.app (p.trans q) [j] = s.app p [j] + s.app q [j] := by
  simp [mul_single_letter]
namespace PathBasis
section
variable (b : PathBasis C α) (s : PathSeries C R β n)
public def firstMatrix (x : C) : Matrix β α R :=
  Matrix.of (fun j i => s.app (b.gen x i) [j])
theorem firstMatrix_change_point (x y : C) :
    b.firstMatrix s x = b.firstMatrix s y := by
  ext j i
  simp only [firstMatrix, Matrix.of_apply]
  have h := s.app_trans_single (b.refPath x y) (b.refPath y x) j
  rw [b.refPath_trans, b.refPath_self, s.app_refl, Series.one_apply, if_neg (by simp)] at h
  rw [b.gen_change_point y x, s.app_trans_single, s.app_trans_single,
      add_left_comm, ← h, add_zero]
private theorem single_gen_sub (x : C) (j : β) (i : α) :
    (s.app (b.gen x i) - 1) [j] = b.firstMatrix s x j i := by
  simp [firstMatrix]
theorem liftLoop_single [Fintype α] (x : C) (f : TWords R α n) (j : β) :
    b.liftLoop s x f [j] = ∑ i, b.firstMatrix s x j i * f [i] := by
  simp only [liftLoop, subst_single, single_gen_sub]
theorem lift_single [Fintype α] (x y : C) (f : TWords R α n) (j : β) :
    b.lift s x y f [j] =
      (∑ i, b.firstMatrix s x j i * f [i]) + s.app (b.refPath x y) [j] * aug f := by
  simp [lift_apply, mul_single_letter, liftLoop_single]
theorem bijective_liftLoop [Fintype α] [Finite β] (x : C)
    (h : 1 ≤ n → Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.liftLoop s x) := by
  apply bijective_subst
  simp only [single_gen_sub]
  exact h
theorem bijective_lift [Fintype α] [Finite β] (x y : C)
    (h : 1 ≤ n → Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.lift s x y) :=
  (IsUnit.isUnit_iff_mulLeft_bijective.mp (s.isUnit_app (b.refPath x y))).comp
    (b.bijective_liftLoop s x h)
theorem lift_leading [Finite α] (x y : C)
    {l : List α} {q : List β} (he : q.length = l.length) (hq : q.length ≤ n) :
    b.lift s x y (W l) q = (List.zipWith (b.firstMatrix s x) q l).prod := by
  rw [lift_apply, liftLoop, ((orderGE_W l).subst _ _ |>.mono he.le).leading_mul_left,
      s.aug_app, one_mul, subst_leading _ _ he (Bound.fin_allows.mpr hq)]
  simp only [single_gen_sub]
variable [Finite α] [Finite β] [DecidableEq α]
theorem toMatrix_lift_leading (x y : C) (v : Word β n) (w : Word α n)
    (he : v.val.length = w.val.length) :
    toMatrix (b.lift s x y) v w = (List.zipWith (b.firstMatrix s x) v.val w.val).prod := by
  rw [toMatrix_apply, lift_leading _ _ _ _ he v.isLe]
theorem toMatrix_lift_triangular (x y : C) (v : Word β n) (w : Word α n)
    (h : v.val.length < w.val.length) :
    toMatrix (b.lift s x y) v w = 0 :=
  (toMatrix_triangular_iff _).mpr (fun _ _ => b.orderGE_lift s x y) v w h
theorem tri_lift (s : PathSeries C R α n) (x y : C) {r : R}
    (hd : 1 ≤ n → ∀ j i, b.firstMatrix s x j i = if j = i then r else 0)
    (v w : Word α n) (he : v.val.length ≤ w.val.length) :
    toMatrix (b.lift s x y) v w = if v = w then r ^ w.val.length else 0 := by
  rw [toMatrix_apply, lift_apply, liftLoop,
      ((orderGE_W _).subst _ _ |>.mono he).leading_mul_left, s.aug_app, one_mul,
      subst_W, prod_triangle (r := r) (by simp) _ he v.isLe]
  · simp only [BWord.ext_iff]
  · simpa only [single_gen_sub, Bound.fin_allows] using hd
variable [DecidableEq β]
theorem toMatrix_lift_mul_leftMatrix (x y z : C) (u : TWords R α n) :
    toMatrix (b.lift s x z) * leftMatrix u =
      leftMatrix (b.lift s y z u) * toMatrix (b.lift s x y) := by
  rw [leftMatrix_eq, leftMatrix_eq, ← toMatrix_comp, ← toMatrix_comp]
  exact congrArg _ (LinearMap.ext fun v => b.lift_mul s x y z u v)
end
section
variable (b : PathBasis C α) [Finite α] [DecidableEq α]
public def transportGL (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C α)
    (a : C) {x y : C} (p : πpath x y) : GL (Word α n) R :=
  toGL (b.transport R n b' a p)
variable (b' : PathBasis C α) (a : C) {x y z : C}
theorem transportGL_val (p : πpath x y) :
    (b.transportGL R n b' a p).val = toMatrix (b.transport R n b' a p).toLinearMap := rfl
@[simp] theorem transportGL_refl (x : C) :
    b.transportGL R n b a (Path.Homotopic.Quotient.refl x) = 1 := by
  rw [transportGL, transport_refl, changeBasis_self, toGL_refl]
theorem transportGL_mul (b'' : PathBasis C α) (p : πpath x y) (q : πpath y z) :
    b'.transportGL R n b'' a q * b.transportGL R n b' a p =
      b.transportGL R n b'' a (p.trans q) := by
  rw [transportGL, transportGL, transportGL, ← toGL_trans]
  exact congrArg _ (LinearEquiv.ext fun v => b.transport_transport b' b'' a p q v)
theorem transportGL_symm (p : πpath x y) :
    b.transportGL R n b' a p.symm = (b'.transportGL R n b a p)⁻¹ := by
  rw [transportGL, transportGL, ← toGL_symm, transport_symm]
@[simp] theorem map_transportGL [CommRing S] (φ : R →+* S) (p : πpath x y) :
    GeneralLinearGroup.map φ (b.transportGL R n b' a p) =
      b.transportGL S n b' a p :=
  (toGL_map_iff ..).mpr (b.map_transport b' φ a p)
theorem transportGL_same (p : πpath x y) :
    (b.transportGL R n b a p).val = leftMatrix (b.betti R n p) := by
  rw [transportGL_val, leftMatrix_eq]
  exact congrArg _ (LinearMap.ext fun v => b.transport_same a p v)
theorem toMatrix_lift_mul_transportGL [Finite β] [DecidableEq β]
    (s : PathSeries C R β n) (p : πpath x y) :
    toMatrix (b'.lift s a y) * (b.transportGL R n b' a p).val =
      leftMatrix (s.app p) * toMatrix (b.lift s a x) := by
  rw [transportGL_val, leftMatrix_eq, ← toMatrix_comp, ← toMatrix_comp]
  apply congrArg
  exact b.betti_ext a x (by simp [-betti_trans])
end
section
variable (b : PathBasis C α)
public def wordPath (x y : C) (l : List α) : πpath x y :=
  b.equiv.symm ((l.map FreeGroup.of).prod)
@[simp] theorem equiv_wordPath (x y : C) (l : List α) :
    b.equiv (b.wordPath x y l) = (l.map FreeGroup.of).prod :=
  b.equiv.apply_symm_apply _
@[simp] theorem wordPath_nil (x y : C) :
    b.wordPath x y [] = b.refPath x y := rfl
theorem wordPath_append (x y z : C) (l t : List α) :
    b.wordPath x z (l ++ t) = (b.wordPath x y t).trans (b.wordPath y z l) :=
  b.equiv.injective (by simp)
theorem wordPath_cons (x y : C) (i : α) (l : List α) :
    b.wordPath x y (i :: l) = (b.wordPath x y l).trans (b.gen y i) :=
  b.equiv.injective (by simp)
theorem betti_wordPath (x y : C) (l : List α) :
    b.betti R n (b.wordPath x y l) =
      (l.map (fun i => 1 + X i)).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [wordPath_cons, betti_trans, betti_gen, ih, List.map_cons, List.prod_cons]
end
end PathBasis
namespace Series
theorem positiveWord_tri [DecidableEq α]
    (l q : List α) (he : l.length ≤ q.length) (hq : q.length ≤ n) :
    ((l.map (fun i => 1 + X i)).prod : TWords R α n) q = if q = l then 1 else 0 := by
  induction l generalizing q with
  | nil => simp
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    have hne : j :: q ≠ l := by rintro rfl; simp at he
    rw [List.map_cons, List.prod_cons, add_mul, one_mul, Series.add_apply,
        ih _ (by simp; omega) hq, if_neg hne, zero_add,
        X_mul_apply_cons _ _ _ (Bound.fin_allows.mpr hq), ih _ he (le_trans (by simp) hq)]
    by_cases h : i = j <;> simp [h, Ne.symm]
variable [Finite α]
theorem bijective_positiveWord :
    Bijective (constr (R := R) (n := n)
      (fun w : Word α n => ((w.val.map (fun i => 1 + X i)).prod : TWords R α n))) := by
  classical
  apply (isUnit_toMatrix _).mp
  apply BlockUnitriangular.isUnit (b := fun w => w.val.length)
  intro v w h
  rw [toMatrix_apply, constr_W _ w.isLe,
      positiveWord_tri _ _ (le_of_not_gt h) v.isLe, Matrix.one_apply]
  simp [BWord.ext_iff]
public def positiveWordBasis (R α : Type*) [CommRing R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  (basis R α n).map (.ofBijective _ bijective_positiveWord)
theorem positiveWordBasis_apply (w : Word α n) :
    positiveWordBasis R α n w = (w.val.map (fun i => 1 + X i)).prod := by
  rw [positiveWordBasis, Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
      basis_apply, constr_W _ w.isLe]
end Series
namespace PathBasis
variable (b : PathBasis C α) [Finite α]
theorem betti_wordPath_basis (x y : C) (w : Word α n) :
    b.betti R n (b.wordPath x y w) = positiveWordBasis R α n w := by
  rw [positiveWordBasis_apply, betti_wordPath]
theorem span_betti_coeff (x y : C) :
    Submodule.span R (Set.range fun p : πpath x y => (b.betti R n p).coeff) = ⊤ := by
  refine top_unique fun v hv => ?_
  clear hv
  obtain ⟨v, rfl⟩ := (coeffEquivₗ R).surjective v
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul r _ i => rw [map_smul]; exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p,rfl⟩
theorem matrix_ext (x y : C) {A B : Matrix β (Word α n) R}
    (h : ∀ p : πpath x y, A *ᵥ (b.betti R n p).coeff = B *ᵥ (b.betti R n p).coeff) :
    A = B := by
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨v,hv⟩ := (coeffEquivₗ R).surjective (Pi.single i (1 : R))
  rw [← hv]
  clear hv
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add, mulVec_add, mulVec_add, i, j]
  | smul _ _ i => rw [map_smul, mulVec_smul, mulVec_smul, i]
  | path p => exact h p
end PathBasis
namespace Series
variable [CommRing S] [Algebra S R]
public abbrev extendScalars (S R : Type*) [CommRing S] [CommRing R] [Algebra S R] :
    Series S α b →ₐ[S] Series R α b :=
  mapₐ (Algebra.ofId S R)
theorem extendScalars_apply (f : Series S α b) :
    extendScalars S R f = map (algebraMap S R) f := rfl
end Series
namespace PathBasis
variable (b : PathBasis C α) [Finite α]
theorem span_apply [CommRing S] [Algebra S R] {M : Type*} [AddCommMonoid M] [Module S M]
    (x y : C) (f : TWords R α n →ₗ[S] M) :
    Submodule.span S (Set.range (fun p : πpath x y => f (b.betti R n p))) =
      Submodule.span S (Set.range (fun w : Word α n => f (W w))) := by
  let g := f.comp (extendScalars S R).toLinearMap
  have hp : Set.range (fun p : πpath x y => f (b.betti R n p)) =
      g '' Set.range (b.betti S n : πpath x y → _) := by
    rw [← Set.range_comp]
    simp [g, Function.comp_def]
  have hw : Set.range (fun w : Word α n => f (W w)) =
      g '' Set.range (basis S α n) := by
    rw [← Set.range_comp]
    simp [g, Function.comp_def]
  rw [hp, hw, ← Submodule.map_span, ← Submodule.map_span, span_betti, Module.Basis.span_eq]
theorem span_app [CommRing S] [Algebra S R]
    (s : PathSeries C R β n) (x y : C) :
    Submodule.span S (Set.range (s.app : πpath x y → _)) =
      Submodule.span S (Set.range (fun w : Word α n => b.lift s x y (W w))) := by
  simpa using b.span_apply x y ((b.lift s x y).restrictScalars S)
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- Geo.Topos.GermMap
section
section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory
lemma Sheets.map_of_enough_germs {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A p → B p}
    (h : ∀ p (t : A p), ∃ (U : S.Obj) (x : S.ptOver U p) (s : S.Fam A U),
      s p x = t ∧ a.Good s ∧ b.Good (fun q z => m q (s q z))) :
    a.Map b m := by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V, y, t, e, ht, hm⟩ := h p (s p x)
  obtain ⟨W, z, i, j, hi, hj⟩ := S.refine_pair x y
  obtain ⟨W', z', k, hk, he⟩ := a.local_eq (ht.res j) (hs.res i) z (by simpa [hi, hj])
  exact ⟨W', z', (k ≫ i), by simp [hk, hi],
    ((hm.res j).res k).congr fun q z => by simp [he]⟩
lemma Geom.from_pull_enough_germs {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ p (t : A (f p)), ∃ (U : T.Obj) (x : T.ptOver U (f p)) (s : T.Fam A U),
      s (f p) x = t ∧ a.Good s ∧
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a).Map b m := by
  apply Sheets.map_of_enough_germs
  intro p t
  obtain ⟨U, x, s, e, hs, hm⟩ := h p t
  obtain ⟨V, y, u, hu, rfl⟩ := (f.overS U).exists_good x
  exact ⟨V, y, _, e, f.pull_good hu hs, hm hu⟩
lemma Geom.from_pull_generate {S : Site} {T : Site} {f : Geom S T}
    {A : T.pt → Type*} {B : S.pt → Type*}
    (a : Sheets.Basis A) {b : Sheets B} {m : ∀ p, A (f p) → B p}
    (h : ∀ {U : T.Obj} (s : T.Fam A U), a.Basic s →
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a.generate).Map b m := by
  apply Geom.from_pull_enough_germs
  intro p t
  obtain ⟨U, x, s, hs, e⟩ := a.exists_basic t
  exact ⟨_, x, s, e, a.good hs, h s hs⟩
end OAI.NumberTheory.Transcendence
end
end

-- Deep.Et.Site
section
section
noncomputable section
open CategoryTheory Limits
open AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
public structure EtField where
  carrier : Type
  [field : Field carrier]
  [closed : IsAlgClosed carrier]
public noncomputable instance _inst_cf0b_field_1 : (self : OAI.NumberTheory.Transcendence.EtField) → Field.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.EtField.field
public noncomputable instance _inst_cf0b_closed_2 : ∀ (self : OAI.NumberTheory.Transcendence.EtField), IsAlgClosed.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.EtField.closed
public abbrev EtField.sp (k : EtField) := Sp k.carrier
public abbrev EtSite (X : Scheme.{0}) := OverSite (@Etale) EtField.sp X
end OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence
namespace AlgebraicGeometry.Scheme
public abbrev GeomPt (X : Scheme.{0}) := OverPoint EtField.sp X
public abbrev GeomPt.of {X : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : Sp Ω ⟶ X) :
    X.GeomPt := ⟨⟨Ω⟩, f⟩
public abbrev EtChart (X : Scheme.{0}) := OverChart (@Etale) X
public instance (X : Scheme.{0}) : Category.{0} X.EtChart :=
  OverChart.instCategory
public abbrev EtChart.of {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] : X.EtChart :=
  ⟨_, f, inferInstance⟩
end AlgebraicGeometry.Scheme
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}}
public instance (U : X.EtChart) : Etale U.hom := U.prop
public instance {U V : X.EtChart} (f : OverChart.Hom U V) : Etale f.left := by
  have : Etale ((f.left ≫ V.hom)) := f.w.symm ▸ (inferInstance : Etale U.hom)
  exact Etale.of_comp f.left V.hom
namespace OverPoint
variable (x : X.GeomPt)
public abbrev Ω := x.idx.carrier
public abbrev pt : X.pt x.Ω := ⟨x.hom⟩
public def center : X := x.hom default
@[simp] lemma center_push (f : X ⟶ Y) : (x.push f).center = f x.center := rfl
@[simp] lemma hom_apply (t : Sp x.Ω) : x.hom t = x.center :=
  congrArg _ (Subsingleton.elim t default)
public def ofPoint (x : X) : X.GeomPt :=
  ⟨⟨AlgebraicClosure (X.residueField x)⟩,
    (Sp.map (algebraMap (X.residueField x) _) ≫ X.fromSpecResidueField x)⟩
@[simp] lemma center_ofPoint (x : X) : (ofPoint x).center = x := by
  exact X.fromSpecResidueField_apply x
    ((Sp.map (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) default)
lemma center_surjective : Function.Surjective (center (X := X)) :=
  fun x => ⟨_, center_ofPoint x⟩
@[simp] lemma Lift.apply_center_up {x : X.GeomPt} {f : Y ⟶ X} (t : x.Lift f) :
    f t.up.center = x.center := congrArg center t.push_up
section
variable (f : Y ⟶ X) [Etale f]
lemma exists_lift_of_center (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨l, h₁, h₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f x.hom _ h
  exact ⟨⟨l, h₁⟩, h₂⟩
lemma nonempty_lift_iff : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f := by
  constructor
  · rintro ⟨t⟩
    exact ⟨_, t.apply_center_up⟩
  · rintro ⟨y, hy⟩
    obtain ⟨t, _⟩ := x.exists_lift_of_center f y hy
    exact ⟨t⟩
end
theorem isPullback_equalizer_diagonal {C : Type*} [Category* C] {X Y Z : C}
    {f g : X ⟶ Y} {p : Y ⟶ Z} [HasEqualizer f g] [HasPullback p p]
    (h : (f ≫ p) = (g ≫ p)) :
    IsPullback (equalizer.ι f g) ((equalizer.ι f g ≫ f))
      (pullback.lift f g h) (pullback.diagonal p) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp only [Category.assoc]; erw [pullback.lift_fst, pullback.diagonal_fst]; simp
    · simp only [Category.assoc]; erw [pullback.lift_snd, pullback.diagonal_snd]; simp [equalizer.condition f g]
  · exact fun _ _ _ e _ => (cancel_mono (equalizer.ι f g)).mp e
  · intro T a b w
    have e : (a ≫ f) = b := by
      have hw := congrArg (· ≫ pullback.fst p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_fst, pullback.diagonal_fst, Category.comp_id] at hw
      exact hw
    have e' : (a ≫ g) = b := by
      have hw := congrArg (· ≫ pullback.snd p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at hw
      exact hw
    exact ⟨equalizer.lift a (e.trans e'.symm), by simp, by simp [e]⟩
lemma isOpenImmersion_equalizer {f g : X ⟶ Y} (p : Y ⟶ Z)
    [IsOpenImmersion (pullback.diagonal p)] (h : (f ≫ p) = (g ≫ p)) :
    IsOpenImmersion (equalizer.ι f g) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal h).flip inferInstance
lemma nonempty_lift_equalizer (x : X.GeomPt) (f g : X ⟶ Y) :
    Nonempty (x.Lift (equalizer.ι f g)) ↔ x.push f = x.push g := by
  rw [push_eq_iff]
  constructor
  · rintro ⟨t⟩
    rw [← t.fac, Category.assoc, Category.assoc, equalizer.condition]
  · exact fun h => ⟨⟨equalizer.lift _ h, equalizer.lift_ι _ h⟩⟩
lemma hom_ext {f g : X ⟶ Y} (p : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal p)]
    (w : (f ≫ p) = (g ≫ p)) (h : ∀ x : X.GeomPt, x.push f = x.push g) : f = g := by
  have := isOpenImmersion_equalizer p w
  have he : IsIso (equalizer.ι f g) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨this, ⟨fun y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := center_surjective y
    exact (x.nonempty_lift_iff _).mp ((x.nonempty_lift_equalizer ..).mpr (h x))
  exact (cancel_epi _).mp (equalizer.condition f g)
end OverPoint
end OAI.NumberTheory.Transcendence
end
end
end

-- Geo.Topos.OverMap
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory CategoryTheory.Limits
universe u
variable {C : Type u} [Category.{0} C]
variable {P : MorphismProperty C}
variable {ι : Type u} {Z : ι → C} {X Y : C}
namespace OverChart
section
variable (P X)
public abbrev toOver : OverChart P X ⥤ P.Over ⊤ X where
  obj U := MorphismProperty.Over.mk _ U.hom U.prop
  map f := MorphismProperty.Over.homMk f.left f.w
  map_id _ := rfl
  map_comp _ _ := rfl
public abbrev ofOver : P.Over ⊤ X ⥤ OverChart P X where
  obj U := ⟨U.left, U.hom, U.prop⟩
  map f := ⟨f.left, MorphismProperty.Over.w f⟩
  map_id _ := rfl
  map_comp _ _ := rfl
theorem to_of : toOver P X ⋙ ofOver P X = 𝟭 _ := rfl
theorem of_to : ofOver P X ⋙ toOver P X = 𝟭 _ := rfl
public def equivalence : OverChart P X ≌ P.Over ⊤ X where
  functor := toOver P X
  inverse := ofOver P X
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp U := Category.comp_id (𝟙 ((toOver P X).obj U))
end
public abbrev unit (P : MorphismProperty C) [P.ContainsIdentities] (X : C) : OverChart P X :=
  ⟨X, 𝟙 X, P.id_mem _⟩
public abbrev toUnit [P.ContainsIdentities] (U : OverChart P X) : U ⟶ unit P X :=
  ⟨U.hom, Category.comp_id _⟩
public abbrev join [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    OverChart P X :=
  ⟨V.left, (V.hom ≫ U.hom), P.comp_mem _ _ V.prop U.prop⟩
public abbrev joinHom [P.IsStableUnderComposition] (U : OverChart P X) (V : OverChart P U.left) :
    U.join V ⟶ U :=
  ⟨V.hom, rfl⟩
theorem Hom.prop [P.HasOfPostcompProperty P] {U V : OverChart P X} (f : U ⟶ V) :
    P f.left :=
  P.of_postcomp f.left V.hom V.prop (f.w.symm ▸ U.prop)
section
variable [HasPullbacks C] [P.IsStableUnderBaseChange]
public abbrev pull (U : OverChart P Y) (f : X ⟶ Y) : OverChart P X :=
  ⟨_, pullback.snd U.hom f, MorphismProperty.pullback_snd _ _ U.prop⟩
public abbrev fst (U : OverChart P Y) (f : X ⟶ Y) : (U.pull f).left ⟶ U.left :=
  pullback.fst _ _
theorem isPullback (U : OverChart P Y) (f : X ⟶ Y) :
    IsPullback (U.fst f) (U.pull f).hom U.hom f :=
  IsPullback.of_hasPullback _ _
end
theorem factor {U U' : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g : U.left ⟶ V.left} {g' : U'.left ⟶ V.left}
    (h : IsPullback g U.hom V.hom f) (h' : CommSq g' U'.hom V.hom f) :
    ∃ i : U' ⟶ U, (i.left ≫ g) = g' :=
  ⟨⟨h.lift _ _ h'.w, h.lift_snd ..⟩, h.lift_fst ..⟩
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem refine_square_equal {U : OverChart P X} {V : OverChart P Y} {f : X ⟶ Y}
    {g g' : U.left ⟶ V.left} (h : CommSq g U.hom V.hom f) (h' : CommSq g' U.hom V.hom f)
    {p : OverPoint Z X} (x : p.Lift U.hom) (he : (x.hom ≫ g) = (x.hom ≫ g')) :
    ∃ (W : OverChart P X) (y : p.Lift W.hom) (i : W ⟶ U),
      y.res i = x ∧ (i.left ≫ g) = (i.left ≫ g') := by
  obtain ⟨j, rfl⟩ := factor (V.isPullback f) h
  obtain ⟨j', rfl⟩ := factor (V.isPullback f) h'
  obtain ⟨W, y, i, hy, hi⟩ := OverPoint.refineEqual j j' x <| by
    refine OverPoint.Lift.ext <| (V.isPullback f).hom_ext ?_ (by simp)
    simpa [OverPoint.Lift.res] using he
  exact ⟨W, y, i, hy, by simp [← Category.assoc, ← comp_left, hi]⟩
end OverChart
namespace OverPoint.Lift
theorem cast_up {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} (x : p.Lift f) :
    (h ▸ x : q.Lift f).up = x.up := by
  cases h; rfl
@[simp] theorem res_up {p : OverPoint Z X} {U V : OverChart P X} (x : p.Lift U.hom)
    (i : U ⟶ V) : (x.res i).up = x.up.push i.left := rfl
theorem eq_cast {p q : OverPoint Z X} (h : p = q) {f : Y ⟶ X} {x : p.Lift f} {y : q.Lift f}
    (hu : y.up = x.up) :
    y = h ▸ x := by
  cases h; exact up_injective hu
end OverPoint.Lift
namespace OverSite
open OverPoint
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem site_map {U V : OverChart P X} (i : U ⟶ V) (p : OverPoint Z X) :
    (OverSite P Z X).map i p = fun x => x.res i := rfl
public def squareBasis (Z : ι → C) (f : X ⟶ Y) (V : OverChart P Y) :
    Sheets.Basis (S := OverSite P Z X) (fun p => (p.push f).Lift V.hom) where
  Basic {U} s := ∃ (g : U.left ⟶ V.left) (w : CommSq g U.hom V.hom f),
    s = fun _ x => x.map w
  res i _ hs := by
    obtain ⟨g, w, rfl⟩ := hs
    exact ⟨(i.left ≫ g), ⟨by rw [Category.assoc, w.w, i.w_assoc]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
  exists_basic y := by
    let h := V.isPullback f
    obtain ⟨x, hx⟩ := (Lift.map_bijective h).surjective y
    exact ⟨V.pull f, x, _, ⟨_, h.toCommSq, rfl⟩, hx⟩
  local_eq hs ht _ x he := by
    obtain ⟨g, w, rfl⟩ := hs
    obtain ⟨g', w', rfl⟩ := ht
    obtain ⟨W, y, i, hy, hi⟩ := OverChart.refine_square_equal w w' x (congrArg Lift.hom he)
    exact ⟨W, y, i, hy, fun q z => Lift.ext <| show CategoryStruct.comp (CategoryStruct.comp _ _) _ = CategoryStruct.comp (CategoryStruct.comp _ _) _ by
      rw [Category.assoc, Category.assoc, hi]⟩
variable (P Z) in
public abbrev map (f : X ⟶ Y) :
    Geom (OverSite P Z X) (OverSite P Z Y) where
  pt p := p.push f
  overS V := (squareBasis Z f V).generate
  map {V W} i := by
    apply (squareBasis Z f V).map
    rintro U s ⟨g, w, rfl⟩
    apply (squareBasis Z f W).good
    exact ⟨(g ≫ i.left), ⟨by rw [Category.assoc, i.w, w.w]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
@[simp] theorem map_pt (f : X ⟶ Y) (p : OverPoint Z X) :
    map P Z f p = p.push f := rfl
variable {f : X ⟶ Y} {U : OverChart P X} {V : OverChart P Y} {g : U.left ⟶ V.left}
theorem square_good (w : CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Good (U := U) (fun _ x => x.map w) :=
  (squareBasis ..).good ⟨_, w, rfl⟩
public def square (Z : ι → C) (w : CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Sec U :=
  Sheets.mkSec _ _ (square_good w)
@[simp] theorem square_app (w : CommSq g U.hom V.hom f) (p : OverPoint Z X)
    (x : p.Lift U.hom) :
    square Z w p x = x.map w := rfl
theorem triangle_global (g : X ⟶ V.left) (w : (g ≫ V.hom) = f) :
    ((map P Z f).overS V).Global (fun p => ⟨(p.hom ≫ g), by simp [w]⟩) := by
  intro U
  have w' : CommSq ((U.hom ≫ g)) U.hom V.hom f := ⟨by rw [Category.assoc, w]⟩
  exact (square_good w').congr fun p x => Lift.ext (x.fac_assoc _)
theorem taut_global (V : OverChart P Y) :
    ((map P Z V.hom).overS V).Global (fun p => p.taut V.hom) :=
  fun U => (triangle_global _ (Category.id_comp V.hom) U).congr fun _ _ =>
    Lift.ext (Category.comp_id _)
public def taut (Z : ι → C) (V : OverChart P Y) :
    ((map P Z V.hom).overS V).Sections :=
  Sheets.mkGlobal _ _ (taut_global V)
theorem from_over {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃g : U.left ⟶ V.left⦄ (w : CommSq g U.hom V.hom f),
      a.Good (U := U) (fun p x => m p (x.map w))) :
    ((map P Z f).overS V).Map a m :=
  (squareBasis ..).map (by rintro _ _ ⟨_, w, rfl⟩; exact h w)
theorem from_pull {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {B : OverPoint Z Y → Type*} {b : Sheets (S := OverSite P Z Y) B}
    {m : ∀ p : OverPoint Z X, B (p.push f) → A p}
    (h : ∀ ⦃U : OverChart P X⦄ ⦃V : OverChart P Y⦄ ⦃g : U.left ⟶ V.left⦄
      (w : CommSq g U.hom V.hom f) (s : b.Sec V),
      a.Good (U := U) (fun p x => m p (s (p.push f) (x.map w)))) :
    ((map P Z f).pullSheets b).Map a m :=
  (map P Z f).from_pull fun _ s => from_over fun _ _ w => h w s
variable (P Z)
@[simp] theorem map_id :
    map P Z (𝟙 X) = Geom.id (OverSite P Z X) := by
  symm
  refine Geom.ext (fun p => (p.push_id).symm) fun U => Sheets.Good.map ?_
  have w : CommSq (𝟙 _) U.hom U.hom (𝟙 _) := ⟨by simp⟩
  exact (square_good w).congr fun p x => Lift.eq_cast _ <| by
    exact (Lift.up_map ..).trans (push_id _)
theorem map_comp {T : C} (f : X ⟶ Y) (g : Y ⟶ T) :
    map P Z ((f ≫ g)) = (map P Z g).comp (map P Z f) := by
  refine Geom.ext (fun p => p.push_comp f g) fun V => from_over ?_
  intro U h w
  let pb := V.isPullback g
  obtain ⟨k, rfl, hk⟩ := pb.exists_lift h ((U.hom ≫ f)) (by rw [w.w, Category.assoc])
  exact ((map P Z f).pull_good (square_good ⟨hk⟩) (square_good pb.toCommSq)).congr
    fun p x => Lift.eq_cast _ <| by
      rw [Lift.up_map, Lift.up_map, Lift.up_map, push_comp]
variable {P Z}
theorem from_over_pullback {A : OverPoint Z X → Type*} {a : Sheets (S := OverSite P Z X) A}
    {m : ∀ p : OverPoint Z X, (p.push f).Lift V.hom → A p}
    (h : IsPullback g U.hom V.hom f)
    (hm : a.Good (U := U) (fun p x => m p (x.map h.toCommSq))) :
    ((map P Z f).overS V).Map a m := by
  apply from_over
  intro U' g' w
  obtain ⟨i, rfl⟩ := OverChart.factor h w
  exact (hm.res i).congr fun p x => congrArg (m p) (Lift.ext (Category.assoc ..))
end OverSite
end OAI.NumberTheory.Transcendence
end
end
end

-- Drive.RSys
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local
variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable (V : Vertex K ι)
public def galC (p : Nat.Primes) : GK K →* GL ι ℂ :=
  (GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p))).comp V.gal
lemma galC_apply (p : Nat.Primes) (σ : GK K) :
    V.galC p σ =
      GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p)) (V.gal σ) := rfl
public def sys (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) ι where
  P := V.P
  T i := V.galC i.1 i.2
@[simp]
lemma sys_P (S : Set Nat.Primes) :
    (V.sys S).P = V.P := rfl
@[simp]
lemma sys_T (S : Set Nat.Primes) (i : ↥S × ↥(GK K)) :
    (V.sys S).T i = V.galC i.1 i.2 := rfl
lemma baseChange_sys {S T : Set Nat.Primes} (h : K ≤ L) (hS : T ⊆ S) :
    (V.baseChange h).sys T =
      (V.sys S).restrict qbar
        (Prod.map (Set.inclusion hS) (Subgroup.inclusion (GK_antitone h))) := rfl
@[simp]
lemma baseChange_galC (h : K ≤ L) (p : Nat.Primes) (σ : GK L) :
    (V.baseChange h).galC p σ = V.galC p (Subgroup.inclusion (GK_antitone h) σ) :=
  rfl
@[simp]
lemma unit_galC (p : Nat.Primes) (σ : GK K) : (unit K ι).galC p σ = 1 :=
  by rw [galC_apply, unit_gal, map_one]
lemma unit_sys (S : Set Nat.Primes) :
    (unit K ι).sys S = RSys.trivialSys qbar (↥S × ↥(GK K)) ι :=
  RSys.ext rfl (funext fun _ => unit_galC _ _)
@[simp]
lemma reindex_galC (e : ι ≃ J) (p : Nat.Primes) (σ : GK K) :
    (V.reindex e).galC p σ = glReindex e (V.galC p σ) := rfl
lemma reindex_sys (e : ι ≃ J) (S : Set Nat.Primes) :
    (V.reindex e).sys S = (V.sys S).reindex e := rfl
@[simp]
lemma sum_galC (W : Vertex K J) (p : Nat.Primes) (σ : GK K) :
    (V.sum W).galC p σ = glSum (V.galC p σ, W.galC p σ) :=
  map_glSum _ _ _
lemma sum_sys (W : Vertex K J) (S : Set Nat.Primes) :
    (V.sum W).sys S = (V.sys S).sum (W.sys S) :=
  RSys.ext rfl (funext fun _ => sum_galC _ _ _ _)
@[simp]
lemma copies_galC (p : Nat.Primes) (σ : GK K) :
    (V.copies J).galC p σ = glCopies J (V.galC p σ) :=
  map_glCopies _ _ _
@[simp]
lemma sigma_galC {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]
    (W : ∀ i, Vertex K (δ i)) (p : Nat.Primes) (σ : GK K) :
    (sigma W).galC p σ = glBlock (fun i => (W i).galC p σ) :=
  map_glBlock _ _
end OAI.NumberTheory.Transcendence.Drive.Vertex
end
end
end

-- Curves.Paths.ProBetti
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Series Function Matrix
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {w x y z : X}
section
variable {R S α β γ : Type u} {n : ℕ}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [CompactSpace S] [TotallyDisconnectedSpace S]
namespace PathBasis
variable (b : PathBasis X α)
theorem extendable_betti : ProPath.Extendable (b.betti R n : πpath x y → _) := by
  refine ProPath.extendable_of_hom
    ((magnusPrincipal R (.fin n)).comp (b.loops x).toMonoidHom)
    (fun p g => b.betti R n p * g.val) (fun p => continuous_const.mul continuous_subtype_val)
    (fun l p => (b.betti_trans l p).symm)
public def proBetti (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ) : ProPath x y → TWords R α n :=
  b.extendable_betti.extension
@[simp] theorem proBetti_of (p : πpath x y) :
    b.proBetti R n (.of p) = b.betti R n p := b.extendable_betti.extension_of _
theorem continuous_proBetti :
    Continuous (b.proBetti R n : ProPath x y → _) :=
  b.extendable_betti.continuous_extension
@[simp] theorem proBetti_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    b.proBetti R n (p.cast h k) = b.proBetti R n p := by subst_vars; rfl
@[simp] theorem aug_proBetti (p : ProPath x y) : aug (b.proBetti R n p) = 1 := by
  induction p using ProPath.induction
  · exact isClosed_eq (Series.continuous_aug.comp b.continuous_proBetti) continuous_const
  · simp
theorem isUnit_proBetti (p : ProPath x y) : IsUnit (b.proBetti R n p) :=
  isUnit_of_aug_one (b.aug_proBetti p)
@[simp] theorem proBetti_refl (x : X) : b.proBetti R n (.refl x) = 1 := by
  rw [← ProPath.of_refl, proBetti_of, betti_refl]
@[simp] theorem proBetti_trans (p : ProPath x y) (q : ProPath y z) :
    b.proBetti R n (p.trans q) = b.proBetti R n q * b.proBetti R n p := by
  induction p, q using ProPath.induction₂
  · exact isClosed_eq (b.continuous_proBetti.comp ProPath.continuous_trans) ((b.continuous_proBetti.comp continuous_snd).mul (b.continuous_proBetti.comp continuous_fst))
  · rw [← ProPath.of_trans, proBetti_of, proBetti_of, proBetti_of, betti_trans]
@[simp] theorem proBetti_symm (p : ProPath x y) :
    b.proBetti R n p.symm = Ring.inverse (b.proBetti R n p) :=
  (b.isUnit_proBetti p).mul_left_cancel (by
    rw [← proBetti_trans, Ring.mul_inverse_cancel _ (b.isUnit_proBetti p)]; simp)
theorem map_proBetti {φ : R →+* S} (h : Continuous φ) (p : ProPath x y) :
    Series.map φ (b.proBetti R n p) = b.proBetti S n p := by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_map h).comp b.continuous_proBetti)
      b.continuous_proBetti
  · simp
@[simp] theorem trunc_proBetti {m : ℕ} (h : Bound.fin m ≤ .fin n) (p : ProPath x y) :
    trunc h (b.proBetti R n p) = b.proBetti R m p := by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_trunc h).comp b.continuous_proBetti) b.continuous_proBetti
  · simp
theorem range_proBetti :
    Set.range (b.proBetti R n : ProPath x y → _) =
      closure (Set.range (b.betti R n : πpath x y → _)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p using ProPath.induction
    · exact isClosed_closure.preimage b.continuous_proBetti
    · exact subset_closure ⟨_, (b.proBetti_of _).symm⟩
  · exact closure_minimal (by rintro _ ⟨p,rfl⟩; exact ⟨_, b.proBetti_of p⟩)
      (isCompact_range b.continuous_proBetti).isClosed
variable [Finite α]
theorem range_proBetti_of_finite [Finite R] :
    Set.range (b.proBetti R n : ProPath x y → _) =
      Set.range (b.betti R n : πpath x y → _) := by
  rw [range_proBetti, (Set.toFinite _).isClosed.closure_eq]
theorem exists_betti_eq [Finite R] (p : ProPath x y) :
    ∃ q : πpath x y, b.betti R n q = b.proBetti R n p :=
  show b.proBetti R n p ∈ Set.range (b.betti R n : πpath x y → _) from
    b.range_proBetti_of_finite.subset (Set.mem_range_self p)
@[simp] theorem push_proBetti (b' : PathBasis Y β) (f : C(X,Y)) (p : ProPath x y) :
    b.push R n b' f x y (b.proBetti R n p) =
      b'.proBetti R n (p.map f) := by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_linear _).comp b.continuous_proBetti) (b'.continuous_proBetti.comp (ProPath.continuous_map f))
  · simp
@[simp] theorem changeBasis_proBetti [Finite β] (b' : PathBasis X β) (p : ProPath x y) :
    b.changeBasis R n b' x y (b.proBetti R n p) =
      b'.proBetti R n p := by
  simpa [push_id_eq] using b.push_proBetti (R := R) (n := n) b' (.id X) p
@[simp] theorem transport_proBetti [Finite β] (b' : PathBasis X β)
    (p : πpath x y) (q : ProPath w x) :
    b.transport R n b' w p (b.proBetti R n q) =
      b'.proBetti R n (q.trans (.of p)) := by simp [transport_apply]
theorem proBetti_ext (x y : X) {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TWords R α n →ₗ[R] M}
    (h : ∀ p : ProPath x y, f (b.proBetti R n p) = g (b.proBetti R n p)) : f = g :=
  b.betti_ext x y (fun p => by simpa using h (.of p))
theorem matrix_ext_pro (x y : X) {ι : Type*} {A B : Matrix ι (Word α n) R}
    (h : ∀ p : ProPath x y,
      A *ᵥ (b.proBetti R n p).coeff = B *ᵥ (b.proBetti R n p).coeff) : A = B :=
  b.matrix_ext x y (fun p => by simpa using h (.of p))
variable [DecidableEq α]
theorem transportGL_mulVec_proBetti (b' : PathBasis X α)
    (p : πpath x y) (q : ProPath w x) :
    (b.transportGL R n b' w p).val *ᵥ (b.proBetti R n q).coeff =
      (b'.proBetti R n (q.trans (.of p))).coeff := by
  rw [transportGL_val, toMatrix_mulVec, LinearEquiv.coe_coe, transport_proBetti]
theorem gl_ext_pro (x y : X) {A B : GL (Word α n) R}
    (h : ∀ p : ProPath x y,
      A.val *ᵥ (b.proBetti R n p).coeff = B.val *ᵥ (b.proBetti R n p).coeff) : A = B :=
  Units.ext (b.matrix_ext_pro x y h)
end PathBasis
public structure ProPathMap (f : X → Y) where
  map {x y : X} : ProPath x y → ProPath (f x) (f y)
  map_trans {x y z : X} (p : ProPath x y) (q : ProPath y z) :
    map (p.trans q) = (map p).trans (map q)
  continuous_map {x y : X} : Continuous (map (x := x) (y := y))
theorem _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.ext.{_su0} {X Y : Type _su0} {inst : TopologicalSpace.{_su0} X} {inst_1 : TopologicalSpace.{_su0} Y} {f : X → Y} {x y : OAI.NumberTheory.Transcendence.Curves.ProPathMap.{_su0} f} : Eq.{_su0 + 1} (@OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_su0} X Y inst inst_1 f x) (@OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_su0} X Y inst inst_1 f y) → Eq.{_su0 + 1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.ext_iff.{_su0} {X Y : Type _su0} {inst : TopologicalSpace.{_su0} X} {inst_1 : TopologicalSpace.{_su0} Y} {f : X → Y} {x y : OAI.NumberTheory.Transcendence.Curves.ProPathMap.{_su0} f} : Eq.{_su0 + 1} x y ↔ Eq.{_su0 + 1} (@OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_su0} X Y inst inst_1 f x) (@OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_su0} X Y inst inst_1 f y) := by cases x; cases y; simp
@[simp] theorem _simp_44e9_map_trans_1.{_su0} : ∀ {X Y : Type _su0} [inst : TopologicalSpace.{_su0} X] [inst_1 : TopologicalSpace.{_su0} Y] {f : X → Y} (self : OAI.NumberTheory.Transcendence.Curves.ProPathMap.{_su0} f) {x y z : X} (p : OAI.NumberTheory.Transcendence.Curves.ProPath.{_su0} x y) (q : OAI.NumberTheory.Transcendence.Curves.ProPath.{_su0} y z), Eq.{_su0 + 1} (OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_su0} self (OAI.NumberTheory.Transcendence.Curves.ProPath.trans.{_su0} p q)) (OAI.NumberTheory.Transcendence.Curves.ProPath.trans.{_su0} (OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_su0} self p) (OAI.NumberTheory.Transcendence.Curves.ProPathMap.map.{_su0} self q)) := @_root_.OAI.NumberTheory.Transcendence.Curves.ProPathMap.map_trans.{_su0}
variable {f : X → Y} {g : Y → Z}
namespace ProPathMap
variable (F : ProPathMap f)
@[simp] theorem map_refl (x : X) : F.map (.refl x) = .refl (f x) := by
  apply (ProPath.trans_left_cancel_iff (F.map (.refl x)) ..).mp
  rw [← map_trans]
  simp
@[simp] theorem map_symm (p : ProPath x y) : F.map p.symm = (F.map p).symm := by
  apply (ProPath.trans_left_cancel_iff (F.map p) ..).mp
  rw [← map_trans]
  simp
@[simp] theorem map_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    F.map (p.cast h k) = (F.map p).cast (congrArg f h) (congrArg f k) := by subst_vars; rfl
public def comp (G : ProPathMap g) (F : ProPathMap f) : ProPathMap (g ∘ f) where
  map p := G.map (F.map p)
  map_trans := by simp
  continuous_map := G.continuous_map.comp F.continuous_map
@[simp] theorem comp_map (G : ProPathMap g) (p : ProPath x y) :
    (G.comp F).map p = G.map (F.map p) := rfl
public def ofContinuousMap (f : C(X,Y)) : ProPathMap f where
  map := ProPath.map f
  map_trans := ProPath.map_trans f
  continuous_map := ProPath.continuous_map f
@[simp] theorem ofContinuousMap_map (f : C(X,Y)) (p : ProPath x y) :
    (ofContinuousMap f).map p = p.map f := rfl
end ProPathMap
namespace PathBasis
variable (b : PathBasis X α)
public def proPull (b' : PathBasis Y β) (R : Type u) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (F : ProPathMap f) : PathSeries X R β n where
  app p := b'.proBetti R n (F.map (.of p))
  aug_app := by simp
  app_trans := by simp
@[simp] theorem proPull_app (b' : PathBasis Y β) (F : ProPathMap f) (p : πpath x y) :
    (b'.proPull R n F).app p = b'.proBetti R n (F.map (.of p)) := rfl
variable [Finite α]
public def proPush (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (b' : PathBasis Y β) (F : ProPathMap f) (x y : X) :
    TWords R α n →ₗ[R] TWords R β n :=
  b.lift (b'.proPull R n F) x y
section
variable (b' : PathBasis Y β) (F : ProPathMap f)
@[simp] theorem proPush_proBetti (p : ProPath x y) :
    b.proPush R n b' F x y (b.proBetti R n p) =
      b'.proBetti R n (F.map p) := by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_linear _).comp b.continuous_proBetti) (b'.continuous_proBetti.comp F.continuous_map)
  · rw [proBetti_of, proPush, lift_betti, proPull_app]
@[simp] theorem proPush_betti (p : πpath x y) :
    b.proPush R n b' F x y (b.betti R n p) =
      b'.proBetti R n (F.map (.of p)) := by simp [proPush]
theorem proPush_comp [Finite β] (b'' : PathBasis Z γ) (G : ProPathMap g) (x y : X) :
    b.proPush R n b'' (G.comp F) x y =
      (b'.proPush R n b'' G (f x) (f y)).comp (b.proPush R n b' F x y) :=
  b.proBetti_ext x y (by simp)
@[simp] theorem proPush_ofContinuousMap (f : C(X,Y)) (x y : X) :
    b.proPush R n b' (.ofContinuousMap f) x y = b.push R n b' f x y :=
  b.proBetti_ext x y (by simp)
theorem proPush_mul (x y z : X) (u v : TWords R α n) :
    b.proPush R n b' F x z (u * v) =
      b.proPush R n b' F y z u * b.proPush R n b' F x y v :=
  b.lift_mul ..
@[simp] theorem proPush_one (x : X) : b.proPush R n b' F x x 1 = 1 := by
  simp [proPush]
@[simp] theorem aug_proPush (x y : X) (u : TWords R α n) :
    aug (b.proPush R n b' F x y u) = aug u :=
  b.aug_lift ..
theorem orderGE_proPush (x y : X) {u : TWords R α n} {m : ℕ} (h : u.OrderGE m) :
    (b.proPush R n b' F x y u).OrderGE m :=
  b.orderGE_lift _ _ _ h
theorem map_proPush {φ : R →+* S} (h : Continuous φ) (x y : X) (u : TWords R α n) :
    Series.map φ (b.proPush R n b' F x y u) = b.proPush S n b' F x y (Series.map φ u) :=
  b.map_lift _ _ φ x y (fun _ => b'.map_proBetti h _) _
theorem trunc_proPush {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (x y : X) (u : TWords R α n) :
    trunc h (b.proPush R n b' F x y u) = b.proPush R m b' F x y (trunc h u) :=
  b.trunc_lift _ _ h x y (fun _ => b'.trunc_proBetti _ _) _
variable [Finite β]
theorem proPush_surjective (hs : Surjective (F.map (x := x) (y := y))) :
    Surjective (b.proPush R n b' F x y) := by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q,hq⟩ := hs (.of p)
    exact ⟨b.proBetti R n q, by rw [proPush_proBetti, hq, proBetti_of]⟩
end
theorem proPush_bijective (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    Bijective (b.proPush R n b' F x y) :=
  OrzechProperty.bijective_of_surjective_of_injective .id _ injective_id
    (b.proPush_surjective b' F hs)
variable [DecidableEq α]
public def proPushGL (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    GL (Word α n) R :=
  ((isUnit_toMatrix _).mpr (b.proPush_bijective b' F hs)).unit
section
variable (b' : PathBasis Y α) (F : ProPathMap f)
  (hs : Surjective (F.map (x := x) (y := y)))
theorem proPushGL_val :
    (b.proPushGL R n b' F hs).val = toMatrix (b.proPush R n b' F x y) := rfl
theorem proPushGL_mulVec (u : TWords R α n) :
    (b.proPushGL R n b' F hs).val *ᵥ u.coeff = (b.proPush R n b' F x y u).coeff :=
  toMatrix_mulVec _ _
theorem proPushGL_proBetti (p : ProPath x y) :
    (b.proPushGL R n b' F hs).val *ᵥ (b.proBetti R n p).coeff =
      (b'.proBetti R n (F.map p)).coeff := by
  rw [proPushGL_mulVec, proPush_proBetti]
theorem map_proPushGL {φ : R →+* S} (h : Continuous φ) :
    GeneralLinearGroup.map φ (b.proPushGL R n b' F hs) =
      b.proPushGL S n b' F hs :=
  Units.ext ((toMatrix_map_iff (b.proPush R n b' F x y)
    (b.proPush S n b' F x y) φ).mpr (b.map_proPush _ _ h x y))
end
theorem embedding_units {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] [CompactSpace M] :
    Topology.IsEmbedding (Units.val : Mˣ → _) :=
  (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding
variable {D : Type*} [TopologicalSpace D]
theorem continuous_gl_iff (x y : X) {A : D → GL (Word α n) R} :
    Continuous A ↔ ∀ p : ProPath x y,
      Continuous (fun d => (A d).val *ᵥ (b.proBetti R n p).coeff) := by
  have : CompactSpace (Matrix (Word α n) (Word α n) R) :=
    inferInstanceAs (CompactSpace (Word α n → Word α n → R))
  constructor
  · exact fun h _ => (Units.continuous_val.comp h).matrix_mulVec continuous_const
  intro h
  rw [embedding_units.continuous_iff]
  have hc (v : TWords R α n) : Continuous (fun d => (A d).val *ᵥ v.coeff) := by
    induction v using b.betti_induction x y with
    | add v w i j =>
      change Continuous (fun d => (A d).val *ᵥ (v.coeff + w.coeff))
      simp only [mulVec_add]
      exact i.add j
    | smul r v i =>
      change Continuous (fun d => (A d).val *ᵥ (r • v.coeff))
      simp only [mulVec_smul]
      exact (continuous_const (y := r)).smul i
    | path p => simpa using h (.of p)
  apply continuous_matrix
  intro i j
  simpa [Function.comp_def] using
    (continuous_apply i).comp (hc (.ofFn (Pi.single j 1)))
end PathBasis
end
variable {R S α β : Type u} [CommRing R] [CommRing S] {n : ℕ}
namespace Series
public def magnusImage (R α : Type*) [CommRing R] (n : ℕ) : Submonoid (TWords R α n) :=
  MonoidHom.mrange (magnus R (.fin n))
@[simp] theorem magnus_mem (g : FreeGroup α) :
    magnus R (.fin n) g ∈ magnusImage R α n := ⟨g, rfl⟩
theorem magnusImage_le : magnusImage R α n ≤ principal R α (.fin n) := by
  rintro _ ⟨g,rfl⟩
  exact aug_magnus _
@[simp] theorem aug_magnusImage (a : magnusImage R α n) : aug a.val = 1 :=
  magnusImage_le a.property
theorem isUnit_magnusImage (a : magnusImage R α n) : IsUnit a.val :=
  isUnit_of_aug_one (aug_magnusImage a)
theorem inverse_mem_magnusImage {a : TWords R α n} (ha : a ∈ magnusImage R α n) :
    Ring.inverse a ∈ magnusImage R α n := by
  obtain ⟨g,rfl⟩ := ha
  exact ⟨g⁻¹, congrArg Subtype.val (map_inv (magnusPrincipal R (.fin n)) g)⟩
public instance : Group (magnusImage R α n) where
  inv a := ⟨Ring.inverse a.val, inverse_mem_magnusImage a.property⟩
  inv_mul_cancel a := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_magnusImage a))
@[simp] theorem coe_magnusImage_inv (a : magnusImage R α n) :
    (a⁻¹).val = Ring.inverse a.val := rfl
public def principalProdEquiv : principal R α (.fin n) × R ≃ TWords R α n where
  toFun p := p.1.val - 1 + algebraMap _ _ p.2
  invFun v := (⟨v - algebraMap _ _ (aug v) + 1, by simp⟩, aug v)
  left_inv := by rintro ⟨a,r⟩; simp
  right_inv := by intro v; simp
theorem card_principal_mul [Finite α] :
    Nat.card (principal R α (.fin n)) * Nat.card R =
      Nat.card R ^ Fintype.card (Word α n) := by
  rw [← Nat.card_prod, Nat.card_congr principalProdEquiv, Nat.card_congr coeffEquiv,
      Nat.card_fun, ← Nat.card_eq_fintype_card]
theorem card_principal [Finite α] [Finite R] :
    Nat.card (principal R α (.fin n)) =
      Nat.card R ^ (Fintype.card (Word α n) - 1) := by
  apply mul_right_cancel₀ (show Nat.card R ≠ 0 from Nat.card_pos.ne')
  rw [card_principal_mul, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
theorem card_magnusImage_dvd [Finite α] :
    Nat.card (magnusImage R α n) ∣ Nat.card R ^ Fintype.card (Word α n) := by
  rw [← card_principal_mul]
  exact dvd_mul_of_dvd_left
    (Subgroup.card_dvd_of_injective _ (Submonoid.inclusion_injective magnusImage_le)) _
theorem card_magnusImage_le [Finite α] [Finite R] :
    Nat.card (magnusImage R α n) ≤ Nat.card R ^ Fintype.card (Word α n) :=
  Nat.le_of_dvd (pow_pos Nat.card_pos _) card_magnusImage_dvd
theorem map_mem_magnusImage (φ : R →+* S) {a : TWords R α n}
    (ha : a ∈ magnusImage R α n) : map φ a ∈ magnusImage S α n := by
  obtain ⟨g,rfl⟩ := ha
  simp
public def mapImage (φ : R →+* S) : magnusImage R α n →* magnusImage S α n where
  toFun a := ⟨map φ a.val, map_mem_magnusImage φ a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)
@[simp] theorem coe_mapImage (φ : R →+* S) (a : magnusImage R α n) :
    (mapImage φ a).val = map φ a.val := rfl
theorem mapImage_surjective (φ : R →+* S) :
    Surjective (mapImage (α := α) (n := n) φ) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨⟨_,magnus_mem g⟩, Subtype.ext (map_magnus φ g)⟩
end Series
namespace PathBasis
variable (b : PathBasis X α)
@[simp] theorem betti_mem (p : πpath x y) :
    b.betti R n p ∈ magnusImage R α n :=
  magnus_mem _
theorem range_betti :
    Set.range (b.betti R n : πpath x y → _) = (magnusImage R α n : Set _) :=
  b.equiv.surjective.range_comp _
public def bettiLabel (R : Type u) [CommRing R] (n : ℕ) (p : πpath x y) :
    magnusImage R α n := ⟨_, b.betti_mem p⟩
@[simp] theorem coe_bettiLabel (p : πpath x y) :
    (b.bettiLabel R n p).val = b.betti R n p := rfl
theorem bettiLabel_surjective : Surjective (b.bettiLabel R n : πpath x y → _) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨b.equiv.symm g, Subtype.ext (by simp [betti])⟩
@[simp] theorem bettiLabel_trans (p : πpath x y) (q : πpath y z) :
    b.bettiLabel R n (p.trans q) = b.bettiLabel R n q * b.bettiLabel R n p :=
  Subtype.ext (b.betti_trans p q)
@[simp] theorem bettiLabel_refl (x : X) : b.bettiLabel R n (.refl x) = 1 :=
  Subtype.ext (b.betti_refl x)
@[simp] theorem bettiLabel_symm (p : πpath x y) :
    b.bettiLabel R n p.symm = (b.bettiLabel R n p)⁻¹ :=
  Subtype.ext (b.betti_symm _)
@[simp] theorem mapImage_bettiLabel (φ : R →+* S) (p : πpath x y) :
    mapImage φ (b.bettiLabel R n p) = b.bettiLabel S n p :=
  Subtype.ext (b.map_betti φ _)
public def bettiAction (R : Type u) [CommRing R] (n : ℕ) :
    PathAction (fun _ : X => magnusImage R α n) where
  act p := Equiv.mulLeft (b.bettiLabel R n p)
  act_trans p q a := by simp
@[simp] theorem bettiAction_act (p : πpath x y) (a : magnusImage R α n) :
    (b.bettiAction R n).act p a = b.bettiLabel R n p * a := rfl
variable [Finite α] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
@[simp] theorem proBetti_mem (p : ProPath x y) :
    b.proBetti R n p ∈ magnusImage R α n := by
  obtain ⟨q,h⟩ := b.exists_betti_eq (R := R) (n := n) p
  rw [← h]
  exact b.betti_mem q
public def proLabel (R : Type u) [CommRing R] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
    (n : ℕ) (p : ProPath x y) : magnusImage R α n :=
  ⟨_, b.proBetti_mem p⟩
@[simp] theorem coe_proLabel (p : ProPath x y) :
    (b.proLabel R n p).val = b.proBetti R n p := rfl
theorem continuous_proLabel :
    Continuous (b.proLabel R n : ProPath x y → _) :=
  b.continuous_proBetti.subtype_mk _
@[simp] theorem proLabel_of (p : πpath x y) :
    b.proLabel R n (.of p) = b.bettiLabel R n p :=
  Subtype.ext (b.proBetti_of p)
@[simp] theorem proLabel_trans (p : ProPath x y) (q : ProPath y z) :
    b.proLabel R n (p.trans q) = b.proLabel R n q * b.proLabel R n p :=
  Subtype.ext (b.proBetti_trans p q)
@[simp] theorem proLabel_refl (x : X) : b.proLabel R n (.refl x) = 1 :=
  Subtype.ext (b.proBetti_refl x)
@[simp] theorem proLabel_symm (p : ProPath x y) :
    b.proLabel R n p.symm = (b.proLabel R n p)⁻¹ :=
  Subtype.ext (b.proBetti_symm p)
@[simp] theorem mapImage_proLabel [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (φ : R →+* S) (p : ProPath x y) :
    mapImage φ (b.proLabel R n p) = b.proLabel S n p :=
  Subtype.ext (b.map_proBetti continuous_of_discreteTopology p)
theorem proLabel_surjective : Surjective (b.proLabel R n : ProPath x y → _) := by
  intro a
  obtain ⟨p,rfl⟩ := b.bettiLabel_surjective (x := x) (y := y) a
  exact ⟨_, b.proLabel_of p⟩
@[simp] theorem bettiAction_proAct (p : ProPath x y) (a : magnusImage R α n) :
    (b.bettiAction R n).proAct p a = b.proLabel R n p * a := by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.bettiAction R n).lc a).continuous (b.continuous_proLabel.mul continuous_const)
  · simp
theorem proPush_mem [Finite β] (b' : PathBasis Y β)
    {f : X → Y} (F : ProPathMap f) (x y : X) {a : TWords R α n}
    (h : a ∈ magnusImage R α n) :
    b.proPush R n b' F x y a ∈ magnusImage R β n := by
  obtain ⟨p,rfl⟩ : ∃ p : πpath x y, b.betti R n p = a := b.range_betti.symm.subset h
  simp
end PathBasis
namespace Series
variable [Finite α] [DecidableEq α]
public def principalGL : principal R α (.fin n) →* GL (Word α n) R :=
  MonoidHom.toHomUnits
    (leftMatrix.toMonoidHom.comp (principal R α (.fin n)).subtype)
theorem principalGL_val (u : principal R α (.fin n)) :
    (principalGL u).val = leftMatrix u.val := rfl
theorem leftMatrix_injective :
    Injective (leftMatrix (R := R) (α := α) (n := n)) := by
  intro f g h
  have e := congrArg (fun A => A *ᵥ (1 : TWords R α n).coeff) h
  rw [leftMatrix_mulVec, leftMatrix_mulVec, mul_one, mul_one] at e
  exact coeff_injective e
theorem principalGL_injective :
    Injective (principalGL (R := R) (α := α) (n := n)) :=
  fun _ _ h => Subtype.ext (leftMatrix_injective (congrArg Units.val h))
public def labelGL : magnusImage R α n →* GL (Word α n) R :=
  principalGL.comp (Submonoid.inclusion magnusImage_le)
theorem labelGL_val (a : magnusImage R α n) :
    (labelGL a).val = leftMatrix a.val := rfl
theorem labelGL_injective :
    Injective (labelGL (R := R) (α := α) (n := n)) :=
  principalGL_injective.comp (Submonoid.inclusion_injective _)
@[simp] theorem map_labelGL (φ : R →+* S) (a : magnusImage R α n) :
    GeneralLinearGroup.map φ (labelGL a) = labelGL (mapImage φ a) :=
  Units.ext (map_leftMatrix _ _)
end Series
namespace PathBasis
variable [Finite α] [DecidableEq α] (b : PathBasis X α)
theorem transportGL_same_eq (a : X) (p : πpath x y) :
    b.transportGL R n b a p = labelGL (b.bettiLabel R n p) :=
  Units.ext (b.transportGL_same a p)
public def glAction (R : Type u) [CommRing R] (n : ℕ) :
    PathAction (fun _ : X => GL (Word α n) R) where
  act p := Equiv.mulLeft (labelGL (b.bettiLabel R n p))
  act_trans p q g := by
    change labelGL _ * g = _
    rw [bettiLabel_trans, map_mul, mul_assoc]
    rfl
@[simp] theorem glAction_act (p : πpath x y) (g : GL (Word α n) R) :
    (b.glAction R n).act p g = labelGL (b.bettiLabel R n p) * g := rfl
variable [Finite R] [TopologicalSpace R] [DiscreteTopology R]
@[simp] theorem glAction_proAct (p : ProPath x y) (g : GL (Word α n) R) :
    (b.glAction R n).proAct p g = labelGL (b.proLabel R n p) * g := by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.glAction R n).lc g).continuous
      ((show Continuous (fun a => labelGL a * g) from
        continuous_of_discreteTopology).comp b.continuous_proLabel)
  · simp
variable {f : X → Y} (b' : PathBasis Y α) (F : ProPathMap f)
theorem proPushGL_transport (p : ProPath x y)
    (h : Surjective (F.map (x := w) (y := x)))
    (k : Surjective (F.map (x := w) (y := y))) :
    b.proPushGL R n b' F k * labelGL (b.proLabel R n p) =
      labelGL (b'.proLabel R n (F.map p)) * b.proPushGL R n b' F h := by
  apply b.gl_ext_pro w x
  intro q
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    proPushGL_proBetti, labelGL_val, labelGL_val, leftMatrix_mulVec, leftMatrix_mulVec,
    coe_proLabel, coe_proLabel, ← proBetti_trans, proPushGL_proBetti, F.map_trans,
    proBetti_trans]
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- Deep.Et.Basis
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y : Scheme.{0}}
public structure AffineBasis (x : X.GeomPt) where
  Idx : Type
  [order : Preorder Idx]
  [directed : IsDirectedOrder Idx]
  [nonempty : Nonempty Idx]
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  pt (i : Idx) : x.Lift (map i)
  trans {i j : Idx} (h : i ≤ j) : Sp (ring j) ⟶ Sp (ring i)
  trans_id (i : Idx) : trans (le_refl i) = 𝟙 _
  trans_comp {i j k : Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (trans h₂ ≫ trans h₁) = trans (h₁.trans h₂)
  trans_map {i j : Idx} (h : i ≤ j) : (trans h ≫ map i) = map j
  pt_trans {i j : Idx} (h : i ≤ j) : ((pt j).hom ≫ trans h) = (pt i).hom
  dominates (i : Idx) {Y : Scheme.{0}} (f : Y ⟶ Sp (ring i)) [Etale f]
    (t : (pt i).up.Lift f) :
    ∃ j, ∃ h : i ≤ j, ∃ g : Sp (ring j) ⟶ Y, (g ≫ f) = trans h ∧ ((pt j).hom ≫ g) = t.hom
namespace AffineBasis
public noncomputable instance _inst_2dc2_order_1 : {X : AlgebraicGeometry.Scheme.{0}} → {x : X.GeomPt} → (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) → Preorder.{0} self.Idx := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.order
public noncomputable instance _inst_2dc2_directed_2 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x), IsDirectedOrder.{0} self.Idx := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.directed
public noncomputable instance _inst_2dc2_nonempty_3 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x), Nonempty.{1} self.Idx := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.nonempty
public noncomputable instance _inst_2dc2_cr_4 : {X : AlgebraicGeometry.Scheme.{0}} → {x : X.GeomPt} → (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) → (i : self.Idx) → CommRing.{0} (self.ring i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.cr
public noncomputable instance _inst_2dc2_et_5 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) (i : self.Idx), AlgebraicGeometry.Etale.{0} (self.map i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.et
@[simp] theorem _simp_trans_id {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) (i : self.Idx) : self.trans (le_refl i) = 𝟙 _ := self.trans_id i
@[simp] theorem _simp_trans_comp {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j k : self.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) : (self.trans h₂ ≫ self.trans h₁) = self.trans (h₁.trans h₂) := self.trans_comp h₁ h₂
@[simp] theorem trans_comp_assoc {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j k : self.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) {Z : AlgebraicGeometry.Scheme.{0}} (h : AlgebraicGeometry.Sp (self.ring i) ⟶ Z) : (self.trans h₂ ≫ ((self.trans h₁ ≫ h))) = (self.trans (h₁.trans h₂) ≫ h) := by rw [← CategoryTheory.Category.assoc, self.trans_comp h₁ h₂]
@[simp] theorem _simp_2dc2_trans_map_8 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (self.trans h) (self.map i)) (self.map j) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.trans_map
@[simp] theorem trans_map_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (self.trans h) (CategoryTheory.CategoryStruct.comp.{0, 1} (self.map i) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (self.map j) h_1) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.trans_map]
@[simp] theorem _simp_2dc2_pt_trans_9 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} (self.pt j)) (self.trans h)) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} (self.pt i)) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.pt_trans
@[simp] theorem pt_trans_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} (self : OAI.NumberTheory.Transcendence.OverPoint.AffineBasis x) {i j : self.Idx} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} (AlgebraicGeometry.Sp.{0} (self.ring i)) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} (self.pt j)) (CategoryTheory.CategoryStruct.comp.{0, 1} (self.trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} (self.pt i)) h_1) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.AffineBasis.pt_trans]
variable {x : X.GeomPt} (B : x.AffineBasis)
lemma exists_factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ i, ∃ g : Sp (B.ring i) ⟶ Y, (g ≫ f) = B.map i ∧ ((B.pt i).hom ≫ g) = t.hom := by
  obtain ⟨i⟩ := B.nonempty
  let p := pullback.lift (B.pt i).hom t.hom ((B.pt i).fac.trans t.fac.symm)
  obtain ⟨j, h, g, hg₁, hg₂⟩ := B.dominates i (pullback.fst (B.map i) f)
    ⟨p, pullback.lift_fst ..⟩
  change _ = p at hg₂
  refine ⟨j, (g ≫ pullback.snd _ _), ?_, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg₁, trans_map]
  · rw [← Category.assoc, hg₂]; exact pullback.lift_snd ..
end AffineBasis
public structure SmallAtlas (X : Scheme.{0}) where
  Idx : Type
  ring : Idx → Type
  [cr : ∀ i, CommRing (ring i)]
  map (i : Idx) : Sp (ring i) ⟶ X
  [et : ∀ i, Etale (map i)]
  covers {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y) :
    ∃ i, ∃ g : Sp (ring i) ⟶ Y, IsOpenImmersion g ∧ (g ≫ f) = map i ∧ y ∈ Set.range g
public noncomputable instance _inst_2dc2_cr_10 : {X : AlgebraicGeometry.Scheme.{0}} → (self : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X) → (i : self.Idx) → CommRing.{0} (self.ring i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.cr
public noncomputable instance _inst_2dc2_et_11 : ∀ {X : AlgebraicGeometry.Scheme.{0}} (self : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X) (i : self.Idx), AlgebraicGeometry.Etale.{0} (self.map i) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.et
public instance : Nonempty (SmallAtlas X) := by
  let e := equivSmallModel.{0} X.AffineEtale
  let R (i) := (e.inverse.obj i).left.unop
  refine ⟨{
    Idx := SmallModel.{0} X.AffineEtale
    ring := fun i => R i
    map := fun i => (e.inverse.obj i).hom
    et := fun i => (e.inverse.obj i).prop
    covers := ?_
  }⟩
  intro Y f _ y
  obtain ⟨A, g, hg, ⟨a, ha⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := y) (U := ⊤) trivial
  let U := Scheme.AffineEtale.mk ((g ≫ f))
  let i := e.functor.obj U
  let h := (Scheme.AffineEtale.Spec X ⋙ Scheme.Etale.forget X).mapIso (e.unitIso.app U).symm
  let l : Sp (R i) ⟶ Spec A := h.hom.left
  have : IsIso l := CategoryTheory.Functor.map_isIso (CategoryTheory.Over.forget X) h.hom
  refine ⟨i, (l ≫ g), inferInstance, ?_, ?_⟩
  · rw [Category.assoc]
    exact Over.w h.hom
  · obtain ⟨b, hb⟩ := l.surjective a
    exact ⟨b, show g (l b) = _ by rw [hb, ha]⟩
namespace SmallAtlas
variable (A : SmallAtlas X) (x : X.GeomPt)
public structure Nbhd where
  i : A.Idx
  pt : x.Lift (A.map i)
namespace Nbhd
variable {A x}
public abbrev sp (N : A.Nbhd x) := Sp (A.ring N.i)
public abbrev map (N : A.Nbhd x) : N.sp ⟶ X := A.map N.i
public structure Hom (M N : A.Nbhd x) where
  left : M.sp ⟶ N.sp
  w : (left ≫ N.map) = M.map
  fac : (M.pt.hom ≫ left) = N.pt.hom
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N} : Eq.{1} x_1.left y.left → Eq.{1} x_1 y := by cases x_1; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.ext_iff {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} {x_1 y : M.Hom N} : Eq.{1} x_1 y ↔ Eq.{1} x_1.left y.left := by cases x_1; cases y; simp
@[simp] theorem _simp_2dc2_w_12 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left N.map) M.map := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w
@[simp] theorem Hom.w_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} self.left (CategoryTheory.CategoryStruct.comp.{0, 1} N.map h)) (CategoryTheory.CategoryStruct.comp.{0, 1} M.map h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.w]
@[simp] theorem _simp_2dc2_fac_13 : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} M.pt) self.left) (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} N.pt) := @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac
@[simp] theorem Hom.fac_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} {A : OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas X} {x : X.GeomPt} {M N : A.Nbhd x} (self : M.Hom N) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} N.sp Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} M.pt) (CategoryTheory.CategoryStruct.comp.{0, 1} self.left h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.hom.{1} N.pt) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.Hom.fac]
public instance : SmallCategory (A.Nbhd x) where
  Hom := Hom
  id M := ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
  comp f g := ⟨(f.left ≫ g.left), by simp, by simp⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc ..)
variable (A)
private lemma factor {f : Y ⟶ X} [Etale f] (t : x.Lift f) :
    ∃ N : A.Nbhd x, ∃ g : N.sp ⟶ Y, (g ≫ f) = N.map ∧ (N.pt.hom ≫ g) = t.hom := by
  obtain ⟨i, g, hg, h, ht⟩ := A.covers f t.up.center
  obtain ⟨s⟩ := (t.up.nonempty_lift_iff g).mpr ht
  exact ⟨⟨i, s.hom, by rw [← h, s.fac_assoc]; exact t.fac⟩, g, h, s.fac⟩
variable {A}
private lemma factor' (N : A.Nbhd x) {f : Y ⟶ N.sp} [Etale f] (t : N.pt.up.Lift f) :
    ∃ M : A.Nbhd x, ∃ u : M ⟶ N, ∃ g : M.sp ⟶ Y,
      (g ≫ f) = u.left ∧ (M.pt.hom ≫ g) = t.hom := by
  obtain ⟨M, g, h₁, h₂⟩ := factor A (x := x) (f := (f ≫ N.map))
    ⟨t.hom, by rw [t.fac_assoc]; exact N.pt.fac⟩
  change _ = t.hom at h₂
  refine ⟨M, ⟨(g ≫ f), by rwa [Category.assoc], ?_⟩, g, rfl, h₂⟩
  rw [← Category.assoc, h₂]; exact t.fac
public instance : IsCofiltered (A.Nbhd x) where
  nonempty := by
    obtain ⟨N, -⟩ := factor A (x := x) (f := 𝟙 X) ⟨x.hom, Category.comp_id _⟩
    exact ⟨N⟩
  cone_objs M N := by
    let p := pullback.lift M.pt.hom N.pt.hom (M.pt.fac.trans N.pt.fac.symm)
    obtain ⟨T, u, g, h₁, h₂⟩ := factor' M (f := pullback.fst M.map N.map)
      ⟨p, pullback.lift_fst ..⟩
    change _ = p at h₂
    refine ⟨T, u, ⟨(g ≫ pullback.snd _ _), ?_, ?_⟩, trivial⟩
    · rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁, u.w]
    · rw [← Category.assoc, h₂]; exact pullback.lift_snd ..
  cone_maps {M N} u v := by
    have := isOpenImmersion_equalizer N.map (u.w.trans v.w.symm)
    obtain ⟨t⟩ := (M.pt.up.nonempty_lift_equalizer u.left v.left).mpr
      ((push_eq_iff ..).mpr (u.fac.trans v.fac.symm))
    obtain ⟨T, a, g, h, -⟩ := factor' M t
    refine ⟨T, a, Hom.ext ?_⟩
    change (a.left ≫ u.left) = (a.left ≫ v.left)
    rw [← h, Category.assoc, Category.assoc, equalizer.condition]
private lemma factors_initial {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) [IsCofiltered C] [F.Initial] {d : D} {c : C} (f : d ⟶ F.obj c) :
    ∃ k, ∃ u : k ⟶ c, ∃ v : F.obj k ⟶ d, (v ≫ f) = F.map u := by
  obtain ⟨a, ⟨g⟩⟩ := (F.initial_iff_of_isCofiltered.mp inferInstance).1 d
  obtain ⟨b, p, q, -⟩ := IsCofilteredOrEmpty.cone_objs a c
  obtain ⟨k, t, ht⟩ := Functor.Initial.exists_eq F ((F.map p ≫ g ≫ f)) (F.map q)
  exact ⟨k, (t ≫ q), (F.map t ≫ F.map p ≫ g), by rw [Category.assoc, Category.assoc, ht, F.map_comp]⟩
open Opposite
variable (A x) in
include A in
private theorem basis_exists : Nonempty (AffineBasis x) := by
  obtain ⟨I, _, _, _, G, _⟩ := IsFiltered.exists_directed (A.Nbhd x)ᵒᵖ
  let F := G.leftOp
  have : F.Initial := by unfold F; infer_instance
  refine ⟨{
    Idx := I
    ring := fun i => A.ring (F.obj (op i)).i
    map := fun i => (F.obj (op i)).map
    pt := fun i => (F.obj (op i)).pt
    trans := fun h => (F.map (homOfLE h).op).left
    trans_id := fun i => congrArg Hom.left (F.map_id _)
    trans_comp := ?_
    trans_map := fun _ => Hom.w _
    pt_trans := fun _ => Hom.fac _
    dominates := ?_
  }⟩
  · intro i j k h₁ h₂
    exact congrArg Hom.left (F.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm
  · intro i Y f _ t
    obtain ⟨M, u, g, h₁, h₂⟩ := factor' (F.obj (op i)) t
    obtain ⟨k, p, q, h⟩ := factors_initial F u
    refine ⟨k.unop, leOfHom p.unop, (q.left ≫ g), ?_, ?_⟩
    · rw [Category.assoc, h₁]
      exact congrArg Hom.left h
    · rw [q.fac_assoc, h₂]
end Nbhd
end SmallAtlas
public instance (x : X.GeomPt) : Nonempty (AffineBasis x) :=
  SmallAtlas.Nbhd.basis_exists (Classical.ofNonempty : SmallAtlas X) x
public def basis (x : X.GeomPt) : AffineBasis x := Classical.ofNonempty
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- Deep.Et.Strict
section
section
open CategoryTheory Limits AlgebraicGeometry
open IsLocalRing
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}} {R : Type} [CommRing R]
lemma spMap_inj {S : Type} [CommRing S] : Function.Injective (Sp.map (A := R) (B := S)) :=
  Function.LeftInverse.injective (g := Sp.pre) Sp.pre_map
lemma isOpenImmersion_of_section (f : Y ⟶ X)
    [IsOpenImmersion (pullback.diagonal f)] (s : X ⟶ Y) (hs : (s ≫ f) = 𝟙 _) :
    IsOpenImmersion s := by
  let P : MorphismProperty Scheme.{0} := @IsOpenImmersion
  have : P.HasOfPostcompProperty P.diagonal :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal ..).mpr le_rfl
  exact P.of_postcomp (W' := P.diagonal) s f (by rw [MorphismProperty.diagonal_iff]; unfold P; infer_instance)
    (by rw [hs]; exact P.id_mem _)
lemma section_rigidity (f : Y ⟶ X) (s : X ⟶ Y) [IsOpenImmersion s]
    (hs : (s ≫ f) = 𝟙 _) (g : Z ⟶ Y) (h : Set.range g ⊆ Set.range s) :
    (((g ≫ f)) ≫ s) = g := by
  rw [← IsOpenImmersion.lift_fac s g h, Category.assoc _ _ f, hs, Category.comp_id]
public structure IsStrictCenter (a : X) : Prop where
  section_through : ∀ {Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (y : Y), f y = a →
    ∃ s : X ⟶ Y, (s ≫ f) = 𝟙 _ ∧ s a = y
namespace IsStrictCenter
variable {a : X} (ha : IsStrictCenter a)
include ha
lemma isIso (f : Y ⟶ X) [IsOpenImmersion f] (h : a ∈ Set.range f) : IsIso f := by
  obtain ⟨y, h⟩ := h
  obtain ⟨s, hs, -⟩ := ha.section_through f y h
  exact ⟨s, (cancel_mono f).mp (by simp [hs]), hs⟩
lemma eq_top (U : X.Opens) (h : a ∈ U) : U = ⊤ := by
  have := ha.isIso U.ι ⟨⟨a, h⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := U.ι.surjective x
  exact t.property
lemma specializes (x : X) : x ⤳ a := by
  rw [specializes_iff_forall_open]
  intro s hs h
  change x ∈ (⟨s, hs⟩ : X.Opens)
  rw [ha.eq_top ⟨s, hs⟩ h]
  trivial
lemma isClosed : IsClosed ({a} : Set X) := by
  apply isClosed_of_closure_subset
  intro x hx
  exact ((ha.specializes x).antisymm (specializes_iff_mem_closure.mpr hx)).eq
lemma hom_ext {u v : X ⟶ Y} (f : Y ⟶ Z) [IsOpenImmersion (pullback.diagonal f)]
    (h : (u ≫ f) = (v ≫ f)) {T : Scheme.{0}} (p : T ⟶ X)
    (hp : a ∈ Set.range p) (h' : (p ≫ u) = (p ≫ v)) :
    u = v := by
  obtain ⟨t, ht⟩ := hp
  have := OverPoint.isOpenImmersion_equalizer f h
  have := ha.isIso (equalizer.ι u v)
    ⟨equalizer.lift p h' t, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, ht]⟩
  exact (cancel_epi _).mp (equalizer.condition u v)
lemma eq_of_center {u v : X ⟶ Y} (f : Y ⟶ X) [IsOpenImmersion (pullback.diagonal f)]
    (hu : (u ≫ f) = 𝟙 _) (hv : (v ≫ f) = 𝟙 _) (h : u a = v a) :
    u = v := by
  have := isOpenImmersion_of_section f v hv
  have H := ha.eq_top (u ⁻¹ᵁ v.opensRange) ⟨a, h.symm⟩
  have w : Set.range u ⊆ Set.range v := by
    rintro _ ⟨x, rfl⟩
    change x ∈ u ⁻¹ᵁ v.opensRange
    rw [H]
    trivial
  simpa [hu] using (section_rigidity f v hv u w).symm
variable {K : Type} [Field K]
lemma section_with (f : Y ⟶ X) [Etale f] (p : Sp K ⟶ Y) (hp : f (p default) = a) :
    ∃ s : X ⟶ Y, (s ≫ f) = 𝟙 _ ∧ (((p ≫ f)) ≫ s) = p := by
  obtain ⟨s, h₁, h₂⟩ := ha.section_through f _ hp
  have := isOpenImmersion_of_section f s h₁
  refine ⟨s, h₁, section_rigidity f s h₁ p ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [Subsingleton.elim t default]
  exact ⟨a, h₂⟩
lemma exists_lift (f : Y ⟶ Z) [Etale f] (g : X ⟶ Z)
    (p : Sp K ⟶ Y) (q : Sp K ⟶ X) (hq : q default = a)
    (h : (p ≫ f) = (q ≫ g)) :
    ∃ l : X ⟶ Y, (l ≫ f) = g ∧ (q ≫ l) = p := by
  let t := pullback.lift p q h
  have ht : (t ≫ pullback.snd f g) = q := pullback.lift_snd ..
  obtain ⟨s, h₁, h₂⟩ := ha.section_with (pullback.snd f g) t
    (by rw [← Scheme.Hom.comp_apply, ht, hq])
  refine ⟨(s ≫ pullback.fst _ _), ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp]
  · rw [← Category.assoc, ← ht, h₂]
    exact pullback.lift_fst ..
lemma of_iso (e : X ⟶ Y) [IsIso e] : IsStrictCenter (e a) := by
  constructor
  intro Z f _ z hz
  obtain ⟨s, h₁, h₂⟩ := ha.section_through ((f ≫ inv e)) z
    (by rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl)
  refine ⟨(inv e ≫ s), ?_, ?_⟩
  · apply (cancel_mono (inv e)).mp
    simp [h₁]
  · rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc, h₂]
end IsStrictCenter
namespace Hensel
variable [HenselianLocalRing R]
open IsLocalRing
lemma affine_smooth_section {A : Type} [CommRing A]
    (f : Sp A ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ Sp A) (h : (p ≫ f) = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ Sp A, (s ≫ f) = 𝟙 _ ∧ (Sp.map (residue R) ≫ s) = p := by
  obtain ⟨f, rfl⟩ : ∃ f', Sp.map f' = f := ⟨_, Sp.map_pre _⟩
  obtain ⟨p, rfl⟩ : ∃ p', Sp.map p' = p := ⟨_, Sp.map_pre _⟩
  let := f.toAlgebra
  have : Algebra.Smooth R A :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (show Smooth (Sp.map f) from inferInstance)
  rw [← Sp.map_comp] at h
  obtain ⟨g, hg⟩ := smooth_lift (R := R) (A := R)
    { p with commutes' := DFunLike.congr_fun (spMap_inj h) }
  refine ⟨Sp.map g.toRingHom, ?_, ?_⟩
  · rw [← Sp.map_comp, ← Sp.map_id]
    exact congrArg _ (RingHom.ext g.commutes)
  · rw [← Sp.map_comp]
    exact congrArg _ (RingHom.ext hg)
lemma smooth_section (f : X ⟶ Sp R) [Smooth f]
    (p : Sp (ResidueField R) ⟶ X) (h : (p ≫ f) = Sp.map (residue R)) :
    ∃ s : Sp R ⟶ X, (s ≫ f) = 𝟙 _ ∧ (Sp.map (residue R) ≫ s) = p := by
  obtain ⟨A, j, _, hj, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x := p default) (U := ⊤) trivial
  have w : Set.range p ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    rwa [Subsingleton.elim t default]
  obtain ⟨s, hs₁, hs₂⟩ := affine_smooth_section ((j ≫ f)) (IsOpenImmersion.lift j p w)
    (by rw [IsOpenImmersion.lift_fac_assoc, h])
  exact ⟨(s ≫ j), by rw [Category.assoc, hs₁], by
    rw [← Category.assoc, hs₂, IsOpenImmersion.lift_fac]⟩
lemma exists_lift (f : X ⟶ Y) [Smooth f] (g : Sp R ⟶ Y)
    (p : Sp (ResidueField R) ⟶ X)
    (h : (p ≫ f) = (Sp.map (residue R) ≫ g)) :
    ∃ l : Sp R ⟶ X, (l ≫ f) = g ∧ (Sp.map (residue R) ≫ l) = p := by
  obtain ⟨s, h₁, h₂⟩ := smooth_section (pullback.snd f g) (pullback.lift _ _ h)
    (pullback.lift_snd ..)
  exact ⟨(s ≫ pullback.fst _ _), by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h₁, Category.id_comp], by
    rw [← Category.assoc, h₂, pullback.lift_fst]⟩
end Hensel
lemma spMap_field_closed [IsLocalRing R] {K : Type} [Field K] (f : R →+* K)
    [IsLocalHom f] (x : Sp K) :
    Sp.map f x = closedPoint R := by
  rw [Subsingleton.elim x (closedPoint K)]
  exact comap_closedPoint f
lemma isStrictCenter_closedPoint (R : Type) [CommRing R] [StrictHenselian R] :
    IsStrictCenter (X := Sp R) (closedPoint R) where
  section_through f _ y hy := by
    obtain ⟨p, hp₁, hp₂⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (Sp.map (residue R)) y
      (hy.trans (spMap_field_closed ..).symm)
    obtain ⟨s, h₁, h₂⟩ := Hensel.smooth_section f p hp₁
    exact ⟨s, h₁, by rw [← h₂, Scheme.Hom.comp_apply, spMap_field_closed] at hp₂; exact hp₂⟩
lemma isStrictCenter_field {K : Type} [Field K] [IsSepClosed K] (a : Sp K) :
    IsStrictCenter a := by
  rw [Subsingleton.elim a (closedPoint K)]
  exact isStrictCenter_closedPoint _
open Polynomial
open scoped Polynomial
namespace StrictHenselian
lemma of_lift_simple [IsLocalRing R] {K : Type*} [Field K] [IsSepClosed K]
    (v : R →+* K) [IsLocalHom v]
    (h : ∀ p : R[X], p.Monic → ∀ a : K, p.eval₂ v a = 0 →
      p.derivative.eval₂ v a ≠ 0 → ∃ r : R, p.IsRoot r ∧ v r = a) :
    StrictHenselian R := by
  let f := ResidueField.lift v
  have he : f.comp (residue R) = v := by ext; simp [f]
  have he₁ (p : R[X]) (a : ResidueField R) : p.eval₂ v (f a) = f (aeval a p) := by
    rw [← he, aeval_def, ResidueField.algebraMap_eq]
    rw [← eval₂_map, eval₂_at_apply, Polynomial.eval_map]
  have : HenselianLocalRing R := by
    apply ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mpr
    intro p hp a ha ha'
    obtain ⟨r, hr, hr'⟩ := h p hp (f a) (by rw [he₁, ha, map_zero])
      (by rw [he₁, _root_.map_ne_zero]; exact ha')
    exact ⟨r, hr, f.injective ((DFunLike.congr_fun he r).trans hr')⟩
  refine ⟨IsSepClosed.of_exists_root _ fun p hm hi hs => ?_⟩
  obtain ⟨a, ha⟩ := IsSepClosed.exists_eval₂_eq_zero f p hi.degree_pos.ne' hs
  have ha' : p.derivative.eval₂ f a ≠ 0 := by
    have := IsCoprime.map hs (eval₂RingHom f a)
    change IsCoprime (p.eval₂ f a) (p.derivative.eval₂ f a) at this
    intro h0; simp [ha, h0] at this
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic
    (f := residue R) (p.lifts_iff_coeff_lifts.mpr (fun _ => residue_surjective _)) hm
  rw [derivative_map] at ha'
  rw [eval₂_map, he] at ha ha'
  obtain ⟨r, hr, -⟩ := h q hq a ha ha'
  exact ⟨residue R r, by rw [Polynomial.eval_map, eval₂_at_apply, hr, map_zero]⟩
end StrictHenselian
namespace Hensel
variable {A : Type} [CommRing A] {K : Type} [Field K]
public def EtaleLifting (i : A →+* R) (v : R →+* K) : Prop :=
  ∀ {B : Type} [CommRing B] (f : A →+* B), RingHom.Etale f →
    ∀ g : B →+* K, g.comp f = v.comp i →
      ∃ u : B →+* R, u.comp f = i ∧ v.comp u = g
namespace EtaleLifting
variable {i : A →+* R} {v : R →+* K} (h : EtaleLifting i v)
lemma of_scheme
    (h : ∀ {Y : Scheme.{0}} (f : Y ⟶ Sp A) [Etale f]
      (g : Sp K ⟶ Y), (g ≫ f) = (Sp.map v ≫ Sp.map i) →
        ∃ u : Sp R ⟶ Y, (u ≫ f) = Sp.map i ∧ (Sp.map v ≫ u) = g) :
    EtaleLifting i v := by
  intro B _ f hf g he
  have : Etale (Sp.map f) := HasRingHomProperty.Spec_iff.mpr hf
  obtain ⟨u, h₁, h₂⟩ := h (Sp.map f) (Sp.map g)
    (by rw [← Sp.map_comp, he, Sp.map_comp])
  exact ⟨Sp.pre u, spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₁]),
    spMap_inj (by rw [Sp.map_comp, Sp.map_pre, h₂])⟩
include h
lemma isUnit (a : A) (ha : IsUnit (v (i a))) : IsUnit (i a) := by
  obtain ⟨u, hu, -⟩ := h (algebraMap A (Localization.Away a))
    (RingHom.etale_algebraMap.mpr inferInstance)
    (IsLocalization.Away.lift a (g := v.comp i) ha) (by ext; simp)
  rw [← hu]
  exact (IsLocalization.Away.algebraMap_isUnit a).map u
lemma lift_simple (p : A[X]) (hp : p.Monic) (a : K)
    (ha : p.eval₂ (v.comp i) a = 0)
    (ha' : p.derivative.eval₂ (v.comp i) a ≠ 0) :
    ∃ r : R, (p.map i).IsRoot r ∧ v r = a := by
  let P : StandardEtalePair A := ⟨p, hp, derivative p, 1, 0, 1, by simp⟩
  let := (v.comp i).toAlgebra
  let g := P.lift a ⟨ha, isUnit_iff_ne_zero.mpr ha'⟩
  obtain ⟨u, h₁, h₂⟩ := h (algebraMap A P.Ring)
    (RingHom.etale_algebraMap.mpr inferInstance) g.toRingHom
    (RingHom.ext g.commutes)
  refine ⟨u P.X, ?_, (DFunLike.congr_fun h₂ _).trans (P.lift_X ..)⟩
  let := i.toAlgebra
  let f : P.Ring →ₐ[A] R := { u with commutes' := DFunLike.congr_fun h₁ }
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  exact (P.hasMap_X.map f).1
end EtaleLifting
end Hensel
lemma isLocalRing_of_local {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] : IsLocalRing R := by
  have := f.domain_nontrivial
  apply of_isUnit_or_isUnit_of_isUnit_add
  intro x y h
  rw [← isUnit_map_iff f, ← isUnit_map_iff f y]
  exact isUnit_or_isUnit_of_isUnit_add (by rw [← map_add]; exact h.map f)
lemma StrictHenselian.of_approx {K : Type} [Field K] [IsSepClosed K]
    (v : R →+* K)
    (h : ∀ s : Set R, s.Finite →
      ∃ (A : Type) (_ : CommRing A) (i : A →+* R),
        Hensel.EtaleLifting i v ∧ s ⊆ Set.range i) :
    IsLocalHom v ∧ StrictHenselian R := by
  have : IsLocalHom v := by
    constructor
    intro x
    obtain ⟨A, _, i, hi, hx⟩ := h _ (Set.finite_singleton x)
    obtain ⟨a, rfl⟩ := hx (Set.mem_singleton x)
    exact hi.isUnit a
  have := isLocalRing_of_local v
  refine ⟨inferInstance, of_lift_simple v ?_⟩
  intro p hp a ha ha'
  obtain ⟨A, _, i, hi, hr⟩ := h _ (p.support.finite_toSet.image p.coeff)
  have hl : p ∈ lifts i := by
    apply p.lifts_iff_coeff_lifts.mpr
    intro n
    by_cases hn : p.coeff n = 0
    · exact ⟨0, (map_zero i).trans hn.symm⟩
    · exact hr ⟨n, mem_support_iff.mpr hn, rfl⟩
  obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic hl hp
  rw [derivative_map] at ha'
  rw [eval₂_map] at ha ha'
  exact hi.lift_simple q hq a ha ha'
lemma strict_of_center {a : Sp R} (ha : IsStrictCenter a) :
    StrictHenselian R := by
  obtain ⟨x, rfl⟩ := OverPoint.center_surjective a
  apply (StrictHenselian.of_approx (Sp.pre x.hom) ?_).2
  intro s _
  refine ⟨R, inferInstance, RingHom.id _, Hensel.EtaleLifting.of_scheme ?_, fun r _ => ⟨r, rfl⟩⟩
  intro Y f _ g hg
  exact ha.exists_lift _ _ _ _ (by rw [Sp.map_pre]; rfl) hg
lemma IsStrictCenter.unique {a b : X} (ha : IsStrictCenter a) (hb : IsStrictCenter b) :
    a = b :=
  ((hb.specializes a).antisymm (ha.specializes b)).eq
theorem isStrictCenter_iff (a : X) :
    IsStrictCenter a ↔ ∃ (R : Type) (_ : CommRing R) (_ : StrictHenselian R)
      (e : Sp R ≅ X), e.hom (closedPoint R) = a := by
  constructor
  · intro ha
    obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := a) (U := ⊤) trivial
    have := ha.isIso j hj
    have := strict_of_center (ha.of_iso (inv j))
    exact ⟨R, _, this, asIso j,
      ((isStrictCenter_closedPoint R).of_iso j).unique ha⟩
  · rintro ⟨R, _, _, e, rfl⟩
    exact (isStrictCenter_closedPoint R).of_iso e.hom
end OAI.NumberTheory.Transcendence
end
end
end

-- Deep.Et.Map
section
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z : Scheme.{0}}
namespace EtSite
public abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f
@[simp]
lemma map_id : map (𝟙 X) = Geom.id (EtSite X) :=
  OverSite.map_id _ _
lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map ((f ≫ g)) = (map g).comp (map f) :=
  OverSite.map_comp _ _ f g
@[simp] lemma map_pt (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.push f := rfl
end EtSite
end OAI.NumberTheory.Transcendence
end
end
end

-- Curves.Integrals.Holonomy
section
section
noncomputable section
open Set Topology Filter
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
variable {C α : Type*} [TopologicalSpace C] [Plots C] {x y z : C}
public def holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) : Series ℂ α b :=
  .of (fun l => iteratedIntegral γ (l.map ω))
theorem holonomy_apply {b : Bound} (ω : α → OneForm C) (γ : πpath x y) {l : List α}
    (hl : b.Allows l.length) :
    holonomy b ω γ l = iteratedIntegral γ (l.map ω) :=
  Series.of_apply _ hl
@[simp] theorem trunc_holonomy {b c : Bound} (h : b ≤ c) (ω : α → OneForm C)
    (γ : πpath x y) :
    Series.trunc h (holonomy c ω γ) = holonomy b ω γ :=
  Series.trunc_of ..
variable [IsAnalyticCurve C]
private theorem iteratedDeriv_multi (γ : πpath x y)
    (ω : OneForm C) (l : List (List (OneForm C))) :
    HasPathDerivAt
      (fun _ δ => (l.map fun w => iteratedIntegral δ (ω :: w)).sum) γ
      (fun p z => ω.eval p z * (l.map (iteratedIntegral γ)).sum) := by
  induction l with
  | nil => simp; exact .const ..
  | cons w l ih =>
    simpa only [List.map_cons, List.sum_cons, mul_add] using (iteratedIntegral_deriv_cons γ ω w).add ih
theorem iteratedIntegral_shuffle (γ : πpath x y) :
    IsShuffle (iteratedIntegral γ) := by
  refine ⟨iteratedIntegral_nil γ, ?_⟩
  intro u v
  induction u, v using shuffles_induction generalizing y with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v ih₁ ih₂ =>
    rw [shuffleSum_cons_cons]
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, (iteratedIntegral_deriv_cons ..).mul (iteratedIntegral_deriv_cons ..)⟩
    refine ((iteratedDeriv_multi ..).add (iteratedDeriv_multi ..)).congr ?_
    intro p t _ _
    have h₁ := ih₁ γ
    have h₂ := ih₂ γ
    unfold shuffleSum at h₁ h₂
    rw [h₁, h₂]
    ring
theorem holonomy_shuffle (ω : α → OneForm C) (γ : πpath x y) :
    IsShuffle (holonomy .top ω γ) := by
  rw [show ⇑(holonomy .top ω γ) = fun w => iteratedIntegral γ (w.map ω) from
    funext (fun _ => holonomy_apply _ _ trivial)]
  exact (iteratedIntegral_shuffle γ).pull _
@[simp] theorem holonomy_nil (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    holonomy b ω γ [] = 1 := by simp [holonomy_apply]
@[simp] theorem aug_holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    Series.aug (holonomy b ω γ) = 1 :=
  holonomy_nil ..
@[simp] theorem holonomy_refl (b : Bound) (ω : α → OneForm C) (x : C) :
    holonomy b ω (.refl x) = 1 := by
  apply Series.ext; intro l hl
  rw [holonomy_apply _ _ hl]
  cases l <;> simp
variable {b : Bound} (ω : α → OneForm C)
theorem holonomy_deriv_cons (γ : πpath x y)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => holonomy b ω δ (a :: l)) γ
      (fun p z => (ω a).eval p z * holonomy b ω γ l) := by
  simp_rw [holonomy_apply _ _ hl,
    holonomy_apply _ _ (hl.mono (Nat.le_succ l.length))]
  exact iteratedIntegral_deriv_cons ..
theorem holonomy_mul_deriv_cons (γ : πpath x y) (R : Series ℂ α b)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => (holonomy b ω δ * R) (a :: l)) γ
      (fun p z => (ω a).eval p z * (holonomy b ω γ * R) l) := by
  simp only [Series.mul_apply _ _ hl, Series.mul_apply _ _ (hl.mono (Nat.le_succ l.length)),
    Series.sum_splits_cons, holonomy_nil, one_mul, Finset.mul_sum, ← mul_assoc]
  refine ((HasPathDerivAt.const γ _).add (HasPathDerivAt.sum
    (ω := fun i p z => ((ω a).eval p z * holonomy b ω γ i.1) * R i.2) ?_)).congr ?_
  · intro i hi
    refine (holonomy_deriv_cons ω γ a i.1 ?_).mul_const _
    have := Series.split_lengths hi
    exact hl.mono (by simp only [List.length_cons]; omega)
  · intro _ _ _ _
    rw [zero_add]
theorem holonomy_unique
    (F : PathFn x (Series ℂ α b))
    (hnil : ∀ ⦃y⦄ (γ : πpath x y), F γ [] = F (.refl x) [])
    (h : ∀ ⦃y⦄ (γ : πpath x y) a l, b.Allows (a :: l).length →
      HasPathDerivAt (fun _ δ => F δ (a :: l)) γ (fun p z => (ω a).eval p z * F γ l))
    (γ : πpath x y) :
    F γ = holonomy b ω γ * F (.refl x) := by
  apply Series.ext; intro l hl
  induction l generalizing y with
  | nil => simpa using hnil γ
  | cons a l ih =>
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, h γ a l hl, (holonomy_mul_deriv_cons ω γ _ a l hl).congr
        (fun _ _ _ _ => by rw [ih γ (hl.mono (Nat.le_succ l.length))])⟩
theorem holonomy_trans (b : Bound) (ω : α → OneForm C)
    (γ : πpath x y) (δ : πpath y z) :
    holonomy b ω (γ.trans δ) = holonomy b ω δ * holonomy b ω γ := by
  simpa using holonomy_unique ω (fun _ p => holonomy b ω (γ.trans p))
    (fun _ _ => by simp) (fun _ _ _ _ hl => (holonomy_deriv_cons ω _ _ _ hl).along) δ
theorem holonomy_isUnit (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    IsUnit (holonomy b ω γ) := by
  exact ⟨⟨holonomy b ω γ, holonomy b ω γ.symm, by rw [← holonomy_trans]; simp,
    by rw [← holonomy_trans]; simp⟩, rfl⟩
theorem iteratedIntegral_trans (γ : πpath x y) (δ : πpath y z) (l) :
    iteratedIntegral (γ.trans δ) l =
      ∑ p ∈ Series.splits l, iteratedIntegral δ p.1 * iteratedIntegral γ p.2 := by
  have h := congrArg (fun g : Words ℂ (OneForm C) => g l) (holonomy_trans .top id γ δ)
  simpa [Series.mul_apply, holonomy_apply] using h
theorem holonomy_map {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
    (b : Bound) (ω : α → OneForm D)
    (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x) :
    holonomy b ω (γ.map f) = holonomy b (fun i => OneForm.pull f hf (ω i)) γ := by
  apply Series.ext; intro _ hl
  rw [holonomy_apply _ _ hl, iteratedIntegral_map _ _ hf,
    List.map_map, holonomy_apply _ _ hl]
  rfl
open OneForm (d mul)
section
variable (f : C → ℂ) (hf : ∀ x, HolAt f x) (τ η : OneForm C)
theorem parts_head (γ : πpath x y) (l) :
    iteratedIntegral γ (d f hf :: η :: l) =
      f y * iteratedIntegral γ (η :: l) - iteratedIntegral γ (mul f hf η :: l) := by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    refine ⟨_, iteratedIntegral_deriv_cons ..,
      (((pathDeriv_of_hol f hf _).mul (iteratedIntegral_deriv_cons ..)).sub
        (iteratedIntegral_deriv_cons ..)).congr ?_⟩
    intro p t e _
    rw [OneForm.mul_eval, e, mul_assoc]
    ring
theorem parts_tail (γ : πpath x y) (u) :
    iteratedIntegral γ (u ++ [τ, d f hf]) =
      iteratedIntegral γ (u ++ [mul f hf τ]) - f x * iteratedIntegral γ (u ++ [τ]) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((single_deriv ..).sub ((single_deriv ..).const_mul _)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval, e, single_d]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub ((iteratedIntegral_deriv_cons ..).const_mul _)).congr ?_⟩
      intro p t _ _
      rw [ih]
      ring
theorem parts_inner (γ : πpath x y) (u l) :
    iteratedIntegral γ (u ++ τ :: d f hf :: η :: l) =
      iteratedIntegral γ (u ++ mul f hf τ :: η :: l) -
        iteratedIntegral γ (u ++ τ :: mul f hf η :: l) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval, e, parts_head]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t _ _
      rw [ih, mul_sub]
end
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic KaehlerDifferential
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {α : Type*} {ω : α → Ω[A⁄k]}
theorem spanning_diff_induction
    (h : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    {motive : Ω[A⁄k] → Prop} (letter : ∀ a, motive (ω a)) (exactForm : ∀ a, motive (D k A a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (c : k) a, motive a → motive (c • a))
    (η : Ω[A⁄k]) : motive η := by
  have choose (z : HdR k A) : ∃ a, classOf k A a = z ∧ motive a := by
    have hz : z ∈ Submodule.span k (Set.range (fun a => classOf k A (ω a))) := h.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨a, rfl⟩ := e
      exact ⟨ω a, rfl, letter _⟩
    | zero => exact ⟨0, map_zero _, by simpa using exactForm 0⟩
    | add _ _ _ _ i j =>
      obtain ⟨a, rfl, ha⟩ := i; obtain ⟨b, rfl, hb⟩ := j
      exact ⟨_, map_add _ _ _, add _ _ ha hb⟩
    | smul c _ _ i =>
      obtain ⟨a, rfl, ha⟩ := i
      exact ⟨_, map_smul _ _ _, smul _ _ ha⟩
  obtain ⟨a, e, ha⟩ := choose (classOf k A η)
  obtain ⟨b, hb⟩ := (Submodule.Quotient.eq (LinearMap.range (D k A).toLinearMap)).mp e.symm
  change D k A b = η - a at hb
  simpa only [hb, sub_add_cancel] using add _ _ (exactForm b) ha
section
variable {ι : k →+* ℂ} [IsAnalyticCurve (Sol ι A)] {x y : Sol ι A}
public def regularPathFn (x y : Sol ι A) (w : List Ω[A⁄k]) : πpath x y → ℂ :=
  fun γ => iteratedIntegral γ (w.map (oneForm ι))
private theorem shorter_exact
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (u v : List Ω[A⁄k])
    (h : ∀ w : List Ω[A⁄k], w.length ≤ u.length + v.length → regularPathFn x y w ∈ M)
    (a : A) :
    regularPathFn x y (u ++ D k A a :: v) ∈ M := by
  rcases u.eq_nil_or_concat with rfl | ⟨u, b, rfl⟩
  · cases v with
    | nil =>
      have := h [] (by simp)
      convert M.sub_mem (hy a _ this) (hx a _ this) using 1
      funext γ
      simp [regularPathFn, oneForm_D, single_d]
    | cons c v =>
      convert M.sub_mem (hy a _ (h (c :: v) (by simp))) (h (a • c :: v) (by simp)) using 1
      funext γ
      simp [regularPathFn, oneForm_D, oneForm_smul, parts_head]
  · cases v with
    | nil =>
      convert M.sub_mem (h (u ++ [a • b]) (by simp)) (hx a _ (h (u ++ [b]) (by simp))) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_tail]
    | cons c v =>
      convert M.sub_mem (h (u ++ a • b :: c :: v) (by simp; omega))
        (h (u ++ b :: a • c :: v) (by simp; omega)) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_inner]
theorem regularPathFn_mem
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ)
    (h : ∀ w : List α, w.length ≤ n → regularPathFn x y (w.map ω) ∈ M)
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    regularPathFn x y l ∈ M := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = [] := by simpa using hl
    exact h [] hl
  | succ n ih =>
    suffices hs : ∀ w : List α, w.length + l.length ≤ n+1 →
        regularPathFn x y (w.map ω ++ l) ∈ M from hs [] (by simpa)
    clear hl
    induction l with
    | nil => intro w hw; simpa using h w hw
    | cons η v ihv =>
      intro w hw
      rw [List.length_cons] at hw
      induction η using spanning_diff_induction hω with
      | letter a => simpa using ihv (w ++ [a]) (by simp; omega)
      | exactForm a =>
        refine shorter_exact M hx hy _ _ (fun w' h' => ih
          (fun z hz => h z (Nat.le_succ_of_le hz)) w' ?_) a
        rw [List.length_map] at h'
        omega
      | add a b ha hb =>
        convert M.add_mem ha hb using 1
        funext
        simp [regularPathFn, iteratedIntegral_add]
      | smul c a ha =>
        convert hx (algebraMap k A c) _ ha using 1
        funext
        simp [regularPathFn, iteratedIntegral_smul, map_smulₛₗ]
theorem iteratedIntegral_reduction
    (hx : ∀ a, x a ∈ Set.range ι) (hy : ∀ a, y a ∈ Set.range ι)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ) [Fintype (Word α n)]
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    ∃ c : Word α n → k, ∀ γ : πpath x y,
      iteratedIntegral γ (l.map (oneForm ι)) =
        ∑ w, ι (c w) * holonomy (.fin n) (fun a => oneForm ι (ω a)) γ w := by
  let H := holonomy (x := x) (y := y) (.fin n) (fun a => oneForm ι (ω a))
  let := ι.toAlgebra
  let g : (Word α n → k) →ₗ[k] (πpath x y → ℂ) :=
    { toFun := fun c γ => ∑ w, c w • H γ w
      map_add' := fun _ _ => by funext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by funext; simp [Finset.smul_sum, mul_smul] }
  let M := (LinearMap.range g).toAddSubgroup
  have S (c : ℂ) (hc : c ∈ Set.range ι) : ∀ z ∈ M, c • z ∈ M := by
    obtain ⟨c, rfl⟩ := hc
    exact fun z hz => (LinearMap.range g).smul_mem c hz
  have : regularPathFn x y l ∈ M := by
    refine regularPathFn_mem M (fun a => S _ (hx a)) (fun a => S _ (hy a)) hω n ?_ l hl
    intro w hw
    classical
    refine ⟨fun v => if v = ⟨w, hw⟩ then 1 else 0, ?_⟩
    funext
    simp [g, ite_smul, H, holonomy_apply, regularPathFn, Function.comp_def]
  obtain ⟨c, h⟩ := this
  exact ⟨c, fun γ => congrFun h.symm γ⟩
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- Deep.Et.Loc
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y Z : Scheme.{0}} (x : X.GeomPt)
section
public abbrev Idx := x.basis.Idx
public abbrev stage (i : x.Idx) : X.EtChart := .of (x.basis.map i)
public def stageMap (i j : x.Idx) (h : i ≤ j) : x.basis.ring i →+* x.basis.ring j :=
  Sp.pre (x.basis.trans h)
@[simp] lemma spMap_stageMap {i j : x.Idx} (h : i ≤ j) :
    Sp.map (x.stageMap i j h) = x.basis.trans h := Sp.map_pre _
lemma stageMap_id (i : x.Idx) :
    x.stageMap i i le_rfl = RingHom.id _ :=
  spMap_inj (by simp)
lemma stageMap_comp {i j k : x.Idx} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    (x.stageMap _ _ h₂).comp (x.stageMap _ _ h₁) = x.stageMap _ _ (h₁.trans h₂) :=
  spMap_inj (by simp [Sp.map_comp])
end
private instance : DirectedSystem x.basis.ring (fun _ _ h => x.stageMap _ _ h) where
  map_self := fun _ => DFunLike.congr_fun (x.stageMap_id _)
  map_map _ _ _ h₁ h₂ := DFunLike.congr_fun (x.stageMap_comp h₁ h₂)
public def locRing : CommRingCat.{0} := CommRingCat.of (DirectLimit x.basis.ring x.stageMap)
section
public def O : Type := x.locRing
public instance : CommRing x.O := inferInstanceAs (CommRing x.locRing)
public abbrev loc := Sp x.O
end
public def ofStage (i : x.Idx) : x.basis.ring i →+* x.O :=
  DirectLimit.Ring.of _ x.stageMap i
section
@[simp] lemma ofStage_stageMap {i j : x.Idx} (h : i ≤ j) (a : x.basis.ring i) :
    x.ofStage j (x.stageMap _ _ h a) = x.ofStage i a :=
  (DirectLimit.eq_of_le (f := x.stageMap) ⟨i, a⟩ j h).symm
lemma exists_ofStage (a : x.O) : ∃ i, ∃ b, x.ofStage i b = a := by
  refine DirectLimit.induction x.stageMap ?_ a
  exact fun i b => ⟨i, b, rfl⟩
lemma ofStage_eq {i : x.Idx} {a b : x.basis.ring i}
    (h : x.ofStage i a = x.ofStage i b) :
    ∃ j, ∃ e : i ≤ j, x.stageMap _ _ e a = x.stageMap _ _ e b := by
  obtain ⟨j, e, _, h⟩ := Quotient.exact h
  exact ⟨j, e, h⟩
lemma desc_exists {R : Type*} [CommRing R]
    (f : ∀ i, x.basis.ring i →+* R)
    (h : ∀ i j (e : i ≤ j) a, f j (x.stageMap _ _ e a) = f i a) :
    ∃ g : x.O →+* R, ∀ i a, g (x.ofStage i a) = f i a :=
  ⟨DirectLimit.Ring.lift _ _ _ f h, DirectLimit.Ring.lift_of _ f h⟩
public def proj (i : x.Idx) : x.loc ⟶ Sp (x.basis.ring i) :=
  Sp.map (x.ofStage i)
@[simp]
lemma proj_trans {i j : x.Idx} (h : i ≤ j) :
    (x.proj j ≫ x.basis.trans h) = x.proj i := by
  rw [← x.spMap_stageMap]
  unfold proj
  rw [← Sp.map_comp]
  exact congrArg _ (RingHom.ext (x.ofStage_stageMap h))
lemma cone_exists (p : ∀ i, Y ⟶ Sp (x.basis.ring i))
    (h : ∀ i j (e : i ≤ j), (p j ≫ x.basis.trans e) = p i) :
    ∃ f : Y ⟶ x.loc, ∀ i, (f ≫ x.proj i) = p i := by
  obtain ⟨f, hf⟩ := x.desc_exists (fun i => Sp.adj (p i)) (by
    intro i j e a
    rw [← Sp.adj_comp_map, x.spMap_stageMap, h])
  refine ⟨Sp.adj.symm f, fun i => Sp.adj.injective (RingHom.ext fun a => ?_)⟩
  rw [proj, Sp.adj_comp_map, Equiv.apply_symm_apply, hf]
lemma proj_ext {f g : Y ⟶ x.loc} (h : ∀ i, (f ≫ x.proj i) = (g ≫ x.proj i)) : f = g := by
  refine Sp.adj.injective (RingHom.ext fun a => ?_)
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  unfold proj at h
  rw [← Sp.adj_comp_map, h, Sp.adj_comp_map]
public def locMap : x.loc ⟶ X :=
  let i : x.Idx := Classical.ofNonempty
  (x.proj i ≫ x.basis.map i)
@[simp]
lemma proj_map (i : x.Idx) :
    (x.proj i ≫ x.basis.map i) = x.locMap := by
  let j : x.Idx := Classical.ofNonempty
  obtain ⟨k, e, e'⟩ := exists_ge_ge i j
  change _ = (x.proj j ≫ x.basis.map j)
  rw [← x.proj_trans e, Category.assoc, x.basis.trans_map,
    ← x.proj_trans e', Category.assoc, x.basis.trans_map]
lemma val_exists :
    ∃ v : x.O →+* x.Ω, ∀ i, (Sp.map v ≫ x.proj i) = (x.basis.pt i).hom := by
  obtain ⟨p, hp⟩ := x.cone_exists (fun i => (x.basis.pt i).hom)
    (fun _ _ e => x.basis.pt_trans e)
  exact ⟨Sp.pre p, by simpa⟩
public def val : x.O →+* x.Ω := x.val_exists.choose
lemma val_proj (i : x.Idx) : (Sp.map x.val ≫ x.proj i) = (x.basis.pt i).hom :=
  x.val_exists.choose_spec i
lemma val_locMap : (Sp.map x.val ≫ x.locMap) = x.hom := by
  rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, x.val_proj, Lift.fac]
public def locLift : x.Lift x.locMap := ⟨Sp.map x.val, x.val_locMap⟩
public abbrev locPt : x.loc.GeomPt := x.locLift.up
lemma locPt_hom : x.locPt.hom = Sp.map x.val := rfl
@[simp] lemma push_locPt : x.locPt.push x.locMap = x := x.locLift.push_up
@[simp]
lemma locPt_locMap : (x.locPt.hom ≫ x.locMap) = x.hom := x.val_locMap
@[simp]
lemma locPt_proj (i : x.Idx) : (x.locPt.hom ≫ x.proj i) = (x.basis.pt i).hom := x.val_proj i
lemma ofStage_lifting (i : x.Idx) :
    Hensel.EtaleLifting (x.ofStage i) x.val := by
  apply Hensel.EtaleLifting.of_scheme
  intro Y f _ p hp
  change _ = (Sp.map x.val ≫ x.proj i) at hp
  rw [x.val_proj] at hp
  obtain ⟨j, e, g, h₁, h₂⟩ := x.basis.dominates i f ⟨p, hp⟩
  exact ⟨(x.proj j ≫ g), by rw [Category.assoc, h₁, x.proj_trans]; rfl, by
    rw [← Category.assoc, x.val_proj]; exact h₂⟩
private lemma strict_aux : IsLocalHom x.val ∧ StrictHenselian x.O := by
  apply StrictHenselian.of_approx
  intro s hs
  choose i b h using x.exists_ofStage
  obtain ⟨j, hj⟩ := (hs.image i).bddAbove
  refine ⟨_, _, x.ofStage j, x.ofStage_lifting j, fun a ha => ?_⟩
  exact ⟨_, (x.ofStage_stageMap (hj (Set.mem_image_of_mem i ha)) (b a)).trans (h a)⟩
public instance : StrictHenselian x.O := x.strict_aux.2
public instance : IsLocalHom x.val := x.strict_aux.1
@[simp] lemma center_locPt : x.locPt.center = IsLocalRing.closedPoint x.O :=
  spMap_field_closed x.val _
lemma strict_loc : IsStrictCenter x.locPt.center := by
  rw [x.center_locPt]
  exact isStrictCenter_closedPoint _
end
end OAI.NumberTheory.Transcendence.OverPoint
section
namespace OAI.NumberTheory.Transcendence
variable {X Y Z T : Scheme.{0}} {K : Type} [Field K]
public class StrictUniqueLift (f : X ⟶ Y) : Prop where
  existsLift {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : (a ≫ f) = (p ≫ g)) :
    ∃ l : T ⟶ X, (l ≫ f) = g ∧ (p ≫ l) = a
  homExt {K : Type} [Field K] {T : Scheme.{0}} (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : (u ≫ f) = (v ≫ f)) (e : (p ≫ u) = (p ≫ v)) : u = v
namespace StrictUniqueLift
lemma exists_lift (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) (g : T ⟶ Y) (a : Sp K ⟶ X)
    (w : (a ≫ f) = (p ≫ g)) :
    ∃ l : T ⟶ X, (l ≫ f) = g ∧ (p ≫ l) = a := existsLift p h g a w
lemma ext (f : X ⟶ Y) [StrictUniqueLift f] (p : Sp K ⟶ T)
    (h : IsStrictCenter (p default)) {u v : T ⟶ X}
    (w : (u ≫ f) = (v ≫ f)) (e : (p ≫ u) = (p ≫ v)) : u = v := homExt p h w e
public instance (f : X ⟶ Y) [Etale f] : StrictUniqueLift f where
  existsLift p h g a w := h.exists_lift f g a p rfl w
  homExt p h _ _ w e := h.hom_ext _ w p ⟨_, rfl⟩ e
public instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift f] [StrictUniqueLift g] :
    StrictUniqueLift ((f ≫ g)) where
  existsLift p h k a w := by
    obtain ⟨b, hb, h'⟩ := exists_lift g p h k ((a ≫ f)) (by rwa [Category.assoc])
    obtain ⟨l, hl, h''⟩ := exists_lift f p h b a h'.symm
    exact ⟨l, by rw [← Category.assoc, hl, hb], h''⟩
  homExt p h u v w e := by
    apply ext f p h _ e
    apply ext g p h
    · simpa
    · rw [← Category.assoc, ← Category.assoc, e]
lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [StrictUniqueLift g]
    [StrictUniqueLift ((f ≫ g))] : StrictUniqueLift f where
  existsLift p h k a w := by
    obtain ⟨l, hl, e⟩ := exists_lift ((f ≫ g)) p h ((k ≫ g)) a
      (by rw [← Category.assoc, w, Category.assoc])
    exact ⟨l, ext g p h (by rwa [Category.assoc])
      (by rw [← Category.assoc, e, w]), e⟩
  homExt p h _ _ w e := ext ((f ≫ g)) p h
    (by rw [← Category.assoc, ← Category.assoc, w]) e
lemma base_change {S : Scheme.{0}} {i : X ⟶ Y} {j : X ⟶ Z}
    {f : Y ⟶ S} {g : Z ⟶ S} (H : IsPullback i j f g) [StrictUniqueLift f] :
    StrictUniqueLift j where
  existsLift p h k a w := by
    obtain ⟨b, hb, e⟩ := exists_lift f p h ((k ≫ g)) ((a ≫ i))
      (by rw [Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    obtain ⟨l, h₁, h₂⟩ := H.exists_lift b k hb
    exact ⟨l, h₂, H.hom_ext (by rw [Category.assoc, h₁, e])
      (by rw [Category.assoc, h₂, w])⟩
  homExt p h _ _ w e := H.hom_ext (ext f p h
    (by rw [Category.assoc, Category.assoc, H.w, ← Category.assoc, w, Category.assoc])
    (by rw [← Category.assoc, ← Category.assoc, e])) w
end StrictUniqueLift
namespace OverPoint
variable (x : X.GeomPt)
public instance : StrictUniqueLift x.locMap where
  existsLift p h g a w := by
    choose u h₁ h₂ using fun i =>
      StrictUniqueLift.exists_lift (x.basis.map i) p h g ((a ≫ x.proj i)) (by simp [w])
    obtain ⟨l, hl⟩ := x.cone_exists u (by
      intro i j e
      apply StrictUniqueLift.ext (x.basis.map i) p h
      · simp [h₁]
      · rw [← Category.assoc, h₂, Category.assoc, x.proj_trans, h₂])
    exact ⟨l, by rw [← x.proj_map Classical.ofNonempty, ← Category.assoc, hl, h₁],
      x.proj_ext (by simp [hl, h₂])⟩
  homExt p h _ _ w e := x.proj_ext fun i =>
    StrictUniqueLift.ext (x.basis.map i) p h (by simp [w])
      (by rw [← Category.assoc, ← Category.assoc, e])
lemma factor_loc (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    (g : T ⟶ X) (m : Sp K ⟶ Sp x.Ω) (w : (m ≫ x.hom) = (p ≫ g)) :
    ∃ l : T ⟶ x.loc, (l ≫ x.locMap) = g ∧ (p ≫ l) = (m ≫ x.locPt.hom) :=
  StrictUniqueLift.exists_lift _ p h g _ (by simp [w])
lemma loc_ext (p : Sp K ⟶ T) (h : IsStrictCenter (p default))
    {u v : T ⟶ x.loc} (w : (u ≫ x.locMap) = (v ≫ x.locMap)) (e : (p ≫ u) = (p ≫ v)) :
    u = v := StrictUniqueLift.ext _ p h w e
lemma locMap_isIso (h : IsStrictCenter x.center) : IsIso x.locMap := by
  obtain ⟨s, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap x.hom h (𝟙 X)
    x.locPt.hom (by simp)
  refine ⟨s, x.loc_ext x.locPt.hom x.strict_loc (by simp [h₁]) ?_, h₁⟩
  rw [← Category.assoc, x.locPt_locMap, h₂, Category.comp_id]
lemma ext_loc (f : Y ⟶ Z) [StrictUniqueLift f] {u v : x.loc ⟶ Y}
    (w : (u ≫ f) = (v ≫ f)) (e : (x.locPt.hom ≫ u) = (x.locPt.hom ≫ v)) :
    u = v := StrictUniqueLift.ext _ x.locPt.hom x.strict_loc w e
namespace Lift
variable {x} {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
lemma span_exists : ∃ l : x.loc ⟶ Y, (l ≫ f) = x.locMap ∧ (x.locPt.hom ≫ l) = t.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def span : x.loc ⟶ Y := t.span_exists.choose
@[simp] lemma span_fac : (t.span ≫ f) = x.locMap :=
  t.span_exists.choose_spec.1
@[simp] lemma span_fac_assoc {W : Scheme.{0}} (h : X ⟶ W) : (t.span ≫ ((f ≫ h))) = (x.locMap ≫ h) := by rw [← Category.assoc, t.span_fac]
@[simp] lemma locPt_span : (x.locPt.hom ≫ t.span) = t.hom :=
  t.span_exists.choose_spec.2
@[simp] lemma locPt_span_assoc {W : Scheme.{0}} (h : Y ⟶ W) : (x.locPt.hom ≫ ((t.span ≫ h))) = (t.hom ≫ h) := by rw [← Category.assoc, t.locPt_span]
lemma eq_span (u : x.loc ⟶ Y) (w : (u ≫ f) = x.locMap)
    (e : (x.locPt.hom ≫ u) = t.hom) : u = t.span :=
  x.ext_loc f (by rw [w, span_fac]) (by rw [e, locPt_span])
lemma span_post (g : Y ⟶ Z) {f' : Z ⟶ X} [StrictUniqueLift f'] (w : (g ≫ f') = f) :
    (t.post g w).span = (t.span ≫ g) := by
  symm
  exact eq_span _ _ (by simp [w]) (by rw [← Category.assoc, t.locPt_span]; rfl)
lemma span_eq_span {t' : x.Lift f} : t.span = t'.span ↔ t = t' :=
  ⟨fun h => Lift.ext (by rw [← t.locPt_span, h, t'.locPt_span]), congrArg _⟩
public instance : StrictUniqueLift t.span := by
  have : StrictUniqueLift ((t.span ≫ f)) := by rw [span_fac]; infer_instance
  exact StrictUniqueLift.of_comp t.span f
end Lift
@[simp]
lemma span_res {U V : X.EtChart} (t : x.Lift U.hom) (i : U ⟶ V) :
    (t.res i).span = (t.span ≫ i.left) := t.span_post i.left i.w
@[simp] lemma span_proj (i : x.Idx) : (x.basis.pt i).span = x.proj i :=
  (Lift.eq_span _ _ (x.proj_map _) (x.locPt_proj _)).symm
@[simp] lemma span_locLift : x.locLift.span = 𝟙 _ :=
  (Lift.eq_span _ _ (Category.id_comp _) (Category.comp_id _)).symm
variable (f : X ⟶ Y)
lemma mapLoc_exists : ∃ l : x.loc ⟶ (x.push f).loc,
    (l ≫ (x.push f).locMap) = (x.locMap ≫ f) ∧
    (x.locPt.hom ≫ l) = (x.push f).locPt.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def mapLoc : x.loc ⟶ (x.push f).loc := (x.mapLoc_exists f).choose
@[simp]
lemma mapLoc_locMap :
    (x.mapLoc f ≫ (x.push f).locMap) = (x.locMap ≫ f) :=
  (x.mapLoc_exists f).choose_spec.1
@[simp]
lemma locPt_mapLoc :
    (x.locPt.hom ≫ x.mapLoc f) = (x.push f).locPt.hom :=
  (x.mapLoc_exists f).choose_spec.2
@[simp] lemma locPt_mapLoc_assoc {W : Scheme.{0}} (h : (x.push f).loc ⟶ W) : (x.locPt.hom ≫ ((x.mapLoc f ≫ h))) = ((x.push f).locPt.hom ≫ h) := by rw [← Category.assoc, x.locPt_mapLoc f]
@[simp] lemma push_mapLoc :
    x.locPt.push (x.mapLoc f) = (x.push f).locPt :=
  congrArg (OverPoint.mk _) (x.locPt_mapLoc f)
public def mapLocTo (y : Y.GeomPt) (h : x.push f = y) : x.loc ⟶ y.loc :=
  h ▸ x.mapLoc f
@[simp]
lemma mapLocTo_locMap (y : Y.GeomPt) (h : x.push f = y) :
    (x.mapLocTo f y h ≫ y.locMap) = (x.locMap ≫ f) := by
  subst y; exact mapLoc_locMap ..
@[simp] lemma mapLocTo_locMap_assoc (y : Y.GeomPt) (h : x.push f = y) {W : Scheme.{0}} (u : Y ⟶ W) :
    (x.mapLocTo f y h ≫ ((y.locMap ≫ u))) = (x.locMap ≫ ((f ≫ u))) := by
  rw [← Category.assoc, x.mapLocTo_locMap f y h, Category.assoc]
@[simp] lemma push_mapLocTo (y : Y.GeomPt) (h : x.push f = y) :
    x.locPt.push (x.mapLocTo f y h) = y.locPt := by
  subst y; exact push_mapLoc ..
lemma mapLocTo_rfl : x.mapLocTo f _ rfl = x.mapLoc f := rfl
@[simp] lemma mapLocTo_id :
    x.mapLocTo (𝟙 _) _ x.push_id = 𝟙 _ :=
  x.ext_loc x.locMap (by simp) ((push_eq_iff ..).mp (by simp))
lemma mapLocTo_comp (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt)
    (h : x.push f = y) (k : y.push g = z) :
    (x.mapLocTo f y h ≫ y.mapLocTo g z k) =
      x.mapLocTo ((f ≫ g)) z (by rw [push_comp, h, k]) :=
  x.ext_loc z.locMap (by rw [Category.assoc, mapLocTo_locMap, mapLocTo_locMap_assoc, mapLocTo_locMap])
    ((push_eq_iff ..).mp (by rw [push_comp, push_mapLocTo, push_mapLocTo, push_mapLocTo]))
lemma mapLoc_comp (g : Y ⟶ Z) :
    x.mapLoc ((f ≫ g)) = (x.mapLoc f ≫ (x.push f).mapLoc g) :=
  (x.mapLocTo_comp f g _ _ rfl rfl).symm
lemma mapLoc_id : x.mapLoc (𝟙 _) = 𝟙 x.loc := x.mapLocTo_id
lemma span_map {i : Z ⟶ T} {u : Z ⟶ X} {v : T ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (w : CommSq i u v f) (t : x.Lift u) :
    (x.mapLoc f ≫ (t.map w).span) = (t.span ≫ i) := by
  apply x.ext_loc v
  · rw [Category.assoc, Lift.span_fac, mapLoc_locMap, Category.assoc, w.w,
      Lift.span_fac_assoc]
  · rw [locPt_mapLoc_assoc, Lift.locPt_span, Lift.locPt_span_assoc, Lift.hom_map]
section
variable [StrictUniqueLift f]
@[simp]
lemma mapLoc_span : (x.mapLoc f ≫ (x.taut f).span) = x.locMap :=
  x.ext_loc f (by rw [Category.assoc, Lift.span_fac, mapLoc_locMap]) (by rw [← Category.assoc, x.locPt_mapLoc, Lift.locPt_span]; exact x.locPt_locMap.symm)
public instance : IsIso (x.mapLoc f) := by
  obtain ⟨g, h₁, h₂⟩ := StrictUniqueLift.exists_lift x.locMap
    (x.push f).locPt.hom (x.push f).strict_loc (x.taut f).span x.locPt.hom (by rw [Lift.locPt_span]; exact x.locPt_locMap)
  exact ⟨g,
    x.ext_loc x.locMap (by rw [Category.assoc, h₁, mapLoc_span, Category.id_comp]) (by rw [← Category.assoc, x.locPt_mapLoc, h₂, Category.comp_id]),
    (x.push f).ext_loc (x.push f).locMap (by
      rw [Category.assoc, mapLoc_locMap, ← Category.assoc, h₁, Lift.span_fac,
        Category.id_comp]) (by rw [← Category.assoc, h₂, x.locPt_mapLoc, Category.comp_id])⟩
public instance (y : Y.GeomPt) (h : x.push f = y) : IsIso (x.mapLocTo f y h) := by
  subst y
  rw [mapLocTo_rfl]
  infer_instance
end
variable {x f}
namespace Lift
variable {f : Y ⟶ X} [StrictUniqueLift f] (t : x.Lift f)
public abbrev down : t.up.loc ⟶ x.loc := t.up.mapLocTo f x t.push_up
@[simp]
lemma down_span : (t.down ≫ t.span) = t.up.locMap := by
  induction x, t using Lift.induction with
  | taut y => exact y.mapLoc_span f
omit [StrictUniqueLift f] in
@[simp]
lemma locPt_down : (t.up.locPt.hom ≫ t.down) = x.locPt.hom := by
  induction x, t using Lift.induction with
  | taut y => exact y.locPt_mapLoc f
end Lift
variable (x f)
public def mapO : (x.push f).O →+* x.O := Sp.pre (x.mapLoc f)
@[simp] lemma spMap_mapO : Sp.map (x.mapO f) = x.mapLoc f := Sp.map_pre _
@[simp] lemma val_mapO (a : (x.push f).O) :
    x.val (x.mapO f a) = (x.push f).val a :=
  DFunLike.congr_fun (show x.val.comp (x.mapO f) = (x.push f).val from
    spMap_inj (by rw [Sp.map_comp, spMap_mapO]; exact x.locPt_mapLoc f)) a
public instance : IsLocalHom (x.mapO f) where
  map_nonunit a h := IsUnit.of_map (x.push f).val _ (by rw [← x.val_mapO]; exact h.map _)
lemma mapO_id : x.mapO (𝟙 X) = RingHom.id x.O :=
  spMap_inj ((x.spMap_mapO _).trans ((x.mapLoc_id).trans Sp.map_id.symm))
lemma mapO_comp (g : Y ⟶ Z) :
    x.mapO ((f ≫ g)) = (x.mapO f).comp ((x.push f).mapO g) := by
  have h : Sp.map ((x.mapO f).comp ((x.push f).mapO g)) =
      (x.mapLoc f ≫ (x.push f).mapLoc g) := by
    rw [Sp.map_comp, spMap_mapO, spMap_mapO]
  exact spMap_inj ((x.spMap_mapO ((f ≫ g))).trans ((x.mapLoc_comp f g).trans h.symm))
lemma bijective_pre {A B : Type} [CommRing A] [CommRing B] (g : Sp B ⟶ Sp A)
    [IsIso g] : Function.Bijective (Sp.pre g) := by
  have l : (Sp.pre (inv g)).comp (Sp.pre g) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  have r : (Sp.pre g).comp (Sp.pre (inv g)) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  exact ⟨Function.LeftInverse.injective (g := Sp.pre (inv g)) (DFunLike.congr_fun l),
    fun b => ⟨_, DFunLike.congr_fun r b⟩⟩
lemma bijective_mapO [StrictUniqueLift f] : Function.Bijective (x.mapO f) :=
  bijective_pre _
public def locPoint : X.pt x.O := ⟨x.locMap⟩
@[simp]
lemma support_locPoint : x.locPoint.support = x.center := by
  change x.locMap (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg center x.push_locPt
lemma locPoint_mapO :
    (x.push f).locPoint.map (x.mapO f) = f.pt x.locPoint :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map, spMap_mapO]; exact x.mapLoc_locMap f)
public def ofOs : X.Os x.center →+* x.O :=
  x.locPoint.evalOs' _ x.support_locPoint
public instance : IsLocalHom x.ofOs := by unfold ofOs; infer_instance
lemma ptOs_ofOs : (X.ptOs x.center).map x.ofOs = x.locPoint :=
  Scheme.pt.ptOs_map_evalOs' ..
lemma ofOs_naturality :
    (x.mapO f).comp (x.push f).ofOs = x.ofOs.comp (f.mapOs' x.center (x.push f).center rfl) := by
  apply Scheme.ptOs_map_injective (x.push f).center
  rw [← Scheme.pt.map_map, ptOs_ofOs, locPoint_mapO]
  rw [← x.ptOs_ofOs, Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map]
  rfl
public def germ : Γ(X, ⊤) →+* x.O := x.locPoint.evalΓ
lemma germ_def (s : Γ(X, ⊤)) : x.germ s = Sp.global.symm (x.locMap.appTop s) := rfl
lemma ofOs_germOs_top (s : Γ(X, ⊤)) :
    x.ofOs (X.germOs ⊤ _ trivial s) = x.germ s :=
  Scheme.pt.evalOs'_germOs_top ..
lemma germ_naturality (s : Γ(Y, ⊤)) :
    x.mapO f ((x.push f).germ s) = x.germ (f.appTop s) := by
  rw [germ, ← Scheme.pt.evalΓ_map, locPoint_mapO]
  rfl
lemma val_locPoint : x.locPoint.map x.val = x.pt := Scheme.pt.ext x.val_locMap
lemma val_germ (s : Γ(X, ⊤)) : x.val (x.germ s) = x.pt.evalΓ s := by
  rw [germ, ← Scheme.pt.evalΓ_map, val_locPoint]
lemma germ_isUnit (s : Γ(X, ⊤)) :
    IsUnit (x.germ s) ↔ x.center ∈ X.basicOpen s := by
  rw [← x.support_locPoint, Scheme.pt.support_basicOpen_iff_evalΓ, germ]
end OverPoint
end OAI.NumberTheory.Transcendence
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.locPt_locMap_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{1} (OAI.NumberTheory.Transcendence.OverPoint.locPt x)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{1} x) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.locPt_locMap]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.down_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} t.down (CategoryTheory.CategoryStruct.comp.{0, 1} t.span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.up.{1} t).locMap h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.down_span]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_locMap_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Y Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.push.{1} x f).locMap h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) (CategoryTheory.CategoryStruct.comp.{0, 1} f h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_locMap]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_trans_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {i j : OAI.NumberTheory.Transcendence.OverPoint.Idx x} (h : LE.le.{0} i j) {Z : AlgebraicGeometry.Scheme.{0}} (h_1 : Quiver.Hom.{0, 1} (AlgebraicGeometry.Sp.{0} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).ring i)) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x j) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x i) h_1) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.proj_trans]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_comp_assoc {X Y Z : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : X ⟶ Y) (g : Y ⟶ Z) (y : Y.GeomPt) (z : Z.GeomPt) (h : x.push f = y) (k : y.push g = z) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h_1 : z.loc ⟶ Z_1) : (x.mapLocTo f y h ≫ ((y.mapLocTo g z k ≫ h_1))) = (x.mapLocTo ((f ≫ g)) z (by subst y z; rfl) ≫ h_1) := by rw [← CategoryTheory.Category.assoc, _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_comp]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_span_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.taut.{1} x f).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.mapLoc_span]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.proj_map_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (i : OAI.NumberTheory.Transcendence.OverPoint.Idx x) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} X Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.proj x i) (CategoryTheory.CategoryStruct.comp.{0, 1} ((OAI.NumberTheory.Transcendence.OverPoint.basis x).map i) h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.locMap x) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.proj_map]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.locPt_proj_assoc {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (i : x.Idx) {Z : AlgebraicGeometry.Scheme.{0}} (h : AlgebraicGeometry.Sp (x.basis.ring i) ⟶ Z) : (x.locPt.hom ≫ ((x.proj i ≫ h))) = ((x.basis.pt i).hom ≫ h) := by rw [← CategoryTheory.Category.assoc, x.locPt_proj i]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.locPt_down_assoc : ∀ {X Y : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.loc x) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.up.{1} t).locPt) (CategoryTheory.CategoryStruct.comp.{0, 1} t.down h)) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.hom.{1} (OAI.NumberTheory.Transcendence.OverPoint.locPt x)) h) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.locPt_down]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.span_map_assoc : ∀ {X Y Z T : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) (f : Quiver.Hom.{0, 1} X Y) {i : Quiver.Hom.{0, 1} Z T} {u : Quiver.Hom.{0, 1} Z X} {v : Quiver.Hom.{0, 1} T Y} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift u] [inst_1 : OAI.NumberTheory.Transcendence.StrictUniqueLift v] (w : CategoryTheory.CommSq.{0, 1} i u v f) (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x u) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} T Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.map.{1} t w).span h)) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} i h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.span_map]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.span_res_assoc : ∀ {X : AlgebraicGeometry.Scheme.{0}} (x : X.GeomPt) {U V : X.EtChart} (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x (OAI.NumberTheory.Transcendence.OverChart.hom.{1} U)) (i : Quiver.Hom.{0, 1} U V) {Z : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} (OAI.NumberTheory.Transcendence.OverChart.left.{1} V) Z), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.res.{1} t i).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverChart.Hom.left.{1} i) h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.span_res]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_post_assoc : ∀ {X Y Z : AlgebraicGeometry.Scheme.{0}} {x : X.GeomPt} {f : Quiver.Hom.{0, 1} Y X} [inst : OAI.NumberTheory.Transcendence.StrictUniqueLift f] (t : OAI.NumberTheory.Transcendence.OverPoint.Lift.{1} x f) (g : Quiver.Hom.{0, 1} Y Z) {f' : Quiver.Hom.{0, 1} Z X} [inst_1 : OAI.NumberTheory.Transcendence.StrictUniqueLift f'] (w : Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} g f') f) {Z_1 : AlgebraicGeometry.Scheme.{0}} (h : Quiver.Hom.{0, 1} Z Z_1), Eq.{1} (CategoryTheory.CategoryStruct.comp.{0, 1} (OAI.NumberTheory.Transcendence.OverPoint.Lift.post.{1} t g w).span h) (CategoryTheory.CategoryStruct.comp.{0, 1} t.span (CategoryTheory.CategoryStruct.comp.{0, 1} g h)) := by intros; rw [← CategoryTheory.Category.assoc, @_root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.span_post]; try rw [CategoryTheory.Category.assoc]
end
end
end

-- Deep.Lisse.Affine
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry TensorProduct
variable {X : Scheme.{0}}
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace OverPoint
public abbrev ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (Sp R).GeomPt := .of (Sp.map t)
public def rv (x : (Sp R).GeomPt) : R →+* x.Ω := Sp.pre x.hom
variable (x : (Sp R).GeomPt)
@[simp] theorem map_rv : Sp.map x.rv = x.hom := Sp.map_pre _
@[simp] theorem rv_ofRing {K : Type} [Field K] [IsAlgClosed K] (t : R →+* K) :
    (ofRing t).rv = t := Sp.pre_map t
theorem rv_push (f : S →+* R) :
    (x.push (Sp.map f)).rv = x.rv.comp f := by
  apply Function.LeftInverse.injective Sp.pre_map
  simp [Sp.map_comp]
public def ps : PrimeSpectrum R := x.center
theorem ps_mem_basicOpen (r : R) :
    x.ps ∈ PrimeSpectrum.basicOpen r ↔ x.rv r ≠ 0 := by
  rw [PrimeSpectrum.mem_basicOpen, ps, center, ← map_rv]
  generalize (default : Sp x.Ω) = p
  let q : PrimeSpectrum x.Ω := p
  change x.rv r ∉ q.asIdeal ↔ _
  have h : q = ⟨⊥, inferInstance⟩ := Subsingleton.elim ..
  rw [h]; rfl
theorem ps_surjective : Function.Surjective (ps (R := R)) := center_surjective
end OverPoint
open OverPoint
theorem rv_ext_idem {s t : R} (hs : IsIdempotentElem s) (ht : IsIdempotentElem t)
    (h : ∀ x : (Sp R).GeomPt, x.rv s = x.rv t) : s = t := by
  suffices e : (⟨s, hs⟩ : {s : R // IsIdempotentElem s}) = ⟨t, ht⟩ from congrArg Subtype.val e
  apply PrimeSpectrum.isIdempotentElemEquivClopens.injective
  ext p
  obtain ⟨x, rfl⟩ := ps_surjective p
  exact (x.ps_mem_basicOpen s).trans (by rw [h]; exact (x.ps_mem_basicOpen t).symm)
namespace EtSite
theorem of_clopen {P : X.GeomPt → Prop} (h : (EtSite X).Clopen P) :
    ∃ s : Set X, IsClopen s ∧ ∀ x, P x ↔ x.center ∈ s := by
  let s : Set X := {x | P (ofPoint x)}
  have key (x : X.GeomPt) : ∀ᶠ y in nhds x.center, P x ↔ y ∈ s := by
    obtain ⟨U, t, ht⟩ := h x
    filter_upwards [U.hom.isOpenMap.isOpen_range.mem_nhds ⟨_, t.apply_center_up⟩] with y hy
    exact ht (ofPoint y) (((ofPoint y).nonempty_lift_iff U.hom).mpr (by simpa)).some
  refine ⟨s, And.symm ⟨isOpen_iff_mem_nhds.mpr ?_, isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)⟩,
    fun x => (key x).self_of_nhds⟩
  · intro x hx
    simpa using (key (ofPoint x)).mono (fun _ e => e.mp hx)
  · intro x hx
    change ∀ᶠ y in nhds x, y ∉ s
    change ¬P (ofPoint x) at hx
    simpa using (key (ofPoint x)).mono (fun _ e => mt e.mpr hx)
theorem preconnected (X : Scheme.{0}) [PreconnectedSpace X] :
    (EtSite X).Preconnected := by
  intro P h
  obtain ⟨s, hs, h⟩ := of_clopen h
  suffices ∀ x y, P x → P y from fun x y => ⟨this x y, this y x⟩
  rintro x y
  rw [h, h]
  intro hx
  rw [hs.eq_univ ⟨_, hx⟩]
  trivial
open scoped Classical in
theorem of_clopen_affine {P : (Sp R).GeomPt → Prop} (h : (EtSite (Sp R)).Clopen P) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x, x.rv e = if P x then 1 else 0 := by
  obtain ⟨s, hs, h⟩ := of_clopen h
  obtain ⟨e, he, hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (R := R) hs
  refine ⟨e, he, fun x => ?_⟩
  have hh : P x ↔ x.rv e ≠ 0 := (h x).trans <| by
    change x.ps ∈ (s : Set (PrimeSpectrum R)) ↔ _
    rw [hs]
    exact x.ps_mem_basicOpen e
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x.rv) with H|H <;> simp [hh, H]
end EtSite
namespace Sheets
theorem IsLocal.clopen_eq {S : Site} {M : S.pt → Type*} {a : Sheets M}
    (ha : a.IsLocal) {s t : ∀ x, M x} (hs : a.Global s) (ht : a.Global t) :
    S.Clopen (fun x => s x = t x) := by
  intro x
  obtain ⟨U, y, e, he⟩ := ha.frame x
  have h := ((hs U).near_eq (e.good (s x)) (x := y) (by simp [he])).and
    ((ht U).near_eq (e.good (t x)) (x := y) (by simp [he]))
  obtain ⟨V, z, f, -, h⟩ := h
  exact ⟨V, z, fun p w => by dsimp; rw [(h p w).1, (h p w).2, Equiv.apply_eq_iff_eq]⟩
end Sheets
namespace OverPoint
variable [Algebra R S]
public def liftSol (x : (Sp R).GeomPt) :
    x.Lift (Sp.map (algebraMap R S)) ≃ Sol x.rv S where
  toFun t := ⟨t.up.rv, fun r => by
    have h : t.up.rv.comp (algebraMap R S) = x.rv := by
      apply Function.LeftInverse.injective Sp.pre_map
      rw [Sp.map_comp, map_rv, map_rv]
      exact t.fac
    exact DFunLike.congr_fun h r⟩
  invFun u := ⟨Sp.map u.toRingHom, by
    have h : u.toRingHom.comp (algebraMap R S) = x.rv := RingHom.ext u.commutes
    rw [← Sp.map_comp, h, map_rv]⟩
  left_inv t := Lift.ext t.up.map_rv
  right_inv u := Sol.ext (by have := DFunLike.congr_fun (Sp.pre_map u.toRingHom); exact this)
end OverPoint
variable {I : Type} [Finite I] {D : I → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
namespace Sol
variable {K : Type*} [CommRing K] [IsDomain K] {σ : R →+* K}
theorem pi_bijective : Function.Bijective
    (fun p : (i : I) × Sol σ (D i) => p.2.comp (Pi.evalAlgHom R D p.1)) := by
  classical
  constructor
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    have h' (a : ∀ i, D i) : u (a i) = v (a j) := by
      have := DFunLike.congr_fun h a; exact this
    obtain rfl : i = j := by
      by_contra! ne
      simpa [ne.symm] using h' (Pi.single i 1)
    congr
    apply Sol.ext; intro a
    simpa using h' (Pi.single i a)
  · intro u
    obtain ⟨i, q, h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker u.toRingHom,
      RingHom.ker_isPrime _⟩
    let f := Pi.evalRingHom D i
    have ker : RingHom.ker f ≤ RingHom.ker u.toRingHom := by
      rw [← show q.asIdeal.comap f = RingHom.ker u.toRingHom from congrArg PrimeSpectrum.asIdeal h]
      apply Ideal.ker_le_comap
    let g := f.liftOfSurjective (Function.surjective_eval _) ⟨_, ker⟩
    have hg (a : ∀ i, D i) : g (a i) = u a := by
      have hh : g.comp f = u.toRingHom := RingHom.liftOfSurjective_comp ..
      have := DFunLike.congr_fun hh a; exact this
    exact ⟨⟨i, g, fun r => (hg (algebraMap R _ r)).trans (u.commutes r)⟩, Sol.ext hg⟩
public def ofPi : (Σ i, Sol σ (D i)) ≃ Sol σ (∀ i, D i) :=
  Equiv.ofBijective _ pi_bijective
@[simp]
theorem ofPi_symm_eval (i : I) (u : Sol σ (D i)) :
    ofPi.symm (u.comp (Pi.evalAlgHom R D i)) = ⟨i, u⟩ :=
  ofPi.symm_apply_apply ⟨i, u⟩
end Sol
namespace EtSite
variable [Algebra R S]
theorem etale_iff : Etale (Sp.map (algebraMap R S)) ↔ Algebra.Etale R S :=
  HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap
variable [Algebra.Etale R S]
public abbrev affine (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    (Sp R).EtChart :=
  ⟨Sp S, Sp.map (algebraMap R S), etale_iff.mpr inferInstance⟩
variable [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B]
public def affineMap (f : A →ₐ[R] B) : affine R B ⟶ affine R A :=
  ⟨Sp.map f.toRingHom, by
    change (Sp.map f.toRingHom ≫ Sp.map (algebraMap R A)) = Sp.map (algebraMap R B)
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)⟩
theorem liftSol_res {x : (Sp R).GeomPt} (u : x.Lift (affine R B).hom) (f : A →ₐ[R] B) :
    x.liftSol (u.res (affineMap f)) = (x.liftSol u).comp f := by
  have := DFunLike.congr_fun (u.up.rv_push f.toRingHom)
  exact Sol.ext this
theorem sp_etale : Etale (Sp.map (algebraMap R S)) := (affine R S).prop
noncomputable local instance _linst_f303_sp_etale_1 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
theorem hasSol [Module.FaithfullyFlat R S] (x : (Sp R).GeomPt) : Nonempty (Sol x.rv S) :=
  ((x.nonempty_lift_iff (affine R S).hom).mpr
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) x.ps)).map x.liftSol
end EtSite
namespace Sheets
open EtSite
noncomputable local instance _linst_f303_sp_etale_2 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]
public def AffGood (a : Sheets M) (s : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x) : Prop :=
  a.Good (U := affine R S) (fun x t => s x (x.liftSol t))
variable {s t : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x}
theorem AffGood.res (hs : a.AffGood s) (f : S →ₐ[R] A) :
    a.AffGood (fun x u => s x (u.comp f)) :=
  (Good.res hs (affineMap f)).congr fun _ _ => congrArg _ (liftSol_res _ _)
open scoped Classical in
theorem AffGood.equalizer (hs : a.AffGood s) (ht : a.AffGood t) (ha : a.IsLocal) :
    ∃ e : S, IsIdempotentElem e ∧
      ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u e = if s x u = t x u then 1 else 0 := by
  let V := affine R S
  let f := OverSite.map (@Etale) EtField.sp V.hom
  have h {v : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x} (hv : a.AffGood v) :
      (f.pullSheets a).Global (fun y => v _ ((f y).liftSol (y.taut V.hom))) :=
    fun U => f.pull_good (OverSite.taut_global V U) hv
  obtain ⟨e, he, H⟩ := of_clopen_affine ((ha.pull f).clopen_eq (h hs) (h ht))
  refine ⟨e, he, fun x u => ?_⟩
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact H y
variable [∀ i, Algebra.Etale R (D i)]
theorem AffGood.pi {v : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x}
    (h : ∀ i, a.AffGood (fun x u => v x (u.comp (Pi.evalAlgHom R D i)))) :
    a.AffGood v := by
  apply a.locality
  intro x w
  obtain ⟨⟨i, u⟩, eq⟩ := Sol.pi_bijective.surjective (x.liftSol w)
  obtain ⟨y, rfl⟩ := x.liftSol.surjective u
  refine ⟨_, y, affineMap (Pi.evalAlgHom R D i), x.liftSol.injective
    ((liftSol_res _ _).trans eq), ?_⟩
  exact Good.congr (h i) fun p z => congrArg (v p) (liftSol_res _ _).symm
theorem AffGood.glue (v : ∀ (i : I) (x : (Sp R).GeomPt), Sol x.rv (D i) → M x)
    (h : ∀ i, a.AffGood (v i)) :
    ∃ w : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x, a.AffGood w ∧
      ∀ i x u, w x (u.comp (Pi.evalAlgHom R D i)) = v i x u := by
  refine ⟨fun x u => (fun p : Σ i, Sol x.rv (D i) => v p.1 x p.2)
    (Sol.ofPi.symm u), ?_, ?_⟩
  · apply pi
    intro i
    exact Good.congr (h i) fun x t => by dsimp; rw [Sol.ofPi_symm_eval]
  · intro i x u; dsimp; rw [Sol.ofPi_symm_eval]
public structure AffFrame (a : Sheets M) (S : Type) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (J : Type*) where
  equiv (x : (Sp R).GeomPt) (u : Sol x.rv S) : J ≃ M x
  good (i : J) : a.AffGood (fun x u => equiv x u i)
variable {J : Type*}
public instance : CoeFun (a.AffFrame S J) (fun _ => ∀ x, Sol x.rv S → (J ≃ M x)) :=
  ⟨AffFrame.equiv⟩
public def Frame.affine (f : a.Frame (EtSite.affine R S) J) : a.AffFrame S J where
  equiv x u := f x (x.liftSol.symm u)
  good i := (f.good i).congr (fun _ _ => by simp)
public def AffFrame.frame (f : a.AffFrame S J) : a.Frame (affine R S) J :=
  ⟨fun x u => f x (x.liftSol u), f.good⟩
public def AffFrame.pi (f : ∀ i, a.AffFrame (D i) J) : a.AffFrame (∀ i, D i) J where
  equiv x u := (f (Sol.ofPi.symm u).1) x (Sol.ofPi.symm u).2
  good j := AffGood.pi (fun i => Good.congr ((f i).good j) fun x t => by
    dsimp; rw [Sol.ofPi_symm_eval])
private theorem affine_refinement (U : (Sp R).EtChart) (p : U.left) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C)
      (g : affine R C ⟶ U), p ∈ Set.range g.left := by
  suffices h : ∃ (C : CommRingCat) (f : Spec C ⟶ U.left), Etale f ∧ p ∈ Set.range f by
    obtain ⟨C, f, hf, hp⟩ := h
    let i : Sp C ⟶ U.left := f
    have : Etale i := hf
    let := (Sp.pre ((i ≫ U.hom))).toAlgebra
    have w : (i ≫ U.hom) = Sp.map (algebraMap R C) := (Sp.map_pre _).symm
    have : Algebra.Etale R C := etale_iff.mp (w ▸ inferInstanceAs (Etale ((i ≫ U.hom))))
    exact ⟨C, _, _, this, ⟨i, w⟩, hp⟩
  obtain ⟨i, hi⟩ := U.left.affineCover.exists_eq p
  have : Etale (U.left.affineCover.f i) := by infer_instance
  exact ⟨_, U.left.affineCover.f i, this, hi⟩
theorem IsLocal.affine_frame (ha : a.IsLocal)
    (e : ∀ x, Nonempty (J ≃ M x)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S), Nonempty (a.AffFrame S J) := by
  have h (p : Sp R) :
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.Etale R C),
        p ∈ Set.range (affine R C).hom ∧ Nonempty (a.AffFrame C J) := by
    obtain ⟨x, rfl⟩ := center_surjective p
    obtain ⟨U, u, f, -⟩ := ha.frame x
    obtain ⟨C, _, _, _, g, y, hy⟩ := affine_refinement U u.up.center
    exact ⟨C, _, _, inferInstance, ⟨y, by rw [← g.w, Scheme.Hom.comp_apply, hy,
      Lift.apply_center_up]⟩, ⟨((f.res g).relabel (e x).some).affine⟩⟩
  choose C _ _ _ hp f using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun p => Set.range (affine R (C p)).hom)
    (fun p _ => (affine R (C p)).hom.isOpenMap.isOpen_range.mem_nhds (hp p))
  refine ⟨∀ i : t, C i, inferInstance, inferInstance, inferInstance, ?_,
    ⟨.pi (fun i => (f i).some)⟩⟩
  apply Module.FaithfullyFlat.of_comap_surjective
  change Function.Surjective (affine R (∀ i : t, C i)).hom
  intro p
  obtain ⟨i, hi, y, hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  let g := affineMap (Pi.evalAlgHom R (fun i : t => C i) ⟨i, hi⟩)
  exact ⟨g.left y, by rw [← Scheme.Hom.comp_apply, g.w]; exact hy⟩
theorem Lisse.affine_frame (ha : a.Lisse) [ConnectedSpace (PrimeSpectrum R)] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : Module.FaithfullyFlat R S) (n : ℕ), Nonempty (a.AffFrame S (Fin n)) := by
  have : ConnectedSpace (Sp R) := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨p⟩ := (inferInstance : Nonempty (Sp R))
  let x := ofPoint p
  have := ha.finite x
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (M x)
  obtain ⟨S, _, _, _, _, h⟩ := ha.isLocal.affine_frame (fun y =>
    (Site.FPath.nonempty (preconnected _) x y).map fun g => e.symm.trans (g.tr ha))
  exact ⟨S, _, _, _, inferInstance, n, h⟩
variable [Module.FaithfullyFlat R S]
theorem AffFrame.lisse [Finite J] (f : a.AffFrame S J) : a.Lisse where
  isLocal := .of_frames (fun x => ⟨_, x.liftSol.symm (hasSol x).some, _, ⟨f.frame⟩⟩)
  finite x := Finite.of_equiv J (f x (hasSol x).some)
theorem AffFrame.compare {N : (EtSite (Sp R)).pt → Type*} {b : Sheets N}
    (f : a.AffFrame S J) (g : b.AffFrame S J)
    (h : ∀ x u v i j, f x u i = f x v j → g x u i = g x v j) :
    ∃ m : ∀ x, M x ≃ N x, a.Map b (fun x => m x) := by
  let u (x : (Sp R).GeomPt) : Sol x.rv S := (hasSol x).some
  refine ⟨fun x => (f x (u x)).symm.trans (g x (u x)), map_of_enough_germs fun x w => ?_⟩
  obtain ⟨i, rfl⟩ := (f x (u x)).surjective w
  exact ⟨_, x.liftSol.symm (u x), _, by simp, f.good i,
    Good.congr (g.good i) fun y _ => h _ _ _ _ _ (Equiv.apply_symm_apply _ _).symm⟩
end Sheets
namespace EtSite
public def sol (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    Sheets (S := EtSite (Sp R)) (fun x => Sol x.rv A) :=
  ((EtSite (Sp R)).chart (affine R A)).reindex (fun x => x.liftSol)
variable [Algebra R A] [Algebra.Etale R A] [Algebra R S] [Algebra.Etale R S]
theorem affGood_sol : (sol R A).AffGood (fun _ u => u) :=
  (Sheets.map_reindex ..).good
theorem map_sol_iff {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
    {f : ∀ x : (Sp R).GeomPt, Sol x.rv A → M x} :
    (sol R A).Map a f ↔ a.AffGood f := by
  refine ⟨fun h => h affGood_sol, fun h => ?_⟩
  exact Sheets.map_of_enough_germs fun x u => ⟨_, x.liftSol.symm u, _, by simp, affGood_sol, h⟩
theorem map_sol_comp (f : A →ₐ[R] S) :
    (sol R S).Map (sol R A) (fun _ u => u.comp f) :=
  map_sol_iff.mpr (affGood_sol.res f)
end EtSite
namespace EtSite
variable [Algebra R A] [Algebra R S]
variable {K : Type*} [CommRing K] {σ τ : R →+* K}
public def solCast (h : σ = τ) : Sol σ A ≃ Sol τ A where
  toFun x := x.ofEq h
  invFun x := x.ofEq h.symm
  left_inv _ := rfl
  right_inv _ := rfl
public def solEquiv (e : A ≃ₐ[R] S) : Sol σ S ≃ Sol σ A where
  toFun x := x.comp e.toAlgHom
  invFun x := x.comp e.symm.toAlgHom
  left_inv _ := Sol.ext (by simp)
  right_inv _ := Sol.ext (by simp)
public def solPi [IsDomain K] : I ≃ Sol σ (I → R) :=
  Equiv.trans (β := Σ _i : I, Sol σ R)
    { toFun i := ⟨i, σ, fun _ => rfl⟩
      invFun := Sigma.fst
      left_inv _ := rfl
      right_inv := by rintro ⟨i, u⟩; exact congrArg (Sigma.mk i) (Sol.ext fun r => (u.commutes r).symm) }
    Sol.ofPi
public def ofSplit [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) (u : Sol σ S) :
    I ≃ Sol σ A :=
  ((solPi (σ := u.toRingHom)).trans (solEquiv e)).trans
    (Sol.tensorEquiv.trans (solCast (RingHom.ext u.commutes)))
theorem ofSplit_apply [IsDomain K] (e : (S ⊗[R] A) ≃ₐ[S] (I → S))
    (u : Sol σ S) (i : I) (a) :
    ofSplit e u i a = u (e (1 ⊗ₜ a) i) := rfl
variable [Algebra.Etale R A] [Algebra.Etale R S]
public def splitFrame (e : (S ⊗[R] A) ≃ₐ[S] (I → S)) :
    (sol R A).AffFrame S I where
  equiv _ u := ofSplit e u
  good i :=
    affGood_sol.res <|
      (Pi.evalAlgHom R (fun _ => S) i).comp <|
        (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
theorem lisse_sol [Module.Finite R A] [ConnectedSpace (PrimeSpectrum R)] :
    (sol R A).Lisse := by
  have := Module.FinitePresentation.of_finite_of_finitePresentation R A
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have h : Module.rankAtStalk (R := R) A = (Module.rankAtStalk A p : ℕ) := by
    ext q; simp only [Pi.natCast_apply, Nat.cast_id]
    exact Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace q p
  obtain ⟨S, _, _, _, _, _, h⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale h
  obtain ⟨_, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun S (S ⊗[R] A)
  exact (splitFrame e).lisse
end EtSite
namespace EtSite
variable [Algebra R S]
theorem idem_ext {a b : S} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), u a = u b) : a = b :=
  rv_ext_idem ha hb fun y => h _ (_root_.OAI.NumberTheory.Transcendence.OverPoint.liftSol _ (y.taut _))
private theorem zero_cover {J : Type*} (e : J → S)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv S), ∃ i, u (e i) ≠ 0)
    (z : S) (hz : ∀ i, e i * z = 0) : z = 0 := by
  let K := LinearMap.ker (LinearMap.mulRight S z)
  have top : K = ⊤ := by
    by_contra hK
    obtain ⟨P, hp, le⟩ := Ideal.exists_le_maximal K hK
    obtain ⟨y, hy⟩ := ps_surjective ⟨P, inferInstance⟩
    have : ∃ i, y.rv (e i) ≠ 0 := h _ (liftSol _ (y.taut _))
    obtain ⟨i, hi⟩ := this
    rw [← y.ps_mem_basicOpen, hy, PrimeSpectrum.mem_basicOpen] at hi
    exact hi (le (hz i))
  have : (1 : S) ∈ K := top ▸ trivial
  simpa using (show 1 * z = 0 from this)
end EtSite
end OAI.NumberTheory.Transcendence
end
end
noncomputable section
namespace OAI.NumberTheory.Transcendence.Sheets
open AlgebraicGeometry TensorProduct EtSite
open scoped Classical
variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
namespace Descend
open Algebra.TensorProduct (includeLeft includeRight)
public structure Witness (τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x) where
  E : D ⊗[R] D
  idem : IsIdempotentElem E
  detect (x : (Sp R).GeomPt) (u : Sol x.rv (D ⊗[R] D)) :
    u E = if τ x (u.comp ((includeLeft : D →ₐ[R] D ⊗[R] D))) = τ x (u.comp ((includeRight : D →ₐ[R] D ⊗[R] D))) then 1 else 0
  O : Type
  [ring : CommRing O]
  [algebra : Algebra R O]
  p : D →ₐ[R] O
  q : D →ₐ[R] O
  related (x : (Sp R).GeomPt) (u : Sol x.rv O) : τ x (u.comp p) = τ x (u.comp q)
  comm (z : D) (hz : p z = q z) : E * ((includeLeft : D →ₐ[R] D ⊗[R] D)) z = E * ((includeRight : D →ₐ[R] D ⊗[R] D)) z
variable {τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x}
theorem witness [Algebra.Etale R D] (ha : a.IsLocal) (hτ : a.AffGood τ) :
    Nonempty (Witness τ) := by
  have : Algebra.Etale R (D ⊗[R] D) := .comp _ D _
  obtain ⟨E, he, detect⟩ := (hτ.res ((includeLeft : D →ₐ[R] D ⊗[R] D))).equalizer (hτ.res ((includeRight : D →ₐ[R] D ⊗[R] D))) ha
  let g := IsScalarTower.toAlgHom R (D ⊗[R] D) (Localization.Away E)
  refine ⟨⟨E, he, detect, Localization.Away E, g.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)), g.comp ((includeRight : D →ₐ[R] D ⊗[R] D)), ?_, ?_⟩⟩
  · intro x u
    have h : IsUnit (g E) := IsLocalization.Away.algebraMap_isUnit E
    have h' : (u.comp g) E ≠ 0 := (h.map u).ne_zero
    rw [detect] at h'
    exact of_not_not fun h => h' (if_neg h)
  · intro z hz
    change algebraMap _ (Localization.Away E) (((includeLeft : D →ₐ[R] D ⊗[R] D)) z) = algebraMap _ _ (((includeRight : D →ₐ[R] D ⊗[R] D)) z) at hz
    obtain ⟨n, h⟩ := IsLocalization.Away.exists_of_eq E hz
    rw [← he.pow_succ_eq n, pow_succ', mul_assoc, mul_assoc, h]
namespace Witness
public noncomputable instance _inst_f303_ring_3.{_su0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI.NumberTheory.Transcendence.Site.pt.{1} (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _su0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} (OAI.NumberTheory.Transcendence.OverPoint.rv x) D → M x} → (self : OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.{_su0} τ) → CommRing.{0} (OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.O.{_su0} self) := @_root_.OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.ring.{_su0}
public noncomputable instance _inst_f303_algebra_4.{_su0} : {R D : Type} → [inst : CommRing.{0} R] → [inst_1 : CommRing.{0} D] → [inst_2 : Algebra.{0, 0} R D] → {M : OAI.NumberTheory.Transcendence.Site.pt.{1} (OAI.NumberTheory.Transcendence.EtSite (AlgebraicGeometry.Sp.{0} R)) → Type _su0} → {τ : (x : (AlgebraicGeometry.Sp.{0} R).GeomPt) → OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} (OAI.NumberTheory.Transcendence.OverPoint.rv x) D → M x} → (self : OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.{_su0} τ) → Algebra.{0, 0} R (OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.O.{_su0} self) := @_root_.OAI.NumberTheory.Transcendence.Sheets.Descend.Witness.algebra.{_su0}
variable (W : Witness τ)
public abbrev B := W.p.equalizer W.q
public def diag (d : D →ₐ[R] S) : S ⊗[R] D :=
  Algebra.TensorProduct.map d (AlgHom.id R D) W.E
theorem idem_diag (d : D →ₐ[R] S) : IsIdempotentElem (W.diag d) := W.idem.map _
theorem diag_detect (d : D →ₐ[R] S) (x : (Sp R).GeomPt) (u : Sol x.rv (S ⊗[R] D)) :
    u (W.diag d) =
      if τ x ((u.comp includeLeft).comp d) = τ x (u.comp includeRight) then 1 else 0 := by
  let v := u.comp (Algebra.TensorProduct.map d (AlgHom.id R D))
  have h₁ : v.comp ((includeLeft : D →ₐ[R] D ⊗[R] D)) = (u.comp includeLeft).comp d := by apply Sol.ext; intro _; simp [v]
  have h₂ : v.comp ((includeRight : D →ₐ[R] D ⊗[R] D)) = u.comp includeRight := by apply Sol.ext; intro _; simp [v]
  change v W.E = _
  simpa only [h₁, h₂] using W.detect x v
public def inc : S ⊗[R] W.B →ₐ[R] S ⊗[R] D :=
  Algebra.TensorProduct.map (AlgHom.id R S) W.B.val
theorem inc_injective [Module.Flat R S] :
    Function.Injective (W.inc (S := S)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) W.B.val.toLinearMap
    Subtype.val_injective
theorem exists_inc_diag [Module.Flat R S] (d : D →ₐ[R] S) :
    ∃ z, W.inc z = W.diag d := by
  suffices h : Algebra.TensorProduct.map (AlgHom.id R S) W.p (W.diag d) =
      Algebra.TensorProduct.map (AlgHom.id R S) W.q (W.diag d) by
    obtain ⟨z, hz⟩ := (AlgHom.tensorEqualizerEquiv R S W.p W.q).surjective ⟨_, h⟩
    rw [AlgHom.tensorEqualizerEquiv_apply] at hz
    exact ⟨z, by have hh := congrArg Subtype.val hz; rwa [AlgHom.coe_tensorEqualizer] at hh⟩
  apply idem_ext (R := R) ((W.idem_diag d).map _) ((W.idem_diag d).map _)
  intro x u
  have H (f : D →ₐ[R] W.O) :
      u (Algebra.TensorProduct.map (AlgHom.id R S) f (W.diag d)) =
      if τ x ((u.comp includeLeft).comp d) = τ x ((u.comp includeRight).comp f)
      then 1 else 0 := by
    let v := u.comp (Algebra.TensorProduct.map (AlgHom.id R S) f)
    have h₁ : v.comp includeLeft = u.comp includeLeft := by apply Sol.ext; intro _; simp [v]
    have h₂ : v.comp includeRight = (u.comp includeRight).comp f := by apply Sol.ext; intro _; simp [v]
    rw [← h₁, ← h₂]
    exact W.diag_detect d x v
  rw [H, H, W.related]
public def eval (d : D →ₐ[R] S) : S ⊗[R] D →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) d fun _ _ => Commute.all ..
theorem diag_eval (d : D →ₐ[R] S) (z : S ⊗[R] W.B) :
    W.diag d * includeLeft (S := R) (eval d (W.inc z)) = W.diag d * W.inc z := by
  induction z with
  | zero => simp
  | add _ _ h k => simp only [map_add, mul_add, h, k]
  | tmul s b =>
    have h := congrArg (Algebra.TensorProduct.map d (AlgHom.id R D)) (W.comm b b.property)
    rw [map_mul, map_mul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, map_one] at h
    change W.diag d * (d b ⊗ₜ 1) = W.diag d * (1 ⊗ₜ (b : D)) at h
    have h' := congrArg (· * (s ⊗ₜ 1)) h
    simpa [eval, inc, mul_assoc, mul_comm (d b) s] using h'
variable {I : Type} [Finite I]
public def splitMap (d : I → D →ₐ[R] S) : S ⊗[R] W.B →ₐ[S] (I → S) :=
  AlgHom.pi (fun i => (eval (d i)).comp (Algebra.TensorProduct.map (AlgHom.id S S) W.B.val))
omit [Finite I] in
theorem splitMap_apply (d : I → D →ₐ[R] S) (z) (i) :
    W.splitMap d z i = eval (d i) (W.inc z) := rfl
variable (d : I → D →ₐ[R] S)
  (hd : ∀ x (u : Sol x.rv S), Function.Bijective (fun i => τ x (u.comp (d i))))
include hd
omit [Finite I] in
theorem splitMap_injective [Module.Flat R S] : Function.Injective (W.splitMap d) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  apply W.inc_injective
  rw [map_zero]
  refine zero_cover (R := R) (fun i => W.diag (d i)) ?_ _ ?_
  · intro x u
    obtain ⟨i, hi⟩ := (hd x (u.comp includeLeft)).surjective (τ x (u.comp includeRight))
    exact ⟨i, by rw [diag_detect, if_pos hi]; exact one_ne_zero⟩
  · intro i
    rw [← W.diag_eval, ← splitMap_apply, h]
    simp
omit [Finite I] in
theorem eval_diag (i j : I) : eval (d j) (W.diag (d i)) = if i = j then 1 else 0 := by
  apply idem_ext (R := R) ((W.idem_diag _).map _) (by split; exact .one; exact .zero)
  intro x u
  let v := u.comp ((eval (d j)).restrictScalars R)
  change v (W.diag _) = _
  have h₁ : v.comp includeLeft = u := by apply Sol.ext; intro _; simp [v, eval]
  have h₂ : v.comp includeRight = u.comp (d j) := by apply Sol.ext; intro _; simp [v, eval]
  rw [diag_detect, h₁, h₂]
  have eq : τ x (u.comp (d i)) = τ x (u.comp (d j)) ↔ i = j :=
    (hd x u).injective.eq_iff
  simp only [eq, apply_ite u, map_one, map_zero]
theorem splitMap_surjective [Module.Flat R S] : Function.Surjective (W.splitMap d) := by
  cases nonempty_fintype I
  choose z h using fun i => W.exists_inc_diag (d i)
  intro t
  refine ⟨∑ i, t i • z i, funext fun j => ?_⟩
  simp only [map_sum, map_smul]
  simp [splitMap_apply, h, W.eval_diag d hd]
omit hd
theorem _root_.OAI.NumberTheory.Transcendence.Sol.exists_tensor_pair {K : Type*} [CommRing K] {σ : R →+* K} (u : Sol σ S) (v : Sol σ D) :
    ∃ z : Sol σ (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v := by
  let := σ.toAlgebra
  change Sol (algebraMap R K) _ at u v
  let w := Algebra.TensorProduct.lift (Sol.equivAlgHom u) (Sol.equivAlgHom v)
    (fun _ _ => Commute.all ..)
  change ∃ z : Sol (algebraMap R K) (S ⊗[R] D), z.comp includeLeft = u ∧ z.comp includeRight = v
  exact ⟨Sol.equivAlgHom.symm w, by apply Sol.ext; intro _; simp [w], by apply Sol.ext; intro _; simp [w]⟩
theorem desc {x : (Sp R).GeomPt} {u v : Sol x.rv D} (h : τ x u = τ x v) (b : W.B) :
    u b = v b := by
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair u v
  have he : z W.E = 1 := by rw [W.detect, if_pos h]
  have := congrArg z (W.comm b b.property)
  rw [map_mul, map_mul, he, one_mul, one_mul] at this
  exact this
end Witness
variable [Algebra.Etale R S] [Module.FaithfullyFlat R S] [Algebra.Etale R D]
theorem represent {I : Type} [Finite I] (f : a.AffFrame S I)
    (hτ : a.AffGood τ) (d : I → D →ₐ[R] S)
    (hd : ∀ x u i, τ x (u.comp (d i)) = f x u i) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨W⟩ := witness f.lisse.isLocal hτ
  have h (x) (u : Sol x.rv S) : Function.Bijective (fun i => τ x (u.comp (d i))) := by
    simp_rw [hd]; exact (f x u).bijective
  let e := AlgEquiv.ofBijective (W.splitMap d) ⟨W.splitMap_injective d h,
    W.splitMap_surjective d h⟩
  have : Algebra.IsFiniteSplit S (S ⊗[R] W.B) := .of_algEquiv e.symm
  have : Module.Finite R W.B := .of_finite_tensorProduct_of_faithfullyFlat S
  have : Algebra.Etale R W.B := .of_etale_tensorProduct_of_faithfullyFlat S
  have eval (x) (u) (i) (b : W.B) : splitFrame e x u i b = u (d i b) := by
    change u (W.splitMap d (1 ⊗ₜ b) i) = _
    simp [W.splitMap_apply, Witness.inc, Witness.eval]
  refine ⟨W.B, _, _, _, inferInstance, f.compare (splitFrame e) ?_⟩
  intro x u v i j eq
  apply Sol.ext; intro b
  rw [eval, eval]
  rw [← hd, ← hd] at eq
  exact W.desc eq b
end Descend
theorem Lisse.represent [ConnectedSpace (PrimeSpectrum R)] (ha : a.Lisse) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (_ : Algebra.Etale R B)
      (_ : Module.Finite R B) (m : ∀ x, M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x) := by
  obtain ⟨S, _, _, _, _, n, ⟨f⟩⟩ := ha.affine_frame
  obtain ⟨τ, hτ, e⟩ := AffGood.glue (D := fun _ => S) _ f.good
  exact Descend.represent f hτ (Pi.evalAlgHom R _) (fun x u i => e i x u)
end OAI.NumberTheory.Transcendence.Sheets
end
end

-- Deep.Et.LocFlat
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAI.NumberTheory.Transcendence.OverPoint
variable {X Y : Scheme.{0}} (x : X.GeomPt)
public instance {i j : x.Idx} (h : i ≤ j) : Etale (x.basis.trans h) := by
  have : Etale ((x.basis.trans h ≫ x.basis.map i)) := by
    rw [x.basis.trans_map]
    infer_instance
  exact Etale.of_comp _ (x.basis.map i)
lemma flat_stageMap {i j : x.Idx} (h : i ≤ j) : (x.stageMap i j h).Flat := by
  have : Flat (Sp.map (x.stageMap i j h)) := by
    rw [spMap_stageMap]
    infer_instance
  exact Flat.SpecMap_iff.mp this
private lemma spread_rel (i : x.Idx) {ι : Type} [Fintype ι]
    (f : ι → x.basis.ring i) (v : ι → x.O)
    (h : ∑ n, x.ofStage i (f n) * v n = 0) :
    ∃ k, ∃ e : i ≤ k, ∃ w : ι → x.basis.ring k,
      (∀ n, x.ofStage k (w n) = v n) ∧
      ∑ n, x.stageMap i k e (f n) * w n = 0 := by
  choose l a ha using fun n => x.exists_ofStage (v n)
  obtain ⟨j, hj⟩ := ((Set.finite_range l).insert i).bddAbove
  have e : i ≤ j := hj (Set.mem_insert _ _)
  have e' (n) : l n ≤ j := hj (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  let b (n) := x.stageMap _ _ (e' n) (a n)
  have hv (n) : x.ofStage j (b n) = v n := by simpa [b] using ha n
  have h' : x.ofStage j (∑ n, x.stageMap _ _ e (f n) * b n) = x.ofStage j 0 := by
    simpa [hv]
  obtain ⟨k, d, hk⟩ := x.ofStage_eq h'
  refine ⟨k, e.trans d, fun n => x.stageMap _ _ d (b n), by simp [hv], ?_⟩
  rw [← x.stageMap_comp]
  simpa using hk
lemma flat_ofStage (i : x.Idx) : (x.ofStage i).Flat := by
  let := (x.ofStage i).toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f v h
  obtain ⟨k, e, w, hv, hw⟩ := x.spread_rel i f v h
  let := (x.stageMap _ _ e).toAlgebra
  obtain ⟨m, a, u, h₁, h₂⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation
      (R := x.basis.ring i) (M := x.basis.ring k)).mp
      (x.flat_stageMap e) (f := f) (x := w) hw
  refine ⟨m, a, fun j => x.ofStage k (u j), fun n => ?_, h₂⟩
  rw [← hv n, h₁, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x.ofStage k (x.stageMap i k e _ * _) = x.ofStage i (a n j) * _
  rw [map_mul, ofStage_stageMap]
public instance (i : x.Idx) : Flat (x.proj i) := Flat.SpecMap_iff.mpr (x.flat_ofStage i)
public instance : Flat x.locMap := by
  rw [← x.proj_map Classical.ofNonempty]
  infer_instance
lemma isPullback_ofOs :
    IsPullback (𝟙 _) (Sp.map x.ofOs) x.locMap (X.ptOs x.center).hom := by
  have w : (Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  exact IsPullback.mk' (by simp [w]) (fun _ _ _ h _ => by simpa using h)
    (fun _ a b e => ⟨a, Category.comp_id _, (cancel_mono (X.ptOs x.center).hom).mp
      (by rw [Category.assoc, w, e])⟩)
lemma faithfullyFlat_ofOs : x.ofOs.FaithfullyFlat := by
  have h : Flat (Sp.map x.ofOs) :=
    MorphismProperty.of_isPullback x.isPullback_ofOs inferInstance
  let := x.ofOs.toAlgebra
  have : Module.Flat (X.Os x.center) x.O := Flat.SpecMap_iff.mp h
  have : IsLocalHom (algebraMap (X.Os x.center) x.O) :=
    inferInstanceAs (IsLocalHom x.ofOs)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
lemma ofOs_injective : Function.Injective x.ofOs := x.faithfullyFlat_ofOs.injective
lemma germ_eq_iff (s t : Γ(X, ⊤)) :
    x.germ s = x.germ t ↔ X.germOs ⊤ x.center trivial s = X.germOs ⊤ x.center trivial t := by
  rw [← x.ofOs_injective.eq_iff, x.ofOs_germOs_top, x.ofOs_germOs_top]
lemma ext_germ {s t : Γ(X, ⊤)} (h : ∀ x : X.GeomPt, x.germ s = x.germ t) : s = t := by
  apply X.germOs_ext
  intro y _
  obtain ⟨x, rfl⟩ := center_surjective y
  exact (x.germ_eq_iff ..).mp (h x)
lemma fpqc_ofOs : Flat (Sp.map x.ofOs) ∧ Surjective (Sp.map x.ofOs) :=
  (flat_and_surjective_SpecMap_iff _).mpr x.faithfullyFlat_ofOs
lemma ext_locMap {f g : X ⟶ Y}
    (h : ∀ x : X.GeomPt, (x.locMap ≫ f) = (x.locMap ≫ g)) : f = g := by
  apply Scheme.Hom.ext_ptOs
  intro y
  obtain ⟨x, rfl⟩ := center_surjective y
  obtain ⟨_, _⟩ := x.fpqc_ofOs
  have := Flat.epi_of_flat_of_surjective (Sp.map x.ofOs)
  apply Scheme.pt.ext
  have e : (Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  rw [← cancel_epi (Sp.map x.ofOs), Scheme.pt.hom_pt, Scheme.pt.hom_pt,
    ← Category.assoc, ← Category.assoc, e]
  exact h x
lemma range_locMap :
    Set.range x.locMap = {a | a ⤳ x.center} := by
  have w : (Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  have := x.fpqc_ofOs.2
  rw [← w]
  change Set.range ((X.ptOs x.center).hom ∘ Sp.map x.ofOs) = _
  rw [Set.range_comp, (Sp.map x.ofOs).surjective.range_eq, Set.image_univ]
  exact Scheme.range_fromSpecStalk
section
variable (f : Y ⟶ X) [StrictUniqueLift f]
lemma exists_lift_strict (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := x.hom) y default h
  obtain ⟨p, rfl⟩ := center_surjective p
  let a := (p.hom ≫ pullback.fst f x.hom)
  let b := (p.hom ≫ pullback.snd f x.hom)
  obtain ⟨l, w, e⟩ := StrictUniqueLift.exists_lift f b (isStrictCenter_field _)
    x.hom a (by simp [a, b, pullback.condition])
  refine ⟨⟨l, w⟩, ?_⟩
  change l default = _
  rw [Subsingleton.elim (default : Sp x.Ω) (b default), ← Scheme.Hom.comp_apply, e]
  exact hp
lemma nonempty_lift_strict : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f :=
  ⟨fun ⟨t⟩ => ⟨_, t.apply_center_up⟩, fun ⟨y, hy⟩ =>
    ⟨(x.exists_lift_strict f y hy).choose⟩⟩
end
lemma nonempty_lift_locMap (y : X.GeomPt) :
    Nonempty (y.Lift x.locMap) ↔ y.center ⤳ x.center := by
  rw [nonempty_lift_strict, range_locMap]
  rfl
end OAI.NumberTheory.Transcendence.OverPoint
end
end
end

-- Curves.Integrals.Comparison
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open KaehlerDifferential Analytic Matrix Module Series
section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}
public structure IsFormBasis (ω : α → Ω[A⁄k]) : Prop where
  independent : LinearIndependent k (fun i => classOf k A (ω i))
  span : Submodule.span k (Set.range (fun i => classOf k A (ω i))) = ⊤
namespace IsFormBasis
variable {ω : α → Ω[A⁄k]}
public def basis (h : IsFormBasis ω) : Basis α k (HdR k A) :=
  Basis.mk h.independent (ge_of_eq h.span)
@[simp] theorem basis_apply (h : IsFormBasis ω) (i) : h.basis i = classOf k A (ω i) := by
  simp [basis]
theorem of_basis (b : Basis α k (HdR k A)) (h : ∀ i, b i = classOf k A (ω i)) : IsFormBasis ω :=
  ⟨by simpa only [funext h] using b.linearIndependent,
    by simpa only [funext h] using b.span_eq⟩
theorem exists_of_basis (b : Basis α k (HdR k A)) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  choose ω h using fun i => classOf_surjective k A (b i)
  exact ⟨ω, of_basis b (fun i => (h i).symm)⟩
theorem baseChange {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (h : IsFormBasis ω) (f : A →ₐ[k] B) (hf : IsBaseChange K (HdR.mapTo K f)) :
    IsFormBasis (fun i => omegaMapTo K f (ω i)) :=
  of_basis ((h.basis.baseChange K).map hf.equiv) (by intro; simp; rfl)
theorem tensor (K : Type) [Field K] [Algebra k K] (h : IsFormBasis ω) :
    IsFormBasis (fun i => omegaMapTo K (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k K A) (ω i)) :=
  h.baseChange _ (HdR.isBaseChange_tensor ..)
theorem pathBasis [Perfect] [FreeCurve] [SmoothCurve k A] (h : IsFormBasis ω)
    (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    Nonempty (PathBasis (Sol ι A) α) :=
  PathBasis.nonempty_of_basis ι h.basis
end IsFormBasis
namespace PathBasis
theorem pathConnected {C : Type*} [TopologicalSpace C] [Nonempty C] (b : PathBasis C α) :
    PathConnectedSpace C :=
  ⟨inferInstance, b.joined⟩
theorem connectedOfPt {C : Type*} [TopologicalSpace C] (b : PathBasis C α)
    (x : C) : ConnectedSpace C := by
  have : Nonempty C := ⟨x⟩
  have := b.pathConnected
  infer_instance
theorem exists_isFormBasis [Perfect] [SmoothCurve k A] {ι : k →+* ℂ}
    [Finite α] [Nonempty (Sol ι A)] (b : PathBasis (Sol ι A) α) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  have := b.pathConnected
  let c := Free.chooseBasis k (HdR k A)
  obtain ⟨e⟩ := b.indices_equiv c
  exact IsFormBasis.exists_of_basis (c.reindex e.symm)
end PathBasis
end
section
variable {C α β : Type*} [TopologicalSpace C] [Plots C] {x y : C}
public def holonomySeries [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C) :
    PathSeries C ℂ α n where
  app := holonomy (.fin n) ω
  aug_app := aug_holonomy _ _
  app_trans := holonomy_trans _ _
@[simp] theorem holonomySeries_app [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C)
    (γ : πpath x y) :
    (holonomySeries n ω).app γ = holonomy (.fin n) ω γ := rfl
namespace PathBasis
variable [IsAnalyticCurve C] [Finite β] (b : PathBasis C β) (n : ℕ)
public abbrev comparison (ω : α → OneForm C) (x y : C) :
    TWords ℂ β n →ₗ[ℂ] TWords ℂ α n :=
  b.lift (holonomySeries n ω) x y
variable (ω : α → OneForm C)
@[simp] theorem comparison_betti (γ : πpath x y) :
    b.comparison n ω x y (b.betti ℂ n γ) = holonomy (.fin n) ω γ :=
  b.lift_betti _ _
@[simp] theorem trunc_comparison {m : ℕ} (h : Bound.fin m ≤ .fin n) (x y : C) (v) :
    trunc h (b.comparison n ω x y v) = b.comparison m ω x y (trunc h v) :=
  b.trunc_lift _ _ _ _ _ (fun _ => trunc_holonomy ..) _
end PathBasis
end
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {α β : Type*} {x y : Sol ι A}
public abbrev regularHolonomy (ω : α → Ω[A⁄k]) (b : Bound) (γ : πpath x y) :
    Series ℂ α b :=
  holonomy b (oneForm ι ∘ ω) γ
theorem regularHolonomy_apply {b : Bound} (ω : α → Ω[A⁄k]) (γ : πpath x y)
    {l} (hl : b.Allows l.length) :
    regularHolonomy ω b γ l = regularWord γ (l.map ω) := by
  rw [regularWord, List.map_map, regularHolonomy, holonomy_apply _ _ hl]
theorem regularHolonomy_coeff (ω : α → Ω[A⁄k]) (n : ℕ)
    (γ : πpath x y) (w : Word α n) :
    (regularHolonomy ω (.fin n) γ).coeff w = regularWord γ (w.val.map ω) := by
  rw [Series.coeff_eq, regularHolonomy_apply _ _ w.2]
namespace PathBasis
public def firstPeriod (b : PathBasis (Sol ι A) β) (ω : α → Ω[A⁄k])
    (x : Sol ι A) : Matrix α β ℂ :=
  Matrix.of (fun i j => regularWord (b.gen x j) [ω i])
section
variable (b : PathBasis (Sol ι A) β) [IsAnalyticCurve (Sol ι A)]
theorem firstMatrix_eq (ω : α → Ω[A⁄k]) (n : ℕ) (hn : 1 ≤ n) (x : Sol ι A) :
    b.firstMatrix (holonomySeries n (oneForm ι ∘ ω)) x = b.firstPeriod ω x := by
  ext
  exact regularHolonomy_apply _ _ (l := [_]) hn
theorem firstPeriod_change_point (ω : α → Ω[A⁄k]) (x y : Sol ι A) :
    b.firstPeriod ω x = b.firstPeriod ω y := by
  simp_rw [← firstMatrix_eq _ _ 1 le_rfl]
  exact b.firstMatrix_change_point ..
end
section
variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) β) {ω : α → Ω[A⁄k]}
theorem bijective_firstPeriod [Fintype β] [Finite α]
    (h : IsFormBasis ω) (x : Sol ι A) :
    Function.Bijective (b.firstPeriod ω x).mulVec := by
  classical
  let := ι.toAlgebra
  let := Fintype.ofFinite α
  have := b.connectedOfPt x
  obtain ⟨e, he⟩ := Perfect.equiv_exists x
  let a := (h.basis.baseChange ℂ).map (e.trans (b.equivLoopChar x))
  let d := Pi.basisFun ℂ β
  have : b.firstPeriod ω x = (d.toMatrix a)ᵀ := by
    ext i j
    rw [transpose_apply, Basis.toMatrix_apply]
    simp only [d, Pi.basisFun_repr, a, Basis.map_apply, Basis.baseChange_apply,
      IsFormBasis.basis_apply, LinearEquiv.trans_apply, equivLoopChar_apply, he]
    rfl
  rw [this]
  refine Function.bijective_iff_has_inverse.mpr ⟨(a.toMatrix d)ᵀ.mulVec, ?_, ?_⟩ <;>
    intro <;> rw [mulVec_mulVec, ← transpose_mul, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self,
      transpose_one, one_mulVec]
theorem bijective_comparison [IsAnalyticCurve (Sol ι A)] [Finite β] [Finite α]
    (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    Function.Bijective (b.comparison n (oneForm ι ∘ ω) x y) := by
  let := Fintype.ofFinite β
  refine b.bijective_lift _ _ _ (fun hn => ?_)
  rw [firstMatrix_eq _ _ _ hn]
  exact b.bijective_firstPeriod h x
end
variable [Finite α] [DecidableEq α]
open Classical in
public def compGL (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) : GL (Word α n) ℂ :=
  if h : ∃ P : GL (Word α n) ℂ, ∀ γ : πpath x y,
      P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff then
    h.choose
  else 1
theorem compGL_of_spec (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) (P : GL (Word α n) ℂ)
    (h : ∀ γ : πpath x y, P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff) :
    b.compGL ω n x y = P := by
  unfold compGL
  split
  next he => exact Units.ext (b.matrix_ext x y (fun γ => (he.choose_spec γ).trans (h γ).symm))
  next he => exact (he ⟨P, h⟩).elim
variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]}
theorem compGL_val [IsAnalyticCurve (Sol ι A)] (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    (b.compGL ω n x y).val = Series.toMatrix (b.comparison n (oneForm ι ∘ ω) x y) := by
  obtain ⟨P, hP⟩ := (Series.isUnit_toMatrix _).mpr (b.bijective_comparison h n x y)
  rw [b.compGL_of_spec _ _ _ _ P, hP]
  intro γ
  rw [hP, Series.toMatrix_mulVec, comparison_betti]
noncomputable local instance _linst_bbce_analyticCurve_1 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
variable [CurveTopo]
theorem compGL_betti (h : IsFormBasis ω) (n : ℕ) (γ : πpath x y) :
    (b.compGL ω n x y).val *ᵥ (b.betti ℂ n γ).coeff =
      (regularHolonomy ω (.fin n) γ).coeff := by
  rw [b.compGL_val h, Series.toMatrix_mulVec, comparison_betti]
theorem compGL_transport (b' : PathBasis (Sol ι A) α) (h : IsFormBasis ω)
    (n : ℕ) (a : Sol ι A) (γ : πpath x y) :
    (b'.compGL ω n a y).val * (b.transportGL ℂ n b' a γ).val =
      leftMatrix (regularHolonomy ω (.fin n) γ) * (b.compGL ω n a x).val := by
  rw [b'.compGL_val h, b.compGL_val h]
  exact b.toMatrix_lift_mul_transportGL ..
theorem compGL_triangular (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (hlt : v.val.length < w.val.length) :
    b.compGL ω n x y v w = 0 := by
  rw [b.compGL_val h]
  exact b.toMatrix_lift_triangular _ _ _ _ _ hlt
theorem compGL_leading (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (he : v.val.length = w.val.length) :
    b.compGL ω n x y v w = (List.zipWith (b.firstPeriod ω x) v.val w.val).prod := by
  rw [b.compGL_val h, comparison, b.toMatrix_lift_leading _ _ _ _ _ he]
  cases n with
  | zero =>
    have : v.val = [] := by
      have : v.val.length ≤ 0 := v.2
      simpa
    rw [this]
    rfl
  | succ n => rw [firstMatrix_eq _ _ _ (by omega)]
theorem compGL_row_mem (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) (v : Word α n)
    {S : Type*} [SetLike S ℂ] [AddSubgroupClass S ℂ] (M : S) :
    (∀ w, b.compGL ω n x y v w ∈ M) ↔
      ∀ γ : πpath x y, regularWord γ (v.val.map ω) ∈ M := by
  let L : TWords ℂ α n →ₗ[ℤ] ℂ :=
    { toFun := fun f => f v, map_add' := by simp, map_smul' := fun _ _ => Series.smul_apply .. }
  let V : Submodule ℤ ℂ :=
    { carrier := (M : Set ℂ)
      zero_mem' := zero_mem M
      add_mem' := fun h g => add_mem h g
      smul_mem' := fun _ _ h => zsmul_mem h _ }
  rw [b.compGL_val h]
  simp_rw [Series.toMatrix_apply, ← regularHolonomy_apply ω _ v.2, regularHolonomy,
    ← b.comparison_betti]
  let F := L.comp ((b.comparison n (oneForm ι ∘ ω) x y).restrictScalars ℤ)
  simpa only [Submodule.span_le, Set.range_subset_iff] using!
    (iff_of_eq (congrArg (· ≤ V) (b.span_apply x y F).symm))
theorem compGL_period [IteratedComparison] (h : IsFormBasis ω) (n : ℕ)
    (hx : ∀ a, x a ∈ qbar) (hy : ∀ a, y a ∈ qbar) (v w) :
    b.compGL ω n x y v w ∈ periodField :=
  (b.compGL_row_mem h n x y v periodField).mpr
    (fun γ => regularWord.mem_periodField γ _ hx hy) w
end PathBasis
namespace PathBasis
noncomputable local instance _linst_bbce_analyticCurve_2 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
section
variable [SmoothCurve k A] {B : Type} [CommRing B] [Algebra k B] [SmoothCurve k B]
  [Finite α] [Finite β] [DecidableEq α] [DecidableEq β] [CurveTopo] [Perfect]
  (b : PathBasis (Sol ι A) α) (c : PathBasis (Sol ι B) β)
theorem compGL_push {ω : α → Ω[A⁄k]} {η : β → Ω[B⁄k]}
    (hω : IsFormBasis ω) (hη : IsFormBasis η) (n : ℕ)
    (f : B →ₐ[k] A) (g : C(Sol ι A, Sol ι B)) (hg : ∀ p a, g p a = p (f a))
    (hx : ∀ a, x a ∈ Set.range ι) (hy : ∀ a, y a ∈ Set.range ι) :
    ∃ D : Matrix (Word β n) (Word α n) k,
      D.map ι * (b.compGL ω n x y).val =
        (c.compGL η n (g x) (g y)).val * Series.toMatrix (b.push ℂ n c g x y) := by
  choose D hD using (fun v : Word β n =>
    iteratedIntegral_reduction hx hy hω.span n ((v.val.map η).map (omegaMapTo k f))
      (by simp))
  refine ⟨Matrix.of D, b.matrix_ext x y (fun γ => ?_)⟩
  rw [← mulVec_mulVec, b.compGL_betti hω, ← mulVec_mulVec,
    Series.toMatrix_mulVec, push_betti, c.compGL_betti hη]
  funext v
  rw [regularHolonomy_coeff, regularWord.mapTo _ f g hg, regularWord, hD]
  simp only [mulVec, dotProduct, Series.coeff_eq]
  rfl
end
section
open Path.Homotopic.Quotient
variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  (b : PathBasis D α) (e : C ≃ₜ D)
public def viaHomeo (x y : C) : πpath x y ≃ πpath (e x) (e y) where
  toFun γ := γ.map (e : C(C, D))
  invFun γ := (γ.map (e.symm : C(D, C))).cast (by simp) (by simp)
  left_inv γ := cast_map_map_symm e.symm γ
  right_inv := by
    rintro ⟨γ⟩
    exact congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext <| funext fun t =>
      e.apply_symm_apply (γ t))
public def comapHomeo : PathBasis C α where
  equiv := (viaHomeo e _ _).trans b.equiv
  equiv_trans p q := by
    change b.equiv ((p.trans q).map e) = b.equiv (q.map e) * b.equiv (p.map e)
    simp
variable {x y : C}
theorem comapHomeo_equiv (γ : πpath x y) :
    (b.comapHomeo e).equiv γ = b.equiv (γ.map e) := rfl
theorem map_comapHomeo_gen (x : C) (i) :
    ((b.comapHomeo e).gen x i).map (e : C(C, D)) = b.gen (e x) i := by
  apply b.equiv.injective
  rw [← comapHomeo_equiv, equiv_gen]
  exact (b.equiv_gen _ _).symm
variable (R : Type*) [CommRing R]
theorem comapHomeo_betti (n : ℕ) (γ : πpath x y) :
    (b.comapHomeo e).betti R n γ = b.betti R n (γ.map e) := rfl
theorem comapHomeo_push [Finite α] (n : ℕ) (x y : C) :
    (b.comapHomeo e).push R n b e x y = LinearMap.id :=
  (b.comapHomeo e).betti_ext x y (fun _ => push_betti ..)
end
theorem compGL_comapHomeo
    {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [SmoothCurve k A] [SmoothCurve K B] {σ : K →+* ℂ}
    [Finite α] [DecidableEq α] [CurveTopo] [Perfect]
    (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]} (h : IsFormBasis ω)
    (f : A →ₐ[k] B) (e : Sol σ B ≃ₜ Sol ι A)
    (he : ∀ p a, e p a = p (f a)) (n : ℕ) (x y : Sol σ B) :
    (b.comapHomeo e).compGL (fun i => omegaMapTo K f (ω i)) n x y =
      b.compGL ω n (e x) (e y) := by
  refine compGL_of_spec _ _ _ _ _ _ (fun γ => ?_)
  refine (b.compGL_betti h n (γ.map e)).trans ?_
  funext v
  rw [regularHolonomy_coeff, regularHolonomy_coeff,
    regularWord.mapTo _ f _ he, List.map_map]
  rfl
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- Deep.Et.EtO
section
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAI.NumberTheory.Transcendence
open OverPoint
variable {X Y Z : Scheme.{0}}
namespace EtSite
variable {U V W : X.EtChart} {ι : Type*}
lemma effectiveEpiFamily {Z : ι → Scheme.{0}} (f : ∀ i, Z i ⟶ X) [∀ i, Etale (f i)]
    (h : ∀ x, ∃ i, x ∈ Set.range (f i)) : EffectiveEpiFamily Z f := by
  have hs : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)
lemma cover_iff {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U) :
    (∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ i, ∃ s : x.Lift (V i).hom, s.res (f i) = t) ↔
      ∀ u, ∃ i, u ∈ Set.range (f i).left := by
  constructor
  · intro h u
    obtain ⟨y, rfl⟩ := center_surjective u
    obtain ⟨i, s, e⟩ := h _ (y.taut U.hom)
    exact ⟨i, s.up.center, congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i, hi⟩ := h t.up.center
    obtain ⟨s⟩ := (nonempty_lift_iff ..).mpr hi
    exact ⟨i, ⟨s.hom, by rw [← (f i).w, s.fac_assoc]; exact t.fac⟩, Lift.ext s.fac⟩
lemma glue_hom {V : ι → X.EtChart} (f : ∀ i, V i ⟶ U)
    (h : ∀ u, ∃ i, u ∈ Set.range (f i).left)
    (g : ∀ i, (V i).left ⟶ Y)
    (hg : ∀ i j (W : X.EtChart) (a : W ⟶ V i) (b : W ⟶ V j), (a ≫ f i) = (b ≫ f j) →
      (a.left ≫ g i) = (b.left ≫ g j)) :
    ∃ l : U.left ⟶ Y, ∀ i, ((f i).left ≫ l) = g i := by
  have := effectiveEpiFamily _ h
  refine ⟨_, EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p := pullback.fst (f i).left (f j).left
  let q := pullback.snd (f i).left (f j).left
  have w : (p ≫ (f i).left) = (q ≫ (f j).left) := pullback.condition
  have e : (p ≫ g i) = (q ≫ g j) := hg i j (.of ((p ≫ (V i).hom))) ⟨p, rfl⟩
    ⟨q, show (q ≫ (V j).hom) = (p ≫ (V i).hom) by
      simpa [(f i).w, (f j).w] using congrArg (fun x => CategoryStruct.comp x U.hom) w.symm⟩
    (OverChart.ext _ _ w)
  simpa [p, q, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using congrArg (fun x => CategoryStruct.comp (pullback.lift a b h) x) e
lemma ext_span (U : X.EtChart) {a b : U.left ⟶ Y}
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), (t.span ≫ a) = (t.span ≫ b)) :
    a = b := by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom, Category.assoc, Category.assoc, h]
lemma glue_span (s : ∀ (x : X.GeomPt), x.Lift U.hom → (x.loc ⟶ Y))
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), ∃ (V : X.EtChart) (u : x.Lift V.hom) (f : V ⟶ U),
      u.res f = t ∧ ∃ g : V.left ⟶ Y, ∀ (y : X.GeomPt) (v : y.Lift V.hom),
        s y (v.res f) = (v.span ≫ g)) :
    ∃ g : U.left ⟶ Y, ∀ x t, s x t = (t.span ≫ g) := by
  choose V u f hu g hg using (fun i : Σ x : X.GeomPt, x.Lift U.hom => h i.1 i.2)
  obtain ⟨l, hl⟩ := glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩, u ⟨x,t⟩, hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc, ← Category.assoc, ← span_res, ← span_res, ← hg, ← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l, fun x t => ?_⟩
  let i : Σ x : X.GeomPt, x.Lift U.hom := ⟨x,t⟩
  change s i.1 i.2 = (i.2.span ≫ l)
  rw [← hu i, hg, span_res, Category.assoc, hl]
lemma chart_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → x.Lift V.hom) :
    ((EtSite X).chart V).Good (U := U) s ↔ ∃ f : U ⟶ V, s = (EtSite X).map f := by
  refine ⟨fun hs => ?_, by rintro ⟨f, rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g, hg⟩ := glue_span (U := U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W, u, f, h, g, e⟩ := hs x t
    refine ⟨W, u, f, h, g.left, fun y v => ?_⟩
    have : v.res g = s y (v.res f) := congrFun (congrFun e y) v
    rw [← this, span_res])
  have w : (g ≫ V.hom) = U.hom := ext_span U (fun x t => by
    rw [← Category.assoc, ← hg, Lift.span_fac, Lift.span_fac])
  let f : U ⟶ V := ⟨g, w⟩
  exact ⟨f, funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩
lemma chart_inj {f g : U ⟶ V} (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom),
    t.res f = t.res g) : f = g := by
  refine OverChart.ext _ _ (ext_span U fun x t => ?_)
  rw [← span_res, ← span_res, h]
public def chartEquiv (U V : X.EtChart) : (U ⟶ V) ≃ ((EtSite X).chart V).Sec U :=
  Equiv.ofBijective (EtSite X).yonMap
    ⟨fun _ _ e => chart_inj (fun x t => congrArg (fun h => h.app x t) e), fun s => by
      obtain ⟨f, h⟩ := (chart_good_iff _).mp s.good
      exact ⟨f, Sheets.Hom.ext h.symm⟩⟩
@[simp] lemma chartEquiv_apply (f : U ⟶ V) (x : X.GeomPt) (t : x.Lift U.hom) :
    chartEquiv U V f x t = t.res f := rfl
variable {D : Y.EtChart} {f : X ⟶ Y}
lemma over_good_iff (s : ∀ x : X.GeomPt, x.Lift U.hom → (x.push f).Lift D.hom) :
    ((map f).overS D).Good (U := U) s ↔
      ∃ (g : U.left ⟶ D.left) (w : CommSq g U.hom D.hom f),
        ∀ x t, s x t = t.map w := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb := D.isPullback f
  let e (x : X.GeomPt) := Lift.equiv x pb
  have h : ((EtSite X).chart (D.pull f)).Good (U := U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i, hi⟩ := (chart_good_iff _).mp h
  refine ⟨(i.left ≫ D.fst f), ⟨by rw [Category.assoc, pb.w, i.w_assoc]⟩, fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))
lemma square_inj {g g' : U.left ⟶ D.left}
    (w : CommSq g U.hom D.hom f) (w' : CommSq g' U.hom D.hom f)
    (h : ∀ (x : X.GeomPt) (t : x.Lift U.hom), t.map w = t.map w') : g = g' :=
  ext_span U fun x t => by rw [← span_map x f w, h, span_map]
lemma over_global_iff (s : ∀ x : X.GeomPt, (x.push f).Lift D.hom) :
    ((map f).overS D).Global s ↔ ∃ g : X ⟶ D.left, (g ≫ D.hom) = f ∧
      ∀ x, (s x).hom = (x.hom ≫ g) := by
  refine ⟨fun hs => ?_, fun ⟨g, w, h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g, w, e⟩ := (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g, w.w.trans (Category.id_comp _), fun x =>
    congrArg Lift.hom (e x ⟨x.hom, Category.comp_id _⟩)⟩
lemma chart_global_iff (s : ∀ x : X.GeomPt, x.Lift V.hom) :
    ((EtSite X).chart V).Global s ↔ ∃ g : X ⟶ V.left, (g ≫ V.hom) = 𝟙 X ∧
      ∀ x, (s x).hom = (x.hom ≫ g) := by
  constructor
  · intro hs
    obtain ⟨f, hf⟩ := (chart_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f.left, f.w, fun x =>
      congrArg Lift.hom (congrFun (congrFun hf x) ⟨x.hom, Category.comp_id _⟩)⟩
  · rintro ⟨g, w, h⟩ U
    let i : U ⟶ V := ⟨(U.hom ≫ g), by simp [w]⟩
    exact ((EtSite X).chart_good i).congr fun x t =>
      Lift.ext ((t.fac_assoc g).trans (h x).symm)
end EtSite
end OAI.NumberTheory.Transcendence
end
end
end

-- Curves.Paths.GalMatrix
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Set Function Filter Topology
open Series Matrix
section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' ι'' : k →+* ℂ} {σ τ : Gal(ℂ/ℚ)}
  {α β : Type} [Finite α] [DecidableEq α]
public def ProPathMap.gal [ProGalois] [SmoothCurve k A]
    (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) :
    ProPathMap (Sol.conj (A := A) σ e) where
  map {_ _} := ProPath.gal σ (.conj σ e _) (.conj σ e _)
  map_trans _ _ := ProPath.gal_trans ..
  continuous_map := (ProPath.gal ..).continuous
namespace PathBasis
variable (b : PathBasis (Sol ι A) α) (n : ℕ) (b' : PathBasis (Sol ι' A) α)
  (x y : Sol ι A) (x' y' : Sol ι' A)
public def IsGalMatrix (σ : Gal(ℂ/ℚ)) (M : GL (Word α n) ZHat) : Prop :=
  Sol.Conj σ x x' ∧ Sol.Conj σ y y' ∧
  ∀ (p : ProPath x y) (p' : ProPath x' y'), ProPath.GalRel σ p p' →
    M.val *ᵥ (b.proBetti ZHat n p).coeff = (b'.proBetti ZHat n p').coeff
public def galMatrix (σ : Gal(ℂ/ℚ)) : GL (Word α n) ZHat := by
  classical
  exact if h : ∃! M, b.IsGalMatrix n b' x y x' y' σ M then h.exists.choose else 1
variable {x y x' y'} [ProGalois] [SmoothCurve k A]
variable {b b' n} in
theorem IsGalMatrix.unique {M N}
    (h : b.IsGalMatrix n b' x y x' y' σ M)
    (k : b.IsGalMatrix n b' x y x' y' σ N) : M = N :=
  b.gl_ext_pro x y fun p =>
    let r := ProPath.galRel σ h.1 h.2.1 p
    (h.2.2 _ _ r).trans (k.2.2 _ _ r).symm
variable {b b' n} in
theorem IsGalMatrix.eq {M}
    (h : b.IsGalMatrix n b' x y x' y' σ M) :
    b.galMatrix n b' x y x' y' σ = M := by
  have e : ∃! N, b.IsGalMatrix n b' x y x' y' σ N := ⟨_,h,fun _ k => k.unique h⟩
  rw [galMatrix,dif_pos e]
  exact e.exists.choose_spec.unique h
theorem gal_map_surjective (σ : Gal(ℂ/ℚ)) (e : ∀ a, σ (ι a) = ι' a) (x y : Sol ι A) :
    Surjective ((ProPathMap.gal σ e).map (x := x) (y := y)) :=
  (ProPath.gal ..).surjective
theorem isGalMatrix_proPush (σ : Gal(ℂ/ℚ)) (hx : Sol.Conj σ x x')
    (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ
      (b.proPushGL ZHat n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y)) := by
  have e := hx.base
  have ex : x' = Sol.conj σ e x := hx.conj_eq.symm
  have ey : y' = Sol.conj σ e y := hy.conj_eq.symm
  subst x' y'
  refine ⟨hx,hy,fun p p' h => ?_⟩
  rw [proPushGL_proBetti, ← h.gal_eq]
  rfl
theorem isGalMatrix (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ (b.galMatrix n b' x y x' y' σ) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]
  exact b.isGalMatrix_proPush n b' σ hx hy
theorem galMatrix_proBetti {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' x y x' y' σ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b'.proBetti ZHat n p').coeff :=
  (b.isGalMatrix n b' h.source h.target).2.2 p p' h
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
theorem map_galMatrix_proBetti {φ : ZHat →+* R} (hc : Continuous φ)
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti R n p).coeff =
      (b'.proBetti R n p').coeff := by
  rw [← b.map_proBetti hc, ← b'.map_proBetti hc]
  have e (u : TWords ZHat α n) : (Series.map φ u).coeff = φ ∘ u.coeff := by
    funext i; simp
  rw [e,e]
  funext i
  exact (φ.map_mulVec _ (b.proBetti ZHat n p).coeff i).symm.trans
    (congrArg φ (congrFun (b.galMatrix_proBetti n b' h) i))
theorem mod_galMatrix_proBetti (m : ℕ) [NeZero m]
    {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti (ZMod m) n p).coeff =
      (b'.proBetti (ZMod m) n p').coeff :=
  b.map_galMatrix_proBetti n b' (ZHat.continuous_mod m) h
@[simp] theorem galMatrix_one (x y : Sol ι A) :
    b.galMatrix n b x y x y 1 = 1 :=
  b.gl_ext_pro x y (fun p => (b.galMatrix_proBetti n b (.one p)).trans (by simp))
theorem galMatrix_mul (b'' : PathBasis (Sol ι'' A) α)
    {x'' y'' : Sol ι'' A} (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (hx' : Sol.Conj τ x' x'') (hy' : Sol.Conj τ y' y'') :
    b.galMatrix n b'' x y x'' y'' (τ * σ) =
      b'.galMatrix n b'' x' y' x'' y'' τ * b.galMatrix n b' x y x' y' σ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  rw [Units.val_mul, ← mulVec_mulVec, b.galMatrix_proBetti n b' h,
    b'.galMatrix_proBetti n b'' (ProPath.galRel τ hx' hy' _)]
  exact b.galMatrix_proBetti n b'' (h.mul (ProPath.galRel ..))
theorem galMatrix_inv (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    b'.galMatrix n b x' y' x y (σ⁻¹) = (b.galMatrix n b' x y x' y' σ)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← b.galMatrix_mul n b' b hx hy hx.inv hy.inv]
  simp
theorem galMatrix_ext (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : Sol.Conj σ x x') (hy' : Sol.Conj σ y y')
    (e : galRes σ = galRes τ) :
    b.galMatrix n b' x y x' y' σ = b.galMatrix n b' x y x' y' τ := by
  apply b.gl_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx' hy' p
  rw [b.galMatrix_proBetti n b' h, b.galMatrix_proBetti n b' (h.of_galRes_eq hx hy e.symm)]
theorem continuous_galMatrix {D : Type*} [TopologicalSpace D] {g : D → Gal(ℂ/ℚ)}
    (hx : x.Algebraic) (hy : y.Algebraic)
    (hx' : ∀ t, Sol.Conj (g t) x x') (hy' : ∀ t, Sol.Conj (g t) y y')
    (hc : Continuous (galRes ∘ g)) :
    Continuous (fun t => b.galMatrix n b' x y x' y' (g t)) := by
  rw [b.continuous_gl_iff x y]
  intro p
  have h t := b.galMatrix_proBetti n b' (ProPath.galRel (g t) (hx' t) (hy' t) p)
  simp_rw [h]
  have hp := ProPath.continuous_gal hx hy hx' hy' hc (continuous_const (y := p))
  exact Series.continuous_coeff.comp (b'.continuous_proBetti.comp hp)
theorem map_galMatrix_eq {φ : ZHat →+* R} (hc : Continuous φ)
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ) =
      b.proPushGL R n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq, map_proPushGL _ _ _ _ hc]
theorem galMatrix_natural {l D : Type} [Field l] [CommRing D] [Algebra l D]
    [SmoothCurve l D] {j j' : l →+* ℂ} [Finite β] [DecidableEq β]
    (d : PathBasis (Sol j D) β) (d' : PathBasis (Sol j' D) β)
    (φ : D →+* A)
    {f : C(Sol ι A, Sol j D)} {f' : C(Sol ι' A, Sol j' D)}
    (hf : ∀ x a, f x a = x (φ a)) (hf' : ∀ x a, f' x a = x (φ a))
    (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (d.galMatrix n d' (f x) (f y) (f' x') (f' y') σ).val * toMatrix (b.push ZHat n d f x y)
      = toMatrix (b'.push ZHat n d' f' x' y') * (b.galMatrix n b' x y x' y' σ).val := by
  apply b.matrix_ext_pro x y
  intro p
  have h := ProPath.galRel σ hx hy p
  simp only [← mulVec_mulVec, toMatrix_mulVec, push_proBetti,
    d.galMatrix_proBetti n d' (h.map φ hf hf'), b.galMatrix_proBetti n b' h]
theorem galMatrix_transport {z : Sol ι A} {z' : Sol ι' A}
    (hz : Sol.Conj σ z z') {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    (b.galMatrix n b' z y z' y' σ).val * leftMatrix (b.proBetti ZHat n p) =
      leftMatrix (b'.proBetti ZHat n p') * (b.galMatrix n b' z x z' x' σ).val := by
  apply b.matrix_ext_pro z x
  intro q
  have g := ProPath.galRel σ hz h.source q
  rw [← mulVec_mulVec, leftMatrix_mulVec, ← proBetti_trans, ← mulVec_mulVec,
    b.galMatrix_proBetti n b' g, leftMatrix_mulVec,
    b.galMatrix_proBetti n b' (g.trans h), proBetti_trans]
theorem mod_galMatrix_transport (m : ℕ) [NeZero m]
    {z : Sol ι A} {z' : Sol ι' A}
    (hz : Sol.Conj σ z z') {p : ProPath x y} {p' : ProPath x' y'}
    (h : ProPath.GalRel σ p p') :
    GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z y z' y' σ)
      * labelGL (b.proLabel (ZMod m) n p) =
      labelGL (b'.proLabel (ZMod m) n p')
      * GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z x z' x' σ) := by
  have e := congrArg (fun P : Matrix _ _ ZHat => P.map (ZHat.mod m))
    (b.galMatrix_transport n b' hz h)
  simp only [Matrix.map_mul, map_leftMatrix,
    map_proBetti _ (ZHat.continuous_mod m)] at e
  exact Units.ext e
theorem galMatrix_change (c : PathBasis (Sol ι A) α) (x y : Sol ι A) :
    b.galMatrix n c x y x y 1 = b.transportGL ZHat n c x (.refl y) := by
  apply b.gl_ext_pro x y
  intro p
  rw [b.galMatrix_proBetti n c (.one p), transportGL_mulVec_proBetti]
  simp
theorem galMatrix_val (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y') :
    (b.galMatrix n b' x y x' y' σ).val =
      toMatrix (b.proPush ZHat n b' (ProPathMap.gal σ hx.base) x y) := by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]; rfl
theorem galMatrix_triangular (hx : Sol.Conj σ x x') (hy : Sol.Conj σ y y')
    (v w : Word α n) (h : v.val.length < w.val.length) :
    (b.galMatrix n b' x y x' y' σ).val v w = 0 := by
  rw [b.galMatrix_val n b' hx hy, proPush, toMatrix_lift_triangular _ _ _ _ _ _ h]
end PathBasis
end
namespace PathBasis
variable {K : IntermediateField ℚ ℂ}
    {A : Type} [CommRing A] [Algebra K A]
    {α : Type} [Finite α] [DecidableEq α]
variable (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A)
public def gal (b : PathBasis (Sol (algebraMap K ℂ) A) α) (n : ℕ) (x y : Sol (RingHom.id K) A) :
    GK K →* GL (Word α n) ZHat := by
  classical
  exact if h : ∃ g : GK K →* GL (Word α n) ZHat,
    ∀ (τ : GK K) (σ : Gal(ℂ/ℚ)), galRes σ = τ →
      g τ = b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) σ then
    h.choose else 1
variable [ProGalois] [NumberField K] [SmoothCurve K A]
theorem gal_apply (τ : GK K) {σ : Gal(ℂ/ℚ)} (h : galRes σ = τ) :
    b.gal n x y τ =
      b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) σ := by
  unfold gal
  split
  · rename_i hh; exact hh.choose_spec τ σ h
  · rename_i hh; exfalso; apply hh
    let M := b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))
    have hr (g : GK K) : galRes (liftGQ g) ∈ GK K := by rw [galRes_liftGQ]; exact g.property
    have e (g : GK K) (σ : Gal(ℂ/ℚ)) (h : galRes σ = g) : M (liftGQ g) = M σ :=
      b.galMatrix_ext n b (x.algebraic_extend _) (y.algebraic_extend _)
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g))
        (by rw [galRes_liftGQ,h])
    refine ⟨MonoidHom.mk' (fun g => M (liftGQ g)) (fun g f => ?_), e⟩
    exact (e (g*f) (liftGQ g * liftGQ f) (by simp)).trans
      (b.galMatrix_mul n b b
        (x.conj_extend_fixed (hr f)) (y.conj_extend_fixed (hr f))
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g)))
theorem gal_proBetti (τ : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    (b.gal n x y τ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b.proBetti ZHat n (ProPath.galK x y τ p)).coeff := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.galMatrix_proBetti n b (ProPath.galK_rel x y τ p (galRes_liftGQ _))
theorem map_gal_proBetti {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] {φ : ZHat →+* R} (hc : Continuous φ)
    (τ : GK K) (p : ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    (GeneralLinearGroup.map φ (b.gal n x y τ)).val *ᵥ (b.proBetti R n p).coeff =
      (b.proBetti R n (ProPath.galK x y τ p)).coeff := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.map_galMatrix_proBetti n b hc (ProPath.galK_rel x y τ p (galRes_liftGQ _))
theorem continuous_gal : Continuous (b.gal n x y) := by
  rw [b.continuous_gl_iff (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))]
  intro p
  simp_rw [gal_proBetti]
  exact Series.continuous_coeff.comp (b.continuous_proBetti.comp
    (ProPath.continuous_galK x y continuous_id' continuous_const))
theorem gal_triangular (τ : GK K) (v w : Word α n) (h : v.val.length < w.val.length) :
    (b.gal n x y τ).val v w = 0 := by
  have e : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.galMatrix_triangular n b (x.conj_extend_fixed e) (y.conj_extend_fixed e) v w h
theorem gal_natural {L : IntermediateField ℚ ℂ} [NumberField L]
    {D : Type} [CommRing D] [Algebra L D] [SmoothCurve L D]
    {β : Type} [Finite β] [DecidableEq β]
    (d : PathBasis (Sol (algebraMap L ℂ) D) β) (u v : Sol (RingHom.id L) D)
    (φ : D →+* A)
    {f : C(Sol (algebraMap K ℂ) A, Sol (algebraMap L ℂ) D)}
    (hf : ∀ x a, f x a = x (φ a))
    (hx : f (x.extend (algebraMap K ℂ)) = u.extend (algebraMap L ℂ))
    (hy : f (y.extend (algebraMap K ℂ)) = v.extend (algebraMap L ℂ))
    (τ : GK K) (τ' : GK L) (hτ : (τ : GQ) = τ') :
    (d.gal n u v τ').val * toMatrix (b.push ZHat n d f (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) =
      toMatrix (b.push ZHat n d f (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) * (b.gal n x y τ).val := by
  rw [b.gal_apply n x y τ (galRes_liftGQ _),
    d.gal_apply n u v τ' ((galRes_liftGQ τ).trans hτ), ← hx, ← hy]
  have e : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
  exact b.galMatrix_natural n b d d φ hf hf (x.conj_extend_fixed e) (y.conj_extend_fixed e)
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- Deep.Lisse.EtGalois
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace EtSite
public abbrev spMap (σ : R →+* S) := map (Sp.map σ)
variable {σ : R →+* S} [Algebra R A]
public def ev (x : (Sp S).GeomPt) (s : Sol σ A) : Sol (spMap σ x).rv A :=
  (s.map x.rv).ofEq (x.rv_push σ).symm
@[simp] theorem ev_apply (x : (Sp S).GeomPt) (s : Sol σ A) (a) :
    ev x s a = x.rv (s a) := rfl
noncomputable local instance _linst_fe69_sp_etale_1 : ∀ {R S : Type} [inst : CommRing.{0} R] [inst_1 : CommRing.{0} S] [inst_2 : Algebra.{0, 0} R S] [Algebra.Etale.{0, 0} R S], AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0, 0} R S)) := @_root_.OAI.NumberTheory.Transcendence.EtSite.sp_etale
theorem triangle (s : Sol σ A) :
    (Sp.map s.toRingHom ≫ Sp.map (algebraMap R A)) = Sp.map σ := by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext s.commutes)
theorem of_triangle (g : Sp S ⟶ Sp A)
    (h : (g ≫ Sp.map (algebraMap R A)) = Sp.map σ) :
    ∃ s : Sol σ A, Sp.map s.toRingHom = g := by
  have e : (Sp.pre g).comp (algebraMap R A) = σ := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp, Sp.map_pre, h]
  have := DFunLike.congr_fun e
  exact ⟨⟨Sp.pre g, this⟩, Sp.map_pre g⟩
theorem hom_ev (x : (Sp S).GeomPt) (s : Sol σ A) :
    ((spMap σ x).liftSol.symm (ev x s)).hom = (x.hom ≫ Sp.map s.toRingHom) := by
  change Sp.map (x.rv.comp s.toRingHom) = _
  rw [Sp.map_comp, map_rv]
variable [Algebra.Etale R A]
theorem ev_ext (s t : Sol σ A) (h : ∀ x, ev x s = ev x t) : s = t := by
  have hh : Sp.map s.toRingHom = Sp.map t.toRingHom := by
    refine OverPoint.hom_ext _ ((triangle s).trans (triangle t).symm) ?_
    intro x
    rw [push_eq_iff, ← hom_ev, ← hom_ev, h]
  have he := DFunLike.congr_fun (Function.LeftInverse.injective Sp.pre_map hh)
  exact Sol.ext he
theorem global_ev (s : Sol σ A) :
    ((spMap σ).pullSheets (sol R A)).Global (fun x => ev x s) := by
  have hu : ((spMap σ).overS (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (ev x s)) :=
    (over_global_iff _).mpr ⟨_, triangle s, fun x => hom_ev x s⟩
  intro U
  exact ((spMap σ).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..
theorem of_global {u : ∀ x, Sol (spMap σ x).rv A}
    (h : ((spMap σ).pullSheets (sol R A)).Global u) :
    ∃ s : Sol σ A, ∀ x, ev x s = u x := by
  have hu : ((spMap σ).overS (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (u x)) := by
    rw [← Geom.pull_chart]
    exact ((spMap σ).pull_map (Sheets.map_reindex_symm ..)).global h
  obtain ⟨g, hg, eq⟩ := (over_global_iff _).mp hu
  obtain ⟨s, rfl⟩ := of_triangle g hg
  exact ⟨s, fun x => (spMap σ x).liftSol.symm.injective (Lift.ext
    ((hom_ev x s).trans (eq x).symm))⟩
variable [Algebra R B]
public def self (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Sol (algebraMap R B) B :=
  ⟨RingHom.id _, fun _ => rfl⟩
theorem sol_induction {motive : ∀ x : (Sp R).GeomPt, Sol x.rv B → Prop}
    (taut : ∀ y, motive _ (ev y (self R B))) (x : (Sp R).GeomPt) (u : Sol x.rv B) :
    motive x u := by
  obtain ⟨u, rfl⟩ := x.liftSol.surjective u
  induction x, u using Lift.induction with
  | taut y => exact taut y
theorem hom_ext (f g : A →ₐ[R] B)
    (h : ∀ (x : (Sp R).GeomPt) (u : Sol x.rv B), u.comp f = u.comp g) : f = g :=
  Sol.equivAlgHom.symm.injective (ev_ext _ _ fun y => h _ (ev y (self R B)))
theorem of_map [Algebra.Etale R B] {f : ∀ x : (Sp R).GeomPt, Sol x.rv B → Sol x.rv A}
    (h : (sol R B).Map (sol R A) f) :
    ∃ g : A →ₐ[R] B, ∀ x u, u.comp g = f x u := by
  obtain ⟨s, hs⟩ := of_global
    (((spMap _).pull_map h).global (global_ev (self R B)))
  exact ⟨Sol.equivAlgHom s, sol_induction hs⟩
omit [Algebra.Etale R A] in
public def evalSelf (x : (Sp R).GeomPt) : Sol x.rv R := ⟨x.rv, fun _ => rfl⟩
theorem global_evalSelf : (sol R R).Global evalSelf := by
  have hu (x : (Sp R).GeomPt) (u : Sol x.rv R) : u = evalSelf x := Sol.ext u.commutes
  intro U
  refine (sol R R).locality fun x t => ?_
  obtain ⟨_, _, _, e, s, hs, -⟩ := (sol R R).exists_good_over t (evalSelf x)
  exact ⟨_, _, _, e, hs.congr (fun y _ => hu y _)⟩
theorem global_sol {s : ∀ x : (Sp R).GeomPt, Sol x.rv A} :
    (sol R A).Global s ↔ ∃ f : A →ₐ[R] R, ∀ x, (evalSelf x).comp f = s x := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := of_map (B := R) (f := fun x _ => s x) fun _ _ _ => h _
    exact ⟨f, fun x => hf x _⟩
  · rintro ⟨f, hf⟩
    rw [← funext hf]
    exact (map_sol_comp f).global global_evalSelf
end EtSite
namespace EtSite
variable [Algebra R A]
public def res [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) : Sol (spMap σ x).rv A :=
  (f.map u.toRingHom).ofEq (Eq.trans
    (RingHom.ext fun r => u.commutes (σ r)) (x.rv_push σ).symm)
@[simp]
theorem res_apply [Algebra S B] {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A)
    (x : (Sp S).GeomPt) (u : Sol x.rv B) (a) :
    res f x u a = u (f a) := rfl
theorem map_res [Algebra.Etale R A] [Algebra S B] [Algebra.Etale S B]
    {σ : R →+* S} (f : Sol ((algebraMap S B).comp σ) A) :
    (sol S B).Map ((spMap σ).pullSheets (sol R A)) (res f) := by
  have w : CommSq (Sp.map f.toRingHom) (affine S B).hom (affine R A).hom (Sp.map σ) :=
    ⟨(triangle f).trans (Sp.map_comp ..)⟩
  rw [map_sol_iff]
  refine ((spMap σ).pull_good (OverSite.square_good w) affGood_sol).congr fun x t => ?_
  have := DFunLike.congr_fun (t.up.rv_push f.toRingHom)
  exact Sol.ext this
variable [Algebra R S]
public def tensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra R S]
    (x : (Sp S).GeomPt) :
    Sol x.rv (S ⊗[R] A) ≃ Sol (spMap (algebraMap R S) x).rv A :=
  Sol.tensorEquiv.trans (solCast (x.rv_push _).symm)
@[simp] theorem tensor_apply (x : (Sp S).GeomPt) (u : Sol x.rv (S ⊗[R] A)) (a : A) :
    tensor R A x u a = u (1 ⊗ₜ a) := rfl
theorem map_tensor [Algebra.Etale R A] :
    (sol S (S ⊗[R] A)).Map ((spMap (algebraMap R S)).pullSheets (sol R A))
      (fun x => tensor R A x) := by
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  exact map_res ((Sol.equivAlgHom.symm f).ofEq (IsScalarTower.algebraMap_eq R S _))
end EtSite
namespace Geom
variable {S T : Site}
public def sendLoop (f : Geom S T) (x : S.pt) : S.FPath x x →* T.FPath (f x) (f x) where
  toFun := f.sendPath
  map_one' := f.sendPath_refl x
  map_mul' _ _ := f.sendPath_trans _ _
theorem continuous_sendLoop (f : Geom S T) (x : S.pt) : Continuous (f.sendLoop x) :=
  f.continuous_sendPath
end Geom
public abbrev EtPath {X : Scheme.{0}} (x y : X.GeomPt) := (EtSite X).FPath x y
namespace Site.FPath
open EtSite
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y z : (EtSite (Sp R)).pt} {u v : (EtSite (Sp S)).pt} {σ : R →+* S}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
public def trSol (g : EtPath x y) : Sol x.rv A ≃ Sol y.rv A :=
  g.tr lisse_sol
theorem locallyConstant_trSol :
    IsLocallyConstant (fun g : EtPath x y => g.trSol (A := A)) :=
  locallyConstant_tr lisse_sol
@[simp] theorem trSol_refl : (.refl x : EtPath x x).trSol (A := A) = .refl _ :=
  tr_refl _ lisse_sol
@[simp]
theorem trSol_trans (g : EtPath x y) (k : EtPath y z) :
    (g.trans k).trSol (A := A) = g.trSol.trans k.trSol :=
  tr_trans _ _ lisse_sol
@[simp] theorem trSol_symm (g : EtPath x y) :
    g.symm.trSol (A := A) = g.trSol.symm :=
  tr_symm _ lisse_sol
theorem trSol_ev (g : EtPath u v) (s : Sol σ A) :
    ((spMap σ).sendPath g).trSol (ev u s) = ev v s := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_global _ (global_ev s)
theorem trSol_evalSelf (g : EtPath x y) :
    g.trSol (evalSelf x) = evalSelf y :=
  g.tr_global lisse_sol global_evalSelf
theorem trSol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (g : EtPath x y) (s : Sol x.rv A) (f : B →ₐ[R] A) :
    g.trSol (s.comp f) = (g.trSol s).comp f :=
  g.tr_map lisse_sol lisse_sol (map_sol_comp f) s
variable [ConnectedSpace (PrimeSpectrum S)]
theorem trSol_res [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    (g : EtPath u v) (s : Sol u.rv B) (f : Sol ((algebraMap S B).comp σ) A) :
    ((spMap σ).sendPath g).trSol (res f u s) = res f v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ (map_res f) s
theorem trSol_tensor [Algebra R S] (g : EtPath u v) (s : Sol u.rv (S ⊗[R] A)) :
    ((spMap (algebraMap R S)).sendPath g).trSol (tensor R A u s) =
      tensor R A v (g.trSol s) := by
  rw [trSol, Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ map_tensor s
end Site.FPath
namespace EtSite
open Site
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x : (EtSite (Sp R)).pt}
theorem sp_preconnected (R : Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] :
    (EtSite (Sp R)).Preconnected := by
  have : PreconnectedSpace (Sp R) := inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  exact preconnected _
theorem path_nonempty (x y : (Sp R).GeomPt) : Nonempty (EtPath x y) :=
  FPath.nonempty (sp_preconnected _) x y
theorem realize {I : Type*} [Finite I] (act : EtPath x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (e : I ≃ Sol x.rv A), ∀ g : EtPath x x, ∀ i, g.trSol (e i) = e (act g i) := by
  obtain ⟨a, ha, h⟩ := FPath.realize (sp_preconnected _) act hc
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  exact ⟨A, _, _, inferInstance, inferInstance, e x, fun g i => by rw [← h]; exact g.tr_map ha lisse_sol he i⟩
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem fixed (s : Sol x.rv A) (h : ∀ g : EtPath x x, g.trSol s = s) :
    ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s := by
  obtain ⟨t, ht, e⟩ := FPath.global_of_fixed (sp_preconnected _) lisse_sol s h
  obtain ⟨f, hf⟩ := global_sol.mp ht
  exact ⟨f, (hf x).trans e⟩
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
theorem full (f : Sol x.rv B → Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (f s) = f (g.trSol s)) :
    ∃ m : A →ₐ[R] B, ∀ s, s.comp m = f s := by
  obtain ⟨t, ht, rfl⟩ := FPath.exists_map (sp_preconnected _) lisse_sol lisse_sol f h
  obtain ⟨m, hm⟩ := of_map ht
  exact ⟨m, hm x⟩
theorem faithful (f g : A →ₐ[R] B) (h : ∀ s : Sol x.rv B, s.comp f = s.comp g) :
    f = g := by
  have := FPath.map_unique (sp_preconnected _) lisse_sol lisse_sol
    (map_sol_comp f) (map_sol_comp g) (funext h)
  exact hom_ext _ _ (congr_fun₂ this)
theorem full_iso (e : Sol x.rv B ≃ Sol x.rv A)
    (h : ∀ g : EtPath x x, ∀ s, g.trSol (e s) = e (g.trSol s)) :
    ∃ m : A ≃ₐ[R] B, ∀ s, s.comp m.toAlgHom = e s := by
  obtain ⟨f, hf⟩ := full e h
  obtain ⟨g, hg⟩ := full e.symm fun k s =>
    e.injective (by rw [← h, e.apply_symm_apply, e.apply_symm_apply])
  have fg : f.comp g = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp f).comp g = s from by rw [hg, hf, e.symm_apply_apply]
  have gf : g.comp f = .id .. := faithful (x := x) _ _ fun s =>
    show (s.comp g).comp f = s from by rw [hf, hg, e.apply_symm_apply]
  exact ⟨.ofAlgHom f g fg gf, hf⟩
theorem mem_closure (H : Subgroup (EtPath x x)) (k : EtPath x x)
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) → k.trSol s = s) :
    k ∈ closure (H : Set (EtPath x x)) := by
  apply FPath.mem_closure_of_fixed (sp_preconnected _)
  intro M a ha v hv
  obtain ⟨A, _, _, _, _, e, he⟩ := ha.represent
  have eq (g : EtPath x x) : g.trSol (e x v) = e x (g.tr ha v) :=
    g.tr_map ha lisse_sol he v
  apply (e x).injective
  rw [← eq]
  exact h _ _ fun g hg => by rw [eq, hv g hg]
theorem dense (H : Subgroup (EtPath x x))
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol x.rv A), (∀ g ∈ H, g.trSol s = s) →
        ∃ f : A →ₐ[R] R, (evalSelf x).comp f = s) :
    Dense (H : Set (EtPath x x)) := fun k => mem_closure H k fun A _ _ _ _ s hs => by
  obtain ⟨f, rfl⟩ := h A s hs
  rw [k.trSol_comp, k.trSol_evalSelf]
variable [ConnectedSpace (PrimeSpectrum S)]
theorem pull_fixed {σ : R →+* S} (y : (Sp S).GeomPt)
    (s : Sol (spMap σ y).rv A)
    (h : ∀ g : EtPath y y, ((spMap σ).sendPath g).trSol s = s) :
    ∃ t, ev y t = s := by
  simp only [FPath.trSol, Geom.sendPath_tr] at h
  obtain ⟨r, hr, rfl⟩ := FPath.global_of_fixed (sp_preconnected _) (lisse_sol.pull _) s h
  obtain ⟨t, ht⟩ := of_global hr
  exact ⟨t, ht y⟩
variable [Algebra R S]
theorem send_surjective (R : Type) [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [Algebra R S]
    [IsIntegrallyClosedIn R S] (y : (Sp S).GeomPt) :
    Function.Surjective ((spMap (algebraMap R S)).sendLoop y) := by
  intro k
  let H := (spMap (algebraMap R S)).sendLoop y
  change k ∈ Set.range H
  apply (isCompact_range ((spMap (algebraMap R S)).continuous_sendLoop y)).isClosed.closure_subset
  refine dense ((spMap (algebraMap R S)).sendLoop y).range ?_ k
  intro A _ _ _ _ s h
  obtain ⟨t, rfl⟩ := pull_fixed (σ := algebraMap R S) y s fun g => h _ ⟨g, rfl⟩
  let := t.toRingHom.toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq fun r => (t.commutes r).symm
  refine ⟨IsIntegralClosure.lift R R S, Sol.ext fun a => ?_⟩
  change (y.push (Sp.map (algebraMap R S))).rv (IsIntegralClosure.lift R R S a) = y.rv (t a)
  rw [rv_push, RingHom.comp_apply, IsIntegralClosure.algebraMap_lift]
  rfl
private theorem factor {G H I : Type*} [Group G] [Group H] [Group I]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (f : G →* H) (hc : Continuous f) (hs : Function.Surjective f)
    (g : G →* I) (hg : IsLocallyConstant g) (hk : f.ker ≤ g.ker) :
    ∃ h : H →* I, IsLocallyConstant h ∧ ∀ x, h (f x) = g x := by
  let h := f.liftOfSurjective hs ⟨g, hk⟩
  have hf : h.comp f = g := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨h, fun s => (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.mp ?_,
    DFunLike.congr_fun hf⟩
  change IsOpen ((h.comp f) ⁻¹' s)
  rw [hf]
  exact hg s
theorem descend [IsIntegrallyClosedIn R S] (y : (EtSite (Sp S)).pt)
    (C : Type) [CommRing C] [Algebra S C] [Algebra.Etale S C] [Module.Finite S C]
    (h : ∀ g : EtPath y y,
      (spMap (algebraMap R S)).sendPath g = 1 → g.trSol (A := C) = .refl _) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (_ : Module.Finite R B),
      Nonempty (S ⊗[R] B ≃ₐ[S] C) := by
  have l : (sol S C).Lisse := lisse_sol
  have := l.finite y
  obtain ⟨act, hc, ha⟩ := factor _ (Geom.continuous_sendLoop ..)
    (send_surjective R y) _ (FPath.locallyConstant_action l y) (fun g hg => h g hg)
  obtain ⟨B, _, _, _, _, e, he⟩ := realize act hc
  let e' := e.trans (tensor R B y).symm
  have eq (g : EtPath y y) (s) : g.trSol (e' s) = e' (g.trSol s) := by
    apply (tensor R B y).injective
    rw [← g.trSol_tensor]
    simp only [e', Equiv.trans_apply, Equiv.apply_symm_apply, he]
    rw [show (spMap _).sendPath g = (spMap _).sendLoop y g from rfl, ha]
    rfl
  obtain ⟨m, _⟩ := full_iso e' eq
  exact ⟨B, _, _, inferInstance, inferInstance, ⟨m⟩⟩
end EtSite
namespace EtSite
open scoped Classical
open Site
variable [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem invariant_idem (P : Sol x.rv A → Prop)
    (h : ∀ (g : EtPath x x) s, P (g.trSol s) ↔ P s) :
    ∃ a : A, IsIdempotentElem a ∧
      ∀ y (g : EtPath x y) s, g.trSol s a = if P s then 1 else 0 := by
  obtain ⟨f, hf, eq⟩ := FPath.exists_map (sp_preconnected _) lisse_sol
    (Sheets.lisse_const _ Prop) P (fun g s => by rw [FPath.tr_const]; exact propext (h g s).symm)
  rw [map_sol_iff] at hf
  have hu : (Sheets.const (EtSite (Sp R)) Prop).AffGood (fun x (_ : Sol x.rv A) => True) :=
    Sheets.global_const _ _ _
  obtain ⟨a, idem, ea⟩ := hf.equalizer hu (Sheets.isLocal_const _ _)
  refine ⟨a, idem, fun y g s => ?_⟩
  have e := g.tr_map lisse_sol (Sheets.lisse_const _ Prop) (map_sol_iff.mpr hf) s
  rw [FPath.tr_const, eq, Equiv.refl_apply] at e
  rw [ea, FPath.trSol, ← e]
  simp
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
open Algebra.TensorProduct (includeLeft includeRight)
theorem transfer_idem {I : Type*} [Fintype I] (b : Module.Basis I R A)
    (P : Sol x.rv A → Sol x.rv B → Prop)
    (h : ∀ (g : EtPath x x) s t, P (g.trSol s) (g.trSol t) ↔ P s t) :
    ∃ c : I → B, IsIdempotentElem (∑ i, c i ⊗ₜ[R] b i) ∧
      ∀ y (g : EtPath x y) s t,
        ∑ i, g.trSol t (c i) * g.trSol s (b i) = if P s t then 1 else 0 := by
  have : Algebra.Etale R (B ⊗[R] A) := .comp _ B _
  have : Module.Finite R (B ⊗[R] A) := .trans B _
  obtain ⟨J, hJ, e⟩ := invariant_idem (fun z : Sol x.rv (B ⊗[R] A) =>
    P (z.comp includeRight) (z.comp includeLeft)) (fun g z => by
      rw [← g.trSol_comp, ← g.trSol_comp]; exact h ..)
  let c := fun i => (b.baseChange B).repr J i
  have Jc : ∑ i, c i ⊗ₜ[R] b i = J := by
    simpa [c, smul_tmul'] using (b.baseChange B).sum_repr J
  refine ⟨c, by rw [Jc]; exact hJ, fun y g s t => ?_⟩
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair t s
  rw [← e y g z, g.trSol_comp, g.trSol_comp, ← Jc]
  simp [← map_mul]
end EtSite
public structure EtRoot (R : Type) [CommRing R] where
  n : ℕ
  ne : n ≠ 0
  t : R
  t_unit : IsUnit t
  n_unit : IsUnit (n : R)
theorem _root_.OAI.NumberTheory.Transcendence.EtRoot.ext {R : Type} {inst : CommRing.{0} R} {x y : OAI.NumberTheory.Transcendence.EtRoot R} : Eq.{1} x.n y.n → Eq.{1} x.t y.t → Eq.{1} x y := by cases x; cases y; intros; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.EtRoot.ext_iff {R : Type} {inst : CommRing.{0} R} {x y : OAI.NumberTheory.Transcendence.EtRoot R} : Eq.{1} x y ↔ Eq.{1} x.n y.n ∧ Eq.{1} x.t y.t := by cases x; cases y; simp
namespace EtRoot
open Polynomial EtSite
theorem etale_adjoinRoot (f : R[X]) (hf : f.Monic) (h : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, e⟩ := h
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by rw [pow_zero, mul_comm, mul_comm f,
    add_comm, e]⟩
  have : IsLocalization.Away (1 : AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
    rw [show P.g = 1 from rfl, map_one]
    infer_instance
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atOne _ _).restrictScalars R).symm
variable (P : EtRoot R)
public def poly : R[X] := X ^ P.n - C P.t
theorem monic : P.poly.Monic := monic_X_pow_sub_C _ P.ne
theorem separable : P.poly.Separable := separable_X_pow_sub_C_unit P.t_unit.unit P.n_unit
public abbrev Alg := AdjoinRoot P.poly
public instance : Algebra.Etale R P.Alg := etale_adjoinRoot _ P.monic P.separable
public instance : Module.Finite R P.Alg := Module.Finite.of_basis (AdjoinRoot.powerBasis' P.monic).basis
public def root : P.Alg := AdjoinRoot.root P.poly
theorem root_pow : P.root ^ P.n = algebraMap R P.Alg P.t := by
  have h : eval₂ (algebraMap R P.Alg) P.root (X ^ P.n - C P.t) = 0 := AdjoinRoot.eval₂_root P.poly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h
public def lift (σ : R →+* S) (a : S) (h : a ^ P.n = σ P.t) : Sol σ P.Alg :=
  ⟨AdjoinRoot.lift σ a (by simp [poly, h]), fun _ => AdjoinRoot.lift_of ..⟩
@[simp] theorem lift_root (σ : R →+* S) (a : S) (h) : P.lift σ a h P.root = a :=
  AdjoinRoot.lift_root (h := by simp [poly, h]) ..
public def equiv (σ : R →+* S) : Sol σ P.Alg ≃ {z : S // z ^ P.n = σ P.t} where
  toFun s := ⟨s P.root, by rw [← map_pow, root_pow, Sol.commutes]⟩
  invFun z := P.lift σ z z.property
  left_inv s := by
    let u := P.lift σ (s P.root) (by rw [← map_pow, root_pow, Sol.commutes])
    have : u.toRingHom = s.toRingHom :=
      AdjoinRoot.ringHom_ext (RingHom.ext fun r => (u.commutes r).trans (s.commutes r).symm)
        (P.lift_root ..)
    have := DFunLike.congr_fun this
    exact Sol.ext this
  right_inv z := Subtype.ext (P.lift_root ..)
public abbrev Roots (x : (EtSite (Sp R)).pt) := {z : x.Ω // z ^ P.n = x.rv P.t}
public def base (σ : R →+* S) : EtRoot S :=
  ⟨P.n, P.ne, σ P.t, P.t_unit.map σ, by rw [← map_natCast σ]; exact P.n_unit.map σ⟩
variable [ConnectedSpace (PrimeSpectrum R)] {x y z : (EtSite (Sp R)).pt}
public def tr (g : EtPath x y) : P.Roots x ≃ P.Roots y :=
  (P.equiv _).symm.trans (g.trSol.trans (P.equiv _))
@[simp] theorem tr_refl : P.tr (.refl x) = .refl _ := by ext; simp [tr]
@[simp] theorem tr_trans (g : EtPath x y) (k : EtPath y z) :
    P.tr (g.trans k) = (P.tr g).trans (P.tr k) := by ext; simp [tr]
theorem locallyConstant_tr : IsLocallyConstant (P.tr (x := x) (y := y)) :=
  Site.FPath.locallyConstant_trSol.comp (fun e => (P.equiv _).symm.trans (e.trans (P.equiv _)))
public def Moves (g : EtPath x y) (u : x.Ω) (v : y.Ω) : Prop :=
  ∃ s : Sol x.rv P.Alg, u = s P.root ∧ v = g.trSol s P.root
theorem moves_tr (g : EtPath x y) (u : P.Roots x) :
    P.Moves g u (P.tr g u) :=
  ⟨(P.equiv _).symm u, (P.lift_root _ _ u.2).symm, rfl⟩
variable {P} {g : EtPath x y} {u : x.Ω} {v : y.Ω}
theorem Moves.unique (h : P.Moves g u v) {v'} (h' : P.Moves g u v') : v = v' := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨s', e, rfl⟩ := h'
  obtain rfl : s = s' := (P.equiv _).injective (Subtype.ext e)
  rfl
theorem Moves.eq_tr (h : P.Moves g u v) {t : P.Roots x} (ht : t.val = u) :
    v = (P.tr g t).val :=
  h.unique (ht ▸ P.moves_tr g t)
theorem moves_of_sol (P : EtRoot R) (g : EtPath x y)
    [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s : Sol x.rv A) (a : A) (h : a ^ P.n = algebraMap R A P.t) :
    P.Moves g (s a) (g.trSol s a) := by
  let f := Sol.equivAlgHom (P.lift _ a h)
  have e : f P.root = a := P.lift_root _ _ h
  exact ⟨s.comp f, by rw [Sol.comp_apply, e], by rw [g.trSol_comp, Sol.comp_apply, e]⟩
theorem Moves.pow (h : P.Moves g u v) (Q : EtRoot R) (k : ℕ)
    (hn : P.n = Q.n * k) (ht : P.t = Q.t) :
    Q.Moves g (u^k) (v^k) := by
  obtain ⟨s, rfl, rfl⟩ := h
  rw [← map_pow, ← map_pow]
  exact Q.moves_of_sol g s _ (by rw [← pow_mul', ← hn, root_pow, ht])
theorem Moves.mul {Q : EtRoot R} (h : P.Moves g u v) {u' v'} (h' : Q.Moves g u' v')
    (L : EtRoot R) (hn : P.n = L.n) (hn' : Q.n = L.n) (ht : P.t * Q.t = L.t) :
    L.Moves g (u * u') (v * v') := by
  have : Algebra.Etale R (P.Alg ⊗[R] Q.Alg) := .comp _ P.Alg _
  have : Module.Finite R (P.Alg ⊗[R] Q.Alg) := .trans P.Alg _
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  obtain ⟨z, rfl, rfl⟩ := Sol.exists_tensor_pair s t
  rw [g.trSol_comp, g.trSol_comp, Sol.comp_apply, Sol.comp_apply, Sol.comp_apply,
    Sol.comp_apply, ← map_mul, ← map_mul]
  exact L.moves_of_sol g z _ (by
    rw [mul_pow, ← map_pow, ← map_pow, ← hn, P.root_pow, hn, ← hn', Q.root_pow,
      AlgHom.commutes, AlgHom.commutes, ← map_mul, ht])
theorem Moves.eq_refl {u v : x.Ω} (h : P.Moves (.refl x) u v) : u = v := by
  obtain ⟨s, rfl, rfl⟩ := h
  simp
variable (P) {x' y' : (EtSite (Sp S)).pt}
theorem moves_ev (σ : R →+* S) (g : EtPath x' y') (a : S) (h : a ^ P.n = σ P.t) :
    P.Moves ((spMap σ).sendPath g) (x'.rv a) (y'.rv a) :=
  ⟨ev x' (P.lift _ a h), by rw [ev_apply, lift_root], by rw [g.trSol_ev, ev_apply, lift_root]⟩
theorem moves_base [ConnectedSpace (PrimeSpectrum S)] (σ : R →+* S) (g : EtPath x' y')
    {u v} (h : (P.base σ).Moves g u v) :
    P.Moves ((spMap σ).sendPath g) u v := by
  let Q := P.base σ
  let f := P.lift ((algebraMap S Q.Alg).comp σ) Q.root Q.root_pow
  have e : f P.root = Q.root := P.lift_root _ _ Q.root_pow
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨res f _ s, by rw [res_apply, e], by rw [g.trSol_res, res_apply, e]⟩
end EtRoot
end OAI.NumberTheory.Transcendence
end
end
end

-- Curves.Integrals.Frame
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open KaehlerDifferential Groups Matrix Drive
public structure PathFrame (K : IntermediateField ℚ ℂ) (A : Type)
    [CommRing A] [Algebra K A] (α : Type) where
  x : Sol (RingHom.id K) A
  y : Sol (RingHom.id K) A
  b : PathBasis (Sol (algebraMap K ℂ) A) α
  ω : α → Ω[A⁄K]
  basis : IsFormBasis ω
variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {A : Type} [CommRing A] [Algebra K A] {α : Type}
namespace PathFrame
variable (F : PathFrame K A α)
public abbrev xc : Sol (algebraMap K ℂ) A := F.x.extend (algebraMap K ℂ)
public abbrev yc : Sol (algebraMap K ℂ) A := F.y.extend (algebraMap K ℂ)
variable [Finite α] [DecidableEq α]
public def vertex (j : ℕ) : Vertex K (Word α j) where
  P := F.b.compGL F.ω j F.xc F.yc
  gal := F.b.gal j F.x F.y
public abbrev sys (j : ℕ) (S : Set Nat.Primes) : RSys qbar (↥S × ↥(GK K)) (Word α j) :=
  (F.vertex j).sys S
theorem vertex_P (j : ℕ) :
    (F.vertex j).P = F.b.compGL F.ω j F.xc F.yc := rfl
theorem vertex_gal (j : ℕ) :
    (F.vertex j).gal = F.b.gal j F.x F.y := rfl
end PathFrame
public inductive PathLetter (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) :
    RSys.Pred qbar (↥S × ↥(GK K)) where
  | sys {A : Type} [CommRing A] [Algebra K A] [SmoothCurve K A] {α : Type}
      [Finite α] [DecidableEq α] (F : PathFrame K A α) (j : ℕ) :
      PathLetter K S (F.sys j S)
public abbrev PathGenerated : RSys.Pred qbar (↥S × ↥(GK K)) :=
  RSys.Pred.Generate (PathLetter K S)
theorem PathFrame.pathGenerated [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ) (S : Set Nat.Primes) :
    PathGenerated (F.sys j S) :=
  .of (.sys F j)
theorem tensorClosed_pathGenerated (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes) :
    RSys.Pred.TensorClosed (PathGenerated (K := K) (S := S)) :=
  RSys.Pred.tensorClosed_generate _
variable {ι : Type} [DecidableEq ι] [Fintype ι]
public abbrev sysRestrict (h : K ≤ L) (t : T ⊆ S)
    (X : RSys qbar (↥S × ↥(GK K)) ι) : RSys qbar (↥T × ↥(GK L)) ι :=
  X.restrict qbar (Prod.map (Set.inclusion t) (Subgroup.inclusion (GK_antitone h)))
public abbrev sysBase (h : K ≤ L)
    (X : RSys qbar (↥S × ↥(GK K)) ι) : RSys qbar (↥S × ↥(GK L)) ι :=
  sysRestrict h (Set.Subset.refl _) X
public def PotentialPathGenerated : RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun _ _ _ X => ∃ (L : IntermediateField ℚ ℂ), NumberField L ∧
    ∃ h : K ≤ L, PathGenerated (sysBase h X)
theorem PathGenerated.potential [NumberField K]
    {X : RSys qbar (↥S × ↥(GK K)) ι} (h : PathGenerated X) : PotentialPathGenerated X :=
  ⟨K, inferInstance, le_rfl, h⟩
public class CoverReady (Q : Prop) : Prop where
  ready {K : IntermediateField ℚ ℂ} [NumberField K] (hK : Dense (K : Set ℂ))
    {L : Line K} (A : Cover L) {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame K A α) (j : ℕ) : (F.vertex j).Ready Q
public abbrev CoverReadyQual := CoverReady False
public abbrev CoverReadyQuant := CoverReady True
end OAI.NumberTheory.Transcendence.Curves
end
end
end

namespace OMA.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  OAI.NumberTheory.Transcendence.Curves.CurveTopo →
  OAI.NumberTheory.Transcendence.Curves.Cover.WindowKit →
  OAI.NumberTheory.Transcendence.Curves.Perfect →
  OAI.NumberTheory.Transcendence.Curves.CurveComponents →
  OAI.NumberTheory.Transcendence.Curves.ProGalois →
  OAI.NumberTheory.Transcendence.Curves.Cover.HasTransferQual →
  OAI.NumberTheory.Transcendence.Curves.Continuation.ContinuationClaim →
  OAI.NumberTheory.Transcendence.Curves.CoverReadyQual

def H2 : Prop :=
  OAI.NumberTheory.Transcendence.Curves.FreeLine →
  OAI.NumberTheory.Transcendence.Curves.CurveTopo →
  OAI.NumberTheory.Transcendence.Curves.Perfect →
  OAI.NumberTheory.Transcendence.Curves.ProGalois →
  OAI.NumberTheory.Transcendence.Curves.Shrinking →
  OAI.NumberTheory.Transcendence.Curves.FreeCurve →
  OAI.NumberTheory.Transcendence.Drive.Closure →
  OAI.NumberTheory.Transcendence.Curves.CoverReadyQual →
  OAI.NumberTheory.Transcendence.Exponential.Displacement.CancelToChar →
  OAI.NumberTheory.Transcendence.Exponential.Probe.NoPacket →
  OAI.NumberTheory.Transcendence.Exponential.LogAI.{0}

theorem main : H1 → H2 → OMA.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  by
    intro hready hind hline htop hperf hcomp hgal hshrink hfree
      hclosure hcancel hwin htransfer hcont hp
    have hr := hready htop hwin hperf hcomp hgal htransfer hcont
    exact hind hline htop hperf hgal hshrink hfree hclosure hr hcancel hp

end OMA.R_mo_281938_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
