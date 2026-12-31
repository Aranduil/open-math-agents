import OMAReductions.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-!
OpenAI, openai/math (Apache-2.0)
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
部分 Lean 移植来自 laurilehtinen，https://github.com/lefttosolve2/open-math-agents/pull/383012
本文按依赖裁剪、重组并修改证明，缩写原命名空间 OAI.NumberTheory.Transcendence 为 OAT。
-/

-- Curves.Integrals.Shuffle
section
section
namespace OAT.Curves
variable {α β M N R:Type*}
public def shufflesStep (a:α) (u:List α) (tail:List α→ List (List α)) :
    List α→ List (List α)
  | [] => [a :: u]
  | b :: v => (tail (b :: v)).map (a :: ·) ++ (shufflesStep a u tail v).map (b :: ·)
public def shuffles:List α→ List α→ List (List α)
  | [] => fun v => [v]
  | a :: u => shufflesStep a u (shuffles u)
@[simp] theorem shuffles_nil_left (v:List α):shuffles [] v = [v]:= rfl
@[simp] theorem shuffles_nil_right (u:List α):shuffles u [] = [u]:= by cases u <;> rfl
theorem shuffles_cons_cons (a b:α) (u v:List α):shuffles (a :: u) (b :: v) =
    ((shuffles u (b :: v)).map (a :: ·)) ++ ((shuffles (a :: u) v).map (b :: ·)):= rfl
variable {u v w:List α}
theorem shuffles_induction {motive:List α→ List β→ Prop}
    (nil_left:∀ v,motive [] v)
    (nil_right:∀ u,motive u [])
    (cons:∀ a u b v,motive u (b :: v)→ motive (a :: u) v→ motive (a :: u) (b :: v))
    (u v):motive u v:= by
  induction u generalizing v with
  | nil => exact nil_left _
  | cons a u hu =>
    induction v with
    | nil => exact nil_right _
    | cons b v hv => exact cons _ _ _ _ (hu _) hv
theorem shuffles_comm (u v:List α):(shuffles u v).Perm (shuffles v u):= by
  induction u,v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons,shuffles_cons_cons]
    exact ((h.map _).append (h'.map _)).trans List.perm_append_comm
theorem shuffles_map (f:α→ β) (u v:List α) :
    shuffles (u.map f) (v.map f) = (shuffles u v).map (List.map f):= by
  induction u,v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    simp only [List.map_cons] at h h' ⊢
    rw [shuffles_cons_cons,shuffles_cons_cons,h,h']
    simp [Function.comp_def]
theorem perm_of_mem_shuffles (h:w ∈ shuffles u v):w.Perm (u ++ v):= by
  induction u,v using shuffles_induction generalizing w with
  | nil_left => simp_all
  | nil_right => simp_all
  | cons a u b v hu hv =>
    simp only [shuffles_cons_cons,List.mem_append,List.mem_map] at h
    rcases h with ⟨_,h,rfl⟩ | ⟨_,h,rfl⟩
    · exact List.Perm.cons a (hu h)
    · exact (List.Perm.cons b (hv h)).trans List.perm_middle.symm
theorem length_of_mem_shuffles (h:w ∈ shuffles u v) :
    w.length = u.length + v.length:= by
  rw [(perm_of_mem_shuffles h).length_eq,List.length_append]
theorem length_shuffles (u v:List α) :
    (shuffles u v).length = (u.length + v.length).choose u.length:= by
  induction u,v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons,List.length_append,List.length_map,List.length_map,h,h']
    simp only [List.length_cons]
    rw [show u.length + (v.length + 1) = u.length + 1 + v.length by omega]
    exact (Nat.choose_succ_succ _ _).symm
theorem shuffles_replicate (a:α) (m n:ℕ) :
    shuffles (List.replicate m a) (List.replicate n a) =
    List.replicate ((m + n).choose m) (List.replicate (m + n) a):= by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [length_shuffles],?_⟩
  intro w hw
  have h:= perm_of_mem_shuffles hw
  rw [← List.replicate_add] at h
  rw [List.eq_replicate_iff]
  simp [h.length_eq,h.mem_iff]
section
variable [AddMonoid M] {f g:List α→ M}
public def shuffleSum (f:List α→ M) (u v:List α):M :=
  ((shuffles u v).map f).sum
@[simp] theorem shuffleSum_nil_left (f:List α→ M) (v:List α) :
    shuffleSum f [] v = f v:= by simp [shuffleSum]
@[simp] theorem shuffleSum_nil_right (f:List α→ M) (u:List α) :
    shuffleSum f u [] = f u:= by simp [shuffleSum]
theorem shuffleSum_cons_cons (f:List α→ M) (a b:α) (u v:List α) :
    shuffleSum f (a :: u) (b :: v) =
    shuffleSum (fun w => f (a :: w)) u (b :: v) +
    shuffleSum (fun w => f (b :: w)) (a :: u) v:= by
  simp [shuffleSum,shuffles_cons_cons,Function.comp_def]
theorem shuffleSum_congr (h:∀ w ∈ shuffles u v,f w = g w) :
    shuffleSum f u v = shuffleSum g u v:= by
  unfold shuffleSum
  rw [List.map_congr_left h]
theorem map_shuffleSum [AddMonoid N] {F:Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (g:F) (f:List α→ M) (u v:List α) :
    g (shuffleSum f u v) = shuffleSum (fun w => g (f w)) u v:= by
  simp [shuffleSum,map_list_sum,Function.comp_def]
theorem shuffleSum_map (f:List β→ M) (g:α→ β) (u v:List α) :
    shuffleSum f (u.map g) (v.map g) = shuffleSum (fun w => f (w.map g)) u v:= by
  simp [shuffleSum,shuffles_map,Function.comp_def]
@[simp] theorem shuffleSum_zero (u v:List α):shuffleSum (fun _ => (0:M)) u v = 0 :=
  List.sum_map_zero
theorem shuffleSum_replicate (f:List α→ M) (a:α) (m n:ℕ) :
    shuffleSum f (List.replicate m a) (List.replicate n a) =
      (m + n).choose m • f (List.replicate (m + n) a):= by
  simp [shuffleSum,shuffles_replicate]
end
theorem shuffleSum_comm [AddCommMonoid M] (f:List α→ M) (u v:List α) :
    shuffleSum f u v = shuffleSum f v u:= ((shuffles_comm u v).map f).sum_eq
theorem shuffleSum_add [AddCommMonoid M] (f g:List α→ M) (u v:List α) :
    shuffleSum (fun w => f w + g w) u v = shuffleSum f u v + shuffleSum g u v :=
  List.sum_map_add
theorem shuffleSum_mul_left [Semiring R] (a:R) (f:List α→ R) (u v:List α) :
    shuffleSum (fun w => a * f w) u v = a * shuffleSum f u v :=
  List.sum_map_mul_left _ _ _
theorem shuffleSum_mul_right [Semiring R] (f:List α→ R) (a:R) (u v:List α) :
    shuffleSum (fun w => f w * a) u v = shuffleSum f u v * a :=
  List.sum_map_mul_right _ _ _
variable [Semiring R]
public structure IsShuffle (f:List α→ R):Prop where
  nil:f [] = 1
  shuffle (u v:List α):shuffleSum f u v = f u * f v
theorem IsShuffle.map {f:List α→ R} (hf:IsShuffle f)
    {S F:Type*} [Semiring S] [FunLike F R S] [RingHomClass F R S] (g:F) :
    IsShuffle (fun w => g (f w)) where
  nil:= by rw [hf.nil,map_one]
  shuffle u v:= by rw [← map_shuffleSum,hf.shuffle,map_mul]
theorem IsShuffle.pull {f:List β→ R} (hf:IsShuffle f) (g:α→ β) :
    IsShuffle (fun w => f (w.map g)) where
  nil:= hf.nil
  shuffle u v:= by rw [← shuffleSum_map,hf.shuffle]
theorem IsShuffle.factorial_mul_replicate {f:List α→ R} (hf:IsShuffle f) (a:α) (n:ℕ) :
    n.factorial * f (List.replicate n a) = f [a] ^ n:= by
  induction n with
  | zero => simp [hf.nil]
  | succ n ih =>
    have h:= hf.shuffle (List.replicate n a) (List.replicate 1 a)
    rw [shuffleSum_replicate,nsmul_eq_mul,Nat.choose_succ_self_right,List.replicate_one] at h
    rw [pow_succ,← ih,Nat.factorial_succ,Nat.mul_comm,Nat.cast_mul,mul_assoc,h,mul_assoc]
end OAT.Curves
end
end

-- Geo.Gauge.Basis
section
section
noncomputable section
open Function Matrix Module
open scoped TensorProduct Kronecker
variable {i:Type*} [DecidableEq i] [Fintype i]
variable {j:Type*} [DecidableEq j] [Fintype j]
variable {k:Type*} [DecidableEq k] [Fintype k]
variable {l:Type*} [DecidableEq l] [Fintype l]
section Ring
variable {R S:Type*} [CommRing R] [CommRing S]
variable {M:Type*} [AddCommGroup M] [Module R M]
variable {N:Type*} [AddCommGroup N] [Module R N]
variable {P:Type*} [AddCommGroup P] [Module R P]
variable {Q:Type*} [AddCommGroup Q] [Module R Q]
namespace LinearMap
variable (σ:R →+* S) (b:Basis i R M) (c:Basis j R N) (d:Basis k R P)
  (e:Basis l R Q)
  (f:M →ₗ[R] N) (g:N →ₗ[R] P)
public def toMatrixOver:Matrix j i S:= (toMatrix b c f).map σ
omit [DecidableEq j] in
lemma toMatrixOver_apply (y:j) (x:i) :
    toMatrixOver σ b c f y x = σ (c.repr (f (b x)) y):= by
  rw [toMatrixOver,Matrix.map_apply,toMatrix_apply]
@[simp] lemma toMatrixOver_id :
    toMatrixOver σ b b LinearMap.id = 1:= by
  rw [toMatrixOver,toMatrix_id]
  exact Matrix.map_one _ (map_zero σ) (map_one σ)
omit [DecidableEq k] in
lemma toMatrixOver_comp :
    toMatrixOver σ b d (g ∘ₗ f) = toMatrixOver σ c d g * toMatrixOver σ b c f:= by
  unfold toMatrixOver
  rw [toMatrix_comp b c d,Matrix.map_mul]
omit [DecidableEq j] in
lemma toMatrix_bc [Algebra R S] :
    toMatrix (b.baseChange S) (c.baseChange S) (f.baseChange S) =
      toMatrixOver (algebraMap R S) b c f:= by
  ext y x
  rw [toMatrix_apply,Basis.baseChange_apply,baseChange_tmul,
    Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one,toMatrixOver_apply]
omit [DecidableEq l] in
lemma toMatrix_square_iff (f₁:M →ₗ[R] N) (f₂:N →ₗ[R] Q)
    (g₁:M →ₗ[R] P) (g₂:P →ₗ[R] Q) :
    toMatrix c e f₂ * toMatrix b c f₁ = toMatrix d e g₂ * toMatrix b d g₁ ↔
      ∀ x,f₂ (f₁ x) = g₂ (g₁ x):= by
  rw [← toMatrix_comp,← toMatrix_comp,(toMatrix b e).injective.eq_iff]
  exact DFunLike.ext_iff
omit [DecidableEq j] in
lemma toMatrix_mulVec_equivFun (x:M) :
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
lemma injective_toMatrix_mulVec:Injective (toMatrix b c f).mulVec ↔ Injective f:= by
  rw [← b.equivFun.toEquiv.injective_comp,toMatrix_comp_equivFun,Equiv.comp_injective]
omit [DecidableEq j] in
lemma surjective_toMatrix_mulVec:Surjective (toMatrix b c f).mulVec ↔ Surjective f:= by
  rw [← b.equivFun.toEquiv.surjective_comp,toMatrix_comp_equivFun,Equiv.comp_surjective]
end LinearMap
namespace LinearEquiv
open LinearMap
variable (b:Basis i R M) (c:Basis i R N) (d:Basis i R P)
  (e:M ≃ₗ[R] N) (e':N ≃ₗ[R] P)
public def toGL:GL i R where
  val:= toMatrix b c e.toLinearMap
  inv:= toMatrix c b e.symm.toLinearMap
  val_inv:= by rw [← toMatrix_comp]; simp [toMatrix_id]
  inv_val:= by rw [← toMatrix_comp]; simp [toMatrix_id]
lemma val_toGL:(toGL b c e).val = toMatrix b c e.toLinearMap:= rfl
@[simp] lemma toGL_refl:toGL b b (LinearEquiv.refl R M) = 1 :=
  Units.ext (toMatrix_id b)
@[simp] lemma toGL_symm:toGL c b e.symm = (toGL b c e)⁻¹ :=
  Units.ext rfl
lemma toGL_trans:toGL b d (e.trans e') = toGL c d e' * toGL b c e :=
  Units.ext (toMatrix_comp b c d e'.toLinearMap e.toLinearMap)
public def ofGL (u:GL i R):M ≃ₗ[R] N :=
  .ofLinearMap (Matrix.toLin b c u.val) (Matrix.toLin c b u.inv)
    (by rw [← Matrix.toLin_mul,u.val_inv,Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul,u.inv_val,Matrix.toLin_one])
@[simp] lemma toGL_ofGL (u:GL i R):toGL b c (ofGL b c u) = u :=
  Units.ext (toMatrix_toLin b c u.val)
@[simp] lemma ofGL_toGL:ofGL b c (toGL b c e) = e :=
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
@[simp] lemma baseChangeTensor_tmul (s t:S) (m:M) (n:N) :
    baseChangeTensor R S M N ((s ⊗ₜ[R] m) ⊗ₜ[S] (t ⊗ₜ[R] n)) =
      (s * t) ⊗ₜ[R] (m ⊗ₜ[R] n) :=
  rfl
end TensorProduct
namespace LinearMap
variable (b:Basis i R M) (c:Basis j R N) (d:Basis k R P)
  (μ:M →ₗ[R] N →ₗ[R] P)
public def baseChange₂ :
    (S ⊗[R] M) →ₗ[S] (S ⊗[R] N) →ₗ[S] (S ⊗[R] P) :=
  TensorProduct.curry
    ((TensorProduct.lift μ).baseChange S ∘ₗ TensorProduct.baseChangeTensor R S M N)
@[simp] lemma baseChange₂_tmul (s t:S) (m:M) (n:N) :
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
      toMatrixOver (algebraMap R S) (b.tensorProduct c) d (TensorProduct.lift μ):= by
  ext z ⟨x,y⟩
  rw [toMatrix_apply,Basis.tensorProduct_apply,TensorProduct.lift.tmul,
    Basis.baseChange_apply,Basis.baseChange_apply,baseChange₂_tmul,mul_one,
    Basis.baseChange_repr_tmul,Algebra.smul_def,mul_one,toMatrixOver_apply,
    Basis.tensorProduct_apply,TensorProduct.lift.tmul]
variable {M':Type*} [AddCommGroup M'] [Module R M']
variable {N':Type*} [AddCommGroup N'] [Module R N']
variable {P':Type*} [AddCommGroup P'] [Module R P']
variable {i':Type*} [DecidableEq i'] [Fintype i']
variable {j':Type*} [DecidableEq j'] [Fintype j']
variable {k':Type*} [DecidableEq k'] [Fintype k']
omit [DecidableEq k'] in
lemma toMatrix_bilinear_square_iff
    (b':Basis i' R M') (c':Basis j' R N') (d':Basis k' R P')
    (μ':M' →ₗ[R] N' →ₗ[R] P')
    (f:M →ₗ[R] M') (g:N →ₗ[R] N') (h:P →ₗ[R] P') :
    toMatrix d d' h * toMatrix (b.tensorProduct c) d (TensorProduct.lift μ) =
      toMatrix (b'.tensorProduct c') d' (TensorProduct.lift μ') *
        (toMatrix b b' f ⊗ₖ toMatrix c c' g) ↔
    ∀ x y,h (μ x y) = μ' (f x) (g y):= by
  have hm:toMatrix b b' f ⊗ₖ toMatrix c c' g =
      toMatrix (b.tensorProduct c) (b'.tensorProduct c') (TensorProduct.map f g) :=
    (TensorProduct.toMatrix_map ..).symm
  rw [hm,toMatrix_square_iff]
  constructor
  · intro hf x y
    simpa only [TensorProduct.map_tmul,TensorProduct.lift.tmul] using hf (x ⊗ₜ y)
  · intro hf z
    induction z with
    | zero => simp
    | tmul => rw [TensorProduct.map_tmul,TensorProduct.lift.tmul,TensorProduct.lift.tmul,hf]
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
end LinearMap
end Ring
namespace LinearMap
variable {R S:Type*} [Field R] [Field S]
variable {M:Type*} [AddCommGroup M] [Module R M]
variable {N:Type*} [AddCommGroup N] [Module R N]
variable {P:Type*} [AddCommGroup P] [Module R P]
variable (σ:R →+* S) (b:Basis i R M) (c:Basis j R N) (d:Basis k R P)
  (f:M →ₗ[R] N) (g:N →ₗ[R] P)
omit [DecidableEq k] in
lemma exact_toMatrixOver_mulVec :
    Exact (toMatrixOver σ b c f).mulVec (toMatrixOver σ c d g).mulVec ↔ Exact f g:= by
  let:= σ.toAlgebra
  change Exact (toMatrixOver (algebraMap R S) b c f).mulVec
    (toMatrixOver (algebraMap R S) c d g).mulVec ↔ _
  rw [← toMatrix_bc,← toMatrix_bc,exact_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact ..
omit [DecidableEq j] in
lemma injective_toMatrixOver_mulVec :
    Injective (toMatrixOver σ b c f).mulVec ↔ Injective f:= by
  let:= σ.toAlgebra
  change Injective (toMatrixOver (algebraMap R S) b c f).mulVec ↔ _
  rw [← toMatrix_bc,injective_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_injective_iff_injective ..
omit [DecidableEq j] in
lemma surjective_toMatrixOver_mulVec :
    Surjective (toMatrixOver σ b c f).mulVec ↔ Surjective f:= by
  let:= σ.toAlgebra
  change Surjective (toMatrixOver (algebraMap R S) b c f).mulVec ↔ _
  rw [← toMatrix_bc,surjective_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_surjective_iff_surjective ..
omit [DecidableEq j] in
lemma bijective_toMatrixOver_mulVec :
    Bijective (toMatrixOver σ b c f).mulVec ↔ Bijective f :=
  and_congr (injective_toMatrixOver_mulVec ..) (surjective_toMatrixOver_mulVec ..)
end LinearMap
end
end
end

-- Geo.Topos.OverSite
section
section
namespace OAT
open CategoryTheory CategoryTheory.Limits
universe u
variable {C:Type u} [Category.{0} C]
variable {ι:Type u} {Z:ι→ C} {X:C} {P:MorphismProperty C}
public structure OverPoint (Z:ι→ C) (X:C) where
  idx:ι
  hom:Z idx ⟶ X
public structure OverChart (P:MorphismProperty C) (X:C) where
  left:C
  hom:left ⟶ X
  prop:P hom
namespace OverChart
public structure Hom (U V:OverChart P X) where
  left:U.left ⟶ V.left
  w:(left ≫ V.hom) = U.hom
theorem _root_.OAT.OverChart.Hom.ext.{_su0} {C:Type _su0} {inst:CategoryTheory.Category.{0,_su0} C} {X:C} {P:CategoryTheory.MorphismProperty.{0,_su0} C} {U V:OAT.OverChart.{_su0} P X} {x y:OAT.OverChart.Hom.{_su0} U V}:Eq.{1} (OAT.OverChart.Hom.left.{_su0} x) (OAT.OverChart.Hom.left.{_su0} y)→ Eq.{1} x y:= by cases x; cases y; intros; simp_all
theorem _root_.OAT.OverChart.Hom.ext_iff.{_su0} {C:Type _su0} {inst:CategoryTheory.Category.{0,_su0} C} {X:C} {P:CategoryTheory.MorphismProperty.{0,_su0} C} {U V:OAT.OverChart.{_su0} P X} {x y:OAT.OverChart.Hom.{_su0} U V}:Eq.{1} x y ↔ Eq.{1} (OAT.OverChart.Hom.left.{_su0} x) (OAT.OverChart.Hom.left.{_su0} y):= by cases x; cases y; simp
public instance:Category (OverChart P X) where
  Hom:= Hom
  id U:= ⟨𝟙 _,Category.id_comp _⟩
  comp f g:= ⟨(f.left ≫ g.left),by rw [Category.assoc,g.w,f.w]⟩
  id_comp _:= Hom.ext (Category.id_comp _)
  comp_id _:= Hom.ext (Category.comp_id _)
  assoc _ _ _:= Hom.ext (Category.assoc ..)
@[simp] theorem id_left (U:OverChart P X):Hom.left (𝟙 U) = 𝟙 _:= rfl
@[simp] theorem comp_left {U V W:OverChart P X} (f:U ⟶ V) (g:V ⟶ W) :
    ((f ≫ g)).left = (f.left ≫ g.left):= rfl
theorem ext {U V:OverChart P X} (f g:U ⟶ V) (h:f.left = g.left):f = g :=
  Hom.ext h
@[simp] theorem _simp_43aa_w_1.{_su0}:∀ {C:Type _su0} [inst:CategoryTheory.Category.{0,_su0} C] {X:C} {P:CategoryTheory.MorphismProperty.{0,_su0} C} {U V:OAT.OverChart.{_su0} P X} (self:OAT.OverChart.Hom.{_su0} U V),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,_su0} (OAT.OverChart.Hom.left.{_su0} self) (OAT.OverChart.hom.{_su0} V)) (OAT.OverChart.hom.{_su0} U):= @_root_.OAT.OverChart.Hom.w.{_su0}
@[simp] theorem Hom.w_assoc.{_su0}:∀ {C:Type _su0} [inst:CategoryTheory.Category.{0,_su0} C] {X:C} {P:CategoryTheory.MorphismProperty.{0,_su0} C} {U V:OAT.OverChart.{_su0} P X} (self:OAT.OverChart.Hom.{_su0} U V) {Z:C} (h:Quiver.Hom.{0,_su0} X Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,_su0} (OAT.OverChart.Hom.left.{_su0} self) (CategoryTheory.CategoryStruct.comp.{0,_su0} (OAT.OverChart.hom.{_su0} V) h)) (CategoryTheory.CategoryStruct.comp.{0,_su0} (OAT.OverChart.hom.{_su0} U) h):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverChart.Hom.w]
end OverChart
namespace OverPoint
public abbrev push {Y:C} (p:OverPoint Z X) (f:X ⟶ Y):OverPoint Z Y :=
  ⟨p.idx,(p.hom ≫ f)⟩
@[simp] theorem _root_.OAT.OverPoint.push_idx.{_su0}:∀ {C:Type _su0} [inst:CategoryTheory.Category.{0,_su0} C] {ι:Type _su0} {Z:ι→ C} {X Y:C} (p:OAT.OverPoint.{_su0} Z X) (f:Quiver.Hom.{0,_su0} X Y),Eq.{_su0 + 1} (OAT.OverPoint.idx.{_su0} (OAT.OverPoint.push.{_su0} p f)) (OAT.OverPoint.idx.{_su0} p):= by intros; rfl
@[simp] theorem _root_.OAT.OverPoint.push_hom.{_su0}:∀ {C:Type _su0} [inst:CategoryTheory.Category.{0,_su0} C] {ι:Type _su0} {Z:ι→ C} {X Y:C} (p:OAT.OverPoint.{_su0} Z X) (f:Quiver.Hom.{0,_su0} X Y),Eq.{1} (OAT.OverPoint.hom.{_su0} (OAT.OverPoint.push.{_su0} p f)) (CategoryTheory.CategoryStruct.comp.{0,_su0} (OAT.OverPoint.hom.{_su0} p) f):= by intros; rfl
@[simp] theorem push_id (p:OverPoint Z X):p.push (𝟙 _) = p:= by
  simp [push]
@[simp] theorem push_comp (p:OverPoint Z X) {Y W:C} (f:X ⟶ Y) (g:Y ⟶ W) :
    p.push ((f ≫ g)) = (p.push f).push g:= by
  simp [push]
public structure Lift {Y:C} (p:OverPoint Z X) (f:Y ⟶ X) where
  hom:Z p.idx ⟶ Y
  fac:(hom ≫ f) = p.hom
theorem _root_.OAT.OverPoint.Lift.ext_iff.{_su0} {C:Type _su0} {inst:CategoryTheory.Category.{0,_su0} C} {ι:Type _su0} {Z:ι→ C} {X Y:C} {p:OAT.OverPoint.{_su0} Z X} {f:Quiver.Hom.{0,_su0} Y X} {x y:OAT.OverPoint.Lift.{_su0} p f}:Eq.{1} x y ↔ Eq.{1} (OAT.OverPoint.Lift.hom.{_su0} x) (OAT.OverPoint.Lift.hom.{_su0} y):= by cases x; cases y; simp
theorem _root_.OAT.OverPoint.Lift.ext.{_su0} {C:Type _su0} {inst:CategoryTheory.Category.{0,_su0} C} {ι:Type _su0} {Z:ι→ C} {X Y:C} {p:OAT.OverPoint.{_su0} Z X} {f:Quiver.Hom.{0,_su0} Y X} {x y:OAT.OverPoint.Lift.{_su0} p f}:Eq.{1} (OAT.OverPoint.Lift.hom.{_su0} x) (OAT.OverPoint.Lift.hom.{_su0} y)→ Eq.{1} x y:= by cases x; cases y; intros; simp_all
@[simp] theorem _simp_43aa_fac_2.{_su0}:∀ {C:Type _su0} [inst:CategoryTheory.Category.{0,_su0} C] {ι:Type _su0} {Z:ι→ C} {X Y:C} {p:OAT.OverPoint.{_su0} Z X} {f:Quiver.Hom.{0,_su0} Y X} (self:OAT.OverPoint.Lift.{_su0} p f),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,_su0} (OAT.OverPoint.Lift.hom.{_su0} self) f) (OAT.OverPoint.hom.{_su0} p):= @_root_.OAT.OverPoint.Lift.fac.{_su0}
@[simp] theorem Lift.fac_assoc.{_su0}:∀ {C:Type _su0} [inst:CategoryTheory.Category.{0,_su0} C] {ι:Type _su0} {Z:ι→ C} {X Y:C} {p:OAT.OverPoint.{_su0} Z X} {f:Quiver.Hom.{0,_su0} Y X} (self:OAT.OverPoint.Lift.{_su0} p f) {Z_1:C} (h:Quiver.Hom.{0,_su0} X Z_1),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,_su0} (OAT.OverPoint.Lift.hom.{_su0} self) (CategoryTheory.CategoryStruct.comp.{0,_su0} f h)) (CategoryTheory.CategoryStruct.comp.{0,_su0} (OAT.OverPoint.hom.{_su0} p) h):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.Lift.fac]
public def Lift.res {p:OverPoint Z X} {U V:OverChart P X} (x:p.Lift U.hom) (f:U ⟶ V) :
    p.Lift V.hom :=
  ⟨(x.hom ≫ f.left),by simp⟩
end OverPoint
variable [HasPullbacks C] [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P]
theorem OverPoint.refineEqual {U V:OverChart P X} (f g:U ⟶ V) {p:OverPoint Z X}
    (x:p.Lift U.hom) (h:x.res f = x.res g) :
    ∃ (W:OverChart P X) (z:p.Lift W.hom) (i:W ⟶ U),
      z.res i = x ∧ (i ≫ f) = (i ≫ g):= by
  let d:_ ⟶ pullback V.hom V.hom:= pullback.lift (𝟙 _) (𝟙 _) rfl
  have hd:P d:= by
    apply P.of_postcomp (W':= P) d (pullback.fst _ _)
      (MorphismProperty.pullback_fst _ _ V.prop)
    simpa [d,pullback.lift_fst] using P.id_mem V.left
  let a:= pullback.lift f.left g.left (f.w.trans g.w.symm)
  let W:OverChart P X :=
    ⟨_,(pullback.fst a d ≫ U.hom),
      P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ hd) U.prop⟩
  let i:W ⟶ U:= ⟨pullback.fst a d,rfl⟩
  have hx:(x.hom ≫ a) = (((x.hom ≫ f.left)) ≫ d):= by
    apply pullback.hom_ext
    · simp [a,d,pullback.lift_fst]
    · simp [a,d,pullback.lift_snd]
      exact congrArg OverPoint.Lift.hom h.symm
  refine ⟨W,⟨pullback.lift _ _ hx,
    by simp [W,pullback.lift_fst_assoc]⟩,i,OverPoint.Lift.ext (pullback.lift_fst ..),OverChart.ext _ _ ?_⟩
  change (pullback.fst a d ≫ f.left) = (_ ≫ g.left)
  trans pullback.snd a d
  · simpa [a,d,pullback.lift_fst] using
      (pullback.condition_assoc (f:= a) (g:= d) (pullback.fst _ _))
  · symm
    simpa [a,d,pullback.lift_snd] using
      (pullback.condition_assoc (f:= a) (g:= d) (pullback.snd _ _))
public abbrev OverSite (P:MorphismProperty C) [P.IsMultiplicative] [P.IsStableUnderBaseChange]
    [P.HasOfPostcompProperty P] (Z:ι→ C) (X:C):Site where
  Obj:= OverChart P X
  pt:= OverPoint Z X
  ptOver U p:= p.Lift U.hom
  map f _ x:= x.res f
  map_id _ _:= OverPoint.Lift.ext (Category.comp_id _)
  map_comp f g _ _:= OverPoint.Lift.ext (Category.assoc _ f.left g.left).symm
  inhabited p:= ⟨⟨X,𝟙 _,P.id_mem _⟩,⟨⟨p.hom,Category.comp_id _⟩⟩⟩
  refine_pair {p U V} x y:= by
    let W:OverChart P X :=
      ⟨_,(pullback.fst U.hom V.hom ≫ U.hom),
        P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ V.prop) U.prop⟩
    exact ⟨W,⟨pullback.lift x.hom y.hom (x.fac.trans y.fac.symm),by simp [W,pullback.lift_fst_assoc]⟩,
      ⟨pullback.fst ..,rfl⟩,⟨pullback.snd ..,pullback.condition.symm⟩,
      OverPoint.Lift.ext (pullback.lift_fst ..),OverPoint.Lift.ext (pullback.lift_snd ..)⟩
  refine_eq f g _ x h:= OverPoint.refineEqual f g x h
end OAT
end
end

-- Curves.Paths.TWordsTopology
section
section
noncomputable section
namespace OAT.Curves.Series
variable {α β R S:Type*} {b c:Bound} {n:ℕ}
variable {Y:Type*} [TopologicalSpace Y]
section
variable [TopologicalSpace R]
public instance:TopologicalSpace (Series R α b):= .induced coeff inferInstance
public def coeffHomeomorph:Series R α b ≃ₜ (BWord α b→ R) where
  __:= coeffEquiv
  continuous_toFun:= continuous_induced_dom
  continuous_invFun:= continuous_induced_rng.mpr continuous_id
theorem continuous_coeff:Continuous (coeff:Series R α b→ _) :=
  continuous_induced_dom
theorem continuous_get [Zero R] (l:List α) :
    Continuous (fun f:Series R α b => f l):= by
  by_cases h:b.Allows l.length
  · simp only [get,dif_pos h]
    exact (continuous_apply _).comp continuous_coeff
  · simp only [apply_long _ h]; exact continuous_const
theorem continuous_iff [Zero R] {f:Y→ Series R α b} :
    Continuous f ↔ ∀ l:List α,b.Allows l.length→ Continuous (fun y => f y l):= by
  refine ⟨fun h l _ => (continuous_get l).comp h,
    fun h => continuous_induced_rng.mpr (continuous_pi fun w => ?_)⟩
  simpa [Function.comp_def] using h w w.isLe
public instance [T2Space R]:T2Space (Series R α b) :=
  coeffHomeomorph.symm.t2Space
public instance [CompactSpace R]:CompactSpace (Series R α b) :=
  coeffHomeomorph.symm.compactSpace
public instance [TotallyDisconnectedSpace R]:TotallyDisconnectedSpace (Series R α b) :=
  coeffHomeomorph.symm.totallyDisconnectedSpace
public instance [DiscreteTopology R] [Finite α]:DiscreteTopology (TWords R α n) :=
  coeffHomeomorph.symm.discreteTopology
public instance [Add R] [ContinuousAdd R]:ContinuousAdd (Series R α b) where
  continuous_add:= continuous_induced_rng.mpr
    ((continuous_coeff.comp continuous_fst).add (continuous_coeff.comp continuous_snd))
public instance [Neg R] [ContinuousNeg R]:ContinuousNeg (Series R α b) where
  continuous_neg:= continuous_induced_rng.mpr continuous_coeff.neg
public instance [AddCommGroup R] [IsTopologicalAddGroup R] :
    IsTopologicalAddGroup (Series R α b):= ⟨⟩
public instance [TopologicalSpace S] [SMul S R] [ContinuousSMul S R] :
    ContinuousSMul S (Series R α b) where
  continuous_smul:= continuous_induced_rng.mpr
    (continuous_fst.smul (continuous_coeff.comp continuous_snd))
public instance [SMul S R] [ContinuousConstSMul S R] :
    ContinuousConstSMul S (Series R α b) where
  continuous_const_smul s:= continuous_induced_rng.mpr (continuous_coeff.const_smul s)
public instance [Semiring R] [IsTopologicalSemiring R] :
    IsTopologicalSemiring (Series R α b) where
  continuous_mul:= by
    refine continuous_iff.mpr fun l h => ?_
    simp only [mul_apply _ _ h]
    exact continuous_finset_sum _ fun p _ => ((continuous_get p.1).comp continuous_fst).mul ((continuous_get p.2).comp continuous_snd)
public instance [Ring R] [IsTopologicalRing R] :
    IsTopologicalRing (Series R α b):= ⟨⟩
theorem continuous_of :
    Continuous (of:(List α→ R)→ Series R α b) :=
  continuous_induced_rng.mpr (continuous_pi fun w => continuous_apply w.val)
theorem continuous_aug [CommSemiring R] :
    Continuous (aug:Series R α b→ R):= continuous_get []
theorem continuous_trunc [CommSemiring R] (h:b ≤ c) :
    Continuous (trunc h:Series R α c→ _):= continuous_iff.mpr fun l hl => by
  simp only [trunc_apply _ _ hl]
  exact continuous_get _
theorem continuous_map [Semiring R] [Semiring S] [TopologicalSpace S]
    {φ:R →+* S} (h:Continuous φ):Continuous (map φ:Series R α b→ _):= by
  rw [continuous_iff]; intro l _
  simp only [map_apply]
  exact h.comp (continuous_get _)
theorem continuous_iff_trunc [CommSemiring R] {f:Y→ Series R α b} :
    Continuous f ↔ ∀ n (h:Bound.fin n ≤ b),Continuous (fun y => trunc h (f y)):= by
  refine ⟨fun hf _ h => (continuous_trunc h).comp hf,fun hf =>
    continuous_iff.mpr fun l hl => ?_⟩
  simpa [Function.comp_def] using
    (continuous_get l).comp (hf _ (Bound.fin_le.mpr hl))
theorem continuous_linear_family [Semiring R] [Finite α]
    {M:Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M]
    {f:Y→ TWords R α n} (hf:Continuous f)
    (g:Y→ TWords R α n →ₗ[R] M)
    (hg:∀ l:List α,l.length ≤ n→ Continuous (fun y => g y (W l))) :
    Continuous (fun y => g y (f y)):= by
  have he y:g y (f y) = ∑ w:Word α n,f y w • g y (W w):= by
    conv_lhs => rw [← sum_W (f y)]
    simp only [map_sum,map_smul]
  simp only [he]
  exact continuous_finsetSum _ fun w _ => ((continuous_get _).comp hf).smul (hg _ w.isLe)
theorem continuous_linear [Semiring R] [Finite α]
    {M:Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M] (g:TWords R α n →ₗ[R] M) :
    Continuous g:= continuous_linear_family continuous_id (fun _ => g) (by intros; fun_prop)
theorem continuous_eval_family [CommSemiring R] [Finite α]
    [Semiring S] [Algebra R S] [TopologicalSpace S] [IsTopologicalSemiring S]
    [ContinuousSMul R S]
    {f:Y→ TWords R α n} (hf:Continuous f)
    {x:Y→ α→ S} (hx:Continuous x)
    (hz:∀ y (l:List α),n < l.length→ (l.map (x y)).prod = 0) :
    Continuous (fun y => eval (x y) (hz y) (f y)):= by
  refine continuous_linear_family hf (fun y => (eval (x y) (hz y)).toLinearMap) ?_
  intro l _
  simp only [AlgHom.toLinearMap_apply,eval_W]
  fun_prop
theorem continuous_subst [CommSemiring R] [IsTopologicalSemiring R] [Finite α]
    {f:Y→ Series R α b} (hf:Continuous f)
    {x:Y→ α→ Series R β b} (hx:Continuous x)
    (hz:∀ y i,aug (x y i) = 0) :
    Continuous (fun y => subst (x y) (hz y) (f y)):= by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [trunc_subst,subst_fin]
  exact continuous_eval_family ((continuous_trunc _).comp hf)
    (continuous_pi fun i => (continuous_trunc _).comp ((continuous_apply i).comp hx)) _
section
variable [CommRing R] [IsTopologicalRing R]
theorem continuous_inverse_of_aug_one {f:Y→ Series R α b} (hf:Continuous f)
    (ha:∀ y,aug (f y) = 1):Continuous (fun y => Ring.inverse (f y)):= by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp [inverse_eq_sum,ha]
  exact continuous_finset_sum _ fun i _ => (continuous_const.sub ((continuous_trunc h).comp hf)).pow i
public instance:IsTopologicalGroup (principal R α b) where
  continuous_inv:= continuous_induced_rng.mpr
    (continuous_inverse_of_aug_one continuous_subtype_val (fun y => y.property))
end
public instance [CommRing R] [CompactSpace R] [T2Space R]:CompactSpace (principal R α b) :=
  isCompact_iff_compactSpace.mp (isClosed_eq continuous_aug continuous_const).isCompact
end
public instance [UniformSpace R]:UniformSpace (Series R α b) :=
  UniformSpace.comap coeff inferInstance
public instance [UniformSpace R] [CompleteSpace R]:CompleteSpace (Series R α b):= by
  apply IsUniformInducing.completeSpace
    (f:= (coeff:Series R α b→ _)) ⟨rfl⟩
  change IsComplete (Set.range (coeffEquiv:Series R α b ≃ _))
  rw [Set.range_eq_univ.mpr coeffEquiv.surjective]
  exact isClosed_univ.isComplete
end OAT.Curves.Series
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
variable {X Y Z:Scheme.{u}}
variable {A B R S:Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
lemma Scheme.Hom.comp_appTop_apply (f:X ⟶ Y) (g:Y ⟶ Z) (z:Γ(Z,⊤)) :
    ((f ≫ g)).appTop z = f.appTop (g.appTop z):= rfl
lemma Scheme.Hom.id_appTop_apply (x:Γ(X,⊤)) :
    (𝟙 X :).appTop x = x:= rfl
namespace Sp
@[simp] lemma appTop_map_global (f:R →+* S) (r:R) :
    (map f).appTop (global r) = global (f r) :=
  ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm r
@[simp] lemma global_symm_appTop_map (f:R →+* S) (x:Γ(Sp R,⊤)) :
    global.symm ((map f).appTop x) = f (global.symm x) :=
  ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) x
public def adj:(X ⟶ Sp R) ≃ (R →+* Γ(X,⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X:= CommRingCat.of R) (Y:= Γ(X,⊤))
lemma adj_apply (f:X ⟶ Sp R) (r:R):adj f r = f.appTop (global r):= rfl
lemma adj_symm_eq (f:R →+* Γ(X,⊤)) :
    adj.symm f = (X.toSpecΓ ≫ map f):= rfl
@[simp] lemma adj_id (r:R):adj (𝟙 (Sp R)) r = global r:= rfl
@[simp] lemma adj_symm_appTop (f:R →+* Γ(X,⊤)) (r:R) :
    (adj.symm f).appTop (global r) = f r:= by
  rw [← adj_apply,Equiv.apply_symm_apply]
@[simp] lemma adj_map (f:R →+* S) (r:R) :
    adj (map f) r = global (f r):= by
  rw [adj_apply,appTop_map_global]
lemma adj_comp (f:X ⟶ Y) (g:Y ⟶ Sp R) (r:R) :
    adj ((f ≫ g)) r = f.appTop (adj g r):= rfl
@[simp] lemma adj_comp_map (f:X ⟶ Sp S) (g:R →+* S) (r:R) :
    adj ((f ≫ map g)) r = adj f (g r):= by
  rw [adj_comp,adj_map,adj_apply]
@[simp] lemma adj_toSpecΓ :
    adj (R:= Γ(X,⊤)) X.toSpecΓ = RingHom.id _:= by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply,adj_symm_eq,map_id]
  exact (Category.comp_id X.toSpecΓ).symm
lemma adj_pre (f:Sp S ⟶ Sp R) (r:R) :
    adj f r = global (pre f r):= by
  rw [← adj_map,map_pre]
end Sp
namespace Scheme.pt
public def evalΓ (x:X.pt A):Γ(X,⊤) →+* A :=
  Sp.global.symm.toRingHom.comp x.hom.appTop.hom
lemma evalΓ_def (x:X.pt A) (s:Γ(X,⊤)) :
    x.evalΓ s = Sp.global.symm (x.hom.appTop s):= rfl
lemma global_evalΓ (x:X.pt A) (s:Γ(X,⊤)) :
    Sp.global (x.evalΓ s) = x.hom.appTop s :=
  Sp.global.apply_symm_apply _
@[simp] lemma evalΓ_map (x:X.pt A) (f:A →+* B) (s:Γ(X,⊤)) :
    (x.map f).evalΓ s = f (x.evalΓ s) :=
  Sp.global_symm_appTop_map f (x.hom.appTop s)
lemma evalΓ_pt (f:X ⟶ Y) (x:X.pt A) (s:Γ(Y,⊤)) :
    (f.pt x).evalΓ s = x.evalΓ (f.appTop s):= rfl
@[simp] lemma evalΓ_global (x:(Sp R).pt A) (r:R) :
    x.evalΓ (Sp.global r) = x.toRingHom r:= by
  rw [evalΓ_def,← Sp.adj_apply,Sp.adj_pre,RingEquiv.symm_apply_apply]
  rfl
@[simp] lemma evalΓ_adj (x:X.pt A) (f:X ⟶ Sp R) (r:R) :
    x.evalΓ (Sp.adj f r) = (f.pt x).toRingHom r:= by
  rw [Sp.adj_apply,← evalΓ_pt,evalΓ_global]
@[simp] lemma toRingHom_pt_toSpecΓ (x:X.pt A) :
    toRingHom (R:= Γ(X,⊤)) (X.toSpecΓ.pt x) = x.evalΓ:= by
  ext s
  rw [← evalΓ_adj,Sp.adj_toSpecΓ,RingHom.id_apply]
variable [IsLocalRing A]
@[simp] lemma evalΓ_ptOs (x:X) (s:Γ(X,⊤)) :
    (X.ptOs x).evalΓ s = X.germOs ⊤ x trivial s:= by
  rw [← toRingHom_pt_toSpecΓ]
  exact (Hom.spCoord_apply (R:= Γ(X,⊤)) X.toSpecΓ s x).symm.trans
    (Hom.spCoord_toSpecΓ s x)
lemma evalOs'_germOs_top (x:X.pt A) (y:X) (h:x.support = y) (s:Γ(X,⊤)) :
    x.evalOs' y h (X.germOs ⊤ y trivial s) = x.evalΓ s:= by
  rw [← evalΓ_ptOs,← evalΓ_map,ptOs_map_evalOs']
lemma evalOs_germOs_top (x:X.pt A) (s:Γ(X,⊤)) :
    x.evalOs (X.germOs ⊤ _ trivial s) = x.evalΓ s :=
  x.evalOs'_germOs_top _ rfl _
lemma eval_rawOf_top (x:X.pt A) (s:Γ(X,⊤)) :
    x.eval (X.rawOf ⊤ s) = x.evalΓ s:= by
  rw [eval_def,X.rawOf_apply s trivial,evalOs_germOs_top]
lemma support_basicOpen_iff_evalΓ (x:X.pt A) (s:Γ(X,⊤)) :
    x.support ∈ X.basicOpen s ↔ IsUnit (x.evalΓ s):= by
  rw [← x.evalOs_germOs_top,isUnit_map_iff]
  exact X.mem_basicOpen_top _ _
end Scheme.pt
lemma Scheme.Hom.germOs_adj (f:X ⟶ Sp R) (r:R) (x:X) :
    X.germOs ⊤ x trivial (Sp.adj f r) = f.spCoord r x:= by
  rw [← pt.evalΓ_ptOs,pt.evalΓ_adj,spCoord_apply]
lemma Scheme.Hom.rawOf_adj (f:X ⟶ Sp R) (r:R) :
    X.rawOf ⊤ (Sp.adj f r) = f.spCoord r:= by
  funext x
  rw [X.rawOf_apply (Sp.adj f r) trivial,germOs_adj]
lemma Scheme.ext_evalΓ_local {s t:Γ(X,⊤)}
    (h:∀ {A:Type u} [CommRing A] [IsLocalRing A] (x:X.pt A),
      x.evalΓ s = x.evalΓ t):s = t:= by
  apply X.germOs_ext
  intro x _
  rw [← Scheme.pt.evalΓ_ptOs,h,Scheme.pt.evalΓ_ptOs]
namespace Scheme.Hom
public def unitMap (f:X ⟶ Y):(Γ(Y,⊤))ˣ →* (Γ(X,⊤))ˣ :=
  Units.map f.appTop.hom.toMonoidHom
@[simp] lemma val_unitMap (f:X ⟶ Y) (u:(Γ(Y,⊤))ˣ) :
    ↑(f.unitMap u) = f.appTop ↑u:= rfl
@[simp] lemma id_unitMap (u:(Γ(X,⊤))ˣ) :
    (𝟙 X :).unitMap u = u:= rfl
@[simp] lemma comp_unitMap (f:X ⟶ Y) (g:Y ⟶ Z) (u:(Γ(Z,⊤))ˣ) :
    ((f ≫ g)).unitMap u = f.unitMap (g.unitMap u):= rfl
end Scheme.Hom
namespace Scheme.pt
public def evalUnit (x:X.pt A):(Γ(X,⊤))ˣ →* Aˣ :=
  Units.map x.evalΓ.toMonoidHom
@[simp] lemma val_evalUnit (x:X.pt A) (u:(Γ(X,⊤))ˣ) :
    (x.evalUnit u:A) = x.evalΓ ↑u:= rfl
@[simp] lemma evalUnit_map (x:X.pt A) (f:A →+* B) (u:(Γ(X,⊤))ˣ) :
    (x.map f).evalUnit u = Units.map f.toMonoidHom (x.evalUnit u) :=
  Units.ext (evalΓ_map x f ↑u)
lemma evalUnit_pt (f:X ⟶ Y) (x:X.pt A) (u:(Γ(Y,⊤))ˣ) :
    (f.pt x).evalUnit u = x.evalUnit (f.unitMap u):= rfl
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
namespace OAT.OverPoint
universe u
variable {C:Type u} [Category.{0} C]
variable {ι:Type u} {A:ι→ C} {X Y Z:C}
variable (x:OverPoint A X)
theorem push_eq_iff (f g:X ⟶ Y) :
    x.push f = x.push g ↔ (x.hom ≫ f) = (x.hom ≫ g):= by
  simp [push]
public abbrev taut (f:X ⟶ Y):(x.push f).Lift f:= ⟨x.hom,rfl⟩
namespace Lift
variable {x} {f:Y ⟶ X} (t:x.Lift f)
public abbrev up:OverPoint A Y:= ⟨x.idx,t.hom⟩
@[simp] lemma push_up:t.up.push f = x:= congrArg (OverPoint.mk x.idx) t.fac
@[simp] lemma hom_taut (y:OverPoint A Y):(y.taut f).hom = y.hom:= rfl
@[simp] lemma up_taut (y:OverPoint A Y):(y.taut f).up = y:= rfl
public def induction {motive:(x:OverPoint A X)→ (t:x.Lift f)→ Sort*}
    (taut:∀ y:OverPoint A Y,motive _ (y.taut f))
    (x:OverPoint A X) (t:x.Lift f):motive x t:= by
  cases x with | mk Ω hom =>
  cases t with | mk g fac =>
  change A Ω ⟶ Y at g
  change (g ≫ f) = hom at fac
  subst hom
  exact taut ⟨Ω,g⟩
public def sigmaEquiv (f:Y ⟶ X):(Σ x:OverPoint A X,Lift x f) ≃ OverPoint A Y where
  toFun p:= p.2.up
  invFun y:= ⟨_,y.taut f⟩
  left_inv:= by
    rintro ⟨x,t⟩
    induction x,t using Lift.induction with | taut y => rfl
  right_inv _:= rfl
lemma up_injective:Function.Injective (up (x:= x) (f:= f)):= by
  intro t s h
  exact Sigma.mk.inj_iff.mp ((sigmaEquiv f).injective (a₁:= ⟨_,t⟩) (a₂:= ⟨_,s⟩) h)
    |>.2 |> eq_of_heq
public instance [Mono f]:Subsingleton (x.Lift f) :=
  ⟨fun t s => Lift.ext ((cancel_mono f).mp (t.fac.trans s.fac.symm))⟩
public def post (g:Y ⟶ Z) {i:Z ⟶ X} (w:(g ≫ i) = f):x.Lift i where
  hom:= (t.hom ≫ g)
  fac:= by rw [Category.assoc,w,t.fac]
@[simp] lemma hom_post (g:Y ⟶ Z) {i:Z ⟶ X} (w:(g ≫ i) = f) :
    (t.post g w).hom = (t.hom ≫ g):= rfl
@[simp] lemma up_post (g:Y ⟶ Z) {i:Z ⟶ X} (w:(g ≫ i) = f) :
    (t.post g w).up = t.up.push g:= rfl
variable {W:C} {i:Y ⟶ Z} {g:X ⟶ W} {p:Z ⟶ W}
public def map (w:CommSq i f p g):(x.push g).Lift p where
  hom:= (t.hom ≫ i)
  fac:= by rw [Category.assoc,w.w,t.fac_assoc,push_hom]
@[simp] lemma hom_map (w:CommSq i f p g):(t.map w).hom = (t.hom ≫ i):= rfl
@[simp] lemma up_map (w:CommSq i f p g):(t.map w).up = t.up.push i:= rfl
lemma map_bijective (h:IsPullback i f p g) :
    Function.Bijective (fun t:x.Lift f => t.map h.toCommSq):= by
  constructor
  · intro t s e
    exact Lift.ext (h.hom_ext (congrArg Lift.hom e) (by simp))
  · intro s
    obtain ⟨l,h₁,h₂⟩:= h.exists_lift s.hom x.hom s.fac
    exact ⟨⟨l,h₂⟩,Lift.ext h₁⟩
public def equiv (x:OverPoint A X) (h:IsPullback i f p g):x.Lift f ≃ (x.push g).Lift p :=
  Equiv.ofBijective _ (map_bijective h)
@[simp] lemma equiv_apply (h:IsPullback i f p g) :
    equiv _ h t = t.map h.toCommSq:= rfl
end Lift
end OAT.OverPoint
end
end
end

-- Groups.RSys.Defs
section
section
noncomputable section
namespace OAT.Groups
open Matrix
open Function (Injective Surjective)
section
variable {R n:Type*} [CommSemiring R] [Fintype n]
public def MatStable (A:Matrix n n R) (S:Submodule R (n→ R)):Prop :=
  ∀ ⦃v⦄,v ∈ S→ A *ᵥ v ∈ S
lemma matStable_iff (A:Matrix n n R) (S:Submodule R (n→ R)) :
    MatStable A S ↔ S ∈ Module.End.invtSubmodule A.mulVecLin:= Iff.rfl
end
public structure RSys (K:IntermediateField ℚ ℂ) (I:Type*) (n:Type)
    [DecidableEq n] [Fintype n] where
  P:GL n ℂ
  T:I→ GL n ℂ
theorem _root_.OAT.Groups.RSys.ext_iff.{_su0} {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} {inst:DecidableEq.{1} n} {inst_1:Fintype.{0} n} {x y:OAT.Groups.RSys.{_su0} K I n}:Eq.{_su0 + 1} x y ↔ Eq.{1} (OAT.Groups.RSys.P.{_su0} x) (OAT.Groups.RSys.P.{_su0} y) ∧ Eq.{_su0 + 1} (OAT.Groups.RSys.T.{_su0} x) (OAT.Groups.RSys.T.{_su0} y):= by cases x; cases y; simp
theorem _root_.OAT.Groups.RSys.ext.{_su0} {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} {inst:DecidableEq.{1} n} {inst_1:Fintype.{0} n} {x y:OAT.Groups.RSys.{_su0} K I n}:Eq.{1} (OAT.Groups.RSys.P.{_su0} x) (OAT.Groups.RSys.P.{_su0} y)→ Eq.{_su0 + 1} (OAT.Groups.RSys.T.{_su0} x) (OAT.Groups.RSys.T.{_su0} y)→ Eq.{_su0 + 1} x y:= by cases x; cases y; intros; simp_all
namespace RSys
variable {K:IntermediateField ℚ ℂ} {I:Type*}
variable {n m:Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X:RSys K I n) (Y:RSys K I m)
public def dR (f:Matrix m n ℂ):Matrix m n ℂ :=
  Y.P.val * f * (X.P⁻¹).val
public structure IsHom (f:Matrix m n ℂ):Prop where
  rat:IsRationalPoint ℚ f
  rat_dR:IsRationalPoint K (X.dR Y f)
  comm (i:I):f * (X.T i).val = (Y.T i).val * f
public def dRSub (S:Submodule ℂ (n→ ℂ)):Submodule ℂ (n→ ℂ) :=
  S.map X.P.val.mulVecLin
public structure IsSub (S:Submodule ℂ (n→ ℂ)):Prop where
  defined:DefinedOver ℚ (SetLike.coe S)
  defined_dR:DefinedOver K (SetLike.coe (X.dRSub S))
  stable (i:I):MatStable (X.T i).val S
public def Subquotient:Prop :=
  ∃ (u:FI) (Z:RSys K I u) (i:Matrix m u ℂ) (p:Matrix n u ℂ),
    Z.IsHom Y i ∧ Injective i.mulVec ∧ Z.IsHom X p ∧ Surjective p.mulVec
variable (K I n) in
public def trivialSys:RSys K I n where
  P:= 1
  T _:= 1
@[simp] theorem _root_.OAT.Groups.RSys.trivialSys_P.{_su0}:∀ (K:IntermediateField.{0,0} ℚ ℂ) (I:Type _su0) (n:Type) [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n],Eq.{1} (OAT.Groups.RSys.P.{_su0} (OAT.Groups.RSys.trivialSys.{_su0} K I n)) 1:= by intros; rfl
@[simp] theorem _root_.OAT.Groups.RSys.trivialSys_T.{_su0}:∀ (K:IntermediateField.{0,0} ℚ ℂ) (I:Type _su0) (n:Type) [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] (x:I),Eq.{1} (OAT.Groups.RSys.T.{_su0} (OAT.Groups.RSys.trivialSys.{_su0} K I n) x) 1:= by intros; rfl
variable (K I) in
public def unit:RSys K I Unit where
  P:= 1
  T _:= 1
@[simp] theorem _root_.OAT.Groups.RSys.unit_P.{_su0}:∀ (K:IntermediateField.{0,0} ℚ ℂ) (I:Type _su0),Eq.{1} (OAT.Groups.RSys.P.{_su0} (OAT.Groups.RSys.unit.{_su0} K I)) 1:= by intros; rfl
@[simp] theorem _root_.OAT.Groups.RSys.unit_T.{_su0}:∀ (K:IntermediateField.{0,0} ℚ ℂ) (I:Type _su0) (x:I),Eq.{1} (OAT.Groups.RSys.T.{_su0} (OAT.Groups.RSys.unit.{_su0} K I) x) 1:= by intros; rfl
public def sum:RSys K I (n ⊕ m) where
  P:= glSum (X.P,Y.P)
  T i:= glSum (X.T i,Y.T i)
@[simp] theorem _root_.OAT.Groups.RSys.sum_T.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n m:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] [inst_2:DecidableEq.{1} m] [inst_3:Fintype.{0} m] (X:OAT.Groups.RSys.{_su0} K I n) (Y:OAT.Groups.RSys.{_su0} K I m) (i:I),Eq.{1} (OAT.Groups.RSys.T.{_su0} (OAT.Groups.RSys.sum.{_su0} X Y) i) (OAT.Groups.glSum.{0,0,0} (Prod.mk.{0,0} (OAT.Groups.RSys.T.{_su0} X i) (OAT.Groups.RSys.T.{_su0} Y i))):= by intros; rfl
@[simp] theorem _root_.OAT.Groups.RSys.sum_P.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n m:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] [inst_2:DecidableEq.{1} m] [inst_3:Fintype.{0} m] (X:OAT.Groups.RSys.{_su0} K I n) (Y:OAT.Groups.RSys.{_su0} K I m),Eq.{1} (OAT.Groups.RSys.P.{_su0} (OAT.Groups.RSys.sum.{_su0} X Y)) (OAT.Groups.glSum.{0,0,0} (Prod.mk.{0,0} (OAT.Groups.RSys.P.{_su0} X) (OAT.Groups.RSys.P.{_su0} Y))):= by intros; rfl
public def tens:RSys K I (n × m) where
  P:= glTens (X.P,Y.P)
  T i:= glTens (X.T i,Y.T i)
@[simp] theorem _root_.OAT.Groups.RSys.tens_T.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n m:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] [inst_2:DecidableEq.{1} m] [inst_3:Fintype.{0} m] (X:OAT.Groups.RSys.{_su0} K I n) (Y:OAT.Groups.RSys.{_su0} K I m) (i:I),Eq.{1} (OAT.Groups.RSys.T.{_su0} (OAT.Groups.RSys.tens.{_su0} X Y) i) (OAT.Groups.glTens.{0,0,0} (Prod.mk.{0,0} (OAT.Groups.RSys.T.{_su0} X i) (OAT.Groups.RSys.T.{_su0} Y i))):= by intros; rfl
@[simp] theorem _root_.OAT.Groups.RSys.tens_P.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n m:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] [inst_2:DecidableEq.{1} m] [inst_3:Fintype.{0} m] (X:OAT.Groups.RSys.{_su0} K I n) (Y:OAT.Groups.RSys.{_su0} K I m),Eq.{1} (OAT.Groups.RSys.P.{_su0} (OAT.Groups.RSys.tens.{_su0} X Y)) (OAT.Groups.glTens.{0,0,0} (Prod.mk.{0,0} (OAT.Groups.RSys.P.{_su0} X) (OAT.Groups.RSys.P.{_su0} Y))):= by intros; rfl
public def dual:RSys K I n where
  P:= glDual X.P
  T i:= glDual (X.T i)
@[simp] theorem _root_.OAT.Groups.RSys.dual_P.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] (X:OAT.Groups.RSys.{_su0} K I n),Eq.{1} (OAT.Groups.RSys.P.{_su0} (OAT.Groups.RSys.dual.{_su0} X)) (OAT.Groups.glDual.{0,0} (OAT.Groups.RSys.P.{_su0} X)):= by intros; rfl
@[simp] theorem _root_.OAT.Groups.RSys.dual_T.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] (X:OAT.Groups.RSys.{_su0} K I n) (i:I),Eq.{1} (OAT.Groups.RSys.T.{_su0} (OAT.Groups.RSys.dual.{_su0} X) i) (OAT.Groups.glDual.{0,0} (OAT.Groups.RSys.T.{_su0} X i)):= by intros; rfl
public def eval (e:TensorExpr):RSys K I (e.idx n) where
  P:= e.eval X.P
  T i:= e.eval (X.T i)
@[simp] theorem _root_.OAT.Groups.RSys.eval_T.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] (X:OAT.Groups.RSys.{_su0} K I n) (e:OAT.Groups.TensorExpr) (i:I),Eq.{1} (OAT.Groups.RSys.T.{_su0} (OAT.Groups.RSys.eval.{_su0} X e) i) ((OAT.Groups.TensorExpr.eval.{0} e) (OAT.Groups.RSys.T.{_su0} X i)):= by intros; rfl
@[simp] theorem _root_.OAT.Groups.RSys.eval_P.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] (X:OAT.Groups.RSys.{_su0} K I n) (e:OAT.Groups.TensorExpr),Eq.{1} (OAT.Groups.RSys.P.{_su0} (OAT.Groups.RSys.eval.{_su0} X e)) ((OAT.Groups.TensorExpr.eval.{0} e) (OAT.Groups.RSys.P.{_su0} X)):= by intros; rfl
lemma eval_x:X.eval .x = X:= rfl
lemma eval_one:X.eval .one = unit K I:= rfl
lemma eval_plus (e f:TensorExpr) :
    X.eval (e.plus f) = (X.eval e).sum (X.eval f):= rfl
lemma eval_tens (e f:TensorExpr) :
    X.eval (e.tens f) = (X.eval e).tens (X.eval f):= rfl
lemma eval_dual (e:TensorExpr) :
    X.eval e.dual = (X.eval e).dual:= rfl
public def GeneratedBy:Prop :=
  ∃ e:TensorExpr,X.Subquotient (Y.eval e)
public def reindex (e:n ≃ m):RSys K I m where
  P:= glReindex e X.P
  T i:= glReindex e (X.T i)
@[simp] theorem _root_.OAT.Groups.RSys.reindex_T.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n m:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] [inst_2:DecidableEq.{1} m] [inst_3:Fintype.{0} m] (X:OAT.Groups.RSys.{_su0} K I n) (e:Equiv.{1,1} n m) (i:I),Eq.{1} (OAT.Groups.RSys.T.{_su0} (OAT.Groups.RSys.reindex.{_su0} X e) i) ((OAT.Groups.glReindex.{0,0,0} e) (OAT.Groups.RSys.T.{_su0} X i)):= by intros; rfl
@[simp] theorem _root_.OAT.Groups.RSys.reindex_P.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n m:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] [inst_2:DecidableEq.{1} m] [inst_3:Fintype.{0} m] (X:OAT.Groups.RSys.{_su0} K I n) (e:Equiv.{1,1} n m),Eq.{1} (OAT.Groups.RSys.P.{_su0} (OAT.Groups.RSys.reindex.{_su0} X e)) ((OAT.Groups.glReindex.{0,0,0} e) (OAT.Groups.RSys.P.{_su0} X)):= by intros; rfl
public def changeFrames (b d:GL n ℂ):RSys K I n where
  P:= d * X.P * b⁻¹
  T i:= b * X.T i * b⁻¹
@[simp] theorem _root_.OAT.Groups.RSys.changeFrames_T.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] (X:OAT.Groups.RSys.{_su0} K I n) (b d:Matrix.GeneralLinearGroup.{0,0} n ℂ) (i:I),Eq.{1} (OAT.Groups.RSys.T.{_su0} (OAT.Groups.RSys.changeFrames.{_su0} X b d) i) (HMul.hMul.{0,0,0} (HMul.hMul.{0,0,0} b (OAT.Groups.RSys.T.{_su0} X i)) (Inv.inv.{0} b)):= by intros; rfl
@[simp] theorem _root_.OAT.Groups.RSys.changeFrames_P.{_su0}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] (X:OAT.Groups.RSys.{_su0} K I n) (b d:Matrix.GeneralLinearGroup.{0,0} n ℂ),Eq.{1} (OAT.Groups.RSys.P.{_su0} (OAT.Groups.RSys.changeFrames.{_su0} X b d)) (HMul.hMul.{0,0,0} (HMul.hMul.{0,0,0} d (OAT.Groups.RSys.P.{_su0} X)) (Inv.inv.{0} b)):= by intros; rfl
public def restrict (L:IntermediateField ℚ ℂ) {J:Type*} (r:J→ I):RSys L J n where
  P:= X.P
  T j:= X.T (r j)
@[simp] theorem _root_.OAT.Groups.RSys.restrict_P.{_su0,_su1}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] (X:OAT.Groups.RSys.{_su0} K I n) (L:IntermediateField.{0,0} ℚ ℂ) {J:Type _su1} (r:J→ I),Eq.{1} (OAT.Groups.RSys.P.{_su1} (OAT.Groups.RSys.restrict.{_su0,_su1} X L r)) (OAT.Groups.RSys.P.{_su0} X):= by intros; rfl
@[simp] theorem _root_.OAT.Groups.RSys.restrict_T.{_su0,_su1}:∀ {K:IntermediateField.{0,0} ℚ ℂ} {I:Type _su0} {n:Type} [inst:DecidableEq.{1} n] [inst_1:Fintype.{0} n] (X:OAT.Groups.RSys.{_su0} K I n) (L:IntermediateField.{0,0} ℚ ℂ) {J:Type _su1} (r:J→ I) (j:J),Eq.{1} (OAT.Groups.RSys.T.{_su1} (OAT.Groups.RSys.restrict.{_su0,_su1} X L r) j) (OAT.Groups.RSys.T.{_su0} X (r j)):= by intros; rfl
variable (K I) in
public abbrev Pred :=
  ∀ ⦃a:Type⦄ [DecidableEq a] [Fintype a],RSys K I a→ Prop
public structure Pred.TensorClosed (p:Pred K I):Prop where
  unit:p (unit K I)
  sum ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄:p A→ p B→ p (A.sum B)
  tens ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄:p A→ p B→ p (A.tens B)
  dual ⦃a:Type⦄ [DecidableEq a] [Fintype a] ⦃A:RSys K I a⦄:p A→ p A.dual
  subquotient ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄:p B→ A.Subquotient B→ p A
public inductive Pred.Generate (p:Pred K I):Pred K I where
  | of ⦃a:Type⦄ [DecidableEq a] [Fintype a] ⦃A:RSys K I a⦄:p A→ p.Generate A
  | unit:p.Generate (unit K I)
  | sum ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄ :
    p.Generate A→ p.Generate B→ p.Generate (A.sum B)
  | tens ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄ :
    p.Generate A→ p.Generate B→ p.Generate (A.tens B)
  | dual ⦃a:Type⦄ [DecidableEq a] [Fintype a] ⦃A:RSys K I a⦄ :
    p.Generate A→ p.Generate A.dual
  | subquotient ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄ :
    p.Generate B→ A.Subquotient B→ p.Generate A
namespace Pred
variable {X Y}
lemma tensorClosed_generate (p:Pred K I):p.Generate.TensorClosed where
  unit:= .unit
  sum:= .sum
  tens:= .tens
  dual:= .dual
  subquotient:= .subquotient
variable {p q:Pred K I}
lemma le_generate (p:Pred K I):p ≤ p.Generate :=
  fun _ _ _ _ h => Generate.of h
lemma generate_le (h:p ≤ q) (hq:q.TensorClosed):p.Generate ≤ q:= by
  intro a _ _ X hX
  induction hX with
  | of hX => exact h _ _ _ _ hX
  | unit => exact hq.unit
  | sum _ _ ih jh => exact hq.sum ih jh
  | tens _ _ ih jh => exact hq.tens ih jh
  | dual _ ih => exact hq.dual ih
  | subquotient _ hsub ih => exact hq.subquotient ih hsub
lemma TensorClosed.eval (hp:p.TensorClosed) (hX:p X) (e:TensorExpr) :
    p (X.eval e):= by
  induction e with
  | x => exact hX
  | one => exact hp.unit
  | plus _ _ ih jh => exact hp.sum ih jh
  | tens _ _ ih jh => exact hp.tens ih jh
  | dual _ ih => exact hp.dual ih
lemma TensorClosed.generatedBy (hp:p.TensorClosed) (hY:p Y) (h:X.GeneratedBy Y) :
    p X:= by
  obtain ⟨e,he⟩:= h
  exact hp.subquotient (hp.eval hY e) he
end Pred
public def jump (σ:GalC):GL n ℂ :=
  X.P⁻¹ * twist σ X.P
public abbrev Gen (K:IntermediateField ℚ ℂ) (I:Type*) :=
  I ⊕ {σ:GalC // Fixes σ K}
public def gen:Gen K I→ GL n ℂ :=
  Sum.elim X.T (fun σ => X.jump σ.val)
@[simp]
lemma gen_inl (i:I):X.gen (.inl i) = X.T i:= rfl
@[simp]
lemma gen_inr (σ:{σ:GalC // Fixes σ K}):X.gen (.inr σ) = X.jump σ.val:= rfl
public def «group»:Subgroup (GL n ℂ) :=
  zSubgroupClosureOver ℚ (Set.range X.gen)
public def torsor:Set (GL n ℂ) :=
  {q | X.P⁻¹ * q ∈ X.group}
public def Generic:Prop :=
  zClosureOver K {X.P} = X.torsor
lemma gen_mem_group (i:Gen K I):X.gen i ∈ X.group :=
  subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)
lemma T_mem_group (i:I):X.T i ∈ X.group :=
  X.gen_mem_group (.inl i)
lemma jump_mem_group {σ:GalC} (hσ:Fixes σ K):X.jump σ ∈ X.group :=
  X.gen_mem_group (.inr ⟨σ,hσ⟩)
lemma zClosed_group:ZClosed (SetLike.coe X.group) :=
  zClosed_zSubgroupClosureOver ..
lemma definedOver_group:DefinedOver ℚ (SetLike.coe X.group) :=
  definedOver_zSubgroupClosureOver ℚ _
lemma group_minimal {G:Subgroup (GL n ℂ)}
    (hG:ZClosed (SetLike.coe G)) (hQ:DefinedOver ℚ (SetLike.coe G))
    (h:∀ i,X.gen i ∈ G) :
    X.group ≤ G :=
  zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr h) hG hQ
lemma group_le {G:Subgroup (GL n ℂ)}
    (hG:ZClosed (SetLike.coe G)) (hQ:DefinedOver ℚ (SetLike.coe G))
    (hT:∀ i,X.T i ∈ G) (hj:∀ σ,Fixes σ K→ X.jump σ ∈ G) :
    X.group ≤ G :=
  X.group_minimal hG hQ (Sum.rec hT (fun σ => hj σ.val σ.property))
public def genElt (i:Gen K I):X.group :=
  ⟨X.gen i,X.gen_mem_group i⟩
@[simp]
lemma genElt_val (i:Gen K I):(X.genElt i).val = X.gen i:= rfl
lemma mem_torsor {q:GL n ℂ}:q ∈ X.torsor ↔ X.P⁻¹ * q ∈ X.group:= Iff.rfl
lemma P_mem_torsor:X.P ∈ X.torsor:= by
  rw [mem_torsor,inv_mul_cancel]
  exact X.group.one_mem
lemma P_mul_mem_torsor (g:GL n ℂ):X.P * g ∈ X.torsor ↔ g ∈ X.group:= by
  rw [mem_torsor,inv_mul_cancel_left]
lemma torsor_eq_image:X.torsor = (X.P * ·) '' SetLike.coe X.group:= by
  ext q
  exact ⟨fun h => ⟨_,(X.mem_torsor.mp h),mul_inv_cancel_left ..⟩,by
    rintro ⟨_,hg,rfl⟩
    exact (X.P_mul_mem_torsor _).mpr hg⟩
end RSys
end OAT.Groups
end
end
end

-- Curves.Paths.Matrices
section
section
noncomputable section
namespace OAT.Curves
open Function Matrix
variable {R S α β γ:Type*} {b:Bound} {m n k:ℕ}
namespace Series
variable [CommRing R]
section
variable [Finite α] [Finite β] [Finite γ] [DecidableEq α]
public abbrev toMatrix :
    (TWords R α n →ₗ[R] TWords R β m) ≃ₗ[R] Matrix (Word β m) (Word α n) R :=
  LinearMap.toMatrix (basis R α n) (basis R β m)
variable (f:TWords R α n →ₗ[R] TWords R β m)
theorem toMatrix_apply (v:Word β m) (w:Word α n) :
    toMatrix f v w = f (W w) v:= by
  simp [toMatrix,LinearMap.toMatrix_apply]
theorem toMatrix_mulVec (x:TWords R α n) :
    toMatrix f *ᵥ x.coeff = (f x).coeff:= by
  simpa using LinearMap.toMatrix_mulVec_equivFun (basis R α n) (basis R β m) f x
theorem toMatrix_ofFn (x:Word α n→ R) :
    toMatrix f *ᵥ x = (f (ofFn x)).coeff :=
  toMatrix_mulVec _ _
theorem toMatrix_comp [DecidableEq β] (g:TWords R β m →ₗ[R] TWords R γ k) :
    toMatrix (g.comp f) = toMatrix g * toMatrix f :=
  LinearMap.toMatrix_comp ..
theorem toMatrix_id :
    toMatrix (LinearMap.id:TWords R α n →ₗ[R] TWords R α n) = 1:= LinearMap.toMatrix_id _
theorem isUnit_toMatrix (g:TWords R α n →ₗ[R] TWords R α n) :
    IsUnit (toMatrix g) ↔ Bijective g :=
  (LinearMap.isUnit_toMatrix_iff _).trans (Module.End.isUnit_iff _)
theorem toMatrix_symm_apply (A:Matrix (Word β m) (Word α n) R) (x:TWords R α n) :
    toMatrix.symm A x = ofFn (A *ᵥ x.coeff):= by
  apply coeff_injective
  rw [← toMatrix_mulVec,LinearEquiv.apply_symm_apply]
theorem toMatrix_map_iff [CommRing S] (g:TWords S α n →ₗ[S] TWords S β m)
    (φ:R →+* S) :
    (toMatrix f).map φ = toMatrix g ↔
      ∀ x,map φ (f x) = g (map φ x):= by
  constructor
  · intro h x
    induction x using Series.induction with
    | zero => simp
    | add _ _ i j => simp [i,j]
    | smul _ _ i => simp only [map_smul_coeff,map_smul,i]
    | word l hl =>
      apply Series.ext; intro q hq
      rw [map_W,map_apply]
      simpa [toMatrix_apply] using Matrix.ext_iff.mpr h ⟨q,hq⟩ ⟨l,hl⟩
  · intro h
    ext v w
    rw [Matrix.map_apply,toMatrix_apply,toMatrix_apply,← map_apply,h,map_W]
public abbrev toGL (e:TWords R α n ≃ₗ[R] TWords R α n):GL (Word α n) R :=
  LinearEquiv.toGL (basis R α n) (basis R α n) e
variable (e d:TWords R α n ≃ₗ[R] TWords R α n)
theorem toGL_val:(toGL e).val = toMatrix e.toLinearMap:= rfl
theorem toGL_symm:toGL e.symm = (toGL e)⁻¹:= LinearEquiv.toGL_symm ..
theorem toGL_refl :
    toGL (.refl R (TWords R α n)) = 1:= LinearEquiv.toGL_refl _
theorem toGL_trans:toGL (e.trans d) = toGL d * toGL e :=
  LinearEquiv.toGL_trans _ _ _ e d
theorem toGL_map_iff [CommRing S] (e':TWords S α n ≃ₗ[S] TWords S α n)
    (φ:R →+* S) :
    GeneralLinearGroup.map φ (toGL e) = toGL e' ↔
      ∀ x,map φ (e x) = e' (map φ x) :=
  Units.ext_iff.trans (toMatrix_map_iff e.toLinearMap e'.toLinearMap φ)
theorem toMatrix_triangular_iff :
    (∀ v w,v.val.length < w.val.length→ toMatrix f v w = 0) ↔
      (∀ x i,x.OrderGE i→ (f x).OrderGE i):= by
  constructor
  · intro h x i hx v hv
    rw [← sum_W x,map_sum,sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_smul,smul_apply]
    by_cases hw:w.val.length < i
    · rw [hx _ hw,zero_smul]
    by_cases hm:v.length ≤ m
    · rw [← toMatrix_apply f ⟨v,hm⟩ w,h _ _ (hv.trans_le (not_lt.mp hw)),smul_zero]
    · rw [apply_of_length_gt _ (not_le.mp hm),smul_zero]
  · intro h v w hvw
    rw [toMatrix_apply]
    exact h _ _ (orderGE_W _) _ hvw
end
theorem OrderGE.mul_append {f g:Series R α b} {l q:List α}
    (hf:f.OrderGE l.length) (hg:g.OrderGE q.length)
    (h:b.Allows (l ++ q).length) :
    (f * g) (l ++ q) = f l * g q:= by
  rw [mul_apply _ _ h,sum_splits]
  rw [Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp
  · intro i hi hne
    simp only [Finset.mem_range,List.length_append] at hi
    rcases lt_or_gt_of_ne hne with hi' | hi'
    · rw [hf _ (by rw [List.length_take]; omega),zero_mul]
    · rw [hg _ (by rw [List.length_drop,List.length_append]; omega),mul_zero]
theorem OrderGE.leading_mul_left {f:Series R α b} {l:List α}
    (hf:f.OrderGE l.length) (g:Series R α b) :
    (g * f) l = aug g * f l:= by
  by_cases h:b.Allows l.length
  · exact OrderGE.mul_append (l:= []) (orderGE_zero _) hf h
  · rw [apply_long _ h,apply_long _ h,mul_zero]
theorem OrderGE.leading_mul_right {f:Series R α b} {l:List α}
    (hf:f.OrderGE l.length) (g:Series R α b) :
    (f * g) l = f l * aug g:= by
  by_cases h:b.Allows l.length
  · simpa [aug_apply] using hf.mul_append (q:= []) (orderGE_zero g) (by simpa)
  · rw [apply_long _ h,apply_long _ h,zero_mul]
theorem mul_single_letter (f g:Series R α b) (i:α) :
    (f * g) [i] = aug f * g [i] + f [i] * aug g:= by
  by_cases h:b.Allows [i].length
  · simp [mul_apply _ _ h,sum_splits_cons,aug_apply]
  · simp [apply_long _ h]
theorem prod_leading {x:α→ Series R β b} (hx:∀ i,aug (x i) = 0)
    {l:List α} {q:List β} (he:q.length = l.length)
    (hq:b.Allows q.length) :
    (l.map x).prod q = (List.zipWith (fun j i => x i [j]) q l).prod:= by
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩:= q
    · simp at he
    simp at he
    simp only [List.map_cons,List.prod_cons,List.zipWith_cons_cons]
    rw [← ih he (hq.mono (by simp))]
    exact OrderGE.mul_append (l:= [j]) (orderGE_one.mpr (hx _))
      (he.symm ▸ orderGE_prod hx l) hq
section
variable [Finite α] (x:α→ Series R β b) (hx:∀ i,aug (x i) = 0)
theorem subst_leading {l:List α} {q:List β} (he:q.length = l.length)
    (hq:b.Allows q.length) :
    subst x hx (W l) q = (List.zipWith (fun j i => x i [j]) q l).prod:= by
  rw [subst_W,prod_leading hx he hq]
end
theorem prod_triangle [DecidableEq α]
    {x:α→ Series R α b} (hx:∀ i,aug (x i) = 0)
    {r:R} (hd:b.Allows 1→ ∀ j i,x i [j] = if j = i then r else 0)
    {l q:List α} (he:q.length ≤ l.length) (hq:b.Allows q.length) :
    (l.map x).prod q = if q = l then r ^ l.length else 0:= by
  rcases he.lt_or_eq with he | he
  · rw [orderGE_prod hx l q he,if_neg (by rintro rfl; exact lt_irrefl _ he)]
  rw [prod_leading hx he hq]
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩:= q
    · simp at he
    simp at he
    rw [List.zipWith_cons_cons,List.prod_cons,hd (hq.mono (by simp))]
    rw [ih he.le (hq.mono (by simp)) he]
    by_cases h:j = i <;> simp [h,pow_succ']
theorem subst_single [Fintype α]
    (x:α→ Series R β b) (hx:∀ i,aug (x i) = 0)
    (f:Series R α b) (j:β) :
    subst x hx f [j] = ∑ i,x i [j] * f [i]:= by
  have ht (i:α):aug (tail i f) = f [i]:= tail_apply i f []
  conv_lhs => rw [← split_tail f]
  simp [mul_single_letter,hx,ht]
theorem bijective_subst_id_linear [DecidableEq α] [Finite α]
    (x:α→ TWords R α n) (hx:∀ i,aug (x i) = 0)
    (hd:1 ≤ n→ ∀ j i,x i [j] = if j = i then 1 else 0) :
    Bijective (subst x hx):= by
  apply (isUnit_toMatrix (subst x hx).toLinearMap).mp
  apply BlockUnitriangular.isUnit (b:= fun w => OrderDual.toDual w.val.length)
  intro v w hvw
  rw [toMatrix_apply,AlgHom.toLinearMap_apply,subst_W,Matrix.one_apply]
  rw [prod_triangle hx hd (le_of_not_gt hvw) v.isLe]
  simp [BWord.ext_iff]
section
variable [Fintype α] [Finite β] [DecidableEq β]
private theorem bijective_subst_comp
    (x:α→ TWords R β n) (hx:∀ i,aug (x i) = 0)
    (y:β→ TWords R α n) (hy:∀ i,aug (y i) = 0)
    (h:1 ≤ n →
      Matrix.of (fun j i => x i [j]) * Matrix.of (fun j i => y i [j]) = 1) :
    Bijective (subst x hx ∘ subst y hy):= by
  simp only [Function.comp_def,subst_subst]
  apply bijective_subst_id_linear
  intro hn j i
  rw [subst_single,← Matrix.one_apply,← h hn]
  rfl
end
theorem bijective_subst [Fintype α] [Finite β]
    (x:α→ TWords R β n) (hx:∀ i,aug (x i) = 0)
    (h:1 ≤ n→ Bijective (Matrix.of (fun j i => x i [j])).mulVec) :
    Bijective (subst x hx):= by
  classical
  let:= Fintype.ofFinite β
  let M:= Matrix.of (fun j i => x i [j])
  obtain ⟨N,hN⟩:∃ N:Matrix α β R,1 ≤ n→ M * N = 1 ∧ N * M = 1:= by
    by_cases hn:1 ≤ n
    · have hM:Bijective M.mulVec:= h hn
      obtain ⟨N,hN⟩:= mulVec_surjective_iff_exists_right_inverse.mp hM.2
      refine ⟨N,fun _ => ⟨hN,Matrix.ext_of_mulVec_single fun i => hM.1 ?_⟩⟩
      rw [mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,hN,Matrix.one_mul,Matrix.mul_one]
    · exact ⟨0,fun h => (hn h).elim⟩
  let y (j:β):TWords R α n:= ∑ i,N i j • X i
  have hy:∀ j,aug (y j) = 0:= by simp [y]
  have hy' (hn:1 ≤ n):Matrix.of (fun i j => y j [i]) = N:= by
    ext; simp [y,hn]
  constructor
  · exact (bijective_subst_comp y hy x hx (fun hn => by rw [hy' hn]; exact (hN hn).2)).1.of_comp
  · exact (bijective_subst_comp x hx y hy (fun hn => by rw [hy' hn]; exact (hN hn).1)).2.of_comp
section
variable [Finite α] [DecidableEq α]
public abbrev leftMatrix:TWords R α n →ₐ[R] Matrix (Word α n) (Word α n) R :=
  Algebra.leftMulMatrix (basis R α n)
variable (f:TWords R α n)
theorem leftMatrix_eq:leftMatrix f = toMatrix (LinearMap.mulLeft R f):= rfl
theorem leftMatrix_apply (v w:Word α n) :
    leftMatrix f v w = (f * W w:TWords R α n) v :=
  toMatrix_apply (LinearMap.mulLeft R f) _ _
theorem leftMatrix_mulVec (g:TWords R α n) :
    leftMatrix f *ᵥ g.coeff = (f * g).coeff :=
  toMatrix_mulVec (LinearMap.mulLeft R f) _
theorem map_leftMatrix [CommRing S] (φ:R →+* S) :
    (leftMatrix f).map φ = leftMatrix (map φ f):= by
  ext; simp [leftMatrix_apply,← map_apply]
theorem blockUnitriangular_leftMatrix (hf:aug f = 1) :
    (leftMatrix f).BlockUnitriangular (fun w => OrderDual.toDual w.val.length):= by
  intro v w h
  rw [leftMatrix_apply,
      ((orderGE_W (R:= R) w.val).mono (le_of_not_gt h)).leading_mul_left]
  simp [hf,Matrix.one_apply,BWord.ext_iff,eq_comm]
end
end Series
open Series
variable {C:Type*} [TopologicalSpace C] [CommRing R]
theorem PathSeries.app_trans_single (s:PathSeries C R β n)
    {x y z:C} (p:πpath x y) (q:πpath y z) (j:β) :
    s.app (p.trans q) [j] = s.app p [j] + s.app q [j]:= by
  simp [mul_single_letter]
namespace PathBasis
section
variable (b:PathBasis C α) (s:PathSeries C R β n)
public def firstMatrix (x:C):Matrix β α R :=
  Matrix.of (fun j i => s.app (b.gen x i) [j])
theorem firstMatrix_change_point (x y:C) :
    b.firstMatrix s x = b.firstMatrix s y:= by
  ext j i
  simp only [firstMatrix,Matrix.of_apply]
  have h:= s.app_trans_single (b.refPath x y) (b.refPath y x) j
  rw [b.refPath_trans,b.refPath_self,s.app_refl,Series.one_apply,if_neg (by simp)] at h
  rw [b.gen_change_point y x,s.app_trans_single,s.app_trans_single,
      add_left_comm,← h,add_zero]
private theorem single_gen_sub (x:C) (j:β) (i:α) :
    (s.app (b.gen x i) - 1) [j] = b.firstMatrix s x j i:= by
  simp [firstMatrix]
theorem liftLoop_single [Fintype α] (x:C) (f:TWords R α n) (j:β) :
    b.liftLoop s x f [j] = ∑ i,b.firstMatrix s x j i * f [i]:= by
  simp only [liftLoop,subst_single,single_gen_sub]
theorem lift_single [Fintype α] (x y:C) (f:TWords R α n) (j:β) :
    b.lift s x y f [j] =
      (∑ i,b.firstMatrix s x j i * f [i]) + s.app (b.refPath x y) [j] * aug f:= by
  simp [lift_apply,mul_single_letter,liftLoop_single]
theorem bijective_liftLoop [Fintype α] [Finite β] (x:C)
    (h:1 ≤ n→ Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.liftLoop s x):= by
  apply bijective_subst
  simp only [single_gen_sub]
  exact h
theorem bijective_lift [Fintype α] [Finite β] (x y:C)
    (h:1 ≤ n→ Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.lift s x y) :=
  (IsUnit.isUnit_iff_mulLeft_bijective.mp (s.isUnit_app (b.refPath x y))).comp
    (b.bijective_liftLoop s x h)
theorem lift_leading [Finite α] (x y:C)
    {l:List α} {q:List β} (he:q.length = l.length) (hq:q.length ≤ n) :
    b.lift s x y (W l) q = (List.zipWith (b.firstMatrix s x) q l).prod:= by
  rw [lift_apply,liftLoop,((orderGE_W l).subst _ _ |>.mono he.le).leading_mul_left,
      s.aug_app,one_mul,subst_leading _ _ he (Bound.fin_allows.mpr hq)]
  simp only [single_gen_sub]
variable [Finite α] [Finite β] [DecidableEq α]
theorem toMatrix_lift_leading (x y:C) (v:Word β n) (w:Word α n)
    (he:v.val.length = w.val.length) :
    toMatrix (b.lift s x y) v w = (List.zipWith (b.firstMatrix s x) v.val w.val).prod:= by
  rw [toMatrix_apply,lift_leading _ _ _ _ he v.isLe]
theorem toMatrix_lift_triangular (x y:C) (v:Word β n) (w:Word α n)
    (h:v.val.length < w.val.length) :
    toMatrix (b.lift s x y) v w = 0 :=
  (toMatrix_triangular_iff _).mpr (fun _ _ => b.orderGE_lift s x y) v w h
theorem tri_lift (s:PathSeries C R α n) (x y:C) {r:R}
    (hd:1 ≤ n→ ∀ j i,b.firstMatrix s x j i = if j = i then r else 0)
    (v w:Word α n) (he:v.val.length ≤ w.val.length) :
    toMatrix (b.lift s x y) v w = if v = w then r ^ w.val.length else 0:= by
  rw [toMatrix_apply,lift_apply,liftLoop,
      ((orderGE_W _).subst _ _ |>.mono he).leading_mul_left,s.aug_app,one_mul,
      subst_W,prod_triangle (r:= r) (by simp) _ he v.isLe]
  · simp only [BWord.ext_iff]
  · simpa only [single_gen_sub,Bound.fin_allows] using hd
variable [DecidableEq β]
theorem toMatrix_lift_mul_leftMatrix (x y z:C) (u:TWords R α n) :
    toMatrix (b.lift s x z) * leftMatrix u =
      leftMatrix (b.lift s y z u) * toMatrix (b.lift s x y):= by
  rw [leftMatrix_eq,leftMatrix_eq,← toMatrix_comp,← toMatrix_comp]
  exact congrArg _ (LinearMap.ext fun v => b.lift_mul s x y z u v)
end
section
variable (b:PathBasis C α) [Finite α] [DecidableEq α]
public def transportGL (R:Type*) [CommRing R] (n:ℕ) (b':PathBasis C α)
    (a:C) {x y:C} (p:πpath x y):GL (Word α n) R :=
  toGL (b.transport R n b' a p)
variable (b':PathBasis C α) (a:C) {x y z:C}
theorem transportGL_val (p:πpath x y) :
    (b.transportGL R n b' a p).val = toMatrix (b.transport R n b' a p).toLinearMap:= rfl
@[simp] theorem transportGL_refl (x:C) :
    b.transportGL R n b a (Path.Homotopic.Quotient.refl x) = 1:= by
  rw [transportGL,transport_refl,changeBasis_self,toGL_refl]
theorem transportGL_mul (b'':PathBasis C α) (p:πpath x y) (q:πpath y z) :
    b'.transportGL R n b'' a q * b.transportGL R n b' a p =
      b.transportGL R n b'' a (p.trans q):= by
  rw [transportGL,transportGL,transportGL,← toGL_trans]
  exact congrArg _ (LinearEquiv.ext fun v => b.transport_transport b' b'' a p q v)
theorem transportGL_symm (p:πpath x y) :
    b.transportGL R n b' a p.symm = (b'.transportGL R n b a p)⁻¹:= by
  rw [transportGL,transportGL,← toGL_symm,transport_symm]
@[simp] theorem map_transportGL [CommRing S] (φ:R →+* S) (p:πpath x y) :
    GeneralLinearGroup.map φ (b.transportGL R n b' a p) =
      b.transportGL S n b' a p :=
  (toGL_map_iff ..).mpr (b.map_transport b' φ a p)
theorem transportGL_same (p:πpath x y) :
    (b.transportGL R n b a p).val = leftMatrix (b.betti R n p):= by
  rw [transportGL_val,leftMatrix_eq]
  exact congrArg _ (LinearMap.ext fun v => b.transport_same a p v)
theorem toMatrix_lift_mul_transportGL [Finite β] [DecidableEq β]
    (s:PathSeries C R β n) (p:πpath x y) :
    toMatrix (b'.lift s a y) * (b.transportGL R n b' a p).val =
      leftMatrix (s.app p) * toMatrix (b.lift s a x):= by
  rw [transportGL_val,leftMatrix_eq,← toMatrix_comp,← toMatrix_comp]
  apply congrArg
  exact b.betti_ext a x (by simp [-betti_trans])
end
section
variable (b:PathBasis C α)
public def wordPath (x y:C) (l:List α):πpath x y :=
  b.equiv.symm ((l.map FreeGroup.of).prod)
@[simp] theorem equiv_wordPath (x y:C) (l:List α) :
    b.equiv (b.wordPath x y l) = (l.map FreeGroup.of).prod :=
  b.equiv.apply_symm_apply _
@[simp] theorem wordPath_nil (x y:C) :
    b.wordPath x y [] = b.refPath x y:= rfl
theorem wordPath_append (x y z:C) (l t:List α) :
    b.wordPath x z (l ++ t) = (b.wordPath x y t).trans (b.wordPath y z l) :=
  b.equiv.injective (by simp)
theorem wordPath_cons (x y:C) (i:α) (l:List α) :
    b.wordPath x y (i :: l) = (b.wordPath x y l).trans (b.gen y i) :=
  b.equiv.injective (by simp)
theorem betti_wordPath (x y:C) (l:List α) :
    b.betti R n (b.wordPath x y l) =
      (l.map (fun i => 1 + X i)).prod:= by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [wordPath_cons,betti_trans,betti_gen,ih,List.map_cons,List.prod_cons]
end
end PathBasis
namespace Series
theorem positiveWord_tri [DecidableEq α]
    (l q:List α) (he:l.length ≤ q.length) (hq:q.length ≤ n) :
    ((l.map (fun i => 1 + X i)).prod:TWords R α n) q = if q = l then 1 else 0:= by
  induction l generalizing q with
  | nil => simp
  | cons i l ih =>
    obtain _ | ⟨j,q⟩:= q
    · simp at he
    simp at he
    have hne:j :: q ≠ l:= by rintro rfl; simp at he
    rw [List.map_cons,List.prod_cons,add_mul,one_mul,Series.add_apply,
        ih _ (by simp; omega) hq,if_neg hne,zero_add,
        X_mul_apply_cons _ _ _ (Bound.fin_allows.mpr hq),ih _ he (le_trans (by simp) hq)]
    by_cases h:i = j <;> simp [h,Ne.symm]
variable [Finite α]
theorem bijective_positiveWord :
    Bijective (constr (R:= R) (n:= n)
      (fun w:Word α n => ((w.val.map (fun i => 1 + X i)).prod:TWords R α n))):= by
  classical
  apply (isUnit_toMatrix _).mp
  apply BlockUnitriangular.isUnit (b:= fun w => w.val.length)
  intro v w h
  rw [toMatrix_apply,constr_W _ w.isLe,
      positiveWord_tri _ _ (le_of_not_gt h) v.isLe,Matrix.one_apply]
  simp [BWord.ext_iff]
public def positiveWordBasis (R α:Type*) [CommRing R] [Finite α] (n:ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  (basis R α n).map (.ofBijective _ bijective_positiveWord)
theorem positiveWordBasis_apply (w:Word α n) :
    positiveWordBasis R α n w = (w.val.map (fun i => 1 + X i)).prod:= by
  rw [positiveWordBasis,Module.Basis.map_apply,LinearEquiv.ofBijective_apply,
      basis_apply,constr_W _ w.isLe]
end Series
namespace PathBasis
variable (b:PathBasis C α) [Finite α]
theorem betti_wordPath_basis (x y:C) (w:Word α n) :
    b.betti R n (b.wordPath x y w) = positiveWordBasis R α n w:= by
  rw [positiveWordBasis_apply,betti_wordPath]
theorem span_betti_coeff (x y:C) :
    Submodule.span R (Set.range fun p:πpath x y => (b.betti R n p).coeff) = ⊤:= by
  refine top_unique fun v hv => ?_
  clear hv
  obtain ⟨v,rfl⟩:= (coeffEquivₗ R).surjective v
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul r _ i => rw [map_smul]; exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p,rfl⟩
theorem matrix_ext (x y:C) {A B:Matrix β (Word α n) R}
    (h:∀ p:πpath x y,A *ᵥ (b.betti R n p).coeff = B *ᵥ (b.betti R n p).coeff) :
    A = B:= by
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨v,hv⟩:= (coeffEquivₗ R).surjective (Pi.single i (1:R))
  rw [← hv]
  clear hv
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add,mulVec_add,mulVec_add,i,j]
  | smul _ _ i => rw [map_smul,mulVec_smul,mulVec_smul,i]
  | path p => exact h p
end PathBasis
namespace Series
variable [CommRing S] [Algebra S R]
public abbrev extendScalars (S R:Type*) [CommRing S] [CommRing R] [Algebra S R] :
    Series S α b →ₐ[S] Series R α b :=
  mapₐ (Algebra.ofId S R)
theorem extendScalars_apply (f:Series S α b) :
    extendScalars S R f = map (algebraMap S R) f:= rfl
end Series
namespace PathBasis
variable (b:PathBasis C α) [Finite α]
theorem span_apply [CommRing S] [Algebra S R] {M:Type*} [AddCommMonoid M] [Module S M]
    (x y:C) (f:TWords R α n →ₗ[S] M) :
    Submodule.span S (Set.range (fun p:πpath x y => f (b.betti R n p))) =
      Submodule.span S (Set.range (fun w:Word α n => f (W w))):= by
  let g:= f.comp (extendScalars S R).toLinearMap
  have hp:Set.range (fun p:πpath x y => f (b.betti R n p)) =
      g '' Set.range (b.betti S n:πpath x y→ _):= by
    rw [← Set.range_comp]
    simp [g,Function.comp_def]
  have hw:Set.range (fun w:Word α n => f (W w)) =
      g '' Set.range (basis S α n):= by
    rw [← Set.range_comp]
    simp [g,Function.comp_def]
  rw [hp,hw,← Submodule.map_span,← Submodule.map_span,span_betti,Module.Basis.span_eq]
theorem span_app [CommRing S] [Algebra S R]
    (s:PathSeries C R β n) (x y:C) :
    Submodule.span S (Set.range (s.app:πpath x y→ _)) =
      Submodule.span S (Set.range (fun w:Word α n => b.lift s x y (W w))):= by
  simpa using b.span_apply x y ((b.lift s x y).restrictScalars S)
end PathBasis
end OAT.Curves
end
end
end

-- Geo.Topos.GermMap
section
section
namespace OAT
open CategoryTheory
lemma Sheets.map_of_enough_germs {S:Site} {A:S.pt→ Type*} {B:S.pt→ Type*}
    {a:Sheets A} {b:Sheets B} {m:∀ p,A p→ B p}
    (h:∀ p (t:A p),∃ (U:S.Obj) (x:S.ptOver U p) (s:S.Fam A U),
      s p x = t ∧ a.Good s ∧ b.Good (fun q z => m q (s q z))) :
    a.Map b m:= by
  intro U s hs
  apply b.locality
  intro p x
  obtain ⟨V,y,t,e,ht,hm⟩:= h p (s p x)
  obtain ⟨W,z,i,j,hi,hj⟩:= S.refine_pair x y
  obtain ⟨W',z',k,hk,he⟩:= a.local_eq (ht.res j) (hs.res i) z (by simpa [hi,hj])
  exact ⟨W',z',(k ≫ i),by simp [hk,hi],
    ((hm.res j).res k).congr fun q z => by simp [he]⟩
lemma Geom.from_pull_enough_germs {S:Site} {T:Site} {f:Geom S T}
    {A:T.pt→ Type*} {B:S.pt→ Type*}
    {a:Sheets A} {b:Sheets B} {m:∀ p,A (f p)→ B p}
    (h:∀ p (t:A (f p)),∃ (U:T.Obj) (x:T.ptOver U (f p)) (s:T.Fam A U),
      s (f p) x = t ∧ a.Good s ∧
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a).Map b m:= by
  apply Sheets.map_of_enough_germs
  intro p t
  obtain ⟨U,x,s,e,hs,hm⟩:= h p t
  obtain ⟨V,y,u,hu,rfl⟩:= (f.overS U).exists_good x
  exact ⟨V,y,_,e,f.pull_good hu hs,hm hu⟩
lemma Geom.from_pull_generate {S:Site} {T:Site} {f:Geom S T}
    {A:T.pt→ Type*} {B:S.pt→ Type*}
    (a:Sheets.Basis A) {b:Sheets B} {m:∀ p,A (f p)→ B p}
    (h:∀ {U:T.Obj} (s:T.Fam A U),a.Basic s →
      (f.overS U).Map b (fun q z => m q (s (f q) z))) :
    (f.pullSheets a.generate).Map b m:= by
  apply Geom.from_pull_enough_germs
  intro p t
  obtain ⟨U,x,s,hs,e⟩:= a.exists_basic t
  exact ⟨_,x,s,e,a.good hs,h s hs⟩
end OAT
end
end

-- Deep.Et.Site
section
section
noncomputable section
open CategoryTheory Limits
open AlgebraicGeometry
namespace OAT
public structure EtField where
  carrier:Type
  [field:Field carrier]
  [closed:IsAlgClosed carrier]
public noncomputable instance _inst_cf0b_field_1:(self:OAT.EtField)→ Field.{0} self.carrier:= @_root_.OAT.EtField.field
public noncomputable instance _inst_cf0b_closed_2:∀ (self:OAT.EtField),IsAlgClosed.{0} self.carrier:= @_root_.OAT.EtField.closed
public abbrev EtField.sp (k:EtField):= Sp k.carrier
public abbrev EtSite (X:Scheme.{0}):= OverSite (@Etale) EtField.sp X
end OAT
open OAT
namespace AlgebraicGeometry.Scheme
public abbrev GeomPt (X:Scheme.{0}):= OverPoint EtField.sp X
public abbrev GeomPt.of {X:Scheme.{0}} {Ω:Type} [Field Ω] [IsAlgClosed Ω] (f:Sp Ω ⟶ X) :
    X.GeomPt:= ⟨⟨Ω⟩,f⟩
public abbrev EtChart (X:Scheme.{0}):= OverChart (@Etale) X
public instance (X:Scheme.{0}):Category.{0} X.EtChart :=
  OverChart.instCategory
public abbrev EtChart.of {X Y:Scheme.{0}} (f:Y ⟶ X) [Etale f]:X.EtChart :=
  ⟨_,f,inferInstance⟩
end AlgebraicGeometry.Scheme
namespace OAT
variable {X Y Z:Scheme.{0}}
public instance (U:X.EtChart):Etale U.hom:= U.prop
public instance {U V:X.EtChart} (f:OverChart.Hom U V):Etale f.left:= by
  have:Etale ((f.left ≫ V.hom)):= f.w.symm ▸ (inferInstance:Etale U.hom)
  exact Etale.of_comp f.left V.hom
namespace OverPoint
variable (x:X.GeomPt)
public abbrev Ω:= x.idx.carrier
public abbrev pt:X.pt x.Ω:= ⟨x.hom⟩
public def center:X:= x.hom default
@[simp] lemma center_push (f:X ⟶ Y):(x.push f).center = f x.center:= rfl
@[simp] lemma hom_apply (t:Sp x.Ω):x.hom t = x.center :=
  congrArg _ (Subsingleton.elim t default)
public def ofPoint (x:X):X.GeomPt :=
  ⟨⟨AlgebraicClosure (X.residueField x)⟩,
    (Sp.map (algebraMap (X.residueField x) _) ≫ X.fromSpecResidueField x)⟩
@[simp] lemma center_ofPoint (x:X):(ofPoint x).center = x:= by
  exact X.fromSpecResidueField_apply x
    ((Sp.map (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) default)
lemma center_surjective:Function.Surjective (center (X:= X)) :=
  fun x => ⟨_,center_ofPoint x⟩
@[simp] lemma Lift.apply_center_up {x:X.GeomPt} {f:Y ⟶ X} (t:x.Lift f) :
    f t.up.center = x.center:= congrArg center t.push_up
section
variable (f:Y ⟶ X) [Etale f]
lemma exists_lift_of_center (y:Y) (h:f y = x.center) :
    ∃ t:x.Lift f,t.up.center = y:= by
  obtain ⟨l,h₁,h₂⟩:= Scheme.exists_fac_of_etale_of_isSepClosed f x.hom _ h
  exact ⟨⟨l,h₁⟩,h₂⟩
lemma nonempty_lift_iff:Nonempty (x.Lift f) ↔ x.center ∈ Set.range f:= by
  constructor
  · rintro ⟨t⟩
    exact ⟨_,t.apply_center_up⟩
  · rintro ⟨y,hy⟩
    obtain ⟨t,_⟩:= x.exists_lift_of_center f y hy
    exact ⟨t⟩
end
theorem isPullback_equalizer_diagonal {C:Type*} [Category* C] {X Y Z:C}
    {f g:X ⟶ Y} {p:Y ⟶ Z} [HasEqualizer f g] [HasPullback p p]
    (h:(f ≫ p) = (g ≫ p)) :
    IsPullback (equalizer.ι f g) ((equalizer.ι f g ≫ f))
      (pullback.lift f g h) (pullback.diagonal p):= by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · simp only [Category.assoc]; erw [pullback.lift_fst,pullback.diagonal_fst]; simp
    · simp only [Category.assoc]; erw [pullback.lift_snd,pullback.diagonal_snd]; simp [equalizer.condition f g]
  · exact fun _ _ _ e _ => (cancel_mono (equalizer.ι f g)).mp e
  · intro T a b w
    have e:(a ≫ f) = b:= by
      have hw:= congrArg (· ≫ pullback.fst p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_fst,pullback.diagonal_fst,Category.comp_id] at hw
      exact hw
    have e':(a ≫ g) = b:= by
      have hw:= congrArg (· ≫ pullback.snd p p) w
      simp only [Category.assoc] at hw
      erw [pullback.lift_snd,pullback.diagonal_snd,Category.comp_id] at hw
      exact hw
    exact ⟨equalizer.lift a (e.trans e'.symm),by simp,by simp [e]⟩
lemma isOpenImmersion_equalizer {f g:X ⟶ Y} (p:Y ⟶ Z)
    [IsOpenImmersion (pullback.diagonal p)] (h:(f ≫ p) = (g ≫ p)) :
    IsOpenImmersion (equalizer.ι f g) :=
  MorphismProperty.of_isPullback (isPullback_equalizer_diagonal h).flip inferInstance
lemma nonempty_lift_equalizer (x:X.GeomPt) (f g:X ⟶ Y) :
    Nonempty (x.Lift (equalizer.ι f g)) ↔ x.push f = x.push g:= by
  rw [push_eq_iff]
  constructor
  · rintro ⟨t⟩
    rw [← t.fac,Category.assoc,Category.assoc,equalizer.condition]
  · exact fun h => ⟨⟨equalizer.lift _ h,equalizer.lift_ι _ h⟩⟩
lemma hom_ext {f g:X ⟶ Y} (p:Y ⟶ Z) [IsOpenImmersion (pullback.diagonal p)]
    (w:(f ≫ p) = (g ≫ p)) (h:∀ x:X.GeomPt,x.push f = x.push g):f = g:= by
  have:= isOpenImmersion_equalizer p w
  have he:IsIso (equalizer.ι f g):= by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨this,⟨fun y => ?_⟩⟩
    obtain ⟨x,rfl⟩:= center_surjective y
    exact (x.nonempty_lift_iff _).mp ((x.nonempty_lift_equalizer ..).mpr (h x))
  exact (cancel_epi _).mp (equalizer.condition f g)
end OverPoint
end OAT
end
end
end

-- Geo.Topos.OverMap
section
section
noncomputable section
namespace OAT
open CategoryTheory CategoryTheory.Limits
universe u
variable {C:Type u} [Category.{0} C]
variable {P:MorphismProperty C}
variable {ι:Type u} {Z:ι→ C} {X Y:C}
namespace OverChart
section
variable (P X)
public abbrev toOver:OverChart P X ⥤ P.Over ⊤ X where
  obj U:= MorphismProperty.Over.mk _ U.hom U.prop
  map f:= MorphismProperty.Over.homMk f.left f.w
  map_id _:= rfl
  map_comp _ _:= rfl
public abbrev ofOver:P.Over ⊤ X ⥤ OverChart P X where
  obj U:= ⟨U.left,U.hom,U.prop⟩
  map f:= ⟨f.left,MorphismProperty.Over.w f⟩
  map_id _:= rfl
  map_comp _ _:= rfl
theorem to_of:toOver P X ⋙ ofOver P X = 𝟭 _:= rfl
theorem of_to:ofOver P X ⋙ toOver P X = 𝟭 _:= rfl
public def equivalence:OverChart P X ≌ P.Over ⊤ X where
  functor:= toOver P X
  inverse:= ofOver P X
  unitIso:= Iso.refl _
  counitIso:= Iso.refl _
  functor_unitIso_comp U:= Category.comp_id (𝟙 ((toOver P X).obj U))
end
public abbrev unit (P:MorphismProperty C) [P.ContainsIdentities] (X:C):OverChart P X :=
  ⟨X,𝟙 X,P.id_mem _⟩
public abbrev toUnit [P.ContainsIdentities] (U:OverChart P X):U ⟶ unit P X :=
  ⟨U.hom,Category.comp_id _⟩
public abbrev join [P.IsStableUnderComposition] (U:OverChart P X) (V:OverChart P U.left) :
    OverChart P X :=
  ⟨V.left,(V.hom ≫ U.hom),P.comp_mem _ _ V.prop U.prop⟩
public abbrev joinHom [P.IsStableUnderComposition] (U:OverChart P X) (V:OverChart P U.left) :
    U.join V ⟶ U :=
  ⟨V.hom,rfl⟩
theorem Hom.prop [P.HasOfPostcompProperty P] {U V:OverChart P X} (f:U ⟶ V) :
    P f.left :=
  P.of_postcomp f.left V.hom V.prop (f.w.symm ▸ U.prop)
section
variable [HasPullbacks C] [P.IsStableUnderBaseChange]
public abbrev pull (U:OverChart P Y) (f:X ⟶ Y):OverChart P X :=
  ⟨_,pullback.snd U.hom f,MorphismProperty.pullback_snd _ _ U.prop⟩
public abbrev fst (U:OverChart P Y) (f:X ⟶ Y):(U.pull f).left ⟶ U.left :=
  pullback.fst _ _
theorem isPullback (U:OverChart P Y) (f:X ⟶ Y) :
    IsPullback (U.fst f) (U.pull f).hom U.hom f :=
  IsPullback.of_hasPullback _ _
end
theorem factor {U U':OverChart P X} {V:OverChart P Y} {f:X ⟶ Y}
    {g:U.left ⟶ V.left} {g':U'.left ⟶ V.left}
    (h:IsPullback g U.hom V.hom f) (h':CommSq g' U'.hom V.hom f) :
    ∃ i:U' ⟶ U,(i.left ≫ g) = g' :=
  ⟨⟨h.lift _ _ h'.w,h.lift_snd ..⟩,h.lift_fst ..⟩
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem refine_square_equal {U:OverChart P X} {V:OverChart P Y} {f:X ⟶ Y}
    {g g':U.left ⟶ V.left} (h:CommSq g U.hom V.hom f) (h':CommSq g' U.hom V.hom f)
    {p:OverPoint Z X} (x:p.Lift U.hom) (he:(x.hom ≫ g) = (x.hom ≫ g')) :
    ∃ (W:OverChart P X) (y:p.Lift W.hom) (i:W ⟶ U),
      y.res i = x ∧ (i.left ≫ g) = (i.left ≫ g'):= by
  obtain ⟨j,rfl⟩:= factor (V.isPullback f) h
  obtain ⟨j',rfl⟩:= factor (V.isPullback f) h'
  obtain ⟨W,y,i,hy,hi⟩:= OverPoint.refineEqual j j' x <| by
    refine OverPoint.Lift.ext <| (V.isPullback f).hom_ext ?_ (by simp)
    simpa [OverPoint.Lift.res] using he
  exact ⟨W,y,i,hy,by simp [← Category.assoc,← comp_left,hi]⟩
end OverChart
namespace OverPoint.Lift
theorem cast_up {p q:OverPoint Z X} (h:p = q) {f:Y ⟶ X} (x:p.Lift f) :
    (h ▸ x:q.Lift f).up = x.up:= by
  cases h; rfl
@[simp] theorem res_up {p:OverPoint Z X} {U V:OverChart P X} (x:p.Lift U.hom)
    (i:U ⟶ V):(x.res i).up = x.up.push i.left:= rfl
theorem eq_cast {p q:OverPoint Z X} (h:p = q) {f:Y ⟶ X} {x:p.Lift f} {y:q.Lift f}
    (hu:y.up = x.up) :
    y = h ▸ x:= by
  cases h; exact up_injective hu
end OverPoint.Lift
namespace OverSite
open OverPoint
variable [HasPullbacks C] [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    [P.HasOfPostcompProperty P]
theorem site_map {U V:OverChart P X} (i:U ⟶ V) (p:OverPoint Z X) :
    (OverSite P Z X).map i p = fun x => x.res i:= rfl
public def squareBasis (Z:ι→ C) (f:X ⟶ Y) (V:OverChart P Y) :
    Sheets.Basis (S:= OverSite P Z X) (fun p => (p.push f).Lift V.hom) where
  Basic {U} s:= ∃ (g:U.left ⟶ V.left) (w:CommSq g U.hom V.hom f),
    s = fun _ x => x.map w
  res i _ hs:= by
    obtain ⟨g,w,rfl⟩:= hs
    exact ⟨(i.left ≫ g),⟨by rw [Category.assoc,w.w,i.w_assoc]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
  exists_basic y:= by
    let h:= V.isPullback f
    obtain ⟨x,hx⟩:= (Lift.map_bijective h).surjective y
    exact ⟨V.pull f,x,_,⟨_,h.toCommSq,rfl⟩,hx⟩
  local_eq hs ht _ x he:= by
    obtain ⟨g,w,rfl⟩:= hs
    obtain ⟨g',w',rfl⟩:= ht
    obtain ⟨W,y,i,hy,hi⟩:= OverChart.refine_square_equal w w' x (congrArg Lift.hom he)
    exact ⟨W,y,i,hy,fun q z => Lift.ext <| show CategoryStruct.comp (CategoryStruct.comp _ _) _ = CategoryStruct.comp (CategoryStruct.comp _ _) _ by
      rw [Category.assoc,Category.assoc,hi]⟩
variable (P Z) in
public abbrev map (f:X ⟶ Y) :
    Geom (OverSite P Z X) (OverSite P Z Y) where
  pt p:= p.push f
  overS V:= (squareBasis Z f V).generate
  map {V W} i:= by
    apply (squareBasis Z f V).map
    rintro U s ⟨g,w,rfl⟩
    apply (squareBasis Z f W).good
    exact ⟨(g ≫ i.left),⟨by rw [Category.assoc,i.w,w.w]⟩,
      funext fun p => funext fun x => Lift.ext (Category.assoc ..)⟩
@[simp] theorem map_pt (f:X ⟶ Y) (p:OverPoint Z X) :
    map P Z f p = p.push f:= rfl
variable {f:X ⟶ Y} {U:OverChart P X} {V:OverChart P Y} {g:U.left ⟶ V.left}
theorem square_good (w:CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Good (U:= U) (fun _ x => x.map w) :=
  (squareBasis ..).good ⟨_,w,rfl⟩
public def square (Z:ι→ C) (w:CommSq g U.hom V.hom f) :
    ((map P Z f).overS V).Sec U :=
  Sheets.mkSec _ _ (square_good w)
@[simp] theorem square_app (w:CommSq g U.hom V.hom f) (p:OverPoint Z X)
    (x:p.Lift U.hom) :
    square Z w p x = x.map w:= rfl
theorem triangle_global (g:X ⟶ V.left) (w:(g ≫ V.hom) = f) :
    ((map P Z f).overS V).Global (fun p => ⟨(p.hom ≫ g),by simp [w]⟩):= by
  intro U
  have w':CommSq ((U.hom ≫ g)) U.hom V.hom f:= ⟨by rw [Category.assoc,w]⟩
  exact (square_good w').congr fun p x => Lift.ext (x.fac_assoc _)
theorem taut_global (V:OverChart P Y) :
    ((map P Z V.hom).overS V).Global (fun p => p.taut V.hom) :=
  fun U => (triangle_global _ (Category.id_comp V.hom) U).congr fun _ _ =>
    Lift.ext (Category.comp_id _)
public def taut (Z:ι→ C) (V:OverChart P Y) :
    ((map P Z V.hom).overS V).Sections :=
  Sheets.mkGlobal _ _ (taut_global V)
theorem from_over {A:OverPoint Z X→ Type*} {a:Sheets (S:= OverSite P Z X) A}
    {m:∀ p:OverPoint Z X,(p.push f).Lift V.hom→ A p}
    (h:∀ ⦃U:OverChart P X⦄ ⦃g:U.left ⟶ V.left⦄ (w:CommSq g U.hom V.hom f),
      a.Good (U:= U) (fun p x => m p (x.map w))) :
    ((map P Z f).overS V).Map a m :=
  (squareBasis ..).map (by rintro _ _ ⟨_,w,rfl⟩; exact h w)
theorem from_pull {A:OverPoint Z X→ Type*} {a:Sheets (S:= OverSite P Z X) A}
    {B:OverPoint Z Y→ Type*} {b:Sheets (S:= OverSite P Z Y) B}
    {m:∀ p:OverPoint Z X,B (p.push f)→ A p}
    (h:∀ ⦃U:OverChart P X⦄ ⦃V:OverChart P Y⦄ ⦃g:U.left ⟶ V.left⦄
      (w:CommSq g U.hom V.hom f) (s:b.Sec V),
      a.Good (U:= U) (fun p x => m p (s (p.push f) (x.map w)))) :
    ((map P Z f).pullSheets b).Map a m :=
  (map P Z f).from_pull fun _ s => from_over fun _ _ w => h w s
variable (P Z)
@[simp] theorem map_id :
    map P Z (𝟙 X) = Geom.id (OverSite P Z X):= by
  symm
  refine Geom.ext (fun p => (p.push_id).symm) fun U => Sheets.Good.map ?_
  have w:CommSq (𝟙 _) U.hom U.hom (𝟙 _):= ⟨by simp⟩
  exact (square_good w).congr fun p x => Lift.eq_cast _ <| by
    exact (Lift.up_map ..).trans (push_id _)
theorem map_comp {T:C} (f:X ⟶ Y) (g:Y ⟶ T) :
    map P Z ((f ≫ g)) = (map P Z g).comp (map P Z f):= by
  refine Geom.ext (fun p => p.push_comp f g) fun V => from_over ?_
  intro U h w
  let pb:= V.isPullback g
  obtain ⟨k,rfl,hk⟩:= pb.exists_lift h ((U.hom ≫ f)) (by rw [w.w,Category.assoc])
  exact ((map P Z f).pull_good (square_good ⟨hk⟩) (square_good pb.toCommSq)).congr
    fun p x => Lift.eq_cast _ <| by
      rw [Lift.up_map,Lift.up_map,Lift.up_map,push_comp]
variable {P Z}
theorem from_over_pullback {A:OverPoint Z X→ Type*} {a:Sheets (S:= OverSite P Z X) A}
    {m:∀ p:OverPoint Z X,(p.push f).Lift V.hom→ A p}
    (h:IsPullback g U.hom V.hom f)
    (hm:a.Good (U:= U) (fun p x => m p (x.map h.toCommSq))) :
    ((map P Z f).overS V).Map a m:= by
  apply from_over
  intro U' g' w
  obtain ⟨i,rfl⟩:= OverChart.factor h w
  exact (hm.res i).congr fun p x => congrArg (m p) (Lift.ext (Category.assoc ..))
end OverSite
end OAT
end
end
end

-- Drive.RSys
section
section
noncomputable section
namespace OAT.Drive.Vertex
open Groups Matrix Arith.Local
variable {K L:IntermediateField ℚ ℂ} {ι J:Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable (V:Vertex K ι)
public def galC (p:Nat.Primes):GK K →* GL ι ℂ :=
  (GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p))).comp V.gal
lemma galC_apply (p:Nat.Primes) (σ:GK K) :
    V.galC p σ =
      GeneralLinearGroup.map ((stdEmbInt p).comp (ZHat.proj p)) (V.gal σ):= rfl
public def sys (S:Set Nat.Primes):RSys qbar (↥S × ↥(GK K)) ι where
  P:= V.P
  T i:= V.galC i.1 i.2
@[simp]
lemma sys_P (S:Set Nat.Primes) :
    (V.sys S).P = V.P:= rfl
@[simp]
lemma sys_T (S:Set Nat.Primes) (i:↥S × ↥(GK K)) :
    (V.sys S).T i = V.galC i.1 i.2:= rfl
lemma baseChange_sys {S T:Set Nat.Primes} (h:K ≤ L) (hS:T ⊆ S) :
    (V.baseChange h).sys T =
      (V.sys S).restrict qbar
        (Prod.map (Set.inclusion hS) (Subgroup.inclusion (GK_antitone h))):= rfl
@[simp]
lemma baseChange_galC (h:K ≤ L) (p:Nat.Primes) (σ:GK L) :
    (V.baseChange h).galC p σ = V.galC p (Subgroup.inclusion (GK_antitone h) σ) :=
  rfl
@[simp]
lemma unit_galC (p:Nat.Primes) (σ:GK K):(unit K ι).galC p σ = 1 :=
  by rw [galC_apply,unit_gal,map_one]
lemma unit_sys (S:Set Nat.Primes) :
    (unit K ι).sys S = RSys.trivialSys qbar (↥S × ↥(GK K)) ι :=
  RSys.ext rfl (funext fun _ => unit_galC _ _)
@[simp]
lemma reindex_galC (e:ι ≃ J) (p:Nat.Primes) (σ:GK K) :
    (V.reindex e).galC p σ = glReindex e (V.galC p σ):= rfl
lemma reindex_sys (e:ι ≃ J) (S:Set Nat.Primes) :
    (V.reindex e).sys S = (V.sys S).reindex e:= rfl
@[simp]
lemma sum_galC (W:Vertex K J) (p:Nat.Primes) (σ:GK K) :
    (V.sum W).galC p σ = glSum (V.galC p σ,W.galC p σ) :=
  map_glSum _ _ _
lemma sum_sys (W:Vertex K J) (S:Set Nat.Primes) :
    (V.sum W).sys S = (V.sys S).sum (W.sys S) :=
  RSys.ext rfl (funext fun _ => sum_galC _ _ _ _)
@[simp]
lemma copies_galC (p:Nat.Primes) (σ:GK K) :
    (V.copies J).galC p σ = glCopies J (V.galC p σ) :=
  map_glCopies _ _ _
@[simp]
lemma sigma_galC {δ:ι→ Type} [∀ i,DecidableEq (δ i)] [∀ i,Fintype (δ i)]
    (W:∀ i,Vertex K (δ i)) (p:Nat.Primes) (σ:GK K) :
    (sigma W).galC p σ = glBlock (fun i => (W i).galC p σ) :=
  map_glBlock _ _
end OAT.Drive.Vertex
end
end
end

-- Curves.Paths.ProBetti
section
section
noncomputable section
namespace OAT.Curves
open Series Function Matrix
universe u
variable {X Y Z:Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {w x y z:X}
section
variable {R S α β γ:Type u} {n:ℕ}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [CompactSpace S] [TotallyDisconnectedSpace S]
namespace PathBasis
variable (b:PathBasis X α)
theorem extendable_betti:ProPath.Extendable (b.betti R n:πpath x y→ _):= by
  refine ProPath.extendable_of_hom
    ((magnusPrincipal R (.fin n)).comp (b.loops x).toMonoidHom)
    (fun p g => b.betti R n p * g.val) (fun p => continuous_const.mul continuous_subtype_val)
    (fun l p => (b.betti_trans l p).symm)
public def proBetti (R:Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n:ℕ):ProPath x y→ TWords R α n :=
  b.extendable_betti.extension
@[simp] theorem proBetti_of (p:πpath x y) :
    b.proBetti R n (.of p) = b.betti R n p:= b.extendable_betti.extension_of _
theorem continuous_proBetti :
    Continuous (b.proBetti R n:ProPath x y→ _) :=
  b.extendable_betti.continuous_extension
@[simp] theorem proBetti_cast (p:ProPath w x) (h:y = w) (k:z = x) :
    b.proBetti R n (p.cast h k) = b.proBetti R n p:= by subst_vars; rfl
@[simp] theorem aug_proBetti (p:ProPath x y):aug (b.proBetti R n p) = 1:= by
  induction p using ProPath.induction
  · exact isClosed_eq (Series.continuous_aug.comp b.continuous_proBetti) continuous_const
  · simp
theorem isUnit_proBetti (p:ProPath x y):IsUnit (b.proBetti R n p) :=
  isUnit_of_aug_one (b.aug_proBetti p)
@[simp] theorem proBetti_refl (x:X):b.proBetti R n (.refl x) = 1:= by
  rw [← ProPath.of_refl,proBetti_of,betti_refl]
@[simp] theorem proBetti_trans (p:ProPath x y) (q:ProPath y z) :
    b.proBetti R n (p.trans q) = b.proBetti R n q * b.proBetti R n p:= by
  induction p,q using ProPath.induction₂
  · exact isClosed_eq (b.continuous_proBetti.comp ProPath.continuous_trans) ((b.continuous_proBetti.comp continuous_snd).mul (b.continuous_proBetti.comp continuous_fst))
  · rw [← ProPath.of_trans,proBetti_of,proBetti_of,proBetti_of,betti_trans]
@[simp] theorem proBetti_symm (p:ProPath x y) :
    b.proBetti R n p.symm = Ring.inverse (b.proBetti R n p) :=
  (b.isUnit_proBetti p).mul_left_cancel (by
    rw [← proBetti_trans,Ring.mul_inverse_cancel _ (b.isUnit_proBetti p)]; simp)
theorem map_proBetti {φ:R →+* S} (h:Continuous φ) (p:ProPath x y) :
    Series.map φ (b.proBetti R n p) = b.proBetti S n p:= by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_map h).comp b.continuous_proBetti)
      b.continuous_proBetti
  · simp
@[simp] theorem trunc_proBetti {m:ℕ} (h:Bound.fin m ≤ .fin n) (p:ProPath x y) :
    trunc h (b.proBetti R n p) = b.proBetti R m p:= by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_trunc h).comp b.continuous_proBetti) b.continuous_proBetti
  · simp
theorem range_proBetti :
    Set.range (b.proBetti R n:ProPath x y→ _) =
      closure (Set.range (b.betti R n:πpath x y→ _)):= by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p using ProPath.induction
    · exact isClosed_closure.preimage b.continuous_proBetti
    · exact subset_closure ⟨_,(b.proBetti_of _).symm⟩
  · exact closure_minimal (by rintro _ ⟨p,rfl⟩; exact ⟨_,b.proBetti_of p⟩)
      (isCompact_range b.continuous_proBetti).isClosed
variable [Finite α]
theorem range_proBetti_of_finite [Finite R] :
    Set.range (b.proBetti R n:ProPath x y→ _) =
      Set.range (b.betti R n:πpath x y→ _):= by
  rw [range_proBetti,(Set.toFinite _).isClosed.closure_eq]
theorem exists_betti_eq [Finite R] (p:ProPath x y) :
    ∃ q:πpath x y,b.betti R n q = b.proBetti R n p :=
  show b.proBetti R n p ∈ Set.range (b.betti R n:πpath x y→ _) from
    b.range_proBetti_of_finite.subset (Set.mem_range_self p)
@[simp] theorem push_proBetti (b':PathBasis Y β) (f:C(X,Y)) (p:ProPath x y) :
    b.push R n b' f x y (b.proBetti R n p) =
      b'.proBetti R n (p.map f):= by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_linear _).comp b.continuous_proBetti) (b'.continuous_proBetti.comp (ProPath.continuous_map f))
  · simp
@[simp] theorem changeBasis_proBetti [Finite β] (b':PathBasis X β) (p:ProPath x y) :
    b.changeBasis R n b' x y (b.proBetti R n p) =
      b'.proBetti R n p:= by
  simpa [push_id_eq] using b.push_proBetti (R:= R) (n:= n) b' (.id X) p
@[simp] theorem transport_proBetti [Finite β] (b':PathBasis X β)
    (p:πpath x y) (q:ProPath w x) :
    b.transport R n b' w p (b.proBetti R n q) =
      b'.proBetti R n (q.trans (.of p)):= by simp [transport_apply]
theorem proBetti_ext (x y:X) {M:Type*} [AddCommMonoid M] [Module R M]
    {f g:TWords R α n →ₗ[R] M}
    (h:∀ p:ProPath x y,f (b.proBetti R n p) = g (b.proBetti R n p)):f = g :=
  b.betti_ext x y (fun p => by simpa using h (.of p))
theorem matrix_ext_pro (x y:X) {ι:Type*} {A B:Matrix ι (Word α n) R}
    (h:∀ p:ProPath x y,
      A *ᵥ (b.proBetti R n p).coeff = B *ᵥ (b.proBetti R n p).coeff):A = B :=
  b.matrix_ext x y (fun p => by simpa using h (.of p))
variable [DecidableEq α]
theorem transportGL_mulVec_proBetti (b':PathBasis X α)
    (p:πpath x y) (q:ProPath w x) :
    (b.transportGL R n b' w p).val *ᵥ (b.proBetti R n q).coeff =
      (b'.proBetti R n (q.trans (.of p))).coeff:= by
  rw [transportGL_val,toMatrix_mulVec,LinearEquiv.coe_coe,transport_proBetti]
theorem gl_ext_pro (x y:X) {A B:GL (Word α n) R}
    (h:∀ p:ProPath x y,
      A.val *ᵥ (b.proBetti R n p).coeff = B.val *ᵥ (b.proBetti R n p).coeff):A = B :=
  Units.ext (b.matrix_ext_pro x y h)
end PathBasis
public structure ProPathMap (f:X→ Y) where
  map {x y:X}:ProPath x y→ ProPath (f x) (f y)
  map_trans {x y z:X} (p:ProPath x y) (q:ProPath y z) :
    map (p.trans q) = (map p).trans (map q)
  continuous_map {x y:X}:Continuous (map (x:= x) (y:= y))
theorem _root_.OAT.Curves.ProPathMap.ext.{_su0} {X Y:Type _su0} {inst:TopologicalSpace.{_su0} X} {inst_1:TopologicalSpace.{_su0} Y} {f:X→ Y} {x y:OAT.Curves.ProPathMap.{_su0} f}:Eq.{_su0 + 1} (@OAT.Curves.ProPathMap.map.{_su0} X Y inst inst_1 f x) (@OAT.Curves.ProPathMap.map.{_su0} X Y inst inst_1 f y)→ Eq.{_su0 + 1} x y:= by cases x; cases y; intros; simp_all
theorem _root_.OAT.Curves.ProPathMap.ext_iff.{_su0} {X Y:Type _su0} {inst:TopologicalSpace.{_su0} X} {inst_1:TopologicalSpace.{_su0} Y} {f:X→ Y} {x y:OAT.Curves.ProPathMap.{_su0} f}:Eq.{_su0 + 1} x y ↔ Eq.{_su0 + 1} (@OAT.Curves.ProPathMap.map.{_su0} X Y inst inst_1 f x) (@OAT.Curves.ProPathMap.map.{_su0} X Y inst inst_1 f y):= by cases x; cases y; simp
@[simp] theorem _simp_44e9_map_trans_1.{_su0}:∀ {X Y:Type _su0} [inst:TopologicalSpace.{_su0} X] [inst_1:TopologicalSpace.{_su0} Y] {f:X→ Y} (self:OAT.Curves.ProPathMap.{_su0} f) {x y z:X} (p:OAT.Curves.ProPath.{_su0} x y) (q:OAT.Curves.ProPath.{_su0} y z),Eq.{_su0 + 1} (OAT.Curves.ProPathMap.map.{_su0} self (OAT.Curves.ProPath.trans.{_su0} p q)) (OAT.Curves.ProPath.trans.{_su0} (OAT.Curves.ProPathMap.map.{_su0} self p) (OAT.Curves.ProPathMap.map.{_su0} self q)):= @_root_.OAT.Curves.ProPathMap.map_trans.{_su0}
variable {f:X→ Y} {g:Y→ Z}
namespace ProPathMap
variable (F:ProPathMap f)
@[simp] theorem map_refl (x:X):F.map (.refl x) = .refl (f x):= by
  apply (ProPath.trans_left_cancel_iff (F.map (.refl x)) ..).mp
  rw [← map_trans]
  simp
@[simp] theorem map_symm (p:ProPath x y):F.map p.symm = (F.map p).symm:= by
  apply (ProPath.trans_left_cancel_iff (F.map p) ..).mp
  rw [← map_trans]
  simp
@[simp] theorem map_cast (p:ProPath w x) (h:y = w) (k:z = x) :
    F.map (p.cast h k) = (F.map p).cast (congrArg f h) (congrArg f k):= by subst_vars; rfl
public def comp (G:ProPathMap g) (F:ProPathMap f):ProPathMap (g ∘ f) where
  map p:= G.map (F.map p)
  map_trans:= by simp
  continuous_map:= G.continuous_map.comp F.continuous_map
@[simp] theorem comp_map (G:ProPathMap g) (p:ProPath x y) :
    (G.comp F).map p = G.map (F.map p):= rfl
public def ofContinuousMap (f:C(X,Y)):ProPathMap f where
  map:= ProPath.map f
  map_trans:= ProPath.map_trans f
  continuous_map:= ProPath.continuous_map f
@[simp] theorem ofContinuousMap_map (f:C(X,Y)) (p:ProPath x y) :
    (ofContinuousMap f).map p = p.map f:= rfl
end ProPathMap
namespace PathBasis
variable (b:PathBasis X α)
public def proPull (b':PathBasis Y β) (R:Type u) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R] (n:ℕ)
    (F:ProPathMap f):PathSeries X R β n where
  app p:= b'.proBetti R n (F.map (.of p))
  aug_app:= by simp
  app_trans:= by simp
@[simp] theorem proPull_app (b':PathBasis Y β) (F:ProPathMap f) (p:πpath x y) :
    (b'.proPull R n F).app p = b'.proBetti R n (F.map (.of p)):= rfl
variable [Finite α]
public def proPush (R:Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n:ℕ)
    (b':PathBasis Y β) (F:ProPathMap f) (x y:X) :
    TWords R α n →ₗ[R] TWords R β n :=
  b.lift (b'.proPull R n F) x y
section
variable (b':PathBasis Y β) (F:ProPathMap f)
@[simp] theorem proPush_proBetti (p:ProPath x y) :
    b.proPush R n b' F x y (b.proBetti R n p) =
      b'.proBetti R n (F.map p):= by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_linear _).comp b.continuous_proBetti) (b'.continuous_proBetti.comp F.continuous_map)
  · rw [proBetti_of,proPush,lift_betti,proPull_app]
@[simp] theorem proPush_betti (p:πpath x y) :
    b.proPush R n b' F x y (b.betti R n p) =
      b'.proBetti R n (F.map (.of p)):= by simp [proPush]
theorem proPush_comp [Finite β] (b'':PathBasis Z γ) (G:ProPathMap g) (x y:X) :
    b.proPush R n b'' (G.comp F) x y =
      (b'.proPush R n b'' G (f x) (f y)).comp (b.proPush R n b' F x y) :=
  b.proBetti_ext x y (by simp)
@[simp] theorem proPush_ofContinuousMap (f:C(X,Y)) (x y:X) :
    b.proPush R n b' (.ofContinuousMap f) x y = b.push R n b' f x y :=
  b.proBetti_ext x y (by simp)
theorem proPush_mul (x y z:X) (u v:TWords R α n) :
    b.proPush R n b' F x z (u * v) =
      b.proPush R n b' F y z u * b.proPush R n b' F x y v :=
  b.lift_mul ..
@[simp] theorem proPush_one (x:X):b.proPush R n b' F x x 1 = 1:= by
  simp [proPush]
@[simp] theorem aug_proPush (x y:X) (u:TWords R α n) :
    aug (b.proPush R n b' F x y u) = aug u :=
  b.aug_lift ..
theorem orderGE_proPush (x y:X) {u:TWords R α n} {m:ℕ} (h:u.OrderGE m) :
    (b.proPush R n b' F x y u).OrderGE m :=
  b.orderGE_lift _ _ _ h
theorem map_proPush {φ:R →+* S} (h:Continuous φ) (x y:X) (u:TWords R α n) :
    Series.map φ (b.proPush R n b' F x y u) = b.proPush S n b' F x y (Series.map φ u) :=
  b.map_lift _ _ φ x y (fun _ => b'.map_proBetti h _) _
theorem trunc_proPush {m:ℕ} (h:Bound.fin m ≤ .fin n)
    (x y:X) (u:TWords R α n) :
    trunc h (b.proPush R n b' F x y u) = b.proPush R m b' F x y (trunc h u) :=
  b.trunc_lift _ _ h x y (fun _ => b'.trunc_proBetti _ _) _
variable [Finite β]
theorem proPush_surjective (hs:Surjective (F.map (x:= x) (y:= y))) :
    Surjective (b.proPush R n b' F x y):= by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q,hq⟩:= hs (.of p)
    exact ⟨b.proBetti R n q,by rw [proPush_proBetti,hq,proBetti_of]⟩
end
theorem proPush_bijective (b':PathBasis Y α) (F:ProPathMap f)
    (hs:Surjective (F.map (x:= x) (y:= y))) :
    Bijective (b.proPush R n b' F x y) :=
  OrzechProperty.bijective_of_surjective_of_injective .id _ injective_id
    (b.proPush_surjective b' F hs)
variable [DecidableEq α]
public def proPushGL (R:Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n:ℕ)
    (b':PathBasis Y α) (F:ProPathMap f)
    (hs:Surjective (F.map (x:= x) (y:= y))) :
    GL (Word α n) R :=
  ((isUnit_toMatrix _).mpr (b.proPush_bijective b' F hs)).unit
section
variable (b':PathBasis Y α) (F:ProPathMap f)
  (hs:Surjective (F.map (x:= x) (y:= y)))
theorem proPushGL_val :
    (b.proPushGL R n b' F hs).val = toMatrix (b.proPush R n b' F x y):= rfl
theorem proPushGL_mulVec (u:TWords R α n) :
    (b.proPushGL R n b' F hs).val *ᵥ u.coeff = (b.proPush R n b' F x y u).coeff :=
  toMatrix_mulVec _ _
theorem proPushGL_proBetti (p:ProPath x y) :
    (b.proPushGL R n b' F hs).val *ᵥ (b.proBetti R n p).coeff =
      (b'.proBetti R n (F.map p)).coeff:= by
  rw [proPushGL_mulVec,proPush_proBetti]
theorem map_proPushGL {φ:R →+* S} (h:Continuous φ) :
    GeneralLinearGroup.map φ (b.proPushGL R n b' F hs) =
      b.proPushGL S n b' F hs :=
  Units.ext ((toMatrix_map_iff (b.proPush R n b' F x y)
    (b.proPush S n b' F x y) φ).mpr (b.map_proPush _ _ h x y))
end
theorem embedding_units {M:Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] [CompactSpace M] :
    Topology.IsEmbedding (Units.val:Mˣ→ _) :=
  (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding
variable {D:Type*} [TopologicalSpace D]
theorem continuous_gl_iff (x y:X) {A:D→ GL (Word α n) R} :
    Continuous A ↔ ∀ p:ProPath x y,
      Continuous (fun d => (A d).val *ᵥ (b.proBetti R n p).coeff):= by
  have:CompactSpace (Matrix (Word α n) (Word α n) R) :=
    inferInstanceAs (CompactSpace (Word α n→ Word α n→ R))
  constructor
  · exact fun h _ => (Units.continuous_val.comp h).matrix_mulVec continuous_const
  intro h
  rw [embedding_units.continuous_iff]
  have hc (v:TWords R α n):Continuous (fun d => (A d).val *ᵥ v.coeff):= by
    induction v using b.betti_induction x y with
    | add v w i j =>
      change Continuous (fun d => (A d).val *ᵥ (v.coeff + w.coeff))
      simp only [mulVec_add]
      exact i.add j
    | smul r v i =>
      change Continuous (fun d => (A d).val *ᵥ (r • v.coeff))
      simp only [mulVec_smul]
      exact (continuous_const (y:= r)).smul i
    | path p => simpa using h (.of p)
  apply continuous_matrix
  intro i j
  simpa [Function.comp_def] using
    (continuous_apply i).comp (hc (.ofFn (Pi.single j 1)))
end PathBasis
end
variable {R S α β:Type u} [CommRing R] [CommRing S] {n:ℕ}
namespace Series
public def magnusImage (R α:Type*) [CommRing R] (n:ℕ):Submonoid (TWords R α n) :=
  MonoidHom.mrange (magnus R (.fin n))
@[simp] theorem magnus_mem (g:FreeGroup α) :
    magnus R (.fin n) g ∈ magnusImage R α n:= ⟨g,rfl⟩
theorem magnusImage_le:magnusImage R α n ≤ principal R α (.fin n):= by
  rintro _ ⟨g,rfl⟩
  exact aug_magnus _
@[simp] theorem aug_magnusImage (a:magnusImage R α n):aug a.val = 1 :=
  magnusImage_le a.property
theorem isUnit_magnusImage (a:magnusImage R α n):IsUnit a.val :=
  isUnit_of_aug_one (aug_magnusImage a)
theorem inverse_mem_magnusImage {a:TWords R α n} (ha:a ∈ magnusImage R α n) :
    Ring.inverse a ∈ magnusImage R α n:= by
  obtain ⟨g,rfl⟩:= ha
  exact ⟨g⁻¹,congrArg Subtype.val (map_inv (magnusPrincipal R (.fin n)) g)⟩
public instance:Group (magnusImage R α n) where
  inv a:= ⟨Ring.inverse a.val,inverse_mem_magnusImage a.property⟩
  inv_mul_cancel a:= Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_magnusImage a))
@[simp] theorem coe_magnusImage_inv (a:magnusImage R α n) :
    (a⁻¹).val = Ring.inverse a.val:= rfl
public def principalProdEquiv:principal R α (.fin n) × R ≃ TWords R α n where
  toFun p:= p.1.val - 1 + algebraMap _ _ p.2
  invFun v:= (⟨v - algebraMap _ _ (aug v) + 1,by simp⟩,aug v)
  left_inv:= by rintro ⟨a,r⟩; simp
  right_inv:= by intro v; simp
theorem card_principal_mul [Finite α] :
    Nat.card (principal R α (.fin n)) * Nat.card R =
      Nat.card R ^ Fintype.card (Word α n):= by
  rw [← Nat.card_prod,Nat.card_congr principalProdEquiv,Nat.card_congr coeffEquiv,
      Nat.card_fun,← Nat.card_eq_fintype_card]
theorem card_principal [Finite α] [Finite R] :
    Nat.card (principal R α (.fin n)) =
      Nat.card R ^ (Fintype.card (Word α n) - 1):= by
  apply mul_right_cancel₀ (show Nat.card R ≠ 0 from Nat.card_pos.ne')
  rw [card_principal_mul,← pow_succ,Nat.sub_add_cancel Fintype.card_pos]
theorem card_magnusImage_dvd [Finite α] :
    Nat.card (magnusImage R α n) ∣ Nat.card R ^ Fintype.card (Word α n):= by
  rw [← card_principal_mul]
  exact dvd_mul_of_dvd_left
    (Subgroup.card_dvd_of_injective _ (Submonoid.inclusion_injective magnusImage_le)) _
theorem card_magnusImage_le [Finite α] [Finite R] :
    Nat.card (magnusImage R α n) ≤ Nat.card R ^ Fintype.card (Word α n) :=
  Nat.le_of_dvd (pow_pos Nat.card_pos _) card_magnusImage_dvd
theorem map_mem_magnusImage (φ:R →+* S) {a:TWords R α n}
    (ha:a ∈ magnusImage R α n):map φ a ∈ magnusImage S α n:= by
  obtain ⟨g,rfl⟩:= ha
  simp
public def mapImage (φ:R →+* S):magnusImage R α n →* magnusImage S α n where
  toFun a:= ⟨map φ a.val,map_mem_magnusImage φ a.property⟩
  map_one':= Subtype.ext (map_one _)
  map_mul' a b:= Subtype.ext (map_mul _ a.val b.val)
@[simp] theorem coe_mapImage (φ:R →+* S) (a:magnusImage R α n) :
    (mapImage φ a).val = map φ a.val:= rfl
theorem mapImage_surjective (φ:R →+* S) :
    Surjective (mapImage (α:= α) (n:= n) φ):= by
  rintro ⟨_,g,rfl⟩
  exact ⟨⟨_,magnus_mem g⟩,Subtype.ext (map_magnus φ g)⟩
end Series
namespace PathBasis
variable (b:PathBasis X α)
@[simp] theorem betti_mem (p:πpath x y) :
    b.betti R n p ∈ magnusImage R α n :=
  magnus_mem _
theorem range_betti :
    Set.range (b.betti R n:πpath x y→ _) = (magnusImage R α n:Set _) :=
  b.equiv.surjective.range_comp _
public def bettiLabel (R:Type u) [CommRing R] (n:ℕ) (p:πpath x y) :
    magnusImage R α n:= ⟨_,b.betti_mem p⟩
@[simp] theorem coe_bettiLabel (p:πpath x y) :
    (b.bettiLabel R n p).val = b.betti R n p:= rfl
theorem bettiLabel_surjective:Surjective (b.bettiLabel R n:πpath x y→ _):= by
  rintro ⟨_,g,rfl⟩
  exact ⟨b.equiv.symm g,Subtype.ext (by simp [betti])⟩
@[simp] theorem bettiLabel_trans (p:πpath x y) (q:πpath y z) :
    b.bettiLabel R n (p.trans q) = b.bettiLabel R n q * b.bettiLabel R n p :=
  Subtype.ext (b.betti_trans p q)
@[simp] theorem bettiLabel_refl (x:X):b.bettiLabel R n (.refl x) = 1 :=
  Subtype.ext (b.betti_refl x)
@[simp] theorem bettiLabel_symm (p:πpath x y) :
    b.bettiLabel R n p.symm = (b.bettiLabel R n p)⁻¹ :=
  Subtype.ext (b.betti_symm _)
@[simp] theorem mapImage_bettiLabel (φ:R →+* S) (p:πpath x y) :
    mapImage φ (b.bettiLabel R n p) = b.bettiLabel S n p :=
  Subtype.ext (b.map_betti φ _)
public def bettiAction (R:Type u) [CommRing R] (n:ℕ) :
    PathAction (fun _:X => magnusImage R α n) where
  act p:= Equiv.mulLeft (b.bettiLabel R n p)
  act_trans p q a:= by simp
@[simp] theorem bettiAction_act (p:πpath x y) (a:magnusImage R α n) :
    (b.bettiAction R n).act p a = b.bettiLabel R n p * a:= rfl
variable [Finite α] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
@[simp] theorem proBetti_mem (p:ProPath x y) :
    b.proBetti R n p ∈ magnusImage R α n:= by
  obtain ⟨q,h⟩:= b.exists_betti_eq (R:= R) (n:= n) p
  rw [← h]
  exact b.betti_mem q
public def proLabel (R:Type u) [CommRing R] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
    (n:ℕ) (p:ProPath x y):magnusImage R α n :=
  ⟨_,b.proBetti_mem p⟩
@[simp] theorem coe_proLabel (p:ProPath x y) :
    (b.proLabel R n p).val = b.proBetti R n p:= rfl
theorem continuous_proLabel :
    Continuous (b.proLabel R n:ProPath x y→ _) :=
  b.continuous_proBetti.subtype_mk _
@[simp] theorem proLabel_of (p:πpath x y) :
    b.proLabel R n (.of p) = b.bettiLabel R n p :=
  Subtype.ext (b.proBetti_of p)
@[simp] theorem proLabel_trans (p:ProPath x y) (q:ProPath y z) :
    b.proLabel R n (p.trans q) = b.proLabel R n q * b.proLabel R n p :=
  Subtype.ext (b.proBetti_trans p q)
@[simp] theorem proLabel_refl (x:X):b.proLabel R n (.refl x) = 1 :=
  Subtype.ext (b.proBetti_refl x)
@[simp] theorem proLabel_symm (p:ProPath x y) :
    b.proLabel R n p.symm = (b.proLabel R n p)⁻¹ :=
  Subtype.ext (b.proBetti_symm p)
@[simp] theorem mapImage_proLabel [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (φ:R →+* S) (p:ProPath x y) :
    mapImage φ (b.proLabel R n p) = b.proLabel S n p :=
  Subtype.ext (b.map_proBetti continuous_of_discreteTopology p)
theorem proLabel_surjective:Surjective (b.proLabel R n:ProPath x y→ _):= by
  intro a
  obtain ⟨p,rfl⟩:= b.bettiLabel_surjective (x:= x) (y:= y) a
  exact ⟨_,b.proLabel_of p⟩
@[simp] theorem bettiAction_proAct (p:ProPath x y) (a:magnusImage R α n) :
    (b.bettiAction R n).proAct p a = b.proLabel R n p * a:= by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.bettiAction R n).lc a).continuous (b.continuous_proLabel.mul continuous_const)
  · simp
theorem proPush_mem [Finite β] (b':PathBasis Y β)
    {f:X→ Y} (F:ProPathMap f) (x y:X) {a:TWords R α n}
    (h:a ∈ magnusImage R α n) :
    b.proPush R n b' F x y a ∈ magnusImage R β n:= by
  obtain ⟨p,rfl⟩:∃ p:πpath x y,b.betti R n p = a:= b.range_betti.symm.subset h
  simp
end PathBasis
namespace Series
variable [Finite α] [DecidableEq α]
public def principalGL:principal R α (.fin n) →* GL (Word α n) R :=
  MonoidHom.toHomUnits
    (leftMatrix.toMonoidHom.comp (principal R α (.fin n)).subtype)
theorem principalGL_val (u:principal R α (.fin n)) :
    (principalGL u).val = leftMatrix u.val:= rfl
theorem leftMatrix_injective :
    Injective (leftMatrix (R:= R) (α:= α) (n:= n)):= by
  intro f g h
  have e:= congrArg (fun A => A *ᵥ (1:TWords R α n).coeff) h
  rw [leftMatrix_mulVec,leftMatrix_mulVec,mul_one,mul_one] at e
  exact coeff_injective e
theorem principalGL_injective :
    Injective (principalGL (R:= R) (α:= α) (n:= n)) :=
  fun _ _ h => Subtype.ext (leftMatrix_injective (congrArg Units.val h))
public def labelGL:magnusImage R α n →* GL (Word α n) R :=
  principalGL.comp (Submonoid.inclusion magnusImage_le)
theorem labelGL_val (a:magnusImage R α n) :
    (labelGL a).val = leftMatrix a.val:= rfl
theorem labelGL_injective :
    Injective (labelGL (R:= R) (α:= α) (n:= n)) :=
  principalGL_injective.comp (Submonoid.inclusion_injective _)
@[simp] theorem map_labelGL (φ:R →+* S) (a:magnusImage R α n) :
    GeneralLinearGroup.map φ (labelGL a) = labelGL (mapImage φ a) :=
  Units.ext (map_leftMatrix _ _)
end Series
namespace PathBasis
variable [Finite α] [DecidableEq α] (b:PathBasis X α)
theorem transportGL_same_eq (a:X) (p:πpath x y) :
    b.transportGL R n b a p = labelGL (b.bettiLabel R n p) :=
  Units.ext (b.transportGL_same a p)
public def glAction (R:Type u) [CommRing R] (n:ℕ) :
    PathAction (fun _:X => GL (Word α n) R) where
  act p:= Equiv.mulLeft (labelGL (b.bettiLabel R n p))
  act_trans p q g:= by
    change labelGL _ * g = _
    rw [bettiLabel_trans,map_mul,mul_assoc]
    rfl
@[simp] theorem glAction_act (p:πpath x y) (g:GL (Word α n) R) :
    (b.glAction R n).act p g = labelGL (b.bettiLabel R n p) * g:= rfl
variable [Finite R] [TopologicalSpace R] [DiscreteTopology R]
@[simp] theorem glAction_proAct (p:ProPath x y) (g:GL (Word α n) R) :
    (b.glAction R n).proAct p g = labelGL (b.proLabel R n p) * g:= by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.glAction R n).lc g).continuous
      ((show Continuous (fun a => labelGL a * g) from
        continuous_of_discreteTopology).comp b.continuous_proLabel)
  · simp
variable {f:X→ Y} (b':PathBasis Y α) (F:ProPathMap f)
theorem proPushGL_transport (p:ProPath x y)
    (h:Surjective (F.map (x:= w) (y:= x)))
    (k:Surjective (F.map (x:= w) (y:= y))) :
    b.proPushGL R n b' F k * labelGL (b.proLabel R n p) =
      labelGL (b'.proLabel R n (F.map p)) * b.proPushGL R n b' F h:= by
  apply b.gl_ext_pro w x
  intro q
  rw [Units.val_mul,Units.val_mul,← mulVec_mulVec,← mulVec_mulVec,
    proPushGL_proBetti,labelGL_val,labelGL_val,leftMatrix_mulVec,leftMatrix_mulVec,
    coe_proLabel,coe_proLabel,← proBetti_trans,proPushGL_proBetti,F.map_trans,
    proBetti_trans]
end PathBasis
end OAT.Curves
end
end
end

-- Deep.Et.Basis
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAT.OverPoint
variable {X Y:Scheme.{0}}
public structure AffineBasis (x:X.GeomPt) where
  Idx:Type
  [order:Preorder Idx]
  [directed:IsDirectedOrder Idx]
  [nonempty:Nonempty Idx]
  ring:Idx→ Type
  [cr:∀ i,CommRing (ring i)]
  map (i:Idx):Sp (ring i) ⟶ X
  [et:∀ i,Etale (map i)]
  pt (i:Idx):x.Lift (map i)
  trans {i j:Idx} (h:i ≤ j):Sp (ring j) ⟶ Sp (ring i)
  trans_id (i:Idx):trans (le_refl i) = 𝟙 _
  trans_comp {i j k:Idx} (h₁:i ≤ j) (h₂:j ≤ k) :
    (trans h₂ ≫ trans h₁) = trans (h₁.trans h₂)
  trans_map {i j:Idx} (h:i ≤ j):(trans h ≫ map i) = map j
  pt_trans {i j:Idx} (h:i ≤ j):((pt j).hom ≫ trans h) = (pt i).hom
  dominates (i:Idx) {Y:Scheme.{0}} (f:Y ⟶ Sp (ring i)) [Etale f]
    (t:(pt i).up.Lift f) :
    ∃ j,∃ h:i ≤ j,∃ g:Sp (ring j) ⟶ Y,(g ≫ f) = trans h ∧ ((pt j).hom ≫ g) = t.hom
namespace AffineBasis
public noncomputable instance _inst_2dc2_order_1:{X:AlgebraicGeometry.Scheme.{0}}→ {x:X.GeomPt}→ (self:OAT.OverPoint.AffineBasis x)→ Preorder.{0} self.Idx:= @_root_.OAT.OverPoint.AffineBasis.order
public noncomputable instance _inst_2dc2_directed_2:∀ {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x),IsDirectedOrder.{0} self.Idx:= @_root_.OAT.OverPoint.AffineBasis.directed
public noncomputable instance _inst_2dc2_nonempty_3:∀ {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x),Nonempty.{1} self.Idx:= @_root_.OAT.OverPoint.AffineBasis.nonempty
public noncomputable instance _inst_2dc2_cr_4:{X:AlgebraicGeometry.Scheme.{0}}→ {x:X.GeomPt}→ (self:OAT.OverPoint.AffineBasis x)→ (i:self.Idx)→ CommRing.{0} (self.ring i):= @_root_.OAT.OverPoint.AffineBasis.cr
public noncomputable instance _inst_2dc2_et_5:∀ {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x) (i:self.Idx),AlgebraicGeometry.Etale.{0} (self.map i):= @_root_.OAT.OverPoint.AffineBasis.et
@[simp] theorem _simp_trans_id {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x) (i:self.Idx):self.trans (le_refl i) = 𝟙 _:= self.trans_id i
@[simp] theorem _simp_trans_comp {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x) {i j k:self.Idx} (h₁:i ≤ j) (h₂:j ≤ k):(self.trans h₂ ≫ self.trans h₁) = self.trans (h₁.trans h₂):= self.trans_comp h₁ h₂
@[simp] theorem trans_comp_assoc {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x) {i j k:self.Idx} (h₁:i ≤ j) (h₂:j ≤ k) {Z:AlgebraicGeometry.Scheme.{0}} (h:AlgebraicGeometry.Sp (self.ring i) ⟶ Z):(self.trans h₂ ≫ ((self.trans h₁ ≫ h))) = (self.trans (h₁.trans h₂) ≫ h):= by rw [← CategoryTheory.Category.assoc,self.trans_comp h₁ h₂]
@[simp] theorem _simp_2dc2_trans_map_8:∀ {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x) {i j:self.Idx} (h:LE.le.{0} i j),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (self.trans h) (self.map i)) (self.map j):= @_root_.OAT.OverPoint.AffineBasis.trans_map
@[simp] theorem trans_map_assoc:∀ {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x) {i j:self.Idx} (h:LE.le.{0} i j) {Z:AlgebraicGeometry.Scheme.{0}} (h_1:Quiver.Hom.{0,1} X Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (self.trans h) (CategoryTheory.CategoryStruct.comp.{0,1} (self.map i) h_1)) (CategoryTheory.CategoryStruct.comp.{0,1} (self.map j) h_1):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.AffineBasis.trans_map]
@[simp] theorem _simp_2dc2_pt_trans_9:∀ {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x) {i j:self.Idx} (h:LE.le.{0} i j),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.hom.{1} (self.pt j)) (self.trans h)) (OAT.OverPoint.Lift.hom.{1} (self.pt i)):= @_root_.OAT.OverPoint.AffineBasis.pt_trans
@[simp] theorem pt_trans_assoc:∀ {X:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} (self:OAT.OverPoint.AffineBasis x) {i j:self.Idx} (h:LE.le.{0} i j) {Z:AlgebraicGeometry.Scheme.{0}} (h_1:Quiver.Hom.{0,1} (AlgebraicGeometry.Sp.{0} (self.ring i)) Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.hom.{1} (self.pt j)) (CategoryTheory.CategoryStruct.comp.{0,1} (self.trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.hom.{1} (self.pt i)) h_1):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.AffineBasis.pt_trans]
variable {x:X.GeomPt} (B:x.AffineBasis)
lemma exists_factor {f:Y ⟶ X} [Etale f] (t:x.Lift f) :
    ∃ i,∃ g:Sp (B.ring i) ⟶ Y,(g ≫ f) = B.map i ∧ ((B.pt i).hom ≫ g) = t.hom:= by
  obtain ⟨i⟩:= B.nonempty
  let p:= pullback.lift (B.pt i).hom t.hom ((B.pt i).fac.trans t.fac.symm)
  obtain ⟨j,h,g,hg₁,hg₂⟩:= B.dominates i (pullback.fst (B.map i) f)
    ⟨p,pullback.lift_fst ..⟩
  change _ = p at hg₂
  refine ⟨j,(g ≫ pullback.snd _ _),?_,?_⟩
  · rw [Category.assoc,← pullback.condition,← Category.assoc,hg₁,trans_map]
  · rw [← Category.assoc,hg₂]; exact pullback.lift_snd ..
end AffineBasis
public structure SmallAtlas (X:Scheme.{0}) where
  Idx:Type
  ring:Idx→ Type
  [cr:∀ i,CommRing (ring i)]
  map (i:Idx):Sp (ring i) ⟶ X
  [et:∀ i,Etale (map i)]
  covers {Y:Scheme.{0}} (f:Y ⟶ X) [Etale f] (y:Y) :
    ∃ i,∃ g:Sp (ring i) ⟶ Y,IsOpenImmersion g ∧ (g ≫ f) = map i ∧ y ∈ Set.range g
public noncomputable instance _inst_2dc2_cr_10:{X:AlgebraicGeometry.Scheme.{0}}→ (self:OAT.OverPoint.SmallAtlas X)→ (i:self.Idx)→ CommRing.{0} (self.ring i):= @_root_.OAT.OverPoint.SmallAtlas.cr
public noncomputable instance _inst_2dc2_et_11:∀ {X:AlgebraicGeometry.Scheme.{0}} (self:OAT.OverPoint.SmallAtlas X) (i:self.Idx),AlgebraicGeometry.Etale.{0} (self.map i):= @_root_.OAT.OverPoint.SmallAtlas.et
public instance:Nonempty (SmallAtlas X):= by
  let e:= equivSmallModel.{0} X.AffineEtale
  let R (i):= (e.inverse.obj i).left.unop
  refine ⟨{
    Idx:= SmallModel.{0} X.AffineEtale
    ring:= fun i => R i
    map:= fun i => (e.inverse.obj i).hom
    et:= fun i => (e.inverse.obj i).prop
    covers:= ?_
  }⟩
  intro Y f _ y
  obtain ⟨A,g,hg,⟨a,ha⟩,-⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x:= y) (U:= ⊤) trivial
  let U:= Scheme.AffineEtale.mk ((g ≫ f))
  let i:= e.functor.obj U
  let h:= (Scheme.AffineEtale.Spec X ⋙ Scheme.Etale.forget X).mapIso (e.unitIso.app U).symm
  let l:Sp (R i) ⟶ Spec A:= h.hom.left
  have:IsIso l:= CategoryTheory.Functor.map_isIso (CategoryTheory.Over.forget X) h.hom
  refine ⟨i,(l ≫ g),inferInstance,?_,?_⟩
  · rw [Category.assoc]
    exact Over.w h.hom
  · obtain ⟨b,hb⟩:= l.surjective a
    exact ⟨b,show g (l b) = _ by rw [hb,ha]⟩
namespace SmallAtlas
variable (A:SmallAtlas X) (x:X.GeomPt)
public structure Nbhd where
  i:A.Idx
  pt:x.Lift (A.map i)
namespace Nbhd
variable {A x}
public abbrev sp (N:A.Nbhd x):= Sp (A.ring N.i)
public abbrev map (N:A.Nbhd x):N.sp ⟶ X:= A.map N.i
public structure Hom (M N:A.Nbhd x) where
  left:M.sp ⟶ N.sp
  w:(left ≫ N.map) = M.map
  fac:(M.pt.hom ≫ left) = N.pt.hom
theorem _root_.OAT.OverPoint.SmallAtlas.Nbhd.Hom.ext {X:AlgebraicGeometry.Scheme.{0}} {A:OAT.OverPoint.SmallAtlas X} {x:X.GeomPt} {M N:A.Nbhd x} {x_1 y:M.Hom N}:Eq.{1} x_1.left y.left→ Eq.{1} x_1 y:= by cases x_1; cases y; intros; simp_all
theorem _root_.OAT.OverPoint.SmallAtlas.Nbhd.Hom.ext_iff {X:AlgebraicGeometry.Scheme.{0}} {A:OAT.OverPoint.SmallAtlas X} {x:X.GeomPt} {M N:A.Nbhd x} {x_1 y:M.Hom N}:Eq.{1} x_1 y ↔ Eq.{1} x_1.left y.left:= by cases x_1; cases y; simp
@[simp] theorem _simp_2dc2_w_12:∀ {X:AlgebraicGeometry.Scheme.{0}} {A:OAT.OverPoint.SmallAtlas X} {x:X.GeomPt} {M N:A.Nbhd x} (self:M.Hom N),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} self.left N.map) M.map:= @_root_.OAT.OverPoint.SmallAtlas.Nbhd.Hom.w
@[simp] theorem Hom.w_assoc:∀ {X:AlgebraicGeometry.Scheme.{0}} {A:OAT.OverPoint.SmallAtlas X} {x:X.GeomPt} {M N:A.Nbhd x} (self:M.Hom N) {Z:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} X Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} self.left (CategoryTheory.CategoryStruct.comp.{0,1} N.map h)) (CategoryTheory.CategoryStruct.comp.{0,1} M.map h):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.SmallAtlas.Nbhd.Hom.w]
@[simp] theorem _simp_2dc2_fac_13:∀ {X:AlgebraicGeometry.Scheme.{0}} {A:OAT.OverPoint.SmallAtlas X} {x:X.GeomPt} {M N:A.Nbhd x} (self:M.Hom N),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.hom.{1} M.pt) self.left) (OAT.OverPoint.Lift.hom.{1} N.pt):= @_root_.OAT.OverPoint.SmallAtlas.Nbhd.Hom.fac
@[simp] theorem Hom.fac_assoc:∀ {X:AlgebraicGeometry.Scheme.{0}} {A:OAT.OverPoint.SmallAtlas X} {x:X.GeomPt} {M N:A.Nbhd x} (self:M.Hom N) {Z:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} N.sp Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.hom.{1} M.pt) (CategoryTheory.CategoryStruct.comp.{0,1} self.left h)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.hom.{1} N.pt) h):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.SmallAtlas.Nbhd.Hom.fac]
public instance:SmallCategory (A.Nbhd x) where
  Hom:= Hom
  id M:= ⟨𝟙 _,Category.id_comp _,Category.comp_id _⟩
  comp f g:= ⟨(f.left ≫ g.left),by simp,by simp⟩
  id_comp _:= Hom.ext (Category.id_comp _)
  comp_id _:= Hom.ext (Category.comp_id _)
  assoc _ _ _:= Hom.ext (Category.assoc ..)
variable (A)
private lemma factor {f:Y ⟶ X} [Etale f] (t:x.Lift f) :
    ∃ N:A.Nbhd x,∃ g:N.sp ⟶ Y,(g ≫ f) = N.map ∧ (N.pt.hom ≫ g) = t.hom:= by
  obtain ⟨i,g,hg,h,ht⟩:= A.covers f t.up.center
  obtain ⟨s⟩:= (t.up.nonempty_lift_iff g).mpr ht
  exact ⟨⟨i,s.hom,by rw [← h,s.fac_assoc]; exact t.fac⟩,g,h,s.fac⟩
variable {A}
private lemma factor' (N:A.Nbhd x) {f:Y ⟶ N.sp} [Etale f] (t:N.pt.up.Lift f) :
    ∃ M:A.Nbhd x,∃ u:M ⟶ N,∃ g:M.sp ⟶ Y,
      (g ≫ f) = u.left ∧ (M.pt.hom ≫ g) = t.hom:= by
  obtain ⟨M,g,h₁,h₂⟩:= factor A (x:= x) (f:= (f ≫ N.map))
    ⟨t.hom,by rw [t.fac_assoc]; exact N.pt.fac⟩
  change _ = t.hom at h₂
  refine ⟨M,⟨(g ≫ f),by rwa [Category.assoc],?_⟩,g,rfl,h₂⟩
  rw [← Category.assoc,h₂]; exact t.fac
public instance:IsCofiltered (A.Nbhd x) where
  nonempty:= by
    obtain ⟨N,-⟩:= factor A (x:= x) (f:= 𝟙 X) ⟨x.hom,Category.comp_id _⟩
    exact ⟨N⟩
  cone_objs M N:= by
    let p:= pullback.lift M.pt.hom N.pt.hom (M.pt.fac.trans N.pt.fac.symm)
    obtain ⟨T,u,g,h₁,h₂⟩:= factor' M (f:= pullback.fst M.map N.map)
      ⟨p,pullback.lift_fst ..⟩
    change _ = p at h₂
    refine ⟨T,u,⟨(g ≫ pullback.snd _ _),?_,?_⟩,trivial⟩
    · rw [Category.assoc,← pullback.condition,← Category.assoc,h₁,u.w]
    · rw [← Category.assoc,h₂]; exact pullback.lift_snd ..
  cone_maps {M N} u v:= by
    have:= isOpenImmersion_equalizer N.map (u.w.trans v.w.symm)
    obtain ⟨t⟩:= (M.pt.up.nonempty_lift_equalizer u.left v.left).mpr
      ((push_eq_iff ..).mpr (u.fac.trans v.fac.symm))
    obtain ⟨T,a,g,h,-⟩:= factor' M t
    refine ⟨T,a,Hom.ext ?_⟩
    change (a.left ≫ u.left) = (a.left ≫ v.left)
    rw [← h,Category.assoc,Category.assoc,equalizer.condition]
private lemma factors_initial {C D:Type} [SmallCategory C] [SmallCategory D]
    (F:C ⥤ D) [IsCofiltered C] [F.Initial] {d:D} {c:C} (f:d ⟶ F.obj c) :
    ∃ k,∃ u:k ⟶ c,∃ v:F.obj k ⟶ d,(v ≫ f) = F.map u:= by
  obtain ⟨a,⟨g⟩⟩:= (F.initial_iff_of_isCofiltered.mp inferInstance).1 d
  obtain ⟨b,p,q,-⟩:= IsCofilteredOrEmpty.cone_objs a c
  obtain ⟨k,t,ht⟩:= Functor.Initial.exists_eq F ((F.map p ≫ g ≫ f)) (F.map q)
  exact ⟨k,(t ≫ q),(F.map t ≫ F.map p ≫ g),by rw [Category.assoc,Category.assoc,ht,F.map_comp]⟩
open Opposite
variable (A x) in
include A in
private theorem basis_exists:Nonempty (AffineBasis x):= by
  obtain ⟨I,_,_,_,G,_⟩:= IsFiltered.exists_directed (A.Nbhd x)ᵒᵖ
  let F:= G.leftOp
  have:F.Initial:= by unfold F; infer_instance
  refine ⟨{
    Idx:= I
    ring:= fun i => A.ring (F.obj (op i)).i
    map:= fun i => (F.obj (op i)).map
    pt:= fun i => (F.obj (op i)).pt
    trans:= fun h => (F.map (homOfLE h).op).left
    trans_id:= fun i => congrArg Hom.left (F.map_id _)
    trans_comp:= ?_
    trans_map:= fun _ => Hom.w _
    pt_trans:= fun _ => Hom.fac _
    dominates:= ?_
  }⟩
  · intro i j k h₁ h₂
    exact congrArg Hom.left (F.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm
  · intro i Y f _ t
    obtain ⟨M,u,g,h₁,h₂⟩:= factor' (F.obj (op i)) t
    obtain ⟨k,p,q,h⟩:= factors_initial F u
    refine ⟨k.unop,leOfHom p.unop,(q.left ≫ g),?_,?_⟩
    · rw [Category.assoc,h₁]
      exact congrArg Hom.left h
    · rw [q.fac_assoc,h₂]
end Nbhd
end SmallAtlas
public instance (x:X.GeomPt):Nonempty (AffineBasis x) :=
  SmallAtlas.Nbhd.basis_exists (Classical.ofNonempty:SmallAtlas X) x
public def basis (x:X.GeomPt):AffineBasis x:= Classical.ofNonempty
end OAT.OverPoint
end
end
end

-- Deep.Et.Strict
section
section
open CategoryTheory Limits AlgebraicGeometry
open IsLocalRing
noncomputable section
namespace OAT
variable {X Y Z:Scheme.{0}} {R:Type} [CommRing R]
lemma spMap_inj {S:Type} [CommRing S]:Function.Injective (Sp.map (A:= R) (B:= S)) :=
  Function.LeftInverse.injective (g:= Sp.pre) Sp.pre_map
lemma isOpenImmersion_of_section (f:Y ⟶ X)
    [IsOpenImmersion (pullback.diagonal f)] (s:X ⟶ Y) (hs:(s ≫ f) = 𝟙 _) :
    IsOpenImmersion s:= by
  let P:MorphismProperty Scheme.{0}:= @IsOpenImmersion
  have:P.HasOfPostcompProperty P.diagonal :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal ..).mpr le_rfl
  exact P.of_postcomp (W':= P.diagonal) s f (by rw [MorphismProperty.diagonal_iff]; unfold P; infer_instance)
    (by rw [hs]; exact P.id_mem _)
lemma section_rigidity (f:Y ⟶ X) (s:X ⟶ Y) [IsOpenImmersion s]
    (hs:(s ≫ f) = 𝟙 _) (g:Z ⟶ Y) (h:Set.range g ⊆ Set.range s) :
    (((g ≫ f)) ≫ s) = g:= by
  rw [← IsOpenImmersion.lift_fac s g h,Category.assoc _ _ f,hs,Category.comp_id]
public structure IsStrictCenter (a:X):Prop where
  section_through:∀ {Y:Scheme.{0}} (f:Y ⟶ X) [Etale f] (y:Y),f y = a →
    ∃ s:X ⟶ Y,(s ≫ f) = 𝟙 _ ∧ s a = y
namespace IsStrictCenter
variable {a:X} (ha:IsStrictCenter a)
include ha
lemma isIso (f:Y ⟶ X) [IsOpenImmersion f] (h:a ∈ Set.range f):IsIso f:= by
  obtain ⟨y,h⟩:= h
  obtain ⟨s,hs,-⟩:= ha.section_through f y h
  exact ⟨s,(cancel_mono f).mp (by simp [hs]),hs⟩
lemma eq_top (U:X.Opens) (h:a ∈ U):U = ⊤:= by
  have:= ha.isIso U.ι ⟨⟨a,h⟩,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨t,rfl⟩:= U.ι.surjective x
  exact t.property
lemma specializes (x:X):x ⤳ a:= by
  rw [specializes_iff_forall_open]
  intro s hs h
  change x ∈ (⟨s,hs⟩:X.Opens)
  rw [ha.eq_top ⟨s,hs⟩ h]
  trivial
lemma isClosed:IsClosed ({a}:Set X):= by
  apply isClosed_of_closure_subset
  intro x hx
  exact ((ha.specializes x).antisymm (specializes_iff_mem_closure.mpr hx)).eq
lemma hom_ext {u v:X ⟶ Y} (f:Y ⟶ Z) [IsOpenImmersion (pullback.diagonal f)]
    (h:(u ≫ f) = (v ≫ f)) {T:Scheme.{0}} (p:T ⟶ X)
    (hp:a ∈ Set.range p) (h':(p ≫ u) = (p ≫ v)) :
    u = v:= by
  obtain ⟨t,ht⟩:= hp
  have:= OverPoint.isOpenImmersion_equalizer f h
  have:= ha.isIso (equalizer.ι u v)
    ⟨equalizer.lift p h' t,by rw [← Scheme.Hom.comp_apply,equalizer.lift_ι,ht]⟩
  exact (cancel_epi _).mp (equalizer.condition u v)
lemma eq_of_center {u v:X ⟶ Y} (f:Y ⟶ X) [IsOpenImmersion (pullback.diagonal f)]
    (hu:(u ≫ f) = 𝟙 _) (hv:(v ≫ f) = 𝟙 _) (h:u a = v a) :
    u = v:= by
  have:= isOpenImmersion_of_section f v hv
  have H:= ha.eq_top (u ⁻¹ᵁ v.opensRange) ⟨a,h.symm⟩
  have w:Set.range u ⊆ Set.range v:= by
    rintro _ ⟨x,rfl⟩
    change x ∈ u ⁻¹ᵁ v.opensRange
    rw [H]
    trivial
  simpa [hu] using (section_rigidity f v hv u w).symm
variable {K:Type} [Field K]
lemma section_with (f:Y ⟶ X) [Etale f] (p:Sp K ⟶ Y) (hp:f (p default) = a) :
    ∃ s:X ⟶ Y,(s ≫ f) = 𝟙 _ ∧ (((p ≫ f)) ≫ s) = p:= by
  obtain ⟨s,h₁,h₂⟩:= ha.section_through f _ hp
  have:= isOpenImmersion_of_section f s h₁
  refine ⟨s,h₁,section_rigidity f s h₁ p ?_⟩
  rintro _ ⟨t,rfl⟩
  rw [Subsingleton.elim t default]
  exact ⟨a,h₂⟩
lemma exists_lift (f:Y ⟶ Z) [Etale f] (g:X ⟶ Z)
    (p:Sp K ⟶ Y) (q:Sp K ⟶ X) (hq:q default = a)
    (h:(p ≫ f) = (q ≫ g)) :
    ∃ l:X ⟶ Y,(l ≫ f) = g ∧ (q ≫ l) = p:= by
  let t:= pullback.lift p q h
  have ht:(t ≫ pullback.snd f g) = q:= pullback.lift_snd ..
  obtain ⟨s,h₁,h₂⟩:= ha.section_with (pullback.snd f g) t
    (by rw [← Scheme.Hom.comp_apply,ht,hq])
  refine ⟨(s ≫ pullback.fst _ _),?_,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,h₁,Category.id_comp]
  · rw [← Category.assoc,← ht,h₂]
    exact pullback.lift_fst ..
lemma of_iso (e:X ⟶ Y) [IsIso e]:IsStrictCenter (e a):= by
  constructor
  intro Z f _ z hz
  obtain ⟨s,h₁,h₂⟩:= ha.section_through ((f ≫ inv e)) z
    (by rw [Scheme.Hom.comp_apply,hz,← Scheme.Hom.comp_apply,IsIso.hom_inv_id]; rfl)
  refine ⟨(inv e ≫ s),?_,?_⟩
  · apply (cancel_mono (inv e)).mp
    simp [h₁]
  · rw [← Scheme.Hom.comp_apply,IsIso.hom_inv_id_assoc,h₂]
end IsStrictCenter
namespace Hensel
variable [HenselianLocalRing R]
open IsLocalRing
lemma affine_smooth_section {A:Type} [CommRing A]
    (f:Sp A ⟶ Sp R) [Smooth f]
    (p:Sp (ResidueField R) ⟶ Sp A) (h:(p ≫ f) = Sp.map (residue R)) :
    ∃ s:Sp R ⟶ Sp A,(s ≫ f) = 𝟙 _ ∧ (Sp.map (residue R) ≫ s) = p:= by
  obtain ⟨f,rfl⟩:∃ f',Sp.map f' = f:= ⟨_,Sp.map_pre _⟩
  obtain ⟨p,rfl⟩:∃ p',Sp.map p' = p:= ⟨_,Sp.map_pre _⟩
  let:= f.toAlgebra
  have:Algebra.Smooth R A :=
    (HasRingHomProperty.Spec_iff (P:= @Smooth)).mp (show Smooth (Sp.map f) from inferInstance)
  rw [← Sp.map_comp] at h
  obtain ⟨g,hg⟩:= smooth_lift (R:= R) (A:= R)
    { p with commutes':= DFunLike.congr_fun (spMap_inj h) }
  refine ⟨Sp.map g.toRingHom,?_,?_⟩
  · rw [← Sp.map_comp,← Sp.map_id]
    exact congrArg _ (RingHom.ext g.commutes)
  · rw [← Sp.map_comp]
    exact congrArg _ (RingHom.ext hg)
lemma smooth_section (f:X ⟶ Sp R) [Smooth f]
    (p:Sp (ResidueField R) ⟶ X) (h:(p ≫ f) = Sp.map (residue R)) :
    ∃ s:Sp R ⟶ X,(s ≫ f) = 𝟙 _ ∧ (Sp.map (residue R) ≫ s) = p:= by
  obtain ⟨A,j,_,hj,-⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (x:= p default) (U:= ⊤) trivial
  have w:Set.range p ⊆ Set.range j:= by
    rintro _ ⟨t,rfl⟩
    rwa [Subsingleton.elim t default]
  obtain ⟨s,hs₁,hs₂⟩:= affine_smooth_section ((j ≫ f)) (IsOpenImmersion.lift j p w)
    (by rw [IsOpenImmersion.lift_fac_assoc,h])
  exact ⟨(s ≫ j),by rw [Category.assoc,hs₁],by
    rw [← Category.assoc,hs₂,IsOpenImmersion.lift_fac]⟩
lemma exists_lift (f:X ⟶ Y) [Smooth f] (g:Sp R ⟶ Y)
    (p:Sp (ResidueField R) ⟶ X)
    (h:(p ≫ f) = (Sp.map (residue R) ≫ g)) :
    ∃ l:Sp R ⟶ X,(l ≫ f) = g ∧ (Sp.map (residue R) ≫ l) = p:= by
  obtain ⟨s,h₁,h₂⟩:= smooth_section (pullback.snd f g) (pullback.lift _ _ h)
    (pullback.lift_snd ..)
  exact ⟨(s ≫ pullback.fst _ _),by
    rw [Category.assoc,pullback.condition,← Category.assoc,h₁,Category.id_comp],by
    rw [← Category.assoc,h₂,pullback.lift_fst]⟩
end Hensel
lemma spMap_field_closed [IsLocalRing R] {K:Type} [Field K] (f:R →+* K)
    [IsLocalHom f] (x:Sp K) :
    Sp.map f x = closedPoint R:= by
  rw [Subsingleton.elim x (closedPoint K)]
  exact comap_closedPoint f
lemma isStrictCenter_closedPoint (R:Type) [CommRing R] [StrictHenselian R] :
    IsStrictCenter (X:= Sp R) (closedPoint R) where
  section_through f _ y hy:= by
    obtain ⟨p,hp₁,hp₂⟩:= Scheme.exists_fac_of_etale_of_isSepClosed f (Sp.map (residue R)) y
      (hy.trans (spMap_field_closed ..).symm)
    obtain ⟨s,h₁,h₂⟩:= Hensel.smooth_section f p hp₁
    exact ⟨s,h₁,by rw [← h₂,Scheme.Hom.comp_apply,spMap_field_closed] at hp₂; exact hp₂⟩
lemma isStrictCenter_field {K:Type} [Field K] [IsSepClosed K] (a:Sp K) :
    IsStrictCenter a:= by
  rw [Subsingleton.elim a (closedPoint K)]
  exact isStrictCenter_closedPoint _
open Polynomial
open scoped Polynomial
namespace StrictHenselian
lemma of_lift_simple [IsLocalRing R] {K:Type*} [Field K] [IsSepClosed K]
    (v:R →+* K) [IsLocalHom v]
    (h:∀ p:R[X],p.Monic→ ∀ a:K,p.eval₂ v a = 0 →
      p.derivative.eval₂ v a ≠ 0→ ∃ r:R,p.IsRoot r ∧ v r = a) :
    StrictHenselian R:= by
  let f:= ResidueField.lift v
  have he:f.comp (residue R) = v:= by ext; simp [f]
  have he₁ (p:R[X]) (a:ResidueField R):p.eval₂ v (f a) = f (aeval a p):= by
    rw [← he,aeval_def,ResidueField.algebraMap_eq]
    rw [← eval₂_map,eval₂_at_apply,Polynomial.eval_map]
  have:HenselianLocalRing R:= by
    apply ((HenselianLocalRing.TFAE R).out 0 1 rfl rfl).mpr
    intro p hp a ha ha'
    obtain ⟨r,hr,hr'⟩:= h p hp (f a) (by rw [he₁,ha,map_zero])
      (by rw [he₁,_root_.map_ne_zero]; exact ha')
    exact ⟨r,hr,f.injective ((DFunLike.congr_fun he r).trans hr')⟩
  refine ⟨IsSepClosed.of_exists_root _ fun p hm hi hs => ?_⟩
  obtain ⟨a,ha⟩:= IsSepClosed.exists_eval₂_eq_zero f p hi.degree_pos.ne' hs
  have ha':p.derivative.eval₂ f a ≠ 0:= by
    have:= IsCoprime.map hs (eval₂RingHom f a)
    change IsCoprime (p.eval₂ f a) (p.derivative.eval₂ f a) at this
    intro h0; simp [ha,h0] at this
  obtain ⟨q,rfl,-,hq⟩:= lifts_and_natDegree_eq_and_monic
    (f:= residue R) (p.lifts_iff_coeff_lifts.mpr (fun _ => residue_surjective _)) hm
  rw [derivative_map] at ha'
  rw [eval₂_map,he] at ha ha'
  obtain ⟨r,hr,-⟩:= h q hq a ha ha'
  exact ⟨residue R r,by rw [Polynomial.eval_map,eval₂_at_apply,hr,map_zero]⟩
end StrictHenselian
namespace Hensel
variable {A:Type} [CommRing A] {K:Type} [Field K]
public def EtaleLifting (i:A →+* R) (v:R →+* K):Prop :=
  ∀ {B:Type} [CommRing B] (f:A →+* B),RingHom.Etale f →
    ∀ g:B →+* K,g.comp f = v.comp i →
      ∃ u:B →+* R,u.comp f = i ∧ v.comp u = g
namespace EtaleLifting
variable {i:A →+* R} {v:R →+* K} (h:EtaleLifting i v)
lemma of_scheme
    (h:∀ {Y:Scheme.{0}} (f:Y ⟶ Sp A) [Etale f]
      (g:Sp K ⟶ Y),(g ≫ f) = (Sp.map v ≫ Sp.map i) →
        ∃ u:Sp R ⟶ Y,(u ≫ f) = Sp.map i ∧ (Sp.map v ≫ u) = g) :
    EtaleLifting i v:= by
  intro B _ f hf g he
  have:Etale (Sp.map f):= HasRingHomProperty.Spec_iff.mpr hf
  obtain ⟨u,h₁,h₂⟩:= h (Sp.map f) (Sp.map g)
    (by rw [← Sp.map_comp,he,Sp.map_comp])
  exact ⟨Sp.pre u,spMap_inj (by rw [Sp.map_comp,Sp.map_pre,h₁]),
    spMap_inj (by rw [Sp.map_comp,Sp.map_pre,h₂])⟩
include h
lemma isUnit (a:A) (ha:IsUnit (v (i a))):IsUnit (i a):= by
  obtain ⟨u,hu,-⟩:= h (algebraMap A (Localization.Away a))
    (RingHom.etale_algebraMap.mpr inferInstance)
    (IsLocalization.Away.lift a (g:= v.comp i) ha) (by ext; simp)
  rw [← hu]
  exact (IsLocalization.Away.algebraMap_isUnit a).map u
lemma lift_simple (p:A[X]) (hp:p.Monic) (a:K)
    (ha:p.eval₂ (v.comp i) a = 0)
    (ha':p.derivative.eval₂ (v.comp i) a ≠ 0) :
    ∃ r:R,(p.map i).IsRoot r ∧ v r = a:= by
  let P:StandardEtalePair A:= ⟨p,hp,derivative p,1,0,1,by simp⟩
  let:= (v.comp i).toAlgebra
  let g:= P.lift a ⟨ha,isUnit_iff_ne_zero.mpr ha'⟩
  obtain ⟨u,h₁,h₂⟩:= h (algebraMap A P.Ring)
    (RingHom.etale_algebraMap.mpr inferInstance) g.toRingHom
    (RingHom.ext g.commutes)
  refine ⟨u P.X,?_,(DFunLike.congr_fun h₂ _).trans (P.lift_X ..)⟩
  let:= i.toAlgebra
  let f:P.Ring →ₐ[A] R:= { u with commutes':= DFunLike.congr_fun h₁ }
  rw [Polynomial.IsRoot,Polynomial.eval_map]
  exact (P.hasMap_X.map f).1
end EtaleLifting
end Hensel
lemma isLocalRing_of_local {R S:Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (f:R →+* S) [IsLocalHom f]:IsLocalRing R:= by
  have:= f.domain_nontrivial
  apply of_isUnit_or_isUnit_of_isUnit_add
  intro x y h
  rw [← isUnit_map_iff f,← isUnit_map_iff f y]
  exact isUnit_or_isUnit_of_isUnit_add (by rw [← map_add]; exact h.map f)
lemma StrictHenselian.of_approx {K:Type} [Field K] [IsSepClosed K]
    (v:R →+* K)
    (h:∀ s:Set R,s.Finite →
      ∃ (A:Type) (_:CommRing A) (i:A →+* R),
        Hensel.EtaleLifting i v ∧ s ⊆ Set.range i) :
    IsLocalHom v ∧ StrictHenselian R:= by
  have:IsLocalHom v:= by
    constructor
    intro x
    obtain ⟨A,_,i,hi,hx⟩:= h _ (Set.finite_singleton x)
    obtain ⟨a,rfl⟩:= hx (Set.mem_singleton x)
    exact hi.isUnit a
  have:= isLocalRing_of_local v
  refine ⟨inferInstance,of_lift_simple v ?_⟩
  intro p hp a ha ha'
  obtain ⟨A,_,i,hi,hr⟩:= h _ (p.support.finite_toSet.image p.coeff)
  have hl:p ∈ lifts i:= by
    apply p.lifts_iff_coeff_lifts.mpr
    intro n
    by_cases hn:p.coeff n = 0
    · exact ⟨0,(map_zero i).trans hn.symm⟩
    · exact hr ⟨n,mem_support_iff.mpr hn,rfl⟩
  obtain ⟨q,rfl,-,hq⟩:= lifts_and_natDegree_eq_and_monic hl hp
  rw [derivative_map] at ha'
  rw [eval₂_map] at ha ha'
  exact hi.lift_simple q hq a ha ha'
lemma strict_of_center {a:Sp R} (ha:IsStrictCenter a) :
    StrictHenselian R:= by
  obtain ⟨x,rfl⟩:= OverPoint.center_surjective a
  apply (StrictHenselian.of_approx (Sp.pre x.hom) ?_).2
  intro s _
  refine ⟨R,inferInstance,RingHom.id _,Hensel.EtaleLifting.of_scheme ?_,fun r _ => ⟨r,rfl⟩⟩
  intro Y f _ g hg
  exact ha.exists_lift _ _ _ _ (by rw [Sp.map_pre]; rfl) hg
lemma IsStrictCenter.unique {a b:X} (ha:IsStrictCenter a) (hb:IsStrictCenter b) :
    a = b :=
  ((hb.specializes a).antisymm (ha.specializes b)).eq
theorem isStrictCenter_iff (a:X) :
    IsStrictCenter a ↔ ∃ (R:Type) (_:CommRing R) (_:StrictHenselian R)
      (e:Sp R ≅ X),e.hom (closedPoint R) = a:= by
  constructor
  · intro ha
    obtain ⟨R,j,_,hj,-⟩:= Scheme.exists_affine_mem_range_and_range_subset
      (x:= a) (U:= ⊤) trivial
    have:= ha.isIso j hj
    have:= strict_of_center (ha.of_iso (inv j))
    exact ⟨R,_,this,asIso j,
      ((isStrictCenter_closedPoint R).of_iso j).unique ha⟩
  · rintro ⟨R,_,_,e,rfl⟩
    exact (isStrictCenter_closedPoint R).of_iso e.hom
end OAT
end
end
end

-- Deep.Et.Map
section
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace OAT
variable {X Y Z:Scheme.{0}}
namespace EtSite
public abbrev map (f:X ⟶ Y):Geom (EtSite X) (EtSite Y):= OverSite.map _ _ f
@[simp]
lemma map_id:map (𝟙 X) = Geom.id (EtSite X) :=
  OverSite.map_id _ _
lemma map_comp (f:X ⟶ Y) (g:Y ⟶ Z) :
    map ((f ≫ g)) = (map g).comp (map f) :=
  OverSite.map_comp _ _ f g
@[simp] lemma map_pt (f:X ⟶ Y) (x:X.GeomPt):map f x = x.push f:= rfl
end EtSite
end OAT
end
end
end

-- Curves.Integrals.Holonomy
section
section
noncomputable section
open Set Topology Filter
namespace OAT.Curves
open Analytic
variable {C α:Type*} [TopologicalSpace C] [Plots C] {x y z:C}
public def holonomy (b:Bound) (ω:α→ OneForm C) (γ:πpath x y):Series ℂ α b :=
  .of (fun l => iteratedIntegral γ (l.map ω))
theorem holonomy_apply {b:Bound} (ω:α→ OneForm C) (γ:πpath x y) {l:List α}
    (hl:b.Allows l.length) :
    holonomy b ω γ l = iteratedIntegral γ (l.map ω) :=
  Series.of_apply _ hl
@[simp] theorem trunc_holonomy {b c:Bound} (h:b ≤ c) (ω:α→ OneForm C)
    (γ:πpath x y) :
    Series.trunc h (holonomy c ω γ) = holonomy b ω γ :=
  Series.trunc_of ..
variable [IsAnalyticCurve C]
private theorem iteratedDeriv_multi (γ:πpath x y)
    (ω:OneForm C) (l:List (List (OneForm C))) :
    HasPathDerivAt
      (fun _ δ => (l.map fun w => iteratedIntegral δ (ω :: w)).sum) γ
      (fun p z => ω.eval p z * (l.map (iteratedIntegral γ)).sum):= by
  induction l with
  | nil => simp; exact .const ..
  | cons w l ih =>
    simpa only [List.map_cons,List.sum_cons,mul_add] using (iteratedIntegral_deriv_cons γ ω w).add ih
theorem iteratedIntegral_shuffle (γ:πpath x y) :
    IsShuffle (iteratedIntegral γ):= by
  refine ⟨iteratedIntegral_nil γ,?_⟩
  intro u v
  induction u,v using shuffles_induction generalizing y with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v ih₁ ih₂ =>
    rw [shuffleSum_cons_cons]
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_,?_,(iteratedIntegral_deriv_cons ..).mul (iteratedIntegral_deriv_cons ..)⟩
    refine ((iteratedDeriv_multi ..).add (iteratedDeriv_multi ..)).congr ?_
    intro p t _ _
    have h₁:= ih₁ γ
    have h₂:= ih₂ γ
    unfold shuffleSum at h₁ h₂
    rw [h₁,h₂]
    ring
theorem holonomy_shuffle (ω:α→ OneForm C) (γ:πpath x y) :
    IsShuffle (holonomy .top ω γ):= by
  rw [show ⇑(holonomy .top ω γ) = fun w => iteratedIntegral γ (w.map ω) from
    funext (fun _ => holonomy_apply _ _ trivial)]
  exact (iteratedIntegral_shuffle γ).pull _
@[simp] theorem holonomy_nil (b:Bound) (ω:α→ OneForm C) (γ:πpath x y) :
    holonomy b ω γ [] = 1:= by simp [holonomy_apply]
@[simp] theorem aug_holonomy (b:Bound) (ω:α→ OneForm C) (γ:πpath x y) :
    Series.aug (holonomy b ω γ) = 1 :=
  holonomy_nil ..
@[simp] theorem holonomy_refl (b:Bound) (ω:α→ OneForm C) (x:C) :
    holonomy b ω (.refl x) = 1:= by
  apply Series.ext; intro l hl
  rw [holonomy_apply _ _ hl]
  cases l <;> simp
variable {b:Bound} (ω:α→ OneForm C)
theorem holonomy_deriv_cons (γ:πpath x y)
    (a:α) (l:List α) (hl:b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => holonomy b ω δ (a :: l)) γ
      (fun p z => (ω a).eval p z * holonomy b ω γ l):= by
  simp_rw [holonomy_apply _ _ hl,
    holonomy_apply _ _ (hl.mono (Nat.le_succ l.length))]
  exact iteratedIntegral_deriv_cons ..
theorem holonomy_mul_deriv_cons (γ:πpath x y) (R:Series ℂ α b)
    (a:α) (l:List α) (hl:b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => (holonomy b ω δ * R) (a :: l)) γ
      (fun p z => (ω a).eval p z * (holonomy b ω γ * R) l):= by
  simp only [Series.mul_apply _ _ hl,Series.mul_apply _ _ (hl.mono (Nat.le_succ l.length)),
    Series.sum_splits_cons,holonomy_nil,one_mul,Finset.mul_sum,← mul_assoc]
  refine ((HasPathDerivAt.const γ _).add (HasPathDerivAt.sum
    (ω:= fun i p z => ((ω a).eval p z * holonomy b ω γ i.1) * R i.2) ?_)).congr ?_
  · intro i hi
    refine (holonomy_deriv_cons ω γ a i.1 ?_).mul_const _
    have:= Series.split_lengths hi
    exact hl.mono (by simp only [List.length_cons]; omega)
  · intro _ _ _ _
    rw [zero_add]
theorem holonomy_unique
    (F:PathFn x (Series ℂ α b))
    (hnil:∀ ⦃y⦄ (γ:πpath x y),F γ [] = F (.refl x) [])
    (h:∀ ⦃y⦄ (γ:πpath x y) a l,b.Allows (a :: l).length →
      HasPathDerivAt (fun _ δ => F δ (a :: l)) γ (fun p z => (ω a).eval p z * F γ l))
    (γ:πpath x y) :
    F γ = holonomy b ω γ * F (.refl x):= by
  apply Series.ext; intro l hl
  induction l generalizing y with
  | nil => simpa using hnil γ
  | cons a l ih =>
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_,h γ a l hl,(holonomy_mul_deriv_cons ω γ _ a l hl).congr
        (fun _ _ _ _ => by rw [ih γ (hl.mono (Nat.le_succ l.length))])⟩
theorem holonomy_trans (b:Bound) (ω:α→ OneForm C)
    (γ:πpath x y) (δ:πpath y z) :
    holonomy b ω (γ.trans δ) = holonomy b ω δ * holonomy b ω γ:= by
  simpa using holonomy_unique ω (fun _ p => holonomy b ω (γ.trans p))
    (fun _ _ => by simp) (fun _ _ _ _ hl => (holonomy_deriv_cons ω _ _ _ hl).along) δ
theorem holonomy_isUnit (b:Bound) (ω:α→ OneForm C) (γ:πpath x y) :
    IsUnit (holonomy b ω γ):= by
  exact ⟨⟨holonomy b ω γ,holonomy b ω γ.symm,by rw [← holonomy_trans]; simp,
    by rw [← holonomy_trans]; simp⟩,rfl⟩
theorem iteratedIntegral_trans (γ:πpath x y) (δ:πpath y z) (l) :
    iteratedIntegral (γ.trans δ) l =
      ∑ p ∈ Series.splits l,iteratedIntegral δ p.1 * iteratedIntegral γ p.2:= by
  have h:= congrArg (fun g:Words ℂ (OneForm C) => g l) (holonomy_trans .top id γ δ)
  simpa [Series.mul_apply,holonomy_apply] using h
theorem holonomy_map {D:Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
    (b:Bound) (ω:α→ OneForm D)
    (γ:πpath x y) (f:C(C,D)) (hf:∀ x,HolAt f x) :
    holonomy b ω (γ.map f) = holonomy b (fun i => OneForm.pull f hf (ω i)) γ:= by
  apply Series.ext; intro _ hl
  rw [holonomy_apply _ _ hl,iteratedIntegral_map _ _ hf,
    List.map_map,holonomy_apply _ _ hl]
  rfl
open OneForm (d mul)
section
variable (f:C→ ℂ) (hf:∀ x,HolAt f x) (τ η:OneForm C)
theorem parts_head (γ:πpath x y) (l) :
    iteratedIntegral γ (d f hf :: η :: l) =
      f y * iteratedIntegral γ (η :: l) - iteratedIntegral γ (mul f hf η :: l):= by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    refine ⟨_,iteratedIntegral_deriv_cons ..,
      (((pathDeriv_of_hol f hf _).mul (iteratedIntegral_deriv_cons ..)).sub
        (iteratedIntegral_deriv_cons ..)).congr ?_⟩
    intro p t e _
    rw [OneForm.mul_eval,e,mul_assoc]
    ring
theorem parts_tail (γ:πpath x y) (u) :
    iteratedIntegral γ (u ++ [τ,d f hf]) =
      iteratedIntegral γ (u ++ [mul f hf τ]) - f x * iteratedIntegral γ (u ++ [τ]):= by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_,iteratedIntegral_deriv_cons ..,
        ((single_deriv ..).sub ((single_deriv ..).const_mul _)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval,e,single_d]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_,iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub ((iteratedIntegral_deriv_cons ..).const_mul _)).congr ?_⟩
      intro p t _ _
      rw [ih]
      ring
theorem parts_inner (γ:πpath x y) (u l) :
    iteratedIntegral γ (u ++ τ :: d f hf :: η :: l) =
      iteratedIntegral γ (u ++ mul f hf τ :: η :: l) -
        iteratedIntegral γ (u ++ τ :: mul f hf η :: l):= by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_,iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval,e,parts_head]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_,iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr ?_⟩
      intro p t _ _
      rw [ih,mul_sub]
end
end OAT.Curves
namespace OAT.Curves
open Analytic KaehlerDifferential
variable {k A:Type*} [Field k] [CommRing A] [Algebra k A]
  {α:Type*} {ω:α→ Ω[A⁄k]}
theorem spanning_diff_induction
    (h:Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    {motive:Ω[A⁄k]→ Prop} (letter:∀ a,motive (ω a)) (exactForm:∀ a,motive (D k A a))
    (add:∀ a b,motive a→ motive b→ motive (a + b))
    (smul:∀ (c:k) a,motive a→ motive (c • a))
    (η:Ω[A⁄k]):motive η:= by
  have choose (z:HdR k A):∃ a,classOf k A a = z ∧ motive a:= by
    have hz:z ∈ Submodule.span k (Set.range (fun a => classOf k A (ω a))):= h.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨a,rfl⟩:= e
      exact ⟨ω a,rfl,letter _⟩
    | zero => exact ⟨0,map_zero _,by simpa using exactForm 0⟩
    | add _ _ _ _ i j =>
      obtain ⟨a,rfl,ha⟩:= i; obtain ⟨b,rfl,hb⟩:= j
      exact ⟨_,map_add _ _ _,add _ _ ha hb⟩
    | smul c _ _ i =>
      obtain ⟨a,rfl,ha⟩:= i
      exact ⟨_,map_smul _ _ _,smul _ _ ha⟩
  obtain ⟨a,e,ha⟩:= choose (classOf k A η)
  obtain ⟨b,hb⟩:= (Submodule.Quotient.eq (LinearMap.range (D k A).toLinearMap)).mp e.symm
  change D k A b = η - a at hb
  simpa only [hb,sub_add_cancel] using add _ _ (exactForm b) ha
section
variable {ι:k →+* ℂ} [IsAnalyticCurve (Sol ι A)] {x y:Sol ι A}
public def regularPathFn (x y:Sol ι A) (w:List Ω[A⁄k]):πpath x y→ ℂ :=
  fun γ => iteratedIntegral γ (w.map (oneForm ι))
private theorem shorter_exact
    (M:AddSubgroup (πpath x y→ ℂ))
    (hx:∀ a,∀ z ∈ M,(x a:ℂ) • z ∈ M)
    (hy:∀ a,∀ z ∈ M,(y a:ℂ) • z ∈ M)
    (u v:List Ω[A⁄k])
    (h:∀ w:List Ω[A⁄k],w.length ≤ u.length + v.length→ regularPathFn x y w ∈ M)
    (a:A) :
    regularPathFn x y (u ++ D k A a :: v) ∈ M:= by
  rcases u.eq_nil_or_concat with rfl | ⟨u,b,rfl⟩
  · cases v with
    | nil =>
      have:= h [] (by simp)
      convert M.sub_mem (hy a _ this) (hx a _ this) using 1
      funext γ
      simp [regularPathFn,oneForm_D,single_d]
    | cons c v =>
      convert M.sub_mem (hy a _ (h (c :: v) (by simp))) (h (a • c :: v) (by simp)) using 1
      funext γ
      simp [regularPathFn,oneForm_D,oneForm_smul,parts_head]
  · cases v with
    | nil =>
      convert M.sub_mem (h (u ++ [a • b]) (by simp)) (hx a _ (h (u ++ [b]) (by simp))) using 1
      funext γ
      simp [List.concat_eq_append,regularPathFn,oneForm_D,oneForm_smul,parts_tail]
    | cons c v =>
      convert M.sub_mem (h (u ++ a • b :: c :: v) (by simp; omega))
        (h (u ++ b :: a • c :: v) (by simp; omega)) using 1
      funext γ
      simp [List.concat_eq_append,regularPathFn,oneForm_D,oneForm_smul,parts_inner]
theorem regularPathFn_mem
    (M:AddSubgroup (πpath x y→ ℂ))
    (hx:∀ a,∀ z ∈ M,(x a:ℂ) • z ∈ M)
    (hy:∀ a,∀ z ∈ M,(y a:ℂ) • z ∈ M)
    (hω:Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n:ℕ)
    (h:∀ w:List α,w.length ≤ n→ regularPathFn x y (w.map ω) ∈ M)
    (l:List Ω[A⁄k]) (hl:l.length ≤ n) :
    regularPathFn x y l ∈ M:= by
  induction n generalizing l with
  | zero =>
    obtain rfl:l = []:= by simpa using hl
    exact h [] hl
  | succ n ih =>
    suffices hs:∀ w:List α,w.length + l.length ≤ n+1 →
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
        simp [regularPathFn,iteratedIntegral_add]
      | smul c a ha =>
        convert hx (algebraMap k A c) _ ha using 1
        funext
        simp [regularPathFn,iteratedIntegral_smul,map_smulₛₗ]
theorem iteratedIntegral_reduction
    (hx:∀ a,x a ∈ Set.range ι) (hy:∀ a,y a ∈ Set.range ι)
    (hω:Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n:ℕ) [Fintype (Word α n)]
    (l:List Ω[A⁄k]) (hl:l.length ≤ n) :
    ∃ c:Word α n→ k,∀ γ:πpath x y,
      iteratedIntegral γ (l.map (oneForm ι)) =
        ∑ w,ι (c w) * holonomy (.fin n) (fun a => oneForm ι (ω a)) γ w:= by
  let H:= holonomy (x:= x) (y:= y) (.fin n) (fun a => oneForm ι (ω a))
  let:= ι.toAlgebra
  let g:(Word α n→ k) →ₗ[k] (πpath x y→ ℂ) :=
    { toFun:= fun c γ => ∑ w,c w • H γ w
      map_add':= fun _ _ => by funext; simp [add_smul,Finset.sum_add_distrib]
      map_smul':= fun _ _ => by funext; simp [Finset.smul_sum,mul_smul] }
  let M:= (LinearMap.range g).toAddSubgroup
  have S (c:ℂ) (hc:c ∈ Set.range ι):∀ z ∈ M,c • z ∈ M:= by
    obtain ⟨c,rfl⟩:= hc
    exact fun z hz => (LinearMap.range g).smul_mem c hz
  have:regularPathFn x y l ∈ M:= by
    refine regularPathFn_mem M (fun a => S _ (hx a)) (fun a => S _ (hy a)) hω n ?_ l hl
    intro w hw
    classical
    refine ⟨fun v => if v = ⟨w,hw⟩ then 1 else 0,?_⟩
    funext
    simp [g,ite_smul,H,holonomy_apply,regularPathFn,Function.comp_def]
  obtain ⟨c,h⟩:= this
  exact ⟨c,fun γ => congrFun h.symm γ⟩
end
end OAT.Curves
end
end
end

-- Deep.Et.Loc
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAT.OverPoint
variable {X Y Z:Scheme.{0}} (x:X.GeomPt)
section
public abbrev Idx:= x.basis.Idx
public abbrev stage (i:x.Idx):X.EtChart:= .of (x.basis.map i)
public def stageMap (i j:x.Idx) (h:i ≤ j):x.basis.ring i →+* x.basis.ring j :=
  Sp.pre (x.basis.trans h)
@[simp] lemma spMap_stageMap {i j:x.Idx} (h:i ≤ j) :
    Sp.map (x.stageMap i j h) = x.basis.trans h:= Sp.map_pre _
lemma stageMap_id (i:x.Idx) :
    x.stageMap i i le_rfl = RingHom.id _ :=
  spMap_inj (by simp)
lemma stageMap_comp {i j k:x.Idx} (h₁:i ≤ j) (h₂:j ≤ k) :
    (x.stageMap _ _ h₂).comp (x.stageMap _ _ h₁) = x.stageMap _ _ (h₁.trans h₂) :=
  spMap_inj (by simp [Sp.map_comp])
end
private instance:DirectedSystem x.basis.ring (fun _ _ h => x.stageMap _ _ h) where
  map_self:= fun _ => DFunLike.congr_fun (x.stageMap_id _)
  map_map _ _ _ h₁ h₂:= DFunLike.congr_fun (x.stageMap_comp h₁ h₂)
public def locRing:CommRingCat.{0}:= CommRingCat.of (DirectLimit x.basis.ring x.stageMap)
section
public def O:Type:= x.locRing
public instance:CommRing x.O:= inferInstanceAs (CommRing x.locRing)
public abbrev loc:= Sp x.O
end
public def ofStage (i:x.Idx):x.basis.ring i →+* x.O :=
  DirectLimit.Ring.of _ x.stageMap i
section
@[simp] lemma ofStage_stageMap {i j:x.Idx} (h:i ≤ j) (a:x.basis.ring i) :
    x.ofStage j (x.stageMap _ _ h a) = x.ofStage i a :=
  (DirectLimit.eq_of_le (f:= x.stageMap) ⟨i,a⟩ j h).symm
lemma exists_ofStage (a:x.O):∃ i,∃ b,x.ofStage i b = a:= by
  refine DirectLimit.induction x.stageMap ?_ a
  exact fun i b => ⟨i,b,rfl⟩
lemma ofStage_eq {i:x.Idx} {a b:x.basis.ring i}
    (h:x.ofStage i a = x.ofStage i b) :
    ∃ j,∃ e:i ≤ j,x.stageMap _ _ e a = x.stageMap _ _ e b:= by
  obtain ⟨j,e,_,h⟩:= Quotient.exact h
  exact ⟨j,e,h⟩
lemma desc_exists {R:Type*} [CommRing R]
    (f:∀ i,x.basis.ring i →+* R)
    (h:∀ i j (e:i ≤ j) a,f j (x.stageMap _ _ e a) = f i a) :
    ∃ g:x.O →+* R,∀ i a,g (x.ofStage i a) = f i a :=
  ⟨DirectLimit.Ring.lift _ _ _ f h,DirectLimit.Ring.lift_of _ f h⟩
public def proj (i:x.Idx):x.loc ⟶ Sp (x.basis.ring i) :=
  Sp.map (x.ofStage i)
@[simp]
lemma proj_trans {i j:x.Idx} (h:i ≤ j) :
    (x.proj j ≫ x.basis.trans h) = x.proj i:= by
  rw [← x.spMap_stageMap]
  unfold proj
  rw [← Sp.map_comp]
  exact congrArg _ (RingHom.ext (x.ofStage_stageMap h))
lemma cone_exists (p:∀ i,Y ⟶ Sp (x.basis.ring i))
    (h:∀ i j (e:i ≤ j),(p j ≫ x.basis.trans e) = p i) :
    ∃ f:Y ⟶ x.loc,∀ i,(f ≫ x.proj i) = p i:= by
  obtain ⟨f,hf⟩:= x.desc_exists (fun i => Sp.adj (p i)) (by
    intro i j e a
    rw [← Sp.adj_comp_map,x.spMap_stageMap,h])
  refine ⟨Sp.adj.symm f,fun i => Sp.adj.injective (RingHom.ext fun a => ?_)⟩
  rw [proj,Sp.adj_comp_map,Equiv.apply_symm_apply,hf]
lemma proj_ext {f g:Y ⟶ x.loc} (h:∀ i,(f ≫ x.proj i) = (g ≫ x.proj i)):f = g:= by
  refine Sp.adj.injective (RingHom.ext fun a => ?_)
  obtain ⟨i,b,rfl⟩:= x.exists_ofStage a
  unfold proj at h
  rw [← Sp.adj_comp_map,h,Sp.adj_comp_map]
public def locMap:x.loc ⟶ X :=
  let i:x.Idx:= Classical.ofNonempty
  (x.proj i ≫ x.basis.map i)
@[simp]
lemma proj_map (i:x.Idx) :
    (x.proj i ≫ x.basis.map i) = x.locMap:= by
  let j:x.Idx:= Classical.ofNonempty
  obtain ⟨k,e,e'⟩:= exists_ge_ge i j
  change _ = (x.proj j ≫ x.basis.map j)
  rw [← x.proj_trans e,Category.assoc,x.basis.trans_map,
    ← x.proj_trans e',Category.assoc,x.basis.trans_map]
lemma val_exists :
    ∃ v:x.O →+* x.Ω,∀ i,(Sp.map v ≫ x.proj i) = (x.basis.pt i).hom:= by
  obtain ⟨p,hp⟩:= x.cone_exists (fun i => (x.basis.pt i).hom)
    (fun _ _ e => x.basis.pt_trans e)
  exact ⟨Sp.pre p,by simpa⟩
public def val:x.O →+* x.Ω:= x.val_exists.choose
lemma val_proj (i:x.Idx):(Sp.map x.val ≫ x.proj i) = (x.basis.pt i).hom :=
  x.val_exists.choose_spec i
lemma val_locMap:(Sp.map x.val ≫ x.locMap) = x.hom:= by
  rw [← x.proj_map Classical.ofNonempty,← Category.assoc,x.val_proj,Lift.fac]
public def locLift:x.Lift x.locMap:= ⟨Sp.map x.val,x.val_locMap⟩
public abbrev locPt:x.loc.GeomPt:= x.locLift.up
lemma locPt_hom:x.locPt.hom = Sp.map x.val:= rfl
@[simp] lemma push_locPt:x.locPt.push x.locMap = x:= x.locLift.push_up
@[simp]
lemma locPt_locMap:(x.locPt.hom ≫ x.locMap) = x.hom:= x.val_locMap
@[simp]
lemma locPt_proj (i:x.Idx):(x.locPt.hom ≫ x.proj i) = (x.basis.pt i).hom:= x.val_proj i
lemma ofStage_lifting (i:x.Idx) :
    Hensel.EtaleLifting (x.ofStage i) x.val:= by
  apply Hensel.EtaleLifting.of_scheme
  intro Y f _ p hp
  change _ = (Sp.map x.val ≫ x.proj i) at hp
  rw [x.val_proj] at hp
  obtain ⟨j,e,g,h₁,h₂⟩:= x.basis.dominates i f ⟨p,hp⟩
  exact ⟨(x.proj j ≫ g),by rw [Category.assoc,h₁,x.proj_trans]; rfl,by
    rw [← Category.assoc,x.val_proj]; exact h₂⟩
private lemma strict_aux:IsLocalHom x.val ∧ StrictHenselian x.O:= by
  apply StrictHenselian.of_approx
  intro s hs
  choose i b h using x.exists_ofStage
  obtain ⟨j,hj⟩:= (hs.image i).bddAbove
  refine ⟨_,_,x.ofStage j,x.ofStage_lifting j,fun a ha => ?_⟩
  exact ⟨_,(x.ofStage_stageMap (hj (Set.mem_image_of_mem i ha)) (b a)).trans (h a)⟩
public instance:StrictHenselian x.O:= x.strict_aux.2
public instance:IsLocalHom x.val:= x.strict_aux.1
@[simp] lemma center_locPt:x.locPt.center = IsLocalRing.closedPoint x.O :=
  spMap_field_closed x.val _
lemma strict_loc:IsStrictCenter x.locPt.center:= by
  rw [x.center_locPt]
  exact isStrictCenter_closedPoint _
end
end OAT.OverPoint
section
namespace OAT
variable {X Y Z T:Scheme.{0}} {K:Type} [Field K]
public class StrictUniqueLift (f:X ⟶ Y):Prop where
  existsLift {K:Type} [Field K] {T:Scheme.{0}} (p:Sp K ⟶ T)
    (h:IsStrictCenter (p default)) (g:T ⟶ Y) (a:Sp K ⟶ X)
    (w:(a ≫ f) = (p ≫ g)) :
    ∃ l:T ⟶ X,(l ≫ f) = g ∧ (p ≫ l) = a
  homExt {K:Type} [Field K] {T:Scheme.{0}} (p:Sp K ⟶ T)
    (h:IsStrictCenter (p default)) {u v:T ⟶ X}
    (w:(u ≫ f) = (v ≫ f)) (e:(p ≫ u) = (p ≫ v)):u = v
namespace StrictUniqueLift
lemma exists_lift (f:X ⟶ Y) [StrictUniqueLift f] (p:Sp K ⟶ T)
    (h:IsStrictCenter (p default)) (g:T ⟶ Y) (a:Sp K ⟶ X)
    (w:(a ≫ f) = (p ≫ g)) :
    ∃ l:T ⟶ X,(l ≫ f) = g ∧ (p ≫ l) = a:= existsLift p h g a w
lemma ext (f:X ⟶ Y) [StrictUniqueLift f] (p:Sp K ⟶ T)
    (h:IsStrictCenter (p default)) {u v:T ⟶ X}
    (w:(u ≫ f) = (v ≫ f)) (e:(p ≫ u) = (p ≫ v)):u = v:= homExt p h w e
public instance (f:X ⟶ Y) [Etale f]:StrictUniqueLift f where
  existsLift p h g a w:= h.exists_lift f g a p rfl w
  homExt p h _ _ w e:= h.hom_ext _ w p ⟨_,rfl⟩ e
public instance comp (f:X ⟶ Y) (g:Y ⟶ Z) [StrictUniqueLift f] [StrictUniqueLift g] :
    StrictUniqueLift ((f ≫ g)) where
  existsLift p h k a w:= by
    obtain ⟨b,hb,h'⟩:= exists_lift g p h k ((a ≫ f)) (by rwa [Category.assoc])
    obtain ⟨l,hl,h''⟩:= exists_lift f p h b a h'.symm
    exact ⟨l,by rw [← Category.assoc,hl,hb],h''⟩
  homExt p h u v w e:= by
    apply ext f p h _ e
    apply ext g p h
    · simpa
    · rw [← Category.assoc,← Category.assoc,e]
lemma of_comp (f:X ⟶ Y) (g:Y ⟶ Z) [StrictUniqueLift g]
    [StrictUniqueLift ((f ≫ g))]:StrictUniqueLift f where
  existsLift p h k a w:= by
    obtain ⟨l,hl,e⟩:= exists_lift ((f ≫ g)) p h ((k ≫ g)) a
      (by rw [← Category.assoc,w,Category.assoc])
    exact ⟨l,ext g p h (by rwa [Category.assoc])
      (by rw [← Category.assoc,e,w]),e⟩
  homExt p h _ _ w e:= ext ((f ≫ g)) p h
    (by rw [← Category.assoc,← Category.assoc,w]) e
lemma base_change {S:Scheme.{0}} {i:X ⟶ Y} {j:X ⟶ Z}
    {f:Y ⟶ S} {g:Z ⟶ S} (H:IsPullback i j f g) [StrictUniqueLift f] :
    StrictUniqueLift j where
  existsLift p h k a w:= by
    obtain ⟨b,hb,e⟩:= exists_lift f p h ((k ≫ g)) ((a ≫ i))
      (by rw [Category.assoc,H.w,← Category.assoc,w,Category.assoc])
    obtain ⟨l,h₁,h₂⟩:= H.exists_lift b k hb
    exact ⟨l,h₂,H.hom_ext (by rw [Category.assoc,h₁,e])
      (by rw [Category.assoc,h₂,w])⟩
  homExt p h _ _ w e:= H.hom_ext (ext f p h
    (by rw [Category.assoc,Category.assoc,H.w,← Category.assoc,w,Category.assoc])
    (by rw [← Category.assoc,← Category.assoc,e])) w
end StrictUniqueLift
namespace OverPoint
variable (x:X.GeomPt)
public instance:StrictUniqueLift x.locMap where
  existsLift p h g a w:= by
    choose u h₁ h₂ using fun i =>
      StrictUniqueLift.exists_lift (x.basis.map i) p h g ((a ≫ x.proj i)) (by simp [w])
    obtain ⟨l,hl⟩:= x.cone_exists u (by
      intro i j e
      apply StrictUniqueLift.ext (x.basis.map i) p h
      · simp [h₁]
      · rw [← Category.assoc,h₂,Category.assoc,x.proj_trans,h₂])
    exact ⟨l,by rw [← x.proj_map Classical.ofNonempty,← Category.assoc,hl,h₁],
      x.proj_ext (by simp [hl,h₂])⟩
  homExt p h _ _ w e:= x.proj_ext fun i =>
    StrictUniqueLift.ext (x.basis.map i) p h (by simp [w])
      (by rw [← Category.assoc,← Category.assoc,e])
lemma factor_loc (p:Sp K ⟶ T) (h:IsStrictCenter (p default))
    (g:T ⟶ X) (m:Sp K ⟶ Sp x.Ω) (w:(m ≫ x.hom) = (p ≫ g)) :
    ∃ l:T ⟶ x.loc,(l ≫ x.locMap) = g ∧ (p ≫ l) = (m ≫ x.locPt.hom) :=
  StrictUniqueLift.exists_lift _ p h g _ (by simp [w])
lemma loc_ext (p:Sp K ⟶ T) (h:IsStrictCenter (p default))
    {u v:T ⟶ x.loc} (w:(u ≫ x.locMap) = (v ≫ x.locMap)) (e:(p ≫ u) = (p ≫ v)) :
    u = v:= StrictUniqueLift.ext _ p h w e
lemma locMap_isIso (h:IsStrictCenter x.center):IsIso x.locMap:= by
  obtain ⟨s,h₁,h₂⟩:= StrictUniqueLift.exists_lift x.locMap x.hom h (𝟙 X)
    x.locPt.hom (by simp)
  refine ⟨s,x.loc_ext x.locPt.hom x.strict_loc (by simp [h₁]) ?_,h₁⟩
  rw [← Category.assoc,x.locPt_locMap,h₂,Category.comp_id]
lemma ext_loc (f:Y ⟶ Z) [StrictUniqueLift f] {u v:x.loc ⟶ Y}
    (w:(u ≫ f) = (v ≫ f)) (e:(x.locPt.hom ≫ u) = (x.locPt.hom ≫ v)) :
    u = v:= StrictUniqueLift.ext _ x.locPt.hom x.strict_loc w e
namespace Lift
variable {x} {f:Y ⟶ X} [StrictUniqueLift f] (t:x.Lift f)
lemma span_exists:∃ l:x.loc ⟶ Y,(l ≫ f) = x.locMap ∧ (x.locPt.hom ≫ l) = t.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def span:x.loc ⟶ Y:= t.span_exists.choose
@[simp] lemma span_fac:(t.span ≫ f) = x.locMap :=
  t.span_exists.choose_spec.1
@[simp] lemma span_fac_assoc {W:Scheme.{0}} (h:X ⟶ W):(t.span ≫ ((f ≫ h))) = (x.locMap ≫ h):= by rw [← Category.assoc,t.span_fac]
@[simp] lemma locPt_span:(x.locPt.hom ≫ t.span) = t.hom :=
  t.span_exists.choose_spec.2
@[simp] lemma locPt_span_assoc {W:Scheme.{0}} (h:Y ⟶ W):(x.locPt.hom ≫ ((t.span ≫ h))) = (t.hom ≫ h):= by rw [← Category.assoc,t.locPt_span]
lemma eq_span (u:x.loc ⟶ Y) (w:(u ≫ f) = x.locMap)
    (e:(x.locPt.hom ≫ u) = t.hom):u = t.span :=
  x.ext_loc f (by rw [w,span_fac]) (by rw [e,locPt_span])
lemma span_post (g:Y ⟶ Z) {f':Z ⟶ X} [StrictUniqueLift f'] (w:(g ≫ f') = f) :
    (t.post g w).span = (t.span ≫ g):= by
  symm
  exact eq_span _ _ (by simp [w]) (by rw [← Category.assoc,t.locPt_span]; rfl)
lemma span_eq_span {t':x.Lift f}:t.span = t'.span ↔ t = t' :=
  ⟨fun h => Lift.ext (by rw [← t.locPt_span,h,t'.locPt_span]),congrArg _⟩
public instance:StrictUniqueLift t.span:= by
  have:StrictUniqueLift ((t.span ≫ f)):= by rw [span_fac]; infer_instance
  exact StrictUniqueLift.of_comp t.span f
end Lift
@[simp]
lemma span_res {U V:X.EtChart} (t:x.Lift U.hom) (i:U ⟶ V) :
    (t.res i).span = (t.span ≫ i.left):= t.span_post i.left i.w
@[simp] lemma span_proj (i:x.Idx):(x.basis.pt i).span = x.proj i :=
  (Lift.eq_span _ _ (x.proj_map _) (x.locPt_proj _)).symm
@[simp] lemma span_locLift:x.locLift.span = 𝟙 _ :=
  (Lift.eq_span _ _ (Category.id_comp _) (Category.comp_id _)).symm
variable (f:X ⟶ Y)
lemma mapLoc_exists:∃ l:x.loc ⟶ (x.push f).loc,
    (l ≫ (x.push f).locMap) = (x.locMap ≫ f) ∧
    (x.locPt.hom ≫ l) = (x.push f).locPt.hom :=
  StrictUniqueLift.exists_lift _ _ x.strict_loc _ _ (by simp)
public def mapLoc:x.loc ⟶ (x.push f).loc:= (x.mapLoc_exists f).choose
@[simp]
lemma mapLoc_locMap :
    (x.mapLoc f ≫ (x.push f).locMap) = (x.locMap ≫ f) :=
  (x.mapLoc_exists f).choose_spec.1
@[simp]
lemma locPt_mapLoc :
    (x.locPt.hom ≫ x.mapLoc f) = (x.push f).locPt.hom :=
  (x.mapLoc_exists f).choose_spec.2
@[simp] lemma locPt_mapLoc_assoc {W:Scheme.{0}} (h:(x.push f).loc ⟶ W):(x.locPt.hom ≫ ((x.mapLoc f ≫ h))) = ((x.push f).locPt.hom ≫ h):= by rw [← Category.assoc,x.locPt_mapLoc f]
@[simp] lemma push_mapLoc :
    x.locPt.push (x.mapLoc f) = (x.push f).locPt :=
  congrArg (OverPoint.mk _) (x.locPt_mapLoc f)
public def mapLocTo (y:Y.GeomPt) (h:x.push f = y):x.loc ⟶ y.loc :=
  h ▸ x.mapLoc f
@[simp]
lemma mapLocTo_locMap (y:Y.GeomPt) (h:x.push f = y) :
    (x.mapLocTo f y h ≫ y.locMap) = (x.locMap ≫ f):= by
  subst y; exact mapLoc_locMap ..
@[simp] lemma mapLocTo_locMap_assoc (y:Y.GeomPt) (h:x.push f = y) {W:Scheme.{0}} (u:Y ⟶ W) :
    (x.mapLocTo f y h ≫ ((y.locMap ≫ u))) = (x.locMap ≫ ((f ≫ u))):= by
  rw [← Category.assoc,x.mapLocTo_locMap f y h,Category.assoc]
@[simp] lemma push_mapLocTo (y:Y.GeomPt) (h:x.push f = y) :
    x.locPt.push (x.mapLocTo f y h) = y.locPt:= by
  subst y; exact push_mapLoc ..
lemma mapLocTo_rfl:x.mapLocTo f _ rfl = x.mapLoc f:= rfl
@[simp] lemma mapLocTo_id :
    x.mapLocTo (𝟙 _) _ x.push_id = 𝟙 _ :=
  x.ext_loc x.locMap (by simp) ((push_eq_iff ..).mp (by simp))
lemma mapLocTo_comp (g:Y ⟶ Z) (y:Y.GeomPt) (z:Z.GeomPt)
    (h:x.push f = y) (k:y.push g = z) :
    (x.mapLocTo f y h ≫ y.mapLocTo g z k) =
      x.mapLocTo ((f ≫ g)) z (by rw [push_comp,h,k]) :=
  x.ext_loc z.locMap (by rw [Category.assoc,mapLocTo_locMap,mapLocTo_locMap_assoc,mapLocTo_locMap])
    ((push_eq_iff ..).mp (by rw [push_comp,push_mapLocTo,push_mapLocTo,push_mapLocTo]))
lemma mapLoc_comp (g:Y ⟶ Z) :
    x.mapLoc ((f ≫ g)) = (x.mapLoc f ≫ (x.push f).mapLoc g) :=
  (x.mapLocTo_comp f g _ _ rfl rfl).symm
lemma mapLoc_id:x.mapLoc (𝟙 _) = 𝟙 x.loc:= x.mapLocTo_id
lemma span_map {i:Z ⟶ T} {u:Z ⟶ X} {v:T ⟶ Y}
    [StrictUniqueLift u] [StrictUniqueLift v]
    (w:CommSq i u v f) (t:x.Lift u) :
    (x.mapLoc f ≫ (t.map w).span) = (t.span ≫ i):= by
  apply x.ext_loc v
  · rw [Category.assoc,Lift.span_fac,mapLoc_locMap,Category.assoc,w.w,
      Lift.span_fac_assoc]
  · rw [locPt_mapLoc_assoc,Lift.locPt_span,Lift.locPt_span_assoc,Lift.hom_map]
section
variable [StrictUniqueLift f]
@[simp]
lemma mapLoc_span:(x.mapLoc f ≫ (x.taut f).span) = x.locMap :=
  x.ext_loc f (by rw [Category.assoc,Lift.span_fac,mapLoc_locMap]) (by rw [← Category.assoc,x.locPt_mapLoc,Lift.locPt_span]; exact x.locPt_locMap.symm)
public instance:IsIso (x.mapLoc f):= by
  obtain ⟨g,h₁,h₂⟩:= StrictUniqueLift.exists_lift x.locMap
    (x.push f).locPt.hom (x.push f).strict_loc (x.taut f).span x.locPt.hom (by rw [Lift.locPt_span]; exact x.locPt_locMap)
  exact ⟨g,
    x.ext_loc x.locMap (by rw [Category.assoc,h₁,mapLoc_span,Category.id_comp]) (by rw [← Category.assoc,x.locPt_mapLoc,h₂,Category.comp_id]),
    (x.push f).ext_loc (x.push f).locMap (by
      rw [Category.assoc,mapLoc_locMap,← Category.assoc,h₁,Lift.span_fac,
        Category.id_comp]) (by rw [← Category.assoc,h₂,x.locPt_mapLoc,Category.comp_id])⟩
public instance (y:Y.GeomPt) (h:x.push f = y):IsIso (x.mapLocTo f y h):= by
  subst y
  rw [mapLocTo_rfl]
  infer_instance
end
variable {x f}
namespace Lift
variable {f:Y ⟶ X} [StrictUniqueLift f] (t:x.Lift f)
public abbrev down:t.up.loc ⟶ x.loc:= t.up.mapLocTo f x t.push_up
@[simp]
lemma down_span:(t.down ≫ t.span) = t.up.locMap:= by
  induction x,t using Lift.induction with
  | taut y => exact y.mapLoc_span f
omit [StrictUniqueLift f] in
@[simp]
lemma locPt_down:(t.up.locPt.hom ≫ t.down) = x.locPt.hom:= by
  induction x,t using Lift.induction with
  | taut y => exact y.locPt_mapLoc f
end Lift
variable (x f)
public def mapO:(x.push f).O →+* x.O:= Sp.pre (x.mapLoc f)
@[simp] lemma spMap_mapO:Sp.map (x.mapO f) = x.mapLoc f:= Sp.map_pre _
@[simp] lemma val_mapO (a:(x.push f).O) :
    x.val (x.mapO f a) = (x.push f).val a :=
  DFunLike.congr_fun (show x.val.comp (x.mapO f) = (x.push f).val from
    spMap_inj (by rw [Sp.map_comp,spMap_mapO]; exact x.locPt_mapLoc f)) a
public instance:IsLocalHom (x.mapO f) where
  map_nonunit a h:= IsUnit.of_map (x.push f).val _ (by rw [← x.val_mapO]; exact h.map _)
lemma mapO_id:x.mapO (𝟙 X) = RingHom.id x.O :=
  spMap_inj ((x.spMap_mapO _).trans ((x.mapLoc_id).trans Sp.map_id.symm))
lemma mapO_comp (g:Y ⟶ Z) :
    x.mapO ((f ≫ g)) = (x.mapO f).comp ((x.push f).mapO g):= by
  have h:Sp.map ((x.mapO f).comp ((x.push f).mapO g)) =
      (x.mapLoc f ≫ (x.push f).mapLoc g):= by
    rw [Sp.map_comp,spMap_mapO,spMap_mapO]
  exact spMap_inj ((x.spMap_mapO ((f ≫ g))).trans ((x.mapLoc_comp f g).trans h.symm))
lemma bijective_pre {A B:Type} [CommRing A] [CommRing B] (g:Sp B ⟶ Sp A)
    [IsIso g]:Function.Bijective (Sp.pre g):= by
  have l:(Sp.pre (inv g)).comp (Sp.pre g) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  have r:(Sp.pre g).comp (Sp.pre (inv g)) = RingHom.id _ :=
    spMap_inj (by simp [Sp.map_comp])
  exact ⟨Function.LeftInverse.injective (g:= Sp.pre (inv g)) (DFunLike.congr_fun l),
    fun b => ⟨_,DFunLike.congr_fun r b⟩⟩
lemma bijective_mapO [StrictUniqueLift f]:Function.Bijective (x.mapO f) :=
  bijective_pre _
public def locPoint:X.pt x.O:= ⟨x.locMap⟩
@[simp]
lemma support_locPoint:x.locPoint.support = x.center:= by
  change x.locMap (IsLocalRing.closedPoint x.O) = _
  rw [← x.center_locPt]
  exact congrArg center x.push_locPt
lemma locPoint_mapO :
    (x.push f).locPoint.map (x.mapO f) = f.pt x.locPoint :=
  Scheme.pt.ext (by rw [Scheme.pt.hom_map,spMap_mapO]; exact x.mapLoc_locMap f)
public def ofOs:X.Os x.center →+* x.O :=
  x.locPoint.evalOs' _ x.support_locPoint
public instance:IsLocalHom x.ofOs:= by unfold ofOs; infer_instance
lemma ptOs_ofOs:(X.ptOs x.center).map x.ofOs = x.locPoint :=
  Scheme.pt.ptOs_map_evalOs' ..
lemma ofOs_naturality :
    (x.mapO f).comp (x.push f).ofOs = x.ofOs.comp (f.mapOs' x.center (x.push f).center rfl):= by
  apply Scheme.ptOs_map_injective (x.push f).center
  rw [← Scheme.pt.map_map,ptOs_ofOs,locPoint_mapO]
  rw [← x.ptOs_ofOs,Scheme.pt.pt_map,Scheme.pt_ptOs,Scheme.pt.map_map]
  rfl
public def germ:Γ(X,⊤) →+* x.O:= x.locPoint.evalΓ
lemma germ_def (s:Γ(X,⊤)):x.germ s = Sp.global.symm (x.locMap.appTop s):= rfl
lemma ofOs_germOs_top (s:Γ(X,⊤)) :
    x.ofOs (X.germOs ⊤ _ trivial s) = x.germ s :=
  Scheme.pt.evalOs'_germOs_top ..
lemma germ_naturality (s:Γ(Y,⊤)) :
    x.mapO f ((x.push f).germ s) = x.germ (f.appTop s):= by
  rw [germ,← Scheme.pt.evalΓ_map,locPoint_mapO]
  rfl
lemma val_locPoint:x.locPoint.map x.val = x.pt:= Scheme.pt.ext x.val_locMap
lemma val_germ (s:Γ(X,⊤)):x.val (x.germ s) = x.pt.evalΓ s:= by
  rw [germ,← Scheme.pt.evalΓ_map,val_locPoint]
lemma germ_isUnit (s:Γ(X,⊤)) :
    IsUnit (x.germ s) ↔ x.center ∈ X.basicOpen s:= by
  rw [← x.support_locPoint,Scheme.pt.support_basicOpen_iff_evalΓ,germ]
end OverPoint
end OAT
@[simp] theorem _root_.OAT.OverPoint.locPt_locMap_assoc:∀ {X:AlgebraicGeometry.Scheme.{0}} (x:X.GeomPt) {Z:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} X Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.hom.{1} (OAT.OverPoint.locPt x)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.locMap x) h)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.hom.{1} x) h):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.locPt_locMap]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAT.OverPoint.Lift.down_span_assoc:∀ {X Y:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} {f:Quiver.Hom.{0,1} Y X} [inst:OAT.StrictUniqueLift f] (t:OAT.OverPoint.Lift.{1} x f) {Z:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} Y Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} t.down (CategoryTheory.CategoryStruct.comp.{0,1} t.span h)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.up.{1} t).locMap h):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.Lift.down_span]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAT.OverPoint.mapLoc_locMap_assoc:∀ {X Y:AlgebraicGeometry.Scheme.{0}} (x:X.GeomPt) (f:Quiver.Hom.{0,1} X Y) {Z:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} Y Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.push.{1} x f).locMap h)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.locMap x) (CategoryTheory.CategoryStruct.comp.{0,1} f h)):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.mapLoc_locMap]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAT.OverPoint.proj_trans_assoc:∀ {X:AlgebraicGeometry.Scheme.{0}} (x:X.GeomPt) {i j:OAT.OverPoint.Idx x} (h:LE.le.{0} i j) {Z:AlgebraicGeometry.Scheme.{0}} (h_1:Quiver.Hom.{0,1} (AlgebraicGeometry.Sp.{0} ((OAT.OverPoint.basis x).ring i)) Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.proj x j) (CategoryTheory.CategoryStruct.comp.{0,1} ((OAT.OverPoint.basis x).trans h) h_1)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.proj x i) h_1):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.proj_trans]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAT.OverPoint.mapLocTo_comp_assoc {X Y Z:AlgebraicGeometry.Scheme.{0}} (x:X.GeomPt) (f:X ⟶ Y) (g:Y ⟶ Z) (y:Y.GeomPt) (z:Z.GeomPt) (h:x.push f = y) (k:y.push g = z) {Z_1:AlgebraicGeometry.Scheme.{0}} (h_1:z.loc ⟶ Z_1):(x.mapLocTo f y h ≫ ((y.mapLocTo g z k ≫ h_1))) = (x.mapLocTo ((f ≫ g)) z (by subst y z; rfl) ≫ h_1):= by rw [← CategoryTheory.Category.assoc,_root_.OAT.OverPoint.mapLocTo_comp]
@[simp] theorem _root_.OAT.OverPoint.mapLoc_span_assoc:∀ {X Y:AlgebraicGeometry.Scheme.{0}} (x:X.GeomPt) (f:Quiver.Hom.{0,1} X Y) [inst:OAT.StrictUniqueLift f] {Z:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} X Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.taut.{1} x f).span h)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.locMap x) h):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.mapLoc_span]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAT.OverPoint.proj_map_assoc:∀ {X:AlgebraicGeometry.Scheme.{0}} (x:X.GeomPt) (i:OAT.OverPoint.Idx x) {Z:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} X Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.proj x i) (CategoryTheory.CategoryStruct.comp.{0,1} ((OAT.OverPoint.basis x).map i) h)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.locMap x) h):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.proj_map]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAT.OverPoint.locPt_proj_assoc {X:AlgebraicGeometry.Scheme.{0}} (x:X.GeomPt) (i:x.Idx) {Z:AlgebraicGeometry.Scheme.{0}} (h:AlgebraicGeometry.Sp (x.basis.ring i) ⟶ Z):(x.locPt.hom ≫ ((x.proj i ≫ h))) = ((x.basis.pt i).hom ≫ h):= by rw [← CategoryTheory.Category.assoc,x.locPt_proj i]
@[simp] theorem _root_.OAT.OverPoint.Lift.locPt_down_assoc:∀ {X Y:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} {f:Quiver.Hom.{0,1} Y X} (t:OAT.OverPoint.Lift.{1} x f) {Z:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} (OAT.OverPoint.loc x) Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.hom.{1} (OAT.OverPoint.Lift.up.{1} t).locPt) (CategoryTheory.CategoryStruct.comp.{0,1} t.down h)) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.hom.{1} (OAT.OverPoint.locPt x)) h):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.Lift.locPt_down]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAT.OverPoint.span_map_assoc:∀ {X Y Z T:AlgebraicGeometry.Scheme.{0}} (x:X.GeomPt) (f:Quiver.Hom.{0,1} X Y) {i:Quiver.Hom.{0,1} Z T} {u:Quiver.Hom.{0,1} Z X} {v:Quiver.Hom.{0,1} T Y} [inst:OAT.StrictUniqueLift u] [inst_1:OAT.StrictUniqueLift v] (w:CategoryTheory.CommSq.{0,1} i u v f) (t:OAT.OverPoint.Lift.{1} x u) {Z_1:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} T Z_1),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.mapLoc x f) (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.map.{1} t w).span h)) (CategoryTheory.CategoryStruct.comp.{0,1} t.span (CategoryTheory.CategoryStruct.comp.{0,1} i h)):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.span_map]; try rw [CategoryTheory.Category.assoc]
@[simp] theorem _root_.OAT.OverPoint.span_res_assoc:∀ {X:AlgebraicGeometry.Scheme.{0}} (x:X.GeomPt) {U V:X.EtChart} (t:OAT.OverPoint.Lift.{1} x (OAT.OverChart.hom.{1} U)) (i:Quiver.Hom.{0,1} U V) {Z:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} (OAT.OverChart.left.{1} V) Z),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.res.{1} t i).span h) (CategoryTheory.CategoryStruct.comp.{0,1} t.span (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverChart.Hom.left.{1} i) h)):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.span_res]; try rw [CategoryTheory.Category.assoc]
theorem _root_.OAT.OverPoint.Lift.span_post_assoc:∀ {X Y Z:AlgebraicGeometry.Scheme.{0}} {x:X.GeomPt} {f:Quiver.Hom.{0,1} Y X} [inst:OAT.StrictUniqueLift f] (t:OAT.OverPoint.Lift.{1} x f) (g:Quiver.Hom.{0,1} Y Z) {f':Quiver.Hom.{0,1} Z X} [inst_1:OAT.StrictUniqueLift f'] (w:Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} g f') f) {Z_1:AlgebraicGeometry.Scheme.{0}} (h:Quiver.Hom.{0,1} Z Z_1),Eq.{1} (CategoryTheory.CategoryStruct.comp.{0,1} (OAT.OverPoint.Lift.post.{1} t g w).span h) (CategoryTheory.CategoryStruct.comp.{0,1} t.span (CategoryTheory.CategoryStruct.comp.{0,1} g h)):= by intros; rw [← CategoryTheory.Category.assoc,@_root_.OAT.OverPoint.Lift.span_post]; try rw [CategoryTheory.Category.assoc]
end
end
end

-- Deep.Lisse.Affine
section
section
noncomputable section
namespace OAT
open CategoryTheory AlgebraicGeometry TensorProduct
variable {X:Scheme.{0}}
variable {R S A B:Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace OverPoint
public abbrev ofRing {K:Type} [Field K] [IsAlgClosed K] (t:R →+* K) :
    (Sp R).GeomPt:= .of (Sp.map t)
public def rv (x:(Sp R).GeomPt):R →+* x.Ω:= Sp.pre x.hom
variable (x:(Sp R).GeomPt)
@[simp] theorem map_rv:Sp.map x.rv = x.hom:= Sp.map_pre _
@[simp] theorem rv_ofRing {K:Type} [Field K] [IsAlgClosed K] (t:R →+* K) :
    (ofRing t).rv = t:= Sp.pre_map t
theorem rv_push (f:S →+* R) :
    (x.push (Sp.map f)).rv = x.rv.comp f:= by
  apply Function.LeftInverse.injective Sp.pre_map
  simp [Sp.map_comp]
public def ps:PrimeSpectrum R:= x.center
theorem ps_mem_basicOpen (r:R) :
    x.ps ∈ PrimeSpectrum.basicOpen r ↔ x.rv r ≠ 0:= by
  rw [PrimeSpectrum.mem_basicOpen,ps,center,← map_rv]
  generalize (default:Sp x.Ω) = p
  let q:PrimeSpectrum x.Ω:= p
  change x.rv r ∉ q.asIdeal ↔ _
  have h:q = ⟨⊥,inferInstance⟩:= Subsingleton.elim ..
  rw [h]; rfl
theorem ps_surjective:Function.Surjective (ps (R:= R)):= center_surjective
end OverPoint
open OverPoint
theorem rv_ext_idem {s t:R} (hs:IsIdempotentElem s) (ht:IsIdempotentElem t)
    (h:∀ x:(Sp R).GeomPt,x.rv s = x.rv t):s = t:= by
  suffices e:(⟨s,hs⟩:{s:R // IsIdempotentElem s}) = ⟨t,ht⟩ from congrArg Subtype.val e
  apply PrimeSpectrum.isIdempotentElemEquivClopens.injective
  ext p
  obtain ⟨x,rfl⟩:= ps_surjective p
  exact (x.ps_mem_basicOpen s).trans (by rw [h]; exact (x.ps_mem_basicOpen t).symm)
namespace EtSite
theorem of_clopen {P:X.GeomPt→ Prop} (h:(EtSite X).Clopen P) :
    ∃ s:Set X,IsClopen s ∧ ∀ x,P x ↔ x.center ∈ s:= by
  let s:Set X:= {x | P (ofPoint x)}
  have key (x:X.GeomPt):∀ᶠ y in nhds x.center,P x ↔ y ∈ s:= by
    obtain ⟨U,t,ht⟩:= h x
    filter_upwards [U.hom.isOpenMap.isOpen_range.mem_nhds ⟨_,t.apply_center_up⟩] with y hy
    exact ht (ofPoint y) (((ofPoint y).nonempty_lift_iff U.hom).mpr (by simpa)).some
  refine ⟨s,And.symm ⟨isOpen_iff_mem_nhds.mpr ?_,isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)⟩,
    fun x => (key x).self_of_nhds⟩
  · intro x hx
    simpa using (key (ofPoint x)).mono (fun _ e => e.mp hx)
  · intro x hx
    change ∀ᶠ y in nhds x,y ∉ s
    change ¬P (ofPoint x) at hx
    simpa using (key (ofPoint x)).mono (fun _ e => mt e.mpr hx)
theorem preconnected (X:Scheme.{0}) [PreconnectedSpace X] :
    (EtSite X).Preconnected:= by
  intro P h
  obtain ⟨s,hs,h⟩:= of_clopen h
  suffices ∀ x y,P x→ P y from fun x y => ⟨this x y,this y x⟩
  rintro x y
  rw [h,h]
  intro hx
  rw [hs.eq_univ ⟨_,hx⟩]
  trivial
open scoped Classical in
theorem of_clopen_affine {P:(Sp R).GeomPt→ Prop} (h:(EtSite (Sp R)).Clopen P) :
    ∃ e:R,IsIdempotentElem e ∧ ∀ x,x.rv e = if P x then 1 else 0:= by
  obtain ⟨s,hs,h⟩:= of_clopen h
  obtain ⟨e,he,hs⟩:= PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (R:= R) hs
  refine ⟨e,he,fun x => ?_⟩
  have hh:P x ↔ x.rv e ≠ 0:= (h x).trans <| by
    change x.ps ∈ (s:Set (PrimeSpectrum R)) ↔ _
    rw [hs]
    exact x.ps_mem_basicOpen e
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (he.map x.rv) with H|H <;> simp [hh,H]
end EtSite
namespace Sheets
theorem IsLocal.clopen_eq {S:Site} {M:S.pt→ Type*} {a:Sheets M}
    (ha:a.IsLocal) {s t:∀ x,M x} (hs:a.Global s) (ht:a.Global t) :
    S.Clopen (fun x => s x = t x):= by
  intro x
  obtain ⟨U,y,e,he⟩:= ha.frame x
  have h:= ((hs U).near_eq (e.good (s x)) (x:= y) (by simp [he])).and
    ((ht U).near_eq (e.good (t x)) (x:= y) (by simp [he]))
  obtain ⟨V,z,f,-,h⟩:= h
  exact ⟨V,z,fun p w => by dsimp; rw [(h p w).1,(h p w).2,Equiv.apply_eq_iff_eq]⟩
end Sheets
namespace OverPoint
variable [Algebra R S]
public def liftSol (x:(Sp R).GeomPt) :
    x.Lift (Sp.map (algebraMap R S)) ≃ Sol x.rv S where
  toFun t:= ⟨t.up.rv,fun r => by
    have h:t.up.rv.comp (algebraMap R S) = x.rv:= by
      apply Function.LeftInverse.injective Sp.pre_map
      rw [Sp.map_comp,map_rv,map_rv]
      exact t.fac
    exact DFunLike.congr_fun h r⟩
  invFun u:= ⟨Sp.map u.toRingHom,by
    have h:u.toRingHom.comp (algebraMap R S) = x.rv:= RingHom.ext u.commutes
    rw [← Sp.map_comp,h,map_rv]⟩
  left_inv t:= Lift.ext t.up.map_rv
  right_inv u:= Sol.ext (by have:= DFunLike.congr_fun (Sp.pre_map u.toRingHom); exact this)
end OverPoint
variable {I:Type} [Finite I] {D:I→ Type} [∀ i,CommRing (D i)] [∀ i,Algebra R (D i)]
namespace Sol
variable {K:Type*} [CommRing K] [IsDomain K] {σ:R →+* K}
theorem pi_bijective:Function.Bijective
    (fun p:(i:I) × Sol σ (D i) => p.2.comp (Pi.evalAlgHom R D p.1)):= by
  classical
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    have h' (a:∀ i,D i):u (a i) = v (a j):= by
      have:= DFunLike.congr_fun h a; exact this
    obtain rfl:i = j:= by
      by_contra! ne
      simpa [ne.symm] using h' (Pi.single i 1)
    congr
    apply Sol.ext; intro a
    simpa using h' (Pi.single i a)
  · intro u
    obtain ⟨i,q,h⟩:= PrimeSpectrum.exists_comap_evalRingHom_eq ⟨RingHom.ker u.toRingHom,
      RingHom.ker_isPrime _⟩
    let f:= Pi.evalRingHom D i
    have ker:RingHom.ker f ≤ RingHom.ker u.toRingHom:= by
      rw [← show q.asIdeal.comap f = RingHom.ker u.toRingHom from congrArg PrimeSpectrum.asIdeal h]
      apply Ideal.ker_le_comap
    let g:= f.liftOfSurjective (Function.surjective_eval _) ⟨_,ker⟩
    have hg (a:∀ i,D i):g (a i) = u a:= by
      have hh:g.comp f = u.toRingHom:= RingHom.liftOfSurjective_comp ..
      have:= DFunLike.congr_fun hh a; exact this
    exact ⟨⟨i,g,fun r => (hg (algebraMap R _ r)).trans (u.commutes r)⟩,Sol.ext hg⟩
public def ofPi:(Σ i,Sol σ (D i)) ≃ Sol σ (∀ i,D i) :=
  Equiv.ofBijective _ pi_bijective
@[simp]
theorem ofPi_symm_eval (i:I) (u:Sol σ (D i)) :
    ofPi.symm (u.comp (Pi.evalAlgHom R D i)) = ⟨i,u⟩ :=
  ofPi.symm_apply_apply ⟨i,u⟩
end Sol
namespace EtSite
variable [Algebra R S]
theorem etale_iff:Etale (Sp.map (algebraMap R S)) ↔ Algebra.Etale R S :=
  HasRingHomProperty.Spec_iff.trans RingHom.etale_algebraMap
variable [Algebra.Etale R S]
public abbrev affine (R S:Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    (Sp R).EtChart :=
  ⟨Sp S,Sp.map (algebraMap R S),etale_iff.mpr inferInstance⟩
variable [Algebra R A] [Algebra R B] [Algebra.Etale R A] [Algebra.Etale R B]
public def affineMap (f:A →ₐ[R] B):affine R B ⟶ affine R A :=
  ⟨Sp.map f.toRingHom,by
    change (Sp.map f.toRingHom ≫ Sp.map (algebraMap R A)) = Sp.map (algebraMap R B)
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)⟩
theorem liftSol_res {x:(Sp R).GeomPt} (u:x.Lift (affine R B).hom) (f:A →ₐ[R] B) :
    x.liftSol (u.res (affineMap f)) = (x.liftSol u).comp f:= by
  have:= DFunLike.congr_fun (u.up.rv_push f.toRingHom)
  exact Sol.ext this
theorem sp_etale:Etale (Sp.map (algebraMap R S)):= (affine R S).prop
noncomputable local instance _linst_f303_sp_etale_1:∀ {R S:Type} [inst:CommRing.{0} R] [inst_1:CommRing.{0} S] [inst_2:Algebra.{0,0} R S] [Algebra.Etale.{0,0} R S],AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0,0} R S)):= @_root_.OAT.EtSite.sp_etale
theorem hasSol [Module.FaithfullyFlat R S] (x:(Sp R).GeomPt):Nonempty (Sol x.rv S) :=
  ((x.nonempty_lift_iff (affine R S).hom).mpr
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat (B:= S) x.ps)).map x.liftSol
end EtSite
namespace Sheets
open EtSite
noncomputable local instance _linst_f303_sp_etale_2:∀ {R S:Type} [inst:CommRing.{0} R] [inst_1:CommRing.{0} S] [inst_2:Algebra.{0,0} R S] [Algebra.Etale.{0,0} R S],AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0,0} R S)):= @_root_.OAT.EtSite.sp_etale
variable {M:(EtSite (Sp R)).pt→ Type*} {a:Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]
public def AffGood (a:Sheets M) (s:∀ x:(Sp R).GeomPt,Sol x.rv S→ M x):Prop :=
  a.Good (U:= affine R S) (fun x t => s x (x.liftSol t))
variable {s t:∀ x:(Sp R).GeomPt,Sol x.rv S→ M x}
theorem AffGood.res (hs:a.AffGood s) (f:S →ₐ[R] A) :
    a.AffGood (fun x u => s x (u.comp f)) :=
  (Good.res hs (affineMap f)).congr fun _ _ => congrArg _ (liftSol_res _ _)
open scoped Classical in
theorem AffGood.equalizer (hs:a.AffGood s) (ht:a.AffGood t) (ha:a.IsLocal) :
    ∃ e:S,IsIdempotentElem e ∧
      ∀ (x:(Sp R).GeomPt) (u:Sol x.rv S),u e = if s x u = t x u then 1 else 0:= by
  let V:= affine R S
  let f:= OverSite.map (@Etale) EtField.sp V.hom
  have h {v:∀ x:(Sp R).GeomPt,Sol x.rv S→ M x} (hv:a.AffGood v) :
      (f.pullSheets a).Global (fun y => v _ ((f y).liftSol (y.taut V.hom))) :=
    fun U => f.pull_good (OverSite.taut_global V U) hv
  obtain ⟨e,he,H⟩:= of_clopen_affine ((ha.pull f).clopen_eq (h hs) (h ht))
  refine ⟨e,he,fun x u => ?_⟩
  obtain ⟨u,rfl⟩:= x.liftSol.surjective u
  induction x,u using Lift.induction with
  | taut y => exact H y
variable [∀ i,Algebra.Etale R (D i)]
theorem AffGood.pi {v:∀ x:(Sp R).GeomPt,Sol x.rv (∀ i,D i)→ M x}
    (h:∀ i,a.AffGood (fun x u => v x (u.comp (Pi.evalAlgHom R D i)))) :
    a.AffGood v:= by
  apply a.locality
  intro x w
  obtain ⟨⟨i,u⟩,eq⟩:= Sol.pi_bijective.surjective (x.liftSol w)
  obtain ⟨y,rfl⟩:= x.liftSol.surjective u
  refine ⟨_,y,affineMap (Pi.evalAlgHom R D i),x.liftSol.injective
    ((liftSol_res _ _).trans eq),?_⟩
  exact Good.congr (h i) fun p z => congrArg (v p) (liftSol_res _ _).symm
theorem AffGood.glue (v:∀ (i:I) (x:(Sp R).GeomPt),Sol x.rv (D i)→ M x)
    (h:∀ i,a.AffGood (v i)) :
    ∃ w:∀ x:(Sp R).GeomPt,Sol x.rv (∀ i,D i)→ M x,a.AffGood w ∧
      ∀ i x u,w x (u.comp (Pi.evalAlgHom R D i)) = v i x u:= by
  refine ⟨fun x u => (fun p:Σ i,Sol x.rv (D i) => v p.1 x p.2)
    (Sol.ofPi.symm u),?_,?_⟩
  · apply pi
    intro i
    exact Good.congr (h i) fun x t => by dsimp; rw [Sol.ofPi_symm_eval]
  · intro i x u; dsimp; rw [Sol.ofPi_symm_eval]
public structure AffFrame (a:Sheets M) (S:Type) [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (J:Type*) where
  equiv (x:(Sp R).GeomPt) (u:Sol x.rv S):J ≃ M x
  good (i:J):a.AffGood (fun x u => equiv x u i)
variable {J:Type*}
public instance:CoeFun (a.AffFrame S J) (fun _ => ∀ x,Sol x.rv S→ (J ≃ M x)) :=
  ⟨AffFrame.equiv⟩
public def Frame.affine (f:a.Frame (EtSite.affine R S) J):a.AffFrame S J where
  equiv x u:= f x (x.liftSol.symm u)
  good i:= (f.good i).congr (fun _ _ => by simp)
public def AffFrame.frame (f:a.AffFrame S J):a.Frame (affine R S) J :=
  ⟨fun x u => f x (x.liftSol u),f.good⟩
public def AffFrame.pi (f:∀ i,a.AffFrame (D i) J):a.AffFrame (∀ i,D i) J where
  equiv x u:= (f (Sol.ofPi.symm u).1) x (Sol.ofPi.symm u).2
  good j:= AffGood.pi (fun i => Good.congr ((f i).good j) fun x t => by
    dsimp; rw [Sol.ofPi_symm_eval])
private theorem affine_refinement (U:(Sp R).EtChart) (p:U.left) :
    ∃ (C:Type) (_:CommRing C) (_:Algebra R C) (_:Algebra.Etale R C)
      (g:affine R C ⟶ U),p ∈ Set.range g.left:= by
  suffices h:∃ (C:CommRingCat) (f:Spec C ⟶ U.left),Etale f ∧ p ∈ Set.range f by
    obtain ⟨C,f,hf,hp⟩:= h
    let i:Sp C ⟶ U.left:= f
    have:Etale i:= hf
    let:= (Sp.pre ((i ≫ U.hom))).toAlgebra
    have w:(i ≫ U.hom) = Sp.map (algebraMap R C):= (Sp.map_pre _).symm
    have:Algebra.Etale R C:= etale_iff.mp (w ▸ inferInstanceAs (Etale ((i ≫ U.hom))))
    exact ⟨C,_,_,this,⟨i,w⟩,hp⟩
  obtain ⟨i,hi⟩:= U.left.affineCover.exists_eq p
  have:Etale (U.left.affineCover.f i):= by infer_instance
  exact ⟨_,U.left.affineCover.f i,this,hi⟩
theorem IsLocal.affine_frame (ha:a.IsLocal)
    (e:∀ x,Nonempty (J ≃ M x)) :
    ∃ (S:Type) (_:CommRing S) (_:Algebra R S) (_:Algebra.Etale R S)
      (_:Module.FaithfullyFlat R S),Nonempty (a.AffFrame S J):= by
  have h (p:Sp R) :
      ∃ (C:Type) (_:CommRing C) (_:Algebra R C) (_:Algebra.Etale R C),
        p ∈ Set.range (affine R C).hom ∧ Nonempty (a.AffFrame C J):= by
    obtain ⟨x,rfl⟩:= center_surjective p
    obtain ⟨U,u,f,-⟩:= ha.frame x
    obtain ⟨C,_,_,_,g,y,hy⟩:= affine_refinement U u.up.center
    exact ⟨C,_,_,inferInstance,⟨y,by rw [← g.w,Scheme.Hom.comp_apply,hy,
      Lift.apply_center_up]⟩,⟨((f.res g).relabel (e x).some).affine⟩⟩
  choose C _ _ _ hp f using h
  obtain ⟨t,-,ht⟩:= isCompact_univ.elim_nhds_subcover
    (fun p => Set.range (affine R (C p)).hom)
    (fun p _ => (affine R (C p)).hom.isOpenMap.isOpen_range.mem_nhds (hp p))
  refine ⟨∀ i:t,C i,inferInstance,inferInstance,inferInstance,?_,
    ⟨.pi (fun i => (f i).some)⟩⟩
  apply Module.FaithfullyFlat.of_comap_surjective
  change Function.Surjective (affine R (∀ i:t,C i)).hom
  intro p
  obtain ⟨i,hi,y,hy⟩:= Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  let g:= affineMap (Pi.evalAlgHom R (fun i:t => C i) ⟨i,hi⟩)
  exact ⟨g.left y,by rw [← Scheme.Hom.comp_apply,g.w]; exact hy⟩
theorem Lisse.affine_frame (ha:a.Lisse) [ConnectedSpace (PrimeSpectrum R)] :
    ∃ (S:Type) (_:CommRing S) (_:Algebra R S) (_:Algebra.Etale R S)
      (_:Module.FaithfullyFlat R S) (n:ℕ),Nonempty (a.AffFrame S (Fin n)):= by
  have:ConnectedSpace (Sp R):= inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨p⟩:= (inferInstance:Nonempty (Sp R))
  let x:= ofPoint p
  have:= ha.finite x
  obtain ⟨n,⟨e⟩⟩:= Finite.exists_equiv_fin (M x)
  obtain ⟨S,_,_,_,_,h⟩:= ha.isLocal.affine_frame (fun y =>
    (Site.FPath.nonempty (preconnected _) x y).map fun g => e.symm.trans (g.tr ha))
  exact ⟨S,_,_,_,inferInstance,n,h⟩
variable [Module.FaithfullyFlat R S]
theorem AffFrame.lisse [Finite J] (f:a.AffFrame S J):a.Lisse where
  isLocal:= .of_frames (fun x => ⟨_,x.liftSol.symm (hasSol x).some,_,⟨f.frame⟩⟩)
  finite x:= Finite.of_equiv J (f x (hasSol x).some)
theorem AffFrame.compare {N:(EtSite (Sp R)).pt→ Type*} {b:Sheets N}
    (f:a.AffFrame S J) (g:b.AffFrame S J)
    (h:∀ x u v i j,f x u i = f x v j→ g x u i = g x v j) :
    ∃ m:∀ x,M x ≃ N x,a.Map b (fun x => m x):= by
  let u (x:(Sp R).GeomPt):Sol x.rv S:= (hasSol x).some
  refine ⟨fun x => (f x (u x)).symm.trans (g x (u x)),map_of_enough_germs fun x w => ?_⟩
  obtain ⟨i,rfl⟩:= (f x (u x)).surjective w
  exact ⟨_,x.liftSol.symm (u x),_,by simp,f.good i,
    Good.congr (g.good i) fun y _ => h _ _ _ _ _ (Equiv.apply_symm_apply _ _).symm⟩
end Sheets
namespace EtSite
public def sol (R A:Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Etale R A] :
    Sheets (S:= EtSite (Sp R)) (fun x => Sol x.rv A) :=
  ((EtSite (Sp R)).chart (affine R A)).reindex (fun x => x.liftSol)
variable [Algebra R A] [Algebra.Etale R A] [Algebra R S] [Algebra.Etale R S]
theorem affGood_sol:(sol R A).AffGood (fun _ u => u) :=
  (Sheets.map_reindex ..).good
theorem map_sol_iff {M:(EtSite (Sp R)).pt→ Type*} {a:Sheets M}
    {f:∀ x:(Sp R).GeomPt,Sol x.rv A→ M x} :
    (sol R A).Map a f ↔ a.AffGood f:= by
  refine ⟨fun h => h affGood_sol,fun h => ?_⟩
  exact Sheets.map_of_enough_germs fun x u => ⟨_,x.liftSol.symm u,_,by simp,affGood_sol,h⟩
theorem map_sol_comp (f:A →ₐ[R] S) :
    (sol R S).Map (sol R A) (fun _ u => u.comp f) :=
  map_sol_iff.mpr (affGood_sol.res f)
end EtSite
namespace EtSite
variable [Algebra R A] [Algebra R S]
variable {K:Type*} [CommRing K] {σ τ:R →+* K}
public def solCast (h:σ = τ):Sol σ A ≃ Sol τ A where
  toFun x:= x.ofEq h
  invFun x:= x.ofEq h.symm
  left_inv _:= rfl
  right_inv _:= rfl
public def solEquiv (e:A ≃ₐ[R] S):Sol σ S ≃ Sol σ A where
  toFun x:= x.comp e.toAlgHom
  invFun x:= x.comp e.symm.toAlgHom
  left_inv _:= Sol.ext (by simp)
  right_inv _:= Sol.ext (by simp)
public def solPi [IsDomain K]:I ≃ Sol σ (I→ R) :=
  Equiv.trans (β:= Σ _i:I,Sol σ R)
    { toFun i:= ⟨i,σ,fun _ => rfl⟩
      invFun:= Sigma.fst
      left_inv _:= rfl
      right_inv:= by rintro ⟨i,u⟩; exact congrArg (Sigma.mk i) (Sol.ext fun r => (u.commutes r).symm) }
    Sol.ofPi
public def ofSplit [IsDomain K] (e:(S ⊗[R] A) ≃ₐ[S] (I→ S)) (u:Sol σ S) :
    I ≃ Sol σ A :=
  ((solPi (σ:= u.toRingHom)).trans (solEquiv e)).trans
    (Sol.tensorEquiv.trans (solCast (RingHom.ext u.commutes)))
theorem ofSplit_apply [IsDomain K] (e:(S ⊗[R] A) ≃ₐ[S] (I→ S))
    (u:Sol σ S) (i:I) (a) :
    ofSplit e u i a = u (e (1 ⊗ₜ a) i):= rfl
variable [Algebra.Etale R A] [Algebra.Etale R S]
public def splitFrame (e:(S ⊗[R] A) ≃ₐ[S] (I→ S)) :
    (sol R A).AffFrame S I where
  equiv _ u:= ofSplit e u
  good i :=
    affGood_sol.res <|
      (Pi.evalAlgHom R (fun _ => S) i).comp <|
        (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
theorem lisse_sol [Module.Finite R A] [ConnectedSpace (PrimeSpectrum R)] :
    (sol R A).Lisse:= by
  have:= Module.FinitePresentation.of_finite_of_finitePresentation R A
  obtain ⟨p⟩:= (inferInstance:Nonempty (PrimeSpectrum R))
  have h:Module.rankAtStalk (R:= R) A = (Module.rankAtStalk A p:ℕ):= by
    ext q; simp only [Pi.natCast_apply,Nat.cast_id]
    exact Module.isLocallyConstant_rankAtStalk.apply_eq_of_preconnectedSpace q p
  obtain ⟨S,_,_,_,_,_,h⟩:= Algebra.IsFiniteSplit.exists_tensorProduct_of_etale h
  obtain ⟨_,⟨e⟩⟩:= Algebra.IsFiniteSplit.nonempty_algEquiv_fun S (S ⊗[R] A)
  exact (splitFrame e).lisse
end EtSite
namespace EtSite
variable [Algebra R S]
theorem idem_ext {a b:S} (ha:IsIdempotentElem a) (hb:IsIdempotentElem b)
    (h:∀ (x:(Sp R).GeomPt) (u:Sol x.rv S),u a = u b):a = b :=
  rv_ext_idem ha hb fun y => h _ (_root_.OAT.OverPoint.liftSol _ (y.taut _))
private theorem zero_cover {J:Type*} (e:J→ S)
    (h:∀ (x:(Sp R).GeomPt) (u:Sol x.rv S),∃ i,u (e i) ≠ 0)
    (z:S) (hz:∀ i,e i * z = 0):z = 0:= by
  let K:= LinearMap.ker (LinearMap.mulRight S z)
  have top:K = ⊤:= by
    by_contra hK
    obtain ⟨P,hp,le⟩:= Ideal.exists_le_maximal K hK
    obtain ⟨y,hy⟩:= ps_surjective ⟨P,inferInstance⟩
    have:∃ i,y.rv (e i) ≠ 0:= h _ (liftSol _ (y.taut _))
    obtain ⟨i,hi⟩:= this
    rw [← y.ps_mem_basicOpen,hy,PrimeSpectrum.mem_basicOpen] at hi
    exact hi (le (hz i))
  have:(1:S) ∈ K:= top ▸ trivial
  simpa using (show 1 * z = 0 from this)
end EtSite
end OAT
end
end
noncomputable section
namespace OAT.Sheets
open AlgebraicGeometry TensorProduct EtSite
open scoped Classical
variable {R S D:Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M:(EtSite (Sp R)).pt→ Type*} {a:Sheets M}
namespace Descend
open Algebra.TensorProduct (includeLeft includeRight)
public structure Witness (τ:∀ x:(Sp R).GeomPt,Sol x.rv D→ M x) where
  E:D ⊗[R] D
  idem:IsIdempotentElem E
  detect (x:(Sp R).GeomPt) (u:Sol x.rv (D ⊗[R] D)) :
    u E = if τ x (u.comp ((includeLeft:D →ₐ[R] D ⊗[R] D))) = τ x (u.comp ((includeRight:D →ₐ[R] D ⊗[R] D))) then 1 else 0
  O:Type
  [ring:CommRing O]
  [algebra:Algebra R O]
  p:D →ₐ[R] O
  q:D →ₐ[R] O
  related (x:(Sp R).GeomPt) (u:Sol x.rv O):τ x (u.comp p) = τ x (u.comp q)
  comm (z:D) (hz:p z = q z):E * ((includeLeft:D →ₐ[R] D ⊗[R] D)) z = E * ((includeRight:D →ₐ[R] D ⊗[R] D)) z
variable {τ:∀ x:(Sp R).GeomPt,Sol x.rv D→ M x}
theorem witness [Algebra.Etale R D] (ha:a.IsLocal) (hτ:a.AffGood τ) :
    Nonempty (Witness τ):= by
  have:Algebra.Etale R (D ⊗[R] D):= .comp _ D _
  obtain ⟨E,he,detect⟩:= (hτ.res ((includeLeft:D →ₐ[R] D ⊗[R] D))).equalizer (hτ.res ((includeRight:D →ₐ[R] D ⊗[R] D))) ha
  let g:= IsScalarTower.toAlgHom R (D ⊗[R] D) (Localization.Away E)
  refine ⟨⟨E,he,detect,Localization.Away E,g.comp ((includeLeft:D →ₐ[R] D ⊗[R] D)),g.comp ((includeRight:D →ₐ[R] D ⊗[R] D)),?_,?_⟩⟩
  · intro x u
    have h:IsUnit (g E):= IsLocalization.Away.algebraMap_isUnit E
    have h':(u.comp g) E ≠ 0:= (h.map u).ne_zero
    rw [detect] at h'
    exact of_not_not fun h => h' (if_neg h)
  · intro z hz
    change algebraMap _ (Localization.Away E) (((includeLeft:D →ₐ[R] D ⊗[R] D)) z) = algebraMap _ _ (((includeRight:D →ₐ[R] D ⊗[R] D)) z) at hz
    obtain ⟨n,h⟩:= IsLocalization.Away.exists_of_eq E hz
    rw [← he.pow_succ_eq n,pow_succ',mul_assoc,mul_assoc,h]
namespace Witness
public noncomputable instance _inst_f303_ring_3.{_su0}:{R D:Type}→ [inst:CommRing.{0} R]→ [inst_1:CommRing.{0} D]→ [inst_2:Algebra.{0,0} R D]→ {M:OAT.Site.pt.{1} (OAT.EtSite (AlgebraicGeometry.Sp.{0} R))→ Type _su0}→ {τ:(x:(AlgebraicGeometry.Sp.{0} R).GeomPt)→ OAT.Sol.{0,0,0} (OAT.OverPoint.rv x) D→ M x}→ (self:OAT.Sheets.Descend.Witness.{_su0} τ)→ CommRing.{0} (OAT.Sheets.Descend.Witness.O.{_su0} self):= @_root_.OAT.Sheets.Descend.Witness.ring.{_su0}
public noncomputable instance _inst_f303_algebra_4.{_su0}:{R D:Type}→ [inst:CommRing.{0} R]→ [inst_1:CommRing.{0} D]→ [inst_2:Algebra.{0,0} R D]→ {M:OAT.Site.pt.{1} (OAT.EtSite (AlgebraicGeometry.Sp.{0} R))→ Type _su0}→ {τ:(x:(AlgebraicGeometry.Sp.{0} R).GeomPt)→ OAT.Sol.{0,0,0} (OAT.OverPoint.rv x) D→ M x}→ (self:OAT.Sheets.Descend.Witness.{_su0} τ)→ Algebra.{0,0} R (OAT.Sheets.Descend.Witness.O.{_su0} self):= @_root_.OAT.Sheets.Descend.Witness.algebra.{_su0}
variable (W:Witness τ)
public abbrev B:= W.p.equalizer W.q
public def diag (d:D →ₐ[R] S):S ⊗[R] D :=
  Algebra.TensorProduct.map d (AlgHom.id R D) W.E
theorem idem_diag (d:D →ₐ[R] S):IsIdempotentElem (W.diag d):= W.idem.map _
theorem diag_detect (d:D →ₐ[R] S) (x:(Sp R).GeomPt) (u:Sol x.rv (S ⊗[R] D)) :
    u (W.diag d) =
      if τ x ((u.comp includeLeft).comp d) = τ x (u.comp includeRight) then 1 else 0:= by
  let v:= u.comp (Algebra.TensorProduct.map d (AlgHom.id R D))
  have h₁:v.comp ((includeLeft:D →ₐ[R] D ⊗[R] D)) = (u.comp includeLeft).comp d:= by apply Sol.ext; intro _; simp [v]
  have h₂:v.comp ((includeRight:D →ₐ[R] D ⊗[R] D)) = u.comp includeRight:= by apply Sol.ext; intro _; simp [v]
  change v W.E = _
  simpa only [h₁,h₂] using W.detect x v
public def inc:S ⊗[R] W.B →ₐ[R] S ⊗[R] D :=
  Algebra.TensorProduct.map (AlgHom.id R S) W.B.val
theorem inc_injective [Module.Flat R S] :
    Function.Injective (W.inc (S:= S)) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M:= S) W.B.val.toLinearMap
    Subtype.val_injective
theorem exists_inc_diag [Module.Flat R S] (d:D →ₐ[R] S) :
    ∃ z,W.inc z = W.diag d:= by
  suffices h:Algebra.TensorProduct.map (AlgHom.id R S) W.p (W.diag d) =
      Algebra.TensorProduct.map (AlgHom.id R S) W.q (W.diag d) by
    obtain ⟨z,hz⟩:= (AlgHom.tensorEqualizerEquiv R S W.p W.q).surjective ⟨_,h⟩
    rw [AlgHom.tensorEqualizerEquiv_apply] at hz
    exact ⟨z,by have hh:= congrArg Subtype.val hz; rwa [AlgHom.coe_tensorEqualizer] at hh⟩
  apply idem_ext (R:= R) ((W.idem_diag d).map _) ((W.idem_diag d).map _)
  intro x u
  have H (f:D →ₐ[R] W.O) :
      u (Algebra.TensorProduct.map (AlgHom.id R S) f (W.diag d)) =
      if τ x ((u.comp includeLeft).comp d) = τ x ((u.comp includeRight).comp f)
      then 1 else 0:= by
    let v:= u.comp (Algebra.TensorProduct.map (AlgHom.id R S) f)
    have h₁:v.comp includeLeft = u.comp includeLeft:= by apply Sol.ext; intro _; simp [v]
    have h₂:v.comp includeRight = (u.comp includeRight).comp f:= by apply Sol.ext; intro _; simp [v]
    rw [← h₁,← h₂]
    exact W.diag_detect d x v
  rw [H,H,W.related]
public def eval (d:D →ₐ[R] S):S ⊗[R] D →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) d fun _ _ => Commute.all ..
theorem diag_eval (d:D →ₐ[R] S) (z:S ⊗[R] W.B) :
    W.diag d * includeLeft (S:= R) (eval d (W.inc z)) = W.diag d * W.inc z:= by
  induction z with
  | zero => simp
  | add _ _ h k => simp only [map_add,mul_add,h,k]
  | tmul s b =>
    have h:= congrArg (Algebra.TensorProduct.map d (AlgHom.id R D)) (W.comm b b.property)
    rw [map_mul,map_mul,Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,map_one,map_one] at h
    change W.diag d * (d b ⊗ₜ 1) = W.diag d * (1 ⊗ₜ (b:D)) at h
    have h':= congrArg (· * (s ⊗ₜ 1)) h
    simpa [eval,inc,mul_assoc,mul_comm (d b) s] using h'
variable {I:Type} [Finite I]
public def splitMap (d:I→ D →ₐ[R] S):S ⊗[R] W.B →ₐ[S] (I→ S) :=
  AlgHom.pi (fun i => (eval (d i)).comp (Algebra.TensorProduct.map (AlgHom.id S S) W.B.val))
omit [Finite I] in
theorem splitMap_apply (d:I→ D →ₐ[R] S) (z) (i) :
    W.splitMap d z i = eval (d i) (W.inc z):= rfl
variable (d:I→ D →ₐ[R] S)
  (hd:∀ x (u:Sol x.rv S),Function.Bijective (fun i => τ x (u.comp (d i))))
include hd
omit [Finite I] in
theorem splitMap_injective [Module.Flat R S]:Function.Injective (W.splitMap d):= by
  rw [injective_iff_map_eq_zero]
  intro z h
  apply W.inc_injective
  rw [map_zero]
  refine zero_cover (R:= R) (fun i => W.diag (d i)) ?_ _ ?_
  · intro x u
    obtain ⟨i,hi⟩:= (hd x (u.comp includeLeft)).surjective (τ x (u.comp includeRight))
    exact ⟨i,by rw [diag_detect,if_pos hi]; exact one_ne_zero⟩
  · intro i
    rw [← W.diag_eval,← splitMap_apply,h]
    simp
omit [Finite I] in
theorem eval_diag (i j:I):eval (d j) (W.diag (d i)) = if i = j then 1 else 0:= by
  apply idem_ext (R:= R) ((W.idem_diag _).map _) (by split; exact .one; exact .zero)
  intro x u
  let v:= u.comp ((eval (d j)).restrictScalars R)
  change v (W.diag _) = _
  have h₁:v.comp includeLeft = u:= by apply Sol.ext; intro _; simp [v,eval]
  have h₂:v.comp includeRight = u.comp (d j):= by apply Sol.ext; intro _; simp [v,eval]
  rw [diag_detect,h₁,h₂]
  have eq:τ x (u.comp (d i)) = τ x (u.comp (d j)) ↔ i = j :=
    (hd x u).injective.eq_iff
  simp only [eq,apply_ite u,map_one,map_zero]
theorem splitMap_surjective [Module.Flat R S]:Function.Surjective (W.splitMap d):= by
  cases nonempty_fintype I
  choose z h using fun i => W.exists_inc_diag (d i)
  intro t
  refine ⟨∑ i,t i • z i,funext fun j => ?_⟩
  simp only [map_sum,map_smul]
  simp [splitMap_apply,h,W.eval_diag d hd]
omit hd
theorem _root_.OAT.Sol.exists_tensor_pair {K:Type*} [CommRing K] {σ:R →+* K} (u:Sol σ S) (v:Sol σ D) :
    ∃ z:Sol σ (S ⊗[R] D),z.comp includeLeft = u ∧ z.comp includeRight = v:= by
  let:= σ.toAlgebra
  change Sol (algebraMap R K) _ at u v
  let w:= Algebra.TensorProduct.lift (Sol.equivAlgHom u) (Sol.equivAlgHom v)
    (fun _ _ => Commute.all ..)
  change ∃ z:Sol (algebraMap R K) (S ⊗[R] D),z.comp includeLeft = u ∧ z.comp includeRight = v
  exact ⟨Sol.equivAlgHom.symm w,by apply Sol.ext; intro _; simp [w],by apply Sol.ext; intro _; simp [w]⟩
theorem desc {x:(Sp R).GeomPt} {u v:Sol x.rv D} (h:τ x u = τ x v) (b:W.B) :
    u b = v b:= by
  obtain ⟨z,rfl,rfl⟩:= Sol.exists_tensor_pair u v
  have he:z W.E = 1:= by rw [W.detect,if_pos h]
  have:= congrArg z (W.comm b b.property)
  rw [map_mul,map_mul,he,one_mul,one_mul] at this
  exact this
end Witness
variable [Algebra.Etale R S] [Module.FaithfullyFlat R S] [Algebra.Etale R D]
theorem represent {I:Type} [Finite I] (f:a.AffFrame S I)
    (hτ:a.AffGood τ) (d:I→ D →ₐ[R] S)
    (hd:∀ x u i,τ x (u.comp (d i)) = f x u i) :
    ∃ (B:Type) (_:CommRing B) (_:Algebra R B) (_:Algebra.Etale R B)
      (_:Module.Finite R B) (m:∀ x,M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x):= by
  obtain ⟨W⟩:= witness f.lisse.isLocal hτ
  have h (x) (u:Sol x.rv S):Function.Bijective (fun i => τ x (u.comp (d i))):= by
    simp_rw [hd]; exact (f x u).bijective
  let e:= AlgEquiv.ofBijective (W.splitMap d) ⟨W.splitMap_injective d h,
    W.splitMap_surjective d h⟩
  have:Algebra.IsFiniteSplit S (S ⊗[R] W.B):= .of_algEquiv e.symm
  have:Module.Finite R W.B:= .of_finite_tensorProduct_of_faithfullyFlat S
  have:Algebra.Etale R W.B:= .of_etale_tensorProduct_of_faithfullyFlat S
  have eval (x) (u) (i) (b:W.B):splitFrame e x u i b = u (d i b):= by
    change u (W.splitMap d (1 ⊗ₜ b) i) = _
    simp [W.splitMap_apply,Witness.inc,Witness.eval]
  refine ⟨W.B,_,_,_,inferInstance,f.compare (splitFrame e) ?_⟩
  intro x u v i j eq
  apply Sol.ext; intro b
  rw [eval,eval]
  rw [← hd,← hd] at eq
  exact W.desc eq b
end Descend
theorem Lisse.represent [ConnectedSpace (PrimeSpectrum R)] (ha:a.Lisse) :
    ∃ (B:Type) (_:CommRing B) (_:Algebra R B) (_:Algebra.Etale R B)
      (_:Module.Finite R B) (m:∀ x,M x ≃ Sol x.rv B),
      a.Map (sol R B) (fun x => m x):= by
  obtain ⟨S,_,_,_,_,n,⟨f⟩⟩:= ha.affine_frame
  obtain ⟨τ,hτ,e⟩:= AffGood.glue (D:= fun _ => S) _ f.good
  exact Descend.represent f hτ (Pi.evalAlgHom R _) (fun x u i => e i x u)
end OAT.Sheets
end
end

-- Deep.Et.LocFlat
section
section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace OAT.OverPoint
variable {X Y:Scheme.{0}} (x:X.GeomPt)
public instance {i j:x.Idx} (h:i ≤ j):Etale (x.basis.trans h):= by
  have:Etale ((x.basis.trans h ≫ x.basis.map i)):= by
    rw [x.basis.trans_map]
    infer_instance
  exact Etale.of_comp _ (x.basis.map i)
lemma flat_stageMap {i j:x.Idx} (h:i ≤ j):(x.stageMap i j h).Flat:= by
  have:Flat (Sp.map (x.stageMap i j h)):= by
    rw [spMap_stageMap]
    infer_instance
  exact Flat.SpecMap_iff.mp this
private lemma spread_rel (i:x.Idx) {ι:Type} [Fintype ι]
    (f:ι→ x.basis.ring i) (v:ι→ x.O)
    (h:∑ n,x.ofStage i (f n) * v n = 0) :
    ∃ k,∃ e:i ≤ k,∃ w:ι→ x.basis.ring k,
      (∀ n,x.ofStage k (w n) = v n) ∧
      ∑ n,x.stageMap i k e (f n) * w n = 0:= by
  choose l a ha using fun n => x.exists_ofStage (v n)
  obtain ⟨j,hj⟩:= ((Set.finite_range l).insert i).bddAbove
  have e:i ≤ j:= hj (Set.mem_insert _ _)
  have e' (n):l n ≤ j:= hj (Set.mem_insert_of_mem _ ⟨n,rfl⟩)
  let b (n):= x.stageMap _ _ (e' n) (a n)
  have hv (n):x.ofStage j (b n) = v n:= by simpa [b] using ha n
  have h':x.ofStage j (∑ n,x.stageMap _ _ e (f n) * b n) = x.ofStage j 0:= by
    simpa [hv]
  obtain ⟨k,d,hk⟩:= x.ofStage_eq h'
  refine ⟨k,e.trans d,fun n => x.stageMap _ _ d (b n),by simp [hv],?_⟩
  rw [← x.stageMap_comp]
  simpa using hk
lemma flat_ofStage (i:x.Idx):(x.ofStage i).Flat:= by
  let:= (x.ofStage i).toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f v h
  obtain ⟨k,e,w,hv,hw⟩:= x.spread_rel i f v h
  let:= (x.stageMap _ _ e).toAlgebra
  obtain ⟨m,a,u,h₁,h₂⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation
      (R:= x.basis.ring i) (M:= x.basis.ring k)).mp
      (x.flat_stageMap e) (f:= f) (x:= w) hw
  refine ⟨m,a,fun j => x.ofStage k (u j),fun n => ?_,h₂⟩
  rw [← hv n,h₁,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x.ofStage k (x.stageMap i k e _ * _) = x.ofStage i (a n j) * _
  rw [map_mul,ofStage_stageMap]
public instance (i:x.Idx):Flat (x.proj i):= Flat.SpecMap_iff.mpr (x.flat_ofStage i)
public instance:Flat x.locMap:= by
  rw [← x.proj_map Classical.ofNonempty]
  infer_instance
lemma isPullback_ofOs :
    IsPullback (𝟙 _) (Sp.map x.ofOs) x.locMap (X.ptOs x.center).hom:= by
  have w:(Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  exact IsPullback.mk' (by simp [w]) (fun _ _ _ h _ => by simpa using h)
    (fun _ a b e => ⟨a,Category.comp_id _,(cancel_mono (X.ptOs x.center).hom).mp
      (by rw [Category.assoc,w,e])⟩)
lemma faithfullyFlat_ofOs:x.ofOs.FaithfullyFlat:= by
  have h:Flat (Sp.map x.ofOs) :=
    MorphismProperty.of_isPullback x.isPullback_ofOs inferInstance
  let:= x.ofOs.toAlgebra
  have:Module.Flat (X.Os x.center) x.O:= Flat.SpecMap_iff.mp h
  have:IsLocalHom (algebraMap (X.Os x.center) x.O) :=
    inferInstanceAs (IsLocalHom x.ofOs)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
lemma ofOs_injective:Function.Injective x.ofOs:= x.faithfullyFlat_ofOs.injective
lemma germ_eq_iff (s t:Γ(X,⊤)) :
    x.germ s = x.germ t ↔ X.germOs ⊤ x.center trivial s = X.germOs ⊤ x.center trivial t:= by
  rw [← x.ofOs_injective.eq_iff,x.ofOs_germOs_top,x.ofOs_germOs_top]
lemma ext_germ {s t:Γ(X,⊤)} (h:∀ x:X.GeomPt,x.germ s = x.germ t):s = t:= by
  apply X.germOs_ext
  intro y _
  obtain ⟨x,rfl⟩:= center_surjective y
  exact (x.germ_eq_iff ..).mp (h x)
lemma fpqc_ofOs:Flat (Sp.map x.ofOs) ∧ Surjective (Sp.map x.ofOs) :=
  (flat_and_surjective_SpecMap_iff _).mpr x.faithfullyFlat_ofOs
lemma ext_locMap {f g:X ⟶ Y}
    (h:∀ x:X.GeomPt,(x.locMap ≫ f) = (x.locMap ≫ g)):f = g:= by
  apply Scheme.Hom.ext_ptOs
  intro y
  obtain ⟨x,rfl⟩:= center_surjective y
  obtain ⟨_,_⟩:= x.fpqc_ofOs
  have:= Flat.epi_of_flat_of_surjective (Sp.map x.ofOs)
  apply Scheme.pt.ext
  have e:(Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  rw [← cancel_epi (Sp.map x.ofOs),Scheme.pt.hom_pt,Scheme.pt.hom_pt,
    ← Category.assoc,← Category.assoc,e]
  exact h x
lemma range_locMap :
    Set.range x.locMap = {a | a ⤳ x.center}:= by
  have w:(Sp.map x.ofOs ≫ (X.ptOs x.center).hom) = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  have:= x.fpqc_ofOs.2
  rw [← w]
  change Set.range ((X.ptOs x.center).hom ∘ Sp.map x.ofOs) = _
  rw [Set.range_comp,(Sp.map x.ofOs).surjective.range_eq,Set.image_univ]
  exact Scheme.range_fromSpecStalk
section
variable (f:Y ⟶ X) [StrictUniqueLift f]
lemma exists_lift_strict (y:Y) (h:f y = x.center) :
    ∃ t:x.Lift f,t.up.center = y:= by
  obtain ⟨p,hp,-⟩:= Scheme.Pullback.exists_preimage_pullback (f:= f) (g:= x.hom) y default h
  obtain ⟨p,rfl⟩:= center_surjective p
  let a:= (p.hom ≫ pullback.fst f x.hom)
  let b:= (p.hom ≫ pullback.snd f x.hom)
  obtain ⟨l,w,e⟩:= StrictUniqueLift.exists_lift f b (isStrictCenter_field _)
    x.hom a (by simp [a,b,pullback.condition])
  refine ⟨⟨l,w⟩,?_⟩
  change l default = _
  rw [Subsingleton.elim (default:Sp x.Ω) (b default),← Scheme.Hom.comp_apply,e]
  exact hp
lemma nonempty_lift_strict:Nonempty (x.Lift f) ↔ x.center ∈ Set.range f :=
  ⟨fun ⟨t⟩ => ⟨_,t.apply_center_up⟩,fun ⟨y,hy⟩ =>
    ⟨(x.exists_lift_strict f y hy).choose⟩⟩
end
lemma nonempty_lift_locMap (y:X.GeomPt) :
    Nonempty (y.Lift x.locMap) ↔ y.center ⤳ x.center:= by
  rw [nonempty_lift_strict,range_locMap]
  rfl
end OAT.OverPoint
end
end
end

-- Curves.Integrals.Comparison
section
section
noncomputable section
namespace OAT.Curves
open KaehlerDifferential Analytic Matrix Module Series
section
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {α:Type*}
public structure IsFormBasis (ω:α→ Ω[A⁄k]):Prop where
  independent:LinearIndependent k (fun i => classOf k A (ω i))
  span:Submodule.span k (Set.range (fun i => classOf k A (ω i))) = ⊤
namespace IsFormBasis
variable {ω:α→ Ω[A⁄k]}
public def basis (h:IsFormBasis ω):Basis α k (HdR k A) :=
  Basis.mk h.independent (ge_of_eq h.span)
@[simp] theorem basis_apply (h:IsFormBasis ω) (i):h.basis i = classOf k A (ω i):= by
  simp [basis]
theorem of_basis (b:Basis α k (HdR k A)) (h:∀ i,b i = classOf k A (ω i)):IsFormBasis ω :=
  ⟨by simpa only [funext h] using b.linearIndependent,
    by simpa only [funext h] using b.span_eq⟩
theorem exists_of_basis (b:Basis α k (HdR k A)) :
    ∃ ω:α→ Ω[A⁄k],IsFormBasis ω:= by
  choose ω h using fun i => classOf_surjective k A (b i)
  exact ⟨ω,of_basis b (fun i => (h i).symm)⟩
theorem baseChange {K B:Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (h:IsFormBasis ω) (f:A →ₐ[k] B) (hf:IsBaseChange K (HdR.mapTo K f)) :
    IsFormBasis (fun i => omegaMapTo K f (ω i)) :=
  of_basis ((h.basis.baseChange K).map hf.equiv) (by intro; simp; rfl)
theorem tensor (K:Type) [Field K] [Algebra k K] (h:IsFormBasis ω) :
    IsFormBasis (fun i => omegaMapTo K (Algebra.TensorProduct.includeRight:A →ₐ[k] TensorProduct k K A) (ω i)) :=
  h.baseChange _ (HdR.isBaseChange_tensor ..)
theorem pathBasis [Perfect] [FreeCurve] [SmoothCurve k A] (h:IsFormBasis ω)
    (ι:k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    Nonempty (PathBasis (Sol ι A) α) :=
  PathBasis.nonempty_of_basis ι h.basis
end IsFormBasis
namespace PathBasis
theorem pathConnected {C:Type*} [TopologicalSpace C] [Nonempty C] (b:PathBasis C α) :
    PathConnectedSpace C :=
  ⟨inferInstance,b.joined⟩
theorem connectedOfPt {C:Type*} [TopologicalSpace C] (b:PathBasis C α)
    (x:C):ConnectedSpace C:= by
  have:Nonempty C:= ⟨x⟩
  have:= b.pathConnected
  infer_instance
theorem exists_isFormBasis [Perfect] [SmoothCurve k A] {ι:k →+* ℂ}
    [Finite α] [Nonempty (Sol ι A)] (b:PathBasis (Sol ι A) α) :
    ∃ ω:α→ Ω[A⁄k],IsFormBasis ω:= by
  have:= b.pathConnected
  let c:= Free.chooseBasis k (HdR k A)
  obtain ⟨e⟩:= b.indices_equiv c
  exact IsFormBasis.exists_of_basis (c.reindex e.symm)
end PathBasis
end
section
variable {C α β:Type*} [TopologicalSpace C] [Plots C] {x y:C}
public def holonomySeries [IsAnalyticCurve C] (n:ℕ) (ω:α→ OneForm C) :
    PathSeries C ℂ α n where
  app:= holonomy (.fin n) ω
  aug_app:= aug_holonomy _ _
  app_trans:= holonomy_trans _ _
@[simp] theorem holonomySeries_app [IsAnalyticCurve C] (n:ℕ) (ω:α→ OneForm C)
    (γ:πpath x y) :
    (holonomySeries n ω).app γ = holonomy (.fin n) ω γ:= rfl
namespace PathBasis
variable [IsAnalyticCurve C] [Finite β] (b:PathBasis C β) (n:ℕ)
public abbrev comparison (ω:α→ OneForm C) (x y:C) :
    TWords ℂ β n →ₗ[ℂ] TWords ℂ α n :=
  b.lift (holonomySeries n ω) x y
variable (ω:α→ OneForm C)
@[simp] theorem comparison_betti (γ:πpath x y) :
    b.comparison n ω x y (b.betti ℂ n γ) = holonomy (.fin n) ω γ :=
  b.lift_betti _ _
@[simp] theorem trunc_comparison {m:ℕ} (h:Bound.fin m ≤ .fin n) (x y:C) (v) :
    trunc h (b.comparison n ω x y v) = b.comparison m ω x y (trunc h v) :=
  b.trunc_lift _ _ _ _ _ (fun _ => trunc_holonomy ..) _
end PathBasis
end
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {ι:k →+* ℂ} {α β:Type*} {x y:Sol ι A}
public abbrev regularHolonomy (ω:α→ Ω[A⁄k]) (b:Bound) (γ:πpath x y) :
    Series ℂ α b :=
  holonomy b (oneForm ι ∘ ω) γ
theorem regularHolonomy_apply {b:Bound} (ω:α→ Ω[A⁄k]) (γ:πpath x y)
    {l} (hl:b.Allows l.length) :
    regularHolonomy ω b γ l = regularWord γ (l.map ω):= by
  rw [regularWord,List.map_map,regularHolonomy,holonomy_apply _ _ hl]
theorem regularHolonomy_coeff (ω:α→ Ω[A⁄k]) (n:ℕ)
    (γ:πpath x y) (w:Word α n) :
    (regularHolonomy ω (.fin n) γ).coeff w = regularWord γ (w.val.map ω):= by
  rw [Series.coeff_eq,regularHolonomy_apply _ _ w.2]
namespace PathBasis
public def firstPeriod (b:PathBasis (Sol ι A) β) (ω:α→ Ω[A⁄k])
    (x:Sol ι A):Matrix α β ℂ :=
  Matrix.of (fun i j => regularWord (b.gen x j) [ω i])
section
variable (b:PathBasis (Sol ι A) β) [IsAnalyticCurve (Sol ι A)]
theorem firstMatrix_eq (ω:α→ Ω[A⁄k]) (n:ℕ) (hn:1 ≤ n) (x:Sol ι A) :
    b.firstMatrix (holonomySeries n (oneForm ι ∘ ω)) x = b.firstPeriod ω x:= by
  ext
  exact regularHolonomy_apply _ _ (l:= [_]) hn
theorem firstPeriod_change_point (ω:α→ Ω[A⁄k]) (x y:Sol ι A) :
    b.firstPeriod ω x = b.firstPeriod ω y:= by
  simp_rw [← firstMatrix_eq _ _ 1 le_rfl]
  exact b.firstMatrix_change_point ..
end
section
variable [SmoothCurve k A] [Perfect] (b:PathBasis (Sol ι A) β) {ω:α→ Ω[A⁄k]}
theorem bijective_firstPeriod [Fintype β] [Finite α]
    (h:IsFormBasis ω) (x:Sol ι A) :
    Function.Bijective (b.firstPeriod ω x).mulVec:= by
  classical
  let:= ι.toAlgebra
  let:= Fintype.ofFinite α
  have:= b.connectedOfPt x
  obtain ⟨e,he⟩:= Perfect.equiv_exists x
  let a:= (h.basis.baseChange ℂ).map (e.trans (b.equivLoopChar x))
  let d:= Pi.basisFun ℂ β
  have:b.firstPeriod ω x = (d.toMatrix a)ᵀ:= by
    ext i j
    rw [transpose_apply,Basis.toMatrix_apply]
    simp only [d,Pi.basisFun_repr,a,Basis.map_apply,Basis.baseChange_apply,
      IsFormBasis.basis_apply,LinearEquiv.trans_apply,equivLoopChar_apply,he]
    rfl
  rw [this]
  refine Function.bijective_iff_has_inverse.mpr ⟨(a.toMatrix d)ᵀ.mulVec,?_,?_⟩ <;>
    intro <;> rw [mulVec_mulVec,← transpose_mul,Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self,
      transpose_one,one_mulVec]
theorem bijective_comparison [IsAnalyticCurve (Sol ι A)] [Finite β] [Finite α]
    (h:IsFormBasis ω) (n:ℕ) (x y:Sol ι A) :
    Function.Bijective (b.comparison n (oneForm ι ∘ ω) x y):= by
  let:= Fintype.ofFinite β
  refine b.bijective_lift _ _ _ (fun hn => ?_)
  rw [firstMatrix_eq _ _ _ hn]
  exact b.bijective_firstPeriod h x
end
variable [Finite α] [DecidableEq α]
open Classical in
public def compGL (b:PathBasis (Sol ι A) α) (ω:α→ Ω[A⁄k]) (n:ℕ)
    (x y:Sol ι A):GL (Word α n) ℂ :=
  if h:∃ P:GL (Word α n) ℂ,∀ γ:πpath x y,
      P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff then
    h.choose
  else 1
theorem compGL_of_spec (b:PathBasis (Sol ι A) α) (ω:α→ Ω[A⁄k]) (n:ℕ)
    (x y:Sol ι A) (P:GL (Word α n) ℂ)
    (h:∀ γ:πpath x y,P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff) :
    b.compGL ω n x y = P:= by
  unfold compGL
  split
  next he => exact Units.ext (b.matrix_ext x y (fun γ => (he.choose_spec γ).trans (h γ).symm))
  next he => exact (he ⟨P,h⟩).elim
variable [SmoothCurve k A] [Perfect] (b:PathBasis (Sol ι A) α) {ω:α→ Ω[A⁄k]}
theorem compGL_val [IsAnalyticCurve (Sol ι A)] (h:IsFormBasis ω) (n:ℕ) (x y:Sol ι A) :
    (b.compGL ω n x y).val = Series.toMatrix (b.comparison n (oneForm ι ∘ ω) x y):= by
  obtain ⟨P,hP⟩:= (Series.isUnit_toMatrix _).mpr (b.bijective_comparison h n x y)
  rw [b.compGL_of_spec _ _ _ _ P,hP]
  intro γ
  rw [hP,Series.toMatrix_mulVec,comparison_betti]
noncomputable local instance _linst_bbce_analyticCurve_1:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] {ι:RingHom.{0,0} k ℂ} [OAT.Curves.CurveTopo] [OAT.Curves.SmoothCurve.{0,0} k A],OAT.Curves.IsAnalyticCurve.{0} (OAT.Sol.{0,0,0} ι A):= @_root_.OAT.Curves.analyticCurve
variable [CurveTopo]
theorem compGL_betti (h:IsFormBasis ω) (n:ℕ) (γ:πpath x y) :
    (b.compGL ω n x y).val *ᵥ (b.betti ℂ n γ).coeff =
      (regularHolonomy ω (.fin n) γ).coeff:= by
  rw [b.compGL_val h,Series.toMatrix_mulVec,comparison_betti]
theorem compGL_transport (b':PathBasis (Sol ι A) α) (h:IsFormBasis ω)
    (n:ℕ) (a:Sol ι A) (γ:πpath x y) :
    (b'.compGL ω n a y).val * (b.transportGL ℂ n b' a γ).val =
      leftMatrix (regularHolonomy ω (.fin n) γ) * (b.compGL ω n a x).val:= by
  rw [b'.compGL_val h,b.compGL_val h]
  exact b.toMatrix_lift_mul_transportGL ..
theorem compGL_triangular (h:IsFormBasis ω) (n:ℕ) (x y:Sol ι A)
    (v w:Word α n) (hlt:v.val.length < w.val.length) :
    b.compGL ω n x y v w = 0:= by
  rw [b.compGL_val h]
  exact b.toMatrix_lift_triangular _ _ _ _ _ hlt
theorem compGL_leading (h:IsFormBasis ω) (n:ℕ) (x y:Sol ι A)
    (v w:Word α n) (he:v.val.length = w.val.length) :
    b.compGL ω n x y v w = (List.zipWith (b.firstPeriod ω x) v.val w.val).prod:= by
  rw [b.compGL_val h,comparison,b.toMatrix_lift_leading _ _ _ _ _ he]
  cases n with
  | zero =>
    have:v.val = []:= by
      have:v.val.length ≤ 0:= v.2
      simpa
    rw [this]
    rfl
  | succ n => rw [firstMatrix_eq _ _ _ (by omega)]
theorem compGL_row_mem (h:IsFormBasis ω) (n:ℕ) (x y:Sol ι A) (v:Word α n)
    {S:Type*} [SetLike S ℂ] [AddSubgroupClass S ℂ] (M:S) :
    (∀ w,b.compGL ω n x y v w ∈ M) ↔
      ∀ γ:πpath x y,regularWord γ (v.val.map ω) ∈ M:= by
  let L:TWords ℂ α n →ₗ[ℤ] ℂ :=
    { toFun:= fun f => f v,map_add':= by simp,map_smul':= fun _ _ => Series.smul_apply .. }
  let V:Submodule ℤ ℂ :=
    { carrier:= (M:Set ℂ)
      zero_mem':= zero_mem M
      add_mem':= fun h g => add_mem h g
      smul_mem':= fun _ _ h => zsmul_mem h _ }
  rw [b.compGL_val h]
  simp_rw [Series.toMatrix_apply,← regularHolonomy_apply ω _ v.2,regularHolonomy,
    ← b.comparison_betti]
  let F:= L.comp ((b.comparison n (oneForm ι ∘ ω) x y).restrictScalars ℤ)
  simpa only [Submodule.span_le,Set.range_subset_iff] using!
    (iff_of_eq (congrArg (· ≤ V) (b.span_apply x y F).symm))
theorem compGL_period [IteratedComparison] (h:IsFormBasis ω) (n:ℕ)
    (hx:∀ a,x a ∈ qbar) (hy:∀ a,y a ∈ qbar) (v w) :
    b.compGL ω n x y v w ∈ periodField :=
  (b.compGL_row_mem h n x y v periodField).mpr
    (fun γ => regularWord.mem_periodField γ _ hx hy) w
end PathBasis
namespace PathBasis
noncomputable local instance _linst_bbce_analyticCurve_2:∀ {k A:Type} [inst:Field.{0} k] [inst_1:CommRing.{0} A] [inst_2:Algebra.{0,0} k A] {ι:RingHom.{0,0} k ℂ} [OAT.Curves.CurveTopo] [OAT.Curves.SmoothCurve.{0,0} k A],OAT.Curves.IsAnalyticCurve.{0} (OAT.Sol.{0,0,0} ι A):= @_root_.OAT.Curves.analyticCurve
section
variable [SmoothCurve k A] {B:Type} [CommRing B] [Algebra k B] [SmoothCurve k B]
  [Finite α] [Finite β] [DecidableEq α] [DecidableEq β] [CurveTopo] [Perfect]
  (b:PathBasis (Sol ι A) α) (c:PathBasis (Sol ι B) β)
theorem compGL_push {ω:α→ Ω[A⁄k]} {η:β→ Ω[B⁄k]}
    (hω:IsFormBasis ω) (hη:IsFormBasis η) (n:ℕ)
    (f:B →ₐ[k] A) (g:C(Sol ι A,Sol ι B)) (hg:∀ p a,g p a = p (f a))
    (hx:∀ a,x a ∈ Set.range ι) (hy:∀ a,y a ∈ Set.range ι) :
    ∃ D:Matrix (Word β n) (Word α n) k,
      D.map ι * (b.compGL ω n x y).val =
        (c.compGL η n (g x) (g y)).val * Series.toMatrix (b.push ℂ n c g x y):= by
  choose D hD using (fun v:Word β n =>
    iteratedIntegral_reduction hx hy hω.span n ((v.val.map η).map (omegaMapTo k f))
      (by simp))
  refine ⟨Matrix.of D,b.matrix_ext x y (fun γ => ?_)⟩
  rw [← mulVec_mulVec,b.compGL_betti hω,← mulVec_mulVec,
    Series.toMatrix_mulVec,push_betti,c.compGL_betti hη]
  funext v
  rw [regularHolonomy_coeff,regularWord.mapTo _ f g hg,regularWord,hD]
  simp only [mulVec,dotProduct,Series.coeff_eq]
  rfl
end
section
open Path.Homotopic.Quotient
variable {C D:Type*} [TopologicalSpace C] [TopologicalSpace D]
  (b:PathBasis D α) (e:C ≃ₜ D)
public def viaHomeo (x y:C):πpath x y ≃ πpath (e x) (e y) where
  toFun γ:= γ.map (e:C(C,D))
  invFun γ:= (γ.map (e.symm:C(D,C))).cast (by simp) (by simp)
  left_inv γ:= cast_map_map_symm e.symm γ
  right_inv:= by
    rintro ⟨γ⟩
    exact congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext <| funext fun t =>
      e.apply_symm_apply (γ t))
public def comapHomeo:PathBasis C α where
  equiv:= (viaHomeo e _ _).trans b.equiv
  equiv_trans p q:= by
    change b.equiv ((p.trans q).map e) = b.equiv (q.map e) * b.equiv (p.map e)
    simp
variable {x y:C}
theorem comapHomeo_equiv (γ:πpath x y) :
    (b.comapHomeo e).equiv γ = b.equiv (γ.map e):= rfl
theorem map_comapHomeo_gen (x:C) (i) :
    ((b.comapHomeo e).gen x i).map (e:C(C,D)) = b.gen (e x) i:= by
  apply b.equiv.injective
  rw [← comapHomeo_equiv,equiv_gen]
  exact (b.equiv_gen _ _).symm
variable (R:Type*) [CommRing R]
theorem comapHomeo_betti (n:ℕ) (γ:πpath x y) :
    (b.comapHomeo e).betti R n γ = b.betti R n (γ.map e):= rfl
theorem comapHomeo_push [Finite α] (n:ℕ) (x y:C) :
    (b.comapHomeo e).push R n b e x y = LinearMap.id :=
  (b.comapHomeo e).betti_ext x y (fun _ => push_betti ..)
end
theorem compGL_comapHomeo
    {K B:Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [SmoothCurve k A] [SmoothCurve K B] {σ:K →+* ℂ}
    [Finite α] [DecidableEq α] [CurveTopo] [Perfect]
    (b:PathBasis (Sol ι A) α) {ω:α→ Ω[A⁄k]} (h:IsFormBasis ω)
    (f:A →ₐ[k] B) (e:Sol σ B ≃ₜ Sol ι A)
    (he:∀ p a,e p a = p (f a)) (n:ℕ) (x y:Sol σ B) :
    (b.comapHomeo e).compGL (fun i => omegaMapTo K f (ω i)) n x y =
      b.compGL ω n (e x) (e y):= by
  refine compGL_of_spec _ _ _ _ _ _ (fun γ => ?_)
  refine (b.compGL_betti h n (γ.map e)).trans ?_
  funext v
  rw [regularHolonomy_coeff,regularHolonomy_coeff,
    regularWord.mapTo _ f _ he,List.map_map]
  rfl
end PathBasis
end OAT.Curves
end
end
end

-- Deep.Et.EtO
section
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace OAT
open OverPoint
variable {X Y Z:Scheme.{0}}
namespace EtSite
variable {U V W:X.EtChart} {ι:Type*}
lemma effectiveEpiFamily {Z:ι→ Scheme.{0}} (f:∀ i,Z i ⟶ X) [∀ i,Etale (f i)]
    (h:∀ x,∃ i,x ∈ Set.range (f i)):EffectiveEpiFamily Z f:= by
  have hs:Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage X :=
    (Scheme.ofArrows_mem_precoverage_iff _).mpr ⟨h,fun _ => ⟨inferInstance,inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hs)
lemma cover_iff {V:ι→ X.EtChart} (f:∀ i,V i ⟶ U) :
    (∀ (x:X.GeomPt) (t:x.Lift U.hom),∃ i,∃ s:x.Lift (V i).hom,s.res (f i) = t) ↔
      ∀ u,∃ i,u ∈ Set.range (f i).left:= by
  constructor
  · intro h u
    obtain ⟨y,rfl⟩:= center_surjective u
    obtain ⟨i,s,e⟩:= h _ (y.taut U.hom)
    exact ⟨i,s.up.center,congrArg (fun t => t.up.center) e⟩
  · intro h x t
    obtain ⟨i,hi⟩:= h t.up.center
    obtain ⟨s⟩:= (nonempty_lift_iff ..).mpr hi
    exact ⟨i,⟨s.hom,by rw [← (f i).w,s.fac_assoc]; exact t.fac⟩,Lift.ext s.fac⟩
lemma glue_hom {V:ι→ X.EtChart} (f:∀ i,V i ⟶ U)
    (h:∀ u,∃ i,u ∈ Set.range (f i).left)
    (g:∀ i,(V i).left ⟶ Y)
    (hg:∀ i j (W:X.EtChart) (a:W ⟶ V i) (b:W ⟶ V j),(a ≫ f i) = (b ≫ f j) →
      (a.left ≫ g i) = (b.left ≫ g j)) :
    ∃ l:U.left ⟶ Y,∀ i,((f i).left ≫ l) = g i:= by
  have:= effectiveEpiFamily _ h
  refine ⟨_,EffectiveEpiFamily.fac _ _ g ?_⟩
  intro Z i j a b h
  let p:= pullback.fst (f i).left (f j).left
  let q:= pullback.snd (f i).left (f j).left
  have w:(p ≫ (f i).left) = (q ≫ (f j).left):= pullback.condition
  have e:(p ≫ g i) = (q ≫ g j):= hg i j (.of ((p ≫ (V i).hom))) ⟨p,rfl⟩
    ⟨q,show (q ≫ (V j).hom) = (p ≫ (V i).hom) by
      simpa [(f i).w,(f j).w] using congrArg (fun x => CategoryStruct.comp x U.hom) w.symm⟩
    (OverChart.ext _ _ w)
  simpa [p,q,pullback.lift_fst_assoc,pullback.lift_snd_assoc] using congrArg (fun x => CategoryStruct.comp (pullback.lift a b h) x) e
lemma ext_span (U:X.EtChart) {a b:U.left ⟶ Y}
    (h:∀ (x:X.GeomPt) (t:x.Lift U.hom),(t.span ≫ a) = (t.span ≫ b)) :
    a = b:= by
  apply ext_locMap
  intro y
  rw [← y.mapLoc_span U.hom,Category.assoc,Category.assoc,h]
lemma glue_span (s:∀ (x:X.GeomPt),x.Lift U.hom→ (x.loc ⟶ Y))
    (h:∀ (x:X.GeomPt) (t:x.Lift U.hom),∃ (V:X.EtChart) (u:x.Lift V.hom) (f:V ⟶ U),
      u.res f = t ∧ ∃ g:V.left ⟶ Y,∀ (y:X.GeomPt) (v:y.Lift V.hom),
        s y (v.res f) = (v.span ≫ g)) :
    ∃ g:U.left ⟶ Y,∀ x t,s x t = (t.span ≫ g):= by
  choose V u f hu g hg using (fun i:Σ x:X.GeomPt,x.Lift U.hom => h i.1 i.2)
  obtain ⟨l,hl⟩:= glue_hom f ((cover_iff _).mp fun x t => ⟨⟨x,t⟩,u ⟨x,t⟩,hu ⟨x,t⟩⟩) g (by
    intro i j W a b he
    apply ext_span W
    intro y v
    rw [← Category.assoc,← Category.assoc,← span_res,← span_res,← hg,← hg]
    exact congrArg (s y) (((EtSite X).map_comp ..).symm.trans (by
      rw [he]; exact (EtSite X).map_comp ..)))
  refine ⟨l,fun x t => ?_⟩
  let i:Σ x:X.GeomPt,x.Lift U.hom:= ⟨x,t⟩
  change s i.1 i.2 = (i.2.span ≫ l)
  rw [← hu i,hg,span_res,Category.assoc,hl]
lemma chart_good_iff (s:∀ x:X.GeomPt,x.Lift U.hom→ x.Lift V.hom) :
    ((EtSite X).chart V).Good (U:= U) s ↔ ∃ f:U ⟶ V,s = (EtSite X).map f:= by
  refine ⟨fun hs => ?_,by rintro ⟨f,rfl⟩; exact (EtSite X).chart_good f⟩
  obtain ⟨g,hg⟩:= glue_span (U:= U) (fun x t => (s x t).span) (by
    intro x t
    obtain ⟨W,u,f,h,g,e⟩:= hs x t
    refine ⟨W,u,f,h,g.left,fun y v => ?_⟩
    have:v.res g = s y (v.res f):= congrFun (congrFun e y) v
    rw [← this,span_res])
  have w:(g ≫ V.hom) = U.hom:= ext_span U (fun x t => by
    rw [← Category.assoc,← hg,Lift.span_fac,Lift.span_fac])
  let f:U ⟶ V:= ⟨g,w⟩
  exact ⟨f,funext fun x => funext fun t =>
    (Lift.span_eq_span _).mp ((hg x t).trans (span_res x t f).symm)⟩
lemma chart_inj {f g:U ⟶ V} (h:∀ (x:X.GeomPt) (t:x.Lift U.hom),
    t.res f = t.res g):f = g:= by
  refine OverChart.ext _ _ (ext_span U fun x t => ?_)
  rw [← span_res,← span_res,h]
public def chartEquiv (U V:X.EtChart):(U ⟶ V) ≃ ((EtSite X).chart V).Sec U :=
  Equiv.ofBijective (EtSite X).yonMap
    ⟨fun _ _ e => chart_inj (fun x t => congrArg (fun h => h.app x t) e),fun s => by
      obtain ⟨f,h⟩:= (chart_good_iff _).mp s.good
      exact ⟨f,Sheets.Hom.ext h.symm⟩⟩
@[simp] lemma chartEquiv_apply (f:U ⟶ V) (x:X.GeomPt) (t:x.Lift U.hom) :
    chartEquiv U V f x t = t.res f:= rfl
variable {D:Y.EtChart} {f:X ⟶ Y}
lemma over_good_iff (s:∀ x:X.GeomPt,x.Lift U.hom→ (x.push f).Lift D.hom) :
    ((map f).overS D).Good (U:= U) s ↔
      ∃ (g:U.left ⟶ D.left) (w:CommSq g U.hom D.hom f),
        ∀ x t,s x t = t.map w:= by
  refine ⟨fun hs => ?_,fun ⟨g,w,h⟩ => (OverSite.square_good w).congr fun x t => (h x t).symm⟩
  have pb:= D.isPullback f
  let e (x:X.GeomPt):= Lift.equiv x pb
  have h:((EtSite X).chart (D.pull f)).Good (U:= U) (fun x t => (e x).symm (s x t)) :=
    (OverSite.square_good pb.toCommSq).map.reflect (fun x => (e x).injective)
      (hs.congr fun x t => ((e x).apply_symm_apply _).symm)
  obtain ⟨i,hi⟩:= (chart_good_iff _).mp h
  refine ⟨(i.left ≫ D.fst f),⟨by rw [Category.assoc,pb.w,i.w_assoc]⟩,fun x t => ?_⟩
  exact ((e x).symm_apply_eq.mp (congrFun (congrFun hi x) t)).trans
    (Lift.ext (Category.assoc ..))
lemma square_inj {g g':U.left ⟶ D.left}
    (w:CommSq g U.hom D.hom f) (w':CommSq g' U.hom D.hom f)
    (h:∀ (x:X.GeomPt) (t:x.Lift U.hom),t.map w = t.map w'):g = g' :=
  ext_span U fun x t => by rw [← span_map x f w,h,span_map]
lemma over_global_iff (s:∀ x:X.GeomPt,(x.push f).Lift D.hom) :
    ((map f).overS D).Global s ↔ ∃ g:X ⟶ D.left,(g ≫ D.hom) = f ∧
      ∀ x,(s x).hom = (x.hom ≫ g):= by
  refine ⟨fun hs => ?_,fun ⟨g,w,h⟩ U => (OverSite.triangle_global g w U).congr
    fun x _ => Lift.ext (h x).symm⟩
  obtain ⟨g,w,e⟩:= (over_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
  exact ⟨g,w.w.trans (Category.id_comp _),fun x =>
    congrArg Lift.hom (e x ⟨x.hom,Category.comp_id _⟩)⟩
lemma chart_global_iff (s:∀ x:X.GeomPt,x.Lift V.hom) :
    ((EtSite X).chart V).Global s ↔ ∃ g:X ⟶ V.left,(g ≫ V.hom) = 𝟙 X ∧
      ∀ x,(s x).hom = (x.hom ≫ g):= by
  constructor
  · intro hs
    obtain ⟨f,hf⟩:= (chart_good_iff _).mp (hs (Scheme.EtChart.of (𝟙 X)))
    exact ⟨f.left,f.w,fun x =>
      congrArg Lift.hom (congrFun (congrFun hf x) ⟨x.hom,Category.comp_id _⟩)⟩
  · rintro ⟨g,w,h⟩ U
    let i:U ⟶ V:= ⟨(U.hom ≫ g),by simp [w]⟩
    exact ((EtSite X).chart_good i).congr fun x t =>
      Lift.ext ((t.fac_assoc g).trans (h x).symm)
end EtSite
end OAT
end
end
end

-- Curves.Paths.GalMatrix
section
section
noncomputable section
namespace OAT.Curves
open Set Function Filter Topology
open Series Matrix
section
variable {k A:Type} [Field k] [CommRing A] [Algebra k A]
  {ι ι' ι'':k →+* ℂ} {σ τ:Gal(ℂ/ℚ)}
  {α β:Type} [Finite α] [DecidableEq α]
public def ProPathMap.gal [ProGalois] [SmoothCurve k A]
    (σ:Gal(ℂ/ℚ)) (e:∀ a,σ (ι a) = ι' a) :
    ProPathMap (Sol.conj (A:= A) σ e) where
  map {_ _}:= ProPath.gal σ (.conj σ e _) (.conj σ e _)
  map_trans _ _:= ProPath.gal_trans ..
  continuous_map:= (ProPath.gal ..).continuous
namespace PathBasis
variable (b:PathBasis (Sol ι A) α) (n:ℕ) (b':PathBasis (Sol ι' A) α)
  (x y:Sol ι A) (x' y':Sol ι' A)
public def IsGalMatrix (σ:Gal(ℂ/ℚ)) (M:GL (Word α n) ZHat):Prop :=
  Sol.Conj σ x x' ∧ Sol.Conj σ y y' ∧
  ∀ (p:ProPath x y) (p':ProPath x' y'),ProPath.GalRel σ p p' →
    M.val *ᵥ (b.proBetti ZHat n p).coeff = (b'.proBetti ZHat n p').coeff
public def galMatrix (σ:Gal(ℂ/ℚ)):GL (Word α n) ZHat:= by
  classical
  exact if h:∃! M,b.IsGalMatrix n b' x y x' y' σ M then h.exists.choose else 1
variable {x y x' y'} [ProGalois] [SmoothCurve k A]
variable {b b' n} in
theorem IsGalMatrix.unique {M N}
    (h:b.IsGalMatrix n b' x y x' y' σ M)
    (k:b.IsGalMatrix n b' x y x' y' σ N):M = N :=
  b.gl_ext_pro x y fun p =>
    let r:= ProPath.galRel σ h.1 h.2.1 p
    (h.2.2 _ _ r).trans (k.2.2 _ _ r).symm
variable {b b' n} in
theorem IsGalMatrix.eq {M}
    (h:b.IsGalMatrix n b' x y x' y' σ M) :
    b.galMatrix n b' x y x' y' σ = M:= by
  have e:∃! N,b.IsGalMatrix n b' x y x' y' σ N:= ⟨_,h,fun _ k => k.unique h⟩
  rw [galMatrix,dif_pos e]
  exact e.exists.choose_spec.unique h
theorem gal_map_surjective (σ:Gal(ℂ/ℚ)) (e:∀ a,σ (ι a) = ι' a) (x y:Sol ι A) :
    Surjective ((ProPathMap.gal σ e).map (x:= x) (y:= y)) :=
  (ProPath.gal ..).surjective
theorem isGalMatrix_proPush (σ:Gal(ℂ/ℚ)) (hx:Sol.Conj σ x x')
    (hy:Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ
      (b.proPushGL ZHat n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y)):= by
  have e:= hx.base
  have ex:x' = Sol.conj σ e x:= hx.conj_eq.symm
  have ey:y' = Sol.conj σ e y:= hy.conj_eq.symm
  subst x' y'
  refine ⟨hx,hy,fun p p' h => ?_⟩
  rw [proPushGL_proBetti,← h.gal_eq]
  rfl
theorem isGalMatrix (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y') :
    b.IsGalMatrix n b' x y x' y' σ (b.galMatrix n b' x y x' y' σ):= by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]
  exact b.isGalMatrix_proPush n b' σ hx hy
theorem galMatrix_proBetti {p:ProPath x y} {p':ProPath x' y'}
    (h:ProPath.GalRel σ p p') :
    (b.galMatrix n b' x y x' y' σ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b'.proBetti ZHat n p').coeff :=
  (b.isGalMatrix n b' h.source h.target).2.2 p p' h
variable {R:Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
theorem map_galMatrix_proBetti {φ:ZHat →+* R} (hc:Continuous φ)
    {p:ProPath x y} {p':ProPath x' y'}
    (h:ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti R n p).coeff =
      (b'.proBetti R n p').coeff:= by
  rw [← b.map_proBetti hc,← b'.map_proBetti hc]
  have e (u:TWords ZHat α n):(Series.map φ u).coeff = φ ∘ u.coeff:= by
    funext i; simp
  rw [e,e]
  funext i
  exact (φ.map_mulVec _ (b.proBetti ZHat n p).coeff i).symm.trans
    (congrArg φ (congrFun (b.galMatrix_proBetti n b' h) i))
theorem mod_galMatrix_proBetti (m:ℕ) [NeZero m]
    {p:ProPath x y} {p':ProPath x' y'}
    (h:ProPath.GalRel σ p p') :
    (GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' x y x' y' σ)).val *ᵥ
        (b.proBetti (ZMod m) n p).coeff =
      (b'.proBetti (ZMod m) n p').coeff :=
  b.map_galMatrix_proBetti n b' (ZHat.continuous_mod m) h
@[simp] theorem galMatrix_one (x y:Sol ι A) :
    b.galMatrix n b x y x y 1 = 1 :=
  b.gl_ext_pro x y (fun p => (b.galMatrix_proBetti n b (.one p)).trans (by simp))
theorem galMatrix_mul (b'':PathBasis (Sol ι'' A) α)
    {x'' y'':Sol ι'' A} (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y')
    (hx':Sol.Conj τ x' x'') (hy':Sol.Conj τ y' y'') :
    b.galMatrix n b'' x y x'' y'' (τ * σ) =
      b'.galMatrix n b'' x' y' x'' y'' τ * b.galMatrix n b' x y x' y' σ:= by
  apply b.gl_ext_pro x y
  intro p
  have h:= ProPath.galRel σ hx hy p
  rw [Units.val_mul,← mulVec_mulVec,b.galMatrix_proBetti n b' h,
    b'.galMatrix_proBetti n b'' (ProPath.galRel τ hx' hy' _)]
  exact b.galMatrix_proBetti n b'' (h.mul (ProPath.galRel ..))
theorem galMatrix_inv (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y') :
    b'.galMatrix n b x' y' x y (σ⁻¹) = (b.galMatrix n b' x y x' y' σ)⁻¹:= by
  rw [eq_inv_iff_mul_eq_one,← b.galMatrix_mul n b' b hx hy hx.inv hy.inv]
  simp
theorem galMatrix_ext (hx:x.Algebraic) (hy:y.Algebraic)
    (hx':Sol.Conj σ x x') (hy':Sol.Conj σ y y')
    (e:galRes σ = galRes τ) :
    b.galMatrix n b' x y x' y' σ = b.galMatrix n b' x y x' y' τ:= by
  apply b.gl_ext_pro x y
  intro p
  have h:= ProPath.galRel σ hx' hy' p
  rw [b.galMatrix_proBetti n b' h,b.galMatrix_proBetti n b' (h.of_galRes_eq hx hy e.symm)]
theorem continuous_galMatrix {D:Type*} [TopologicalSpace D] {g:D→ Gal(ℂ/ℚ)}
    (hx:x.Algebraic) (hy:y.Algebraic)
    (hx':∀ t,Sol.Conj (g t) x x') (hy':∀ t,Sol.Conj (g t) y y')
    (hc:Continuous (galRes ∘ g)) :
    Continuous (fun t => b.galMatrix n b' x y x' y' (g t)):= by
  rw [b.continuous_gl_iff x y]
  intro p
  have h t:= b.galMatrix_proBetti n b' (ProPath.galRel (g t) (hx' t) (hy' t) p)
  simp_rw [h]
  have hp:= ProPath.continuous_gal hx hy hx' hy' hc (continuous_const (y:= p))
  exact Series.continuous_coeff.comp (b'.continuous_proBetti.comp hp)
theorem map_galMatrix_eq {φ:ZHat →+* R} (hc:Continuous φ)
    (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y') :
    GeneralLinearGroup.map φ (b.galMatrix n b' x y x' y' σ) =
      b.proPushGL R n b' (ProPathMap.gal σ hx.base)
        (gal_map_surjective σ hx.base x y):= by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq,map_proPushGL _ _ _ _ hc]
theorem galMatrix_natural {l D:Type} [Field l] [CommRing D] [Algebra l D]
    [SmoothCurve l D] {j j':l →+* ℂ} [Finite β] [DecidableEq β]
    (d:PathBasis (Sol j D) β) (d':PathBasis (Sol j' D) β)
    (φ:D →+* A)
    {f:C(Sol ι A,Sol j D)} {f':C(Sol ι' A,Sol j' D)}
    (hf:∀ x a,f x a = x (φ a)) (hf':∀ x a,f' x a = x (φ a))
    (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y') :
    (d.galMatrix n d' (f x) (f y) (f' x') (f' y') σ).val * toMatrix (b.push ZHat n d f x y)
      = toMatrix (b'.push ZHat n d' f' x' y') * (b.galMatrix n b' x y x' y' σ).val:= by
  apply b.matrix_ext_pro x y
  intro p
  have h:= ProPath.galRel σ hx hy p
  simp only [← mulVec_mulVec,toMatrix_mulVec,push_proBetti,
    d.galMatrix_proBetti n d' (h.map φ hf hf'),b.galMatrix_proBetti n b' h]
theorem galMatrix_transport {z:Sol ι A} {z':Sol ι' A}
    (hz:Sol.Conj σ z z') {p:ProPath x y} {p':ProPath x' y'}
    (h:ProPath.GalRel σ p p') :
    (b.galMatrix n b' z y z' y' σ).val * leftMatrix (b.proBetti ZHat n p) =
      leftMatrix (b'.proBetti ZHat n p') * (b.galMatrix n b' z x z' x' σ).val:= by
  apply b.matrix_ext_pro z x
  intro q
  have g:= ProPath.galRel σ hz h.source q
  rw [← mulVec_mulVec,leftMatrix_mulVec,← proBetti_trans,← mulVec_mulVec,
    b.galMatrix_proBetti n b' g,leftMatrix_mulVec,
    b.galMatrix_proBetti n b' (g.trans h),proBetti_trans]
theorem mod_galMatrix_transport (m:ℕ) [NeZero m]
    {z:Sol ι A} {z':Sol ι' A}
    (hz:Sol.Conj σ z z') {p:ProPath x y} {p':ProPath x' y'}
    (h:ProPath.GalRel σ p p') :
    GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z y z' y' σ)
      * labelGL (b.proLabel (ZMod m) n p) =
      labelGL (b'.proLabel (ZMod m) n p')
      * GeneralLinearGroup.map (ZHat.mod m) (b.galMatrix n b' z x z' x' σ):= by
  have e:= congrArg (fun P:Matrix _ _ ZHat => P.map (ZHat.mod m))
    (b.galMatrix_transport n b' hz h)
  simp only [Matrix.map_mul,map_leftMatrix,
    map_proBetti _ (ZHat.continuous_mod m)] at e
  exact Units.ext e
theorem galMatrix_change (c:PathBasis (Sol ι A) α) (x y:Sol ι A) :
    b.galMatrix n c x y x y 1 = b.transportGL ZHat n c x (.refl y):= by
  apply b.gl_ext_pro x y
  intro p
  rw [b.galMatrix_proBetti n c (.one p),transportGL_mulVec_proBetti]
  simp
theorem galMatrix_val (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y') :
    (b.galMatrix n b' x y x' y' σ).val =
      toMatrix (b.proPush ZHat n b' (ProPathMap.gal σ hx.base) x y):= by
  rw [(b.isGalMatrix_proPush n b' σ hx hy).eq]; rfl
theorem galMatrix_triangular (hx:Sol.Conj σ x x') (hy:Sol.Conj σ y y')
    (v w:Word α n) (h:v.val.length < w.val.length) :
    (b.galMatrix n b' x y x' y' σ).val v w = 0:= by
  rw [b.galMatrix_val n b' hx hy,proPush,toMatrix_lift_triangular _ _ _ _ _ _ h]
end PathBasis
end
namespace PathBasis
variable {K:IntermediateField ℚ ℂ}
    {A:Type} [CommRing A] [Algebra K A]
    {α:Type} [Finite α] [DecidableEq α]
variable (b:PathBasis (Sol (algebraMap K ℂ) A) α) (n:ℕ) (x y:Sol (RingHom.id K) A)
public def gal (b:PathBasis (Sol (algebraMap K ℂ) A) α) (n:ℕ) (x y:Sol (RingHom.id K) A) :
    GK K →* GL (Word α n) ZHat:= by
  classical
  exact if h:∃ g:GK K →* GL (Word α n) ZHat,
    ∀ (τ:GK K) (σ:Gal(ℂ/ℚ)),galRes σ = τ →
      g τ = b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) σ then
    h.choose else 1
variable [ProGalois] [NumberField K] [SmoothCurve K A]
theorem gal_apply (τ:GK K) {σ:Gal(ℂ/ℚ)} (h:galRes σ = τ) :
    b.gal n x y τ =
      b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) σ:= by
  unfold gal
  split
  · rename_i hh; exact hh.choose_spec τ σ h
  · rename_i hh; exfalso; apply hh
    let M:= b.galMatrix n b (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ)) (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))
    have hr (g:GK K):galRes (liftGQ g) ∈ GK K:= by rw [galRes_liftGQ]; exact g.property
    have e (g:GK K) (σ:Gal(ℂ/ℚ)) (h:galRes σ = g):M (liftGQ g) = M σ :=
      b.galMatrix_ext n b (x.algebraic_extend _) (y.algebraic_extend _)
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g))
        (by rw [galRes_liftGQ,h])
    refine ⟨MonoidHom.mk' (fun g => M (liftGQ g)) (fun g f => ?_),e⟩
    exact (e (g*f) (liftGQ g * liftGQ f) (by simp)).trans
      (b.galMatrix_mul n b b
        (x.conj_extend_fixed (hr f)) (y.conj_extend_fixed (hr f))
        (x.conj_extend_fixed (hr g)) (y.conj_extend_fixed (hr g)))
theorem gal_proBetti (τ:GK K) (p:ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    (b.gal n x y τ).val *ᵥ (b.proBetti ZHat n p).coeff =
      (b.proBetti ZHat n (ProPath.galK x y τ p)).coeff:= by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.galMatrix_proBetti n b (ProPath.galK_rel x y τ p (galRes_liftGQ _))
theorem map_gal_proBetti {R:Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] {φ:ZHat →+* R} (hc:Continuous φ)
    (τ:GK K) (p:ProPath (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) :
    (GeneralLinearGroup.map φ (b.gal n x y τ)).val *ᵥ (b.proBetti R n p).coeff =
      (b.proBetti R n (ProPath.galK x y τ p)).coeff:= by
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.map_galMatrix_proBetti n b hc (ProPath.galK_rel x y τ p (galRes_liftGQ _))
theorem continuous_gal:Continuous (b.gal n x y):= by
  rw [b.continuous_gl_iff (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))]
  intro p
  simp_rw [gal_proBetti]
  exact Series.continuous_coeff.comp (b.continuous_proBetti.comp
    (ProPath.continuous_galK x y continuous_id' continuous_const))
theorem gal_triangular (τ:GK K) (v w:Word α n) (h:v.val.length < w.val.length) :
    (b.gal n x y τ).val v w = 0:= by
  have e:galRes (liftGQ τ) ∈ GK K:= by rw [galRes_liftGQ]; exact τ.property
  rw [b.gal_apply n x y τ (galRes_liftGQ _)]
  exact b.galMatrix_triangular n b (x.conj_extend_fixed e) (y.conj_extend_fixed e) v w h
theorem gal_natural {L:IntermediateField ℚ ℂ} [NumberField L]
    {D:Type} [CommRing D] [Algebra L D] [SmoothCurve L D]
    {β:Type} [Finite β] [DecidableEq β]
    (d:PathBasis (Sol (algebraMap L ℂ) D) β) (u v:Sol (RingHom.id L) D)
    (φ:D →+* A)
    {f:C(Sol (algebraMap K ℂ) A,Sol (algebraMap L ℂ) D)}
    (hf:∀ x a,f x a = x (φ a))
    (hx:f (x.extend (algebraMap K ℂ)) = u.extend (algebraMap L ℂ))
    (hy:f (y.extend (algebraMap K ℂ)) = v.extend (algebraMap L ℂ))
    (τ:GK K) (τ':GK L) (hτ:(τ:GQ) = τ') :
    (d.gal n u v τ').val * toMatrix (b.push ZHat n d f (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) =
      toMatrix (b.push ZHat n d f (x.extend (algebraMap K ℂ)) (y.extend (algebraMap K ℂ))) * (b.gal n x y τ).val:= by
  rw [b.gal_apply n x y τ (galRes_liftGQ _),
    d.gal_apply n u v τ' ((galRes_liftGQ τ).trans hτ),← hx,← hy]
  have e:galRes (liftGQ τ) ∈ GK K:= by rw [galRes_liftGQ]; exact τ.property
  exact b.galMatrix_natural n b d d φ hf hf (x.conj_extend_fixed e) (y.conj_extend_fixed e)
end PathBasis
end OAT.Curves
end
end
end

-- Deep.Lisse.EtGalois
section
section
noncomputable section
namespace OAT
open CategoryTheory AlgebraicGeometry TensorProduct
open OverPoint
variable {R S A B:Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
namespace EtSite
public abbrev spMap (σ:R →+* S):= map (Sp.map σ)
variable {σ:R →+* S} [Algebra R A]
public def ev (x:(Sp S).GeomPt) (s:Sol σ A):Sol (spMap σ x).rv A :=
  (s.map x.rv).ofEq (x.rv_push σ).symm
@[simp] theorem ev_apply (x:(Sp S).GeomPt) (s:Sol σ A) (a) :
    ev x s a = x.rv (s a):= rfl
noncomputable local instance _linst_fe69_sp_etale_1:∀ {R S:Type} [inst:CommRing.{0} R] [inst_1:CommRing.{0} S] [inst_2:Algebra.{0,0} R S] [Algebra.Etale.{0,0} R S],AlgebraicGeometry.Etale.{0} (AlgebraicGeometry.Sp.map.{0} (Algebra.algebraMap.{0,0} R S)):= @_root_.OAT.EtSite.sp_etale
theorem triangle (s:Sol σ A) :
    (Sp.map s.toRingHom ≫ Sp.map (algebraMap R A)) = Sp.map σ:= by
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext s.commutes)
theorem of_triangle (g:Sp S ⟶ Sp A)
    (h:(g ≫ Sp.map (algebraMap R A)) = Sp.map σ) :
    ∃ s:Sol σ A,Sp.map s.toRingHom = g:= by
  have e:(Sp.pre g).comp (algebraMap R A) = σ:= by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp,Sp.map_pre,h]
  have:= DFunLike.congr_fun e
  exact ⟨⟨Sp.pre g,this⟩,Sp.map_pre g⟩
theorem hom_ev (x:(Sp S).GeomPt) (s:Sol σ A) :
    ((spMap σ x).liftSol.symm (ev x s)).hom = (x.hom ≫ Sp.map s.toRingHom):= by
  change Sp.map (x.rv.comp s.toRingHom) = _
  rw [Sp.map_comp,map_rv]
variable [Algebra.Etale R A]
theorem ev_ext (s t:Sol σ A) (h:∀ x,ev x s = ev x t):s = t:= by
  have hh:Sp.map s.toRingHom = Sp.map t.toRingHom:= by
    refine OverPoint.hom_ext _ ((triangle s).trans (triangle t).symm) ?_
    intro x
    rw [push_eq_iff,← hom_ev,← hom_ev,h]
  have he:= DFunLike.congr_fun (Function.LeftInverse.injective Sp.pre_map hh)
  exact Sol.ext he
theorem global_ev (s:Sol σ A) :
    ((spMap σ).pullSheets (sol R A)).Global (fun x => ev x s):= by
  have hu:((spMap σ).overS (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (ev x s)) :=
    (over_global_iff _).mpr ⟨_,triangle s,fun x => hom_ev x s⟩
  intro U
  exact ((spMap σ).pull_good (hu U) affGood_sol).congr fun x _ => Equiv.apply_symm_apply ..
theorem of_global {u:∀ x,Sol (spMap σ x).rv A}
    (h:((spMap σ).pullSheets (sol R A)).Global u) :
    ∃ s:Sol σ A,∀ x,ev x s = u x:= by
  have hu:((spMap σ).overS (affine R A)).Global
      (fun x => (spMap σ x).liftSol.symm (u x)):= by
    rw [← Geom.pull_chart]
    exact ((spMap σ).pull_map (Sheets.map_reindex_symm ..)).global h
  obtain ⟨g,hg,eq⟩:= (over_global_iff _).mp hu
  obtain ⟨s,rfl⟩:= of_triangle g hg
  exact ⟨s,fun x => (spMap σ x).liftSol.symm.injective (Lift.ext
    ((hom_ev x s).trans (eq x).symm))⟩
variable [Algebra R B]
public def self (R B:Type) [CommRing R] [CommRing B] [Algebra R B]:Sol (algebraMap R B) B :=
  ⟨RingHom.id _,fun _ => rfl⟩
theorem sol_induction {motive:∀ x:(Sp R).GeomPt,Sol x.rv B→ Prop}
    (taut:∀ y,motive _ (ev y (self R B))) (x:(Sp R).GeomPt) (u:Sol x.rv B) :
    motive x u:= by
  obtain ⟨u,rfl⟩:= x.liftSol.surjective u
  induction x,u using Lift.induction with
  | taut y => exact taut y
theorem hom_ext (f g:A →ₐ[R] B)
    (h:∀ (x:(Sp R).GeomPt) (u:Sol x.rv B),u.comp f = u.comp g):f = g :=
  Sol.equivAlgHom.symm.injective (ev_ext _ _ fun y => h _ (ev y (self R B)))
theorem of_map [Algebra.Etale R B] {f:∀ x:(Sp R).GeomPt,Sol x.rv B→ Sol x.rv A}
    (h:(sol R B).Map (sol R A) f) :
    ∃ g:A →ₐ[R] B,∀ x u,u.comp g = f x u:= by
  obtain ⟨s,hs⟩:= of_global
    (((spMap _).pull_map h).global (global_ev (self R B)))
  exact ⟨Sol.equivAlgHom s,sol_induction hs⟩
omit [Algebra.Etale R A] in
public def evalSelf (x:(Sp R).GeomPt):Sol x.rv R:= ⟨x.rv,fun _ => rfl⟩
theorem global_evalSelf:(sol R R).Global evalSelf:= by
  have hu (x:(Sp R).GeomPt) (u:Sol x.rv R):u = evalSelf x:= Sol.ext u.commutes
  intro U
  refine (sol R R).locality fun x t => ?_
  obtain ⟨_,_,_,e,s,hs,-⟩:= (sol R R).exists_good_over t (evalSelf x)
  exact ⟨_,_,_,e,hs.congr (fun y _ => hu y _)⟩
theorem global_sol {s:∀ x:(Sp R).GeomPt,Sol x.rv A} :
    (sol R A).Global s ↔ ∃ f:A →ₐ[R] R,∀ x,(evalSelf x).comp f = s x:= by
  constructor
  · intro h
    obtain ⟨f,hf⟩:= of_map (B:= R) (f:= fun x _ => s x) fun _ _ _ => h _
    exact ⟨f,fun x => hf x _⟩
  · rintro ⟨f,hf⟩
    rw [← funext hf]
    exact (map_sol_comp f).global global_evalSelf
end EtSite
namespace EtSite
variable [Algebra R A]
public def res [Algebra S B] {σ:R →+* S} (f:Sol ((algebraMap S B).comp σ) A)
    (x:(Sp S).GeomPt) (u:Sol x.rv B):Sol (spMap σ x).rv A :=
  (f.map u.toRingHom).ofEq (Eq.trans
    (RingHom.ext fun r => u.commutes (σ r)) (x.rv_push σ).symm)
@[simp]
theorem res_apply [Algebra S B] {σ:R →+* S} (f:Sol ((algebraMap S B).comp σ) A)
    (x:(Sp S).GeomPt) (u:Sol x.rv B) (a) :
    res f x u a = u (f a):= rfl
theorem map_res [Algebra.Etale R A] [Algebra S B] [Algebra.Etale S B]
    {σ:R →+* S} (f:Sol ((algebraMap S B).comp σ) A) :
    (sol S B).Map ((spMap σ).pullSheets (sol R A)) (res f):= by
  have w:CommSq (Sp.map f.toRingHom) (affine S B).hom (affine R A).hom (Sp.map σ) :=
    ⟨(triangle f).trans (Sp.map_comp ..)⟩
  rw [map_sol_iff]
  refine ((spMap σ).pull_good (OverSite.square_good w) affGood_sol).congr fun x t => ?_
  have:= DFunLike.congr_fun (t.up.rv_push f.toRingHom)
  exact Sol.ext this
variable [Algebra R S]
public def tensor (R A:Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra R S]
    (x:(Sp S).GeomPt) :
    Sol x.rv (S ⊗[R] A) ≃ Sol (spMap (algebraMap R S) x).rv A :=
  Sol.tensorEquiv.trans (solCast (x.rv_push _).symm)
@[simp] theorem tensor_apply (x:(Sp S).GeomPt) (u:Sol x.rv (S ⊗[R] A)) (a:A) :
    tensor R A x u a = u (1 ⊗ₜ a):= rfl
theorem map_tensor [Algebra.Etale R A] :
    (sol S (S ⊗[R] A)).Map ((spMap (algebraMap R S)).pullSheets (sol R A))
      (fun x => tensor R A x):= by
  let f:A →ₐ[R] S ⊗[R] A:= Algebra.TensorProduct.includeRight
  exact map_res ((Sol.equivAlgHom.symm f).ofEq (IsScalarTower.algebraMap_eq R S _))
end EtSite
namespace Geom
variable {S T:Site}
public def sendLoop (f:Geom S T) (x:S.pt):S.FPath x x →* T.FPath (f x) (f x) where
  toFun:= f.sendPath
  map_one':= f.sendPath_refl x
  map_mul' _ _:= f.sendPath_trans _ _
theorem continuous_sendLoop (f:Geom S T) (x:S.pt):Continuous (f.sendLoop x) :=
  f.continuous_sendPath
end Geom
public abbrev EtPath {X:Scheme.{0}} (x y:X.GeomPt):= (EtSite X).FPath x y
namespace Site.FPath
open EtSite
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x y z:(EtSite (Sp R)).pt} {u v:(EtSite (Sp S)).pt} {σ:R →+* S}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
public def trSol (g:EtPath x y):Sol x.rv A ≃ Sol y.rv A :=
  g.tr lisse_sol
theorem locallyConstant_trSol :
    IsLocallyConstant (fun g:EtPath x y => g.trSol (A:= A)) :=
  locallyConstant_tr lisse_sol
@[simp] theorem trSol_refl:(.refl x:EtPath x x).trSol (A:= A) = .refl _ :=
  tr_refl _ lisse_sol
@[simp]
theorem trSol_trans (g:EtPath x y) (k:EtPath y z) :
    (g.trans k).trSol (A:= A) = g.trSol.trans k.trSol :=
  tr_trans _ _ lisse_sol
@[simp] theorem trSol_symm (g:EtPath x y) :
    g.symm.trSol (A:= A) = g.trSol.symm :=
  tr_symm _ lisse_sol
theorem trSol_ev (g:EtPath u v) (s:Sol σ A) :
    ((spMap σ).sendPath g).trSol (ev u s) = ev v s:= by
  rw [trSol,Geom.sendPath_tr]
  exact g.tr_global _ (global_ev s)
theorem trSol_evalSelf (g:EtPath x y) :
    g.trSol (evalSelf x) = evalSelf y :=
  g.tr_global lisse_sol global_evalSelf
theorem trSol_comp [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (g:EtPath x y) (s:Sol x.rv A) (f:B →ₐ[R] A) :
    g.trSol (s.comp f) = (g.trSol s).comp f :=
  g.tr_map lisse_sol lisse_sol (map_sol_comp f) s
variable [ConnectedSpace (PrimeSpectrum S)]
theorem trSol_res [Algebra S B] [Algebra.Etale S B] [Module.Finite S B]
    (g:EtPath u v) (s:Sol u.rv B) (f:Sol ((algebraMap S B).comp σ) A) :
    ((spMap σ).sendPath g).trSol (res f u s) = res f v (g.trSol s):= by
  rw [trSol,Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ (map_res f) s
theorem trSol_tensor [Algebra R S] (g:EtPath u v) (s:Sol u.rv (S ⊗[R] A)) :
    ((spMap (algebraMap R S)).sendPath g).trSol (tensor R A u s) =
      tensor R A v (g.trSol s):= by
  rw [trSol,Geom.sendPath_tr]
  exact g.tr_map lisse_sol _ map_tensor s
end Site.FPath
namespace EtSite
open Site
variable [ConnectedSpace (PrimeSpectrum R)]
variable {x:(EtSite (Sp R)).pt}
theorem sp_preconnected (R:Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] :
    (EtSite (Sp R)).Preconnected:= by
  have:PreconnectedSpace (Sp R):= inferInstanceAs (PreconnectedSpace (PrimeSpectrum R))
  exact preconnected _
theorem path_nonempty (x y:(Sp R).GeomPt):Nonempty (EtPath x y) :=
  FPath.nonempty (sp_preconnected _) x y
theorem realize {I:Type*} [Finite I] (act:EtPath x x →* Equiv.Perm I)
    (hc:IsLocallyConstant act) :
    ∃ (A:Type) (_:CommRing A) (_:Algebra R A)
      (_:Algebra.Etale R A) (_:Module.Finite R A)
      (e:I ≃ Sol x.rv A),∀ g:EtPath x x,∀ i,g.trSol (e i) = e (act g i):= by
  obtain ⟨a,ha,h⟩:= FPath.realize (sp_preconnected _) act hc
  obtain ⟨A,_,_,_,_,e,he⟩:= ha.represent
  exact ⟨A,_,_,inferInstance,inferInstance,e x,fun g i => by rw [← h]; exact g.tr_map ha lisse_sol he i⟩
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem fixed (s:Sol x.rv A) (h:∀ g:EtPath x x,g.trSol s = s) :
    ∃ f:A →ₐ[R] R,(evalSelf x).comp f = s:= by
  obtain ⟨t,ht,e⟩:= FPath.global_of_fixed (sp_preconnected _) lisse_sol s h
  obtain ⟨f,hf⟩:= global_sol.mp ht
  exact ⟨f,(hf x).trans e⟩
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
theorem full (f:Sol x.rv B→ Sol x.rv A)
    (h:∀ g:EtPath x x,∀ s,g.trSol (f s) = f (g.trSol s)) :
    ∃ m:A →ₐ[R] B,∀ s,s.comp m = f s:= by
  obtain ⟨t,ht,rfl⟩:= FPath.exists_map (sp_preconnected _) lisse_sol lisse_sol f h
  obtain ⟨m,hm⟩:= of_map ht
  exact ⟨m,hm x⟩
theorem faithful (f g:A →ₐ[R] B) (h:∀ s:Sol x.rv B,s.comp f = s.comp g) :
    f = g:= by
  have:= FPath.map_unique (sp_preconnected _) lisse_sol lisse_sol
    (map_sol_comp f) (map_sol_comp g) (funext h)
  exact hom_ext _ _ (congr_fun₂ this)
theorem full_iso (e:Sol x.rv B ≃ Sol x.rv A)
    (h:∀ g:EtPath x x,∀ s,g.trSol (e s) = e (g.trSol s)) :
    ∃ m:A ≃ₐ[R] B,∀ s,s.comp m.toAlgHom = e s:= by
  obtain ⟨f,hf⟩:= full e h
  obtain ⟨g,hg⟩:= full e.symm fun k s =>
    e.injective (by rw [← h,e.apply_symm_apply,e.apply_symm_apply])
  have fg:f.comp g = .id ..:= faithful (x:= x) _ _ fun s =>
    show (s.comp f).comp g = s from by rw [hg,hf,e.symm_apply_apply]
  have gf:g.comp f = .id ..:= faithful (x:= x) _ _ fun s =>
    show (s.comp g).comp f = s from by rw [hf,hg,e.apply_symm_apply]
  exact ⟨.ofAlgHom f g fg gf,hf⟩
theorem mem_closure (H:Subgroup (EtPath x x)) (k:EtPath x x)
    (h:∀ (A:Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s:Sol x.rv A),(∀ g ∈ H,g.trSol s = s)→ k.trSol s = s) :
    k ∈ closure (H:Set (EtPath x x)):= by
  apply FPath.mem_closure_of_fixed (sp_preconnected _)
  intro M a ha v hv
  obtain ⟨A,_,_,_,_,e,he⟩:= ha.represent
  have eq (g:EtPath x x):g.trSol (e x v) = e x (g.tr ha v) :=
    g.tr_map ha lisse_sol he v
  apply (e x).injective
  rw [← eq]
  exact h _ _ fun g hg => by rw [eq,hv g hg]
theorem dense (H:Subgroup (EtPath x x))
    (h:∀ (A:Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s:Sol x.rv A),(∀ g ∈ H,g.trSol s = s) →
        ∃ f:A →ₐ[R] R,(evalSelf x).comp f = s) :
    Dense (H:Set (EtPath x x)):= fun k => mem_closure H k fun A _ _ _ _ s hs => by
  obtain ⟨f,rfl⟩:= h A s hs
  rw [k.trSol_comp,k.trSol_evalSelf]
variable [ConnectedSpace (PrimeSpectrum S)]
theorem pull_fixed {σ:R →+* S} (y:(Sp S).GeomPt)
    (s:Sol (spMap σ y).rv A)
    (h:∀ g:EtPath y y,((spMap σ).sendPath g).trSol s = s) :
    ∃ t,ev y t = s:= by
  simp only [FPath.trSol,Geom.sendPath_tr] at h
  obtain ⟨r,hr,rfl⟩:= FPath.global_of_fixed (sp_preconnected _) (lisse_sol.pull _) s h
  obtain ⟨t,ht⟩:= of_global hr
  exact ⟨t,ht y⟩
variable [Algebra R S]
theorem send_surjective (R:Type) [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [Algebra R S]
    [IsIntegrallyClosedIn R S] (y:(Sp S).GeomPt) :
    Function.Surjective ((spMap (algebraMap R S)).sendLoop y):= by
  intro k
  let H:= (spMap (algebraMap R S)).sendLoop y
  change k ∈ Set.range H
  apply (isCompact_range ((spMap (algebraMap R S)).continuous_sendLoop y)).isClosed.closure_subset
  refine dense ((spMap (algebraMap R S)).sendLoop y).range ?_ k
  intro A _ _ _ _ s h
  obtain ⟨t,rfl⟩:= pull_fixed (σ:= algebraMap R S) y s fun g => h _ ⟨g,rfl⟩
  let:= t.toRingHom.toAlgebra
  have:IsScalarTower R A S:= .of_algebraMap_eq fun r => (t.commutes r).symm
  refine ⟨IsIntegralClosure.lift R R S,Sol.ext fun a => ?_⟩
  change (y.push (Sp.map (algebraMap R S))).rv (IsIntegralClosure.lift R R S a) = y.rv (t a)
  rw [rv_push,RingHom.comp_apply,IsIntegralClosure.algebraMap_lift]
  rfl
private theorem factor {G H I:Type*} [Group G] [Group H] [Group I]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (f:G →* H) (hc:Continuous f) (hs:Function.Surjective f)
    (g:G →* I) (hg:IsLocallyConstant g) (hk:f.ker ≤ g.ker) :
    ∃ h:H →* I,IsLocallyConstant h ∧ ∀ x,h (f x) = g x:= by
  let h:= f.liftOfSurjective hs ⟨g,hk⟩
  have hf:h.comp f = g:= MonoidHom.liftOfRightInverse_comp ..
  refine ⟨h,fun s => (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.mp ?_,
    DFunLike.congr_fun hf⟩
  change IsOpen ((h.comp f) ⁻¹' s)
  rw [hf]
  exact hg s
theorem descend [IsIntegrallyClosedIn R S] (y:(EtSite (Sp S)).pt)
    (C:Type) [CommRing C] [Algebra S C] [Algebra.Etale S C] [Module.Finite S C]
    (h:∀ g:EtPath y y,
      (spMap (algebraMap R S)).sendPath g = 1→ g.trSol (A:= C) = .refl _) :
    ∃ (B:Type) (_:CommRing B) (_:Algebra R B)
      (_:Algebra.Etale R B) (_:Module.Finite R B),
      Nonempty (S ⊗[R] B ≃ₐ[S] C):= by
  have l:(sol S C).Lisse:= lisse_sol
  have:= l.finite y
  obtain ⟨act,hc,ha⟩:= factor _ (Geom.continuous_sendLoop ..)
    (send_surjective R y) _ (FPath.locallyConstant_action l y) (fun g hg => h g hg)
  obtain ⟨B,_,_,_,_,e,he⟩:= realize act hc
  let e':= e.trans (tensor R B y).symm
  have eq (g:EtPath y y) (s):g.trSol (e' s) = e' (g.trSol s):= by
    apply (tensor R B y).injective
    rw [← g.trSol_tensor]
    simp only [e',Equiv.trans_apply,Equiv.apply_symm_apply,he]
    rw [show (spMap _).sendPath g = (spMap _).sendLoop y g from rfl,ha]
    rfl
  obtain ⟨m,_⟩:= full_iso e' eq
  exact ⟨B,_,_,inferInstance,inferInstance,⟨m⟩⟩
end EtSite
namespace EtSite
open scoped Classical
open Site
variable [ConnectedSpace (PrimeSpectrum R)] {x:(EtSite (Sp R)).pt}
variable [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
theorem invariant_idem (P:Sol x.rv A→ Prop)
    (h:∀ (g:EtPath x x) s,P (g.trSol s) ↔ P s) :
    ∃ a:A,IsIdempotentElem a ∧
      ∀ y (g:EtPath x y) s,g.trSol s a = if P s then 1 else 0:= by
  obtain ⟨f,hf,eq⟩:= FPath.exists_map (sp_preconnected _) lisse_sol
    (Sheets.lisse_const _ Prop) P (fun g s => by rw [FPath.tr_const]; exact propext (h g s).symm)
  rw [map_sol_iff] at hf
  have hu:(Sheets.const (EtSite (Sp R)) Prop).AffGood (fun x (_:Sol x.rv A) => True) :=
    Sheets.global_const _ _ _
  obtain ⟨a,idem,ea⟩:= hf.equalizer hu (Sheets.isLocal_const _ _)
  refine ⟨a,idem,fun y g s => ?_⟩
  have e:= g.tr_map lisse_sol (Sheets.lisse_const _ Prop) (map_sol_iff.mpr hf) s
  rw [FPath.tr_const,eq,Equiv.refl_apply] at e
  rw [ea,FPath.trSol,← e]
  simp
variable [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
open Algebra.TensorProduct (includeLeft includeRight)
theorem transfer_idem {I:Type*} [Fintype I] (b:Module.Basis I R A)
    (P:Sol x.rv A→ Sol x.rv B→ Prop)
    (h:∀ (g:EtPath x x) s t,P (g.trSol s) (g.trSol t) ↔ P s t) :
    ∃ c:I→ B,IsIdempotentElem (∑ i,c i ⊗ₜ[R] b i) ∧
      ∀ y (g:EtPath x y) s t,
        ∑ i,g.trSol t (c i) * g.trSol s (b i) = if P s t then 1 else 0:= by
  have:Algebra.Etale R (B ⊗[R] A):= .comp _ B _
  have:Module.Finite R (B ⊗[R] A):= .trans B _
  obtain ⟨J,hJ,e⟩:= invariant_idem (fun z:Sol x.rv (B ⊗[R] A) =>
    P (z.comp includeRight) (z.comp includeLeft)) (fun g z => by
      rw [← g.trSol_comp,← g.trSol_comp]; exact h ..)
  let c:= fun i => (b.baseChange B).repr J i
  have Jc:∑ i,c i ⊗ₜ[R] b i = J:= by
    simpa [c,smul_tmul'] using (b.baseChange B).sum_repr J
  refine ⟨c,by rw [Jc]; exact hJ,fun y g s t => ?_⟩
  obtain ⟨z,rfl,rfl⟩:= Sol.exists_tensor_pair t s
  rw [← e y g z,g.trSol_comp,g.trSol_comp,← Jc]
  simp [← map_mul]
end EtSite
public structure EtRoot (R:Type) [CommRing R] where
  n:ℕ
  ne:n ≠ 0
  t:R
  t_unit:IsUnit t
  n_unit:IsUnit (n:R)
theorem _root_.OAT.EtRoot.ext {R:Type} {inst:CommRing.{0} R} {x y:OAT.EtRoot R}:Eq.{1} x.n y.n→ Eq.{1} x.t y.t→ Eq.{1} x y:= by cases x; cases y; intros; simp_all
theorem _root_.OAT.EtRoot.ext_iff {R:Type} {inst:CommRing.{0} R} {x y:OAT.EtRoot R}:Eq.{1} x y ↔ Eq.{1} x.n y.n ∧ Eq.{1} x.t y.t:= by cases x; cases y; simp
namespace EtRoot
open Polynomial EtSite
theorem etale_adjoinRoot (f:R[X]) (hf:f.Monic) (h:f.Separable) :
    Algebra.Etale R (AdjoinRoot f):= by
  obtain ⟨a,b,e⟩:= h
  let P:StandardEtalePair R:= ⟨f,hf,1,b,a,0,by rw [pow_zero,mul_comm,mul_comm f,
    add_comm,e]⟩
  have:IsLocalization.Away (1:AdjoinRoot P.f)
      (Localization.Away (AdjoinRoot.mk P.f P.g)):= by
    rw [show P.g = 1 from rfl,map_one]
    infer_instance
  exact .of_equiv <| P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atOne _ _).restrictScalars R).symm
variable (P:EtRoot R)
public def poly:R[X]:= X ^ P.n - C P.t
theorem monic:P.poly.Monic:= monic_X_pow_sub_C _ P.ne
theorem separable:P.poly.Separable:= separable_X_pow_sub_C_unit P.t_unit.unit P.n_unit
public abbrev Alg:= AdjoinRoot P.poly
public instance:Algebra.Etale R P.Alg:= etale_adjoinRoot _ P.monic P.separable
public instance:Module.Finite R P.Alg:= Module.Finite.of_basis (AdjoinRoot.powerBasis' P.monic).basis
public def root:P.Alg:= AdjoinRoot.root P.poly
theorem root_pow:P.root ^ P.n = algebraMap R P.Alg P.t:= by
  have h:eval₂ (algebraMap R P.Alg) P.root (X ^ P.n - C P.t) = 0:= AdjoinRoot.eval₂_root P.poly
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at h
  exact sub_eq_zero.mp h
public def lift (σ:R →+* S) (a:S) (h:a ^ P.n = σ P.t):Sol σ P.Alg :=
  ⟨AdjoinRoot.lift σ a (by simp [poly,h]),fun _ => AdjoinRoot.lift_of ..⟩
@[simp] theorem lift_root (σ:R →+* S) (a:S) (h):P.lift σ a h P.root = a :=
  AdjoinRoot.lift_root (h:= by simp [poly,h]) ..
public def equiv (σ:R →+* S):Sol σ P.Alg ≃ {z:S // z ^ P.n = σ P.t} where
  toFun s:= ⟨s P.root,by rw [← map_pow,root_pow,Sol.commutes]⟩
  invFun z:= P.lift σ z z.property
  left_inv s:= by
    let u:= P.lift σ (s P.root) (by rw [← map_pow,root_pow,Sol.commutes])
    have:u.toRingHom = s.toRingHom :=
      AdjoinRoot.ringHom_ext (RingHom.ext fun r => (u.commutes r).trans (s.commutes r).symm)
        (P.lift_root ..)
    have:= DFunLike.congr_fun this
    exact Sol.ext this
  right_inv z:= Subtype.ext (P.lift_root ..)
public abbrev Roots (x:(EtSite (Sp R)).pt):= {z:x.Ω // z ^ P.n = x.rv P.t}
public def base (σ:R →+* S):EtRoot S :=
  ⟨P.n,P.ne,σ P.t,P.t_unit.map σ,by rw [← map_natCast σ]; exact P.n_unit.map σ⟩
variable [ConnectedSpace (PrimeSpectrum R)] {x y z:(EtSite (Sp R)).pt}
public def tr (g:EtPath x y):P.Roots x ≃ P.Roots y :=
  (P.equiv _).symm.trans (g.trSol.trans (P.equiv _))
@[simp] theorem tr_refl:P.tr (.refl x) = .refl _:= by ext; simp [tr]
@[simp] theorem tr_trans (g:EtPath x y) (k:EtPath y z) :
    P.tr (g.trans k) = (P.tr g).trans (P.tr k):= by ext; simp [tr]
theorem locallyConstant_tr:IsLocallyConstant (P.tr (x:= x) (y:= y)) :=
  Site.FPath.locallyConstant_trSol.comp (fun e => (P.equiv _).symm.trans (e.trans (P.equiv _)))
public def Moves (g:EtPath x y) (u:x.Ω) (v:y.Ω):Prop :=
  ∃ s:Sol x.rv P.Alg,u = s P.root ∧ v = g.trSol s P.root
theorem moves_tr (g:EtPath x y) (u:P.Roots x) :
    P.Moves g u (P.tr g u) :=
  ⟨(P.equiv _).symm u,(P.lift_root _ _ u.2).symm,rfl⟩
variable {P} {g:EtPath x y} {u:x.Ω} {v:y.Ω}
theorem Moves.unique (h:P.Moves g u v) {v'} (h':P.Moves g u v'):v = v':= by
  obtain ⟨s,rfl,rfl⟩:= h
  obtain ⟨s',e,rfl⟩:= h'
  obtain rfl:s = s':= (P.equiv _).injective (Subtype.ext e)
  rfl
theorem Moves.eq_tr (h:P.Moves g u v) {t:P.Roots x} (ht:t.val = u) :
    v = (P.tr g t).val :=
  h.unique (ht ▸ P.moves_tr g t)
theorem moves_of_sol (P:EtRoot R) (g:EtPath x y)
    [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s:Sol x.rv A) (a:A) (h:a ^ P.n = algebraMap R A P.t) :
    P.Moves g (s a) (g.trSol s a):= by
  let f:= Sol.equivAlgHom (P.lift _ a h)
  have e:f P.root = a:= P.lift_root _ _ h
  exact ⟨s.comp f,by rw [Sol.comp_apply,e],by rw [g.trSol_comp,Sol.comp_apply,e]⟩
theorem Moves.pow (h:P.Moves g u v) (Q:EtRoot R) (k:ℕ)
    (hn:P.n = Q.n * k) (ht:P.t = Q.t) :
    Q.Moves g (u^k) (v^k):= by
  obtain ⟨s,rfl,rfl⟩:= h
  rw [← map_pow,← map_pow]
  exact Q.moves_of_sol g s _ (by rw [← pow_mul',← hn,root_pow,ht])
theorem Moves.mul {Q:EtRoot R} (h:P.Moves g u v) {u' v'} (h':Q.Moves g u' v')
    (L:EtRoot R) (hn:P.n = L.n) (hn':Q.n = L.n) (ht:P.t * Q.t = L.t) :
    L.Moves g (u * u') (v * v'):= by
  have:Algebra.Etale R (P.Alg ⊗[R] Q.Alg):= .comp _ P.Alg _
  have:Module.Finite R (P.Alg ⊗[R] Q.Alg):= .trans P.Alg _
  obtain ⟨s,rfl,rfl⟩:= h
  obtain ⟨t,rfl,rfl⟩:= h'
  obtain ⟨z,rfl,rfl⟩:= Sol.exists_tensor_pair s t
  rw [g.trSol_comp,g.trSol_comp,Sol.comp_apply,Sol.comp_apply,Sol.comp_apply,
    Sol.comp_apply,← map_mul,← map_mul]
  exact L.moves_of_sol g z _ (by
    rw [mul_pow,← map_pow,← map_pow,← hn,P.root_pow,hn,← hn',Q.root_pow,
      AlgHom.commutes,AlgHom.commutes,← map_mul,ht])
theorem Moves.eq_refl {u v:x.Ω} (h:P.Moves (.refl x) u v):u = v:= by
  obtain ⟨s,rfl,rfl⟩:= h
  simp
variable (P) {x' y':(EtSite (Sp S)).pt}
theorem moves_ev (σ:R →+* S) (g:EtPath x' y') (a:S) (h:a ^ P.n = σ P.t) :
    P.Moves ((spMap σ).sendPath g) (x'.rv a) (y'.rv a) :=
  ⟨ev x' (P.lift _ a h),by rw [ev_apply,lift_root],by rw [g.trSol_ev,ev_apply,lift_root]⟩
theorem moves_base [ConnectedSpace (PrimeSpectrum S)] (σ:R →+* S) (g:EtPath x' y')
    {u v} (h:(P.base σ).Moves g u v) :
    P.Moves ((spMap σ).sendPath g) u v:= by
  let Q:= P.base σ
  let f:= P.lift ((algebraMap S Q.Alg).comp σ) Q.root Q.root_pow
  have e:f P.root = Q.root:= P.lift_root _ _ Q.root_pow
  obtain ⟨s,rfl,rfl⟩:= h
  exact ⟨res f _ s,by rw [res_apply,e],by rw [g.trSol_res,res_apply,e]⟩
end EtRoot
end OAT
end
end
end

-- Curves.Integrals.Frame
section
section
noncomputable section
namespace OAT.Curves
open KaehlerDifferential Groups Matrix Drive
public structure PathFrame (K:IntermediateField ℚ ℂ) (A:Type)
    [CommRing A] [Algebra K A] (α:Type) where
  x:Sol (RingHom.id K) A
  y:Sol (RingHom.id K) A
  b:PathBasis (Sol (algebraMap K ℂ) A) α
  ω:α→ Ω[A⁄K]
  basis:IsFormBasis ω
variable {K L:IntermediateField ℚ ℂ} {S T:Set Nat.Primes}
  {A:Type} [CommRing A] [Algebra K A] {α:Type}
namespace PathFrame
variable (F:PathFrame K A α)
public abbrev xc:Sol (algebraMap K ℂ) A:= F.x.extend (algebraMap K ℂ)
public abbrev yc:Sol (algebraMap K ℂ) A:= F.y.extend (algebraMap K ℂ)
variable [Finite α] [DecidableEq α]
public def vertex (j:ℕ):Vertex K (Word α j) where
  P:= F.b.compGL F.ω j F.xc F.yc
  gal:= F.b.gal j F.x F.y
public abbrev sys (j:ℕ) (S:Set Nat.Primes):RSys qbar (↥S × ↥(GK K)) (Word α j) :=
  (F.vertex j).sys S
theorem vertex_P (j:ℕ) :
    (F.vertex j).P = F.b.compGL F.ω j F.xc F.yc:= rfl
theorem vertex_gal (j:ℕ) :
    (F.vertex j).gal = F.b.gal j F.x F.y:= rfl
end PathFrame
public inductive PathLetter (K:IntermediateField ℚ ℂ) (S:Set Nat.Primes) :
    RSys.Pred qbar (↥S × ↥(GK K)) where
  | sys {A:Type} [CommRing A] [Algebra K A] [SmoothCurve K A] {α:Type}
      [Finite α] [DecidableEq α] (F:PathFrame K A α) (j:ℕ) :
      PathLetter K S (F.sys j S)
public abbrev PathGenerated:RSys.Pred qbar (↥S × ↥(GK K)) :=
  RSys.Pred.Generate (PathLetter K S)
theorem PathFrame.pathGenerated [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F:PathFrame K A α) (j:ℕ) (S:Set Nat.Primes) :
    PathGenerated (F.sys j S) :=
  .of (.sys F j)
theorem tensorClosed_pathGenerated (K:IntermediateField ℚ ℂ) (S:Set Nat.Primes) :
    RSys.Pred.TensorClosed (PathGenerated (K:= K) (S:= S)) :=
  RSys.Pred.tensorClosed_generate _
variable {ι:Type} [DecidableEq ι] [Fintype ι]
public abbrev sysRestrict (h:K ≤ L) (t:T ⊆ S)
    (X:RSys qbar (↥S × ↥(GK K)) ι):RSys qbar (↥T × ↥(GK L)) ι :=
  X.restrict qbar (Prod.map (Set.inclusion t) (Subgroup.inclusion (GK_antitone h)))
public abbrev sysBase (h:K ≤ L)
    (X:RSys qbar (↥S × ↥(GK K)) ι):RSys qbar (↥S × ↥(GK L)) ι :=
  sysRestrict h (Set.Subset.refl _) X
public def PotentialPathGenerated:RSys.Pred qbar (↥S × ↥(GK K)) :=
  fun _ _ _ X => ∃ (L:IntermediateField ℚ ℂ),NumberField L ∧
    ∃ h:K ≤ L,PathGenerated (sysBase h X)
theorem PathGenerated.potential [NumberField K]
    {X:RSys qbar (↥S × ↥(GK K)) ι} (h:PathGenerated X):PotentialPathGenerated X :=
  ⟨K,inferInstance,le_rfl,h⟩
public class CoverReady (Q:Prop):Prop where
  ready {K:IntermediateField ℚ ℂ} [NumberField K] (hK:Dense (K:Set ℂ))
    {L:Line K} (A:Cover L) {α:Type} [Finite α] [DecidableEq α]
    (F:PathFrame K A α) (j:ℕ):(F.vertex j).Ready Q
public abbrev CoverReadyQual:= CoverReady False
public abbrev CoverReadyQuant:= CoverReady True
end OAT.Curves
end
end
end

-- Groups.RSys.Rect
section
noncomputable section
namespace OAT.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
variable {l m n p:Type*} {R:Type*} [CommRing R]
section
variable [Fintype m]
lemma mat_cancel_left {A:Matrix l m R} (hA:Injective A.mulVec) {B C:Matrix m n R}
    (h:A * B = A * C):B = C:= by
  have hc (j:n):B.col j = C.col j:= hA (congrArg (fun M => col M j) h)
  exact Matrix.ext fun _ j => congrFun (hc j) _
lemma mbij_one [DecidableEq m]:Bijective (1:Matrix m m R).mulVec :=
  (glLinear (1:GL m R)).bijective
lemma minj_one [DecidableEq m]:Injective (1:Matrix m m R).mulVec:= mbij_one.1
lemma msurj_one [DecidableEq m]:Surjective (1:Matrix m m R).mulVec:= mbij_one.2
lemma mbij_gl [DecidableEq m] (a:GL m R):Bijective a.val.mulVec :=
  (glLinear a).bijective
lemma minj_gl [DecidableEq m] (a:GL m R):Injective a.val.mulVec:= (mbij_gl a).1
lemma msurj_gl [DecidableEq m] (a:GL m R):Surjective a.val.mulVec:= (mbij_gl a).2
variable [Fintype n]
lemma mat_cancel_right {B:Matrix m n R} (hB:Surjective B.mulVec) {A C:Matrix l m R}
    (h:A * B = C * B):A = C:= by
  apply mulVec_injective
  funext y
  obtain ⟨x,rfl⟩:= hB y
  rw [mulVec_mulVec,mulVec_mulVec,h]
variable {A:Matrix l m R} {B:Matrix m n R}
lemma mat_mul_mulVec (A:Matrix l m R) (B:Matrix m n R) :
    (A * B).mulVec = A.mulVec ∘ B.mulVec :=
  funext fun _ => (mulVec_mulVec ..).symm
lemma minj_mul (hA:Injective A.mulVec) (hB:Injective B.mulVec) :
    Injective (A * B).mulVec:= by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma msurj_mul (hA:Surjective A.mulVec) (hB:Surjective B.mulVec) :
    Surjective (A * B).mulVec:= by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma mbij_mul (hA:Bijective A.mulVec) (hB:Bijective B.mulVec) :
    Bijective (A * B).mulVec:= by
  rw [mat_mul_mulVec]
  exact hA.comp hB
lemma minj_of_mul (h:Injective (A * B).mulVec):Injective B.mulVec:= by
  rw [mat_mul_mulVec] at h
  exact h.of_comp
lemma msurj_of_mul (h:Surjective (A * B).mulVec):Surjective A.mulVec:= by
  rw [mat_mul_mulVec] at h
  exact h.of_comp
lemma minj_of_leftInverse [DecidableEq n] {C:Matrix n m R}
    (h:C * B = 1):Injective B.mulVec :=
  minj_of_mul (A:= C) (by rw [h]; exact minj_one)
lemma msurj_of_rightInverse [DecidableEq m] {C:Matrix n m R}
    (h:B * C = 1):Surjective B.mulVec :=
  msurj_of_mul (B:= C) (by rw [h]; exact msurj_one)
lemma exists_mat_inverse [DecidableEq m] [DecidableEq n] (h:Bijective B.mulVec) :
    ∃ C:Matrix n m R,C * B = 1 ∧ B * C = 1:= by
  obtain ⟨C,hC⟩:= mulVec_surjective_iff_exists_right_inverse.mp h.2
  refine ⟨C,mat_cancel_left h.1 ?_,hC⟩
  rw [← Matrix.mul_assoc,hC,Matrix.one_mul,Matrix.mul_one]
end
section
variable [Fintype m] [Fintype n]
variable {A:Matrix l m R} {B:Matrix m n R}
lemma minj_mul_iff_left (h:Bijective B.mulVec) :
    Injective (A * B).mulVec ↔ Injective A.mulVec:= by
  rw [mat_mul_mulVec]
  exact Function.Injective.of_comp_iff' _ h
lemma minj_mul_iff_right (h:Injective A.mulVec) :
    Injective (A * B).mulVec ↔ Injective B.mulVec:= by
  rw [mat_mul_mulVec]
  exact Function.Injective.of_comp_iff h _
lemma msurj_mul_iff_left (h:Surjective B.mulVec) :
    Surjective (A * B).mulVec ↔ Surjective A.mulVec:= by
  rw [mat_mul_mulVec]
  exact Function.Surjective.of_comp_iff _ h
lemma msurj_mul_iff_right (h:Bijective A.mulVec) :
    Surjective (A * B).mulVec ↔ Surjective B.mulVec:= by
  rw [mat_mul_mulVec]
  exact Function.Surjective.of_comp_iff' h _
lemma mbij_mul_iff_left (h:Bijective B.mulVec) :
    Bijective (A * B).mulVec ↔ Bijective A.mulVec:= by
  rw [mat_mul_mulVec]
  exact Function.Bijective.of_comp_iff _ h
lemma mbij_mul_iff_right (h:Bijective A.mulVec) :
    Bijective (A * B).mulVec ↔ Bijective B.mulVec:= by
  rw [mat_mul_mulVec]
  exact Function.Bijective.of_comp_iff' h _
end
section
variable [Fintype m] [DecidableEq m]
lemma gl_inv_mul_cancel_left (g:GL m R) (A:Matrix m n R) :
    (g⁻¹).val * (g.val * A) = A:= by
  rw [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
lemma gl_mul_inv_cancel_left (g:GL m R) (A:Matrix m n R) :
    g.val * ((g⁻¹).val * A) = A :=
  gl_inv_mul_cancel_left (g⁻¹) A
lemma gl_mul_inv_cancel_right (A:Matrix n m R) (g:GL m R) :
    A * g.val * (g⁻¹).val = A:= by
  rw [Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
lemma gl_inv_mul_cancel_right (A:Matrix n m R) (g:GL m R) :
    A * (g⁻¹).val * g.val = A :=
  gl_mul_inv_cancel_right A (g⁻¹)
lemma gl_inv_mul_eq {g:GL m R} {A B:Matrix m n R} :
    (g⁻¹).val * A = B ↔ A = g.val * B :=
  ⟨by rintro rfl; rw [gl_mul_inv_cancel_left],by rintro rfl; rw [gl_inv_mul_cancel_left]⟩
lemma gl_mul_inv_eq {g:GL m R} {A B:Matrix n m R} :
    A * (g⁻¹).val = B ↔ A = B * g.val :=
  ⟨by rintro rfl; rw [gl_inv_mul_cancel_right],by rintro rfl; rw [gl_mul_inv_cancel_right]⟩
lemma eq_gl_inv_mul {g:GL m R} {A B:Matrix m n R} :
    A = (g⁻¹).val * B ↔ g.val * A = B :=
  eq_comm.trans (gl_inv_mul_eq.trans eq_comm)
lemma eq_gl_mul_inv {g:GL m R} {A B:Matrix n m R} :
    A = B * (g⁻¹).val ↔ A * g.val = B :=
  eq_comm.trans (gl_mul_inv_eq.trans eq_comm)
lemma gl_inv_mulVec_cancel (g:GL m R) (v:m→ R):(g⁻¹).val *ᵥ g.val *ᵥ v = v:= by
  rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
lemma gl_mulVec_inv_cancel (g:GL m R) (v:m→ R):g.val *ᵥ (g⁻¹).val *ᵥ v = v :=
  gl_inv_mulVec_cancel (g⁻¹) v
end
section
variable {x x' x'' y y' y'' z z':Type*} [Fintype x'] [Fintype y]
variable {f:Matrix y x R} {f':Matrix y' x' R}
variable {A:Matrix x' x R} {B:Matrix y' y R}
lemma msq_mulVec [Fintype x] (h:f' * A = B * f) (v:x→ R) :
    f' *ᵥ A *ᵥ v = B *ᵥ f *ᵥ v:= by rw [mulVec_mulVec,mulVec_mulVec,h]
lemma msq_comp [Fintype y'] [Fintype z]
    {g:Matrix z y R} {g':Matrix z' y' R} {C:Matrix z' z R}
    (hg:g' * B = C * g) (hf:f' * A = B * f) :
    g' * f' * A = C * (g * f):= by
  rw [Matrix.mul_assoc,hf,← Matrix.mul_assoc,hg,Matrix.mul_assoc]
lemma msq_mul [Fintype x''] [Fintype y']
    {f'':Matrix y'' x'' R} {A':Matrix x'' x' R} {B':Matrix y'' y' R}
    (h':f'' * A' = B' * f') (h:f' * A = B * f) :
    f'' * (A' * A) = B' * B * f :=
  (msq_comp h'.symm h.symm).symm
lemma msq_cancel_left [Fintype y'] [Fintype z]
    {g:Matrix z y R} {g':Matrix z' y' R} {C:Matrix z' z R}
    (hg:g' * B = C * g) (hi:Injective g'.mulVec) (h:g' * f' * A = C * (g * f)) :
    f' * A = B * f:= by
  apply mat_cancel_left hi
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,hg,Matrix.mul_assoc]
lemma msq_cancel_right [Fintype x] [Fintype y'] [Fintype z]
    {g:Matrix z y R} {g':Matrix z' y' R} {C:Matrix z' z R}
    (hf:f' * A = B * f) (hs:Surjective f.mulVec) (h:g' * f' * A = C * (g * f)) :
    g' * B = C * g:= by
  apply mat_cancel_right hs
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← hf,← Matrix.mul_assoc,h]
lemma msq_map {S:Type*} [CommRing S] (φ:R →+* S) (h:f' * A = B * f) :
    f'.map φ * A.map φ = B.map φ * f.map φ:= by
  rw [← Matrix.map_mul,← Matrix.map_mul,h]
lemma msq_id [Fintype x] [DecidableEq x] [DecidableEq x'] (A:Matrix x' x R) :
    (1:Matrix x' x' R) * A = A * (1:Matrix x x R):= by
  rw [Matrix.one_mul,Matrix.mul_one]
lemma msq_zero (A:Matrix x' x R) (B:Matrix y' y R) :
    (0:Matrix y' x' R) * A = B * (0:Matrix y x R):= by
  rw [Matrix.zero_mul,Matrix.mul_zero]
lemma msq_fromRows [Fintype z] {g:Matrix z x R} {g':Matrix z' x' R} {C:Matrix z' z R}
    (hf:f' * A = B * f) (hg:g' * A = C * g) :
    fromRows f' g' * A = fromBlocks B 0 0 C * fromRows f g:= by
  rw [fromRows_mul,fromBlocks_mul_fromRows,Matrix.zero_mul,Matrix.zero_mul,add_zero,
    zero_add,hf,hg]
lemma msq_fromCols [Fintype z'] {g:Matrix y z R} {g':Matrix y' z' R} {C:Matrix z' z R}
    (hf:f' * A = B * f) (hg:g' * C = B * g) :
    fromCols f' g' * fromBlocks A 0 0 C = B * fromCols f g:= by
  rw [mul_fromCols,fromCols_mul_fromBlocks,Matrix.mul_zero,Matrix.mul_zero,add_zero,
    zero_add,hf,hg]
variable {w w':Type*} [Fintype z'] [Fintype w]
variable {g:Matrix w z R} {g':Matrix w' z' R}
variable {C:Matrix z' z R} {D:Matrix w' w R}
lemma msq_sum (hf:f' * A = B * f) (hg:g' * C = D * g) :
    fromBlocks f' 0 0 g' * fromBlocks A 0 0 C = fromBlocks B 0 0 D * fromBlocks f 0 0 g:= by
  simp only [fromBlocks_multiply,hf,hg,Matrix.zero_mul,Matrix.mul_zero]
lemma msq_tens (hf:f' * A = B * f) (hg:g' * C = D * g) :
    (f' ⊗ₖ g') * (A ⊗ₖ C) = (B ⊗ₖ D) * (f ⊗ₖ g):= by
  rw [← mul_kronecker_mul,← mul_kronecker_mul,hf,hg]
end
section
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable {f f':Matrix m n R} {a:GL n R} {b:GL m R}
lemma msq_inv (h:f' * a.val = b.val * f) :
    f * (a⁻¹).val = (b⁻¹).val * f':= by
  rw [gl_mul_inv_eq,Matrix.mul_assoc,h,gl_inv_mul_cancel_left]
lemma msq_dual (h:f' * a.val = b.val * f) :
    f'ᵀ * (glDual b).val = (glDual a).val * fᵀ:= by
  rw [glDual_val,glDual_val,← transpose_mul,← transpose_mul,msq_inv h]
end
section
variable [Fintype n] (A:Matrix l m R) (B:Matrix m n R)
lemma mat_mem_ker {v:n→ R}:v ∈ B.mulVecLin.ker ↔ B *ᵥ v = 0:= .rfl
lemma mat_mem_range {v:m→ R}:v ∈ B.mulVecLin.range ↔ ∃ w,B *ᵥ w = v:= .rfl
lemma mat_range_eq_top:B.mulVecLin.range = ⊤ ↔ Surjective B.mulVec :=
  LinearMap.range_eq_top
lemma mat_ker_eq_bot:B.mulVecLin.ker = ⊥ ↔ Injective B.mulVec :=
  LinearMap.ker_eq_bot
lemma mat_range_le {S:Submodule R (m→ R)} :
    B.mulVecLin.range ≤ S ↔ ∀ j,B.col j ∈ S:= by
  rw [range_mulVecLin,Submodule.span_le,Set.range_subset_iff]
  rfl
lemma mat_col_mem_range (j:n):B.col j ∈ B.mulVecLin.range :=
  (mat_range_le B).mp le_rfl j
lemma mat_mulVecLin_injective:Injective (mulVecLin (m:= m) (n:= n) (R:= R)) :=
  fun _ _ h => mulVec_injective (congrArg DFunLike.coe h)
variable [Fintype m]
lemma mat_range_le_ker:B.mulVecLin.range ≤ A.mulVecLin.ker ↔ A * B = 0:= by
  rw [LinearMap.range_le_ker_iff,← mulVecLin_mul,← mulVecLin_zero,
    mat_mulVecLin_injective.eq_iff]
lemma mat_range_mul :
    (A * B).mulVecLin.range = B.mulVecLin.range.map A.mulVecLin:= by
  rw [mulVecLin_mul,LinearMap.range_comp]
lemma mat_ker_mul :
    (A * B).mulVecLin.ker = A.mulVecLin.ker.comap B.mulVecLin:= by
  rw [mulVecLin_mul,LinearMap.ker_comp]
lemma mat_range_mul_le:(A * B).mulVecLin.range ≤ A.mulVecLin.range:= by
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_le_range ..
lemma mat_le_ker_mul:B.mulVecLin.ker ≤ (A * B).mulVecLin.ker:= by
  rw [mulVecLin_mul]
  exact LinearMap.ker_le_ker_comp ..
variable {A B}
lemma mat_range_mul_of_surjective (h:Surjective B.mulVec) :
    (A * B).mulVecLin.range = A.mulVecLin.range:= by
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_of_range_eq_top _ ((mat_range_eq_top B).mpr h)
lemma mat_ker_mul_of_injective (h:Injective A.mulVec) :
    (A * B).mulVecLin.ker = B.mulVecLin.ker:= by
  rw [mulVecLin_mul]
  exact LinearMap.ker_comp_of_ker_eq_bot _ ((mat_ker_eq_bot A).mpr h)
variable {C:Matrix l n R}
lemma mat_range_lift (h:C.mulVecLin.range ≤ A.mulVecLin.range) :
    ∃ B:Matrix m n R,A * B = C:= by
  choose v hv using show ∀ j,∃ w,A *ᵥ w = C.col j from (mat_range_le C).mp h
  exact ⟨(of v)ᵀ,Matrix.ext fun i j => congrFun (hv j) i⟩
lemma mat_range_lift_eq [DecidableEq m] [Fintype l] {D:Matrix m l R}
    (hD:D * A = 1) (h:C.mulVecLin.range ≤ A.mulVecLin.range) :
    A * (D * C) = C:= by
  obtain ⟨B,rfl⟩:= mat_range_lift h
  rw [← Matrix.mul_assoc D,hD,Matrix.one_mul]
lemma mat_ker_desc_eq [DecidableEq m] {D:Matrix n m R}
    (hD:B * D = 1) (h:B.mulVecLin.ker ≤ C.mulVecLin.ker) :
    C * D * B = C:= by
  classical
  have hr:(D * B - (1:Matrix n n R)).mulVecLin.range ≤ B.mulVecLin.ker:= by
    rw [mat_range_le_ker,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
      hD,Matrix.one_mul,sub_self]
  have:= (mat_range_le_ker ..).mp (hr.trans h)
  rwa [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,sub_eq_zero] at this
lemma mat_ker_desc (hB:Surjective B.mulVec) (h:B.mulVecLin.ker ≤ C.mulVecLin.ker) :
    ∃ A:Matrix l m R,A * B = C:= by
  classical
  obtain ⟨D,hD⟩:= mulVec_surjective_iff_exists_right_inverse.mp hB
  exact ⟨_,mat_ker_desc_eq hD h⟩
end
section
variable [Fintype n] [DecidableEq n]
public def glSub (a:GL n R):Submodule R (n→ R) ≃o Submodule R (n→ R) :=
  Submodule.orderIsoMapComap (glLinear a)
variable (a b:GL n R) (S:Submodule R (n→ R))
lemma glSub_eq_map:glSub a S = S.map a.val.mulVecLin:= rfl
lemma mem_glSub {v:n→ R}:v ∈ glSub a S ↔ (a⁻¹).val *ᵥ v ∈ S :=
  Submodule.mem_map_equiv (e:= glLinear a) S
lemma glSub_eq_comap:glSub a S = S.comap (a⁻¹).val.mulVecLin :=
  Submodule.ext fun _ => mem_glSub ..
lemma glSub_inv:glSub (a⁻¹) = (glSub a).symm :=
  OrderIso.ext (funext (glSub_eq_comap (a⁻¹)))
lemma glSub_symm:(glSub a).symm = glSub (a⁻¹):= (glSub_inv a).symm
lemma gl_mem_glSub {v:n→ R}:a.val *ᵥ v ∈ glSub a S ↔ v ∈ S:= by
  rw [mem_glSub,gl_inv_mulVec_cancel]
lemma glSub_one:glSub 1 S = S:= by
  rw [glSub_eq_map,Units.val_one,mulVecLin_one,Submodule.map_id]
lemma glSub_mul:glSub (a * b) S = glSub a (glSub b S):= by
  rw [glSub_eq_map,glSub_eq_map,glSub_eq_map,Units.val_mul,mulVecLin_mul,Submodule.map_comp]
end
section
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {f f':Matrix m n R} {a:GL n R} {b:GL m R}
lemma msq_glSub_map (h:f' * a.val = b.val * f) (S:Submodule R (n→ R)) :
    glSub b (S.map f.mulVecLin) = (glSub a S).map f'.mulVecLin:= by
  rw [glSub_eq_map,glSub_eq_map,← Submodule.map_comp,← Submodule.map_comp,
    ← mulVecLin_mul,← mulVecLin_mul,h]
lemma msq_glSub_comap (h:f' * a.val = b.val * f) (S:Submodule R (m→ R)) :
    glSub a (S.comap f.mulVecLin) = (glSub b S).comap f'.mulVecLin:= by
  rw [glSub_eq_comap,glSub_eq_comap,← Submodule.comap_comp,← Submodule.comap_comp,
    ← mulVecLin_mul,← mulVecLin_mul,msq_inv h]
lemma msq_glSub_range (h:f' * a.val = b.val * f) :
    glSub b f.mulVecLin.range = f'.mulVecLin.range:= by
  rw [glSub_eq_map,← mat_range_mul,← h,mat_range_mul_of_surjective (msurj_gl a)]
lemma msq_glSub_ker (h:f' * a.val = b.val * f) :
    glSub a f.mulVecLin.ker = f'.mulVecLin.ker:= by
  rw [glSub_eq_comap,← mat_ker_mul,msq_inv h,mat_ker_mul_of_injective (minj_gl _)]
end
end OAT.Groups
end
end

-- Groups.RSys.GoursatDefs
section
noncomputable section
namespace OAT.Groups.RSys
variable {K:IntermediateField ℚ ℂ} {I:Type*}
variable {n:Type} [DecidableEq n] [Fintype n]
public def Principal (X:RSys K I n):Pred K I :=
  fun _ _ _ Y => Y.GeneratedBy X
public def Pred.SinglyGenerated (p:Pred K I):Prop :=
  ∃ (n:FI) (X:RSys K I n),p = X.Principal
theorem singlyGenerated_principal (X:RSys K I n):Pred.SinglyGenerated X.Principal :=
  ⟨.of n,X,rfl⟩
universe u
public class Goursat:Prop where
  criterion {K:IntermediateField ℚ ℂ} {I:Type u} {n m:Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      (X:RSys K I n) (Y:RSys K I m) (a b) :
    glSum (a,b) ∈ (X.sum Y).group ↔
      ∀ ⦃r:Type⦄ [DecidableEq r] [Fintype r] ⦃Z:RSys K I r⦄,
        Z.GeneratedBy X→ Z.GeneratedBy Y →
        ∃ c,glSum (a,c) ∈ (X.sum Z).group ∧ glSum (b,c) ∈ (Y.sum Z).group
  criterion_single {K:IntermediateField ℚ ℂ} {I:Type u} {n m r:Type}
      [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq r] [Fintype r]
      {X:RSys K I n} {Y:RSys K I m} {Z:RSys K I r} :
    X.Principal ⊓ Y.Principal = Z.Principal→ ∀ {a b},
      glSum (a,b) ∈ (X.sum Y).group ↔
        ∃ c,glSum (a,c) ∈ (X.sum Z).group ∧ glSum (b,c) ∈ (Y.sum Z).group
  singly_generated {K:IntermediateField ℚ ℂ} {I:Type u} {p q:Pred K I} :
    p.TensorClosed→ q.SinglyGenerated→ p ≤ q→ p.SinglyGenerated
end OAT.Groups.RSys
end
end

-- Groups.RSys.Period
section
noncomputable section
namespace OAT.Groups
open Matrix
section
variable (K:Type*) [CommRing K] {Ω:Type*} [CommRing Ω] [Algebra K Ω]
variable {m n:Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
public def matrixAlg (p:GL n Ω):Subalgebra K Ω :=
  Algebra.adjoin K (Set.range (fun i:n × n => p i.1 i.2) ∪
    Set.range (fun i:n × n => (p⁻¹) i.1 i.2))
variable {K} {p:GL n Ω} {A:Subalgebra K Ω}
theorem matrixAlg_le_iff :
    matrixAlg K p ≤ A ↔ (∀ i j,p i j ∈ A) ∧ (∀ i j,(p⁻¹) i j ∈ A):= by
  simp [matrixAlg,Algebra.adjoin_le_iff,Set.union_subset_iff,Set.range_subset_iff]
variable (K) (p)
theorem matrixAlg_mem (i j:n):p i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).1 _ _
theorem matrixAlg_inv_mem (i j:n):(p⁻¹) i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).2 _ _
@[simp]
theorem matrixAlg_inv:matrixAlg K p⁻¹ = matrixAlg K p:= by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff,matrixAlg_le_iff,inv_inv,and_comm]
@[simp]
theorem matrixAlg_one:matrixAlg K (1:GL n Ω) = ⊥:= by
  apply bot_unique
  rw [matrixAlg_le_iff,inv_one,and_self]
  intro i j
  change (1:Matrix n n Ω) i j ∈ _
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _
variable {K p}
public def overAlg (hp:matrixAlg K p ≤ A):GL n A where
  val:= of fun i j => ⟨p i j,hp (matrixAlg_mem K p i j)⟩
  inv:= of fun i j => ⟨(p⁻¹) i j,hp (matrixAlg_inv_mem K p i j)⟩
  val_inv:= by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m:= n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one,map_mul]
    exact p.mul_inv
  inv_val:= by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m:= n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one,map_mul]
    exact p.inv_mul
@[simp]
theorem map_overAlg (hp:matrixAlg K p ≤ A) :
    GeneralLinearGroup.map A.val.toRingHom (overAlg hp) = p :=
  Units.ext rfl
theorem matrixAlg_le_iff_mem_range :
    matrixAlg K p ≤ A ↔ p ∈ (GeneralLinearGroup.map A.val.toRingHom).range:= by
  refine ⟨fun h => ⟨_,map_overAlg h⟩,?_⟩
  rintro ⟨q,rfl⟩
  rw [matrixAlg_le_iff,← map_inv]
  exact ⟨fun i j => (q i j).2,fun i j => ((q⁻¹) i j).2⟩
theorem matrixAlg_mul_le {q:GL n Ω} (hp:matrixAlg K p ≤ A) (hq:matrixAlg K q ≤ A) :
    matrixAlg K (p * q) ≤ A:= by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
variable (K) (p)
@[simp]
theorem matrixAlg_glSum (q:GL m Ω) :
    matrixAlg K (glSum (p,q)) = matrixAlg K p ⊔ matrixAlg K q:= by
  apply eq_of_forall_ge_iff
  intro A
  rw [sup_le_iff]
  constructor
  · simp only [matrixAlg_le_iff]
    rintro ⟨h,k⟩
    exact ⟨⟨fun i j => h (.inl i) (.inl j),fun i j => k (.inl i) (.inl j)⟩,
      ⟨fun i j => h (.inr i) (.inr j),fun i j => k (.inr i) (.inr j)⟩⟩
  · simp only [matrixAlg_le_iff_mem_range]
    rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    exact ⟨_,map_glSum _ x y⟩
@[simp]
theorem matrixAlg_glDual:matrixAlg K (glDual p) = matrixAlg K p:= by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff,matrixAlg_le_iff]
  exact ⟨fun h => ⟨fun i j => h.2 j i,fun i j => h.1 j i⟩,
    fun h => ⟨fun i j => h.2 j i,fun i j => h.1 j i⟩⟩
variable {K p}
theorem matrixAlg_glTens_le {q:GL m Ω}
    (hp:matrixAlg K p ≤ A) (hq:matrixAlg K q ≤ A) :
    matrixAlg K (glTens (p,q)) ≤ A:= by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  obtain ⟨x,rfl⟩:= hp
  obtain ⟨y,rfl⟩:= hq
  exact ⟨_,map_glTens _ x y⟩
end
section
variable {K:Type*} [Field K] {Ω:Type*} [Field Ω] [Algebra K Ω]
variable {m n:Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
theorem matrixAlg_le_toSubalgebra {p:GL n Ω} {F:IntermediateField K Ω} :
    matrixAlg K p ≤ F.toSubalgebra ↔ matrixField K p ≤ F:= by
  rw [matrixAlg_le_iff_mem_range,matrixField_le_iff_mem_range]
  rfl
theorem matrixField_le_of_matrixAlg_le {p:GL n Ω} {q:GL m Ω}
    (h:matrixAlg K p ≤ matrixAlg K q):matrixField K p ≤ matrixField K q :=
  matrixAlg_le_toSubalgebra.mp (h.trans (matrixAlg_le_toSubalgebra.mpr le_rfl))
variable (K)
theorem adjoin_matrixAlg (p:GL n Ω) :
    IntermediateField.adjoin K (matrixAlg K p:Set Ω) = matrixField K p:= by
  apply eq_of_forall_ge_iff
  intro F
  rw [IntermediateField.adjoin_le_iff,← matrixAlg_le_toSubalgebra]
  rfl
@[simp]
theorem matrixField_glSum (p:GL n Ω) (q:GL m Ω) :
    matrixField K (glSum (p,q)) = matrixField K p ⊔ matrixField K q:= by
  apply eq_of_forall_ge_iff
  intro F
  rw [← matrixAlg_le_toSubalgebra,matrixAlg_glSum,sup_le_iff,sup_le_iff,
    matrixAlg_le_toSubalgebra,matrixAlg_le_toSubalgebra]
@[simp]
theorem matrixField_glDual (p:GL n Ω) :
    matrixField K (glDual p) = matrixField K p:= by
  rw [← adjoin_matrixAlg,matrixAlg_glDual,adjoin_matrixAlg]
end
namespace RSys
variable {K:IntermediateField ℚ ℂ} {I:Type*}
section morphism
variable {l m n:Type} {A:Subalgebra K ℂ}
private theorem entries_mul [Fintype m] {f:Matrix l m ℂ} {g:Matrix m n ℂ}
    (hf:∀ i j,f i j ∈ A) (hg:∀ i j,g i j ∈ A) :
    ∀ i j,(f * g) i j ∈ A:= by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (hf _ _) (hg _ _)
private theorem entries_mem {f:Matrix m n ℂ}
    (h:IsRationalPoint K f) (i j):f i j ∈ A:= by
  obtain ⟨z,hz⟩:= isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp h i j)
  rw [← hz]
  exact A.algebraMap_mem _
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {X:RSys K I n} {Y:RSys K I m} {f:Matrix m n ℂ}
private theorem cmp_fwd (X:RSys K I n) (Y:RSys K I m) (f:Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f:= by
  rw [dR,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
private theorem cmp_bwd (X:RSys K I n) (Y:RSys K I m) (f:Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f:= by
  rw [dR,← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
private theorem cmp_vec (X:RSys K I n) (Y:RSys K I m) (f:Matrix m n ℂ) :
    (X.dR Y f).mulVec = glLinear Y.P ∘ f.mulVec ∘ glLinear X.P⁻¹:= by
  funext v
  simp only [Function.comp_apply,glLinear_apply,mulVec_mulVec,dR,Matrix.mul_assoc]
theorem IsHom.matrixAlg_le_of_injective (h:X.IsHom Y f)
    (hi:Function.Injective f.mulVec):matrixAlg K X.P ≤ matrixAlg K Y.P:= by
  have hg:Function.Injective (X.dR Y f).mulVec:= by
    rw [cmp_vec]
    exact (glLinear _).injective.comp (hi.comp (glLinear _).injective)
  have hf:= h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩:= h.rat_dR.exists_leftInverse hg
    change ∀ i j,X.P.val i j ∈ _
    rw [← Matrix.one_mul X.P.val,← eu,Matrix.mul_assoc,cmp_fwd]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_mem _ _) (entries_mem hf))
  · obtain ⟨u,hu,eu⟩:= hf.exists_leftInverse hi
    change ∀ i j,(X.P⁻¹).val i j ∈ _
    rw [← Matrix.one_mul (X.P⁻¹).val,← eu,Matrix.mul_assoc,cmp_bwd X Y]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_inv_mem _ _) (entries_mem h.rat_dR))
theorem IsHom.matrixAlg_le_of_surjective (h:X.IsHom Y f)
    (hi:Function.Surjective f.mulVec):matrixAlg K Y.P ≤ matrixAlg K X.P:= by
  have hg:Function.Surjective (X.dR Y f).mulVec:= by
    rw [cmp_vec]
    exact (glLinear _).surjective.comp (hi.comp (glLinear _).surjective)
  have hf:= h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩:= hf.exists_rightInverse hi
    change ∀ i j,Y.P.val i j ∈ _
    rw [← Matrix.mul_one Y.P.val,← eu,← Matrix.mul_assoc,← cmp_fwd X]
    exact entries_mul (entries_mul (entries_mem h.rat_dR) (matrixAlg_mem _ _)) (entries_mem hu)
  · obtain ⟨u,hu,eu⟩:= h.rat_dR.exists_rightInverse hg
    change ∀ i j,(Y.P⁻¹).val i j ∈ _
    rw [← Matrix.mul_one (Y.P⁻¹).val,← eu,← Matrix.mul_assoc,← cmp_bwd]
    exact entries_mul (entries_mul (entries_mem hf) (matrixAlg_inv_mem _ _)) (entries_mem hu)
theorem IsHom.matrixAlg_eq (h:X.IsHom Y f) (hi:Function.Bijective f.mulVec) :
    matrixAlg K X.P = matrixAlg K Y.P :=
  le_antisymm (h.matrixAlg_le_of_injective hi.1) (h.matrixAlg_le_of_surjective hi.2)
theorem Subquotient.matrixAlg_le (h:X.Subquotient Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P:= by
  obtain ⟨_,_,_,_,hi,hinj,hp,hsurj⟩:= h
  exact (hp.matrixAlg_le_of_surjective hsurj).trans (hi.matrixAlg_le_of_injective hinj)
theorem Subquotient.matrixField_le (h:X.Subquotient Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
theorem tensorClosed_matrixAlg_le (A:Subalgebra K ℂ) :
    Pred.TensorClosed (K:= K) (I:= I) (fun _ _ _ X => matrixAlg K X.P ≤ A) where
  unit:= by change matrixAlg K 1 ≤ A; simp
  sum:= by
    rintro a b _ _ _ _ X Y hx hy
    change matrixAlg K (glSum _) ≤ A
    rw [matrixAlg_glSum]
    exact sup_le hx hy
  tens:= fun _ _ _ _ _ _ _ _ hx hy => matrixAlg_glTens_le hx hy
  dual:= by
    intro a _ _ X hx
    change matrixAlg K (glDual _) ≤ A
    rwa [matrixAlg_glDual]
  subquotient:= fun _ _ _ _ _ _ _ _ hx h => h.matrixAlg_le.trans hx
theorem GeneratedBy.matrixAlg_le (h:X.GeneratedBy Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P :=
  (tensorClosed_matrixAlg_le _).generatedBy le_rfl h
theorem GeneratedBy.matrixField_le (h:X.GeneratedBy Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
end morphism
theorem tensorClosed_matrixField_le (F:IntermediateField K ℂ) :
    Pred.TensorClosed (K:= K) (I:= I) (fun _ _ _ X => matrixField K X.P ≤ F):= by
  simp_rw [← matrixAlg_le_toSubalgebra]
  exact tensorClosed_matrixAlg_le _
namespace Pred
public def periodRing (p:Pred K I):Subalgebra K ℂ :=
  ⨆ (n:FI) (X:RSys K I n) (_:p X),matrixAlg K X.P
theorem periodRing_le_iff {p:Pred K I} {A:Subalgebra K ℂ} :
    periodRing p ≤ A ↔ ∀ ⦃n:Type⦄ [DecidableEq n] [Fintype n] ⦃X:RSys K I n⦄,
      p X→ matrixAlg K X.P ≤ A:= by
  simp only [periodRing,iSup_le_iff]
  exact ⟨fun h n _ _ X => h (.of n) X,fun h _ _ hx => h hx⟩
variable {p q:Pred K I} {n:Type} [DecidableEq n] [Fintype n] {X:RSys K I n}
theorem matrixAlg_le_periodRing (h:p X) :
    matrixAlg K X.P ≤ periodRing p :=
  periodRing_le_iff.mp le_rfl h
theorem mem_periodRing (h:p X) (i j):X.P i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_mem K X.P i j)
theorem inv_mem_periodRing (h:p X) (i j):(X.P⁻¹) i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_inv_mem K X.P i j)
theorem periodRing_mono (h:p ≤ q):periodRing p ≤ periodRing q :=
  periodRing_le_iff.mpr fun _ _ _ _ hx => matrixAlg_le_periodRing (h _ _ _ _ hx)
@[simp]
theorem periodRing_generate (p:Pred K I) :
    periodRing (Generate p) = periodRing p:= by
  refine le_antisymm ?_ (periodRing_mono (le_generate p))
  rw [periodRing_le_iff]
  have h:= generate_le (p:= p) (fun _ _ _ _ hx => matrixAlg_le_periodRing hx)
    (tensorClosed_matrixAlg_le (periodRing p))
  exact h
theorem periodRing_eq_adjoin
    (h:∀ ⦃a:Type⦄ [DecidableEq a] [Fintype a] ⦃X:RSys K I a⦄,p X→ p X.dual) :
    periodRing p = Algebra.adjoin K {z | ∃ (n:FI) (X:RSys K I n),p X ∧ ∃ i j,X.P i j = z}:= by
  apply le_antisymm
  · rw [periodRing_le_iff]
    intro n _ _ X hx
    rw [matrixAlg_le_iff]
    exact ⟨fun i j => Algebra.subset_adjoin ⟨.of n,X,hx,i,j,rfl⟩,
      fun i j => Algebra.subset_adjoin ⟨.of n,X.dual,h hx,j,i,rfl⟩⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_,_,hx,i,j,rfl⟩
    exact mem_periodRing hx i j
public def periodField (p:Pred K I):IntermediateField K ℂ :=
  IntermediateField.adjoin K (periodRing p:Set ℂ)
theorem periodRing_le_periodField (p:Pred K I) :
    periodRing p ≤ (periodField p).toSubalgebra :=
  IntermediateField.subset_adjoin K _
theorem periodField_le_iff {F:IntermediateField K ℂ} :
    periodField p ≤ F ↔ ∀ ⦃n:Type⦄ [DecidableEq n] [Fintype n] ⦃X:RSys K I n⦄,
      p X→ matrixField K X.P ≤ F:= by
  rw [periodField,IntermediateField.adjoin_le_iff]
  change periodRing p ≤ F.toSubalgebra ↔ _
  simp only [periodRing_le_iff,matrixAlg_le_toSubalgebra]
theorem matrixField_le_periodField (h:p X) :
    matrixField K X.P ≤ periodField p :=
  periodField_le_iff.mp le_rfl h
theorem mem_periodField (h:p X) (i j):X.P i j ∈ periodField p :=
  periodRing_le_periodField p (mem_periodRing h i j)
theorem periodField_mono (h:p ≤ q):periodField p ≤ periodField q :=
  IntermediateField.adjoin.mono _ _ _ (periodRing_mono h)
@[simp]
theorem periodField_generate (p:Pred K I) :
    periodField (Generate p) = periodField p:= by
  rw [periodField,periodRing_generate,periodField]
theorem TensorClosed.capture_periodField
    (hp:TensorClosed p) {ι:Type*} [Finite ι] (x:ι→ ℂ)
    (hx:∀ i,x i ∈ periodField p) :
    ∃ (n:FI) (X:RSys K I n),p X ∧ ∀ i,x i ∈ matrixField K X.P:= by
  classical
  let J:= Σ n:FI,{X:RSys K I n // p X}
  let f (j:J):= matrixField K j.2.1.P
  have:Nonempty J:= ⟨⟨.of Unit,_,hp.unit⟩⟩
  have d:Directed (· ≤ ·) f:= by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b),_,hp.sum hX hY⟩,?_⟩
    simp [f]
  have h:periodField p ≤ iSup f :=
    periodField_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i:ι):x i ∈ (↑(iSup f):Set ℂ):= h (hx i)
  simp only [IntermediateField.coe_iSup_of_directed d,Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩:= d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
theorem TensorClosed.capture_periodRing
    (hp:TensorClosed p) {ι:Type*} [Finite ι] (x:ι→ ℂ)
    (hx:∀ i,x i ∈ periodRing p) :
    ∃ (n:FI) (X:RSys K I n),p X ∧ ∀ i,x i ∈ matrixAlg K X.P:= by
  classical
  let J:= Σ n:FI,{X:RSys K I n // p X}
  let f (j:J):= matrixAlg K j.2.1.P
  have:Nonempty J:= ⟨⟨.of Unit,_,hp.unit⟩⟩
  have d:Directed (· ≤ ·) f:= by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b),_,hp.sum hX hY⟩,?_⟩
    simp [f]
  have h:periodRing p ≤ iSup f :=
    periodRing_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i:ι):x i ∈ (↑(iSup f):Set ℂ):= h (hx i)
  simp only [Subalgebra.coe_iSup_of_directed d,Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩:= d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
end Pred
end RSys
end OAT.Groups
end
end

-- Groups.RSys.Restrict
section
section
noncomputable section
open Matrix
namespace OAT.Groups
variable {K L:IntermediateField ℚ ℂ}
section
variable {X:Type} [HasSigma X]
lemma Fixes.weaken {σ:GalC} (h:Fixes σ L) (hKL:K ≤ L):Fixes σ K :=
  fun x => h ⟨_,hKL x.prop⟩
lemma fixes_top_iff {σ:GalC} :
    Fixes σ (⊤:IntermediateField ℚ ℂ) ↔ σ = .refl ℂ :=
  ⟨fun h => RingEquiv.ext (fun x => h ⟨x,trivial⟩),by rintro rfl x; rfl⟩
lemma IsRationalPoint.weaken {x:X} (h:IsRationalPoint K x) (hKL:K ≤ L) :
    IsRationalPoint L x :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma DefinedOver.weaken {s:Set X} (h:DefinedOver K s) (hKL:K ≤ L) :
    DefinedOver L s :=
  fun σ hσ => h σ (hσ.weaken hKL)
lemma isRationalPoint_top (x:X) :
    IsRationalPoint (⊤:IntermediateField ℚ ℂ) x:= by
  intro σ hσ
  rw [fixes_top_iff.mp hσ,twist_refl]
lemma definedOver_top (s:Set X) :
    DefinedOver (⊤:IntermediateField ℚ ℂ) s:= by
  intro σ hσ x hx
  rwa [fixes_top_iff.mp hσ,twist_refl]
end
namespace RSys
variable {I J:Type*}
variable {n m:Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X:RSys K I n} {Y:RSys K I m}
lemma IsHom.restrict {f:Matrix m n ℂ} (h:X.IsHom Y f)
    (hKL:K ≤ L) (r:J→ I) :
    (X.restrict L r).IsHom (Y.restrict L r) f where
  rat:= h.rat
  rat_dR:= h.rat_dR.weaken hKL
  comm j:= h.comm (r j)
lemma IsSub.restrict {S:Submodule ℂ (n→ ℂ)} (h:X.IsSub S)
    (hKL:K ≤ L) (r:J→ I) :
    (X.restrict L r).IsSub S where
  defined:= h.defined
  defined_dR:= h.defined_dR.weaken hKL
  stable j:= h.stable (r j)
lemma Subquotient.restrict (h:X.Subquotient Y)
    (hKL:K ≤ L) (r:J→ I) :
    (X.restrict L r).Subquotient (Y.restrict L r):= by
  obtain ⟨u,Z,i,p,hi,hi',hp,hp'⟩:= h
  exact ⟨u,Z.restrict L r,i,p,hi.restrict hKL r,hi',hp.restrict hKL r,hp'⟩
lemma GeneratedBy.restrict (h:X.GeneratedBy Y)
    (hKL:K ≤ L) (r:J→ I) :
    (X.restrict L r).GeneratedBy (Y.restrict L r):= by
  obtain ⟨e,he⟩:= h
  exact ⟨e,he.restrict hKL r⟩
section
variable (X Y L) (r:J→ I)
lemma restrict_trivialSys :
    (trivialSys K I n).restrict L r = trivialSys L J n:= rfl
lemma restrict_unit :
    (unit K I).restrict L r = unit L J:= rfl
lemma restrict_sum :
    (X.sum Y).restrict L r = (X.restrict L r).sum (Y.restrict L r):= rfl
lemma restrict_tens :
    (X.tens Y).restrict L r = (X.restrict L r).tens (Y.restrict L r):= rfl
lemma restrict_dual :
    X.dual.restrict L r = (X.restrict L r).dual:= rfl
lemma restrict_eval (e:TensorExpr) :
    (X.eval e).restrict L r = (X.restrict L r).eval e:= rfl
lemma restrict_reindex (e:n ≃ m) :
    (X.reindex e).restrict L r = (X.restrict L r).reindex e:= rfl
lemma restrict_changeFrames (b d) :
    (X.changeFrames b d).restrict L r = (X.restrict L r).changeFrames b d:= rfl
lemma restrict_dR (f:Matrix m n ℂ) :
    (X.restrict L r).dR (Y.restrict L r) f = X.dR Y f:= rfl
lemma restrict_dRSub (S:Submodule ℂ (n→ ℂ)) :
    (X.restrict L r).dRSub S = X.dRSub S:= rfl
@[simp]
lemma restrict_jump (σ:GalC) :
    (X.restrict L r).jump σ = X.jump σ:= rfl
lemma restrict_restrict (M:IntermediateField ℚ ℂ) {J':Type*} (r':J'→ J) :
    (X.restrict L r).restrict M r' = X.restrict M (r ∘ r'):= rfl
lemma restrict_id :
    X.restrict K id = X:= rfl
end
lemma Pred.TensorClosed.pre_restrict {p:Pred L J} (h:p.TensorClosed)
    (hKL:K ≤ L) (r:J→ I) :
    Pred.TensorClosed (K:= K) (fun {_} _ _ X => p (X.restrict L r)) where
  unit:= h.unit
  sum {_ _} _ _ _ _ {_ _} ha hb:= h.sum ha hb
  tens {_ _} _ _ _ _ {_ _} ha hb:= h.tens ha hb
  dual {_} _ _ {_} ha:= h.dual ha
  subquotient {_ _} _ _ _ _ {_ _} hb hsub:= h.subquotient hb (hsub.restrict hKL r)
lemma Pred.Generate.restrict {p:Pred K I} {q:Pred L J} (h:p.Generate X)
    (hKL:K ≤ L) (r:J→ I)
    (hp:∀ ⦃n:Type⦄ [DecidableEq n] [Fintype n] ⦃A:RSys K I n⦄,
      p A→ q.Generate (A.restrict L r)) :
    q.Generate (X.restrict L r) :=
  generate_le (fun _ _ _ _ ha => hp ha) (q.tensorClosed_generate.pre_restrict hKL r) _ _ _ _ h
variable (X)
lemma group_restrict_le (hKL:K ≤ L) (r:J→ I) :
    (X.restrict L r).group ≤ X.group :=
  (X.restrict L r).group_le X.zClosed_group X.definedOver_group
    (fun j => X.T_mem_group (r j))
    (fun _ hσ => X.jump_mem_group (hσ.weaken hKL))
lemma torsor_restrict_subset (hKL:K ≤ L) (r:J→ I) :
    (X.restrict L r).torsor ⊆ X.torsor :=
  fun _ h => X.group_restrict_le hKL r h
section Top
variable (X:RSys ⊤ I n) (Y:RSys ⊤ I m)
lemma isHom_top_iff (f:Matrix m n ℂ) :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i,f * (X.T i).val = (Y.T i).val * f :=
  ⟨fun h => ⟨h.rat,h.comm⟩,
   fun h => ⟨h.1,isRationalPoint_top _,h.2⟩⟩
lemma isSub_top_iff (S:Submodule ℂ (n→ ℂ)) :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧
      ∀ i,MatStable (X.T i).val S :=
  ⟨fun h => ⟨h.defined,h.stable⟩,
   fun h => ⟨h.1,definedOver_top _,h.2⟩⟩
lemma group_top_le {G:Subgroup (GL n ℂ)}
    (hG:ZClosed (SetLike.coe G)) (hQ:DefinedOver ℚ (SetLike.coe G))
    (hT:∀ i,X.T i ∈ G) :
    X.group ≤ G:= by
  refine X.group_le hG hQ hT (fun σ hσ => ?_)
  rw [fixes_top_iff.mp hσ,jump,twist_refl,inv_mul_cancel]
  exact G.one_mem
lemma group_top_eq :
    X.group = zSubgroupClosureOver ℚ (Set.range X.T) :=
  le_antisymm
    (X.group_top_le (zClosed_zSubgroupClosureOver ..)
      (definedOver_zSubgroupClosureOver _ _)
      (fun i => subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self i)))
    (zSubgroupClosureOver_minimal (Set.range_subset_iff.mpr X.T_mem_group)
      X.zClosed_group X.definedOver_group)
end Top
end RSys
end OAT.Groups
end
end
end

-- Groups.RSys.Stable
section
noncomputable section
namespace OAT.Groups
open Matrix
open Function (Injective Surjective)
variable {n m R:Type*} [CommRing R] [Fintype n]
variable {A B:Matrix n n R} {S T:Submodule R (n→ R)}
lemma matStable_iff_le_comap :
    MatStable A S ↔ S ≤ S.comap A.mulVecLin:= .rfl
lemma matStable_iff_map_le :
    MatStable A S ↔ S.map A.mulVecLin ≤ S :=
  matStable_iff_le_comap.trans Submodule.map_le_iff_le_comap.symm
lemma MatStable.map_le (h:MatStable A S):S.map A.mulVecLin ≤ S :=
  matStable_iff_map_le.mp h
lemma MatStable.le_comap (h:MatStable A S):S ≤ S.comap A.mulVecLin:= h
lemma MatStable.mem (h:MatStable A S) {v:n→ R} (hv:v ∈ S):A *ᵥ v ∈ S:= h hv
lemma MatStable.mul (h:MatStable A S) (h':MatStable B S) :
    MatStable (A * B) S :=
  fun v hv => (mulVec_mulVec v A B) ▸ h (h' hv)
lemma MatStable.add (h:MatStable A S) (h':MatStable B S) :
    MatStable (A + B) S:= by
  intro v hv
  rw [add_mulVec]
  exact S.add_mem (h hv) (h' hv)
lemma MatStable.smul (h:MatStable A S) (r:R) :
    MatStable (r • A) S:= by
  intro v hv
  rw [smul_mulVec]
  exact S.smul_mem r (h hv)
lemma matStable_one [DecidableEq n]:MatStable 1 S:= by
  intro v hv
  rwa [one_mulVec]
lemma matStable_zero:MatStable 0 S:= by
  intro v _
  rw [zero_mulVec]
  exact S.zero_mem
public def matStabilizer [DecidableEq n] (S:Submodule R (n→ R)) :
    Subalgebra R (Matrix n n R) where
  carrier:= {A | MatStable A S}
  add_mem':= MatStable.add
  mul_mem':= MatStable.mul
  algebraMap_mem' r:= by
    rw [Algebra.algebraMap_eq_smul_one]
    exact matStable_one.smul r
lemma mem_matStabilizer [DecidableEq n]:A ∈ matStabilizer S ↔ MatStable A S:= .rfl
lemma matStable_top:MatStable A ⊤:= fun _ _ => trivial
lemma matStable_bot:MatStable A ⊥ :=
  Module.End.invtSubmodule.bot_mem A.mulVecLin
lemma MatStable.inf (h:MatStable A S) (h':MatStable A T) :
    MatStable A (S ⊓ T) :=
  Module.End.invtSubmodule.inf_mem (f:= A.mulVecLin) h h'
lemma MatStable.sup (h:MatStable A S) (h':MatStable A T) :
    MatStable A (S ⊔ T) :=
  Module.End.invtSubmodule.sup_mem (f:= A.mulVecLin) h h'
lemma MatStable.iInf {ι:Sort*} {U:ι→ Submodule R (n→ R)}
    (h:∀ i,MatStable A (U i)):MatStable A (⨅ i,U i):= by
  rw [matStable_iff_map_le]
  exact le_iInf fun i => (Submodule.map_mono (iInf_le U i)).trans (h i).map_le
lemma MatStable.iSup {ι:Sort*} {U:ι→ Submodule R (n→ R)}
    (h:∀ i,MatStable A (U i)):MatStable A (⨆ i,U i):= by
  rw [matStable_iff_le_comap]
  exact iSup_le fun i => (h i).le_comap.trans (Submodule.comap_mono (le_iSup U i))
lemma matStable_span_iff {s:Set (n→ R)} :
    MatStable A (Submodule.span R s) ↔ ∀ v ∈ s,A *ᵥ v ∈ Submodule.span R s:= by
  rw [matStable_iff_le_comap,Submodule.span_le]
  exact ⟨fun h _ hv => h hv,fun h _ hv => h _ hv⟩
lemma matStable_span_singleton_iff {v:n→ R} :
    MatStable A (R ∙ v) ↔ A *ᵥ v ∈ R ∙ v:= by
  simp only [matStable_span_iff,Set.mem_singleton_iff,forall_eq]
section
variable [Fintype m] {C:Matrix m m R} {f:Matrix m n R}
variable {U:Submodule R (m→ R)}
lemma MatStable.map (h:MatStable A S) (hf:f * A = C * f) :
    MatStable C (S.map f.mulVecLin):= by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨_,h hv,msq_mulVec hf v⟩
lemma MatStable.comap (h:MatStable C U) (hf:f * A = C * f) :
    MatStable A (U.comap f.mulVecLin):= by
  intro v hv
  change f *ᵥ A *ᵥ v ∈ U
  rw [msq_mulVec hf]
  exact h hv
lemma matStable_range_iff :
    MatStable C f.mulVecLin.range ↔
      (C * f).mulVecLin.range ≤ f.mulVecLin.range:= by
  rw [matStable_iff_map_le,mat_range_mul]
omit [Fintype m] in
lemma matStable_ker_iff :
    MatStable A f.mulVecLin.ker ↔
      f.mulVecLin.ker ≤ (f * A).mulVecLin.ker:= by
  rw [matStable_iff_le_comap,mat_ker_mul]
lemma matStable_range (h:f * A = C * f) :
    MatStable C f.mulVecLin.range:= by
  rw [matStable_range_iff,← h]
  exact mat_range_mul_le ..
lemma matStable_ker (h:f * A = C * f) :
    MatStable A f.mulVecLin.ker:= by
  rw [matStable_ker_iff,h]
  exact mat_le_ker_mul ..
lemma matStable_range_iff_exists :
    MatStable C f.mulVecLin.range ↔ ∃ A:Matrix n n R,f * A = C * f :=
  ⟨fun h => mat_range_lift (matStable_range_iff.mp h),
    fun ⟨_,h⟩ => matStable_range h⟩
lemma matStable_ker_iff_exists (hf:Surjective f.mulVec) :
    MatStable A f.mulVecLin.ker ↔ ∃ C:Matrix m m R,f * A = C * f:= by
  constructor
  · intro h
    obtain ⟨C,hC⟩:= mat_ker_desc hf (matStable_ker_iff.mp h)
    exact ⟨C,hC.symm⟩
  · rintro ⟨_,h⟩
    exact matStable_ker h
end
section
variable [DecidableEq n] {g:GL n R}
lemma MatStable.inv (h:MatStable g.val S):MatStable (g⁻¹).val S:= by
  let f:= S.mapQ S g.val.mulVecLin h.le_comap
  have hf (v):f (S.mkQ ((g⁻¹).val *ᵥ v)) = S.mkQ v :=
    congrArg (⇑S.mkQ) (gl_mulVec_inv_cancel g v)
  have hi:Injective f:= by
    apply OrzechProperty.injective_of_surjective_endomorphism
    intro w
    obtain ⟨v,rfl⟩:= S.mkQ_surjective w
    exact ⟨_,hf v⟩
  intro v hv
  rw [← S.ker_mkQ,LinearMap.mem_ker] at hv ⊢
  exact hi (by rw [hf,hv,map_zero])
lemma MatStable.mem_iff (h:MatStable g.val S) {v:n→ R} :
    g.val *ᵥ v ∈ S ↔ v ∈ S :=
  ⟨fun hv => gl_inv_mulVec_cancel g v ▸ h.inv hv,fun hv => h hv⟩
lemma MatStable.comap_eq (h:MatStable g.val S) :
    S.comap g.val.mulVecLin = S :=
  Submodule.ext fun _ => h.mem_iff
lemma MatStable.glSub_eq (h:MatStable g.val S) :
    glSub g S = S :=
  (glSub_eq_comap g S).trans h.inv.comap_eq
lemma MatStable.map_eq (h:MatStable g.val S) :
    S.map g.val.mulVecLin = S:= h.glSub_eq
lemma matStable_iff_glSub :
    MatStable g.val S ↔ glSub g S = S :=
  ⟨fun h => h.glSub_eq,fun h => matStable_iff_map_le.mpr h.le⟩
open scoped Pointwise
lemma glSub_eq_smul (g:GL n R) (S:Submodule R (n→ R)) :
    glSub g S = g • S:= rfl
public def glSubStabilizer (S:Submodule R (n→ R)):Subgroup (GL n R) :=
  MulAction.stabilizer _ S
lemma mem_glSubStabilizer :
    g ∈ glSubStabilizer S ↔ MatStable g.val S :=
  matStable_iff_glSub.symm
end
lemma exists_gl_of_range_eq [DecidableEq n]
    {i j:Matrix m n R} (hi:Injective i.mulVec) (hj:Injective j.mulVec)
    (h:i.mulVecLin.range = j.mulVecLin.range) :
    ∃ a:GL n R,i * a.val = j:= by
  obtain ⟨A,hA⟩:= mat_range_lift h.ge
  obtain ⟨B,hB⟩:= mat_range_lift h.le
  refine ⟨⟨A,B,mat_cancel_left hi ?_,mat_cancel_left hj ?_⟩,hA⟩
  · rw [← Matrix.mul_assoc,hA,hB,Matrix.mul_one]
  · rw [← Matrix.mul_assoc,hB,hA,Matrix.mul_one]
variable [Fintype m] [DecidableEq m]
lemma exists_gl_of_ker_eq {p q:Matrix m n R}
    (hp:Surjective p.mulVec) (hq:Surjective q.mulVec)
    (h:p.mulVecLin.ker = q.mulVecLin.ker) :
    ∃ b:GL m R,b.val * p = q:= by
  obtain ⟨A,hA⟩:= mat_ker_desc hp h.le
  obtain ⟨B,hB⟩:= mat_ker_desc hq h.ge
  refine ⟨⟨A,B,mat_cancel_right hq ?_,mat_cancel_right hp ?_⟩,hA⟩
  · rw [Matrix.mul_assoc,hB,hA,Matrix.one_mul]
  · rw [Matrix.mul_assoc,hA,hB,Matrix.one_mul]
variable [DecidableEq n] {f f':Matrix m n R} {a:GL n R} {b:GL m R}
lemma exists_msq_of_glSub_range (hi:Injective f.mulVec) (hi':Injective f'.mulVec)
    (h:glSub b f.mulVecLin.range = f'.mulVecLin.range) :
    ∃ a:GL n R,f' * a.val = b.val * f :=
  exists_gl_of_range_eq hi' (minj_mul (minj_gl b) hi) (by rw [mat_range_mul]; exact h.symm)
lemma exists_msq_of_glSub_ker (hs:Surjective f.mulVec) (hs':Surjective f'.mulVec)
    (h:glSub a f.mulVecLin.ker = f'.mulVecLin.ker) :
    ∃ b:GL m R,f' * a.val = b.val * f:= by
  have he:f.mulVecLin.ker = (f' * a.val).mulVecLin.ker:= by
    rw [mat_ker_mul,← h]
    exact ((glSub a).symm_apply_apply _).symm
  obtain ⟨b,hb⟩:= exists_gl_of_ker_eq hs (msurj_mul hs' (msurj_gl a)) he
  exact ⟨b,hb.symm⟩
lemma MatStable.lift_gl (h:MatStable b.val f.mulVecLin.range)
    (hi:Injective f.mulVec) :
    ∃ a:GL n R,f * a.val = b.val * f :=
  exists_msq_of_glSub_range hi hi h.glSub_eq
lemma MatStable.desc_gl (h:MatStable a.val f.mulVecLin.ker)
    (hs:Surjective f.mulVec) :
    ∃ b:GL m R,f * a.val = b.val * f :=
  exists_msq_of_glSub_ker hs hs h.glSub_eq
variable {G:Type*} [Monoid G]
lemma exists_lift_gl (ρ:G →* GL m R)
    (hi:Injective f.mulVec) (h:∀ g,MatStable (ρ g).val f.mulVecLin.range) :
    ∃ σ:G →* GL n R,∀ g,f * (σ g).val = (ρ g).val * f:= by
  choose σ hσ using fun g => (h g).lift_gl hi
  refine ⟨{ toFun:= σ,map_one':= ?_,map_mul':= ?_ },hσ⟩
  · refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ,map_one,Units.val_one,Units.val_one,Matrix.one_mul,Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_left hi ?_)
    rw [hσ,map_mul,Units.val_mul,Units.val_mul]
    exact (msq_mul (hσ _) (hσ _)).symm
lemma exists_desc_gl (ρ:G →* GL n R)
    (hs:Surjective f.mulVec) (h:∀ g,MatStable (ρ g).val f.mulVecLin.ker) :
    ∃ σ:G →* GL m R,∀ g,f * (ρ g).val = (σ g).val * f:= by
  choose σ hσ using fun g => (h g).desc_gl hs
  refine ⟨{ toFun:= σ,map_one':= ?_,map_mul':= ?_ },hσ⟩
  · refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ,map_one,Units.val_one,Units.val_one,Matrix.one_mul,Matrix.mul_one]
  · intro g g'
    refine Units.ext (mat_cancel_right hs ?_)
    rw [← hσ,map_mul,Units.val_mul,Units.val_mul]
    exact msq_mul (hσ _) (hσ _)
end OAT.Groups
end
end

-- Groups.RSys.Gen
section
section
namespace OAT.Groups
open Matrix
variable {n m:Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
lemma twist_glSum (σ:GalC) (x:GL n ℂ) (y:GL m ℂ) :
    twist σ (glSum (x,y)) = glSum (twist σ x,twist σ y) :=
  map_glSum σ.toRingHom x y
lemma twist_glTens (σ:GalC) (x:GL n ℂ) (y:GL m ℂ) :
    twist σ (glTens (x,y)) = glTens (twist σ x,twist σ y) :=
  map_glTens σ.toRingHom x y
lemma twist_glDual (σ:GalC) (x:GL n ℂ) :
    twist σ (glDual x) = glDual (twist σ x) :=
  map_glDual σ.toRingHom x
lemma twist_glReindex (σ:GalC) (e:n ≃ m) (x:GL n ℂ) :
    twist σ (glReindex e x) = glReindex e (twist σ x) :=
  map_glReindex σ.toRingHom e x
lemma TensorExpr.twist_eval (σ:GalC) (e:TensorExpr) (x:GL n ℂ) :
    twist σ (e.eval x) = e.eval (twist σ x) :=
  e.map_eval σ.toRingHom x
namespace RSys
variable {K L:IntermediateField ℚ ℂ} {I J:Type*}
variable (X:RSys K I n) (Y:RSys K I m)
@[simp]
lemma trivialSys_jump (σ) :
    (trivialSys K I n).jump σ = 1:= by
  simp [jump]
@[simp]
lemma unit_jump (σ) :
    (unit K I).jump σ = 1:= by
  simp [jump]
@[simp]
lemma sum_jump (σ) :
    (X.sum Y).jump σ = glSum (X.jump σ,Y.jump σ):= by
  unfold jump
  rw [sum_P,twist_glSum,← map_inv,← map_mul]
  rfl
@[simp]
lemma tens_jump (σ) :
    (X.tens Y).jump σ = glTens (X.jump σ,Y.jump σ):= by
  unfold jump
  rw [tens_P,twist_glTens,← map_inv,← map_mul]
  rfl
@[simp]
lemma dual_jump (σ) :
    X.dual.jump σ = glDual (X.jump σ):= by
  unfold jump
  rw [dual_P,twist_glDual,← map_inv,← map_mul]
@[simp]
lemma eval_jump (e:TensorExpr) (σ) :
    (X.eval e).jump σ = e.eval (X.jump σ):= by
  unfold jump
  rw [eval_P,TensorExpr.twist_eval,← map_inv,← map_mul]
@[simp]
lemma reindex_jump (e:n ≃ m) (σ) :
    (X.reindex e).jump σ = glReindex e (X.jump σ):= by
  unfold jump
  rw [reindex_P,twist_glReindex,← map_inv,← map_mul]
@[simp]
lemma trivialSys_gen (i) :
    (trivialSys K I n).gen i = 1:= by
  cases i
  · rfl
  · exact trivialSys_jump ..
@[simp]
lemma unit_gen (i) :
    (unit K I).gen i = 1:= by
  cases i
  · rfl
  · exact unit_jump ..
@[simp]
lemma sum_gen (i) :
    (X.sum Y).gen i = glSum (X.gen i,Y.gen i):= by
  cases i
  · rfl
  · exact sum_jump ..
@[simp]
lemma tens_gen (i) :
    (X.tens Y).gen i = glTens (X.gen i,Y.gen i):= by
  cases i
  · rfl
  · exact tens_jump ..
@[simp]
lemma dual_gen (i) :
    X.dual.gen i = glDual (X.gen i):= by
  cases i
  · rfl
  · exact dual_jump ..
@[simp]
lemma eval_gen (e:TensorExpr) (i) :
    (X.eval e).gen i = e.eval (X.gen i):= by
  cases i
  · rfl
  · exact eval_jump ..
@[simp]
lemma reindex_gen (e:n ≃ m) (i) :
    (X.reindex e).gen i = glReindex e (X.gen i):= by
  cases i
  · rfl
  · exact reindex_jump ..
@[simp]
lemma jump_refl:X.jump (.refl _) = 1:= by simp [jump]
lemma jump_trans (σ τ:GalC) :
    X.jump (σ.trans τ) = X.jump τ * twist τ (X.jump σ):= by
  simp only [jump,twist_trans,twist_mul,twist_inv,mul_assoc,mul_inv_cancel_left]
lemma jump_symm (σ:GalC) :
    X.jump σ.symm = twist σ.symm (X.jump σ)⁻¹:= by
  simp [jump]
@[simp]
lemma jump_one:X.jump 1 = 1:= X.jump_refl
lemma jump_mul (σ τ:GalC) :
    X.jump (σ * τ) = X.jump σ * twist σ (X.jump τ) :=
  X.jump_trans τ σ
lemma jump_inv (σ:GalC) :
    X.jump σ⁻¹ = twist σ⁻¹ (X.jump σ)⁻¹ :=
  X.jump_symm σ
lemma P_mul_jump (σ:GalC) :
    X.P * X.jump σ = twist σ X.P:= by
  rw [jump,mul_inv_cancel_left]
lemma changeFrames_jump {b d:GL n ℂ} (hb:IsRationalPoint ℚ b)
    (hd:IsRationalPoint K d) {σ:GalC} (hσ:Fixes σ K) :
    (X.changeFrames b d).jump σ = b * X.jump σ * b⁻¹:= by
  simp only [jump,changeFrames_P,twist_mul,twist_inv,hd _ hσ,hb _ (.rat _),
    _root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
lemma changeFrames_gen {b d:GL n ℂ} (hb:IsRationalPoint ℚ b)
    (hd:IsRationalPoint K d) (i:Gen K I) :
    (X.changeFrames b d).gen i = b * X.gen i * b⁻¹:= by
  cases i with
  | inl _ => rfl
  | inr σ => exact X.changeFrames_jump hb hd σ.property
public def Gen.res (hKL:K ≤ L) (r:J→ I):Gen L J→ Gen K I :=
  Sum.map r (fun σ => ⟨σ,σ.property.weaken hKL⟩)
@[simp]
lemma Gen.res_inl (hKL:K ≤ L) (r:J→ I) (j:J) :
    Gen.res hKL r (.inl j) = .inl (r j):= rfl
@[simp]
lemma Gen.res_inr (hKL:K ≤ L) (r:J→ I) (σ:{σ:GalC // Fixes σ L}) :
    Gen.res hKL r (.inr σ) = .inr ⟨σ,σ.property.weaken hKL⟩:= rfl
lemma restrict_gen (hKL:K ≤ L) (r:J→ I) (i:Gen L J) :
    (X.restrict L r).gen i = X.gen (Gen.res hKL r i):= by
  cases i <;> rfl
public structure Reads (r:Gen K I→ J) (U:RSys L J n) (X:RSys K I n):Prop where
  read (i):U.T (r i) = X.gen i
variable {X Y} {r:Gen K I→ J} {U:RSys L J n} {V:RSys L J m}
namespace Reads
lemma inl (h:Reads r U X) (i) :
    U.T (r (.inl i)) = X.T i :=
  h.read (.inl i)
lemma inr (h:Reads r U X) (σ:GalC) (hσ:Fixes σ K) :
    U.T (r (.inr ⟨σ,hσ⟩)) = X.jump σ :=
  h.read (.inr ⟨σ,hσ⟩)
lemma group_le (h:Reads r U X):X.group ≤ U.group :=
  X.group_minimal U.zClosed_group U.definedOver_group fun i =>
    h.read i ▸ U.T_mem_group (r i)
lemma trivialSys :
    Reads r (trivialSys L J n) (trivialSys K I n) where
  read i:= by rw [trivialSys_T,trivialSys_gen]
lemma unit :
    Reads r (unit L J) (unit K I) where
  read i:= by rw [unit_T,unit_gen]
lemma sum (h:Reads r U X) (h':Reads r V Y) :
    Reads r (U.sum V) (X.sum Y) where
  read i:= by rw [sum_T,sum_gen,h.read,h'.read]
lemma tens (h:Reads r U X) (h':Reads r V Y) :
    Reads r (U.tens V) (X.tens Y) where
  read i:= by rw [tens_T,tens_gen,h.read,h'.read]
lemma dual (h:Reads r U X) :
    Reads r U.dual X.dual where
  read i:= by rw [dual_T,dual_gen,h.read]
lemma eval (h:Reads r U X) (e:TensorExpr) :
    Reads r (U.eval e) (X.eval e) where
  read i:= by rw [eval_T,eval_gen,h.read]
lemma reindex (h:Reads r U X) (e:n ≃ m) :
    Reads r (U.reindex e) (X.reindex e) where
  read i:= by rw [reindex_T,reindex_gen,h.read]
lemma changeFrames (h:Reads r U X) {b d:GL n ℂ}
    (hb:IsRationalPoint ℚ b) (hd:IsRationalPoint K d) (d') :
    Reads r (U.changeFrames b d') (X.changeFrames b d) where
  read i:= by rw [changeFrames_T,changeFrames_gen _ hb hd,h.read]
variable {M:IntermediateField ℚ ℂ} {A:Type*}
lemma restrict (h:Reads r U X) (hKM:K ≤ M) (s:A→ I) :
    Reads (r ∘ Gen.res hKM s) U (X.restrict M s) where
  read i:= by rw [restrict_gen _ hKM,Function.comp_apply,h.read]
lemma trans {s:Gen M A→ I} {Y:RSys M A n}
    (h:Reads r U X) (h':Reads s X Y) :
    Reads (fun i => r (.inl (s i))) U Y where
  read i:= (h.inl _).trans (h'.read i)
lemma restrict_iff (M:IntermediateField ℚ ℂ) (s:A→ J) (r:Gen K I→ A) :
    Reads r (U.restrict M s) X ↔ Reads (s ∘ r) U X :=
  ⟨fun h => ⟨h.read⟩,fun h => ⟨h.read⟩⟩
lemma congr_T {W:RSys M A n} {s:Gen K I→ A} (h:Reads r U X)
    (hw:∀ i,W.T (s i) = U.T (r i)) :
    Reads s W X where
  read i:= (hw i).trans (h.read i)
end Reads
end RSys
end OAT.Groups
end
end

-- Groups.RSys.RectField
section
noncomputable section
namespace OAT.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective)
open MatrixApprox
variable {l m n p R K:Type*} [CommRing R] [Field K]
section
lemma basisMap_toMatrix [DecidableEq n] (e:n ≃ m) :
    basisMap R e = e.symm.toPEquiv.toMatrix:= by
  classical
  ext i j
  simp only [basisMap_apply,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,
    Option.mem_some_iff,e.symm_apply_eq]
lemma msq_basisMap [Fintype m] [Fintype p] (e:m ≃ l) (d:n ≃ p)
    (A:Matrix m n R) :
    basisMap R e * A = reindex e d A * basisMap R d:= by
  rw [basisMap_mul,mul_basisMap]
  ext
  simp
lemma msq_glReindex [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e:n ≃ m) (a:GL n R) :
    basisMap R e * a.val = (glReindex e a).val * basisMap R e :=
  msq_basisMap e e _
variable [Fintype m]
lemma basisMap_transpose_mulVec (f:n→ m) (v:m→ R) :
    (basisMap R f)ᵀ *ᵥ v = v ∘ f:= by
  classical
  ext
  simp [mulVec,dotProduct,basisMap_apply]
lemma basisMap_mulVec_equiv (e:m ≃ n) (v:m→ R) :
    basisMap R e *ᵥ v = v ∘ e.symm:= by
  simpa only [basisMap_transpose,Equiv.symm_symm] using basisMap_transpose_mulVec e.symm v
lemma basisMap_symm_mul [DecidableEq n] (e:n ≃ m) :
    basisMap R e.symm * basisMap R e = 1:= by
  rw [← basisMap_transpose,basisMap_left_inv e.injective]
lemma basisMap_mul_symm [DecidableEq n] (e:m ≃ n) :
    basisMap R e * basisMap R e.symm = 1 :=
  basisMap_symm_mul e.symm
lemma mbij_basisMap [Fintype n] (e:m ≃ n) :
    Bijective (basisMap R e).mulVec:= by
  classical
  exact ⟨minj_of_leftInverse (basisMap_symm_mul e),
    msurj_of_rightInverse (basisMap_mul_symm e)⟩
end
variable [Fintype m] [Fintype n]
lemma minj_transpose {A:Matrix m n K} :
    Injective Aᵀ.mulVec ↔ Surjective A.mulVec:= by
  rw [injective_mulVec_iff_rank,surjective_mulVec_iff_rank,rank_transpose]
lemma msurj_transpose {A:Matrix m n K} :
    Surjective Aᵀ.mulVec ↔ Injective A.mulVec :=
  (minj_transpose (A:= Aᵀ)).symm
lemma minj_iff_leftInverse [DecidableEq n] {A:Matrix m n K} :
    Injective A.mulVec ↔ ∃ B:Matrix n m K,B * A = 1:= by
  refine ⟨?_,fun ⟨_,h⟩ => minj_of_leftInverse h⟩
  rw [← msurj_transpose,mulVec_surjective_iff_exists_right_inverse]
  rintro ⟨C,hC⟩
  exact ⟨Cᵀ,by simpa using congrArg transpose hC⟩
section
variable [Fintype l] [Fintype p]
variable {A:Matrix m n K} {B:Matrix l p K}
lemma minj_kronecker (hA:Injective A.mulVec) (hB:Injective B.mulVec) :
    Injective (A ⊗ₖ B).mulVec:= by
  rw [injective_mulVec_iff_rank] at *
  rw [rank_kronecker,hA,hB,Fintype.card_prod]
lemma msurj_kronecker (hA:Surjective A.mulVec) (hB:Surjective B.mulVec) :
    Surjective (A ⊗ₖ B).mulVec:= by
  rw [surjective_mulVec_iff_rank] at *
  rw [rank_kronecker,hA,hB,Fintype.card_prod]
lemma mbij_kronecker (hA:Bijective A.mulVec) (hB:Bijective B.mulVec) :
    Bijective (A ⊗ₖ B).mulVec :=
  ⟨minj_kronecker hA.1 hB.1,msurj_kronecker hA.2 hB.2⟩
end
section
variable [Fintype p] {A:Matrix l n R} {B:Matrix m p R}
omit [Fintype m]
lemma fromBlocks_mulVec_eq (A:Matrix l n R) (B:Matrix m p R) :
    (fromBlocks A 0 0 B).mulVec =
      vecSumEquiv l m R ∘ Prod.map A.mulVec B.mulVec ∘ (vecSumEquiv n p R).symm:= by
  funext x
  obtain ⟨w,rfl⟩:= (vecSumEquiv n p R).surjective x
  rw [Function.comp_apply,Function.comp_apply,LinearEquiv.symm_apply_apply]
  exact fromBlocks_mulVec_vecSumEquiv ..
lemma minj_sum (hA:Injective A.mulVec) (hB:Injective B.mulVec) :
    Injective (fromBlocks A 0 0 B).mulVec:= by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).injective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.injective)
lemma msurj_sum (hA:Surjective A.mulVec) (hB:Surjective B.mulVec) :
    Surjective (fromBlocks A 0 0 B).mulVec:= by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).surjective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.surjective)
lemma mbij_sum (hA:Bijective A.mulVec) (hB:Bijective B.mulVec) :
    Bijective (fromBlocks A 0 0 B).mulVec:= by
  rw [fromBlocks_mulVec_eq]
  exact (vecSumEquiv ..).bijective.comp ((hA.prodMap hB).comp (vecSumEquiv ..).symm.bijective)
end
open Module (finrank)
lemma exists_minj_range (S:Submodule K (m→ K)) (h:finrank K S = Fintype.card n) :
    ∃ A:Matrix m n K,Injective A.mulVec ∧ A.mulVecLin.range = S:= by
  classical
  let e:= LinearEquiv.ofFinrankEq (R:= K) (n→ K) S (by rw [Module.finrank_pi,h])
  obtain ⟨A,hA⟩:= toLin'.surjective (S.subtype.comp e.toLinearMap)
  refine ⟨A,?_,?_⟩
  · change Injective (toLin' A)
    rw [hA]
    exact S.subtype_injective.comp e.injective
  · rw [← toLin'_apply',hA,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
      Submodule.range_subtype]
lemma minj_exists_rows_unit [DecidableEq n] {A:Matrix m n K} (h:Injective A.mulVec) :
    ∃ f:n ↪ m,IsUnit (A.submatrix f id):= by
  obtain ⟨f,hf⟩:= A.exists_independent_rows ((injective_mulVec_iff_rank A).mp h).ge
  exact ⟨f,linearIndependent_rows_iff_isUnit.mp hf⟩
lemma exists_mat_pivot [DecidableEq n] (S:Submodule K (m→ K))
    (h:finrank K S = Fintype.card n) :
    ∃ (A:Matrix m n K) (f:n ↪ m),
      Injective A.mulVec ∧ A.mulVecLin.range = S ∧ A.submatrix f id = 1:= by
  obtain ⟨B,hi,rfl⟩:= exists_minj_range S h
  obtain ⟨f,u,hu⟩:= minj_exists_rows_unit hi
  refine ⟨B * (u⁻¹).val,f,minj_mul hi (minj_gl _),
    mat_range_mul_of_surjective (msurj_gl _),?_⟩
  change B.submatrix f id * (u⁻¹).val = 1
  rw [← hu,Units.mul_inv]
omit [Fintype m] in
lemma mat_pivot_unique [DecidableEq n] {f:n→ m} {A B:Matrix m n R}
    (hA:A.submatrix f id = 1) (hB:B.submatrix f id = 1)
    (h:A.mulVecLin.range ≤ B.mulVecLin.range):A = B:= by
  obtain ⟨C,rfl⟩:= mat_range_lift h
  change B.submatrix f id * C = 1 at hA
  rw [hB,Matrix.one_mul] at hA
  rw [hA,Matrix.mul_one]
lemma finrank_glSub [DecidableEq n] (g:GL n K) (S:Submodule K (n→ K)) :
    finrank K (glSub g S) = finrank K S :=
  (LinearEquiv.finrank_map_eq (glLinear g) S)
public def dotPerp (S:Submodule R (n→ R)):Submodule R (n→ R) :=
  S.dualAnnihilator.comap (dotProductBilin R R)
lemma dotPerp_eq_comap [DecidableEq n] (S:Submodule R (n→ R)) :
    dotPerp S = S.dualAnnihilator.comap (dotProductEquiv R n).toLinearMap:= rfl
section
variable {S T:Submodule R (n→ R)}
lemma mem_dotPerp {v:n→ R} :
    v ∈ dotPerp S ↔ ∀ w ∈ S,v ⬝ᵥ w = 0 :=
  Submodule.mem_dualAnnihilator _
lemma dotPerp_anti (h:S ≤ T):dotPerp T ≤ dotPerp S :=
  fun _ hv => mem_dotPerp.mpr fun _ hw => mem_dotPerp.mp hv _ (h hw)
lemma le_dotPerp_of_le_dotPerp (h:T ≤ dotPerp S):S ≤ dotPerp T :=
  fun _ hv => mem_dotPerp.mpr fun _ hw =>
    (dotProduct_comm ..).trans (mem_dotPerp.mp (h hw) _ hv)
lemma le_dotPerp:S ≤ dotPerp T ↔ T ≤ dotPerp S :=
  ⟨le_dotPerp_of_le_dotPerp,le_dotPerp_of_le_dotPerp⟩
lemma le_dotPerp_dotPerp (S:Submodule R (n→ R)):S ≤ dotPerp (dotPerp S) :=
  le_dotPerp_of_le_dotPerp le_rfl
lemma dotPerp_sup (S T:Submodule R (n→ R)) :
    dotPerp (S ⊔ T) = dotPerp S ⊓ dotPerp T:= by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp,sup_le_iff,le_inf_iff]
  exact and_congr le_dotPerp le_dotPerp
lemma dotPerp_iSup {ι:Sort*} (S:ι→ Submodule R (n→ R)) :
    dotPerp (⨆ i,S i) = ⨅ i,dotPerp (S i):= by
  apply eq_of_forall_le_iff
  intro U
  rw [le_dotPerp,iSup_le_iff,le_iInf_iff]
  exact forall_congr' fun _ => le_dotPerp
lemma dotPerp_bot:dotPerp (⊥:Submodule R (n→ R)) = ⊤ :=
  top_unique (le_dotPerp_of_le_dotPerp bot_le)
lemma dotPerp_top:dotPerp (⊤:Submodule R (n→ R)) = ⊥:= by
  classical
  refine bot_unique fun v hv => ?_
  change v = 0
  funext i
  simpa using mem_dotPerp.mp hv (Pi.single i 1) trivial
lemma dotPerp_map (S:Submodule R (n→ R)) (A:Matrix m n R) :
    dotPerp (S.map A.mulVecLin) = (dotPerp S).comap Aᵀ.mulVecLin:= by
  ext v
  rw [mem_dotPerp,Submodule.mem_comap,mem_dotPerp,mulVecLin_apply]
  simp only [transpose_mulVec_dotProduct]
  refine ⟨fun h w hw => h _ ⟨w,hw,rfl⟩,?_⟩
  rintro h _ ⟨w,hw,rfl⟩
  exact h w hw
lemma dotPerp_range (A:Matrix m n R) :
    dotPerp A.mulVecLin.range = Aᵀ.mulVecLin.ker:= by
  rw [← Submodule.map_top,dotPerp_map,dotPerp_top,Submodule.comap_bot]
lemma dotPerp_glSub [DecidableEq n] (g:GL n R) (S:Submodule R (n→ R)) :
    dotPerp (glSub g S) = glSub (glDual g) (dotPerp S):= by
  rw [glSub_eq_map,dotPerp_map,glSub_eq_comap,glDual_inv_val]
lemma MatStable.dotPerp_transpose {A:Matrix n n R} (h:MatStable A S) :
    MatStable Aᵀ (dotPerp S):= by
  rw [matStable_iff_le_comap,← dotPerp_map]
  exact dotPerp_anti h.map_le
lemma MatStable.dotPerp_dual [DecidableEq n] {g:GL n R} (h:MatStable g.val S) :
    MatStable (glDual g).val (dotPerp S) :=
  h.inv.dotPerp_transpose
end
lemma finrank_add_finrank_dotPerp (S:Submodule K (n→ K)) :
    finrank K S + finrank K (dotPerp S) = Fintype.card n:= by
  classical
  rw [dotPerp_eq_comap,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq,
    Subspace.finrank_add_finrank_dualAnnihilator_eq,Module.finrank_pi]
@[simp]
lemma dotPerp_dotPerp (S:Submodule K (n→ K)):dotPerp (dotPerp S) = S:= by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_dotPerp_dotPerp S)
  rw [← add_left_inj (finrank K (dotPerp S)),finrank_add_finrank_dotPerp,
    add_comm,finrank_add_finrank_dotPerp]
lemma dotPerp_injective:Injective (dotPerp (R:= K) (n:= n)) :=
  Function.Involutive.injective dotPerp_dotPerp
lemma dotPerp_le_iff {S T:Submodule K (n→ K)} :
    dotPerp S ≤ dotPerp T ↔ T ≤ S:= by rw [le_dotPerp,dotPerp_dotPerp]
lemma dotPerp_inf (S T:Submodule K (n→ K)) :
    dotPerp (S ⊓ T) = dotPerp S ⊔ dotPerp T:= by
  apply dotPerp_injective
  rw [dotPerp_dotPerp,dotPerp_sup,dotPerp_dotPerp,dotPerp_dotPerp]
lemma dotPerp_iInf {ι:Sort*} (S:ι→ Submodule K (n→ K)) :
    dotPerp (⨅ i,S i) = ⨆ i,dotPerp (S i):= by
  apply dotPerp_injective
  simp only [dotPerp_iSup,dotPerp_dotPerp]
lemma dotPerp_comap (S:Submodule K (m→ K)) (A:Matrix m n K) :
    dotPerp (S.comap A.mulVecLin) = (dotPerp S).map Aᵀ.mulVecLin:= by
  apply dotPerp_injective
  rw [dotPerp_dotPerp,dotPerp_map,dotPerp_dotPerp,transpose_transpose]
lemma dotPerp_ker (A:Matrix m n K) :
    dotPerp A.mulVecLin.ker = Aᵀ.mulVecLin.range:= by
  apply dotPerp_injective
  rw [dotPerp_dotPerp,dotPerp_range,transpose_transpose]
lemma mat_ker_le_iff_exists_mul [Fintype l]
    {B:Matrix m n K} {C:Matrix l n K} :
    B.mulVecLin.ker ≤ C.mulVecLin.ker ↔ ∃ A:Matrix l m K,A * B = C:= by
  refine ⟨fun h => ?_,?_⟩
  · rw [← dotPerp_le_iff,dotPerp_ker,dotPerp_ker] at h
    obtain ⟨A,hA⟩:= mat_range_lift h
    exact ⟨Aᵀ,by simpa using congrArg transpose hA⟩
  · rintro ⟨A,rfl⟩
    exact mat_le_ker_mul ..
open Function (Exact)
lemma mat_exact_iff {A:Matrix m n R} {B:Matrix l m R} :
    Exact A.mulVec B.mulVec ↔ B.mulVecLin.ker = A.mulVecLin.range :=
  LinearMap.exact_iff (f:= A.mulVecLin) (g:= B.mulVecLin)
lemma mat_exact_mul {A:Matrix m n R} {B:Matrix l m R} (h:Exact A.mulVec B.mulVec) :
    B * A = 0 :=
  (mat_range_le_ker ..).mp (mat_exact_iff.mp h).ge
lemma mat_exact_transpose [Fintype l] {A:Matrix m n K} {B:Matrix l m K} :
    Exact Bᵀ.mulVec Aᵀ.mulVec ↔ Exact A.mulVec B.mulVec:= by
  rw [mat_exact_iff,mat_exact_iff,← dotPerp_range,← dotPerp_ker,
    dotPerp_injective.eq_iff,eq_comm]
end OAT.Groups
end
end

-- Groups.RSys.Rational
section
noncomputable section
namespace OAT.Groups
open Matrix
open scoped Kronecker
open Function (Injective Surjective)
open MatrixApprox
open Module (finrank)
variable {K:Type} [Field K] [Algebra K ℂ]
public class TwistSMul (X:Type) [HasSigma X] [SMul ℂ X]:Prop where
  twist_smul:∀ (σ:GalC) (c:ℂ) (x:X),twist σ (c • x) = (twist σ c) • twist σ x
export TwistSMul (twist_smul)
public instance:TwistSMul ℂ where
  twist_smul:= twist_mul
public instance {ι:Type} {X:ι→ Type} [∀ i,HasSigma (X i)] [∀ i,SMul ℂ (X i)]
    [∀ i,TwistSMul (X i)]:TwistSMul (∀ i,X i) where
  twist_smul σ c x:= funext fun i => twist_smul σ c (x i)
public instance {m n X:Type} [HasSigma X] [SMul ℂ X] [TwistSMul X] :
    TwistSMul (Matrix m n X) :=
  inferInstanceAs (TwistSMul (m→ n→ X))
lemma IsRationalPoint.csmul {X:Type} [HasSigma X] [SMul ℂ X] [TwistSMul X]
    {c:ℂ} {x:X} (hc:IsRationalPoint K c) (hx:IsRationalPoint K x) :
    IsRationalPoint K (c • x):= by
  intro σ h
  rw [twist_smul,hc σ h,hx σ h]
section
variable {X:Type} [HasSigma X] [AddCommMonoid X] [Module ℂ X] [TwistAdd X] [TwistSMul X]
local instance _linst_of_ringEquiv.{_su0,_su1} {R₁:Type _su0} {R₂:Type _su1} [Semiring R₁] [Semiring R₂] (e:R₁ ≃+* R₂):RingHomInvPair (e:R₁ →+* R₂) (e.symm:R₂ →+* R₁):= RingHomInvPair.of_ringEquiv e
local instance _linst_of_ringEquiv_symm.{_su0,_su1} {R₁:Type _su0} {R₂:Type _su1} [Semiring R₁] [Semiring R₂] (e:R₁ ≃+* R₂):RingHomInvPair (e.symm:R₂ →+* R₁) (e:R₁ →+* R₂):= RingHomInvPair.of_ringEquiv_symm e
public def twistSemiLinear (σ:GalC):X ≃ₛₗ[(σ:ℂ →+* ℂ)] X where
  __:= twistAddEquiv σ
  map_smul':= twist_smul σ
lemma twistSemiLinear_apply (σ:GalC) (x:X) :
    twistSemiLinear σ x = twist σ x:= rfl
public def twistSub (σ:GalC):Submodule ℂ X ≃o Submodule ℂ X :=
  Submodule.orderIsoMapComap (twistSemiLinear σ)
variable (σ:GalC) (S:Submodule ℂ X)
lemma coe_twistSub:(twistSub σ S:Set X) = twist σ '' SetLike.coe S:= rfl
lemma mem_twistSub {x:X} :
    x ∈ twistSub σ S ↔ twist σ.symm x ∈ S :=
  Submodule.mem_map_equiv (e:= twistSemiLinear σ) S
lemma twist_mem_twistSub {x:X} :
    twist σ x ∈ twistSub σ S ↔ x ∈ S:= by rw [mem_twistSub,twist_symm_twist]
lemma symm_twistSub:(twistSub (X:= X) σ).symm = twistSub σ.symm :=
  OrderIso.ext (funext fun S => Submodule.ext fun _ => (mem_twistSub σ.symm S).symm)
lemma twistSub_trans (σ τ:GalC) (S:Submodule ℂ X) :
    twistSub (σ.trans τ) S = twistSub τ (twistSub σ S):= by
  apply SetLike.coe_injective
  rw [coe_twistSub,coe_twistSub,coe_twistSub,Set.image_image,
    funext (twist_trans σ τ:∀ x:X,_)]
lemma twistSub_span (s:Set X) :
    twistSub σ (Submodule.span ℂ s) = Submodule.span ℂ (twist σ '' s) :=
  Submodule.map_span (twistSemiLinear σ).toLinearMap _
variable {σ S}
lemma DefinedOver.twistSub_eq (h:DefinedOver K (SetLike.coe S)) (hσ:Fixes σ K) :
    twistSub σ S = S :=
  SetLike.coe_injective ((coe_twistSub σ S).trans (h.image_twist hσ))
lemma definedOver_iff_twistSub :
    DefinedOver K (SetLike.coe S) ↔ ∀ σ,Fixes σ K→ twistSub σ S = S:= by
  refine ⟨fun h _ hσ => h.twistSub_eq hσ,fun h σ hσ x hx => ?_⟩
  change twist σ x ∈ S
  rw [← h σ hσ,twist_mem_twistSub]
  exact hx
lemma DefinedOver.sub_span {s:Set X} (hs:DefinedOver K s) :
    DefinedOver K (SetLike.coe (Submodule.span ℂ s)):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_span,hs.image_twist hσ]
lemma IsRationalPoint.definedOver_span {x:X} (hx:IsRationalPoint K x) :
    DefinedOver K (SetLike.coe (ℂ ∙ x)) :=
  (definedOver_singleton_iff.mpr hx).sub_span
lemma definedOver_sub_top :
    DefinedOver K (SetLike.coe (⊤:Submodule ℂ X)) :=
  definedOver_iff_twistSub.mpr fun _ _ => map_top _
lemma definedOver_sub_bot :
    DefinedOver K (SetLike.coe (⊥:Submodule ℂ X)) :=
  definedOver_iff_twistSub.mpr fun _ _ => map_bot _
lemma DefinedOver.sub_sup {T:Submodule ℂ X}
    (h:DefinedOver K (SetLike.coe S)) (h':DefinedOver K (SetLike.coe T)) :
    DefinedOver K (SetLike.coe (S ⊔ T)):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_sup,h.twistSub_eq hσ,h'.twistSub_eq hσ]
lemma DefinedOver.sub_iSup {ι:Sort*} {U:ι→ Submodule ℂ X}
    (h:∀ i,DefinedOver K (SetLike.coe (U i))) :
    DefinedOver K (SetLike.coe (⨆ i,U i)):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_iSup]
  exact iSup_congr fun i => (h i).twistSub_eq hσ
lemma DefinedOver.sub_inf {T:Submodule ℂ X}
    (h:DefinedOver K (SetLike.coe S)) (h':DefinedOver K (SetLike.coe T)) :
    DefinedOver K (SetLike.coe (S ⊓ T)):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_inf,h.twistSub_eq hσ,h'.twistSub_eq hσ]
lemma DefinedOver.sub_iInf {ι:Sort*} {U:ι→ Submodule ℂ X}
    (h:∀ i,DefinedOver K (SetLike.coe (U i))) :
    DefinedOver K (SetLike.coe (⨅ i,U i)):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [map_iInf]
  exact iInf_congr fun i => (h i).twistSub_eq hσ
end
variable {l m n p:Type}
lemma twist_basisMap (σ:GalC) (f:n→ m) :
    twist σ (basisMap ℂ f) = basisMap ℂ f :=
  basisMap_map ℂ f σ
lemma isRationalPoint_basisMap (f:n→ m) :
    IsRationalPoint K (basisMap ℂ f) :=
  fun σ _ => twist_basisMap σ f
lemma twist_kronecker (σ:GalC) (A:Matrix m n ℂ) (B:Matrix l p ℂ) :
    twist σ (A ⊗ₖ B) = twist σ A ⊗ₖ twist σ B:= by
  ext
  exact map_mul σ _ _
lemma twist_vecTensor (σ:GalC) (v:n→ ℂ) (w:m→ ℂ) :
    twist σ (vecTensor v w) = vecTensor (twist σ v) (twist σ w) :=
  funext fun _ => map_mul σ _ _
lemma twist_fromRows (σ:GalC) (A:Matrix m n ℂ) (B:Matrix l n ℂ) :
    twist σ (fromRows A B) = fromRows (twist σ A) (twist σ B) :=
  fromRows_map A B σ
lemma twist_fromCols (σ:GalC) (A:Matrix m n ℂ) (B:Matrix m p ℂ) :
    twist σ (fromCols A B) = fromCols (twist σ A) (twist σ B) :=
  fromCols_map A B σ
lemma twist_submatrix (σ:GalC) (A:Matrix m n ℂ) (f:l→ m) (g:p→ n) :
    twist σ (A.submatrix f g) = (twist σ A).submatrix f g:= rfl
namespace IsRationalPoint
variable {A:Matrix m n ℂ}
lemma mat_mul [Fintype n] {B:Matrix n p ℂ} (h:IsRationalPoint K A)
    (h':IsRationalPoint K B):IsRationalPoint K (A * B):= by
  intro σ hσ
  rw [twist_matrix_mul,h σ hσ,h' σ hσ]
lemma mulVec [Fintype n] {B:n→ ℂ} (h:IsRationalPoint K A)
    (h':IsRationalPoint K B):IsRationalPoint K (A *ᵥ B):= by
  intro σ hσ
  rw [twist_matrix_mulVec,h σ hσ,h' σ hσ]
lemma kronecker {B:Matrix l p ℂ} (h:IsRationalPoint K A)
    (h':IsRationalPoint K B):IsRationalPoint K (A ⊗ₖ B):= by
  intro σ hσ
  rw [twist_kronecker,h σ hσ,h' σ hσ]
lemma fromRows {B:Matrix l n ℂ} (h:IsRationalPoint K A)
    (h':IsRationalPoint K B):IsRationalPoint K (fromRows A B):= by
  intro σ hσ
  rw [twist_fromRows,h σ hσ,h' σ hσ]
lemma fromCols {B:Matrix m p ℂ} (h:IsRationalPoint K A)
    (h':IsRationalPoint K B):IsRationalPoint K (fromCols A B):= by
  intro σ hσ
  rw [twist_fromCols,h σ hσ,h' σ hσ]
lemma fromBlocks {B:Matrix m p ℂ} {C:Matrix l n ℂ} {D:Matrix l p ℂ}
    (hA:IsRationalPoint K A) (hB:IsRationalPoint K B)
    (hC:IsRationalPoint K C) (hD:IsRationalPoint K D) :
    IsRationalPoint K (fromBlocks A B C D):= by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (hA.fromCols hB).fromRows (hC.fromCols hD)
lemma transpose (h:IsRationalPoint K A):IsRationalPoint K Aᵀ:= by
  intro σ hσ
  rw [twist_matrix_transpose,h σ hσ]
lemma submatrix (h:IsRationalPoint K A) (f:l→ m) (g:p→ n) :
    IsRationalPoint K (A.submatrix f g):= by
  intro σ hσ
  rw [twist_submatrix,h σ hσ]
lemma col (h:IsRationalPoint K A) (j:n):IsRationalPoint K (A.col j) :=
  isRationalPoint_pi_iff.mpr fun i => isRationalPoint_matrix_iff.mp h i j
lemma vecTensor {v:n→ ℂ} {w:m→ ℂ}
    (h:IsRationalPoint K v) (h':IsRationalPoint K w) :
    IsRationalPoint K (vecTensor v w):= by
  intro σ hσ
  rw [twist_vecTensor,h σ hσ,h' σ hσ]
lemma gl_val [Fintype n] [DecidableEq n] {g:GL n ℂ} (h:IsRationalPoint K g) :
    IsRationalPoint K g.val :=
  isRationalPoint_gl_iff.mp h
lemma mat_cancel_left [Fintype n] {B:Matrix n p ℂ}
    (hA:IsRationalPoint K A) (hi:Injective A.mulVec)
    (h:IsRationalPoint K (A * B)):IsRationalPoint K B:= by
  intro σ hσ
  specialize h σ hσ
  rw [twist_matrix_mul,hA σ hσ] at h
  exact Groups.mat_cancel_left hi h
lemma mat_cancel_right [Fintype n] [Fintype m] {B:Matrix l m ℂ}
    (hA:IsRationalPoint K A) (hs:Surjective A.mulVec)
    (h:IsRationalPoint K (B * A)):IsRationalPoint K B:= by
  intro σ hσ
  specialize h σ hσ
  rw [twist_matrix_mul,hA σ hσ] at h
  exact Groups.mat_cancel_right hs h
end IsRationalPoint
variable [Fintype n]
lemma twistSub_map (σ:GalC) (A:Matrix m n ℂ) (S:Submodule ℂ (n→ ℂ)) :
    twistSub σ (S.map A.mulVecLin) =
      (twistSub σ S).map (twist σ A).mulVecLin:= by
  apply SetLike.coe_injective
  rw [coe_twistSub,Submodule.map_coe,Submodule.map_coe,coe_twistSub,
    Set.image_image,Set.image_image]
  exact congrArg (· '' (SetLike.coe S)) (funext (twist_matrix_mulVec σ A))
lemma twistSub_comap (σ:GalC) (A:Matrix m n ℂ) (S:Submodule ℂ (m→ ℂ)) :
    twistSub σ (S.comap A.mulVecLin) =
      (twistSub σ S).comap (twist σ A).mulVecLin:= by
  ext
  rw [mem_twistSub,Submodule.mem_comap,Submodule.mem_comap,mem_twistSub,
    mulVecLin_apply,mulVecLin_apply,twist_matrix_mulVec,twist_symm_twist]
lemma twistSub_range (σ:GalC) (A:Matrix m n ℂ) :
    twistSub σ A.mulVecLin.range = (twist σ A).mulVecLin.range:= by
  rw [← Submodule.map_top,twistSub_map,map_top,Submodule.map_top]
lemma twistSub_ker (σ:GalC) (A:Matrix m n ℂ) :
    twistSub σ A.mulVecLin.ker = (twist σ A).mulVecLin.ker:= by
  rw [← Submodule.comap_bot,twistSub_comap,map_bot,Submodule.comap_bot]
lemma twistSub_glSub [DecidableEq n] (σ:GalC) (g:GL n ℂ) (S:Submodule ℂ (n→ ℂ)) :
    twistSub σ (glSub g S) = glSub (twist σ g) (twistSub σ S) :=
  twistSub_map ..
lemma twistSub_dotPerp (σ:GalC) (S:Submodule ℂ (n→ ℂ)) :
    twistSub σ (dotPerp S) = dotPerp (twistSub σ S):= by
  obtain ⟨A,_,h⟩:= exists_minj_range S (Fintype.card_fin _).symm
  rw [← h,twistSub_range,dotPerp_range,dotPerp_range,twistSub_ker,
    twist_matrix_transpose]
variable {S:Submodule ℂ (n→ ℂ)} {T:Submodule ℂ (m→ ℂ)} {A:Matrix m n ℂ}
lemma matStable_twist_iff {B:Matrix n n ℂ} (σ:GalC) :
    MatStable (twist σ B) (twistSub σ S) ↔ MatStable B S:= by
  rw [matStable_iff_map_le,matStable_iff_map_le,← twistSub_map,OrderIso.le_iff_le]
lemma MatStable.twist {B:Matrix n n ℂ} (h:MatStable B S) (σ:GalC) :
    MatStable (twist σ B) (twistSub σ S) :=
  (matStable_twist_iff σ).mpr h
lemma DefinedOver.mat_map (h:DefinedOver K (SetLike.coe S)) (hA:IsRationalPoint K A) :
    DefinedOver K (SetLike.coe (S.map A.mulVecLin)):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_map,h.twistSub_eq hσ,hA σ hσ]
lemma DefinedOver.mat_comap (h:DefinedOver K (SetLike.coe T)) (hA:IsRationalPoint K A) :
    DefinedOver K (SetLike.coe (T.comap A.mulVecLin)):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_comap,h.twistSub_eq hσ,hA σ hσ]
lemma IsRationalPoint.definedOver_range (h:IsRationalPoint K A) :
    DefinedOver K (SetLike.coe A.mulVecLin.range):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_range,h σ hσ]
lemma IsRationalPoint.definedOver_ker (h:IsRationalPoint K A) :
    DefinedOver K (SetLike.coe A.mulVecLin.ker):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_ker,h σ hσ]
lemma DefinedOver.dotPerp (h:DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (dotPerp S)):= by
  rw [definedOver_iff_twistSub]
  intro σ hσ
  rw [twistSub_dotPerp,h.twistSub_eq hσ]
variable [Fintype m]
lemma DefinedOver.exists_mat_pivot [DecidableEq m]
    (h:DefinedOver K (SetLike.coe S)) (hd:finrank ℂ S = Fintype.card m) :
    ∃ (A:Matrix n m ℂ) (f:m ↪ n),IsRationalPoint K A ∧
      Injective A.mulVec ∧ A.mulVecLin.range = S ∧ A.submatrix f id = 1:= by
  obtain ⟨A,f,hi,rfl,he⟩:= Groups.exists_mat_pivot S hd
  refine ⟨A,f,?_,hi,rfl,he⟩
  intro σ hσ
  apply mat_pivot_unique _ he
  · rw [← twistSub_range,h.twistSub_eq hσ]
  · rw [← twist_submatrix,he,twist_one]
lemma DefinedOver.exists_minj_range
    (h:DefinedOver K (SetLike.coe S)) (hd:finrank ℂ S = Fintype.card m) :
    ∃ A:Matrix n m ℂ,IsRationalPoint K A ∧ Injective A.mulVec ∧ A.mulVecLin.range = S:= by
  classical
  obtain ⟨A,_,hr,hi,he,_⟩:= h.exists_mat_pivot hd
  exact ⟨A,hr,hi,he⟩
lemma DefinedOver.exists_msurj_ker (h:DefinedOver K (SetLike.coe S))
    (hd:finrank ℂ (Groups.dotPerp S) = Fintype.card m) :
    ∃ A:Matrix m n ℂ,IsRationalPoint K A ∧ Surjective A.mulVec ∧ A.mulVecLin.ker = S:= by
  obtain ⟨A,hr,hi,he⟩:= h.dotPerp.exists_minj_range hd
  refine ⟨Aᵀ,hr.transpose,msurj_transpose.mpr hi,?_⟩
  rw [← dotPerp_range,he,dotPerp_dotPerp]
lemma DefinedOver.span_rat (h:DefinedOver K (SetLike.coe S)) :
    Submodule.span ℂ {v | v ∈ S ∧ IsRationalPoint K v} = S:= by
  obtain ⟨A,hr,_,he⟩:= h.exists_minj_range (Fintype.card_fin _).symm
  rw [← he]
  exact le_antisymm (Submodule.span_le.mpr fun _ hv => hv.1)
    ((mat_range_le A).mpr fun j => Submodule.subset_span ⟨mat_col_mem_range A j,hr.col j⟩)
lemma definedOver_iff_span_rat :
    DefinedOver K (SetLike.coe S) ↔
      Submodule.span ℂ {v | v ∈ S ∧ IsRationalPoint K v} = S:= by
  refine ⟨DefinedOver.span_rat,fun h => ?_⟩
  rw [← h]
  exact (DefinedOver.of_isRationalPoint (fun _ hv => hv.2)).sub_span
lemma DefinedOver.le_of_rat (h:DefinedOver K (SetLike.coe S))
    {U:Submodule ℂ (n→ ℂ)}
    (h':∀ v ∈ S,IsRationalPoint K v→ v ∈ U) :
    S ≤ U:= by
  rw [← h.span_rat,Submodule.span_le]
  exact fun _ hv => h' _ hv.1 hv.2
lemma DefinedOver.span_rat_of_range
    {X:Type} [HasSigma X] [AddCommMonoid X] [Module ℂ X]
    {U:Submodule ℂ X} (h:DefinedOver K (SetLike.coe U))
    (f:(n→ ℂ) →ₗ[ℂ] X) (hf:EquivariantOver K f) (hu:U ≤ f.range) :
    Submodule.span ℂ {x | x ∈ U ∧ IsRationalPoint K x} = U:= by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) ?_
  have hc:DefinedOver K (SetLike.coe (U.comap f)):= h.preimage hf
  apply (Submodule.map_comap_eq_self hu).ge.trans
  rw [Submodule.map_le_iff_le_comap]
  exact hc.le_of_rat fun _ hv hr => Submodule.subset_span ⟨hv,hr.map hf⟩
lemma DefinedOver.span_rat_matrix {U:Submodule ℂ (Matrix m n ℂ)}
    (h:DefinedOver K (SetLike.coe U)) :
    Submodule.span ℂ {x | x ∈ U ∧ IsRationalPoint K x} = U:= by
  let f:(m × n→ ℂ) →ₗ[ℂ] Matrix m n ℂ :=
    { toFun:= fun v => of fun i j => v (i,j)
      map_add':= fun _ _ => rfl
      map_smul':= fun _ _ => rfl }
  exact h.span_rat_of_range f (fun _ _ _ => rfl)
    (fun M _ => ⟨fun ij => M ij.1 ij.2,rfl⟩)
end OAT.Groups
end
end

-- Groups.RSys.Reindex
section
section
noncomputable section
namespace OAT.Groups
open Matrix
section gl
variable {R n m k n' m':Type*} [CommRing R]
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
variable (x:GL n R) (y:GL m R) (z:GL k R)
variable (e:n ≃ n') (f:m ≃ m')
@[simp] lemma glReindex_refl:glReindex (Equiv.refl _) x = x:= rfl
lemma glReindex_trans (g:n' ≃ k) :
    glReindex (e.trans g) x = glReindex g (glReindex e x):= rfl
@[simp] lemma glReindex_symm_apply (e:n ≃ n') :
    glReindex e.symm (glReindex e x) = x :=
  (glReindex e).symm_apply_apply _
@[simp] lemma glReindex_apply_symm (e:n' ≃ n) :
    glReindex e (glReindex e.symm x) = x :=
  (glReindex e).apply_symm_apply _
lemma glReindex_sumCongr :
    glReindex (Equiv.sumCongr e f) (glSum (x,y)) =
      glSum (glReindex e x,glReindex f y):= by
  ext i j
  cases i <;> cases j <;> rfl
lemma glReindex_sumComm :
    glReindex (Equiv.sumComm n m) (glSum (x,y)) = glSum (y,x):= by
  ext i j
  cases i <;> cases j <;> rfl
lemma glReindex_sumAssoc :
    glReindex (Equiv.sumAssoc n m k) (glSum (glSum (x,y),z)) =
      glSum (x,glSum (y,z)):= by
  ext i j
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> rfl
lemma glReindex_sumEmpty [IsEmpty m] :
    glReindex (Equiv.sumEmpty n m) (glSum (x,y)) = x:= rfl
lemma glReindex_emptySum [IsEmpty n] :
    glReindex (Equiv.emptySum n m) (glSum (x,y)) = y:= rfl
lemma glReindex_prodCongr :
    glReindex (Equiv.prodCongr e f) (glTens (x,y)) =
      glTens (glReindex e x,glReindex f y):= rfl
lemma glReindex_prodComm :
    glReindex (Equiv.prodComm n m) (glTens (x,y)) = glTens (y,x):= by
  ext ⟨i',i⟩ ⟨j',j⟩
  exact _root_.mul_comm (x.val i j) (y.val i' j')
lemma glReindex_prodAssoc :
    glReindex (Equiv.prodAssoc n m k) (glTens (glTens (x,y),z)) =
      glTens (x,glTens (y,z)):= by
  ext ⟨i,i',i''⟩ ⟨j,j',j''⟩
  exact _root_.mul_assoc (x.val i j) (y.val i' j') (z.val i'' j'')
lemma glReindex_prodPUnit :
    glReindex (Equiv.prodPUnit n) (glTens (x,(1:GL PUnit R))) = x:= by
  ext i j
  simp
lemma glReindex_punitProd :
    glReindex (Equiv.punitProd n) (glTens ((1:GL PUnit R),x)) = x:= by
  ext i j
  simp
lemma glReindex_sumProdDistrib :
    glReindex (Equiv.sumProdDistrib n m k) (glTens (glSum (x,y),z)) =
      glSum (glTens (x,z),glTens (y,z)):= by
  ext i j
  cases i <;> cases j <;> simp
lemma glReindex_prodSumDistrib :
    glReindex (Equiv.prodSumDistrib n m k) (glTens (x,glSum (y,z))) =
      glSum (glTens (x,y),glTens (x,z)):= by
  ext i j
  cases i <;> cases j <;> simp
lemma glReindex_glDual:glReindex e (glDual x) = glDual (glReindex e x):= rfl
lemma glDual_glSum:glDual (glSum (x,y)) = glSum (glDual x,glDual y):= by
  ext i j
  cases i <;> cases j <;> rfl
lemma glDual_glTens:glDual (glTens (x,y)) = glTens (glDual x,glDual y):= rfl
end gl
variable {n m k n' m':Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable [DecidableEq n'] [Fintype n'] [DecidableEq m'] [Fintype m']
namespace TensorExpr
public def idxCongr (e:n ≃ n') (u:TensorExpr):u.idx n ≃ u.idx n' :=
  TensorExpr.rec (motive:= fun v => v.idx n ≃ v.idx n')
    e (.refl Unit) (fun _ _ i j => .sumCongr i j) (fun _ _ i j => .prodCongr i j)
      (fun _ i => i) u
lemma glReindex_eval {R:Type*} [CommRing R] (x:GL n R) (e:n ≃ n') (u:TensorExpr) :
    glReindex (u.idxCongr e) (u.eval x) = u.eval (glReindex e x):= by
  induction u with
  | x => rfl
  | one => rfl
  | plus u v ih jh =>
    rw [eval_plus,eval_plus,← ih,← jh]
    exact glReindex_sumCongr ..
  | tens u v ih jh =>
    rw [eval_tens,eval_tens,← ih,← jh]
    exact glReindex_prodCongr ..
  | dual u ih => rw [eval_dual,eval_dual,← ih]; rfl
end TensorExpr
namespace RSys
variable {K:IntermediateField ℚ ℂ} {I:Type*}
variable (X:RSys K I n) (Y:RSys K I m) (Z:RSys K I k)
variable (e:n ≃ n') (f:m ≃ m')
@[simp] lemma reindex_refl:X.reindex (.refl _) = X:= rfl
lemma reindex_trans (g:n' ≃ k):X.reindex (e.trans g) = (X.reindex e).reindex g:= rfl
@[simp] lemma reindex_reindex_symm:(X.reindex e).reindex e.symm = X:= by
  rw [← reindex_trans,Equiv.self_trans_symm,reindex_refl]
@[simp] lemma reindex_symm_reindex (e:n' ≃ n) :
    (X.reindex e.symm).reindex e = X :=
  X.reindex_reindex_symm e.symm
lemma reindex_eq_iff_eq_reindex_symm (e:n ≃ m) :
    X.reindex e = Y ↔ X = Y.reindex e.symm :=
  ⟨fun h => by rw [← h,reindex_reindex_symm],fun h => by rw [h,reindex_symm_reindex]⟩
lemma reindex_sumCongr :
    (X.sum Y).reindex (Equiv.sumCongr e f) = (X.reindex e).sum (Y.reindex f) :=
  RSys.ext (glReindex_sumCongr ..) (funext fun _ => glReindex_sumCongr ..)
lemma reindex_sumComm :
    (X.sum Y).reindex (Equiv.sumComm n m) = Y.sum X :=
  RSys.ext (glReindex_sumComm ..) (funext fun _ => glReindex_sumComm ..)
lemma reindex_sumAssoc :
    ((X.sum Y).sum Z).reindex (Equiv.sumAssoc n m k) = X.sum (Y.sum Z) :=
  RSys.ext (glReindex_sumAssoc ..) (funext fun _ => glReindex_sumAssoc ..)
lemma reindex_sumEmpty [IsEmpty m] :
    (X.sum Y).reindex (Equiv.sumEmpty n m) = X :=
  RSys.ext (glReindex_sumEmpty ..) (funext fun _ => glReindex_sumEmpty ..)
lemma reindex_emptySum [IsEmpty n] :
    (X.sum Y).reindex (Equiv.emptySum n m) = Y :=
  RSys.ext (glReindex_emptySum ..) (funext fun _ => glReindex_emptySum ..)
lemma reindex_prodCongr :
    (X.tens Y).reindex (Equiv.prodCongr e f) = (X.reindex e).tens (Y.reindex f) :=
  RSys.ext (glReindex_prodCongr ..) (funext fun _ => glReindex_prodCongr ..)
lemma reindex_prodComm :
    (X.tens Y).reindex (Equiv.prodComm n m) = Y.tens X :=
  RSys.ext (glReindex_prodComm ..) (funext fun _ => glReindex_prodComm ..)
lemma reindex_prodAssoc :
    ((X.tens Y).tens Z).reindex (Equiv.prodAssoc n m k) = X.tens (Y.tens Z) :=
  RSys.ext (glReindex_prodAssoc ..) (funext fun _ => glReindex_prodAssoc ..)
lemma reindex_prodPUnit :
    (X.tens (unit K I)).reindex (Equiv.prodPUnit n) = X :=
  RSys.ext (glReindex_prodPUnit ..) (funext fun _ => glReindex_prodPUnit ..)
lemma reindex_punitProd :
    ((unit K I).tens X).reindex (Equiv.punitProd n) = X :=
  RSys.ext (glReindex_punitProd ..) (funext fun _ => glReindex_punitProd ..)
lemma reindex_sumProdDistrib :
    ((X.sum Y).tens Z).reindex (Equiv.sumProdDistrib n m k) = (X.tens Z).sum (Y.tens Z) :=
  RSys.ext (glReindex_sumProdDistrib ..) (funext fun _ => glReindex_sumProdDistrib ..)
lemma reindex_prodSumDistrib :
    (X.tens (Y.sum Z)).reindex (Equiv.prodSumDistrib n m k) = (X.tens Y).sum (X.tens Z) :=
  RSys.ext (glReindex_prodSumDistrib ..) (funext fun _ => glReindex_prodSumDistrib ..)
lemma reindex_dual :
    X.dual.reindex e = (X.reindex e).dual:= rfl
lemma reindex_eval (u:TensorExpr) :
    (X.eval u).reindex (u.idxCongr e) = (X.reindex e).eval u :=
  RSys.ext (u.glReindex_eval ..) (funext fun _ => u.glReindex_eval ..)
lemma reindex_changeFrames (b d) :
    (X.changeFrames b d).reindex e =
      (X.reindex e).changeFrames (glReindex e b) (glReindex e d):= by
  simp [RSys.ext_iff,funext_iff]
@[simp] lemma reindex_trivialSys :
    (trivialSys K I n).reindex e = trivialSys K I n':= by
  simp [RSys.ext_iff,funext_iff]
@[simp] lemma dual_dual:X.dual.dual = X:= rfl
@[simp] lemma dual_unit:(unit K I).dual = unit K I:= by
  simp [RSys.ext_iff,funext_iff]
lemma dual_sum:(X.sum Y).dual = X.dual.sum Y.dual :=
  RSys.ext (glDual_glSum ..) (funext fun _ => glDual_glSum ..)
lemma dual_tens:(X.tens Y).dual = X.dual.tens Y.dual:= rfl
@[simp] lemma dual_trivialSys :
    (trivialSys K I n).dual = trivialSys K I n:= by
  simp [RSys.ext_iff,funext_iff]
lemma dual_eval (u:TensorExpr) :
    (X.eval u).dual = X.dual.eval u:= by
  induction u with
  | x => rfl
  | one => exact dual_unit
  | plus _ _ ih jh => rw [eval_plus,dual_sum,ih,jh,eval_plus]
  | tens _ _ ih jh => rw [eval_tens,dual_tens,ih,jh,eval_tens]
  | dual _ ih => rw [eval_dual,ih,eval_dual]
open MatrixApprox
lemma dR_reindex :
    X.dR (X.reindex e) (basisMap ℂ e) = basisMap ℂ e:= by
  rw [dR,reindex_P,gl_mul_inv_eq,msq_glReindex]
lemma isHom_reindex:X.IsHom (X.reindex e) (basisMap ℂ e) where
  rat:= fun σ _ => basisMap_map ℂ e σ
  rat_dR:= by
    rw [dR_reindex]
    exact fun σ _ => basisMap_map ℂ e σ
  comm _:= msq_glReindex ..
lemma reindex_dR (g:Matrix m n ℂ) :
    (X.reindex e).dR (Y.reindex f) (Matrix.reindex f e g) =
      Matrix.reindex f e (X.dR Y g):= by
  simp [dR]
variable {X Y} in
lemma IsHom.reindex {g:Matrix m n ℂ} (h:X.IsHom Y g) :
    (X.reindex e).IsHom (Y.reindex f) (Matrix.reindex f e g) where
  rat σ hσ:= congrArg (Matrix.reindex f e) (h.rat σ hσ)
  rat_dR:= by
    rw [reindex_dR]
    exact fun σ hσ => congrArg (Matrix.reindex f e) (h.rat_dR σ hσ)
  comm i:= by simp [h.comm]
lemma reindex_subquotient:(X.reindex e).Subquotient X :=
  ⟨.of n,X,_,_,X.isHom_reindex (.refl n),(mbij_basisMap _).1,
    X.isHom_reindex e,(mbij_basisMap _).2⟩
lemma subquotient_reindex:X.Subquotient (X.reindex e):= by
  simpa using (X.reindex e).reindex_subquotient e.symm
variable {p:Pred K I}
lemma Pred.TensorClosed.reindex (h:p.TensorClosed) {X:RSys K I n} (hx:p X)
    (e:n ≃ n'):p (X.reindex e) :=
  h.subquotient hx (X.reindex_subquotient e)
lemma Pred.TensorClosed.reindex_iff (h:p.TensorClosed) :
    p (X.reindex e) ↔ p X :=
  ⟨fun hx => h.subquotient hx (X.subquotient_reindex e),fun hx => h.reindex hx e⟩
end RSys
end OAT.Groups
end
end
end

-- Groups.RSys.Hom
section
noncomputable section
namespace OAT.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L:IntermediateField ℚ ℂ} {I J:Type*}
variable {n m l p:Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X:RSys K I n) (Y:RSys K I m) (Z:RSys K I l) (W:RSys K I p)
lemma dR_eq_iff {f d:Matrix m n ℂ} :
    X.dR Y f = d ↔ d * X.P.val = Y.P.val * f:= by
  rw [dR,gl_mul_inv_eq,eq_comm]
lemma dR_comm (f:Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f :=
  (X.dR_eq_iff Y).mp rfl
lemma dR_comm_inv (f:Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f :=
  msq_inv (X.dR_comm Y f)
lemma dR_add (f g:Matrix m n ℂ) :
    X.dR Y (f + g) = X.dR Y f + X.dR Y g:= by
  simp only [dR,Matrix.mul_add,Matrix.add_mul]
lemma dR_smul (c:ℂ) (f:Matrix m n ℂ) :
    X.dR Y (c • f) = c • X.dR Y f:= by
  simp only [dR,Matrix.mul_smul,Matrix.smul_mul]
public def dREquiv:Matrix m n ℂ ≃ₗ[ℂ] Matrix m n ℂ where
  toFun:= X.dR Y
  map_add':= X.dR_add Y
  map_smul':= X.dR_smul Y
  invFun:= fun d => (Y.P⁻¹).val * (d * X.P.val)
  left_inv f:= by simp only [dR_comm,gl_inv_mul_cancel_left]
  right_inv d:= by simp only [dR_eq_iff,gl_mul_inv_cancel_left]
lemma dR_injective:Injective (X.dR Y):= (X.dREquiv Y).injective
lemma dR_surjective:Surjective (X.dR Y):= (X.dREquiv Y).surjective
@[simp]
lemma dR_zero:X.dR Y 0 = 0:= map_zero (X.dREquiv Y)
lemma dR_neg (f:Matrix m n ℂ):X.dR Y (-f) = -X.dR Y f :=
  map_neg (X.dREquiv Y) f
lemma dR_sub (f g:Matrix m n ℂ) :
    X.dR Y (f - g) = X.dR Y f - X.dR Y g :=
  map_sub (X.dREquiv Y) f g
@[simp]
lemma dR_one:X.dR X 1 = 1 :=
  (X.dR_eq_iff X).mpr (msq_id _)
lemma dR_mul (g:Matrix l m ℂ) (f:Matrix m n ℂ) :
    X.dR Z (g * f) = Y.dR Z g * X.dR Y f :=
  (X.dR_eq_iff Z).mpr (msq_comp (Y.dR_comm Z g) (X.dR_comm Y f))
lemma minj_dR {f:Matrix m n ℂ} :
    Injective (X.dR Y f).mulVec ↔ Injective f.mulVec:= by
  rw [dR,minj_mul_iff_left (mbij_gl _),minj_mul_iff_right (minj_gl _)]
lemma msurj_dR {f:Matrix m n ℂ} :
    Surjective (X.dR Y f).mulVec ↔ Surjective f.mulVec:= by
  rw [dR,msurj_mul_iff_left (msurj_gl _),msurj_mul_iff_right (mbij_gl _)]
lemma mbij_dR {f:Matrix m n ℂ} :
    Bijective (X.dR Y f).mulVec ↔ Bijective f.mulVec :=
  and_congr (X.minj_dR Y) (X.msurj_dR Y)
lemma exact_dR {f:Matrix m n ℂ} {g:Matrix l m ℂ} :
    Exact (X.dR Y f).mulVec (Y.dR Z g).mulVec ↔ Exact f.mulVec g.mulVec:= by
  rw [mat_exact_iff,mat_exact_iff,← msq_glSub_range (X.dR_comm Y f),
    ← msq_glSub_ker (Y.dR_comm Z g),EmbeddingLike.apply_eq_iff_eq]
lemma dR_fromRows (f:Matrix m n ℂ) (g:Matrix l n ℂ) :
    X.dR (Y.sum Z) (fromRows f g) = fromRows (X.dR Y f) (X.dR Z g) :=
  (X.dR_eq_iff _).mpr (msq_fromRows (X.dR_comm Y f) (X.dR_comm Z g))
lemma dR_fromCols (f:Matrix l n ℂ) (g:Matrix l m ℂ) :
    (X.sum Y).dR Z (fromCols f g) = fromCols (X.dR Z f) (Y.dR Z g) :=
  (dR_eq_iff _ _).mpr (msq_fromCols (X.dR_comm Z f) (Y.dR_comm Z g))
lemma dR_fromBlocks (a:Matrix l n ℂ) (b:Matrix l m ℂ)
    (c:Matrix p n ℂ) (d:Matrix p m ℂ) :
    (X.sum Y).dR (Z.sum W) (fromBlocks a b c d) =
      fromBlocks (X.dR Z a) (Y.dR Z b) (X.dR W c) (Y.dR W d):= by
  rw [← fromRows_fromCols_eq_fromBlocks,dR_fromRows,dR_fromCols,dR_fromCols,
    fromRows_fromCols_eq_fromBlocks]
lemma dR_tens (f:Matrix m n ℂ) (g:Matrix p l ℂ) :
    (X.tens Z).dR (Y.tens W) (f ⊗ₖ g) = X.dR Y f ⊗ₖ Z.dR W g :=
  (dR_eq_iff _ _).mpr (msq_tens (X.dR_comm Y f) (Z.dR_comm W g))
lemma dR_dual (f:Matrix m n ℂ) :
    Y.dual.dR X.dual fᵀ = (X.dR Y f)ᵀ :=
  (dR_eq_iff _ _).mpr (msq_dual (X.dR_comm Y f))
lemma dR_changeFrames (b d:GL n ℂ) :
    X.dR (X.changeFrames b d) b.val = d.val:= by
  rw [dR_eq_iff,changeFrames_P,Units.val_mul,Units.val_mul,gl_inv_mul_cancel_right]
lemma twist_dR_eq_iff (σ:GalC) (f:Matrix m n ℂ) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * twist σ f:= by
  let d:= X.dR Y f
  have h:twist σ d * (twist σ X.P).val = (twist σ Y.P).val * twist σ f :=
    msq_map σ.toRingHom (X.dR_comm Y f)
  constructor
  · intro he
    change twist σ d = d at he
    rw [he] at h
    exact msq_mul (X.dR_comm_inv Y f) h
  · intro he
    apply mat_cancel_right (msurj_gl (twist σ X.P))
    refine h.trans (Eq.symm ?_)
    rw [← P_mul_jump,← P_mul_jump,Units.val_mul,Units.val_mul]
    exact msq_mul (X.dR_comm Y f) he
variable {X Y Z W} {f:Matrix m n ℂ}
lemma twist_dR_eq_iff_of_rat (hr:IsRationalPoint ℚ f) (σ:GalC) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * f:= by
  rw [twist_dR_eq_iff,hr σ (.rat σ)]
lemma IsHom.jump_comm (h:X.IsHom Y f) {σ:GalC} (hσ:Fixes σ K) :
    f * (X.jump σ).val = (Y.jump σ).val * f :=
  (twist_dR_eq_iff_of_rat h.rat σ).mp (h.rat_dR σ hσ)
lemma IsHom.gen_comm (h:X.IsHom Y f) (i:Gen K I) :
    f * (X.gen i).val = (Y.gen i).val * f:= by
  cases i with
  | inl i => exact h.comm i
  | inr σ => exact h.jump_comm σ.property
lemma isHom_iff_gen :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i,f * (X.gen i).val = (Y.gen i).val * f :=
  ⟨fun h => ⟨h.rat,h.gen_comm⟩,
    fun ⟨hr,h⟩ => ⟨hr,fun σ hσ => (twist_dR_eq_iff_of_rat hr σ).mpr (h (.inr ⟨σ,hσ⟩)),
      fun i => h (.inl i)⟩⟩
lemma IsHom.of_gen {U:RSys L J n} {V:RSys L J m}
    (h:U.IsHom V f)
    (h':∀ i,∃ j,X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.IsHom Y f:= by
  rw [isHom_iff_gen]
  refine ⟨h.rat,fun i => ?_⟩
  obtain ⟨j,hX,hY⟩:= h' i
  rw [hX,hY]
  exact h.gen_comm j
lemma IsHom.of_reads {U:RSys L J n} {V:RSys L J m}
    (h:U.IsHom V f) {r:Gen K I→ J} (hX:Reads r U X) (hY:Reads r V Y) :
    X.IsHom Y f :=
  h.of_gen fun i => ⟨.inl (r i),(hX.read i).symm,(hY.read i).symm⟩
lemma isHom_zero (X:RSys K I n) (Y:RSys K I m):X.IsHom Y 0 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_zero,fun _ => msq_zero ..⟩
lemma isHom_id (X:RSys K I n):X.IsHom X 1 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_one,fun _ => msq_id _⟩
lemma isHom_id_iff {U:RSys K I n} :
    X.IsHom U 1 ↔ ∀ i,X.gen i = U.gen i:= by
  simp only [isHom_iff_gen,isRationalPoint_one,true_and,Matrix.one_mul,Matrix.mul_one,
    Units.ext_iff]
lemma isHom_trivialSys_iff :
    (trivialSys K I n).IsHom (trivialSys K I m) f ↔ IsRationalPoint ℚ f:= by
  simp [isHom_iff_gen]
namespace IsHom
lemma comp {g:Matrix l m ℂ} (hg:Y.IsHom Z g) (hf:X.IsHom Y f) :
    X.IsHom Z (g * f) :=
  isHom_iff_gen.mpr ⟨hg.rat.mat_mul hf.rat,
    fun i => msq_comp (hg.gen_comm i) (hf.gen_comm i)⟩
lemma add {g:Matrix m n ℂ} (hf:X.IsHom Y f) (hg:X.IsHom Y g) :
    X.IsHom Y (f + g):= by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.add hg.rat,fun i => ?_⟩
  rw [Matrix.add_mul,hf.gen_comm,hg.gen_comm,Matrix.mul_add]
lemma csmul (hf:X.IsHom Y f) {c:ℂ} (hc:IsRationalPoint ℚ c) :
    X.IsHom Y (c • f):= by
  rw [isHom_iff_gen]
  refine ⟨hc.csmul hf.rat,fun i => ?_⟩
  rw [Matrix.smul_mul,hf.gen_comm,Matrix.mul_smul]
lemma smul (hf:X.IsHom Y f) (q:ℚ):X.IsHom Y (q • f):= by
  rw [← algebraMap_smul ℂ q f]
  exact hf.csmul (isRationalPoint_algebraMap _)
end IsHom
variable (X Y) in
public def homSpace:Submodule ℚ (Matrix m n ℂ) where
  carrier:= {f | X.IsHom Y f}
  zero_mem':= X.isHom_zero Y
  add_mem':= IsHom.add
  smul_mem' q _ h:= IsHom.smul h q
lemma mem_homSpace:f ∈ X.homSpace Y ↔ X.IsHom Y f:= .rfl
namespace IsHom
lemma neg (hf:X.IsHom Y f):X.IsHom Y (-f) :=
  (X.homSpace Y).neg_mem hf
lemma sub {g:Matrix m n ℂ} (hf:X.IsHom Y f) (hg:X.IsHom Y g) :
    X.IsHom Y (f - g) :=
  (X.homSpace Y).sub_mem hf hg
lemma finsetSum {ι:Type*} {s:Finset ι} {g:ι→ Matrix m n ℂ}
    (h:∀ i ∈ s,X.IsHom Y (g i)):X.IsHom Y (∑ i ∈ s,g i) :=
  (X.homSpace Y).sum_mem h
lemma fromRows {g:Matrix l n ℂ} (hf:X.IsHom Y f) (hg:X.IsHom Z g) :
    X.IsHom (Y.sum Z) (fromRows f g):= by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromRows hg.rat,fun i => ?_⟩
  rw [sum_gen,glSum_val]
  exact msq_fromRows (hf.gen_comm i) (hg.gen_comm i)
lemma fromCols {g:Matrix m l ℂ} (hf:X.IsHom Y f) (hg:Z.IsHom Y g) :
    (X.sum Z).IsHom Y (fromCols f g):= by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromCols hg.rat,fun i => ?_⟩
  rw [sum_gen,glSum_val]
  exact msq_fromCols (hf.gen_comm i) (hg.gen_comm i)
lemma fromBlocks {a:Matrix l n ℂ} {b:Matrix l m ℂ}
    {c:Matrix p n ℂ} {d:Matrix p m ℂ}
    (ha:X.IsHom Z a) (hb:Y.IsHom Z b) (hc:X.IsHom W c) (hd:Y.IsHom W d) :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d):= by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (ha.fromCols hb).fromRows (hc.fromCols hd)
lemma sum {g:Matrix p l ℂ} (hf:X.IsHom Y f) (hg:Z.IsHom W g) :
    (X.sum Z).IsHom (Y.sum W) (Matrix.fromBlocks f 0 0 g) :=
  hf.fromBlocks (isHom_zero ..) (isHom_zero ..) hg
lemma tens {g:Matrix p l ℂ} (hf:X.IsHom Y f) (hg:Z.IsHom W g) :
    (X.tens Z).IsHom (Y.tens W) (f ⊗ₖ g):= by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.kronecker hg.rat,fun i => ?_⟩
  rw [tens_gen,tens_gen,glTens_val,glTens_val]
  exact msq_tens (hf.gen_comm i) (hg.gen_comm i)
lemma dual (hf:X.IsHom Y f):Y.dual.IsHom X.dual fᵀ:= by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.transpose,fun i => ?_⟩
  rw [dual_gen,dual_gen]
  exact msq_dual (hf.gen_comm i)
end IsHom
lemma isHom_dual_iff:Y.dual.IsHom X.dual fᵀ ↔ X.IsHom Y f :=
  ⟨fun h => h.dual,fun h => h.dual⟩
lemma isHom_changeFrames_iff (b d:GL n ℂ) :
    X.IsHom (X.changeFrames b d) b.val ↔
      IsRationalPoint ℚ b ∧ IsRationalPoint K d:= by
  rw [isRationalPoint_gl_iff,isRationalPoint_gl_iff,← dR_changeFrames X b d]
  refine ⟨fun h => ⟨h.rat,h.rat_dR⟩,fun h => ⟨h.1,h.2,fun i => ?_⟩⟩
  rw [changeFrames_T,Units.val_mul,Units.val_mul,gl_inv_mul_cancel_right]
lemma isHom_changeFrames {b d:GL n ℂ}
    (hb:IsRationalPoint ℚ b) (hd:IsRationalPoint K d) :
    X.IsHom (X.changeFrames b d) b.val :=
  (isHom_changeFrames_iff ..).mpr ⟨hb,hd⟩
lemma IsHom.exists_changeFrames {U:RSys K I n} {b:GL n ℂ}
    (h:X.IsHom U b.val) :
    ∃ d,IsRationalPoint K d ∧ U = X.changeFrames b d:= by
  let d:= U.P * b * X.P⁻¹
  refine ⟨d,isRationalPoint_gl_iff.mpr h.rat_dR,RSys.ext ?_ (funext fun i => ?_)⟩
  · rw [changeFrames_P]
    exact (show U.P * b * X.P⁻¹ * X.P * b⁻¹ = U.P by
      rw [inv_mul_cancel_right,mul_inv_cancel_right]).symm
  · rw [changeFrames_T,Units.ext_iff,Units.val_mul,Units.val_mul,h.comm,
      gl_mul_inv_cancel_right]
namespace IsHom
lemma cancel_left {g:Matrix l m ℂ} (hg:Y.IsHom Z g)
    (hi:Injective g.mulVec) (h:X.IsHom Z (g * f)) :
    X.IsHom Y f :=
  isHom_iff_gen.mpr
    ⟨hg.rat.mat_cancel_left hi h.rat,
      fun i => msq_cancel_left (hg.gen_comm i) hi (h.gen_comm i)⟩
lemma cancel_right {g:Matrix l m ℂ} (hf:X.IsHom Y f)
    (hs:Surjective f.mulVec) (h:X.IsHom Z (g * f)) :
    Y.IsHom Z g :=
  isHom_iff_gen.mpr
    ⟨hf.rat.mat_cancel_right hs h.rat,
      fun i => msq_cancel_right (hf.gen_comm i) hs (h.gen_comm i)⟩
lemma exists_inverse (hf:X.IsHom Y f) (hb:Bijective f.mulVec) :
    ∃ g:Matrix n m ℂ,Y.IsHom X g ∧ g * f = 1 ∧ f * g = 1:= by
  obtain ⟨g,h1,h2⟩:= exists_mat_inverse hb
  exact ⟨g,hf.cancel_left hb.1 (h2.symm ▸ Y.isHom_id),h1,h2⟩
lemma inv {U:RSys K I n} {b:GL n ℂ} (h:X.IsHom U b.val) :
    U.IsHom X (b⁻¹).val :=
  h.cancel_left (minj_gl _) (by rw [Units.mul_inv]; exact U.isHom_id)
lemma lift {g:Matrix m l ℂ} (hf:X.IsHom Y f) (hi:Injective f.mulVec)
    (hg:Z.IsHom Y g) (h:g.mulVecLin.range ≤ f.mulVecLin.range) :
    ∃ r:Matrix n l ℂ,Z.IsHom X r ∧ f * r = g:= by
  obtain ⟨r,rfl⟩:= mat_range_lift h
  exact ⟨r,hf.cancel_left hi hg,rfl⟩
lemma desc {g:Matrix l n ℂ} (hf:X.IsHom Y f) (hs:Surjective f.mulVec)
    (hg:X.IsHom Z g) (h:f.mulVecLin.ker ≤ g.mulVecLin.ker) :
    ∃ r:Matrix l m ℂ,Y.IsHom Z r ∧ r * f = g:= by
  obtain ⟨r,rfl⟩:= mat_ker_desc hs h
  exact ⟨r,hf.cancel_right hs hg,rfl⟩
end IsHom
lemma Subquotient.of_mono_epi {p:Matrix l n ℂ}
    (hf:X.IsHom Y f) (hi:Injective f.mulVec)
    (hp:X.IsHom Z p) (hs:Surjective p.mulVec) :
    Z.Subquotient Y :=
  ⟨.of n,X,f,p,hf,hi,hp,hs⟩
lemma Subquotient.of_mono (hf:X.IsHom Y f) (hi:Injective f.mulVec) :
    X.Subquotient Y :=
  .of_mono_epi hf hi X.isHom_id msurj_one
lemma Subquotient.of_epi (hf:X.IsHom Y f) (hs:Surjective f.mulVec) :
    Y.Subquotient X :=
  .of_mono_epi X.isHom_id minj_one hf hs
lemma Subquotient.refl (X:RSys K I n):X.Subquotient X :=
  .of_mono X.isHom_id minj_one
lemma Subquotient.generatedBy (h:X.Subquotient Y):X.GeneratedBy Y :=
  ⟨.x,h⟩
lemma GeneratedBy.of_mono (hf:X.IsHom Y f) (hi:Injective f.mulVec) :
    X.GeneratedBy Y :=
  (Subquotient.of_mono hf hi).generatedBy
lemma GeneratedBy.of_epi (hf:X.IsHom Y f) (hs:Surjective f.mulVec) :
    Y.GeneratedBy X :=
  (Subquotient.of_epi hf hs).generatedBy
lemma GeneratedBy.refl (X:RSys K I n):X.GeneratedBy X :=
  (Subquotient.refl X).generatedBy
variable (X Y) in
public def Isomorphic:Prop :=
  ∃ f:Matrix m n ℂ,X.IsHom Y f ∧ Bijective f.mulVec
lemma IsHom.isomorphic (hf:X.IsHom Y f) (hb:Bijective f.mulVec):X.Isomorphic Y :=
  ⟨f,hf,hb⟩
namespace Isomorphic
lemma refl (X:RSys K I n):X.Isomorphic X:= X.isHom_id.isomorphic mbij_one
lemma symm (h:X.Isomorphic Y):Y.Isomorphic X:= by
  obtain ⟨f,hf,hb⟩:= h
  obtain ⟨g,hg,h1,h2⟩:= hf.exists_inverse hb
  exact hg.isomorphic ⟨minj_of_leftInverse h2,msurj_of_rightInverse h1⟩
lemma trans (h:X.Isomorphic Y) (h':Y.Isomorphic Z):X.Isomorphic Z:= by
  obtain ⟨_,hf,hf'⟩:= h
  obtain ⟨_,hg,hg'⟩:= h'
  exact (hg.comp hf).isomorphic (mbij_mul hg' hf')
lemma subquotient (h:X.Isomorphic Y):X.Subquotient Y:= by
  obtain ⟨_,hf,hb⟩:= h
  exact .of_mono hf hb.1
lemma gen_eq {U:RSys K I n} (h:∀ i,X.gen i = U.gen i) :
    X.Isomorphic U :=
  (isHom_id_iff.mpr h).isomorphic mbij_one
lemma sum (h:X.Isomorphic Y) (h':Z.Isomorphic W) :
    (X.sum Z).Isomorphic (Y.sum W):= by
  obtain ⟨_,hf,hf'⟩:= h
  obtain ⟨_,hg,hg'⟩:= h'
  exact (hf.sum hg).isomorphic (mbij_sum hf' hg')
lemma tens (h:X.Isomorphic Y) (h':Z.Isomorphic W) :
    (X.tens Z).Isomorphic (Y.tens W):= by
  obtain ⟨_,hf,hf'⟩:= h
  obtain ⟨_,hg,hg'⟩:= h'
  exact (hf.tens hg).isomorphic (mbij_kronecker hf' hg')
lemma dual (h:X.Isomorphic Y):X.dual.Isomorphic Y.dual:= by
  obtain ⟨_,hf,hi,hs⟩:= h.symm
  exact hf.dual.isomorphic ⟨minj_transpose.mpr hs,msurj_transpose.mpr hi⟩
lemma eval (h:X.Isomorphic Y) (e:TensorExpr) :
    (X.eval e).Isomorphic (Y.eval e):= by
  induction e with
  | x => exact h
  | one => exact Isomorphic.refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Isomorphic
lemma Subquotient.card_le (h:X.Subquotient Y) :
    Fintype.card n ≤ Fintype.card m:= by
  obtain ⟨_,_,i,p,_,hi,_,hp⟩:= h
  rw [← (surjective_mulVec_iff_rank p).mp hp]
  refine p.rank_le_card_width.trans ?_
  rw [← (injective_mulVec_iff_rank i).mp hi]
  exact i.rank_le_card_height
lemma Subquotient.isomorphic (h:X.Subquotient Y)
    (hle:Fintype.card m ≤ Fintype.card n) :
    X.Isomorphic Y:= by
  obtain ⟨u,V,i,p,hi,hi',hp,hp'⟩:= h
  have h1:= (Subquotient.of_mono hi hi').card_le
  have h2:= (Subquotient.of_epi hp hp').card_le
  have his:Surjective i.mulVec :=
    (surjective_mulVec_iff_rank i).mpr (((injective_mulVec_iff_rank i).mp hi').trans
      (le_antisymm h1 (hle.trans h2)))
  have hpi:Injective p.mulVec :=
    (injective_mulVec_iff_rank p).mpr (((surjective_mulVec_iff_rank p).mp hp').trans
      (le_antisymm h2 (h1.trans hle)))
  exact (hp.isomorphic ⟨hpi,hp'⟩).symm.trans (hi.isomorphic ⟨hi',his⟩)
lemma Isomorphic.card_eq (h:X.Isomorphic Y):Fintype.card n = Fintype.card m :=
  le_antisymm h.subquotient.card_le h.symm.subquotient.card_le
lemma isomorphic_iff_subquotient:X.Isomorphic Y ↔ X.Subquotient Y ∧ Y.Subquotient X :=
  ⟨fun h => ⟨h.subquotient,h.symm.subquotient⟩,
   fun h => h.1.isomorphic h.2.card_le⟩
end OAT.Groups.RSys
end
end

-- Groups.RSys.Sub
section
noncomputable section
namespace OAT.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L:IntermediateField ℚ ℂ} {I J:Type*}
variable {n m l p:Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X:RSys K I n) (Y:RSys K I m) (Z:RSys K I l) (W:RSys K I p)
open Module (finrank)
variable (S:Submodule ℂ (n→ ℂ)) (T:Submodule ℂ (m→ ℂ))
variable (f:Matrix m n ℂ)
lemma dRSub_eq_glSub:X.dRSub S = glSub X.P S:= rfl
lemma dRSub_injective:Injective X.dRSub:= (glSub X.P).injective
lemma finrank_dRSub:finrank ℂ (X.dRSub S) = finrank ℂ S :=
  finrank_glSub X.P S
lemma P_mem_dRSub (v:n→ ℂ) :
    X.P.val *ᵥ v ∈ X.dRSub S ↔ v ∈ S :=
  gl_mem_glSub X.P S
lemma dRSub_map :
    Y.dRSub (S.map f.mulVecLin) = (X.dRSub S).map (X.dR Y f).mulVecLin :=
  msq_glSub_map (X.dR_comm Y f) S
lemma dRSub_comap :
    X.dRSub (T.comap f.mulVecLin) = (Y.dRSub T).comap (X.dR Y f).mulVecLin :=
  msq_glSub_comap (X.dR_comm Y f) T
lemma dRSub_range:Y.dRSub f.mulVecLin.range = (X.dR Y f).mulVecLin.range :=
  msq_glSub_range (X.dR_comm Y f)
lemma dRSub_ker:X.dRSub f.mulVecLin.ker = (X.dR Y f).mulVecLin.ker :=
  msq_glSub_ker (X.dR_comm Y f)
lemma dRSub_dotPerp:X.dual.dRSub (dotPerp S) = dotPerp (X.dRSub S) :=
  (dotPerp_glSub _ _).symm
lemma twistSub_dRSub (σ:GalC) :
    twistSub σ (X.dRSub S) = X.dRSub (glSub (X.jump σ) (twistSub σ S)):= by
  rw [dRSub_eq_glSub,twistSub_glSub,← P_mul_jump,glSub_mul,dRSub_eq_glSub]
variable {X Y Z W S T f}
lemma definedOver_dRSub_iff (h:DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (X.dRSub S)) ↔
      ∀ σ,Fixes σ K→ MatStable (X.jump σ).val S:= by
  rw [definedOver_iff_twistSub]
  refine forall_congr' fun σ => imp_congr_right fun hσ => ?_
  rw [twistSub_dRSub,h.twistSub_eq hσ,X.dRSub_injective.eq_iff,matStable_iff_glSub]
lemma IsSub.stable_jump (hs:X.IsSub S) {σ:GalC} (hσ:Fixes σ K) :
    MatStable (X.jump σ).val S :=
  (definedOver_dRSub_iff (hs.defined.of_rat K)).mp hs.defined_dR σ hσ
lemma IsSub.stable_gen (hs:X.IsSub S) (i:Gen K I) :
    MatStable (X.gen i).val S:= by
  cases i with
  | inl i => exact hs.stable i
  | inr σ => exact hs.stable_jump σ.property
lemma isSub_iff_gen :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ ∀ i,MatStable (X.gen i).val S :=
  ⟨fun h => ⟨h.defined,h.stable_gen⟩,
    fun ⟨hd,h⟩ =>
      ⟨hd,(definedOver_dRSub_iff (hd.of_rat K)).mpr (fun σ hσ => h (.inr ⟨σ,hσ⟩)),
        fun i => h (.inl i)⟩⟩
lemma IsSub.of_gen {U:RSys L J n} (h:U.IsSub S)
    (h':∀ i,∃ j,X.gen i = U.gen j):X.IsSub S:= by
  refine isSub_iff_gen.mpr ⟨h.defined,fun i => ?_⟩
  obtain ⟨j,hj⟩:= h' i
  rw [hj]
  exact h.stable_gen j
lemma IsSub.of_reads {U:RSys L J n} (h:U.IsSub S)
    {r:Gen K I→ J} (hX:Reads r U X):X.IsSub S :=
  h.of_gen fun i => ⟨.inl (r i),(hX.read i).symm⟩
lemma isSub_top (X:RSys K I n):X.IsSub ⊤ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_top,fun _ => matStable_top⟩
lemma isSub_bot (X:RSys K I n):X.IsSub ⊥ :=
  isSub_iff_gen.mpr ⟨definedOver_sub_bot,fun _ => matStable_bot⟩
namespace IsSub
lemma sup {U:Submodule ℂ (n→ ℂ)} (h:X.IsSub S) (h':X.IsSub U) :
    X.IsSub (S ⊔ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_sup h'.defined,
    fun j => (h.stable_gen j).sup (h'.stable_gen j)⟩
lemma iSup {ι:Sort*} {U:ι→ Submodule ℂ (n→ ℂ)} (h:∀ i,X.IsSub (U i)) :
    X.IsSub (⨆ i,U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iSup fun i => (h i).defined,
    fun j => MatStable.iSup fun i => (h i).stable_gen j⟩
lemma inf {U:Submodule ℂ (n→ ℂ)} (h:X.IsSub S) (h':X.IsSub U) :
    X.IsSub (S ⊓ U) :=
  isSub_iff_gen.mpr ⟨h.defined.sub_inf h'.defined,
    fun j => (h.stable_gen j).inf (h'.stable_gen j)⟩
lemma iInf {ι:Sort*} {U:ι→ Submodule ℂ (n→ ℂ)} (h:∀ i,X.IsSub (U i)) :
    X.IsSub (⨅ i,U i) :=
  isSub_iff_gen.mpr ⟨DefinedOver.sub_iInf fun i => (h i).defined,
    fun j => MatStable.iInf fun i => (h i).stable_gen j⟩
lemma map (h:X.IsSub S) (hf:X.IsHom Y f) :
    Y.IsSub (S.map f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_map hf.rat,
    fun i => (h.stable_gen i).map (hf.gen_comm i)⟩
lemma comap (h:Y.IsSub T) (hf:X.IsHom Y f) :
    X.IsSub (T.comap f.mulVecLin) :=
  isSub_iff_gen.mpr ⟨h.defined.mat_comap hf.rat,
    fun i => (h.stable_gen i).comap (hf.gen_comm i)⟩
lemma dual (h:X.IsSub S):X.dual.IsSub (dotPerp S):= by
  refine isSub_iff_gen.mpr ⟨h.defined.dotPerp,fun i => ?_⟩
  rw [dual_gen]
  exact (h.stable_gen i).dotPerp_dual
end IsSub
lemma isSub_dual_iff:X.dual.IsSub (dotPerp S) ↔ X.IsSub S:= by
  refine ⟨fun h => ?_,IsSub.dual⟩
  rw [← dotPerp_dotPerp S]
  exact h.dual
lemma IsHom.range (hf:X.IsHom Y f):Y.IsSub f.mulVecLin.range:= by
  rw [← Submodule.map_top]
  exact X.isSub_top.map hf
lemma IsHom.ker (hf:X.IsHom Y f):X.IsSub f.mulVecLin.ker:= by
  rw [← Submodule.comap_bot]
  exact Y.isSub_bot.comap hf
lemma IsHom.isSub_map_iff (hf:X.IsHom Y f) (hi:Injective f.mulVec) :
    Y.IsSub (S.map f.mulVecLin) ↔ X.IsSub S:= by
  refine ⟨fun h => ?_,fun h => h.map hf⟩
  rw [← Submodule.comap_map_eq_of_injective (f:= f.mulVecLin) hi S]
  exact h.comap hf
lemma IsHom.isSub_comap_iff (hf:X.IsHom Y f) (hs:Surjective f.mulVec) :
    X.IsSub (T.comap f.mulVecLin) ↔ Y.IsSub T:= by
  refine ⟨fun h => ?_,fun h => h.comap hf⟩
  rw [← Submodule.map_comap_eq_of_surjective (f:= f.mulVecLin) hs T]
  exact h.map hf
lemma exists_mono_dR {d:Matrix m n ℂ}
    (hr:IsRationalPoint ℚ f) (hr':IsRationalPoint K d)
    (hi:Injective f.mulVec) (hi':Injective d.mulVec)
    (hd:Y.dRSub f.mulVecLin.range = d.mulVecLin.range)
    (h:∀ i,MatStable (Y.T i).val f.mulVecLin.range) :
    ∃ X:RSys K I n,X.IsHom Y f ∧ X.dR Y f = d:= by
  obtain ⟨P,hP⟩:= exists_msq_of_glSub_range (b:= Y.P) hi hi' hd
  choose T hT using fun i => (h i).lift_gl hi
  let X:RSys K I n:= ⟨P,T⟩
  have he:= (X.dR_eq_iff Y).mpr hP
  exact ⟨X,⟨hr,he.symm ▸ hr',hT⟩,he⟩
lemma exists_epi_dR {d:Matrix m n ℂ}
    (hr:IsRationalPoint ℚ f) (hr':IsRationalPoint K d)
    (hs:Surjective f.mulVec) (hs':Surjective d.mulVec)
    (hd:X.dRSub f.mulVecLin.ker = d.mulVecLin.ker)
    (h:∀ i,MatStable (X.T i).val f.mulVecLin.ker) :
    ∃ Y:RSys K I m,X.IsHom Y f ∧ X.dR Y f = d:= by
  obtain ⟨P,hP⟩:= exists_msq_of_glSub_ker (a:= X.P) hs hs' hd
  choose T hT using fun i => (h i).desc_gl hs
  let Y:RSys K I m:= ⟨P,T⟩
  have he:= (X.dR_eq_iff Y).mpr hP
  exact ⟨Y,⟨hr,he.symm ▸ hr',hT⟩,he⟩
namespace IsSub
lemma exists_domain (h:Y.IsSub f.mulVecLin.range)
    (hr:IsRationalPoint ℚ f) (hi:Injective f.mulVec) :
    ∃ X:RSys K I n,X.IsHom Y f:= by
  have hd:finrank ℂ (Y.dRSub f.mulVecLin.range) = Fintype.card n :=
    (Y.finrank_dRSub _).trans ((injective_mulVec_iff_rank f).mp hi)
  obtain ⟨d,hr',hi',he⟩:= h.defined_dR.exists_minj_range hd
  obtain ⟨X,hX,_⟩:= exists_mono_dR hr hr' hi hi' he.symm h.stable
  exact ⟨X,hX⟩
lemma exists_codomain (h:X.IsSub f.mulVecLin.ker)
    (hr:IsRationalPoint ℚ f) (hs:Surjective f.mulVec) :
    ∃ Y:RSys K I m,X.IsHom Y f:= by
  have h':= h.dual
  rw [dotPerp_ker] at h'
  obtain ⟨Y,hY⟩:= h'.exists_domain hr.transpose (minj_transpose.mpr hs)
  exact ⟨Y.dual,hY.dual⟩
lemma exists_mono_of_card (h:X.IsSub S) (hd:finrank ℂ S = Fintype.card m) :
    ∃ (Y:RSys K I m) (i:Matrix n m ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S:= by
  obtain ⟨i,hr,hi,rfl⟩:= h.defined.exists_minj_range hd
  obtain ⟨Y,hY⟩:= h.exists_domain hr hi
  exact ⟨Y,i,hY,hi,rfl⟩
lemma exists_epi_of_card (h:X.IsSub S) (hd:finrank ℂ (dotPerp S) = Fintype.card m) :
    ∃ (Y:RSys K I m) (p:Matrix m n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S:= by
  obtain ⟨p,hr,hs,rfl⟩:= h.defined.exists_msurj_ker hd
  obtain ⟨Y,hY⟩:= h.exists_codomain hr hs
  exact ⟨Y,p,hY,hs,rfl⟩
lemma exists_mono (h:X.IsSub S) :
    ∃ (u:FI) (Y:RSys K I u) (i:Matrix n u ℂ),
      Y.IsHom X i ∧ Injective i.mulVec ∧ i.mulVecLin.range = S :=
  ⟨.of _,h.exists_mono_of_card (Fintype.card_fin _).symm⟩
lemma exists_epi (h:X.IsSub S) :
    ∃ (u:FI) (Y:RSys K I u) (p:Matrix u n ℂ),
      X.IsHom Y p ∧ Surjective p.mulVec ∧ p.mulVecLin.ker = S :=
  ⟨.of _,h.exists_epi_of_card (Fintype.card_fin _).symm⟩
end IsSub
lemma exists_mono_gen (hr:IsRationalPoint ℚ f) (hi:Injective f.mulVec)
    (h:∀ i,MatStable (Y.gen i).val f.mulVecLin.range) :
    ∃ X:RSys K I n,X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_range,h⟩).exists_domain hr hi
lemma exists_epi_gen (hr:IsRationalPoint ℚ f) (hs:Surjective f.mulVec)
    (h:∀ i,MatStable (X.gen i).val f.mulVecLin.ker) :
    ∃ Y:RSys K I m,X.IsHom Y f :=
  (isSub_iff_gen.mpr ⟨hr.definedOver_ker,h⟩).exists_codomain hr hs
lemma IsHom.exists_kernel (hf:X.IsHom Y f) :
    ∃ (u:FI) (V:RSys K I u) (i:Matrix n u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ Exact i.mulVec f.mulVec:= by
  obtain ⟨u,V,i,hi,hi',he⟩:= hf.ker.exists_mono
  exact ⟨u,V,i,hi,hi',mat_exact_iff.mpr he.symm⟩
lemma IsHom.exists_cokernel (hf:X.IsHom Y f) :
    ∃ (u:FI) (V:RSys K I u) (p:Matrix u m ℂ),
      Y.IsHom V p ∧ Surjective p.mulVec ∧ Exact f.mulVec p.mulVec:= by
  obtain ⟨u,V,p,hp,hp',he⟩:= hf.range.exists_epi
  exact ⟨u,V,p,hp,hp',mat_exact_iff.mpr he⟩
lemma IsHom.exists_factor (hf:X.IsHom Y f) :
    ∃ (u:FI) (V:RSys K I u) (p:Matrix u n ℂ) (i:Matrix m u ℂ),
      X.IsHom V p ∧ Surjective p.mulVec ∧ V.IsHom Y i ∧ Injective i.mulVec ∧ i * p = f:= by
  obtain ⟨u,V,i,hi,hi',he⟩:= hf.range.exists_mono
  obtain ⟨p,hp,rfl⟩:= hi.lift hi' hf he.ge
  refine ⟨u,V,p,i,hp,?_,hi,hi',rfl⟩
  intro v
  obtain ⟨w,hw⟩:= he.le (show i *ᵥ v ∈ i.mulVecLin.range from ⟨v,rfl⟩)
  exact ⟨w,hi' ((mulVec_mulVec ..).trans hw)⟩
variable {i:Matrix n m ℂ} {q:Matrix l m ℂ}
lemma exists_roof
    (hir:IsRationalPoint ℚ i) (hi:Injective i.mulVec)
    (hqr:IsRationalPoint ℚ q) (hq:Surjective q.mulVec)
    (h1:X.IsSub i.mulVecLin.range)
    (h2:X.IsSub (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y:RSys K I m) (Z:RSys K I l),Y.IsHom X i ∧ Y.IsHom Z q:= by
  obtain ⟨Y,hY⟩:= h1.exists_domain hir hi
  obtain ⟨Z,hZ⟩:= ((hY.isSub_map_iff hi).mp h2).exists_codomain hqr hq
  exact ⟨Y,Z,hY,hZ⟩
lemma exists_roof_gen
    (hir:IsRationalPoint ℚ i) (hi:Injective i.mulVec)
    (hqr:IsRationalPoint ℚ q) (hq:Surjective q.mulVec)
    (h1:∀ j,MatStable (X.gen j).val i.mulVecLin.range)
    (h2:∀ j,MatStable (X.gen j).val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y:RSys K I m) (Z:RSys K I l),Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof hir hi hqr hq
    (isSub_iff_gen.mpr ⟨hir.definedOver_range,h1⟩)
    (isSub_iff_gen.mpr ⟨hqr.definedOver_ker.mat_map hir,h2⟩)
lemma exists_roof_group
    (hir:IsRationalPoint ℚ i) (hi:Injective i.mulVec)
    (hqr:IsRationalPoint ℚ q) (hq:Surjective q.mulVec)
    (h1:∀ g ∈ X.group,MatStable g.val i.mulVecLin.range)
    (h2:∀ g ∈ X.group,MatStable g.val (q.mulVecLin.ker.map i.mulVecLin)) :
    ∃ (Y:RSys K I m) (Z:RSys K I l),Y.IsHom X i ∧ Y.IsHom Z q :=
  exists_roof_gen hir hi hqr hq (fun j => h1 _ (X.gen_mem_group j)) (fun j => h2 _ (X.gen_mem_group j))
end OAT.Groups.RSys
end
end

-- Groups.RSys.Biprod
section
noncomputable section
namespace OAT.Groups
open Matrix
open Function (Injective Surjective)
section
variable (n m R:Type*) [CommRing R] [DecidableEq n] [DecidableEq m]
public def matInl:Matrix (n ⊕ m) n R:= fromRows 1 0
public def matFst:Matrix n (n ⊕ m) R:= fromCols 1 0
public def matInr:Matrix (n ⊕ m) m R:= fromRows 0 1
public def matSnd:Matrix m (n ⊕ m) R:= fromCols 0 1
variable {n m R} {l:Type*}
section
omit [DecidableEq m]
lemma transpose_matInl:(matInl n m R)ᵀ = matFst n m R:= by
  rw [matInl,transpose_fromRows,transpose_one,transpose_zero]; rfl
lemma transpose_matFst:(matFst n m R)ᵀ = matInl n m R:= by
  rw [← transpose_matInl,transpose_transpose]
lemma matInl_mulVec [Fintype n] (v:n→ R) :
    matInl n m R *ᵥ v = Sum.elim v 0:= by
  rw [matInl,fromRows_mulVec,one_mulVec,zero_mulVec]
variable [Fintype n] [Fintype m]
lemma matFst_mulVec (v:n ⊕ m→ R):matFst n m R *ᵥ v = v ∘ Sum.inl:= by
  simp [matFst,fromCols_mulVec]
lemma matFst_mul_rows (A:Matrix n l R) (B:Matrix m l R) :
    matFst n m R * fromRows A B = A:= by
  simp [matFst,fromCols_mul_fromRows]
lemma cols_mul_matInl (A:Matrix l n R) (B:Matrix l m R) :
    fromCols A B * matInl n m R = A:= by
  simp [matInl,fromCols_mul_fromRows]
end
section
omit [DecidableEq n]
lemma transpose_matInr:(matInr n m R)ᵀ = matSnd n m R:= by
  rw [matInr,transpose_fromRows,transpose_one,transpose_zero]; rfl
lemma transpose_matSnd:(matSnd n m R)ᵀ = matInr n m R:= by
  rw [← transpose_matInr,transpose_transpose]
lemma matInr_mulVec [Fintype m] (v:m→ R) :
    matInr n m R *ᵥ v = Sum.elim (0:n→ R) v:= by
  rw [matInr,fromRows_mulVec,one_mulVec,zero_mulVec]
variable [Fintype n] [Fintype m]
lemma matSnd_mulVec (v:n ⊕ m→ R):matSnd n m R *ᵥ v = v ∘ Sum.inr:= by
  simp [matSnd,fromCols_mulVec]
lemma matSnd_mul_rows (A:Matrix n l R) (B:Matrix m l R) :
    matSnd n m R * fromRows A B = B:= by
  simp [matSnd,fromCols_mul_fromRows]
lemma cols_mul_matInr (A:Matrix l n R) (B:Matrix l m R) :
    fromCols A B * matInr n m R = B:= by
  simp [matInr,fromCols_mul_fromRows]
end
variable [Fintype n] [Fintype m]
section
omit [DecidableEq m]
lemma matFst_mul (A:Matrix (n ⊕ m) l R):matFst n m R * A = A.toRows₁ :=
  calc
    _ = matFst n m R * fromRows A.toRows₁ A.toRows₂:= by rw [fromRows_toRows]
    _ = _:= matFst_mul_rows ..
lemma mul_matInl (A:Matrix l (n ⊕ m) R):A * matInl n m R = A.toCols₁ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInl n m R:= by rw [fromCols_toCols]
    _ = _:= cols_mul_matInl ..
lemma matFst_mul_matInl:matFst n m R * matInl n m R = 1 :=
  matFst_mul_rows ..
lemma minj_matInl:Injective (matInl n m R).mulVec :=
  minj_of_leftInverse matFst_mul_matInl
lemma msurj_matFst:Surjective (matFst n m R).mulVec :=
  msurj_of_rightInverse matFst_mul_matInl
end
section
omit [DecidableEq n]
lemma matSnd_mul (A:Matrix (n ⊕ m) l R):matSnd n m R * A = A.toRows₂ :=
  calc
    _ = matSnd n m R * fromRows A.toRows₁ A.toRows₂:= by rw [fromRows_toRows]
    _ = _:= matSnd_mul_rows ..
lemma mul_matInr (A:Matrix l (n ⊕ m) R):A * matInr n m R = A.toCols₂ :=
  calc
    _ = fromCols A.toCols₁ A.toCols₂ * matInr n m R:= by rw [fromCols_toCols]
    _ = _:= cols_mul_matInr ..
lemma matSnd_mul_matInr:matSnd n m R * matInr n m R = 1 :=
  matSnd_mul_rows ..
lemma minj_matInr:Injective (matInr n m R).mulVec :=
  minj_of_leftInverse matSnd_mul_matInr
lemma msurj_matSnd:Surjective (matSnd n m R).mulVec :=
  msurj_of_rightInverse matSnd_mul_matInr
end
lemma matFst_mul_matInr:matFst n m R * matInr n m R = 0 :=
  matFst_mul_rows ..
lemma matSnd_mul_matInl:matSnd n m R * matInl n m R = 0 :=
  matSnd_mul_rows ..
lemma mat_rows_ext {A B:Matrix (n ⊕ m) l R}
    (h:matFst n m R * A = matFst n m R * B)
    (k:matSnd n m R * A = matSnd n m R * B):A = B:= by
  rw [matFst_mul,matFst_mul] at h
  rw [matSnd_mul,matSnd_mul] at k
  rw [← fromRows_toRows A,h,k,fromRows_toRows]
lemma mat_cols_ext {A B:Matrix l (n ⊕ m) R}
    (h:A * matInl n m R = B * matInl n m R)
    (k:A * matInr n m R = B * matInr n m R):A = B:= by
  rw [mul_matInl,mul_matInl] at h
  rw [mul_matInr,mul_matInr] at k
  rw [← fromCols_toCols A,h,k,fromCols_toCols]
lemma matInl_mul_matFst_add :
    matInl n m R * matFst n m R + matInr n m R * matSnd n m R = 1:= by
  apply mat_cols_ext <;>
    simp [Matrix.add_mul,Matrix.mul_assoc,matFst_mul_matInl,matSnd_mul_matInr,
      matFst_mul_matInr,matSnd_mul_matInl]
end
section
variable {n m l p R:Type*} [CommRing R]
variable (A:Matrix l n R) (B:Matrix p m R)
section
variable [DecidableEq n] [DecidableEq l]
lemma msq_matInl [Fintype n] [Fintype m] [Fintype l] :
    matInl l p R * A = fromBlocks A 0 0 B * matInl n m R :=
  msq_fromRows (msq_id A) (msq_zero A B)
lemma msq_matFst [Fintype n] [Fintype l] [Fintype p] :
    matFst l p R * fromBlocks A 0 0 B = A * matFst n m R :=
  msq_fromCols (msq_id A) (msq_zero B A)
end
section
variable [DecidableEq m] [DecidableEq p]
lemma msq_matInr [Fintype n] [Fintype m] [Fintype p] :
    matInr l p R * B = fromBlocks A 0 0 B * matInr n m R :=
  msq_fromRows (msq_zero B A) (msq_id B)
lemma msq_matSnd [Fintype m] [Fintype l] [Fintype p] :
    matSnd l p R * fromBlocks A 0 0 B = B * matSnd n m R :=
  msq_fromCols (msq_zero A B) (msq_id B)
end
end
variable {n m R R':Type*} [CommRing R] [CommRing R']
lemma map_matInl [DecidableEq n] (φ:R →+* R') :
    (matInl n m R).map φ = matInl n m R':= by
  simp [matInl,fromRows_map]
lemma map_matFst [DecidableEq n] (φ:R →+* R') :
    (matFst n m R).map φ = matFst n m R':= by
  simp [matFst,fromCols_map]
lemma map_matInr [DecidableEq m] (φ:R →+* R') :
    (matInr n m R).map φ = matInr n m R':= by
  simp [matInr,fromRows_map]
lemma map_matSnd [DecidableEq m] (φ:R →+* R') :
    (matSnd n m R).map φ = matSnd n m R':= by
  simp [matSnd,fromCols_map]
namespace RSys
variable {K L:IntermediateField ℚ ℂ} {I J:Type*}
variable {n m l p:Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X:RSys K I n) (Y:RSys K I m) (Z:RSys K I l) (W:RSys K I p)
lemma dR_matInl :
    X.dR (X.sum Y) (matInl n m ℂ) = matInl n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInl X.P.val Y.P.val)
lemma dR_matFst :
    (X.sum Y).dR X (matFst n m ℂ) = matFst n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matFst X.P.val Y.P.val)
lemma isHom_matInl:X.IsHom (X.sum Y) (matInl n m ℂ) :=
  IsHom.fromRows X.isHom_id (X.isHom_zero Y)
lemma isHom_matFst:(X.sum Y).IsHom X (matFst n m ℂ) :=
  IsHom.fromCols X.isHom_id (Y.isHom_zero X)
lemma subquotient_sum_left:X.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInl Y) minj_matInl
lemma generatedBy_sum_left:X.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_left Y).generatedBy
lemma dR_matInr :
    Y.dR (X.sum Y) (matInr n m ℂ) = matInr n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matInr X.P.val Y.P.val)
lemma dR_matSnd :
    (X.sum Y).dR Y (matSnd n m ℂ) = matSnd n m ℂ :=
  (dR_eq_iff ..).mpr (msq_matSnd X.P.val Y.P.val)
lemma isHom_matInr:Y.IsHom (X.sum Y) (matInr n m ℂ) :=
  IsHom.fromRows (Y.isHom_zero X) Y.isHom_id
lemma isHom_matSnd:(X.sum Y).IsHom Y (matSnd n m ℂ) :=
  IsHom.fromCols (X.isHom_zero Y) Y.isHom_id
lemma subquotient_sum_right:Y.Subquotient (X.sum Y) :=
  .of_mono (X.isHom_matInr Y) minj_matInr
lemma generatedBy_sum_right:Y.GeneratedBy (X.sum Y) :=
  (X.subquotient_sum_right Y).generatedBy
variable {X Y Z W}
lemma IsHom.toRows₁ {f:Matrix (n ⊕ m) l ℂ} (h:Z.IsHom (X.sum Y) f) :
    Z.IsHom X f.toRows₁:= by
  rw [← matFst_mul]
  exact (X.isHom_matFst Y).comp h
lemma IsHom.toCols₁ {f:Matrix l (n ⊕ m) ℂ} (h:(X.sum Y).IsHom Z f) :
    X.IsHom Z f.toCols₁:= by
  rw [← mul_matInl]
  exact h.comp (X.isHom_matInl Y)
lemma IsHom.toRows₂ {f:Matrix (n ⊕ m) l ℂ} (h:Z.IsHom (X.sum Y) f) :
    Z.IsHom Y f.toRows₂:= by
  rw [← matSnd_mul]
  exact (X.isHom_matSnd Y).comp h
lemma IsHom.toCols₂ {f:Matrix l (n ⊕ m) ℂ} (h:(X.sum Y).IsHom Z f) :
    Y.IsHom Z f.toCols₂:= by
  rw [← mul_matInr]
  exact h.comp (X.isHom_matInr Y)
lemma isHom_fromRows_iff {f:Matrix n l ℂ} {g:Matrix m l ℂ} :
    Z.IsHom (X.sum Y) (fromRows f g) ↔ Z.IsHom X f ∧ Z.IsHom Y g :=
  ⟨fun h => ⟨h.toRows₁,h.toRows₂⟩,fun h => h.1.fromRows h.2⟩
lemma isHom_fromCols_iff {f:Matrix l n ℂ} {g:Matrix l m ℂ} :
    (X.sum Y).IsHom Z (fromCols f g) ↔ X.IsHom Z f ∧ Y.IsHom Z g :=
  ⟨fun h => ⟨h.toCols₁,h.toCols₂⟩,fun h => h.1.fromCols h.2⟩
lemma isHom_fromBlocks_iff {a:Matrix l n ℂ} {b:Matrix l m ℂ}
    {c:Matrix p n ℂ} {d:Matrix p m ℂ} :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) ↔
      X.IsHom Z a ∧ Y.IsHom Z b ∧ X.IsHom W c ∧ Y.IsHom W d:= by
  rw [← fromRows_fromCols_eq_fromBlocks,isHom_fromRows_iff,isHom_fromCols_iff,
    isHom_fromCols_iff,and_assoc]
end RSys
end OAT.Groups
end
end

-- Groups.RSys.Subquotient
section
noncomputable section
namespace OAT.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L:IntermediateField ℚ ℂ} {I J:Type*}
variable {n m l p:Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X:RSys K I n) (Y:RSys K I m) (Z:RSys K I l) (W:RSys K I p)
variable {X Y Z W}
lemma exists_roof_of_epi_mono {f:Matrix l n ℂ} {g:Matrix l m ℂ}
    (hf:X.IsHom Z f) (hs:Surjective f.mulVec)
    (hg:Y.IsHom Z g) (hi:Injective g.mulVec) :
    ∃ (u:FI) (V:RSys K I u) (i:Matrix n u ℂ) (q:Matrix m u ℂ),
      V.IsHom X i ∧ Injective i.mulVec ∧ V.IsHom Y q ∧ Surjective q.mulVec ∧
        f * i = g * q ∧ i.mulVecLin.range = g.mulVecLin.range.comap f.mulVecLin:= by
  obtain ⟨u,V,i,hiV,hii,he⟩:= (hg.range.comap hf).exists_mono
  have hr:(f * i).mulVecLin.range = g.mulVecLin.range:= by
    rw [mat_range_mul,he,Submodule.map_comap_eq_of_surjective (f:= f.mulVecLin) hs]
  obtain ⟨q,hq,heq⟩:= hg.lift hi (hf.comp hiV) hr.le
  refine ⟨u,V,i,q,hiV,hii,hq,?_,heq.symm,he⟩
  rw [← heq] at hr
  intro v
  obtain ⟨w,hw⟩:= hr.ge (show g *ᵥ v ∈ g.mulVecLin.range from ⟨v,rfl⟩)
  exact ⟨w,hi ((mulVec_mulVec ..).trans hw)⟩
namespace Subquotient
lemma of_epi_mono {f:Matrix l n ℂ} {g:Matrix l m ℂ}
    (hf:X.IsHom Z f) (hs:Surjective f.mulVec)
    (hg:Y.IsHom Z g) (hi:Injective g.mulVec) :
    Y.Subquotient X:= by
  obtain ⟨_,_,_,_,hi,hi',hq,hq',_⟩:= exists_roof_of_epi_mono hf hs hg hi
  exact .of_mono_epi hi hi' hq hq'
lemma trans (h:X.Subquotient Y) (h':Y.Subquotient Z) :
    X.Subquotient Z:= by
  obtain ⟨_,_,_,_,hi,hi',hq,hq'⟩:= h
  obtain ⟨_,_,_,_,hj,hj',hr,hr'⟩:= h'
  obtain ⟨_,_,_,_,ha,ha',hb,hb'⟩:= of_epi_mono hr hr' hi hi'
  exact .of_mono_epi (hj.comp ha) (minj_mul hj' ha') (hq.comp hb) (msurj_mul hq' hb')
lemma sum (h:X.Subquotient Y) (h':Z.Subquotient W) :
    (X.sum Z).Subquotient (Y.sum W):= by
  obtain ⟨_,_,_,_,hi,hi',hq,hq'⟩:= h
  obtain ⟨_,_,_,_,hj,hj',hr,hr'⟩:= h'
  exact .of_mono_epi (hi.sum hj) (minj_sum hi' hj')
    (hq.sum hr) (msurj_sum hq' hr')
lemma tens (h:X.Subquotient Y) (h':Z.Subquotient W) :
    (X.tens Z).Subquotient (Y.tens W):= by
  obtain ⟨_,_,_,_,hi,hi',hq,hq'⟩:= h
  obtain ⟨_,_,_,_,hj,hj',hr,hr'⟩:= h'
  exact .of_mono_epi (hi.tens hj) (minj_kronecker hi' hj')
    (hq.tens hr) (msurj_kronecker hq' hr')
lemma dual (h:X.Subquotient Y) :
    X.dual.Subquotient Y.dual:= by
  obtain ⟨_,_,_,_,hi,hi',hq,hq'⟩:= h
  exact .of_epi_mono hi.dual (msurj_transpose.mpr hi') hq.dual (minj_transpose.mpr hq')
lemma eval (h:X.Subquotient Y) (e:TensorExpr) :
    (X.eval e).Subquotient (Y.eval e):= by
  induction e with
  | x => exact h
  | one => exact .refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Subquotient
lemma subquotient_dual_iff:X.dual.Subquotient Y.dual ↔ X.Subquotient Y :=
  ⟨fun h => h.dual,fun h => h.dual⟩
lemma subquotient_iff_epi_mono :
    X.Subquotient Y ↔
      ∃ (u:FI) (V:RSys K I u) (f:Matrix u m ℂ) (g:Matrix u n ℂ),
        Y.IsHom V f ∧ Surjective f.mulVec ∧ X.IsHom V g ∧ Injective g.mulVec:= by
  constructor
  · intro h
    obtain ⟨u,V,i,q,hi,hi',hq,hq'⟩:= h.dual
    exact ⟨u,V.dual,iᵀ,qᵀ,hi.dual,msurj_transpose.mpr hi',hq.dual,
      minj_transpose.mpr hq'⟩
  · rintro ⟨_,_,_,_,hf,hf',hg,hg'⟩
    exact .of_epi_mono hf hf' hg hg'
lemma isomorphic_reindex (X:RSys K I n) (e:n ≃ m) :
    X.Isomorphic (X.reindex e) :=
  (X.isHom_reindex e).isomorphic (mbij_basisMap e)
lemma Isomorphic.subquotient_iff (h:X.Isomorphic Y) (h':Z.Isomorphic W) :
    X.Subquotient Z ↔ Y.Subquotient W :=
  ⟨fun hx => (h.symm.subquotient.trans hx).trans h'.subquotient,
    fun hy => (h.subquotient.trans hy).trans h'.symm.subquotient⟩
lemma subquotient_reindex_iff (e:n ≃ l) (d:m ≃ p) :
    (X.reindex e).Subquotient (Y.reindex d) ↔ X.Subquotient Y :=
  ((X.isomorphic_reindex e).subquotient_iff (Y.isomorphic_reindex d)).symm
lemma subquotient_iff_relation :
    X.Subquotient Y ↔
      ∃ S,(Y.sum X).IsSub S ∧
        (SetLike.coe S).InjOn (matFst m n ℂ).mulVec ∧
        S.map (matSnd m n ℂ).mulVecLin = ⊤:= by
  constructor
  · rintro ⟨_,_,i,q,hi,hi',hq,hq'⟩
    refine ⟨_,(hi.fromRows hq).range,?_,?_⟩
    · rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ he
      rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_mulVec,
        matFst_mul_rows] at he
      rw [hi' he]
    · rw [← mat_range_mul,matSnd_mul_rows,mat_range_eq_top]
      exact hq'
  · rintro ⟨S,h,h₁,h₂⟩
    obtain ⟨_,_,i,hi,hi',rfl⟩:= h.exists_mono
    rw [← mat_range_mul,mat_range_eq_top] at h₂
    refine .of_mono_epi ((Y.isHom_matFst X).comp hi) ?_ ((Y.isHom_matSnd X).comp hi) h₂
    intro v w he
    rw [← mulVec_mulVec,← mulVec_mulVec] at he
    exact hi' (h₁ ⟨v,rfl⟩ ⟨w,rfl⟩ he)
namespace Subquotient
variable {U:RSys L J n} {V:RSys L J m}
lemma transfer (h:U.Subquotient V)
    (h':∀ S,(V.sum U).IsSub S→ (Y.sum X).IsSub S) :
    X.Subquotient Y:= by
  obtain ⟨S,hS,h₁,h₂⟩:= subquotient_iff_relation.mp h
  exact subquotient_iff_relation.mpr ⟨S,h' S hS,h₁,h₂⟩
lemma of_gen (h:U.Subquotient V)
    (h':∀ i,∃ j,X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.Subquotient Y:= by
  refine h.transfer fun S hS => hS.of_gen fun i => ?_
  obtain ⟨j,hx,hy⟩:= h' i
  exact ⟨j,by rw [sum_gen,sum_gen,hx,hy]⟩
lemma of_reads (h:U.Subquotient V)
    {r:Gen K I→ J} (hX:Reads r U X) (hY:Reads r V Y) :
    X.Subquotient Y :=
  h.transfer fun _ hS => hS.of_reads (hY.sum hX)
end Subquotient
lemma exists_homs_iff {i:Matrix m l ℂ} {q:Matrix n l ℂ}
    (hi:Injective (fromRows i q).mulVec) :
    (∃ Z:RSys K I l,Z.IsHom Y i ∧ Z.IsHom X q) ↔
      IsRationalPoint ℚ i ∧ IsRationalPoint ℚ q ∧
        (Y.sum X).IsSub (fromRows i q).mulVecLin.range:= by
  constructor
  · rintro ⟨_,hi,hq⟩
    exact ⟨hi.rat,hq.rat,(hi.fromRows hq).range⟩
  · rintro ⟨ri,rq,h⟩
    obtain ⟨Z,hZ⟩:= h.exists_domain (ri.fromRows rq) hi
    exact ⟨Z,isHom_fromRows_iff.mp hZ⟩
lemma transfer_roof {i:Matrix m l ℂ} {q:Matrix n l ℂ}
    {U:RSys L J n} {V:RSys L J m} {R:RSys L J l}
    (hi:R.IsHom V i) (hi':Injective i.mulVec) (hq:R.IsHom U q)
    (h:∀ S,(V.sum U).IsSub S→ (Y.sum X).IsSub S) :
    ∃ Z:RSys K I l,Z.IsHom Y i ∧ Z.IsHom X q:= by
  have hm:Injective (fromRows i q).mulVec :=
    minj_of_mul (A:= matFst m n ℂ) (by rwa [matFst_mul_rows])
  exact (exists_homs_iff hm).mpr ⟨hi.rat,hq.rat,h _ (hi.fromRows hq).range⟩
lemma isHom_iff_graph {f:Matrix m n ℂ} :
    X.IsHom Y f ↔ (X.sum Y).IsSub (fromRows (1:Matrix n n ℂ) f).mulVecLin.range:= by
  refine ⟨fun h => (X.isHom_id.fromRows h).range,fun h => ?_⟩
  obtain ⟨_,R,i,hi,_,he⟩:= h.exists_mono
  let g:= matFst n m ℂ * i
  have hg:R.IsHom X g:= (X.isHom_matFst Y).comp hi
  have hs:Surjective g.mulVec:= by
    dsimp only [g]
    rw [← mat_range_eq_top,mat_range_mul,he,
      ← mat_range_mul,matFst_mul_rows,mat_range_eq_top]
    exact msurj_one
  have hf:f * g = matSnd n m ℂ * i:= by
    dsimp only [g]
    obtain ⟨j,rfl⟩:= mat_range_lift he.le
    rw [← Matrix.mul_assoc (matFst n m ℂ),← Matrix.mul_assoc (matSnd n m ℂ),
      matFst_mul_rows,matSnd_mul_rows,Matrix.one_mul]
  apply hg.cancel_right hs
  rw [hf]
  exact (X.isHom_matSnd Y).comp hi
end OAT.Groups.RSys
end
end

-- Groups.RSys.Generated
section
noncomputable section
namespace OAT.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L:IntermediateField ℚ ℂ} {I J:Type*}
variable {n m l p:Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X:RSys K I n) (Y:RSys K I m) (Z:RSys K I l) (W:RSys K I p)
namespace GeneratedBy
lemma unit:(RSys.unit K I).GeneratedBy X :=
  ⟨.one,.refl _⟩
variable {X Y Z}
lemma sum (h:X.GeneratedBy Z) (h':Y.GeneratedBy Z) :
    (X.sum Y).GeneratedBy Z :=
  let ⟨e,he⟩:= h
  let ⟨f,hf⟩:= h'
  ⟨.plus e f,he.sum hf⟩
lemma tens (h:X.GeneratedBy Z) (h':Y.GeneratedBy Z) :
    (X.tens Y).GeneratedBy Z :=
  let ⟨e,he⟩:= h
  let ⟨f,hf⟩:= h'
  ⟨.tens e f,he.tens hf⟩
lemma dual (h:X.GeneratedBy Y) :
    X.dual.GeneratedBy Y :=
  let ⟨e,he⟩:= h
  ⟨.dual e,he.dual⟩
lemma subquotient (h:Y.GeneratedBy Z) (h':X.Subquotient Y) :
    X.GeneratedBy Z :=
  let ⟨e,he⟩:= h
  ⟨e,h'.trans he⟩
end GeneratedBy
lemma tensorClosed_principal:X.Principal.TensorClosed where
  unit:= GeneratedBy.unit X
  sum _ _ _ _ _ _ _ _:= GeneratedBy.sum
  tens _ _ _ _ _ _ _ _:= GeneratedBy.tens
  dual _ _ _ _:= GeneratedBy.dual
  subquotient _ _ _ _ _ _ _ _:= GeneratedBy.subquotient
lemma principal_apply:Y.Principal X ↔ X.GeneratedBy Y:= Iff.rfl
lemma principal_self:X.Principal X:= GeneratedBy.refl X
lemma eval_generatedBy (e:TensorExpr):(X.eval e).GeneratedBy X :=
  ⟨e,.refl _⟩
lemma sum_generatedBy_iff :
    (X.sum Y).GeneratedBy Z ↔ X.GeneratedBy Z ∧ Y.GeneratedBy Z :=
  ⟨fun h => ⟨h.subquotient (X.subquotient_sum_left Y),
    h.subquotient (X.subquotient_sum_right Y)⟩,
    fun h => h.1.sum h.2⟩
variable {X Y Z W} {P Q:Pred K I}
lemma GeneratedBy.trans (h:X.GeneratedBy Y) (h':Y.GeneratedBy Z) :
    X.GeneratedBy Z :=
  Z.tensorClosed_principal.generatedBy h' h
lemma GeneratedBy.eval (h:X.GeneratedBy Y) (e:TensorExpr) :
    (X.eval e).GeneratedBy Y :=
  (X.eval_generatedBy e).trans h
lemma Pred.TensorClosed.principal_le (h:P.TensorClosed) (hX:P X) :
    X.Principal ≤ P :=
  fun _ _ _ _ hY => h.generatedBy hX hY
lemma Pred.TensorClosed.principal_le_iff (h:P.TensorClosed) :
    X.Principal ≤ P ↔ P X :=
  ⟨fun h' => h' _ _ _ X X.principal_self,h.principal_le⟩
lemma GeneratedBy.principal_le (h:X.GeneratedBy Y) :
    X.Principal ≤ Y.Principal :=
  Y.tensorClosed_principal.principal_le h
lemma principal_le_principal :
    X.Principal ≤ Y.Principal ↔ X.GeneratedBy Y :=
  Y.tensorClosed_principal.principal_le_iff
lemma principal_eq_principal :
    X.Principal = Y.Principal ↔ X.GeneratedBy Y ∧ Y.GeneratedBy X :=
  le_antisymm_iff.trans (and_congr principal_le_principal principal_le_principal)
lemma Isomorphic.generatedBy (h:X.Isomorphic Y) :
    X.GeneratedBy Y :=
  h.subquotient.generatedBy
lemma Isomorphic.principal_eq (h:X.Isomorphic Y):X.Principal = Y.Principal :=
  principal_eq_principal.mpr ⟨h.generatedBy,h.symm.generatedBy⟩
lemma Isomorphic.generatedBy_iff (h:X.Isomorphic Y) (h':Z.Isomorphic W) :
    X.GeneratedBy Z ↔ Y.GeneratedBy W:= by
  simp only [← principal_le_principal,h.principal_eq,h'.principal_eq]
lemma principal_dual (X:RSys K I n):X.dual.Principal = X.Principal :=
  principal_eq_principal.mpr
    ⟨(GeneratedBy.refl X).dual,(GeneratedBy.refl X.dual).dual⟩
lemma dual_generatedBy_iff:X.dual.GeneratedBy Y ↔ X.GeneratedBy Y :=
  ⟨fun h => h.dual,GeneratedBy.dual⟩
lemma generatedBy_dual_iff:X.GeneratedBy Y.dual ↔ X.GeneratedBy Y:= by
  simp only [← principal_apply,principal_dual]
lemma principal_reindex (X:RSys K I n) (e:n ≃ m) :
    (X.reindex e).Principal = X.Principal :=
  (X.isomorphic_reindex e).symm.principal_eq
lemma GeneratedBy.reindex (h:X.GeneratedBy Y) (e:n ≃ l) :
    (X.reindex e).GeneratedBy Y :=
  h.subquotient (X.reindex_subquotient e)
namespace Pred
lemma generate_mono:Monotone (Generate (K:= K) (I:= I)) :=
  fun _ Q le => generate_le (le.trans (le_generate Q)) Q.tensorClosed_generate
lemma TensorClosed.generate_le_iff (h:Q.TensorClosed) :
    P.Generate ≤ Q ↔ P ≤ Q :=
  ⟨(le_generate P).trans,fun le => Pred.generate_le le h⟩
lemma TensorClosed.generate_eq (h:P.TensorClosed):P.Generate = P :=
  le_antisymm (h.generate_le_iff.mpr le_rfl) (le_generate P)
lemma generate_generate (P:Pred K I):P.Generate.Generate = P.Generate :=
  P.tensorClosed_generate.generate_eq
lemma generate_bot:Generate (⊥:Pred K I) = (unit K I).Principal :=
  le_antisymm (generate_le bot_le (tensorClosed_principal _))
    ((tensorClosed_generate _).principal_le Generate.unit)
lemma apply_le (h:P ≤ Q) (hX:P X):Q X :=
  h _ _ _ _ hX
lemma inf_iff:(P ⊓ Q) X ↔ P X ∧ Q X:= Iff.rfl
lemma sup_iff:(P ⊔ Q) X ↔ P X ∨ Q X:= Iff.rfl
variable {α:Sort*} (p:α→ Pred K I) (X)
lemma iInf_iff:(⨅ i,p i) X ↔ ∀ i,p i X:= by
  simp only [iInf_apply,iInf_Prop_eq]
lemma iSup_iff:(⨆ i,p i) X ↔ ∃ i,p i X:= by
  simp only [iSup_apply,iSup_Prop_eq]
variable {X p}
lemma tensorClosed_iff_generate_le:P.TensorClosed ↔ P.Generate ≤ P :=
  ⟨fun h => h.generate_eq.le,fun h =>
    (le_antisymm h (le_generate _)) ▸ P.tensorClosed_generate⟩
lemma TensorClosed.inf (h:P.TensorClosed) (h':Q.TensorClosed) :
    (P ⊓ Q).TensorClosed :=
  tensorClosed_iff_generate_le.mpr
    (le_inf (generate_le inf_le_left h) (generate_le inf_le_right h'))
lemma tensorClosed_iInf (h:∀ i,(p i).TensorClosed) :
    (⨅ i,p i).TensorClosed :=
  tensorClosed_iff_generate_le.mpr (le_iInf fun i => generate_le (iInf_le p i) (h i))
lemma tensorClosed_top:TensorClosed (⊤:Pred K I) :=
  tensorClosed_iff_generate_le.mpr le_top
lemma exists_both_of_directed (h:Directed (· ≤ ·) p)
    (hx:(⨆ i,p i) X) (hy:(⨆ i,p i) Y) :
    ∃ i,p i X ∧ p i Y:= by
  obtain ⟨i,hi⟩:= (iSup_iff _ _).mp hx
  obtain ⟨j,hj⟩:= (iSup_iff _ _).mp hy
  obtain ⟨k,hik,hjk⟩:= h i j
  exact ⟨k,apply_le hik hi,apply_le hjk hj⟩
lemma tensorClosed_iSup_of_directed [Nonempty α] (h:∀ i,(p i).TensorClosed)
    (hd:Directed (· ≤ ·) p) :
    (⨆ i,p i).TensorClosed where
  unit:= (iSup_iff _ _).mpr ⟨Classical.arbitrary α,(h _).unit⟩
  sum _ _ _ _ _ _ _ _ hx hy:= by
    obtain ⟨i,hx',hy'⟩:= exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).sum hx' hy')
  tens _ _ _ _ _ _ _ _ hx hy:= by
    obtain ⟨i,hx',hy'⟩:= exists_both_of_directed hd hx hy
    exact apply_le (le_iSup p i) ((h i).tens hx' hy')
  dual _ _ _ _ hx:= by
    obtain ⟨i,hx'⟩:= (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).dual hx')
  subquotient _ _ _ _ _ _ _ _ hx he:= by
    obtain ⟨i,hx'⟩:= (iSup_iff _ _).mp hx
    exact apply_le (le_iSup p i) ((h i).subquotient hx' he)
lemma generate_iSup_of_directed [Nonempty α] (hd:Directed (· ≤ ·) p) :
    (⨆ i,p i).Generate = ⨆ i,(p i).Generate:= by
  apply le_antisymm _ (iSup_le (fun i => generate_mono (le_iSup p i)))
  apply generate_le (iSup_mono fun i => le_generate _)
  apply tensorClosed_iSup_of_directed (fun i => tensorClosed_generate _)
  intro i j
  obtain ⟨k,hik,hjk⟩:= hd i j
  exact ⟨k,generate_mono hik,generate_mono hjk⟩
namespace TensorClosed
lemma mono (h:P.TensorClosed) (hy:P Y) {f:Matrix m n ℂ}
    (hf:X.IsHom Y f) (hi:Injective f.mulVec):P X :=
  h.subquotient hy (.of_mono hf hi)
lemma epi (h:P.TensorClosed) (hx:P X) {f:Matrix m n ℂ}
    (hf:X.IsHom Y f) (hs:Surjective f.mulVec):P Y :=
  h.subquotient hx (.of_epi hf hs)
lemma iso (h:P.TensorClosed) (hx:P X) (e:X.Isomorphic Y):P Y :=
  h.subquotient hx e.symm.subquotient
lemma iso_iff (h:P.TensorClosed) (e:X.Isomorphic Y):P X ↔ P Y :=
  ⟨fun hx => h.iso hx e,fun hy => h.iso hy e.symm⟩
lemma dual_iff (h:P.TensorClosed):P X.dual ↔ P X :=
  ⟨fun hx => h.dual hx,fun hx => h.dual hx⟩
lemma sum_iff (h:P.TensorClosed):P (X.sum Y) ↔ P X ∧ P Y :=
  ⟨fun hxy => ⟨h.subquotient hxy (X.subquotient_sum_left Y),
    h.subquotient hxy (X.subquotient_sum_right Y)⟩,
    fun hxy => h.sum hxy.1 hxy.2⟩
end TensorClosed
lemma TensorClosed.of_epi (unit:P (RSys.unit K I))
    (sum:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄,P A→ P B→ P (A.sum B))
    (tens:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄,P A→ P B→ P (A.tens B))
    (dual:∀ ⦃a:Type⦄ [DecidableEq a] [Fintype a] ⦃A:RSys K I a⦄,P A→ P A.dual)
    (epi:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄ ⦃f:Matrix b a ℂ⦄,
      P A→ A.IsHom B f→ Surjective f.mulVec→ P B) :
    P.TensorClosed where
  unit:= unit
  sum:= sum
  tens:= tens
  dual:= dual
  subquotient _ _ _ _ _ _ _ _ hy h:= by
    obtain ⟨_,_,_,_,hi,hi',hq,hq'⟩:= h
    exact epi (dual (epi (dual hy) hi.dual (msurj_transpose.mpr hi'))) hq hq'
lemma TensorClosed.of_mono (unit:P (RSys.unit K I))
    (sum:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄,P A→ P B→ P (A.sum B))
    (tens:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄,P A→ P B→ P (A.tens B))
    (dual:∀ ⦃a:Type⦄ [DecidableEq a] [Fintype a] ⦃A:RSys K I a⦄,P A→ P A.dual)
    (mono:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄ ⦃f:Matrix b a ℂ⦄,
      P B→ A.IsHom B f→ Injective f.mulVec→ P A) :
    P.TensorClosed :=
  .of_epi unit sum tens dual <| by
    intro _ _ _ _ _ _ _ _ _ hx hf hs
    exact dual (mono (dual hx) hf.dual (minj_transpose.mpr hs))
end Pred
namespace GeneratedBy
variable {motive:∀ {a:Type} [DecidableEq a] [Fintype a] (A:RSys K I a),
  A.GeneratedBy Y→ Prop}
variable
    (base:motive Y (.refl _))
    (unit:motive (RSys.unit K I) (.unit _))
    (sum:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄
      (h:A.GeneratedBy Y) (k:B.GeneratedBy Y),
      motive A h→ motive B k→ motive (A.sum B) (h.sum k))
    (tens:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄
      (h:A.GeneratedBy Y) (k:B.GeneratedBy Y),
      motive A h→ motive B k→ motive (A.tens B) (h.tens k))
    (dual:∀ ⦃a:Type⦄ [DecidableEq a] [Fintype a] ⦃A:RSys K I a⦄
      (h:A.GeneratedBy Y),
      motive A h→ motive A.dual h.dual)
include base unit sum tens dual
lemma induction
    (subquotient:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄
      (h:B.GeneratedBy Y) (k:A.Subquotient B),
      motive B h→ motive A (h.subquotient k))
    {a:Type} [DecidableEq a] [Fintype a] {A:RSys K I a}
    (h:A.GeneratedBy Y) :
    motive A h:= by
  suffices aux:∀ e:TensorExpr,motive (Y.eval e) (Y.eval_generatedBy e) by
    obtain ⟨e,he⟩:= h
    exact subquotient _ he (aux e)
  intro e
  induction e with
  | x => exact base
  | one => exact unit
  | plus _ _ ih jh => exact sum _ _ ih jh
  | tens _ _ ih jh => exact tens _ _ ih jh
  | dual _ ih => exact dual _ ih
lemma induction_epi
    (epi:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄ ⦃f:Matrix b a ℂ⦄
      (h:A.GeneratedBy Y) (hf:A.IsHom B f) (hs:Surjective f.mulVec),
      motive A h→ motive B (h.subquotient (.of_epi hf hs)))
    {a:Type} [DecidableEq a] [Fintype a] {A:RSys K I a}
    (h:A.GeneratedBy Y) :
    motive A h:= by
  refine GeneratedBy.induction base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ h k ih
  obtain ⟨_,_,_,_,hi,hi',hq,hq'⟩:= k
  exact epi _ hq hq' (dual _ (epi _ hi.dual (msurj_transpose.mpr hi') (dual h ih)))
lemma induction_mono
    (mono:∀ ⦃a b:Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A:RSys K I a⦄ ⦃B:RSys K I b⦄ ⦃f:Matrix b a ℂ⦄
      (h:B.GeneratedBy Y) (hf:A.IsHom B f) (hi:Injective f.mulVec),
      motive B h→ motive A (h.subquotient (.of_mono hf hi)))
    {a:Type} [DecidableEq a] [Fintype a] {A:RSys K I a}
    (h:A.GeneratedBy Y) :
    motive A h:= by
  refine induction_epi base unit sum tens dual ?_ h
  intro _ _ _ _ _ _ _ _ _ h hf hs ih
  exact dual _ (mono _ hf.dual (minj_transpose.mpr hs) (dual h ih))
end GeneratedBy
lemma principal_sum (X:RSys K I n) (Y:RSys K I m) :
    (X.sum Y).Principal = Pred.Generate (X.Principal ⊔ Y.Principal) :=
  le_antisymm
    ((Pred.tensorClosed_generate _).principal_le (.sum
      (.of (Or.inl X.principal_self)) (.of (Or.inr Y.principal_self))))
    (Pred.generate_le
      (sup_le (X.generatedBy_sum_left Y).principal_le (X.generatedBy_sum_right Y).principal_le)
      (tensorClosed_principal _))
lemma Pred.SinglyGenerated.tensorClosed (h:P.SinglyGenerated):P.TensorClosed:= by
  obtain ⟨_,_,rfl⟩:= h
  exact tensorClosed_principal _
lemma Pred.SinglyGenerated.generate_sup (h:P.SinglyGenerated) (h':Q.SinglyGenerated) :
    (Pred.Generate (P ⊔ Q)).SinglyGenerated:= by
  obtain ⟨_,X,rfl⟩:= h
  obtain ⟨_,Y,rfl⟩:= h'
  rw [← principal_sum]
  exact singlyGenerated_principal _
namespace GeneratedBy
variable {U:RSys L J n} {V:RSys L J m}
lemma transfer (h:U.GeneratedBy V)
    (h':∀ e S,((V.eval e).sum U).IsSub S→ ((Y.eval e).sum X).IsSub S) :
    X.GeneratedBy Y :=
  let ⟨e,he⟩:= h
  ⟨e,he.transfer (h' e)⟩
lemma of_gen (h:U.GeneratedBy V)
    (h':∀ i,∃ j,X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.GeneratedBy Y:= by
  obtain ⟨e,he⟩:= h
  refine ⟨e,he.of_gen fun i => ?_⟩
  obtain ⟨j,hx,hy⟩:= h' i
  exact ⟨j,hx,by rw [eval_gen,eval_gen,hy]⟩
lemma of_reads (h:U.GeneratedBy V)
    {r:Gen K I→ J} (hX:Reads r U X) (hY:Reads r V Y) :
    X.GeneratedBy Y :=
  h.transfer fun e _ hS => hS.of_reads ((hY.eval e).sum hX)
end GeneratedBy
end OAT.Groups.RSys
end
end

-- Curves.Integrals.Systems
section
section
noncomputable section
namespace OAT.Curves
open Matrix Groups Drive
variable {K L:IntermediateField ℚ ℂ} {S T:Set Nat.Primes}
  {ι:Type} [DecidableEq ι] [Fintype ι] {A:Type} [CommRing A] [Algebra K A] {α:Type}
namespace PathFrame
theorem connected (F:PathFrame K A α):ConnectedSpace (Sol (algebraMap K ℂ) A) :=
  F.b.connectedOfPt F.xc
theorem exists_frame [SmoothCurve K A] [ConnectedSpace (Sol (algebraMap K ℂ) A)]
    [FreeCurve] [Perfect] (x y:Sol (RingHom.id K) A) :
    ∃ α:Type,Finite α ∧ ∃ F:PathFrame K A α,F.x = x ∧ F.y = y:= by
  obtain ⟨α,_,⟨b⟩⟩:= FreeCurve.exists_basis A (algebraMap K ℂ)
  obtain ⟨ω,hω⟩:= b.exists_isFormBasis
  exact ⟨α,inferInstance,⟨x,y,b,ω,hω⟩,rfl,rfl⟩
open scoped TensorProduct
open KaehlerDifferential
public def baseChange (F:PathFrame K A α) (h:K ≤ L) :
    letI:= (IntermediateField.inclusion h).toRingHom.toAlgebra
    PathFrame L (L ⊗[K] A) α :=
  letI:= (IntermediateField.inclusion h).toRingHom.toAlgebra
  { x:= Sol.extendTensor (σ:= .id L) (F.x.extend (algebraMap K L))
    y:= Sol.extendTensor (σ:= .id L) (F.y.extend (algebraMap K L))
    b:= F.b.comapHomeo (Sol.tensorHomeomorph (σ:= algebraMap L ℂ) (R:= K) (A:= A))
    ω:= _
    basis:= F.basis.tensor L }
private theorem point_eq (h:K ≤ L) (x:Sol (RingHom.id K) A) :
    letI:= (IntermediateField.inclusion h).toRingHom.toAlgebra
    let y:Sol (RingHom.id L) (L ⊗[K] A) :=
      Sol.extendTensor (σ:= .id L) (x.extend (algebraMap K L))
    Sol.tensorHomeomorph (y.extend (algebraMap L ℂ)) =
      x.extend ((algebraMap L ℂ).comp (algebraMap K L)):= by
  let:= (IntermediateField.inclusion h).toRingHom.toAlgebra
  dsimp only
  apply Sol.ext; intro a
  change algebraMap L ℂ (Sol.extendTensor (R:= K) (A:= A) (σ:= .id L)
    (x.extend (algebraMap K L)) (1 ⊗ₜ[K] a)) = _
  rw [Sol.extendTensor_tmul,map_one,one_mul]
  rfl
variable [Finite α] [DecidableEq α] (F:PathFrame K A α)
variable [NumberField K] [SmoothCurve K A]
theorem continuous_gal [ProGalois] (j:ℕ):Continuous (F.vertex j).gal :=
  F.b.continuous_gal ..
open Series
private theorem vertex_eq [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] [Algebra K L] {B:Type} [CommRing B]
    [Algebra K B] [Algebra L B] [IsScalarTower K L B] [SmoothCurve L B]
    (h:K ≤ L) (G:PathFrame L B α)
    (f:A →ₐ[K] B) (e:Sol (algebraMap L ℂ) B ≃ₜ Sol (algebraMap K ℂ) A)
    (he:∀ x a,e x a = x (f a))
    (hb:G.b = F.b.comapHomeo e) (hw:G.ω = fun i => omegaMapTo L f (F.ω i))
    (hx:e G.xc = F.xc) (hy:e G.yc = F.yc)
    (j:ℕ) :
    G.vertex j = (F.vertex j).baseChange h:= by
  apply Vertex.ext
  · rw [vertex_P,hb,hw,F.b.compGL_comapHomeo F.basis f e he,hx,hy]
    rfl
  · apply MonoidHom.ext; intro τ
    let τ':= Subgroup.inclusion (GK_antitone h) τ
    have hp:G.b.push ZHat j F.b e G.xc G.yc = LinearMap.id:= by
      rw [hb,F.b.comapHomeo_push]
    have:= G.b.gal_natural j G.x G.y F.b F.x F.y f.toRingHom
      (f:= (e:C(_,_))) he hx hy τ τ' rfl
    rw [hp,toMatrix_id,one_mul,mul_one] at this
    exact Units.ext this.symm
theorem vertex_baseChange [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] (h:K ≤ L) (j:ℕ) :
    letI:= (IntermediateField.inclusion h).toRingHom.toAlgebra
    (F.baseChange h).vertex j = (F.vertex j).baseChange h:= by
  let:= (IntermediateField.inclusion h).toRingHom.toAlgebra
  let G:PathFrame L (L ⊗[K] A) α:= F.baseChange h
  let e:Sol (algebraMap L ℂ) (L ⊗[K] A) ≃ₜ Sol (algebraMap K ℂ) A :=
    Sol.tensorHomeomorph
  let f:A →ₐ[K] (L ⊗[K] A):= Algebra.TensorProduct.includeRight
  refine F.vertex_eq h G f e (fun _ _ => rfl) rfl ?_
    (point_eq h F.x) (point_eq h F.y) j
  dsimp only [G,baseChange,f]
variable {B β:Type} [Finite β] [DecidableEq β] [CommRing B] [Algebra K B]
  [SmoothCurve K B] (G:PathFrame K B β)
theorem isHom_push [CurveTopo] [Perfect] [ProGalois]
    (f:B →ₐ[K] A)
    (g:C(Sol (algebraMap K ℂ) A,Sol (algebraMap K ℂ) B))
    (hg:∀ x b,g x b = x (f b))
    (hx:g F.xc = G.xc) (hy:g F.yc = G.yc)
    (j:ℕ) (S:Set Nat.Primes) :
    (F.sys j S).IsHom (G.sys j S) (toMatrix (F.b.push ℂ j G.b g F.xc F.yc)):= by
  have P {R:Type} [CommRing R] (φ:R →+* ℂ) :
      (toMatrix (F.b.push R j G.b g F.xc F.yc)).map φ =
        toMatrix (F.b.push ℂ j G.b g F.xc F.yc):= by
    rw [toMatrix_map_iff]
    exact F.b.map_push G.b g φ _ _
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_,P (algebraMap ℚ ℂ)⟩
  · obtain ⟨D,hD⟩:= F.b.compGL_push (x:= F.xc) (y:= F.yc) G.b F.basis G.basis j f g hg
      (fun a => ⟨F.x a,rfl⟩) (fun a => ⟨F.y a,rfl⟩)
    rw [hx,hy] at hD
    rw [RSys.dR,sys,sys,Vertex.sys_P,Vertex.sys_P,
      vertex_P,vertex_P,← hD,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
    exact (isRationalPoint_matrix_iff_range.mpr ⟨D,rfl⟩).weaken (nf_le_qbar K)
  · intro i
    let p:Nat.Primes:= i.1
    letI:Fact (Nat.Prime p.val):= ⟨p.prop⟩
    let σ:= (Arith.Local.stdEmbInt p.val).comp (ZHat.proj p)
    have:= congrArg (fun M => M.map σ) (F.b.gal_natural j F.x F.y G.b G.x G.y f.toRingHom
      (f:= g) hg hx hy i.2 i.2 rfl)
    rw [Matrix.map_mul,Matrix.map_mul,P] at this
    exact this.symm
end PathFrame
variable {X:RSys qbar (↥S × ↥(GK K)) ι}
variable [NumberField K] [CurveTopo] [Perfect]
theorem PathGenerated.matrixField_le [IteratedComparison] (h:PathGenerated X) :
    matrixField qbar X.P ≤ periodField :=
  RSys.Pred.generate_le (by
    rintro _ _ _ _ ⟨F,j⟩
    rw [matrixField_le_iff]
    exact F.b.compGL_period F.basis j (F.x.algebraic_extend _) (F.y.algebraic_extend _))
    (RSys.tensorClosed_matrixField_le periodField) _ _ _ X h
variable [ProGalois]
theorem PathGenerated.restrict [NumberField L] (p:PathGenerated X)
    (h:K ≤ L) (t:T ⊆ S) :
    PathGenerated (sysRestrict h t X):= by
  refine RSys.Pred.Generate.restrict p le_rfl _ ?_
  rintro _ _ _ _ ⟨F,j⟩
  rw [PathFrame.sys,← Vertex.baseChange_sys,← PathFrame.vertex_baseChange]
  let:= (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact (F.baseChange h).pathGenerated _ _
theorem PathGenerated.base [NumberField L] (p:PathGenerated X) (h:K ≤ L) :
    PathGenerated (sysBase h X) :=
  p.restrict _ _
section
variable [Shrinking] [FreeCurve]
theorem PathFrame.subquotient_cover [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F:PathFrame K A α) :
    ∃ (D:Line K) (B:Cover D) (β:Type) (_:Finite β) (_:DecidableEq β)
      (G:PathFrame K B β),∀ j S,(F.sys j S).Subquotient (G.sys j S):= by
  classical
  obtain ⟨P,hP⟩:= Shrinking.rational {F.x,F.y}
  have hx:IsUnit (F.x P.s):= (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have hy:IsUnit (F.y P.s):= (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have:= (P.connected_iff _).mpr F.connected
  obtain ⟨β,_,G,hGx,hGy⟩:= exists_frame
    (F.x.liftAway P.B P.s hx) (F.y.liftAway P.B P.s hy)
  refine ⟨P.L,P.B,β,inferInstance,inferInstance,G,fun j S => ?_⟩
  refine .of_epi (G.isHom_push F (IsScalarTower.toAlgHom K A P.B)
    (Sol.restrictC A) (fun _ _ => rfl) ?_ ?_ j S) ?_
  · change ((G.x.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGx,Sol.restrict_liftAway]
  · change ((G.y.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGy,Sol.restrict_liftAway]
  · rintro v
    obtain ⟨w,rfl⟩:= Series.coeffEquiv.surjective v
    obtain ⟨u,rfl⟩:= G.b.push_surjective F.b _ G.xc G.yc (P.surjective_path _ _ _) w
    exact ⟨u.coeff,Series.toMatrix_mulVec ..⟩
theorem pathGenerated_le (p:RSys.Pred qbar (↥S × ↥(GK K))) (hp:p.TensorClosed)
    (hcov:∀ (D:Line K) (B:Cover D) (β:Type) [Finite β] [DecidableEq β]
      (G:PathFrame K B β) j,p (G.sys j S)) :
    PathGenerated ≤ p:= by
  apply RSys.Pred.generate_le _ hp
  rintro _ _ _ _ ⟨F,j⟩
  obtain ⟨D,B,β,_,_,G,h⟩:= F.subquotient_cover
  exact hp.subquotient (hcov ..) (h j S)
theorem PathGenerated.exists_vertex (h:PathGenerated X)
    (W:∀ {n:Type} [DecidableEq n] [Fintype n],Vertex K n→ Prop)
    (h0:∃ (n:FI) (V:Vertex K n),W V)
    (hs:∀ {n m:Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {V:Vertex K n} {U:Vertex K m},W V→ W U→ W (V.sum U))
    (hcov:∀ (D:Line K) (B:Cover D) (β:Type) [Finite β] [DecidableEq β]
      (G:PathFrame K B β) j,W (G.vertex j)) :
    ∃ (n:FI) (V:Vertex K n),W V ∧ X.GeneratedBy (V.sys S):= by
  let I:= Σ n:FI,{V:Vertex K n // W V}
  let u (i:I):= (i.2.val.sys S).Principal
  have:Nonempty I:= by obtain ⟨n,V,hV⟩:= h0; exact ⟨⟨n,V,hV⟩⟩
  have cl:(⨆ i,u i).TensorClosed:= by
    apply RSys.Pred.tensorClosed_iSup_of_directed (fun _ => RSys.tensorClosed_principal _)
    rintro ⟨n,V,hV⟩ ⟨m,U,hU⟩
    use ⟨⟨_⟩,V.sum U,hs hV hU⟩
    change (V.sys S).Principal ≤ ((V.sum U).sys S).Principal ∧
      (U.sys S).Principal ≤ ((V.sum U).sys S).Principal
    rw [Vertex.sum_sys]
    obtain ⟨a,b⟩:= (RSys.sum_generatedBy_iff (V.sys S) (U.sys S) _).mp (.refl _)
    exact ⟨a.principal_le,b.principal_le⟩
  have cov:PathGenerated ≤ ⨆ i,u i:= by
    refine pathGenerated_le _ cl ?_
    intro D B β _ _ G j
    rw [RSys.Pred.iSup_iff]
    exact ⟨⟨⟨_⟩,G.vertex j,hcov ..⟩,RSys.GeneratedBy.refl _⟩
  obtain ⟨⟨n,V,hV⟩,e⟩:= (RSys.Pred.iSup_iff _ _).mp (cov _ _ _ X h)
  exact ⟨n,V,hV,e⟩
theorem PathGenerated.exists_ready (h:PathGenerated X)
    (Q:Prop) [CoverReady Q] [Closure] (hK:Dense (K:Set ℂ)) :
    ∃ (n:FI) (V:Vertex K n),
      Continuous V.gal ∧ V.Ready Q ∧ X.GeneratedBy (V.sys S):= by
  simp only [← and_assoc]
  refine h.exists_vertex (fun V => Continuous V.gal ∧ V.Ready Q) ?_ ?_ ?_
  · exact ⟨⟨Empty⟩,Vertex.unit K _,continuous_const,Closure.empty _⟩
  · rintro n m _ _ _ _ _ _ ⟨hV,h⟩ ⟨hU,g⟩
    exact ⟨Vertex.continuous_gal_sum hV hU,h.sum g⟩
  · intro D B β _ _ G j
    exact ⟨G.continuous_gal _,CoverReady.ready hK B G _⟩
end
theorem tensorClosed_potentialPathGenerated :
    RSys.Pred.TensorClosed (PotentialPathGenerated (K:= K) (S:= S)) where
  unit:= PathGenerated.potential .unit
  sum:= by
    rintro _ _ _ _ _ _ X Y ⟨L,_,h,p⟩ ⟨L',_,g,q⟩
    exact ⟨L ⊔ L',inferInstance,h.trans le_sup_left,
      (p.base le_sup_left).sum (q.base le_sup_right)⟩
  tens:= by
    rintro _ _ _ _ _ _ X Y ⟨L,_,h,p⟩ ⟨L',_,g,q⟩
    exact ⟨L ⊔ L',inferInstance,h.trans le_sup_left,
      (p.base le_sup_left).tens (q.base le_sup_right)⟩
  dual:= by
    rintro _ _ _ _ ⟨L,_,h,p⟩
    exact ⟨L,inferInstance,h,p.dual⟩
  subquotient:= by
    rintro _ _ _ _ _ _ X Y ⟨L,_,h,p⟩ g
    exact ⟨L,inferInstance,h,p.subquotient (g.restrict le_rfl _)⟩
omit [NumberField K] in
theorem PotentialPathGenerated.restrict [NumberField L] (p:PotentialPathGenerated X)
    (h:K ≤ L) (t:T ⊆ S) :
    PotentialPathGenerated (sysRestrict h t X):= by
  obtain ⟨M,_,g,p⟩:= p
  exact ⟨L ⊔ M,inferInstance,le_sup_left,PathGenerated.restrict p le_sup_right t⟩
theorem PotentialPathGenerated.of_span (h:∀ W:Submodule ℂ (ι→ ℂ),W ≠ ⊤ →
    ∃ (M:IntermediateField ℚ ℂ) (_:NumberField M) (h:K ≤ M) (n:FI)
      (Y:RSys qbar (↥S × ↥(GK M)) n) (f:Matrix ι n ℂ),
        PathGenerated Y ∧ Y.IsHom (sysBase h X) f ∧ ¬ f.mulVecLin.range ≤ W) :
    PotentialPathGenerated X:= by
  suffices hh:∀ W:Submodule ℂ (ι→ ℂ),
      ∀ (M:IntermediateField ℚ ℂ) (_:NumberField M) (h:K ≤ M) (n:FI)
        (Y:RSys qbar (↥S × ↥(GK M)) n) (f:Matrix ι n ℂ),
        PathGenerated Y→ Y.IsHom (sysBase h X) f→ f.mulVecLin.range = W →
        PotentialPathGenerated X from
    hh _ K inferInstance le_rfl ⟨_⟩ _ 0 .unit (RSys.isHom_zero ..) rfl
  intro W
  induction W using (show WellFounded (fun a b:Submodule ℂ (ι→ ℂ) => b < a) from wellFounded_gt).induction with
  | h W ih =>
    rintro M _ p n Y f hY hf rfl
    by_cases e:f.mulVecLin.range = ⊤
    · exact ⟨M,inferInstance,p,hY.subquotient (.of_epi hf (LinearMap.range_eq_top.mp e))⟩
    obtain ⟨N,_,q,m,Z,g,hZ,hg,hg'⟩:= h _ e
    let a:M ≤ M ⊔ N:= le_sup_left
    let b:N ≤ M ⊔ N:= le_sup_right
    have hf':(sysBase a Y).IsHom (sysBase (p.trans a) X) f :=
      hf.restrict le_rfl _
    have hg'':(sysBase b Z).IsHom (sysBase (p.trans a) X) g :=
      hg.restrict le_rfl _
    refine ih _ ?_ (M ⊔ N) inferInstance (p.trans a) ⟨n ⊕ m⟩
      ((sysBase a Y).sum (sysBase b Z)) (fromCols f g)
      ((hY.base a).sum (hZ.base b)) (hf'.fromCols hg'') rfl
    change f.mulVecLin.range < (fromCols f g).mulVecLin.range
    rw [lt_iff_le_not_ge]
    constructor
    · rintro _ ⟨x,rfl⟩
      exact ⟨Sum.elim x 0,by simp⟩
    · intro e
      refine hg' (le_trans ?_ e)
      rintro _ ⟨x,rfl⟩
      exact ⟨Sum.elim 0 x,by simp⟩
end OAT.Curves
end
end
end

-- Curves.CaptureSpec
section
section
namespace OAT.Curves
open Drive Groups
variable {K:IntermediateField ℚ ℂ}
public inductive Loops:∀ {ι:Type} [DecidableEq ι] [Fintype ι],Vertex K ι→ Prop
  | frame {L:Line K} (hL:2 ≤ (L.poles (algebraMap K ℂ)).card)
      (A:Cover L) (hA:GeoConn K A) {α:Type} [Finite α] [DecidableEq α]
      (F:PathFrame K A α) (he:F.x = F.y)
      (j:ℕ) (hj:0 < j):Loops (F.vertex j)
  | sum {ι κ:Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
      {V:Vertex K ι} {W:Vertex K κ} :
      Loops V→ Loops W→ Loops (V.sum W)
public class LoopCapture:Prop where
  capture (E:IntermediateField ℚ ℂ) [NumberField E]
    {s:Set ℂ} (hs:s.Finite) (h:s ⊆ periodField) :
    ∃ (K:IntermediateField ℚ ℂ),NumberField K ∧ E ≤ K ∧ Complex.I ∈ K ∧
      ∃ (ι:Type) (_:DecidableEq ι) (_:Fintype ι) (V:Vertex K ι),
        Loops V ∧ s ⊆ matrixField qbar V.P
lemma matrixField_sum {ι κ:Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ] (V:Vertex K ι) (W:Vertex K κ) :
    matrixField qbar (V.sum W).P = matrixField qbar V.P ⊔ matrixField qbar W.P :=
  matrixField_glSum qbar V.P W.P
lemma LoopCapture.lower [LoopCapture] (E:IntermediateField ℚ ℂ) [NumberField E]
    (M:IntermediateField qbar ℂ)
    (h:∀ (K:IntermediateField ℚ ℂ) [NumberField K],E ≤ K→ Complex.I ∈ K →
      ∀ (L:Line K),2 ≤ (L.poles (algebraMap K ℂ)).card →
      ∀ (A:Cover L),GeoConn K A →
      ∀ {α:Type} [Finite α] [DecidableEq α] (F:PathFrame K A α),F.x = F.y →
      ∀ j:ℕ,0 < j→ matrixField qbar (F.vertex j).P ≤ M) :
    periodField ≤ M:= by
  intro z hz
  obtain ⟨K,_,hK,hI,ι,_,_,V,hV,hz⟩ :=
    capture E (Set.finite_singleton z) (Set.singleton_subset_iff.mpr hz)
  suffices matrixField qbar V.P ≤ M from this (hz rfl)
  clear hz
  induction hV with
  | frame hL A hA F he j hj => exact h K hK hI _ hL A hA F he j hj
  | sum _ _ ih jh => rw [matrixField_sum]; exact sup_le ih jh
end OAT.Curves
end
end


namespace OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  OAT.Curves.CurveTopo →
  OAT.Curves.CurveConn →
  OAT.Curves.FreeCover →
  OAT.Curves.FreeCurve →
  OAT.Curves.Perfect →
  OAT.Curves.CurveComponents →
  OAT.Curves.IteratedComparison →
  OAT.Curves.LoopCapture

def H2 : Prop :=
  OAT.Curves.ProGalois →
  OAT.Curves.Perfect →
  OAT.Curves.CurveTopo →
  OAT.Curves.CurveComponents →
  OAT.Curves.Cover.WindowKit →
  OAT.Curves.CurveConn →
  OAT.Curves.FreeCurve →
  OAT.Curves.LoopCapture →
  OAT.Curves.Cover.HasTransferQual →
  OAT.Curves.Continuation.ContinuationClaim →
  OAT.CurvePeriods.ArcPrimitivesGenerate

theorem main : H1 → H2 → OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro cap gen t c v f p d i g w
  exact gen g p t d w c f (cap t c v f p d i)

end OMA.R_mo_468790_R3_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
