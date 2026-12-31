import OMAStatements.S_mo_229946

-- Problem: mo-229946
-- Credit: @julianibarz

open scoped TensorProduct Kronecker
open Matrix

namespace MO229946

section Witness

variable {K : Type*} [Field K] {n : ℕ}

abbrev Mat (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

def d (K : Type*) [Semiring K] (i : Fin n) : K := (i.val + 1 : ℕ)

def A (K : Type*) [Semiring K] (n : ℕ) : Mat K n := diagonal (d K)

def J (K : Type*) [One K] (n : ℕ) : Mat K n := fun _ _ => 1

def B (K : Type*) [Semiring K] (n : ℕ) : Mat K n := 1 + J K n

section

variable [CharZero K]

lemma d_inj : Function.Injective (d K : Fin n → K) := by
  intro i j h
  apply Fin.ext
  have := Nat.cast_injective (R := K) h
  omega

lemma trA (hn : 0 < n) : (A K n).trace ≠ 0 := by
  rw [A, trace_diagonal]
  change (∑ i : Fin n, ((i.val + 1 : ℕ) : K)) ≠ 0
  rw [← Nat.cast_sum, Nat.cast_ne_zero]
  exact (Finset.sum_pos (fun _ _ => by omega) ⟨⟨0, hn⟩, Finset.mem_univ _⟩).ne'

lemma unitA : IsUnit (A K n) := by
  rw [A, Matrix.isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => by exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val))

lemma unitB : IsUnit (B K n) := by
  have hJ : J K n * J K n = (n : K) • J K n := by
    ext i j
    simp [Matrix.mul_apply, J]
  have hn : (1 : K) + n ≠ 0 := by exact_mod_cast (show 1 + n ≠ 0 by omega)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨1 - ((1 + (n : K))⁻¹) • J K n, ?_⟩
  have hs : J K n + (n : K) • J K n = (1 + (n : K)) • J K n := by
    rw [add_smul, one_smul]
  rw [B, mul_sub, mul_one, Matrix.mul_smul, add_mul, one_mul, hJ, hs,
    smul_smul, inv_mul_cancel₀ hn, one_smul, add_sub_cancel_right]

lemma scalar_of_commutes (X : Mat K n) (hA : X * A K n = A K n * X)
    (hB : X * B K n = B K n * X) (k : Fin n) :
    X = X k k • (1 : Mat K n) := by
  have ho (i j : Fin n) (hij : i ≠ j) : X i j = 0 := by
    have eq := congrArg (fun M : Mat K n => M i j) hA
    simp only [A, mul_diagonal, diagonal_mul] at eq
    exact (mul_eq_zero.mp (show X i j * (d K j - d K i) = 0 by
      rw [mul_sub, mul_comm (X i j) (d K i), eq, sub_self])).resolve_right
        (sub_ne_zero.mpr (fun h => hij ((d_inj h).symm)))
  have hdiag : X = diagonal (fun i => X i i) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [diagonal, hij, ho i j hij]
  have heq (i : Fin n) : X i i = X k k := by
    have eq : (diagonal (fun j => X j j) * B K n) i k =
        (B K n * diagonal (fun j => X j j)) i k := by
      conv_rhs at hB => rw [hdiag]
      conv_lhs at hB => rw [hdiag]
      exact congrArg (fun M : Mat K n => M i k) hB
    simp only [mul_diagonal, diagonal_mul] at eq
    by_cases hik : i = k
    · subst i; rfl
    · simpa [B, J, Matrix.one_apply, hik] using eq
  ext i j
  by_cases hij : i = j
  · subst j; simp [heq]
  · simp [hij, ho i j hij]

end

lemma trB : (B K n).trace = ((2 * n : ℕ) : K) := by
  simp [B, J, trace, Matrix.diag, two_mul]

def ptr₁ (M : Matrix (Fin n × Fin n) (Fin n × Fin n) K) : Mat K n :=
  fun i j => ∑ k, M (i,k) (j,k)

def ptr₂ (M : Matrix (Fin n × Fin n) (Fin n × Fin n) K) : Mat K n :=
  fun i j => ∑ k, M (k,i) (k,j)

lemma ptr₁_add (X Y : Matrix (Fin n × Fin n) (Fin n × Fin n) K) :
    ptr₁ (X + Y) = ptr₁ X + ptr₁ Y := by
  ext; simp [ptr₁, Finset.sum_add_distrib]

lemma ptr₂_add (X Y : Matrix (Fin n × Fin n) (Fin n × Fin n) K) :
    ptr₂ (X + Y) = ptr₂ X + ptr₂ Y := by
  ext; simp [ptr₂, Finset.sum_add_distrib]

lemma ptr₁_kron (X Y : Mat K n) : ptr₁ (X ⊗ₖ Y) = Y.trace • X := by
  ext; simp [ptr₁, trace, Matrix.diag, Finset.mul_sum, mul_comm]

lemma ptr₂_kron (X Y : Mat K n) : ptr₂ (X ⊗ₖ Y) = X.trace • Y := by
  ext; simp [ptr₂, trace, Matrix.diag, Finset.sum_mul]

variable [CharZero K]

lemma lie_scalar (X : Mat K n) (k : Fin n)
    (h : (X ⊗ₖ (1 : Mat K n) + (1 : Mat K n) ⊗ₖ X) * (A K n ⊗ₖ B K n) =
      (A K n ⊗ₖ B K n) * (X ⊗ₖ (1 : Mat K n) + (1 : Mat K n) ⊗ₖ X)) :
    X = X k k • (1 : Mat K n) := by
  simp only [add_mul, mul_add, ← mul_kronecker_mul, one_mul, mul_one] at h
  have hn : 0 < n := Nat.zero_le _ |>.trans_lt k.isLt
  apply scalar_of_commutes X _ _ k
  · have eq := congrArg ptr₁ h
    simp only [ptr₁_add, ptr₁_kron, trace_mul_comm X (B K n), add_left_inj] at eq
    exact smul_right_injective _ (show (B K n).trace ≠ 0 by
      rw [trB, Nat.cast_ne_zero]; omega) eq
  · have eq := congrArg ptr₂ h
    simp only [ptr₂_add, ptr₂_kron, trace_mul_comm X (A K n), add_right_inj] at eq
    exact smul_right_injective _ (trA (by omega)) eq

lemma group_scalar (U V : Mat K n) (k : Fin n) (hu : V * U = 1)
    (h : (U ⊗ₖ U) * (A K n ⊗ₖ B K n) * (V ⊗ₖ V) = A K n ⊗ₖ B K n) :
    U = U k k • (1 : Mat K n) := by
  have hn : 0 < n := Nat.zero_le _ |>.trans_lt k.isLt
  simp only [← mul_kronecker_mul] at h
  have ht (X : Mat K n) : (U * X * V).trace = X.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hu, one_mul]
  have hA : U * A K n * V = A K n := by
    have eq := congrArg ptr₁ h
    simp only [ptr₁_kron, ht] at eq
    exact smul_right_injective _ (show (B K n).trace ≠ 0 by
      rw [trB, Nat.cast_ne_zero]; omega) eq
  have hB : U * B K n * V = B K n := by
    have eq := congrArg ptr₂ h
    simp only [ptr₂_kron, ht] at eq
    exact smul_right_injective _ (trA (by omega)) eq
  apply scalar_of_commutes U _ _ k
  · simpa [Matrix.mul_assoc, hu] using congrArg (· * U) hA
  · simpa [Matrix.mul_assoc, hu] using congrArg (· * U) hB

end Witness

section Generic

variable {K : Type*} [Field K] {W E : Type*} [AddCommGroup W] [Module K W]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  {σ : Type*} [Fintype σ] [DecidableEq σ]

-- A linear family of endomorphisms has a polynomial determinant in its parameters.
lemma polynomial_invertibility (coords : W ≃ₗ[K] (σ → K))
    (L : W →ₗ[K] Module.End K E) (w₀ : W) (hw : L w₀ = LinearMap.id) :
    ∃ P : MvPolynomial σ K, MvPolynomial.eval (coords w₀) P ≠ 0 ∧
      ∀ w, MvPolynomial.eval (coords w) P ≠ 0 → Function.Injective (L w) := by
  classical
  let b := Module.finBasis K E
  let M : Matrix _ _ (MvPolynomial σ K) := fun i j =>
    ∑ c, MvPolynomial.X c *
      MvPolynomial.C (LinearMap.toMatrix b b (L (coords.symm (Pi.single c 1))) i j)
  have evalM (w : W) : M.map (MvPolynomial.eval (coords w)) = LinearMap.toMatrix b b (L w) := by
    have hw' : ∑ c, coords w c • coords.symm (Pi.single c 1) = w := by
      apply coords.injective
      rw [map_sum]
      simp_rw [map_smul, LinearEquiv.apply_symm_apply]
      ext j
      simp [Pi.single_apply, Finset.sum_apply]
    ext i j
    change MvPolynomial.eval (coords w) (M i j) = _
    simp only [M, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    conv_rhs => rw [← hw', map_sum, map_sum]
    simp [Matrix.sum_apply, Matrix.smul_apply]
  have evaldet (w : W) : MvPolynomial.eval (coords w) M.det =
      (LinearMap.toMatrix b b (L w)).det := by
    rw [RingHom.map_det]
    change (M.map (MvPolynomial.eval (coords w))).det = _
    rw [evalM]
  refine ⟨M.det, ?_, ?_⟩
  · rw [evaldet, hw, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  · intro w h
    rw [evaldet] at h
    have hu : IsUnit (LinearMap.toMatrixAlgEquiv b (L w)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    have hu' : IsUnit (L w) := (isUnit_map_iff (LinearMap.toMatrixAlgEquiv b) _).mp hu
    obtain ⟨u, hu⟩ := hu'
    rw [← hu]
    intro x y hxy
    have hi (z : E) : (↑u⁻¹ : Module.End K E) ((u : Module.End K E) z) = z :=
      congrArg (fun f : Module.End K E => f z) u.inv_mul
    rw [← hi x, ← hi y, hxy]

end Generic

end MO229946

open scoped TensorProduct Kronecker
open Matrix LinearMap Module OMA.S_mo_229946 MO229946

theorem OMA.solution : type_of% @OMA.S_mo_229946.main := by
  intro K _ _ V _ _ _ hn
  classical
  let n := Module.finrank K V
  let k : Fin n := ⟨0, by omega⟩
  let E := Module.End K V
  let W := Module.End K (V ⊗[K] V)
  let b := Module.finBasis K V
  let bt := b.tensorProduct b
  let e : E ≃ₐ[K] Mat K n := LinearMap.toMatrixAlgEquiv b
  let et : W ≃ₐ[K] Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
    LinearMap.toMatrixAlgEquiv bt
  have map_kron (X Y : E) : et (TensorProduct.map X Y) = e X ⊗ₖ e Y :=
    TensorProduct.toMatrix_map b b b b X Y
  let M₀ := A K n ⊗ₖ B K n
  have hM : IsUnit M₀ := by
    obtain ⟨u, hu⟩ := (unitA (K := K) (n := n))
    obtain ⟨v, hv⟩ := (unitB (K := K) (n := n))
    apply isUnit_iff_exists_inv.mpr
    refine ⟨(↑u⁻¹ : Mat K n) ⊗ₖ (↑v⁻¹ : Mat K n), ?_⟩
    rw [show M₀ = (u : Mat K n) ⊗ₖ (v : Mat K n) by rw [hu, hv],
      ← Matrix.mul_kronecker_mul, u.mul_inv, v.mul_inv, Matrix.one_kronecker_one]
  have hW : IsUnit (et.symm M₀) := hM.map et.symm
  obtain ⟨T₀, hT₀⟩ := hW
  have ht : et (T₀ : W) = M₀ := by rw [hT₀, AlgEquiv.apply_symm_apply]
  have hgroup : ∀ g : Eˣ, diagConj g (T₀ : W) = (T₀ : W) ↔
      ∃ c : Kˣ, (g : E) = c • LinearMap.id := by
    intro g
    constructor
    · intro h
      have heq := congrArg et h
      change et (TensorProduct.map (g : E) (g : E) * (T₀ : W) *
        TensorProduct.map (↑g⁻¹ : E) (↑g⁻¹ : E)) = et (T₀ : W) at heq
      simp only [map_mul, map_kron, ht] at heq
      have hu : e (↑g⁻¹ : E) * e (g : E) = 1 := by rw [← map_mul, g.inv_mul, map_one]
      have hs := group_scalar (e (g : E)) (e (↑g⁻¹ : E)) k hu heq
      let c := e (g : E) k k
      have hg : (g : E) = c • (1 : E) := e.injective (by simpa [c] using hs)
      have hc : c ≠ 0 := by
        intro h0
        have hz : e (g : E) = 0 := by simp [hs, ← show c = e (g : E) k k from rfl, h0]
        simp only [hz, mul_zero] at hu
        exact zero_ne_one (congrArg (fun M : Mat K n => M k k) hu |>.trans (Matrix.one_apply_eq k))
      exact ⟨Units.mk0 c hc, hg⟩
    · rintro ⟨c, hc⟩
      have hmul : TensorProduct.map (g : E) (g : E) *
          TensorProduct.map (↑g⁻¹ : E) (↑g⁻¹ : E) = (1 : W) := by
        rw [← TensorProduct.map_mul, g.mul_inv]
        exact TensorProduct.map_id
      have hs : TensorProduct.map (g : E) (g : E) * (T₀ : W) =
          (T₀ : W) * TensorProduct.map (g : E) (g : E) := by
        change (g : E) = (c : K) • (LinearMap.id : E) at hc
        rw [hc, TensorProduct.map_smul_left (c : K) (LinearMap.id : E),
          TensorProduct.map_smul_right (c : K) (LinearMap.id : E), TensorProduct.map_id]
        change ((c : K) • ((c : K) • (1 : W))) * (T₀ : W) =
          (T₀ : W) * ((c : K) • ((c : K) • (1 : W)))
        rw [smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, mul_one]
      change TensorProduct.map (g : E) (g : E) * (T₀ : W) *
        TensorProduct.map (↑g⁻¹ : E) (↑g⁻¹ : E) = (T₀ : W)
      rw [hs, mul_assoc, hmul, mul_one]
  -- A diagonal entry gives a linear complement to the scalar endomorphisms.
  let coord : E →ₗ[K] K := (Matrix.entryLinearMap K K k k).comp e.toLinearMap
  have hcoord : coord (1 : E) = 1 := by
    change e (1 : E) k k = 1
    rw [map_one, Matrix.one_apply_eq]
  let ad : E →ₗ[K] W :=
    { toFun := diagAdjoint
      map_add' := by
        intro X Y
        rw [diagAdjoint, diagAdjoint, diagAdjoint,
          TensorProduct.map_add_left X Y (LinearMap.id : E),
          TensorProduct.map_add_right (LinearMap.id : E) X Y]
        abel
      map_smul' := by
        intro c X
        rw [diagAdjoint, diagAdjoint, TensorProduct.map_smul_left c X (LinearMap.id : E),
          TensorProduct.map_smul_right c (LinearMap.id : E) X, smul_add]
        rfl }
  let F := LinearMap.ker coord
  let C : W →ₗ[K] F →ₗ[K] W :=
    { toFun := fun T =>
        { toFun := fun X => ad X * T - T * ad X
          map_add' := by
            intro X Y
            change ad ((X : E) + (Y : E)) * T - T * ad ((X : E) + (Y : E)) = _
            simp only [map_add, add_mul, mul_add]
            abel
          map_smul' := by
            intro c X
            change ad (c • (X : E)) * T - T * ad (c • (X : E)) = _
            simp [map_smul, smul_sub] }
      map_add' := by
        intro T U
        ext X : 1
        change ad X * (T + U) - (T + U) * ad X =
          (ad X * T - T * ad X) + (ad X * U - U * ad X)
        simp only [mul_add, add_mul]
        abel
      map_smul' := by
        intro c T
        ext X : 1
        change ad X * (c • T) - (c • T) * ad X = c • (ad X * T - T * ad X)
        rw [mul_smul_comm, smul_mul_assoc, smul_sub] }
  have hC : LinearMap.ker (C (T₀ : W)) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro X hX
    change diagAdjoint (X : E) * (T₀ : W) - (T₀ : W) * diagAdjoint (X : E) = 0 at hX
    have heq := congrArg et (sub_eq_zero.mp hX)
    simp only [map_mul, diagAdjoint, map_add, map_kron, ht] at heq
    have hid : e (LinearMap.id : E) = 1 := map_one e
    rw [hid] at heq
    have hs := lie_scalar (e (X : E)) k heq
    have hc : e (X : E) k k = 0 := X.property
    apply Subtype.ext
    apply e.injective
    simpa [hc] using hs
  -- A left inverse at the witness makes the restricted commutator square.
  obtain ⟨D, hD⟩ := (C (T₀ : W)).exists_leftInverse_of_injective hC
  let L : W →ₗ[K] Module.End K F :=
    { toFun := fun T => D.comp (C T)
      map_add' := by intro T U; rw [map_add, LinearMap.comp_add]
      map_smul' := by intro c T; rw [map_smul, LinearMap.comp_smul]; rfl }
  let coords := et.toLinearEquiv.trans
    ((Matrix.ofLinearEquiv K).symm.trans (LinearEquiv.curry K K _ _).symm)
  obtain ⟨P, hP, hP'⟩ := polynomial_invertibility coords L (T₀ : W) hD
  refine ⟨T₀, P, hgroup, ?_, hP, ?_⟩
  · intro hp
    apply hP
    simp [hp]
  intro T hT
  have hinj := hP' T hT
  have hscalar (c : K) : diagAdjoint (c • (1 : E)) * T = T * diagAdjoint (c • (1 : E)) := by
    change diagAdjoint (c • (LinearMap.id : E)) * T =
      T * diagAdjoint (c • (LinearMap.id : E))
    simp only [diagAdjoint, TensorProduct.map_smul_left c (LinearMap.id : E) (LinearMap.id : E),
      TensorProduct.map_smul_right c (LinearMap.id : E) (LinearMap.id : E), TensorProduct.map_id]
    change (c • (1 : W) + c • (1 : W)) * T = T * (c • (1 : W) + c • (1 : W))
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hspan : infStab T = Submodule.span K {LinearMap.id} := by
    ext X
    rw [Submodule.mem_span_singleton]
    change diagAdjoint X * T = T * diagAdjoint X ↔ _
    constructor
    · intro hX
      let X' : F := ⟨X - coord X • (1 : E), by
        change coord (X - coord X • (1 : E)) = 0
        simp [hcoord]⟩
      have hX' : C T X' = 0 := by
        change ad (X - coord X • (1 : E)) * T - T * ad (X - coord X • (1 : E)) = 0
        rw [map_sub, sub_mul, mul_sub]
        change (diagAdjoint X * T - diagAdjoint (coord X • (1 : E)) * T) -
          (T * diagAdjoint X - T * diagAdjoint (coord X • (1 : E))) = 0
        rw [hX, hscalar, sub_self]
      have hz : X' = 0 := hinj (by change D (C T X') = D (C T 0); simp [hX'])
      exact ⟨coord X, (sub_eq_zero.mp (congrArg Subtype.val hz)).symm⟩
    · rintro ⟨c, rfl⟩
      exact hscalar c
  refine ⟨hspan, ?_⟩
  rw [hspan, finrank_span_singleton]
  intro h
  have h1 := congrArg coord h
  change coord (1 : E) = coord 0 at h1
  rw [hcoord, map_zero] at h1
  exact one_ne_zero h1
