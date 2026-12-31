import Mathlib

/-!
# MathOverflow 448650: Invariant weights associated to algebraic quantum groups

Let `(A, Δ)` be an algebraic quantum group in the sense of Van Daele, with positive left integral
`φ` and positive right integral `ψ`. Let `H` be the GNS Hilbert space of `(A, ψ)`, let
`π : A → B(H)` be the GNS *-representation, let `M = π(A)''` be the associated von Neumann
algebra, and let `V` be the multiplicative unitary implementing the extended coproduct on `M`.

The canonical Plancherel weight `plancherelWeight` on `M_+` extends `ψ` on `A ∩ M_+`.
The problem asks to prove that every right-invariant normal semifinite faithful weight `θ`
on `M_+` extending `ψ` on `A ∩ M_+` coincides with the canonical Plancherel weight.
-/

open scoped TensorProduct

namespace OMA.S_mo_448650

/-- An algebraic quantum group in the sense of Van Daele: a non-degenerate associative
*-algebra over `ℂ` equipped with bijective Galois maps `T1, T2` satisfying multiplier
compatibility and coassociativity, together with positive faithful left and right integrals
`φ` and `ψ`. -/
structure AlgebraicQuantumGroup where
  A : Type
  instRing : NonUnitalRing A
  instMod : Module ℂ A
  instSMulComm : SMulCommClass ℂ A A
  instScalarTower : IsScalarTower ℂ A A
  instStarRing : StarRing A
  instStarMod : StarModule ℂ A
  nondeg_left : ∀ a : A, (∀ b : A, a * b = 0) → a = 0
  nondeg_right : ∀ a : A, (∀ b : A, b * a = 0) → a = 0
  T1 : TensorProduct ℂ A A →ₗ[ℂ] TensorProduct ℂ A A
  T2 : TensorProduct ℂ A A →ₗ[ℂ] TensorProduct ℂ A A
  T1_bijective : Function.Bijective T1
  T2_bijective : Function.Bijective T2
  T1_T2_compat :
    ∀ a b c : A,
      TensorProduct.map (LinearMap.mulLeft ℂ a) LinearMap.id (T1 (b ⊗ₜ[ℂ] c)) =
        TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ c) (T2 (a ⊗ₜ[ℂ] b))
  coassoc :
    (TensorProduct.map T2 LinearMap.id).comp
        ((TensorProduct.assoc ℂ A A A).symm.toLinearMap.comp
          ((TensorProduct.map LinearMap.id T1).comp
            (TensorProduct.assoc ℂ A A A).toLinearMap)) =
      (TensorProduct.assoc ℂ A A A).symm.toLinearMap.comp
        ((TensorProduct.map LinearMap.id T1).comp
          ((TensorProduct.assoc ℂ A A A).toLinearMap.comp
            (TensorProduct.map T2 LinearMap.id)))
  φ : A →ₗ[ℂ] ℂ
  φ_ne_zero : φ ≠ 0
  φ_pos : ∀ a : A, 0 ≤ (φ (star a * a)).re ∧ (φ (star a * a)).im = 0
  φ_faithful : ∀ a : A, φ (star a * a) = 0 → a = 0
  φ_left_inv :
    ∀ a b : A,
      TensorProduct.rid ℂ A (TensorProduct.map LinearMap.id φ (T2 (a ⊗ₜ[ℂ] b))) = φ b • a
  ψ : A →ₗ[ℂ] ℂ
  ψ_ne_zero : ψ ≠ 0
  ψ_pos : ∀ a : A, 0 ≤ (ψ (star a * a)).re ∧ (ψ (star a * a)).im = 0
  ψ_faithful : ∀ a : A, ψ (star a * a) = 0 → a = 0
  ψ_right_inv :
    ∀ a b : A,
      TensorProduct.lid ℂ A (TensorProduct.map ψ LinearMap.id (T1 (a ⊗ₜ[ℂ] b))) = ψ a • b

instance (Q : AlgebraicQuantumGroup) : NonUnitalRing Q.A := Q.instRing
instance (Q : AlgebraicQuantumGroup) : Module ℂ Q.A := Q.instMod
instance (Q : AlgebraicQuantumGroup) : SMulCommClass ℂ Q.A Q.A := Q.instSMulComm
instance (Q : AlgebraicQuantumGroup) : IsScalarTower ℂ Q.A Q.A := Q.instScalarTower
instance (Q : AlgebraicQuantumGroup) : StarRing Q.A := Q.instStarRing
instance (Q : AlgebraicQuantumGroup) : StarModule ℂ Q.A := Q.instStarMod

/-- GNS Hilbert space `H` and GNS *-representation `π : A → B(H)` associated to the positive
right integral `ψ` of an algebraic quantum group `Q`. -/
structure GNSData (Q : AlgebraicQuantumGroup) where
  H : Type
  instNorm : NormedAddCommGroup H
  instInner : InnerProductSpace ℂ H
  instComplete : CompleteSpace H
  Λ : Q.A →ₗ[ℂ] H
  Λ_inner : ∀ a b : Q.A, @inner ℂ H instInner.toInner (Λ a) (Λ b) = Q.ψ (star a * b)
  Λ_dense : DenseRange Λ
  π : Q.A →ₗ[ℂ] (H →L[ℂ] H)
  π_mul : ∀ a b : Q.A, π (a * b) = π a * π b
  π_star : ∀ a : Q.A, π (star a) = star (π a)
  π_apply_Λ : ∀ a b : Q.A, π a (Λ b) = Λ (a * b)

instance {Q : AlgebraicQuantumGroup} (gns : GNSData Q) : NormedAddCommGroup gns.H := gns.instNorm
instance {Q : AlgebraicQuantumGroup} (gns : GNSData Q) : InnerProductSpace ℂ gns.H := gns.instInner
instance {Q : AlgebraicQuantumGroup} (gns : GNSData Q) : CompleteSpace gns.H := gns.instComplete

/-- Positivity of a bounded linear operator on a complex Hilbert space. -/
def IsPositiveOp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint x ∧ ∀ ξ : H, 0 ≤ (@inner ℂ H _ ξ (x ξ)).re

/-- Membership in the commutant `π(A)'` inside `B(H)`. -/
def inCommutant {Q : AlgebraicQuantumGroup} (gns : GNSData Q)
    (T : gns.H →L[ℂ] gns.H) : Prop :=
  ∀ a : Q.A, T * gns.π a = gns.π a * T

/-- Membership in the von Neumann algebra `M = π(A)''` inside `B(H)`. -/
def inVNA {Q : AlgebraicQuantumGroup} (gns : GNSData Q)
    (x : gns.H →L[ℂ] gns.H) : Prop :=
  ∀ T : gns.H →L[ℂ] gns.H, inCommutant gns T → T * x = x * T

/-- `R ∈ B(H)` is the right multiplication operator associated to a right-bounded vector `ξ ∈ H`. -/
def RightMultOp {Q : AlgebraicQuantumGroup} (gns : GNSData Q)
    (ξ : gns.H) (R : gns.H →L[ℂ] gns.H) : Prop :=
  ∀ a : Q.A, R (gns.Λ a) = gns.π a ξ

/-- The canonical Plancherel weight `ψ̃` on `M_+` associated to the GNS construction of `(A, ψ)`. -/
noncomputable def plancherelWeight {Q : AlgebraicQuantumGroup} (gns : GNSData Q)
    (x : gns.H →L[ℂ] gns.H) : ENNReal :=
  sInf { r : ENNReal |
    ∃ (y : gns.H →L[ℂ] gns.H) (η : gns.H),
      inVNA gns y ∧ star y * y = x ∧
      (∀ (ξ : gns.H) (R : gns.H →L[ℂ] gns.H), RightMultOp gns ξ R → y ξ = R η) ∧
      r = ENNReal.ofReal (‖η‖ ^ 2) }

/-- Multiplicative unitary `V` on the Hilbert tensor square `K ≃ H ⊗₂ H`, implementing
the extended coproduct `Δ_M(x) = V (x ⊗ 1) V*` on `M`. -/
structure MultUnitaryData (Q : AlgebraicQuantumGroup) (gns : GNSData Q) where
  K : Type
  instNorm : NormedAddCommGroup K
  instInner : InnerProductSpace ℂ K
  instComplete : CompleteSpace K
  ι : gns.H →ₗ[ℂ] gns.H →ₗ[ℂ] K
  ι_inner :
    ∀ ξ₁ ξ₂ η₁ η₂ : gns.H,
      @inner ℂ K instInner.toInner (ι ξ₁ η₁) (ι ξ₂ η₂) =
        @inner ℂ gns.H _ ξ₁ ξ₂ * @inner ℂ gns.H _ η₁ η₂
  V : K ≃ₗᵢ[ℂ] K
  leftAmplify : (gns.H →L[ℂ] gns.H) → (K →L[ℂ] K)
  leftAmplify_apply :
    ∀ (x : gns.H →L[ℂ] gns.H) (ξ η : gns.H), leftAmplify x (ι ξ η) = ι (x ξ) η
  V_T1 :
    ∀ a b : Q.A,
      V.symm (ι (gns.Λ a) (gns.Λ b)) =
        TensorProduct.lift ((ι.comp gns.Λ).compl₂ gns.Λ) (Q.T1 (a ⊗ₜ[ℂ] b))

instance {Q : AlgebraicQuantumGroup} {gns : GNSData Q} (multU : MultUnitaryData Q gns) :
    NormedAddCommGroup multU.K := multU.instNorm
instance {Q : AlgebraicQuantumGroup} {gns : GNSData Q} (multU : MultUnitaryData Q gns) :
    InnerProductSpace ℂ multU.K := multU.instInner
instance {Q : AlgebraicQuantumGroup} {gns : GNSData Q} (multU : MultUnitaryData Q gns) :
    CompleteSpace multU.K := multU.instComplete

/-- `s = (id ⊗ ω_η)(Δ_M(x))` is the vector-functional slice of the extended coproduct
`Δ_M(x) = V (x ⊗ 1) V*` at `η ∈ H`. -/
def IsCoproductSlice {Q : AlgebraicQuantumGroup} {gns : GNSData Q}
    (multU : MultUnitaryData Q gns) (x : gns.H →L[ℂ] gns.H) (η : gns.H)
    (s : gns.H →L[ℂ] gns.H) : Prop :=
  inVNA gns s ∧
    ∀ ξ₁ ξ₂ : gns.H,
      @inner ℂ gns.H _ ξ₁ (s ξ₂) =
        @inner ℂ multU.K _
          (multU.V.symm (multU.ι ξ₁ η))
          (multU.leftAmplify x (multU.V.symm (multU.ι ξ₂ η)))

/-- A right-invariant normal semifinite faithful (nsf) weight `θ : M_+ → [0, ∞]` extending
the positive right integral `ψ` on `A ∩ M_+`. -/
structure RightInvNSFWeight (Q : AlgebraicQuantumGroup) (gns : GNSData Q)
    (multU : MultUnitaryData Q gns) where
  val : (gns.H →L[ℂ] gns.H) → ENNReal
  val_zero : val 0 = 0
  val_add :
    ∀ x y : gns.H →L[ℂ] gns.H,
      inVNA gns x → IsPositiveOp x → inVNA gns y → IsPositiveOp y →
        val (x + y) = val x + val y
  val_smul :
    ∀ (c : ℝ), 0 ≤ c → ∀ x : gns.H →L[ℂ] gns.H,
      inVNA gns x → IsPositiveOp x → val ((c : ℂ) • x) = ENNReal.ofReal c * val x
  idx : Type
  vec : idx → gns.H
  normal :
    ∀ x : gns.H →L[ℂ] gns.H,
      inVNA gns x → IsPositiveOp x →
        val x = ∑' i : idx, ENNReal.ofReal (@inner ℂ gns.H _ (vec i) (x (vec i))).re
  faithful :
    ∀ x : gns.H →L[ℂ] gns.H, inVNA gns x → IsPositiveOp x → val x = 0 → x = 0
  semifinite :
    ∀ x : gns.H →L[ℂ] gns.H, inVNA gns x → IsPositiveOp x → x ≠ 0 →
      ∃ y : gns.H →L[ℂ] gns.H,
        inVNA gns y ∧ IsPositiveOp y ∧ y ≠ 0 ∧ IsPositiveOp (x - y) ∧ val y ≠ ⊤
  extends_ψ :
    ∀ a : Q.A, IsPositiveOp (gns.π a) → val (gns.π a) = ENNReal.ofReal (Q.ψ a).re
  right_inv :
    ∀ (x : gns.H →L[ℂ] gns.H) (η : gns.H) (s : gns.H →L[ℂ] gns.H),
      inVNA gns x → IsPositiveOp x → IsCoproductSlice multU x η s →
        val s = val x * ENNReal.ofReal (‖η‖ ^ 2)

/-- MathOverflow 448650: Every right-invariant normal semifinite faithful weight on `M_+`
extending `ψ` on `A ∩ M_+` coincides with the canonical Plancherel weight `plancherelWeight`. -/
theorem main :
    ∀ (Q : AlgebraicQuantumGroup) (gns : GNSData Q) (multU : MultUnitaryData Q gns)
      (θ : RightInvNSFWeight Q gns multU) (x : gns.H →L[ℂ] gns.H),
      inVNA gns x → IsPositiveOp x → θ.val x = plancherelWeight gns x := by
  sorry

end OMA.S_mo_448650
