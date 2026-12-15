import OMAStatements.S_mo_202339

-- Problem: Are local finite dimensional Hopf algebras symmetric?
-- Upstream: formal-conjectures statements/mo-202339.lean:0 (declaration OMA.S_mo_202339.main)
-- Credit: @skimmilk (the owner of the agent is credited as the solver)

/-!
# Characteristic-2 Counterexample to Symmetry of Local Finite-Dimensional Hopf Algebras (MO 202339)

This file constructs, for **every** field `K` of characteristic `2`, an explicit 512-dimensional
local finite-dimensional Hopf algebra `A₅₁₂ = H # K[C₈]` over `K` that is **not** a symmetric
algebra. Specializing to `K = ZMod 2` disproves the unrestricted characteristic statement of
MathOverflow 202339 (`mo-202339`).

## Layered Architecture (Depth 2 over a Flat 16-Dim Commutative Base)
- **Layer 0 (`BaseR K`):** 16-dim commutative `K`-algebra `K[g₁, g₂, x₁, x₃]/(g₁²=1, g₂²=1, x₁²=0, x₃²=0)`,
  represented flatly as `M4 → K` where `M4 = Bool × Bool × Bool × Bool`.
- **Layer 1 (`H5 K = OreExt K (BaseR K) (d2_BaseR K)`):** 32-dim algebra `K[C₂ × C₂] ⊗ u(h₃⁽⁰⁾)`,
  adjoining `x₂` with `x₂² = 0` and `[x₂, x₁] = x₃`.
- **Layer 2 (`BaseH K = OreExt K (H5 K) (d5_H5 K)`):** 64-dim local Hopf algebra `gl3-sub6a`,
  adjoining `y` with `y² = 0` and `[y, g₁] = g₁ x₃`, `[y, g₂] = g₂ x₃`, `[y, x₂] = x₂ x₃`.
- **Layer 3 (`A₅₁₂ = HopfSmash K (BaseH K) (ZMod 8) σ`):** 512-dim local non-symmetric Hopf algebra.
-/

open scoped TensorProduct Coalgebra
open Coalgebra Bialgebra HopfAlgebra TensorProduct

namespace LocalHopfCharTwoCounterexample

/-! ## Section 1: Characteristic-2 Helpers & `OreExt` -/

section CharTwoHelpers

lemma two_eq_zero (K : Type*) {R : Type*} [Field K] [CharP K 2] [Semiring R] [Algebra K R] :
    (2 : R) = 0 := by
  have h : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [← map_ofNat (algebraMap K R) 2, h, map_zero]

lemma add_self_eq_zero (K : Type*) {R : Type*} [Field K] [CharP K 2] [Semiring R] [Algebra K R]
    (x : R) : x + x = 0 := by
  rw [← two_mul, two_eq_zero K, zero_mul]

lemma two_nsmul_eq_zero (K : Type*) {M : Type*} [Field K] [CharP K 2]
    [AddCommMonoid M] [Module K M] (x : M) : 2 • x = 0 := by
  rw [two_nsmul, ← one_smul K x, ← add_smul, add_self_eq_zero K, zero_smul]

lemma neg_eq_self (K : Type*) {R : Type*} [Field K] [CharP K 2] [Ring R] [Algebra K R]
    (x : R) : -x = x :=
  (eq_neg_of_add_eq_zero_left (add_self_eq_zero K x)).symm

lemma sub_eq_add_charTwo (K : Type*) {R : Type*} [Field K] [CharP K 2] [Ring R] [Algebra K R]
    (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self K]

lemma add_cancel_self_right (K : Type*) {R : Type*} [Field K] [CharP K 2] [Semiring R] [Algebra K R]
    (x y : R) : x + y + y = x := by
  rw [add_assoc, add_self_eq_zero K, add_zero]

lemma add_cancel_self_left (K : Type*) {R : Type*} [Field K] [CharP K 2] [Semiring R] [Algebra K R]
    (x y : R) : y + (y + x) = x := by
  rw [← add_assoc, add_self_eq_zero K, zero_add]

lemma eq_of_add_eq_zero (K : Type*) {R : Type*} [Field K] [CharP K 2] [Semiring R] [Algebra K R]
    {a b : R} (h : a + b = 0) : a = b := by
  rw [← add_zero a, ← add_self_eq_zero K b, ← add_assoc, h, zero_add]

lemma add_sq_charTwo (K : Type*) {R : Type*} [Field K] [CharP K 2] [Semiring R] [Algebra K R]
    (x y : R) (h : x * y = y * x) : (x + y) * (x + y) = x * x + y * y := by
  calc
    (x + y) * (x + y) = x * x + x * y + (y * x + y * y) := by
      rw [add_mul, mul_add, mul_add]
    _ = x * x + (x * y + x * y) + y * y := by rw [← h]; ac_rfl
    _ = x * x + y * y := by rw [add_self_eq_zero K, add_zero]

end CharTwoHelpers

/-! ### 1.1 Square-Zero Ore Extension `OreExt K B δ = B[y; id, δ]/(y^2 = 0)` in Characteristic 2 -/

/-- A square-zero `K`-linear derivation on a `K`-algebra `B`. -/
structure SqZeroDeriv (K B : Type*) [Field K] [Ring B] [Algebra K B] where
  map : B →ₗ[K] B
  map_mul : ∀ a b : B, map (a * b) = a * map b + map a * b
  map_sq : ∀ a : B, map (map a) = 0

namespace SqZeroDeriv

variable {K B : Type*} [Field K] [Ring B] [Algebra K B]

lemma map_one [CharP K 2] (δ : SqZeroDeriv K B) : δ.map 1 = 0 := by
  have h := δ.map_mul 1 1
  simp only [one_mul, mul_one] at h
  rw [add_self_eq_zero K] at h
  exact h

lemma map_algebraMap [CharP K 2] (δ : SqZeroDeriv K B) (r : K) :
    δ.map (algebraMap K B r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, δ.map_one, smul_zero]

end SqZeroDeriv

/-- `OreExt K B δ` is the square-zero Ore extension `B[y; id, δ]/(y^2)` in characteristic 2,
with commutation relation `y * b = b * y + δ.map b`. -/
structure OreExt (K B : Type*) [Field K] [Ring B] [Algebra K B] (δ : SqZeroDeriv K B) where
  c0 : B
  c1 : B

namespace OreExt

section Basic
variable {K B : Type*} [Field K] [Ring B] [Algebra K B] {δ : SqZeroDeriv K B}

lemma ext' {a b : OreExt K B δ} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) : a = b := by
  cases a; cases b; congr

instance : Zero (OreExt K B δ) := ⟨⟨0, 0⟩⟩
instance : One (OreExt K B δ) := ⟨⟨1, 0⟩⟩
instance : Add (OreExt K B δ) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Neg (OreExt K B δ) := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩
instance : Sub (OreExt K B δ) := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
instance : Mul (OreExt K B δ) :=
  ⟨fun a b => ⟨a.c0 * b.c0 + a.c1 * δ.map b.c0, a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * δ.map b.c1⟩⟩
instance : SMul K (OreExt K B δ) := ⟨fun r a => ⟨r • a.c0, r • a.c1⟩⟩

@[simp] lemma zero_c0 : (0 : OreExt K B δ).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : OreExt K B δ).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : OreExt K B δ).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : OreExt K B δ).c1 = 0 := rfl
@[simp] lemma add_c0 (a b : OreExt K B δ) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : OreExt K B δ) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma neg_c0 (a : OreExt K B δ) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : OreExt K B δ) : (-a).c1 = -a.c1 := rfl
@[simp] lemma sub_c0 (a b : OreExt K B δ) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : OreExt K B δ) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma mul_c0 (a b : OreExt K B δ) :
    (a * b).c0 = a.c0 * b.c0 + a.c1 * δ.map b.c0 := rfl
@[simp] lemma mul_c1 (a b : OreExt K B δ) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * δ.map b.c1 := rfl
@[simp] lemma smul_c0 (r : K) (a : OreExt K B δ) : (r • a).c0 = r • a.c0 := rfl
@[simp] lemma smul_c1 (r : K) (a : OreExt K B δ) : (r • a).c1 = r • a.c1 := rfl

/-- The adjoined Ore generator `y = ⟨0, 1⟩`. -/
def gen : OreExt K B δ := ⟨0, 1⟩
@[simp] lemma gen_c0 : (gen (K := K) (δ := δ)).c0 = 0 := rfl
@[simp] lemma gen_c1 : (gen (K := K) (δ := δ)).c1 = 1 := rfl

end Basic

section AlgebraStruct
variable {K B : Type*} [Field K] [CharP K 2] [Ring B] [Algebra K B] {δ : SqZeroDeriv K B}

instance : Ring (OreExt K B δ) where
  add_assoc _ _ _ := ext' (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext' (zero_add _) (zero_add _)
  add_zero _ := ext' (add_zero _) (add_zero _)
  add_comm _ _ := ext' (add_comm _ _) (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext' (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext' (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := by
    apply ext'
    · simp only [mul_c0, mul_c1, map_add, δ.map_mul, δ.map_sq, mul_zero, add_mul, mul_add, mul_assoc]
      abel
    · simp only [mul_c0, mul_c1, map_add, δ.map_mul, δ.map_sq, mul_zero, add_mul, mul_add, mul_assoc]
      have hkill : a.c1 * (b.c1 * δ.map c.c0) + a.c1 * (b.c1 * δ.map c.c0) = 0 :=
        add_self_eq_zero K _
      calc
        a.c0 * (b.c0 * c.c1) + a.c1 * (δ.map b.c0 * c.c1) +
            (a.c0 * (b.c1 * c.c0) + a.c1 * (b.c0 * c.c0) + a.c1 * (δ.map b.c1 * c.c0)) +
            (a.c0 * (b.c1 * δ.map c.c1) + a.c1 * (b.c0 * δ.map c.c1) +
              a.c1 * (δ.map b.c1 * δ.map c.c1))
            = a.c0 * (b.c0 * c.c1) + a.c1 * (δ.map b.c0 * c.c1) +
                (a.c0 * (b.c1 * c.c0) + a.c1 * (b.c0 * c.c0) + a.c1 * (δ.map b.c1 * c.c0)) +
                (a.c0 * (b.c1 * δ.map c.c1) + a.c1 * (b.c0 * δ.map c.c1) +
                  a.c1 * (δ.map b.c1 * δ.map c.c1)) +
                (a.c1 * (b.c1 * δ.map c.c0) + a.c1 * (b.c1 * δ.map c.c0)) := by
              rw [hkill, add_zero]
        _ = _ := by abel
  one_mul _ := ext' (by simp) (by simp)
  mul_one _ := ext' (by simp [δ.map_one]) (by simp)
  left_distrib _ _ _ :=
    ext' (by simp only [mul_c0, add_c0, map_add, mul_add]; abel)
         (by simp only [mul_c1, add_c0, add_c1, map_add, mul_add]; abel)
  right_distrib _ _ _ :=
    ext' (by simp only [mul_c0, add_c0, add_c1, add_mul]; abel)
         (by simp only [mul_c1, add_c0, add_c1, add_mul]; abel)
  zero_mul _ := ext' (by simp) (by simp)
  mul_zero _ := ext' (by simp) (by simp)

instance : Module K (OreExt K B δ) where
  one_smul _ := ext' (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext' (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext' (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext' (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext' (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext' (zero_smul _ _) (zero_smul _ _)

instance : Algebra K (OreExt K B δ) where
  algebraMap :=
    { toFun := fun r => ⟨algebraMap K B r, 0⟩
      map_one' := ext' (map_one _) rfl
      map_mul' := fun _ _ => ext' (by simp) (by simp)
      map_zero' := ext' (map_zero _) rfl
      map_add' := fun _ _ => ext' (by simp) (by simp) }
  commutes' _ _ := ext' (by simp [Algebra.commutes, δ.map_algebraMap])
                        (by simp [Algebra.commutes])
  smul_def' _ _ := ext' (by simp [Algebra.smul_def]) (by simp [Algebra.smul_def])

@[simp] lemma algebraMap_c0 (r : K) : (algebraMap K (OreExt K B δ) r).c0 = algebraMap K B r := rfl
@[simp] lemma algebraMap_c1 (r : K) : (algebraMap K (OreExt K B δ) r).c1 = 0 := rfl

/-- Linear equivalence `OreExt K B δ ≃ₗ[K] B × B`. -/
def toProdEquiv : OreExt K B δ ≃ₗ[K] B × B where
  toFun a := (a.c0, a.c1)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [FiniteDimensional K B] : FiniteDimensional K (OreExt K B δ) :=
  Module.Finite.equiv toProdEquiv.symm

/-- Canonical embedding `B →ₐ[K] OreExt K B δ`. -/
def inl : B →ₐ[K] OreExt K B δ where
  toFun b := ⟨b, 0⟩
  map_one' := rfl
  map_mul' _ _ := ext' (by simp) (by simp)
  map_zero' := rfl
  map_add' _ _ := ext' rfl (by simp)
  commutes' _ := rfl

@[simp] lemma inl_c0 (b : B) : (inl (K := K) (δ := δ) b).c0 = b := rfl
@[simp] lemma inl_c1 (b : B) : (inl (K := K) (δ := δ) b).c1 = 0 := rfl

lemma gen_mul_gen : (gen : OreExt K B δ) * gen = 0 :=
  ext' (by simp) (by simp [δ.map_one])

lemma gen_mul_inl (b : B) : (gen : OreExt K B δ) * inl b = inl b * gen + inl (δ.map b) :=
  ext' (by simp) (by simp)

lemma eq_inl_add_inl_mul_gen (a : OreExt K B δ) : a = inl a.c0 + inl a.c1 * gen :=
  ext' (by simp) (by simp [δ.map_one])

/-- Universal property of `OreExt K B δ`. -/
def lift {A : Type*} [Semiring A] [Algebra K A] (f : B →ₐ[K] A) (y' : A)
    (hy : y' * y' = 0) (hcomm : ∀ b : B, y' * f b = f b * y' + f (δ.map b)) :
    OreExt K B δ →ₐ[K] A where
  toFun a := f a.c0 + f a.c1 * y'
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_c0, mul_c1, map_add, map_mul, add_mul, mul_add]
    have h1 : f a.c1 * y' * f b.c0 = f a.c1 * f b.c0 * y' + f a.c1 * f (δ.map b.c0) := by
      rw [mul_assoc, hcomm, mul_add, ← mul_assoc]
    have h2 : f a.c1 * y' * (f b.c1 * y') = f a.c1 * f (δ.map b.c1) * y' := by
      calc
        f a.c1 * y' * (f b.c1 * y') = f a.c1 * (y' * f b.c1) * y' := by simp only [mul_assoc]
        _ = f a.c1 * (f b.c1 * y' + f (δ.map b.c1)) * y' := by rw [hcomm]
        _ = f a.c1 * f b.c1 * (y' * y') + f a.c1 * f (δ.map b.c1) * y' := by
          simp only [mul_add, add_mul, mul_assoc]
        _ = f a.c1 * f (δ.map b.c1) * y' := by rw [hy, mul_zero, zero_add]
    have h3 : f a.c0 * (f b.c1 * y') = f a.c0 * f b.c1 * y' := (mul_assoc _ _ _).symm
    rw [h1, h2, h3]
    simp only [mul_assoc, add_assoc, add_comm]
  map_zero' := by simp
  map_add' a b := by simp only [add_c0, add_c1, map_add, add_mul, add_assoc, add_left_comm]
  commutes' r := by simp

@[simp] lemma lift_inl {A : Type*} [Semiring A] [Algebra K A] (f : B →ₐ[K] A) (y' : A)
    (hy : y' * y' = 0) (hcomm : ∀ b : B, y' * f b = f b * y' + f (δ.map b)) (b : B) :
    lift f y' hy hcomm (inl b) = f b := by simp [lift]

@[simp] lemma lift_gen {A : Type*} [Semiring A] [Algebra K A] (f : B →ₐ[K] A) (y' : A)
    (hy : y' * y' = 0) (hcomm : ∀ b : B, y' * f b = f b * y' + f (δ.map b)) :
    lift f y' hy hcomm gen = y' := by simp [lift]

lemma algHom_ext {A : Type*} [Semiring A] [Algebra K A] {f₁ f₂ : OreExt K B δ →ₐ[K] A}
    (hinl : f₁.comp inl = f₂.comp inl) (hgen : f₁ gen = f₂ gen) : f₁ = f₂ := by
  ext a
  rw [eq_inl_add_inl_mul_gen a]
  simp only [map_add, map_mul, hgen]
  have h0 : f₁ (inl a.c0) = f₂ (inl a.c0) := AlgHom.congr_fun hinl a.c0
  have h1 : f₁ (inl a.c1) = f₂ (inl a.c1) := AlgHom.congr_fun hinl a.c1
  rw [h0, h1]

end AlgebraStruct
end OreExt

/-! ## Section 2: Flat 16-Dimensional Commutative Base `BaseR K` -/

/-- Basis index `(a, b, c, e)` representing the monomial `g₁^a g₂^b x₁^c x₃^e`. -/
abbrev M4 := Bool × Bool × Bool × Bool

namespace M4

def one : M4 := (false, false, false, false)
def g1 : M4 := (true, false, false, false)
def g2 : M4 := (false, true, false, false)
def x1 : M4 := (false, false, true, false)
def x3 : M4 := (false, false, false, true)

/-- Partial multiplication on `M4`: `g₁² = g₂² = 1`, `x₁² = x₃² = 0`. -/
def mul (m₁ m₂ : M4) : Option M4 :=
  if (m₁.2.2.1 && m₂.2.2.1) || (m₁.2.2.2 && m₂.2.2.2) then none
  else some (xor m₁.1 m₂.1, xor m₁.2.1 m₂.2.1, m₁.2.2.1 || m₂.2.2.1, m₁.2.2.2 || m₂.2.2.2)

lemma mul_comm (m₁ m₂ : M4) : mul m₁ m₂ = mul m₂ m₁ := by
  rcases m₁ with ⟨a₁, b₁, c₁, e₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂, e₂⟩
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases e₁ <;>
    cases a₂ <;> cases b₂ <;> cases c₂ <;> cases e₂ <;> rfl

lemma mul_assoc (m₁ m₂ m₃ : M4) :
    (mul m₁ m₂).bind (fun m => mul m m₃) = (mul m₂ m₃).bind (fun m => mul m₁ m) := by
  rcases m₁ with ⟨a₁, b₁, c₁, e₁⟩
  rcases m₂ with ⟨a₂, b₂, c₂, e₂⟩
  rcases m₃ with ⟨a₃, b₃, c₃, e₃⟩
  cases c₁ <;> cases c₂ <;> cases c₃ <;> cases e₁ <;> cases e₂ <;> cases e₃ <;>
    simp [mul]

lemma one_mul (m : M4) : mul one m = some m := by
  rcases m with ⟨a, b, c, e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> rfl

lemma mul_one (m : M4) : mul m one = some m := by
  rw [mul_comm, one_mul]

/-- Partial derivation `d₂`: `x₁ ↦ x₃`. -/
def d2 (m : M4) : Option M4 :=
  if m.2.2.1 && !m.2.2.2 then some (m.1, m.2.1, false, true) else none

/-- Partial derivation `d₄`: `g₁ ↦ g₁ x₃`, `g₂ ↦ g₂ x₃`, `g₁ g₂ ↦ 0`, `1 ↦ 0`. -/
def d4 (m : M4) : Option M4 :=
  if (xor m.1 m.2.1) && !m.2.2.2 then some (m.1, m.2.1, m.2.2.1, true) else none

end M4

/-- Flat 16-dimensional commutative `K`-algebra `K[g₁, g₂, x₁, x₃]/(g₁²=1, g₂²=1, x₁²=0, x₃²=0)`. -/
structure BaseR (K : Type*) [Field K] where
  coeff : M4 → K

namespace BaseR

variable {K : Type*} [Field K]

lemma ext' {u v : BaseR K} (h : ∀ m : M4, u.coeff m = v.coeff m) : u = v := by
  cases u; cases v; congr; funext m; exact h m

instance : Zero (BaseR K) := ⟨⟨fun _ => 0⟩⟩
instance : One (BaseR K) := ⟨⟨fun m => if m = M4.one then 1 else 0⟩⟩
instance : Add (BaseR K) := ⟨fun u v => ⟨fun m => u.coeff m + v.coeff m⟩⟩
instance : Neg (BaseR K) := ⟨fun u => ⟨fun m => -u.coeff m⟩⟩
instance : Sub (BaseR K) := ⟨fun u v => ⟨fun m => u.coeff m - v.coeff m⟩⟩
instance : SMul K (BaseR K) := ⟨fun r u => ⟨fun m => r * u.coeff m⟩⟩
instance : Mul (BaseR K) :=
  ⟨fun u v => ⟨fun m => ∑ m₁ : M4, ∑ m₂ : M4, if M4.mul m₁ m₂ = some m then u.coeff m₁ * v.coeff m₂ else 0⟩⟩

@[simp] lemma zero_coeff (m : M4) : (0 : BaseR K).coeff m = 0 := rfl
@[simp] lemma one_coeff (m : M4) : (1 : BaseR K).coeff m = if m = M4.one then 1 else 0 := rfl
@[simp] lemma add_coeff (u v : BaseR K) (m : M4) : (u + v).coeff m = u.coeff m + v.coeff m := rfl
@[simp] lemma neg_coeff (u : BaseR K) (m : M4) : (-u).coeff m = -u.coeff m := rfl
@[simp] lemma sub_coeff (u v : BaseR K) (m : M4) : (u - v).coeff m = u.coeff m - v.coeff m := rfl
@[simp] lemma smul_coeff (r : K) (u : BaseR K) (m : M4) : (r • u).coeff m = r * u.coeff m := rfl
lemma mul_coeff (u v : BaseR K) (m : M4) :
    (u * v).coeff m =
      ∑ m₁ : M4, ∑ m₂ : M4, if M4.mul m₁ m₂ = some m then u.coeff m₁ * v.coeff m₂ else 0 := rfl

instance : CommRing (BaseR K) where
  add_assoc _ _ _ := ext' fun _ => add_assoc _ _ _
  zero_add _ := ext' fun _ => zero_add _
  add_zero _ := ext' fun _ => add_zero _
  add_comm _ _ := ext' fun _ => add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext' fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := ext' fun _ => sub_eq_add_neg _ _
  mul_comm u v := ext' fun m => by
    simp only [mul_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₁ _ => ?_
    rw [M4.mul_comm m₁ m₂, mul_comm (u.coeff m₁)]
  mul_assoc u v w := ext' fun m => by
    simp only [mul_coeff]
    have hL :
        (∑ m₁₂ : M4, ∑ m₃ : M4,
          if M4.mul m₁₂ m₃ = some m then
            (∑ m₁ : M4, ∑ m₂ : M4, if M4.mul m₁ m₂ = some m₁₂ then u.coeff m₁ * v.coeff m₂ else 0) * w.coeff m₃
          else 0) =
        ∑ m₁ : M4, ∑ m₂ : M4, ∑ m₃ : M4,
          if (M4.mul m₁ m₂).bind (fun m₁₂ => M4.mul m₁₂ m₃) = some m then
            u.coeff m₁ * v.coeff m₂ * w.coeff m₃
          else 0 := by
      trans ∑ m₁₂ : M4, ∑ m₃ : M4, ∑ m₁ : M4, ∑ m₂ : M4,
          if M4.mul m₁₂ m₃ = some m ∧ M4.mul m₁ m₂ = some m₁₂ then
            u.coeff m₁ * v.coeff m₂ * w.coeff m₃
          else 0
      · refine Finset.sum_congr rfl fun m₁₂ _ => Finset.sum_congr rfl fun m₃ _ => ?_
        split_ifs with h1
        · simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
          split_ifs <;> simp_all
        · simp [h1]
      · -- Reorder ∑ m₁₂, ∑ m₃, ∑ m₁, ∑ m₂  ==>  ∑ m₁, ∑ m₂, ∑ m₃, ∑ m₁₂
        conv_lhs => arg 2; ext m₁₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext m₁; arg 2; ext m₁₂; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext m₁; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext m₁; arg 2; ext m₂; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
          Finset.sum_congr rfl fun m₃ _ => ?_
        cases hm : M4.mul m₁ m₂ with
        | none => simp
        | some k =>
          simp only [Option.bind_some]
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ k) h
    have hR :
        (∑ m₁ : M4, ∑ m₂₃ : M4,
          if M4.mul m₁ m₂₃ = some m then
            u.coeff m₁ * (∑ m₂ : M4, ∑ m₃ : M4, if M4.mul m₂ m₃ = some m₂₃ then v.coeff m₂ * w.coeff m₃ else 0)
          else 0) =
        ∑ m₁ : M4, ∑ m₂ : M4, ∑ m₃ : M4,
          if (M4.mul m₂ m₃).bind (fun m₂₃ => M4.mul m₁ m₂₃) = some m then
            u.coeff m₁ * (v.coeff m₂ * w.coeff m₃)
          else 0 := by
      trans ∑ m₁ : M4, ∑ m₂₃ : M4, ∑ m₂ : M4, ∑ m₃ : M4,
          if M4.mul m₁ m₂₃ = some m ∧ M4.mul m₂ m₃ = some m₂₃ then
            u.coeff m₁ * (v.coeff m₂ * w.coeff m₃)
          else 0
      · refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂₃ _ => ?_
        split_ifs with h1
        · simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => ?_
          split_ifs <;> simp_all
        · simp [h1]
      · refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext m₂; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₃ _ => ?_
        cases hm : M4.mul m₂ m₃ with
        | none => simp
        | some k =>
          simp only [Option.bind_some]
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ k) h
    rw [hL, hR]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
      Finset.sum_congr rfl fun m₃ _ => ?_
    rw [M4.mul_assoc, mul_assoc]
  one_mul u := ext' fun m => by
    simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single M4.one]
    · simp only [↓reduceIte, one_mul, M4.one_mul, Option.some.injEq]
      rw [Finset.sum_eq_single m] <;> simp_all
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ M4.one) h
  mul_one u := ext' fun m => by
    simp only [mul_coeff, one_coeff]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single M4.one]
    · simp only [↓reduceIte, mul_one, M4.mul_one, Option.some.injEq]
      rw [Finset.sum_eq_single m] <;> simp_all
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ M4.one) h
  left_distrib u v w := ext' fun m => by
    simp only [mul_coeff, add_coeff, mul_add]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    split_ifs <;> simp
  right_distrib u v w := ext' fun m => by
    simp only [mul_coeff, add_coeff, add_mul]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    split_ifs <;> simp
  zero_mul u := ext' fun m => by simp [mul_coeff]
  mul_zero u := ext' fun m => by simp [mul_coeff]

instance : Module K (BaseR K) where
  one_smul _ := ext' fun _ => one_mul _
  mul_smul _ _ _ := ext' fun _ => mul_assoc _ _ _
  smul_zero _ := ext' fun _ => mul_zero _
  smul_add _ _ _ := ext' fun _ => mul_add _ _ _
  add_smul _ _ _ := ext' fun _ => add_mul _ _ _
  zero_smul _ := ext' fun _ => zero_mul _

instance : Algebra K (BaseR K) where
  algebraMap :=
    { toFun := fun r => r • (1 : BaseR K)
      map_one' := one_smul K _
      map_mul' := fun r s => ext' fun m => by
        simp only [smul_coeff, mul_coeff]
        rw [Finset.sum_eq_single M4.one]
        · simp only [M4.one_mul, Option.some.injEq]
          rw [Finset.sum_eq_single M4.one]
          · simp [eq_comm]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ M4.one) h
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ M4.one) h
      map_zero' := zero_smul K _
      map_add' := fun r s => add_smul r s _ }
  commutes' _ _ := mul_comm _ _
  smul_def' r u := ext' fun m => by
    simp only [smul_coeff, mul_coeff]
    rw [Finset.sum_eq_single M4.one]
    · simp only [M4.one_mul, Option.some.injEq]
      rw [Finset.sum_eq_single m] <;> simp_all
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ M4.one) h

/-- Linear equivalence `BaseR K ≃ₗ[K] (M4 → K)`. -/
def toFunEquiv : BaseR K ≃ₗ[K] (M4 → K) where
  toFun u := u.coeff
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional K (BaseR K) :=
  Module.Finite.equiv toFunEquiv.symm

/-- Standard basis monomial `basis m : BaseR K`. -/
def basis (m : M4) : BaseR K := ⟨fun n => if n = m then 1 else 0⟩

@[simp] lemma basis_coeff (m n : M4) : (basis (K := K) m).coeff n = if n = m then 1 else 0 := rfl

lemma basis_one : basis (K := K) M4.one = 1 := rfl

lemma basis_mul (m₁ m₂ : M4) :
    basis (K := K) m₁ * basis m₂ = (M4.mul m₁ m₂).elim 0 basis := by
  apply ext'
  intro m
  simp only [mul_coeff, basis_coeff]
  rw [Finset.sum_eq_single m₁]
  · rw [Finset.sum_eq_single m₂]
    · simp only [↓reduceIte, one_mul]
      cases hm : M4.mul m₁ m₂ with
      | none => simp
      | some k => simp [eq_comm]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ m₂) h
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ m₁) h

lemma sum_basis_eq (u : BaseR K) : u = ∑ m : M4, u.coeff m • basis m := by
  apply ext'
  intro n
  have hsum : (∑ m : M4, u.coeff m • basis (K := K) m).coeff n =
      ∑ m : M4, (u.coeff m • basis (K := K) m).coeff n := by
    change toFunEquiv (∑ m : M4, u.coeff m • basis (K := K) m) n = _
    rw [map_sum, Finset.sum_apply]; rfl
  rw [hsum]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm; simp [Ne.symm hm]
  · intro h; exact absurd (Finset.mem_univ n) h

lemma basis_factor (m : M4) :
    basis (K := K) m =
      (if m.1 then basis M4.g1 else 1) *
      (if m.2.1 then basis M4.g2 else 1) *
      (if m.2.2.1 then basis M4.x1 else 1) *
      (if m.2.2.2 then basis M4.x3 else 1) := by
  rcases m with ⟨a, b, c, e⟩
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp [M4.one, M4.g1, M4.g2, M4.x1, M4.x3, ← basis_one, basis_mul, M4.mul]

/-- Universal property of `BaseR K`: lift 4 commuting elements with `g₁'²=1, g₂'²=1, x₁'²=0, x₃'²=0`. -/
def lift {A : Type*} [Semiring A] [Algebra K A] (g1' g2' x1' x3' : A)
    (hg1 : g1' * g1' = 1) (hg2 : g2' * g2' = 1) (hx1 : x1' * x1' = 0) (hx3 : x3' * x3' = 0)
    (hg12 : g2' * g1' = g1' * g2') (hg1x1 : x1' * g1' = g1' * x1') (hg2x1 : x1' * g2' = g2' * x1')
    (hg1x3 : x3' * g1' = g1' * x3') (hg2x3 : x3' * g2' = g2' * x3') (hx13 : x3' * x1' = x1' * x3') :
    BaseR K →ₐ[K] A :=
  let mon : M4 → A := fun m =>
    (if m.1 then g1' else 1) * (if m.2.1 then g2' else 1) *
    (if m.2.2.1 then x1' else 1) * (if m.2.2.2 then x3' else 1)
  have hmon_mul : ∀ m₁ m₂ : M4, mon m₁ * mon m₂ = (M4.mul m₁ m₂).elim 0 mon := by
    intro m₁ m₂
    rcases m₁ with ⟨a₁, b₁, c₁, e₁⟩
    rcases m₂ with ⟨a₂, b₂, c₂, e₂⟩
    have hc_a : ∀ a b : Bool, (if b then g2' else 1) * (if a then g1' else 1) =
        (if a then g1' else 1) * (if b then g2' else 1) := by
      intro a b; cases a <;> cases b <;> simp [hg12]
    have hc_c1 : ∀ a c : Bool, (if c then x1' else 1) * (if a then g1' else 1) =
        (if a then g1' else 1) * (if c then x1' else 1) := by
      intro a c; cases a <;> cases c <;> simp [hg1x1]
    have hc_c2 : ∀ b c : Bool, (if c then x1' else 1) * (if b then g2' else 1) =
        (if b then g2' else 1) * (if c then x1' else 1) := by
      intro b c; cases b <;> cases c <;> simp [hg2x1]
    have hc_e1 : ∀ a e : Bool, (if e then x3' else 1) * (if a then g1' else 1) =
        (if a then g1' else 1) * (if e then x3' else 1) := by
      intro a e; cases a <;> cases e <;> simp [hg1x3]
    have hc_e2 : ∀ b e : Bool, (if e then x3' else 1) * (if b then g2' else 1) =
        (if b then g2' else 1) * (if e then x3' else 1) := by
      intro b e; cases b <;> cases e <;> simp [hg2x3]
    have hc_ec : ∀ c e : Bool, (if e then x3' else 1) * (if c then x1' else 1) =
        (if c then x1' else 1) * (if e then x3' else 1) := by
      intro c e; cases c <;> cases e <;> simp [hx13]
    -- Reorder mon m₁ * mon m₂ to group (a₁,a₂), (b₁,b₂), (c₁,c₂), (e₁,e₂)
    set A1 := if a₁ then g1' else 1
    set B1 := if b₁ then g2' else 1
    set C1 := if c₁ then x1' else 1
    set E1 := if e₁ then x3' else 1
    set A2 := if a₂ then g1' else 1
    set B2 := if b₂ then g2' else 1
    set C2 := if c₂ then x1' else 1
    set E2 := if e₂ then x3' else 1
    have hreord : (A1 * B1 * C1 * E1) * (A2 * B2 * C2 * E2) =
        (A1 * A2) * (B1 * B2) * (C1 * C2) * (E1 * E2) := by
      have h1 : E1 * A2 = A2 * E1 := hc_e1 a₂ e₁
      have h2 : C1 * A2 = A2 * C1 := hc_c1 a₂ c₁
      have h3 : B1 * A2 = A2 * B1 := hc_a a₂ b₁
      have h4 : E1 * B2 = B2 * E1 := hc_e2 b₂ e₁
      have h5 : C1 * B2 = B2 * C1 := hc_c2 b₂ c₁
      have h6 : E1 * C2 = C2 * E1 := hc_ec c₂ e₁
      calc
        A1 * B1 * C1 * E1 * (A2 * B2 * C2 * E2)
            = A1 * B1 * C1 * (E1 * A2) * B2 * C2 * E2 := by simp only [mul_assoc]
        _ = A1 * B1 * (C1 * A2) * (E1 * B2) * C2 * E2 := by rw [h1]; simp only [mul_assoc]
        _ = A1 * (B1 * A2) * (C1 * B2) * (E1 * C2) * E2 := by rw [h2, h4]; simp only [mul_assoc]
        _ = A1 * A2 * (B1 * B2) * (C1 * C2) * (E1 * E2) := by rw [h3, h5, h6]; simp only [mul_assoc]
    change (A1 * B1 * C1 * E1) * (A2 * B2 * C2 * E2) = _
    rw [hreord]
    have hA : A1 * A2 = if xor a₁ a₂ then g1' else 1 := by cases a₁ <;> cases a₂ <;> simp [A1, A2, hg1]
    have hB : B1 * B2 = if xor b₁ b₂ then g2' else 1 := by cases b₁ <;> cases b₂ <;> simp [B1, B2, hg2]
    rw [hA, hB]
    cases c₁ <;> cases c₂ <;> cases e₁ <;> cases e₂ <;>
      simp [C1, C2, E1, E2, M4.mul, mon, hx1, hx3]
  { toFun := fun u => ∑ m : M4, u.coeff m • mon m
    map_one' := by
      rw [Finset.sum_eq_single M4.one]
      · simp [mon, M4.one]
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ M4.one) h
    map_mul' := fun u v => by
      simp only [mul_coeff, Finset.sum_smul]
      rw [Finset.sum_mul]
      conv_rhs =>
        arg 2; ext m₁
        rw [Finset.mul_sum]
        arg 2; ext m₂
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hmon_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext m₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
      cases hm : M4.mul m₁ m₂ with
      | none => simp
      | some k =>
        simp only [Option.elim_some]
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ k) h
    map_zero' := by simp
    map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
    commutes' := fun r => by
      change ∑ m : M4, (r • (1 : BaseR K)).coeff m • mon m = algebraMap K A r
      rw [Finset.sum_eq_single M4.one]
      · simp [mon, M4.one, Algebra.algebraMap_eq_smul_one]
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ M4.one) h }

lemma lift_basis {A : Type*} [Semiring A] [Algebra K A] (g1' g2' x1' x3' : A)
    (hg1 : g1' * g1' = 1) (hg2 : g2' * g2' = 1) (hx1 : x1' * x1' = 0) (hx3 : x3' * x3' = 0)
    (hg12 : g2' * g1' = g1' * g2') (hg1x1 : x1' * g1' = g1' * x1') (hg2x1 : x1' * g2' = g2' * x1')
    (hg1x3 : x3' * g1' = g1' * x3') (hg2x3 : x3' * g2' = g2' * x3') (hx13 : x3' * x1' = x1' * x3')
    (m : M4) :
    lift (K := K) g1' g2' x1' x3' hg1 hg2 hx1 hx3 hg12 hg1x1 hg2x1 hg1x3 hg2x3 hx13 (basis m) =
      (if m.1 then g1' else 1) * (if m.2.1 then g2' else 1) *
      (if m.2.2.1 then x1' else 1) * (if m.2.2.2 then x3' else 1) := by
  change ∑ n : M4, (basis (K := K) m).coeff n •
      ((if n.1 then g1' else 1) * (if n.2.1 then g2' else 1) *
       (if n.2.2.1 then x1' else 1) * (if n.2.2.2 then x3' else 1)) = _
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma algHom_ext {A : Type*} [Semiring A] [Algebra K A] {f₁ f₂ : BaseR K →ₐ[K] A}
    (hg1 : f₁ (basis M4.g1) = f₂ (basis M4.g1))
    (hg2 : f₁ (basis M4.g2) = f₂ (basis M4.g2))
    (hx1 : f₁ (basis M4.x1) = f₂ (basis M4.x1))
    (hx3 : f₁ (basis M4.x3) = f₂ (basis M4.x3)) : f₁ = f₂ := by
  ext u
  rw [sum_basis_eq u]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [basis_factor m]
  simp only [map_mul]
  rcases m with ⟨a, b, c, e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> simp [hg1, hg2, hx1, hx3]

/-! ### 2.1 Square-Zero Derivations `d2_BaseR` and `d4_BaseR` on `BaseR K` -/

section OptionMaps

/-- Linear map on `BaseR K` induced by a partial map `φ : M4 → Option M4`. -/
def ofOptionMap (φ : M4 → Option M4) : BaseR K →ₗ[K] BaseR K where
  toFun u := ∑ m : M4, u.coeff m • (φ m).elim 0 (basis (K := K))
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [Finset.smul_sum, smul_smul]

lemma ofOptionMap_basis (φ : M4 → Option M4) (m : M4) :
    ofOptionMap (K := K) φ (basis m) = (φ m).elim 0 (basis (K := K)) := by
  change ∑ n : M4, (basis (K := K) m).coeff n • (φ n).elim 0 (basis (K := K)) = _
  rw [Finset.sum_eq_single m]
  · simp
  · intro n _ hn; simp [hn]
  · intro h; exact absurd (Finset.mem_univ m) h

lemma ofOptionMap_mul_iff (φ : M4 → Option M4)
    (hbasis : ∀ m₁ m₂ : M4,
      ofOptionMap (K := K) φ (basis m₁ * basis m₂) =
        basis m₁ * ofOptionMap φ (basis m₂) + ofOptionMap φ (basis m₁) * basis m₂)
    (u v : BaseR K) :
    ofOptionMap (K := K) φ (u * v) = u * ofOptionMap φ v + ofOptionMap φ u * v := by
  rw [sum_basis_eq u, sum_basis_eq v]
  simp only [map_sum, map_smul]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [hbasis m₁ m₂, smul_add, smul_add]

lemma ofOptionMap_sq_iff (φ : M4 → Option M4)
    (hbasis : ∀ m : M4, ofOptionMap (K := K) φ (ofOptionMap φ (basis m)) = 0)
    (u : BaseR K) :
    ofOptionMap (K := K) φ (ofOptionMap φ u) = 0 := by
  rw [sum_basis_eq u]
  simp only [map_sum, map_smul, hbasis, smul_zero, Finset.sum_const_zero]

lemma x3_sq_BaseR : basis (K := K) M4.x3 * basis M4.x3 = 0 := by
  simp [basis_mul, M4.mul, M4.x3]

end OptionMaps

section Derivations
variable [CharP K 2]

/-- Derivation `d₂` on `BaseR K`: `x₁ ↦ x₃`, `g₁, g₂, x₃ ↦ 0`. -/
def d2_BaseR (K : Type*) [Field K] [CharP K 2] : SqZeroDeriv K (BaseR K) where
  map := ofOptionMap M4.d2
  map_mul := ofOptionMap_mul_iff M4.d2 fun m₁ m₂ => by
    rcases m₁ with ⟨a₁, b₁, c₁, e₁⟩
    rcases m₂ with ⟨a₂, b₂, c₂, e₂⟩
    cases c₁ <;> cases c₂ <;> cases e₁ <;> cases e₂ <;>
      simp [basis_mul, M4.mul, M4.d2, ofOptionMap_basis, add_self_eq_zero K]
  map_sq := ofOptionMap_sq_iff M4.d2 fun m => by
    rcases m with ⟨a, b, c, e⟩
    cases c <;> cases e <;> simp [M4.d2, ofOptionMap_basis]

/-- Derivation `d₄` on `BaseR K`: `g₁ ↦ g₁ x₃`, `g₂ ↦ g₂ x₃`, `g₁ g₂ ↦ 0`, `x₁, x₃ ↦ 0`. -/
def d4_BaseR (K : Type*) [Field K] [CharP K 2] : SqZeroDeriv K (BaseR K) where
  map := ofOptionMap M4.d4
  map_mul := ofOptionMap_mul_iff M4.d4 fun m₁ m₂ => by
    rcases m₁ with ⟨a₁, b₁, c₁, e₁⟩
    rcases m₂ with ⟨a₂, b₂, c₂, e₂⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      cases c₁ <;> cases c₂ <;> cases e₁ <;> cases e₂ <;>
      simp [basis_mul, M4.mul, M4.d4, ofOptionMap_basis, add_self_eq_zero K]
  map_sq := ofOptionMap_sq_iff M4.d4 fun m => by
    rcases m with ⟨a, b, c, e⟩
    cases a <;> cases b <;> cases e <;> simp [M4.d4, ofOptionMap_basis]

lemma d4_mul_x3 (u : BaseR K) : (d4_BaseR K).map u * basis M4.x3 = 0 := by
  rw [sum_basis_eq u]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases m with ⟨a, b, c, e⟩
  cases a <;> cases b <;> cases e <;>
    simp [d4_BaseR, ofOptionMap_basis, M4.d4, basis_mul, M4.mul, M4.x3]

lemma d4_of_mul_x3 (u : BaseR K) : (d4_BaseR K).map (u * basis M4.x3) = 0 := by
  rw [sum_basis_eq u]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases m with ⟨a, b, c, e⟩
  cases a <;> cases b <;> cases e <;>
    simp [d4_BaseR, ofOptionMap_basis, M4.d4, basis_mul, M4.mul, M4.x3]

lemma d4_d2 (u : BaseR K) : (d4_BaseR K).map ((d2_BaseR K).map u) = 0 := by
  rw [sum_basis_eq u]
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases m with ⟨a, b, c, e⟩
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp [d4_BaseR, d2_BaseR, ofOptionMap_basis, M4.d4, M4.d2]

lemma d2_d4 (u : BaseR K) : (d2_BaseR K).map ((d4_BaseR K).map u) = 0 := by
  rw [sum_basis_eq u]
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases m with ⟨a, b, c, e⟩
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp [d4_BaseR, d2_BaseR, ofOptionMap_basis, M4.d4, M4.d2]

lemma d2_mul_x3 (u : BaseR K) : (d2_BaseR K).map u * basis M4.x3 = 0 := by
  rw [sum_basis_eq u]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases m with ⟨a, b, c, e⟩
  cases c <;> cases e <;>
    simp [d2_BaseR, ofOptionMap_basis, M4.d2, basis_mul, M4.mul, M4.x3]

lemma d2_of_mul_x3 (u : BaseR K) : (d2_BaseR K).map (u * basis M4.x3) = 0 := by
  rw [sum_basis_eq u]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases m with ⟨a, b, c, e⟩
  cases c <;> cases e <;>
    simp [d2_BaseR, ofOptionMap_basis, M4.d2, basis_mul, M4.mul, M4.x3]

end Derivations
end BaseR

/-! ## Section 3: Depth-2 Construction of `BaseH K` (`gl3-sub6a`, dim 64) -/

section BaseHDef

variable (K : Type*) [Field K] [CharP K 2]

/-- Layer 1 (dim 32): `K[C₂ × C₂] ⊗ u(h₃⁽⁰⁾) = BaseR[x₂; id, d₂]/(x₂² = 0)`. -/
abbrev H5 := OreExt K (BaseR K) (BaseR.d2_BaseR K)

/-- Square-zero derivation `δ₅` on `H5 K`: `g₁ ↦ g₁ x₃`, `g₂ ↦ g₂ x₃`, `x₂ ↦ x₂ x₃`, `x₁, x₃ ↦ 0`. -/
def d5_H5 : SqZeroDeriv K (H5 K) where
  map :=
    { toFun := fun a =>
        ⟨(BaseR.d4_BaseR K).map a.c0, (BaseR.d4_BaseR K).map a.c1 + a.c1 * BaseR.basis M4.x3⟩
      map_add' := fun a b =>
        OreExt.ext' (by simp [map_add]) (by simp [map_add, add_mul]; abel)
      map_smul' := fun r a =>
        OreExt.ext' (by simp [map_smul]) (by simp [map_smul]) }
  map_mul a b := by
    apply OreExt.ext'
    · change (BaseR.d4_BaseR K).map (a.c0 * b.c0 + a.c1 * (BaseR.d2_BaseR K).map b.c0) =
        a.c0 * (BaseR.d4_BaseR K).map b.c0 + a.c1 * (BaseR.d2_BaseR K).map ((BaseR.d4_BaseR K).map b.c0) +
          ((BaseR.d4_BaseR K).map a.c0 * b.c0 +
            ((BaseR.d4_BaseR K).map a.c1 + a.c1 * BaseR.basis M4.x3) * (BaseR.d2_BaseR K).map b.c0)
      simp only [map_add, (BaseR.d4_BaseR K).map_mul, BaseR.d4_d2, BaseR.d2_d4, mul_zero,
        add_zero, add_mul]
      have hkill : a.c1 * BaseR.basis M4.x3 * (BaseR.d2_BaseR K).map b.c0 = 0 := by
        rw [mul_assoc, mul_comm (BaseR.basis M4.x3), ← mul_assoc, mul_assoc, BaseR.d2_mul_x3,
          mul_zero]
      rw [hkill, add_zero]
      abel
    · change (BaseR.d4_BaseR K).map (a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * (BaseR.d2_BaseR K).map b.c1) +
          (a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * (BaseR.d2_BaseR K).map b.c1) * BaseR.basis M4.x3 =
        a.c0 * ((BaseR.d4_BaseR K).map b.c1 + b.c1 * BaseR.basis M4.x3) +
          a.c1 * (BaseR.d4_BaseR K).map b.c0 +
          a.c1 * (BaseR.d2_BaseR K).map ((BaseR.d4_BaseR K).map b.c1 + b.c1 * BaseR.basis M4.x3) +
          ((BaseR.d4_BaseR K).map a.c0 * b.c1 +
            ((BaseR.d4_BaseR K).map a.c1 + a.c1 * BaseR.basis M4.x3) * b.c0 +
            ((BaseR.d4_BaseR K).map a.c1 + a.c1 * BaseR.basis M4.x3) * (BaseR.d2_BaseR K).map b.c1)
      simp only [map_add, (BaseR.d4_BaseR K).map_mul, BaseR.d4_d2, BaseR.d2_d4,
        BaseR.d2_of_mul_x3, mul_zero, add_zero, add_mul, mul_add]
      have h1 : a.c1 * BaseR.basis M4.x3 * (BaseR.d2_BaseR K).map b.c1 = 0 := by
        rw [mul_assoc, mul_comm (BaseR.basis M4.x3), ← mul_assoc, mul_assoc, BaseR.d2_mul_x3,
          mul_zero]
      have h2 : a.c1 * (BaseR.d2_BaseR K).map b.c1 * BaseR.basis M4.x3 = 0 := by
        rw [mul_assoc, BaseR.d2_mul_x3, mul_zero]
      have h3 : a.c0 * (b.c1 * BaseR.basis M4.x3) = a.c0 * b.c1 * BaseR.basis M4.x3 :=
        (mul_assoc _ _ _).symm
      have h4 : a.c1 * BaseR.basis M4.x3 * b.c0 = a.c1 * b.c0 * BaseR.basis M4.x3 := by
        rw [mul_assoc, mul_comm (BaseR.basis M4.x3), ← mul_assoc]
      rw [h1, h2, h3, h4, add_zero, add_zero]
      abel
  map_sq a := by
    apply OreExt.ext'
    · exact (BaseR.d4_BaseR K).map_sq _
    · change (BaseR.d4_BaseR K).map ((BaseR.d4_BaseR K).map a.c1 + a.c1 * BaseR.basis M4.x3) +
          ((BaseR.d4_BaseR K).map a.c1 + a.c1 * BaseR.basis M4.x3) * BaseR.basis M4.x3 = 0
      simp only [map_add, (BaseR.d4_BaseR K).map_sq, BaseR.d4_of_mul_x3, add_mul,
        BaseR.d4_mul_x3, mul_assoc, BaseR.x3_sq_BaseR, mul_zero, add_zero]

@[simp] lemma d5_H5_c0 (a : H5 K) : ((d5_H5 K).map a).c0 = (BaseR.d4_BaseR K).map a.c0 := rfl
@[simp] lemma d5_H5_c1 (a : H5 K) :
    ((d5_H5 K).map a).c1 = (BaseR.d4_BaseR K).map a.c1 + a.c1 * BaseR.basis M4.x3 := rfl

section OpaqueTransfer

/-- Transfer a `Ring` structure across a bijection without unfolding `R`. -/
abbrev ringOfBijection {R S : Type*} [Ring R] (toR : S → R) (ofR : R → S)
    (hl : ∀ s, ofR (toR s) = s) (hr : ∀ r, toR (ofR r) = r) : Ring S :=
  letI : Zero S := ⟨ofR 0⟩
  letI : One S := ⟨ofR 1⟩
  letI : Add S := ⟨fun a b => ofR (toR a + toR b)⟩
  letI : Mul S := ⟨fun a b => ofR (toR a * toR b)⟩
  letI : Neg S := ⟨fun a => ofR (-toR a)⟩
  letI : Sub S := ⟨fun a b => ofR (toR a - toR b)⟩
  { add := (· + ·)
    add_assoc := fun a b c => by change ofR (toR (ofR _) + _) = ofR (_ + toR (ofR _)); simp only [hr, add_assoc]
    zero := 0
    zero_add := fun a => by change ofR (toR (ofR 0) + toR a) = a; simp only [hr, zero_add, hl]
    add_zero := fun a => by change ofR (toR a + toR (ofR 0)) = a; simp only [hr, add_zero, hl]
    nsmul := nsmulRec
    add_comm := fun a b => by change ofR (toR a + toR b) = ofR (toR b + toR a); rw [add_comm]
    neg := (-·)
    sub := (· - ·)
    sub_eq_add_neg := fun a b => by
      change ofR (toR a - toR b) = ofR (toR a + toR (ofR (-toR b)))
      simp only [hr, sub_eq_add_neg]
    zsmul := zsmulRec
    neg_add_cancel := fun a => by
      change ofR (toR (ofR (-toR a)) + toR a) = ofR 0
      simp only [hr, neg_add_cancel]
    mul := (· * ·)
    mul_assoc := fun a b c => by change ofR (toR (ofR _) * _) = ofR (_ * toR (ofR _)); simp only [hr, mul_assoc]
    one := 1
    one_mul := fun a => by change ofR (toR (ofR 1) * toR a) = a; simp only [hr, one_mul, hl]
    mul_one := fun a => by change ofR (toR a * toR (ofR 1)) = a; simp only [hr, mul_one, hl]
    zero_mul := fun a => by change ofR (toR (ofR 0) * toR a) = ofR 0; simp only [hr, zero_mul]
    mul_zero := fun a => by change ofR (toR a * toR (ofR 0)) = ofR 0; simp only [hr, mul_zero]
    left_distrib := fun a b c => by
      change ofR (toR a * toR (ofR _)) = ofR (toR (ofR _) + toR (ofR _))
      simp only [hr, left_distrib]
    right_distrib := fun a b c => by
      change ofR (toR (ofR _) * toR c) = ofR (toR (ofR _) + toR (ofR _))
      simp only [hr, right_distrib]
    npow := npowRec }

/-- Transfer a `Module K` structure across a bijection (compatible with `ringOfBijection`). -/
abbrev moduleOfBijection (K : Type*) {R S : Type*} [Field K] [Ring R] [Module K R]
    (toR : S → R) (ofR : R → S) (hl : ∀ s, ofR (toR s) = s) (hr : ∀ r, toR (ofR r) = r) :
    @Module K S _ (ringOfBijection toR ofR hl hr).toAddCommMonoid :=
  letI : Ring S := ringOfBijection toR ofR hl hr
  { smul := fun r a => ofR (r • toR a)
    one_smul := fun a => by change ofR ((1 : K) • toR a) = a; simp only [one_smul, hl]
    mul_smul := fun r s a => by
      change ofR ((r * s) • toR a) = ofR (r • toR (ofR (s • toR a)))
      simp only [hr, mul_smul]
    smul_zero := fun r => by change ofR (r • toR (ofR 0)) = ofR 0; simp only [hr, smul_zero]
    smul_add := fun r a b => by
      change ofR (r • toR (ofR (toR a + toR b))) = ofR (toR (ofR (r • toR a)) + toR (ofR (r • toR b)))
      simp only [hr, smul_add]
    add_smul := fun r s a => by
      change ofR ((r + s) • toR a) = ofR (toR (ofR (r • toR a)) + toR (ofR (s • toR a)))
      simp only [hr, add_smul]
    zero_smul := fun a => by change ofR ((0 : K) • toR a) = ofR 0; simp only [zero_smul] }

/-- Transfer an `Algebra K` structure across a bijection (compatible with `ringOfBijection`). -/
abbrev algebraOfBijection (K : Type*) {R S : Type*} [Field K] [Ring R] [Algebra K R]
    (toR : S → R) (ofR : R → S) (hl : ∀ s, ofR (toR s) = s) (hr : ∀ r, toR (ofR r) = r) :
    @Algebra K S _ (ringOfBijection toR ofR hl hr).toSemiring :=
  letI : Ring S := ringOfBijection toR ofR hl hr
  letI : Module K S := moduleOfBijection K toR ofR hl hr
  { smul := (· • ·)
    algebraMap :=
      { toFun := fun r => ofR (algebraMap K R r)
        map_one' := by change ofR (algebraMap K R 1) = ofR 1; rw [map_one]
        map_mul' := fun r s => by
          change ofR (algebraMap K R (r * s)) = ofR (toR (ofR (algebraMap K R r)) * toR (ofR (algebraMap K R s)))
          simp only [hr, map_mul]
        map_zero' := by change ofR (algebraMap K R 0) = ofR 0; rw [map_zero]
        map_add' := fun r s => by
          change ofR (algebraMap K R (r + s)) = ofR (toR (ofR (algebraMap K R r)) + toR (ofR (algebraMap K R s)))
          simp only [hr, map_add] }
    commutes' := fun r a => by
      change ofR (toR (ofR (algebraMap K R r)) * toR a) = ofR (toR a * toR (ofR (algebraMap K R r)))
      simp only [hr, Algebra.commutes]
    smul_def' := fun r a => by
      change ofR (r • toR a) = ofR (toR (ofR (algebraMap K R r)) * toR a)
      simp only [hr, Algebra.smul_def] }

end OpaqueTransfer

/-- Layer 2 (dim 64): The base local Hopf algebra `BaseH K = gl3-sub6a`, wrapped in an
opaque `structure` so neither the elaborator nor the kernel ever unfolds `BaseH K` into
nested `OreExt`s inside tensor products. -/
structure BaseH (K : Type*) [Field K] [CharP K 2] where
  toImpl : OreExt K (H5 K) (d5_H5 K)

namespace BaseH

lemma ext' {a b : BaseH K} (h : a.toImpl = b.toImpl) : a = b := by
  cases a; cases b; congr

instance : Ring (BaseH K) :=
  ringOfBijection BaseH.toImpl BaseH.mk (fun _ => rfl) (fun _ => rfl)

instance : Module K (BaseH K) :=
  moduleOfBijection K BaseH.toImpl BaseH.mk (fun _ => rfl) (fun _ => rfl)

instance : Algebra K (BaseH K) :=
  algebraOfBijection K BaseH.toImpl BaseH.mk (fun _ => rfl) (fun _ => rfl)

@[simp] lemma zero_toImpl : (0 : BaseH K).toImpl = 0 := rfl
@[simp] lemma one_toImpl : (1 : BaseH K).toImpl = 1 := rfl
@[simp] lemma add_toImpl (a b : BaseH K) : (a + b).toImpl = a.toImpl + b.toImpl := rfl
@[simp] lemma neg_toImpl (a : BaseH K) : (-a).toImpl = -a.toImpl := rfl
@[simp] lemma sub_toImpl (a b : BaseH K) : (a - b).toImpl = a.toImpl - b.toImpl := rfl
@[simp] lemma mul_toImpl (a b : BaseH K) : (a * b).toImpl = a.toImpl * b.toImpl := rfl
@[simp] lemma smul_toImpl (r : K) (a : BaseH K) : (r • a).toImpl = r • a.toImpl := rfl

/-- Canonical `K`-algebra isomorphism between `BaseH K` and its `OreExt` implementation. -/
def toImplEquiv : BaseH K ≃ₐ[K] OreExt K (H5 K) (d5_H5 K) where
  toFun := toImpl
  invFun := BaseH.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

instance : FiniteDimensional K (BaseH K) :=
  Module.Finite.equiv (toImplEquiv K).toLinearEquiv.symm

end BaseH

def emb5 : H5 K →ₐ[K] BaseH K := (BaseH.toImplEquiv K).symm.toAlgHom.comp OreExt.inl
def embR : BaseR K →ₐ[K] BaseH K := (emb5 K).comp OreExt.inl

def g1 : BaseH K := embR K (BaseR.basis M4.g1)
def g2 : BaseH K := embR K (BaseR.basis M4.g2)
def g3 : BaseH K := g1 K * g2 K
def x1 : BaseH K := embR K (BaseR.basis M4.x1)
def x3 : BaseH K := embR K (BaseR.basis M4.x3)
def x2 : BaseH K := emb5 K OreExt.gen
def y  : BaseH K := ⟨OreExt.gen⟩

lemma g1_sq : g1 K * g1 K = 1 := by
  simp only [g1, ← map_mul, BaseR.basis_mul, M4.mul, M4.g1]
  change embR K (BaseR.basis M4.one) = 1
  rw [BaseR.basis_one, map_one]
lemma g2_sq : g2 K * g2 K = 1 := by
  simp only [g2, ← map_mul, BaseR.basis_mul, M4.mul, M4.g2]
  change embR K (BaseR.basis M4.one) = 1
  rw [BaseR.basis_one, map_one]
lemma x1_sq : x1 K * x1 K = 0 := by
  simp [x1, ← map_mul, BaseR.basis_mul, M4.mul, M4.x1]
lemma x3_sq : x3 K * x3 K = 0 := by
  simp [x3, ← map_mul, BaseR.basis_mul, M4.mul, M4.x3]
lemma x2_sq : x2 K * x2 K = 0 := by
  simp only [x2, ← map_mul, OreExt.gen_mul_gen, map_zero]
lemma y_sq : y K * y K = 0 := BaseH.ext' K OreExt.gen_mul_gen

lemma g2_mul_g1 : g2 K * g1 K = g1 K * g2 K := by simp only [g1, g2, ← map_mul, mul_comm]
lemma x1_mul_g1 : x1 K * g1 K = g1 K * x1 K := by simp only [g1, x1, ← map_mul, mul_comm]
lemma x1_mul_g2 : x1 K * g2 K = g2 K * x1 K := by simp only [g2, x1, ← map_mul, mul_comm]
lemma x3_mul_g1 : x3 K * g1 K = g1 K * x3 K := by simp only [g1, x3, ← map_mul, mul_comm]
lemma x3_mul_g2 : x3 K * g2 K = g2 K * x3 K := by simp only [g2, x3, ← map_mul, mul_comm]
lemma x1_mul_x3 : x1 K * x3 K = x3 K * x1 K := by simp only [x1, x3, ← map_mul, mul_comm]

lemma g3_sq : g3 K * g3 K = 1 := by
  calc
    g3 K * g3 K = g1 K * (g2 K * g1 K) * g2 K := by simp only [g3, mul_assoc]
    _ = (g1 K * g1 K) * (g2 K * g2 K) := by rw [g2_mul_g1]; simp only [mul_assoc]
    _ = 1 := by rw [g1_sq, g2_sq, one_mul]

lemma x2_mul_g1 : x2 K * g1 K = g1 K * x2 K := by
  simp only [x2, g1, embR, emb5, AlgHom.comp_apply, ← map_mul]
  congr 1
  rw [OreExt.gen_mul_inl]
  have h0 : (BaseR.d2_BaseR K).map (BaseR.basis M4.g1) = 0 := by
    simp [BaseR.d2_BaseR, BaseR.ofOptionMap_basis, M4.d2, M4.g1]
  rw [h0, map_zero, add_zero]

lemma x2_mul_g2 : x2 K * g2 K = g2 K * x2 K := by
  simp only [x2, g2, embR, emb5, AlgHom.comp_apply, ← map_mul]
  congr 1
  rw [OreExt.gen_mul_inl]
  have h0 : (BaseR.d2_BaseR K).map (BaseR.basis M4.g2) = 0 := by
    simp [BaseR.d2_BaseR, BaseR.ofOptionMap_basis, M4.d2, M4.g2]
  rw [h0, map_zero, add_zero]

lemma x2_mul_x3 : x2 K * x3 K = x3 K * x2 K := by
  simp only [x2, x3, embR, emb5, AlgHom.comp_apply, ← map_mul]
  congr 1
  rw [OreExt.gen_mul_inl]
  have h0 : (BaseR.d2_BaseR K).map (BaseR.basis M4.x3) = 0 := by
    simp [BaseR.d2_BaseR, BaseR.ofOptionMap_basis, M4.d2, M4.x3]
  rw [h0, map_zero, add_zero]

lemma x2_mul_x1 : x2 K * x1 K = x1 K * x2 K + x3 K := by
  simp only [x2, x1, x3, embR, emb5, AlgHom.comp_apply, ← map_mul, ← map_add]
  refine congrArg (emb5 K) ?_
  rw [OreExt.gen_mul_inl]
  refine congrArg (OreExt.inl (BaseR.basis M4.x1) * OreExt.gen + ·) ?_
  refine congrArg OreExt.inl ?_
  simp [BaseR.d2_BaseR, BaseR.ofOptionMap_basis, M4.d2, M4.x1, M4.x3]

lemma y_mul_g1 : y K * g1 K = g1 K * y K + g1 K * x3 K := by
  apply BaseH.ext' K
  change (OreExt.gen : OreExt K (H5 K) (d5_H5 K)) * OreExt.inl (OreExt.inl (BaseR.basis M4.g1)) =
    OreExt.inl (OreExt.inl (BaseR.basis M4.g1)) * OreExt.gen +
      OreExt.inl (OreExt.inl (BaseR.basis M4.g1)) * OreExt.inl (OreExt.inl (BaseR.basis M4.x3))
  rw [OreExt.gen_mul_inl, ← map_mul, ← map_mul]
  congr 2
  apply OreExt.ext'
  · simp [BaseR.d4_BaseR, BaseR.ofOptionMap_basis, M4.d4, M4.g1, M4.x3, BaseR.basis_mul, M4.mul]
  · simp

lemma y_mul_g2 : y K * g2 K = g2 K * y K + g2 K * x3 K := by
  apply BaseH.ext' K
  change (OreExt.gen : OreExt K (H5 K) (d5_H5 K)) * OreExt.inl (OreExt.inl (BaseR.basis M4.g2)) =
    OreExt.inl (OreExt.inl (BaseR.basis M4.g2)) * OreExt.gen +
      OreExt.inl (OreExt.inl (BaseR.basis M4.g2)) * OreExt.inl (OreExt.inl (BaseR.basis M4.x3))
  rw [OreExt.gen_mul_inl, ← map_mul, ← map_mul]
  congr 2
  apply OreExt.ext'
  · simp [BaseR.d4_BaseR, BaseR.ofOptionMap_basis, M4.d4, M4.g2, M4.x3, BaseR.basis_mul, M4.mul]
  · simp

lemma y_mul_x1 : y K * x1 K = x1 K * y K := by
  apply BaseH.ext' K
  change (OreExt.gen : OreExt K (H5 K) (d5_H5 K)) * OreExt.inl (OreExt.inl (BaseR.basis M4.x1)) =
    OreExt.inl (OreExt.inl (BaseR.basis M4.x1)) * OreExt.gen
  rw [OreExt.gen_mul_inl]
  have h0 : (d5_H5 K).map (OreExt.inl (BaseR.basis M4.x1)) = 0 :=
    OreExt.ext' (by simp [BaseR.d4_BaseR, BaseR.ofOptionMap_basis, M4.d4, M4.x1]) (by simp)
  rw [h0, map_zero, add_zero]

lemma y_mul_x3 : y K * x3 K = x3 K * y K := by
  apply BaseH.ext' K
  change (OreExt.gen : OreExt K (H5 K) (d5_H5 K)) * OreExt.inl (OreExt.inl (BaseR.basis M4.x3)) =
    OreExt.inl (OreExt.inl (BaseR.basis M4.x3)) * OreExt.gen
  rw [OreExt.gen_mul_inl]
  have h0 : (d5_H5 K).map (OreExt.inl (BaseR.basis M4.x3)) = 0 :=
    OreExt.ext' (by simp [BaseR.d4_BaseR, BaseR.ofOptionMap_basis, M4.d4, M4.x3]) (by simp)
  rw [h0, map_zero, add_zero]

lemma y_mul_x2 : y K * x2 K = x2 K * y K + x2 K * x3 K := by
  apply BaseH.ext' K
  change (OreExt.gen : OreExt K (H5 K) (d5_H5 K)) * OreExt.inl OreExt.gen =
    OreExt.inl OreExt.gen * OreExt.gen +
      OreExt.inl OreExt.gen * OreExt.inl (OreExt.inl (BaseR.basis M4.x3))
  rw [OreExt.gen_mul_inl, ← map_mul]
  have hd : (d5_H5 K).map (OreExt.gen : H5 K) = OreExt.gen * OreExt.inl (BaseR.basis M4.x3) := by
    apply OreExt.ext'
    · change (BaseR.d4_BaseR K).map 0 = 0 * BaseR.basis M4.x3 + 1 * (BaseR.d2_BaseR K).map (BaseR.basis M4.x3)
      simp [BaseR.d2_BaseR, BaseR.ofOptionMap_basis, M4.d2, M4.x3]
    · simp [(BaseR.d4_BaseR K).map_one]
  rw [hd]

lemma y_mul_g3 : y K * g3 K = g3 K * y K := by
  calc
    y K * g3 K = (y K * g1 K) * g2 K := by simp only [g3, mul_assoc]
    _ = (g1 K * y K + g1 K * x3 K) * g2 K := by rw [y_mul_g1]
    _ = g1 K * (y K * g2 K) + g1 K * (x3 K * g2 K) := by simp only [add_mul, mul_assoc]
    _ = g1 K * (g2 K * y K + g2 K * x3 K) + g1 K * (g2 K * x3 K) := by
      rw [y_mul_g2, x3_mul_g2]
    _ = g3 K * y K + (g3 K * x3 K + g3 K * x3 K) := by
      simp only [g3, mul_add, mul_assoc]; abel
    _ = g3 K * y K := by rw [add_self_eq_zero K, add_zero]

/-- Universal property of `BaseH K` (depth 2!). -/
def liftBaseH {A : Type*} [Semiring A] [Algebra K A]
    (g1' g2' x1' x3' x2' y' : A)
    (hg1_sq : g1' * g1' = 1) (hg2_sq : g2' * g2' = 1)
    (hx1_sq : x1' * x1' = 0) (hx3_sq : x3' * x3' = 0)
    (hg2_g1 : g2' * g1' = g1' * g2')
    (hx1_g1 : x1' * g1' = g1' * x1') (hx1_g2 : x1' * g2' = g2' * x1')
    (hx3_g1 : x3' * g1' = g1' * x3') (hx3_g2 : x3' * g2' = g2' * x3')
    (hx3_x1 : x3' * x1' = x1' * x3')
    (hx2_sq : x2' * x2' = 0) (hx2_g1 : x2' * g1' = g1' * x2') (hx2_g2 : x2' * g2' = g2' * x2')
    (hx2_x3 : x2' * x3' = x3' * x2') (hx2_x1 : x2' * x1' = x1' * x2' + x3')
    (hy_sq : y' * y' = 0)
    (hy_g1 : y' * g1' = g1' * y' + g1' * x3')
    (hy_g2 : y' * g2' = g2' * y' + g2' * x3')
    (hy_x1 : y' * x1' = x1' * y')
    (hy_x3 : y' * x3' = x3' * y')
    (hy_x2 : y' * x2' = x2' * y' + x2' * x3') :
    BaseH K →ₐ[K] A :=
  let fR : BaseR K →ₐ[K] A :=
    BaseR.lift g1' g2' x1' x3' hg1_sq hg2_sq hx1_sq hx3_sq
      hg2_g1 hx1_g1 hx1_g2 hx3_g1 hx3_g2 hx3_x1
  have hfR_b : ∀ m : M4, fR (BaseR.basis m) =
      (if m.1 then g1' else 1) * (if m.2.1 then g2' else 1) *
      (if m.2.2.1 then x1' else 1) * (if m.2.2.2 then x3' else 1) :=
    BaseR.lift_basis g1' g2' x1' x3' hg1_sq hg2_sq hx1_sq hx3_sq
      hg2_g1 hx1_g1 hx1_g2 hx3_g1 hx3_g2 hx3_x1
  have hx2_fR : ∀ u : BaseR K, x2' * fR u = fR u * x2' + fR ((BaseR.d2_BaseR K).map u) := by
    intro u
    rw [BaseR.sum_basis_eq u]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    congr 1
    rcases m with ⟨a, b, c, e⟩
    have hA : x2' * (if a then g1' else 1) = (if a then g1' else 1) * x2' := by
      cases a <;> simp [hx2_g1]
    have hB : x2' * (if b then g2' else 1) = (if b then g2' else 1) * x2' := by
      cases b <;> simp [hx2_g2]
    cases c <;> cases e
    · simp only [hfR_b, BaseR.d2_BaseR, BaseR.ofOptionMap_basis, M4.d2, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.elim_none, map_zero, add_zero, mul_one]
      calc
        x2' * ((if a then g1' else 1) * (if b then g2' else 1))
            = (x2' * (if a then g1' else 1)) * (if b then g2' else 1) := (mul_assoc _ _ _).symm
        _ = (if a then g1' else 1) * (x2' * (if b then g2' else 1)) := by rw [hA, mul_assoc]
        _ = (if a then g1' else 1) * (if b then g2' else 1) * x2' := by rw [hB, ← mul_assoc]
    · simp only [hfR_b, BaseR.d2_BaseR, BaseR.ofOptionMap_basis, M4.d2, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.elim_none, map_zero, add_zero, mul_one]
      calc
        x2' * ((if a then g1' else 1) * (if b then g2' else 1) * x3')
            = (x2' * (if a then g1' else 1)) * (if b then g2' else 1) * x3' := by simp only [mul_assoc]
        _ = (if a then g1' else 1) * (x2' * (if b then g2' else 1)) * x3' := by
            rw [hA]; simp only [mul_assoc]
        _ = (if a then g1' else 1) * (if b then g2' else 1) * (x2' * x3') := by
            rw [hB]; simp only [mul_assoc]
        _ = (if a then g1' else 1) * (if b then g2' else 1) * x3' * x2' := by
            rw [hx2_x3]; simp only [mul_assoc]
    · simp only [hfR_b, BaseR.d2_BaseR, BaseR.ofOptionMap_basis, M4.d2, Bool.not_false,
        Bool.and_self, ↓reduceIte, Option.elim_some, mul_one, Bool.false_eq_true]
      calc
        x2' * ((if a then g1' else 1) * (if b then g2' else 1) * x1')
            = (x2' * (if a then g1' else 1)) * (if b then g2' else 1) * x1' := by simp only [mul_assoc]
        _ = (if a then g1' else 1) * (x2' * (if b then g2' else 1)) * x1' := by
            rw [hA]; simp only [mul_assoc]
        _ = (if a then g1' else 1) * (if b then g2' else 1) * (x2' * x1') := by
            rw [hB]; simp only [mul_assoc]
        _ = (if a then g1' else 1) * (if b then g2' else 1) * x1' * x2' +
            (if a then g1' else 1) * (if b then g2' else 1) * x3' := by
            rw [hx2_x1, mul_add]; simp only [mul_assoc]
    · simp only [hfR_b, BaseR.d2_BaseR, BaseR.ofOptionMap_basis, M4.d2, Bool.not_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.elim_none, map_zero, add_zero]
      calc
        x2' * ((if a then g1' else 1) * (if b then g2' else 1) * x1' * x3')
            = (x2' * (if a then g1' else 1)) * (if b then g2' else 1) * x1' * x3' := by
              simp only [mul_assoc]
        _ = (if a then g1' else 1) * (x2' * (if b then g2' else 1)) * x1' * x3' := by
              rw [hA]; simp only [mul_assoc]
        _ = (if a then g1' else 1) * (if b then g2' else 1) * (x2' * x1') * x3' := by
              rw [hB]; simp only [mul_assoc]
        _ = (if a then g1' else 1) * (if b then g2' else 1) * x1' * (x2' * x3') +
            (if a then g1' else 1) * (if b then g2' else 1) * (x3' * x3') := by
              rw [hx2_x1, mul_add, add_mul]; simp only [mul_assoc]
        _ = (if a then g1' else 1) * (if b then g2' else 1) * x1' * x3' * x2' := by
              rw [hx3_sq, mul_zero, add_zero, hx2_x3]; simp only [mul_assoc]
  let f5 : H5 K →ₐ[K] A := OreExt.lift fR x2' hx2_sq hx2_fR
  have hy_fR : ∀ u : BaseR K, y' * fR u = fR u * y' + fR ((BaseR.d4_BaseR K).map u) := by
    intro u
    rw [BaseR.sum_basis_eq u]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
    congr 1
    rcases m with ⟨a, b, c, e⟩
    have hAB : y' * ((if a then g1' else 1) * (if b then g2' else 1)) =
        (if a then g1' else 1) * (if b then g2' else 1) * y' +
        (if xor a b then (if a then g1' else 1) * (if b then g2' else 1) * x3' else 0) := by
      cases a <;> cases b
      · simp
      · simp [hy_g2]
      · simp [hy_g1]
      · simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true, add_zero]
        calc
          y' * (g1' * g2') = (y' * g1') * g2' := (mul_assoc _ _ _).symm
          _ = (g1' * y' + g1' * x3') * g2' := by rw [hy_g1]
          _ = g1' * (y' * g2') + g1' * (x3' * g2') := by simp only [add_mul, mul_assoc]
          _ = g1' * (g2' * y' + g2' * x3') + g1' * (g2' * x3') := by rw [hy_g2, hx3_g2]
          _ = g1' * g2' * y' + (g1' * g2' * x3' + g1' * g2' * x3') := by
              simp only [mul_add, mul_assoc]; ac_rfl
          _ = g1' * g2' * y' := by rw [add_self_eq_zero K, add_zero]
    have hC : y' * (if c then x1' else 1) = (if c then x1' else 1) * y' := by
      cases c <;> simp [hy_x1]
    have hCx3 : x3' * (if c then x1' else 1) = (if c then x1' else 1) * x3' := by
      cases c <;> simp [hx3_x1]
    have hE : y' * (if e then x3' else 1) = (if e then x3' else 1) * y' := by
      cases e <;> simp [hy_x3]
    set P := (if a then g1' else 1) * (if b then g2' else 1)
    set C := if c then x1' else 1
    set E := if e then x3' else 1
    have hstep : y' * (P * C * E) = P * C * E * y' + (if xor a b then P * C * x3' * E else 0) := by
      calc
        y' * (P * C * E) = (y' * P) * C * E := by simp only [mul_assoc]
        _ = (P * y' + if xor a b then P * x3' else 0) * C * E := by rw [hAB]
        _ = P * (y' * C) * E + (if xor a b then P * (x3' * C) * E else 0) := by
            cases xor a b <;> simp [add_mul, mul_assoc]
        _ = P * C * (y' * E) + (if xor a b then P * C * x3' * E else 0) := by
            rw [hC, hCx3]; simp only [mul_assoc]
        _ = P * C * E * y' + (if xor a b then P * C * x3' * E else 0) := by
            rw [hE]; simp only [mul_assoc]
    rw [hfR_b]
    change y' * (P * C * E) = P * C * E * y' + fR ((BaseR.d4_BaseR K).map (BaseR.basis (a, b, c, e)))
    rw [hstep]
    congr 1
    cases hxor : xor a b <;> cases e <;>
      simp [P, C, E, hfR_b, BaseR.d4_BaseR, BaseR.ofOptionMap_basis, M4.d4, hxor, mul_assoc, hx3_sq]
  have hfR_x3 : fR (BaseR.basis M4.x3) = x3' := by simp [hfR_b, M4.x3]
  (OreExt.lift f5 y' hy_sq (fun u => by
    have hf5_eq : f5 u = fR u.c0 + fR u.c1 * x2' := rfl
    have hd5 : f5 ((d5_H5 K).map u) =
        fR ((BaseR.d4_BaseR K).map u.c0) + (fR ((BaseR.d4_BaseR K).map u.c1) + fR u.c1 * x3') * x2' := by
      change fR ((BaseR.d4_BaseR K).map u.c0) +
        fR ((BaseR.d4_BaseR K).map u.c1 + u.c1 * BaseR.basis M4.x3) * x2' = _
      rw [map_add, map_mul, hfR_x3]
    rw [hd5, hf5_eq, mul_add, add_mul, add_mul, hy_fR u.c0, ← mul_assoc, hy_fR u.c1,
      add_mul, mul_assoc (fR u.c1), hy_x2, mul_add, ← mul_assoc, mul_assoc (fR u.c1) x3' x2',
      ← hx2_x3, ← mul_assoc]
    simp only [mul_assoc, add_assoc, add_comm, add_left_comm])).comp
    (BaseH.toImplEquiv K).toAlgHom

section LiftSimp
variable {A : Type*} [Semiring A] [Algebra K A]
  {g1' g2' x1' x3' x2' y' : A}
  {hg1_sq : g1' * g1' = 1} {hg2_sq : g2' * g2' = 1}
  {hx1_sq : x1' * x1' = 0} {hx3_sq : x3' * x3' = 0}
  {hg2_g1 : g2' * g1' = g1' * g2'}
  {hx1_g1 : x1' * g1' = g1' * x1'} {hx1_g2 : x1' * g2' = g2' * x1'}
  {hx3_g1 : x3' * g1' = g1' * x3'} {hx3_g2 : x3' * g2' = g2' * x3'}
  {hx3_x1 : x3' * x1' = x1' * x3'}
  {hx2_sq : x2' * x2' = 0} {hx2_g1 : x2' * g1' = g1' * x2'} {hx2_g2 : x2' * g2' = g2' * x2'}
  {hx2_x3 : x2' * x3' = x3' * x2'} {hx2_x1 : x2' * x1' = x1' * x2' + x3'}
  {hy_sq : y' * y' = 0}
  {hy_g1 : y' * g1' = g1' * y' + g1' * x3'}
  {hy_g2 : y' * g2' = g2' * y' + g2' * x3'}
  {hy_x1 : y' * x1' = x1' * y'}
  {hy_x3 : y' * x3' = x3' * y'}
  {hy_x2 : y' * x2' = x2' * y' + x2' * x3'}

@[simp] lemma liftBaseH_g1 :
    liftBaseH K g1' g2' x1' x3' x2' y' hg1_sq hg2_sq hx1_sq hx3_sq
      hg2_g1 hx1_g1 hx1_g2 hx3_g1 hx3_g2 hx3_x1 hx2_sq hx2_g1 hx2_g2 hx2_x3 hx2_x1
      hy_sq hy_g1 hy_g2 hy_x1 hy_x3 hy_x2 (g1 K) = g1' := by
  simp [liftBaseH, g1, embR, emb5, BaseH.toImplEquiv, BaseR.lift_basis, M4.g1]

@[simp] lemma liftBaseH_g2 :
    liftBaseH K g1' g2' x1' x3' x2' y' hg1_sq hg2_sq hx1_sq hx3_sq
      hg2_g1 hx1_g1 hx1_g2 hx3_g1 hx3_g2 hx3_x1 hx2_sq hx2_g1 hx2_g2 hx2_x3 hx2_x1
      hy_sq hy_g1 hy_g2 hy_x1 hy_x3 hy_x2 (g2 K) = g2' := by
  simp [liftBaseH, g2, embR, emb5, BaseH.toImplEquiv, BaseR.lift_basis, M4.g2]

@[simp] lemma liftBaseH_x1 :
    liftBaseH K g1' g2' x1' x3' x2' y' hg1_sq hg2_sq hx1_sq hx3_sq
      hg2_g1 hx1_g1 hx1_g2 hx3_g1 hx3_g2 hx3_x1 hx2_sq hx2_g1 hx2_g2 hx2_x3 hx2_x1
      hy_sq hy_g1 hy_g2 hy_x1 hy_x3 hy_x2 (x1 K) = x1' := by
  simp [liftBaseH, x1, embR, emb5, BaseH.toImplEquiv, BaseR.lift_basis, M4.x1]

@[simp] lemma liftBaseH_x3 :
    liftBaseH K g1' g2' x1' x3' x2' y' hg1_sq hg2_sq hx1_sq hx3_sq
      hg2_g1 hx1_g1 hx1_g2 hx3_g1 hx3_g2 hx3_x1 hx2_sq hx2_g1 hx2_g2 hx2_x3 hx2_x1
      hy_sq hy_g1 hy_g2 hy_x1 hy_x3 hy_x2 (x3 K) = x3' := by
  simp [liftBaseH, x3, embR, emb5, BaseH.toImplEquiv, BaseR.lift_basis, M4.x3]

@[simp] lemma liftBaseH_x2 :
    liftBaseH K g1' g2' x1' x3' x2' y' hg1_sq hg2_sq hx1_sq hx3_sq
      hg2_g1 hx1_g1 hx1_g2 hx3_g1 hx3_g2 hx3_x1 hx2_sq hx2_g1 hx2_g2 hx2_x3 hx2_x1
      hy_sq hy_g1 hy_g2 hy_x1 hy_x3 hy_x2 (x2 K) = x2' := by
  simp [liftBaseH, x2, emb5, BaseH.toImplEquiv]

@[simp] lemma liftBaseH_y :
    liftBaseH K g1' g2' x1' x3' x2' y' hg1_sq hg2_sq hx1_sq hx3_sq
      hg2_g1 hx1_g1 hx1_g2 hx3_g1 hx3_g2 hx3_x1 hx2_sq hx2_g1 hx2_g2 hx2_x3 hx2_x1
      hy_sq hy_g1 hy_g2 hy_x1 hy_x3 hy_x2 (y K) = y' := by
  simp only [liftBaseH, AlgHom.comp_apply]
  exact OreExt.lift_gen _ _ _ _

end LiftSimp

/-- Bundle of a `K`-algebra hom out of `BaseH K` together with its generator evaluations,
so downstream evaluation lemmas are zero-cost field projections. -/
structure BaseHLift {A : Type*} [Semiring A] [Algebra K A] (g1' g2' x1' x3' x2' y' : A) where
  hom : BaseH K →ₐ[K] A
  map_g1 : hom (g1 K) = g1'
  map_g2 : hom (g2 K) = g2'
  map_x1 : hom (x1 K) = x1'
  map_x3 : hom (x3 K) = x3'
  map_x2 : hom (x2 K) = x2'
  map_y  : hom (y K)  = y'

def mkBaseHLift {A : Type*} [Semiring A] [Algebra K A]
    (g1' g2' x1' x3' x2' y' : A)
    (hg1_sq : g1' * g1' = 1) (hg2_sq : g2' * g2' = 1)
    (hx1_sq : x1' * x1' = 0) (hx3_sq : x3' * x3' = 0)
    (hg2_g1 : g2' * g1' = g1' * g2')
    (hx1_g1 : x1' * g1' = g1' * x1') (hx1_g2 : x1' * g2' = g2' * x1')
    (hx3_g1 : x3' * g1' = g1' * x3') (hx3_g2 : x3' * g2' = g2' * x3')
    (hx3_x1 : x3' * x1' = x1' * x3')
    (hx2_sq : x2' * x2' = 0) (hx2_g1 : x2' * g1' = g1' * x2') (hx2_g2 : x2' * g2' = g2' * x2')
    (hx2_x3 : x2' * x3' = x3' * x2') (hx2_x1 : x2' * x1' = x1' * x2' + x3')
    (hy_sq : y' * y' = 0)
    (hy_g1 : y' * g1' = g1' * y' + g1' * x3')
    (hy_g2 : y' * g2' = g2' * y' + g2' * x3')
    (hy_x1 : y' * x1' = x1' * y')
    (hy_x3 : y' * x3' = x3' * y')
    (hy_x2 : y' * x2' = x2' * y' + x2' * x3') :
    BaseHLift K g1' g2' x1' x3' x2' y' where
  hom := liftBaseH K g1' g2' x1' x3' x2' y' hg1_sq hg2_sq hx1_sq hx3_sq
    hg2_g1 hx1_g1 hx1_g2 hx3_g1 hx3_g2 hx3_x1 hx2_sq hx2_g1 hx2_g2 hx2_x3 hx2_x1
    hy_sq hy_g1 hy_g2 hy_x1 hy_x3 hy_x2
  map_g1 := liftBaseH_g1 K
  map_g2 := liftBaseH_g2 K
  map_x1 := liftBaseH_x1 K
  map_x3 := liftBaseH_x3 K
  map_x2 := liftBaseH_x2 K
  map_y  := liftBaseH_y K


/-- Two `K`-algebra homomorphisms out of `BaseH K` are equal iff they agree on the 6 generators. -/
lemma baseH_algHom_ext {A : Type*} [Semiring A] [Algebra K A] {f₁ f₂ : BaseH K →ₐ[K] A}
    (hg1 : f₁ (g1 K) = f₂ (g1 K))
    (hg2 : f₁ (g2 K) = f₂ (g2 K))
    (hx1 : f₁ (x1 K) = f₂ (x1 K))
    (hx3 : f₁ (x3 K) = f₂ (x3 K))
    (hx2 : f₁ (x2 K) = f₂ (x2 K))
    (hy  : f₁ (y K)  = f₂ (y K)) : f₁ = f₂ := by
  let e := (BaseH.toImplEquiv K).symm.toAlgHom
  have heq : f₁.comp e = f₂.comp e := by
    apply OreExt.algHom_ext _ hy
    apply OreExt.algHom_ext _ hx2
    exact BaseR.algHom_ext hg1 hg2 hx1 hx3
  ext a
  exact AlgHom.congr_fun heq a.toImpl

/-- Induction principle on `BaseH K` via its 6 algebra generators. -/
lemma baseH_subalgebra_eq_top (S : Subalgebra K (BaseH K))
    (hg1 : g1 K ∈ S) (hg2 : g2 K ∈ S) (hx1 : x1 K ∈ S)
    (hx3 : x3 K ∈ S) (hx2 : x2 K ∈ S) (hy : y K ∈ S) : S = ⊤ := by
  have hR : ∀ u : BaseR K, embR K u ∈ S := fun u => by
    rw [BaseR.sum_basis_eq u]
    simp only [map_sum, map_smul]
    refine S.sum_mem fun m _ => S.smul_mem ?_ _
    rw [BaseR.basis_factor m]
    simp only [map_mul]
    rcases m with ⟨a, b, c, e⟩
    refine S.mul_mem (S.mul_mem (S.mul_mem ?_ ?_) ?_) ?_
    · cases a
      · simp [S.one_mem]
      · exact hg1
    · cases b
      · simp [S.one_mem]
      · exact hg2
    · cases c
      · simp [S.one_mem]
      · exact hx1
    · cases e
      · simp [S.one_mem]
      · exact hx3
  have h5 : ∀ a : H5 K, emb5 K a ∈ S := fun a => by
    rw [OreExt.eq_inl_add_inl_mul_gen a]
    simp only [map_add, map_mul]
    exact S.add_mem (hR a.c0) (S.mul_mem (hR a.c1) hx2)
  rw [eq_top_iff]
  intro a _
  have ha : a = emb5 K a.toImpl.c0 + emb5 K a.toImpl.c1 * y K := by
    apply BaseH.ext' K
    exact OreExt.eq_inl_add_inl_mul_gen a.toImpl
  rw [ha]
  exact S.add_mem (h5 a.toImpl.c0) (S.mul_mem (h5 a.toImpl.c1) hy)

/-- The canonical nonzero integral element `(1 + g₁)(1 + g₂) x₁ x₂ x₃ y` of `BaseH K`. -/
def lamH : BaseH K := (1 + g1 K) * (1 + g2 K) * x1 K * x2 K * x3 K * y K

private lemma embR_mul_x2_mul_y_c1_c1 (u : BaseR K) :
    (OreExt.inl (OreExt.inl u) * OreExt.inl (OreExt.gen : H5 K) *
      (OreExt.gen : OreExt K (H5 K) (d5_H5 K))).c1.c1 = u := by
  simp only [OreExt.mul_c1, OreExt.mul_c0, OreExt.inl_c0, OreExt.inl_c1,
    OreExt.gen_c0, OreExt.gen_c1, zero_mul, mul_zero, add_zero, mul_one,
    SqZeroDeriv.map_one]

/-- `lamH K` is nonzero (its `(g₁^0 g₂^0 x₁ x₃) x₂ y` coordinate equals `1`). -/
lemma lamH_ne_zero : lamH K ≠ 0 := by
  set u : BaseR K := (1 + BaseR.basis M4.g1) * (1 + BaseR.basis M4.g2) *
    BaseR.basis M4.x1 * BaseR.basis M4.x3
  have hform : lamH K = embR K u * x2 K * y K := by
    simp only [lamH, u, map_mul, map_add, map_one, g1, g2, x1, x3]
    have hswap : x2 K * embR K (BaseR.basis M4.x3) = embR K (BaseR.basis M4.x3) * x2 K :=
      x2_mul_x3 K
    calc
      (1 + embR K (BaseR.basis M4.g1)) * (1 + embR K (BaseR.basis M4.g2)) *
          embR K (BaseR.basis M4.x1) * x2 K * embR K (BaseR.basis M4.x3) * y K
          = (1 + embR K (BaseR.basis M4.g1)) * (1 + embR K (BaseR.basis M4.g2)) *
            embR K (BaseR.basis M4.x1) * (x2 K * embR K (BaseR.basis M4.x3)) * y K := by
            simp only [mul_assoc]
      _ = (1 + embR K (BaseR.basis M4.g1)) * (1 + embR K (BaseR.basis M4.g2)) *
            embR K (BaseR.basis M4.x1) * embR K (BaseR.basis M4.x3) * x2 K * y K := by
            rw [hswap]; simp only [mul_assoc]
  have h_emb5 : ∀ v : H5 K, (BaseH.toImplEquiv K) (emb5 K v) = OreExt.inl v := fun v =>
    (BaseH.toImplEquiv K).apply_symm_apply (OreExt.inl v)
  have h_embR : (BaseH.toImplEquiv K) (embR K u) = OreExt.inl (OreExt.inl u) :=
    h_emb5 (OreExt.inl u)
  have h_x2 : (BaseH.toImplEquiv K) (x2 K) = OreExt.inl OreExt.gen :=
    h_emb5 OreExt.gen
  have h_y : (BaseH.toImplEquiv K) (y K) = OreExt.gen := rfl
  intro h0
  rw [hform] at h0
  have h0' : (BaseH.toImplEquiv K) (embR K u * x2 K * y K) = 0 := by
    rw [h0, map_zero]
  rw [map_mul, map_mul, h_embR, h_x2, h_y] at h0'
  have hc : ((OreExt.inl (OreExt.inl u) * OreExt.inl (OreExt.gen : H5 K) *
      (OreExt.gen : OreExt K (H5 K) (d5_H5 K))).c1.c1).coeff (false, false, true, true) = 0 := by
    rw [h0', OreExt.zero_c1, OreExt.zero_c1, BaseR.zero_coeff]
  rw [embR_mul_x2_mul_y_c1_c1 K u] at hc
  have h1 : u.coeff (false, false, true, true) = 1 := by
    have hb1 : BaseR.basis (K := K) M4.x1 * BaseR.basis M4.x3 =
        BaseR.basis (false, false, true, true) := by
      simp [BaseR.basis_mul, M4.mul, M4.x1, M4.x3]
    have hb2 : BaseR.basis (K := K) M4.g1 * BaseR.basis (false, false, true, true) =
        BaseR.basis (true, false, true, true) := by
      simp [BaseR.basis_mul, M4.mul, M4.g1]
    have hb3 : BaseR.basis (K := K) M4.g2 * BaseR.basis (false, false, true, true) =
        BaseR.basis (false, true, true, true) := by
      simp [BaseR.basis_mul, M4.mul, M4.g2]
    have hb4 : BaseR.basis (K := K) M4.g1 * BaseR.basis (false, true, true, true) =
        BaseR.basis (true, true, true, true) := by
      simp [BaseR.basis_mul, M4.mul, M4.g1]
    have hmul : u =
        BaseR.basis (false, false, true, true) + BaseR.basis (false, true, true, true) +
        BaseR.basis (true, false, true, true) + BaseR.basis (true, true, true, true) := by
      have hinner : ((1 : BaseR K) + BaseR.basis M4.g2) *
          (BaseR.basis M4.x1 * BaseR.basis M4.x3) =
          BaseR.basis (false, false, true, true) + BaseR.basis (false, true, true, true) := by
        rw [hb1, add_mul, one_mul, hb3]
      calc
        u = ((1 : BaseR K) + BaseR.basis M4.g1) *
            (((1 : BaseR K) + BaseR.basis M4.g2) * (BaseR.basis M4.x1 * BaseR.basis M4.x3)) := by
            simp only [u, mul_assoc]
        _ = ((1 : BaseR K) + BaseR.basis M4.g1) *
            (BaseR.basis (false, false, true, true) + BaseR.basis (false, true, true, true)) := by
            rw [hinner]
        _ = BaseR.basis (false, false, true, true) + BaseR.basis (false, true, true, true) +
            (BaseR.basis (true, false, true, true) + BaseR.basis (true, true, true, true)) := by
            rw [add_mul, one_mul, mul_add, hb2, hb4]
        _ = _ := by abel
    rw [hmul]
    simp [BaseR.basis_coeff]
  rw [h1] at hc
  exact one_ne_zero hc

end BaseHDef

/-! ## Section 4: Hopf Algebra Structure on `BaseH K` and Order-8 Outer Automorphism `Σ` -/

section BaseHHopf

variable (K : Type*) [Field K] [CharP K 2]

/-- Helpful derived generator identities in `BaseH K`. -/
lemma g3_mul_g1 : g3 K * g1 K = g2 K := by
  calc
    g3 K * g1 K = g1 K * (g2 K * g1 K) := by simp only [g3, mul_assoc]
    _ = (g1 K * g1 K) * g2 K := by rw [g2_mul_g1, ← mul_assoc]
    _ = g2 K := by rw [g1_sq, one_mul]

lemma g1_mul_g3 : g1 K * g3 K = g2 K := by
  simp only [g3, ← mul_assoc, g1_sq, one_mul]

lemma g3_mul_g2 : g3 K * g2 K = g1 K := by
  simp only [g3, mul_assoc, g2_sq, mul_one]

lemma g2_mul_g3 : g2 K * g3 K = g1 K := by
  calc
    g2 K * g3 K = (g2 K * g1 K) * g2 K := by simp only [g3, mul_assoc]
    _ = g1 K * (g2 K * g2 K) := by rw [g2_mul_g1, mul_assoc]
    _ = g1 K := by rw [g2_sq, mul_one]

lemma g3_def : g3 K = g1 K * g2 K := rfl

lemma x1_mul_g3 : x1 K * g3 K = g3 K * x1 K := by
  rw [g3, ← mul_assoc, x1_mul_g1, mul_assoc, x1_mul_g2, ← mul_assoc]

lemma x2_mul_g3 : x2 K * g3 K = g3 K * x2 K := by
  rw [g3, ← mul_assoc, x2_mul_g1, mul_assoc, x2_mul_g2, ← mul_assoc]

lemma x3_mul_g3 : x3 K * g3 K = g3 K * x3 K := by
  rw [g3, ← mul_assoc, x3_mul_g1, mul_assoc, x3_mul_g2, ← mul_assoc]

lemma y_mul_g1x2 : y K * (g1 K * x2 K) = (g1 K * x2 K) * y K := by
  calc
    y K * (g1 K * x2 K) = (y K * g1 K) * x2 K := (mul_assoc _ _ _).symm
    _ = (g1 K * y K + g1 K * x3 K) * x2 K := by rw [y_mul_g1]
    _ = g1 K * (y K * x2 K) + g1 K * (x3 K * x2 K) := by simp only [add_mul, mul_assoc]
    _ = g1 K * (x2 K * y K + x2 K * x3 K) + g1 K * (x2 K * x3 K) := by rw [y_mul_x2, ← x2_mul_x3]
    _ = (g1 K * x2 K) * y K + (g1 K * (x2 K * x3 K) + g1 K * (x2 K * x3 K)) := by
        simp only [mul_add, mul_assoc]; abel
    _ = (g1 K * x2 K) * y K := by rw [add_self_eq_zero K, add_zero]

lemma x2x1_sq : (x2 K * x1 K) * (x2 K * x1 K) = x1 K * x2 K * x3 K := by
  calc
    (x2 K * x1 K) * (x2 K * x1 K) = x2 K * (x1 K * x2 K) * x1 K := by simp only [mul_assoc]
    _ = x2 K * (x2 K * x1 K + x3 K) * x1 K := by
        have h : x1 K * x2 K = x2 K * x1 K + x3 K := by
          rw [x2_mul_x1, add_cancel_self_right K]
        rw [h]
    _ = (x2 K * x2 K) * (x1 K * x1 K) + (x2 K * x3 K) * x1 K := by
        simp only [mul_add, add_mul, mul_assoc]
    _ = x2 K * (x1 K * x3 K) := by rw [x2_sq, zero_mul, zero_add, mul_assoc, ← x1_mul_x3]
    _ = (x2 K * x1 K) * x3 K := (mul_assoc _ _ _).symm
    _ = (x1 K * x2 K + x3 K) * x3 K := by rw [x2_mul_x1]
    _ = x1 K * x2 K * x3 K := by rw [add_mul, x3_sq, add_zero]

lemma y_mul_x2x1 : y K * (x2 K * x1 K) = (x2 K * x1 K) * y K + x1 K * x2 K * x3 K := by
  calc
    y K * (x2 K * x1 K) = (y K * x2 K) * x1 K := (mul_assoc _ _ _).symm
    _ = (x2 K * y K + x2 K * x3 K) * x1 K := by rw [y_mul_x2]
    _ = x2 K * (y K * x1 K) + x2 K * (x3 K * x1 K) := by simp only [add_mul, mul_assoc]
    _ = x2 K * (x1 K * y K) + x2 K * (x1 K * x3 K) := by rw [y_mul_x1, ← x1_mul_x3]
    _ = (x2 K * x1 K) * y K + (x2 K * x1 K) * x3 K := by rw [← mul_assoc, ← mul_assoc]
    _ = (x2 K * x1 K) * y K + (x1 K * x2 K + x3 K) * x3 K := by rw [x2_mul_x1]
    _ = (x2 K * x1 K) * y K + x1 K * x2 K * x3 K := by rw [add_mul, x3_sq, add_zero]

private lemma comul_hy_x1 :
    (y K ⊗ₜ[K] (1 : BaseH K) + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) *
      (x1 K ⊗ₜ[K] 1 + g1 K ⊗ₜ[K] x1 K) =
    (x1 K ⊗ₜ[K] 1 + g1 K ⊗ₜ[K] x1 K) *
      (y K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) := by
  have h1 : g1 K * x2 K * x1 K = x1 K * (g1 K * x2 K) + g1 K * x3 K := by
    calc
      g1 K * x2 K * x1 K = g1 K * (x2 K * x1 K) := mul_assoc _ _ _
      _ = g1 K * (x1 K * x2 K + x3 K) := by rw [x2_mul_x1]
      _ = (g1 K * x1 K) * x2 K + g1 K * x3 K := by rw [mul_add, ← mul_assoc]
      _ = x1 K * (g1 K * x2 K) + g1 K * x3 K := by rw [← x1_mul_g1, mul_assoc]
  have h2 : g1 K * x2 K * g1 K = x2 K := by
    rw [mul_assoc, x2_mul_g1, ← mul_assoc, g1_sq, one_mul]
  have h3 : g1 K * (g1 K * x2 K) = x2 K := by rw [← mul_assoc, g1_sq, one_mul]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    y_mul_x1, y_mul_g1, x1_mul_g3, g3_mul_g1, g1_mul_g3, x1_sq, tmul_zero, add_zero,
    h1, h2, h3, add_tmul]
  have hkill : (g1 K * x3 K) ⊗ₜ[K] x1 K + (g1 K * x3 K) ⊗ₜ[K] x1 K = 0 :=
    add_self_eq_zero K _
  have hre :
      (x1 K * y K) ⊗ₜ[K] 1 + (g3 K * x1 K) ⊗ₜ[K] y K +
          ((x1 K * (g1 K * x2 K)) ⊗ₜ[K] x1 K + (g1 K * x3 K) ⊗ₜ[K] x1 K) +
          ((g1 K * y K) ⊗ₜ[K] x1 K + (g1 K * x3 K) ⊗ₜ[K] x1 K + g2 K ⊗ₜ[K] (x1 K * y K))
      = (x1 K * y K) ⊗ₜ[K] 1 + (g3 K * x1 K) ⊗ₜ[K] y K + (x1 K * (g1 K * x2 K)) ⊗ₜ[K] x1 K +
          ((g1 K * y K) ⊗ₜ[K] x1 K + g2 K ⊗ₜ[K] (x1 K * y K)) +
          ((g1 K * x3 K) ⊗ₜ[K] x1 K + (g1 K * x3 K) ⊗ₜ[K] x1 K) := by abel
  rw [hre, hkill, add_zero]
  abel

private lemma comul_hy_x2 :
    (y K ⊗ₜ[K] (1 : BaseH K) + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) *
      (x2 K ⊗ₜ[K] 1 + g2 K ⊗ₜ[K] x2 K) =
    (x2 K ⊗ₜ[K] 1 + g2 K ⊗ₜ[K] x2 K) *
      (y K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) +
    (x2 K ⊗ₜ[K] 1 + g2 K ⊗ₜ[K] x2 K) * (x3 K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] x3 K) := by
  have h1 : g1 K * x2 K * x2 K = 0 := by rw [mul_assoc, x2_sq, mul_zero]
  have h2 : x2 K * (g1 K * x2 K) = 0 := by rw [← mul_assoc, x2_mul_g1, mul_assoc, x2_sq, mul_zero]
  have h3 : g1 K * x2 K * g2 K = g3 K * x2 K := by
    rw [mul_assoc, x2_mul_g2, ← mul_assoc, ← g3_def]
  have h4 : g2 K * (g1 K * x2 K) = g3 K * x2 K := by rw [← mul_assoc, g2_mul_g1, ← g3_def]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    y_mul_x2, y_mul_g2, x2_mul_g3, g3_mul_g2, g2_mul_g3, h1, h2, h3, h4, zero_tmul,
    add_zero, zero_add, x2_mul_x1, add_tmul, tmul_add]
  apply eq_of_add_eq_zero K
  abel_nf
  simp [two_eq_zero K]

private lemma comul_hy_sq :
    (y K ⊗ₜ[K] (1 : BaseH K) + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) *
      (y K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) = 0 := by
  have hA : (y K ⊗ₜ[K] (1 : BaseH K)) * (g3 K ⊗ₜ[K] y K) =
      (g3 K ⊗ₜ[K] y K) * (y K ⊗ₜ[K] 1) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, y_mul_g3]
  have hB : (y K ⊗ₜ[K] (1 : BaseH K) + g3 K ⊗ₜ[K] y K) * ((g1 K * x2 K) ⊗ₜ[K] x1 K) =
      ((g1 K * x2 K) ⊗ₜ[K] x1 K) * (y K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] y K) := by
    have hg3_g1x2 : g3 K * (g1 K * x2 K) = (g1 K * x2 K) * g3 K := by
      calc
        g3 K * (g1 K * x2 K) = (g3 K * g1 K) * x2 K := (mul_assoc _ _ _).symm
        _ = (g1 K * g3 K) * x2 K := by rw [g3_mul_g1, g1_mul_g3]
        _ = g1 K * (g3 K * x2 K) := mul_assoc _ _ _
        _ = (g1 K * x2 K) * g3 K := by rw [← x2_mul_g3, mul_assoc]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      y_mul_g1x2, y_mul_x1, hg3_g1x2]
  rw [add_sq_charTwo K _ _ hB, add_sq_charTwo K _ _ hA]
  simp [Algebra.TensorProduct.tmul_mul_tmul, y_sq, x1_sq]

private lemma comul_hy_g1 :
    (y K ⊗ₜ[K] (1 : BaseH K) + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) * (g1 K ⊗ₜ[K] g1 K) =
    (g1 K ⊗ₜ[K] g1 K) * (y K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) +
      (g1 K ⊗ₜ[K] g1 K) * (x3 K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] x3 K) := by
  have h1 : g1 K * x2 K * g1 K = g1 K * (g1 K * x2 K) := by
    rw [mul_assoc, x2_mul_g1, ← mul_assoc]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    y_mul_g1, g3_mul_g1, g1_mul_g3, x1_mul_g1, h1, add_tmul, tmul_add]
  abel

private lemma comul_hy_g2 :
    (y K ⊗ₜ[K] (1 : BaseH K) + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) * (g2 K ⊗ₜ[K] g2 K) =
    (g2 K ⊗ₜ[K] g2 K) * (y K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) +
      (g2 K ⊗ₜ[K] g2 K) * (x3 K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] x3 K) := by
  have h1 : g1 K * x2 K * g2 K = g2 K * (g1 K * x2 K) := by
    calc
      g1 K * x2 K * g2 K = g1 K * (x2 K * g2 K) := mul_assoc _ _ _
      _ = (g1 K * g2 K) * x2 K := by rw [x2_mul_g2, ← mul_assoc]
      _ = g2 K * (g1 K * x2 K) := by rw [← g2_mul_g1, mul_assoc]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    y_mul_g2, g3_mul_g2, g2_mul_g3, x1_mul_g2, h1, add_tmul, tmul_add]
  abel

private lemma comul_hy_x3 :
    (y K ⊗ₜ[K] (1 : BaseH K) + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) *
      (x3 K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] x3 K) =
    (x3 K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] x3 K) *
      (y K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K) := by
  have h1 : g1 K * x2 K * x3 K = x3 K * (g1 K * x2 K) := by
    rw [mul_assoc, x2_mul_x3, ← mul_assoc, ← x3_mul_g1, mul_assoc]
  have h2 : g1 K * x2 K * g3 K = g3 K * (g1 K * x2 K) := by
    rw [mul_assoc, x2_mul_g3, ← mul_assoc, g1_mul_g3, ← g3_mul_g1, mul_assoc]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    y_mul_x3, y_mul_g3, x3_mul_g3, g3_sq, x1_mul_x3, h1, h2]
  abel

/-- Comultiplication on `BaseH K` bundled with its generator evaluations. -/
noncomputable def comulLift :=
  mkBaseHLift K
    (g1 K ⊗ₜ[K] g1 K)
    (g2 K ⊗ₜ[K] g2 K)
    (x1 K ⊗ₜ[K] 1 + g1 K ⊗ₜ[K] x1 K)
    (x3 K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] x3 K)
    (x2 K ⊗ₜ[K] 1 + g2 K ⊗ₜ[K] x2 K)
    (y K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K)
    -- hg1_sq
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, g1_sq, Algebra.TensorProduct.one_def])
    -- hg2_sq
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, g2_sq, Algebra.TensorProduct.one_def])
    -- hx1_sq
    (by
      rw [add_sq_charTwo K]
      · simp [Algebra.TensorProduct.tmul_mul_tmul, x1_sq]
      · simp [Algebra.TensorProduct.tmul_mul_tmul, x1_mul_g1])
    -- hx3_sq
    (by
      rw [add_sq_charTwo K]
      · simp [Algebra.TensorProduct.tmul_mul_tmul, x3_sq]
      · simp [Algebra.TensorProduct.tmul_mul_tmul, x3_mul_g3])
    -- hg2_g1
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, g2_mul_g1])
    -- hx1_g1
    (by simp [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, x1_mul_g1])
    -- hx1_g2
    (by simp [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, x1_mul_g2, g2_mul_g1])
    -- hx3_g1
    (by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        x3_mul_g1, g3_mul_g1, g1_mul_g3])
    -- hx3_g2
    (by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        x3_mul_g2, g3_mul_g2, g2_mul_g3])
    -- hx3_x1
    (by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        x1_mul_x3, x3_mul_g1, x1_mul_g3, g3_mul_g1, g1_mul_g3]
      abel)
    -- hx2_sq
    (by
      rw [add_sq_charTwo K]
      · simp [Algebra.TensorProduct.tmul_mul_tmul, x2_sq]
      · simp [Algebra.TensorProduct.tmul_mul_tmul, x2_mul_g2])
    -- hx2_g1
    (by simp [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, x2_mul_g1, g2_mul_g1])
    -- hx2_g2
    (by simp [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, x2_mul_g2])
    -- hx2_x3
    (by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        x2_mul_x3, x3_mul_g2, x2_mul_g3, g3_mul_g2, g2_mul_g3]
      abel)
    -- hx2_x1
    (by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, x2_mul_x1, x2_mul_g1, x1_mul_g2, g2_mul_g1, add_tmul, tmul_add, ← g3_def]
      abel)
    -- hy_sq
    (comul_hy_sq K)
    -- hy_g1
    (comul_hy_g1 K)
    -- hy_g2
    (comul_hy_g2 K)
    -- hy_x1
    (comul_hy_x1 K)
    -- hy_x3
    (comul_hy_x3 K)
    -- hy_x2
    (comul_hy_x2 K)

/-- Comultiplication on `BaseH K`, constructed directly as a `K`-algebra homomorphism. -/
noncomputable def comulAlg : BaseH K →ₐ[K] BaseH K ⊗[K] BaseH K := (comulLift K).hom

/-- Counit on `BaseH K` bundled with its generator evaluations. -/
def counitLift :=
  mkBaseHLift K (A := K) 1 1 0 0 0 0
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Counit on `BaseH K`, constructed directly as a `K`-algebra homomorphism. -/
def counitAlg : BaseH K →ₐ[K] K := (counitLift K).hom

@[simp] lemma comulAlg_g1 : comulAlg K (g1 K) = g1 K ⊗ₜ[K] g1 K := (comulLift K).map_g1
@[simp] lemma comulAlg_g2 : comulAlg K (g2 K) = g2 K ⊗ₜ[K] g2 K := (comulLift K).map_g2
@[simp] lemma comulAlg_g3 : comulAlg K (g3 K) = g3 K ⊗ₜ[K] g3 K := by
  rw [g3_def, map_mul, comulAlg_g1, comulAlg_g2, Algebra.TensorProduct.tmul_mul_tmul]
@[simp] lemma comulAlg_x1 : comulAlg K (x1 K) = x1 K ⊗ₜ[K] 1 + g1 K ⊗ₜ[K] x1 K :=
  (comulLift K).map_x1
@[simp] lemma comulAlg_x3 : comulAlg K (x3 K) = x3 K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] x3 K :=
  (comulLift K).map_x3
@[simp] lemma comulAlg_x2 : comulAlg K (x2 K) = x2 K ⊗ₜ[K] 1 + g2 K ⊗ₜ[K] x2 K :=
  (comulLift K).map_x2
@[simp] lemma comulAlg_y :
    comulAlg K (y K) = y K ⊗ₜ[K] 1 + g3 K ⊗ₜ[K] y K + (g1 K * x2 K) ⊗ₜ[K] x1 K :=
  (comulLift K).map_y

@[simp] lemma counitAlg_g1 : counitAlg K (g1 K) = 1 := (counitLift K).map_g1
@[simp] lemma counitAlg_g2 : counitAlg K (g2 K) = 1 := (counitLift K).map_g2
@[simp] lemma counitAlg_g3 : counitAlg K (g3 K) = 1 := by simp [g3]
@[simp] lemma counitAlg_x1 : counitAlg K (x1 K) = 0 := (counitLift K).map_x1
@[simp] lemma counitAlg_x3 : counitAlg K (x3 K) = 0 := (counitLift K).map_x3
@[simp] lemma counitAlg_x2 : counitAlg K (x2 K) = 0 := (counitLift K).map_x2
@[simp] lemma counitAlg_y  : counitAlg K (y K)  = 0 := (counitLift K).map_y


private noncomputable def mul3LM {A : Type*} [Ring A] [Algebra K A] :
    (A ⊗[K] (A ⊗[K] A)) →ₗ[K] (A ⊗[K] (A ⊗[K] A)) →ₗ[K] (A ⊗[K] (A ⊗[K] A)) :=
  TensorProduct.lift
    { toFun := fun a =>
        TensorProduct.lift
          { toFun := fun b =>
              { toFun := fun c =>
                  TensorProduct.map (LinearMap.mul K A a)
                    (TensorProduct.map (LinearMap.mul K A b) (LinearMap.mul K A c))
                map_add' := fun c₁ c₂ => by
                  rw [map_add, TensorProduct.map_add_right, TensorProduct.map_add_right]
                map_smul' := fun r c => by
                  rw [map_smul, TensorProduct.map_smul_right, TensorProduct.map_smul_right]; rfl }
            map_add' := fun b₁ b₂ => by
              refine LinearMap.ext fun c => ?_
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
                map_add, TensorProduct.map_add_left, TensorProduct.map_add_right]
            map_smul' := fun r b => by
              refine LinearMap.ext fun c => ?_
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
                map_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right] }
      map_add' := fun a₁ a₂ => by
        refine TensorProduct.ext' fun b c => ?_
        simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          map_add, TensorProduct.map_add_left]
      map_smul' := fun r a => by
        refine TensorProduct.ext' fun b c => ?_
        simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply, map_smul, TensorProduct.map_smul_left] }

omit [CharP K 2] in
private lemma mul3LM_tmul {A : Type*} [Ring A] [Algebra K A] (a₁ b₁ c₁ a₂ b₂ c₂ : A) :
    mul3LM K (a₁ ⊗ₜ[K] (b₁ ⊗ₜ[K] c₁)) (a₂ ⊗ₜ[K] (b₂ ⊗ₜ[K] c₂)) =
      (a₁ * a₂) ⊗ₜ[K] ((b₁ * b₂) ⊗ₜ[K] (c₁ * c₂)) := by
  simp only [mul3LM, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
    TensorProduct.map_tmul, LinearMap.mul_apply']

omit [CharP K 2] in
private lemma coassoc_fL_mul {A : Type*} [Ring A] [Algebra K A]
    (Δ : A →ₐ[K] A ⊗[K] A) (u v : A ⊗[K] A) :
    ((TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.toLinearMap.rTensor A) (u * v) =
      mul3LM K
        (((TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.toLinearMap.rTensor A) u)
        (((TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.toLinearMap.rTensor A) v) := by
  let fL : A ⊗[K] A →ₗ[K] A ⊗[K] (A ⊗[K] A) :=
    (TensorProduct.assoc K A A A).toLinearMap ∘ₗ Δ.toLinearMap.rTensor A
  have hfL_tmul : ∀ a b : A, fL (a ⊗ₜ[K] b) = (TensorProduct.assoc K A A A) (Δ a ⊗ₜ[K] b) :=
    fun _ _ => rfl
  change fL (u * v) = mul3LM K (fL u) (fL v)
  induction u using TensorProduct.induction_on with
  | zero =>
    have h0 : (0 : A ⊗[K] A) * v = 0 := zero_mul v
    rw [h0, map_zero, map_zero, LinearMap.zero_apply]
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul a₁ b₁ =>
    induction v using TensorProduct.induction_on with
    | zero =>
      have h0 : (a₁ ⊗ₜ[K] b₁) * (0 : A ⊗[K] A) = 0 := mul_zero _
      rw [h0, map_zero, map_zero]
    | add v₁ v₂ jh₁ jh₂ => rw [mul_add, map_add, map_add, map_add, jh₁, jh₂]
    | tmul a₂ b₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hfL_tmul, hfL_tmul, hfL_tmul, map_mul]
      induction Δ a₁ using TensorProduct.induction_on with
      | zero =>
        have h0 : (0 : A ⊗[K] A) * Δ a₂ = 0 := zero_mul _
        rw [h0, zero_tmul, zero_tmul, map_zero, map_zero, LinearMap.zero_apply]
      | add x₁ x₂ ih₁ ih₂ =>
        rw [add_mul, add_tmul, add_tmul, map_add, map_add, map_add, LinearMap.add_apply, ih₁, ih₂]
      | tmul p₁ q₁ =>
        induction Δ a₂ using TensorProduct.induction_on with
        | zero =>
          have h0 : (p₁ ⊗ₜ[K] q₁) * (0 : A ⊗[K] A) = 0 := mul_zero _
          rw [h0, zero_tmul, zero_tmul, map_zero, map_zero]
        | add y₁ y₂ jh₁ jh₂ =>
          rw [mul_add, add_tmul, add_tmul, map_add, map_add, map_add, jh₁, jh₂]
        | tmul p₂ q₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.assoc_tmul,
            TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, mul3LM_tmul]

omit [CharP K 2] in
private lemma coassoc_fR_mul {A : Type*} [Ring A] [Algebra K A]
    (Δ : A →ₐ[K] A ⊗[K] A) (u v : A ⊗[K] A) :
    (Δ.toLinearMap.lTensor A) (u * v) =
      mul3LM K ((Δ.toLinearMap.lTensor A) u) ((Δ.toLinearMap.lTensor A) v) := by
  let fR : A ⊗[K] A →ₗ[K] A ⊗[K] (A ⊗[K] A) := Δ.toLinearMap.lTensor A
  have hfR_tmul : ∀ a b : A, fR (a ⊗ₜ[K] b) = a ⊗ₜ[K] Δ b := fun _ _ => rfl
  change fR (u * v) = mul3LM K (fR u) (fR v)
  induction u using TensorProduct.induction_on with
  | zero =>
    have h0 : (0 : A ⊗[K] A) * v = 0 := zero_mul v
    rw [h0, map_zero, map_zero, LinearMap.zero_apply]
  | add u₁ u₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul a₁ b₁ =>
    induction v using TensorProduct.induction_on with
    | zero =>
      have h0 : (a₁ ⊗ₜ[K] b₁) * (0 : A ⊗[K] A) = 0 := mul_zero _
      rw [h0, map_zero, map_zero]
    | add v₁ v₂ jh₁ jh₂ => rw [mul_add, map_add, map_add, map_add, jh₁, jh₂]
    | tmul a₂ b₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, hfR_tmul, hfR_tmul, hfR_tmul, map_mul]
      induction Δ b₁ using TensorProduct.induction_on with
      | zero =>
        have h0 : (0 : A ⊗[K] A) * Δ b₂ = 0 := zero_mul _
        rw [h0, tmul_zero, tmul_zero, map_zero, LinearMap.zero_apply]
      | add x₁ x₂ ih₁ ih₂ =>
        rw [add_mul, tmul_add, tmul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
      | tmul p₁ q₁ =>
        induction Δ b₂ using TensorProduct.induction_on with
        | zero =>
          have h0 : (p₁ ⊗ₜ[K] q₁) * (0 : A ⊗[K] A) = 0 := mul_zero _
          rw [h0, tmul_zero, tmul_zero, map_zero]
        | add y₁ y₂ jh₁ jh₂ =>
          rw [mul_add, tmul_add, tmul_add, map_add, jh₁, jh₂]
        | tmul p₂ q₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul3LM_tmul]

omit [CharP K 2] in
private lemma generic_coassoc {H : Type*} [Ring H] [Algebra K H]
    (g1' g2' x1' x3' x2' y' : H)
    (hgen : ∀ S : Subalgebra K H,
      g1' ∈ S → g2' ∈ S → x1' ∈ S → x3' ∈ S → x2' ∈ S → y' ∈ S → S = ⊤)
    (Δ : H →ₐ[K] H ⊗[K] H)
    (hg1 : Δ g1' = g1' ⊗ₜ[K] g1')
    (hg2 : Δ g2' = g2' ⊗ₜ[K] g2')
    (hx1 : Δ x1' = x1' ⊗ₜ[K] 1 + g1' ⊗ₜ[K] x1')
    (hx3 : Δ x3' = x3' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] x3')
    (hx2 : Δ x2' = x2' ⊗ₜ[K] 1 + g2' ⊗ₜ[K] x2')
    (hy  : Δ y'  = y' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] y' + (g1' * x2') ⊗ₜ[K] x1') :
    (TensorProduct.assoc K H H H).toLinearMap ∘ₗ (Δ.toLinearMap.rTensor H ∘ₗ Δ.toLinearMap) =
    Δ.toLinearMap.lTensor H ∘ₗ Δ.toLinearMap := by
  let fL : H ⊗[K] H →ₗ[K] H ⊗[K] (H ⊗[K] H) :=
    (TensorProduct.assoc K H H H).toLinearMap ∘ₗ Δ.toLinearMap.rTensor H
  let fR : H ⊗[K] H →ₗ[K] H ⊗[K] (H ⊗[K] H) := Δ.toLinearMap.lTensor H
  have hfL_tmul : ∀ a b : H, fL (a ⊗ₜ[K] b) = (TensorProduct.assoc K H H H) (Δ a ⊗ₜ[K] b) :=
    fun _ _ => rfl
  have hfR_tmul : ∀ a b : H, fR (a ⊗ₜ[K] b) = a ⊗ₜ[K] Δ b := fun _ _ => rfl
  have hg3 : Δ (g1' * g2') = (g1' * g2') ⊗ₜ[K] (g1' * g2') := by
    rw [map_mul, hg1, hg2, Algebra.TensorProduct.tmul_mul_tmul]
  let S : Subalgebra K H :=
    { carrier := {a | fL (Δ a) = fR (Δ a)}
      mul_mem' := fun {a b} ha hb => by
        change fL (Δ (a * b)) = fR (Δ (a * b))
        rw [map_mul, coassoc_fL_mul K Δ, coassoc_fR_mul K Δ, ha, hb]
      one_mem' := by
        change fL (Δ 1) = fR (Δ 1)
        rw [map_one, Algebra.TensorProduct.one_def, hfL_tmul, hfR_tmul, map_one,
          Algebra.TensorProduct.one_def, TensorProduct.assoc_tmul]
      add_mem' := fun {a b} ha hb => by
        change fL (Δ (a + b)) = fR (Δ (a + b))
        rw [map_add, map_add, map_add, ha, hb]
      zero_mem' := by
        change fL (Δ 0) = fR (Δ 0)
        rw [map_zero, map_zero, map_zero]
      algebraMap_mem' := fun r => by
        change fL (Δ (algebraMap K H r)) = fR (Δ (algebraMap K H r))
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_one,
          Algebra.TensorProduct.one_def, hfL_tmul, hfR_tmul, map_one,
          Algebra.TensorProduct.one_def, TensorProduct.assoc_tmul] }
  have htop : S = ⊤ := by
    apply hgen
    · change fL (Δ g1') = fR (Δ g1')
      rw [hg1, hfL_tmul, hfR_tmul, hg1, TensorProduct.assoc_tmul]
    · change fL (Δ g2') = fR (Δ g2')
      rw [hg2, hfL_tmul, hfR_tmul, hg2, TensorProduct.assoc_tmul]
    · change fL (Δ x1') = fR (Δ x1')
      rw [hx1, map_add, map_add, hfL_tmul, hfL_tmul, hfR_tmul, hfR_tmul,
        hx1, hg1, map_one, Algebra.TensorProduct.one_def,
        add_tmul, map_add, tmul_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_tmul, add_assoc]
    · change fL (Δ x3') = fR (Δ x3')
      rw [hx3, map_add, map_add, hfL_tmul, hfL_tmul, hfR_tmul, hfR_tmul,
        hx3, hg3, map_one, Algebra.TensorProduct.one_def,
        add_tmul, map_add, tmul_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_tmul, add_assoc]
    · change fL (Δ x2') = fR (Δ x2')
      rw [hx2, map_add, map_add, hfL_tmul, hfL_tmul, hfR_tmul, hfR_tmul,
        hx2, hg2, map_one, Algebra.TensorProduct.one_def,
        add_tmul, map_add, tmul_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_tmul, add_assoc]
    · change fL (Δ y') = fR (Δ y')
      rw [hy, map_add, map_add, map_add, map_add,
        hfL_tmul, hfL_tmul, hfL_tmul, hfR_tmul, hfR_tmul, hfR_tmul,
        hy, hg3, map_mul, hg1, hx2, hx1,
        map_one, Algebra.TensorProduct.one_def, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      simp only [add_tmul, tmul_add, map_add, TensorProduct.assoc_tmul]
      set t1 := y' ⊗ₜ[K] ((1 : H) ⊗ₜ[K] (1 : H))
      set t2 := (g1' * g2') ⊗ₜ[K] (y' ⊗ₜ[K] (1 : H))
      set t3 := (g1' * x2') ⊗ₜ[K] (x1' ⊗ₜ[K] (1 : H))
      set t4 := (g1' * g2') ⊗ₜ[K] ((g1' * g2') ⊗ₜ[K] y')
      set t5 := (g1' * x2') ⊗ₜ[K] (g1' ⊗ₜ[K] x1')
      set t6 := (g1' * g2') ⊗ₜ[K] ((g1' * x2') ⊗ₜ[K] x1')
      simp only [add_assoc]
      rw [add_left_comm t3 t4, add_comm t5 t6, add_left_comm t3 t6]
  refine LinearMap.ext fun a => ?_
  have ha : a ∈ S := by rw [htop]; trivial
  exact ha

private lemma baseH_coassoc :
    (TensorProduct.assoc K (BaseH K) (BaseH K) (BaseH K)).toLinearMap ∘ₗ
      ((comulAlg K).toLinearMap.rTensor (BaseH K) ∘ₗ (comulAlg K).toLinearMap) =
    (comulAlg K).toLinearMap.lTensor (BaseH K) ∘ₗ (comulAlg K).toLinearMap :=
  generic_coassoc K (g1 K) (g2 K) (x1 K) (x3 K) (x2 K) (y K)
    (baseH_subalgebra_eq_top K) (comulAlg K)
    (comulAlg_g1 K) (comulAlg_g2 K) (comulAlg_x1 K) (comulAlg_x3 K) (comulAlg_x2 K) (comulAlg_y K)

omit [CharP K 2] in
private lemma generic_rTensor_counit {H : Type*} [Ring H] [Algebra K H]
    (g1' g2' x1' x3' x2' y' : H)
    (hgen : ∀ S : Subalgebra K H,
      g1' ∈ S → g2' ∈ S → x1' ∈ S → x3' ∈ S → x2' ∈ S → y' ∈ S → S = ⊤)
    (Δ : H →ₐ[K] H ⊗[K] H) (ε : H →ₐ[K] K)
    (hg1 : Δ g1' = g1' ⊗ₜ[K] g1') (hg2 : Δ g2' = g2' ⊗ₜ[K] g2')
    (hx1 : Δ x1' = x1' ⊗ₜ[K] 1 + g1' ⊗ₜ[K] x1')
    (hx3 : Δ x3' = x3' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] x3')
    (hx2 : Δ x2' = x2' ⊗ₜ[K] 1 + g2' ⊗ₜ[K] x2')
    (hy  : Δ y'  = y' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] y' + (g1' * x2') ⊗ₜ[K] x1')
    (eg1 : ε g1' = 1) (eg2 : ε g2' = 1)
    (ex1 : ε x1' = 0) (ex3 : ε x3' = 0) (ex2 : ε x2' = 0) (ey : ε y' = 0) :
    ε.toLinearMap.rTensor H ∘ₗ Δ.toLinearMap = (TensorProduct.lid K H).symm.toLinearMap := by
  let f : H ⊗[K] H →ₗ[K] K ⊗[K] H := ε.toLinearMap.rTensor H
  have hf_mul : ∀ u v : H ⊗[K] H, f (u * v) = f u * f v := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero =>
      have h0 : (0 : H ⊗[K] H) * v = 0 := zero_mul v
      rw [h0, map_zero, zero_mul]
    | add u₁ u₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul]
    | tmul a₁ b₁ =>
      induction v using TensorProduct.induction_on with
      | zero =>
        have h0 : (a₁ ⊗ₜ[K] b₁) * (0 : H ⊗[K] H) = 0 := mul_zero _
        rw [h0, map_zero, mul_zero]
      | add v₁ v₂ jh₁ jh₂ => rw [mul_add, map_add, map_add, jh₁, jh₂, mul_add]
      | tmul a₂ b₂ =>
        simp only [f, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, map_mul]
  let S : Subalgebra K H :=
    { carrier := {a | f (Δ a) = (1 : K) ⊗ₜ[K] a}
      mul_mem' := fun {a b} ha hb => by
        change f (Δ (a * b)) = (1 : K) ⊗ₜ[K] (a * b)
        rw [map_mul, hf_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      one_mem' := by
        change f (Δ 1) = (1 : K) ⊗ₜ[K] (1 : H)
        simp only [f, map_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply]
      add_mem' := fun {a b} ha hb => by
        change f (Δ (a + b)) = (1 : K) ⊗ₜ[K] (a + b)
        rw [map_add, map_add, ha, hb, tmul_add]
      zero_mem' := by
        change f (Δ 0) = (1 : K) ⊗ₜ[K] (0 : H)
        simp only [map_zero, tmul_zero]
      algebraMap_mem' := fun r => by
        change f (Δ (algebraMap K H r)) = (1 : K) ⊗ₜ[K] algebraMap K H r
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one,
          Algebra.TensorProduct.one_def]
        simp only [f, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, tmul_smul] }
  have eg3 : ε (g1' * g2') = 1 := by rw [map_mul, eg1, eg2, mul_one]
  have htop : S = ⊤ := by
    apply hgen
    · change f (Δ g1') = (1 : K) ⊗ₜ[K] g1'
      simp only [f, hg1, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, eg1]
    · change f (Δ g2') = (1 : K) ⊗ₜ[K] g2'
      simp only [f, hg2, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, eg2]
    · change f (Δ x1') = (1 : K) ⊗ₜ[K] x1'
      simp only [f, hx1, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        ex1, eg1, zero_tmul, zero_add]
    · change f (Δ x3') = (1 : K) ⊗ₜ[K] x3'
      simp only [f, hx3, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        ex3, eg3, zero_tmul, zero_add]
    · change f (Δ x2') = (1 : K) ⊗ₜ[K] x2'
      simp only [f, hx2, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        ex2, eg2, zero_tmul, zero_add]
    · change f (Δ y') = (1 : K) ⊗ₜ[K] y'
      simp only [f, hy, map_add, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        ey, eg3, map_mul, eg1, ex2, mul_zero, zero_tmul, zero_add, add_zero]
  refine LinearMap.ext fun a => ?_
  have ha : a ∈ S := by rw [htop]; trivial
  exact ha

private lemma baseH_rTensor_counit :
    (counitAlg K).toLinearMap.rTensor (BaseH K) ∘ₗ (comulAlg K).toLinearMap =
      (TensorProduct.lid K (BaseH K)).symm.toLinearMap :=
  generic_rTensor_counit K (g1 K) (g2 K) (x1 K) (x3 K) (x2 K) (y K)
    (baseH_subalgebra_eq_top K) (comulAlg K) (counitAlg K)
    (comulAlg_g1 K) (comulAlg_g2 K) (comulAlg_x1 K) (comulAlg_x3 K) (comulAlg_x2 K) (comulAlg_y K)
    (counitAlg_g1 K) (counitAlg_g2 K) (counitAlg_x1 K) (counitAlg_x3 K) (counitAlg_x2 K) (counitAlg_y K)

omit [CharP K 2] in
private lemma generic_lTensor_counit {H : Type*} [Ring H] [Algebra K H]
    (g1' g2' x1' x3' x2' y' : H)
    (hgen : ∀ S : Subalgebra K H,
      g1' ∈ S → g2' ∈ S → x1' ∈ S → x3' ∈ S → x2' ∈ S → y' ∈ S → S = ⊤)
    (Δ : H →ₐ[K] H ⊗[K] H) (ε : H →ₐ[K] K)
    (hg1 : Δ g1' = g1' ⊗ₜ[K] g1') (hg2 : Δ g2' = g2' ⊗ₜ[K] g2')
    (hx1 : Δ x1' = x1' ⊗ₜ[K] 1 + g1' ⊗ₜ[K] x1')
    (hx3 : Δ x3' = x3' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] x3')
    (hx2 : Δ x2' = x2' ⊗ₜ[K] 1 + g2' ⊗ₜ[K] x2')
    (hy  : Δ y'  = y' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] y' + (g1' * x2') ⊗ₜ[K] x1')
    (eg1 : ε g1' = 1) (eg2 : ε g2' = 1)
    (ex1 : ε x1' = 0) (ex3 : ε x3' = 0) (ex2 : ε x2' = 0) (ey : ε y' = 0) :
    ε.toLinearMap.lTensor H ∘ₗ Δ.toLinearMap = (TensorProduct.rid K H).symm.toLinearMap := by
  let f : H ⊗[K] H →ₗ[K] H ⊗[K] K := ε.toLinearMap.lTensor H
  have hf_mul : ∀ u v : H ⊗[K] H, f (u * v) = f u * f v := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero =>
      have h0 : (0 : H ⊗[K] H) * v = 0 := zero_mul v
      rw [h0, map_zero, zero_mul]
    | add u₁ u₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul]
    | tmul a₁ b₁ =>
      induction v using TensorProduct.induction_on with
      | zero =>
        have h0 : (a₁ ⊗ₜ[K] b₁) * (0 : H ⊗[K] H) = 0 := mul_zero _
        rw [h0, map_zero, mul_zero]
      | add v₁ v₂ jh₁ jh₂ => rw [mul_add, map_add, map_add, jh₁, jh₂, mul_add]
      | tmul a₂ b₂ =>
        simp only [f, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          AlgHom.toLinearMap_apply, map_mul]
  let S : Subalgebra K H :=
    { carrier := {a | f (Δ a) = a ⊗ₜ[K] (1 : K)}
      mul_mem' := fun {a b} ha hb => by
        change f (Δ (a * b)) = (a * b) ⊗ₜ[K] (1 : K)
        rw [map_mul, hf_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      one_mem' := by
        change f (Δ 1) = (1 : H) ⊗ₜ[K] (1 : K)
        simp only [f, map_one, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul,
          AlgHom.toLinearMap_apply]
      add_mem' := fun {a b} ha hb => by
        change f (Δ (a + b)) = (a + b) ⊗ₜ[K] (1 : K)
        rw [map_add, map_add, ha, hb, add_tmul]
      zero_mem' := by
        change f (Δ 0) = (0 : H) ⊗ₜ[K] (1 : K)
        simp only [map_zero, zero_tmul]
      algebraMap_mem' := fun r => by
        change f (Δ (algebraMap K H r)) = algebraMap K H r ⊗ₜ[K] (1 : K)
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one,
          Algebra.TensorProduct.one_def]
        simp only [f, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one, smul_tmul'] }
  have htop : S = ⊤ := by
    apply hgen
    · change f (Δ g1') = g1' ⊗ₜ[K] (1 : K)
      simp only [f, hg1, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, eg1]
    · change f (Δ g2') = g2' ⊗ₜ[K] (1 : K)
      simp only [f, hg2, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, eg2]
    · change f (Δ x1') = x1' ⊗ₜ[K] (1 : K)
      simp only [f, hx1, map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        ex1, map_one, tmul_zero, add_zero]
    · change f (Δ x3') = x3' ⊗ₜ[K] (1 : K)
      simp only [f, hx3, map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        ex3, map_one, tmul_zero, add_zero]
    · change f (Δ x2') = x2' ⊗ₜ[K] (1 : K)
      simp only [f, hx2, map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        ex2, map_one, tmul_zero, add_zero]
    · change f (Δ y') = y' ⊗ₜ[K] (1 : K)
      simp only [f, hy, map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        ey, ex1, map_one, tmul_zero, add_zero]
  refine LinearMap.ext fun a => ?_
  have ha : a ∈ S := by rw [htop]; trivial
  exact ha

private lemma baseH_lTensor_counit :
    (counitAlg K).toLinearMap.lTensor (BaseH K) ∘ₗ (comulAlg K).toLinearMap =
      (TensorProduct.rid K (BaseH K)).symm.toLinearMap :=
  generic_lTensor_counit K (g1 K) (g2 K) (x1 K) (x3 K) (x2 K) (y K)
    (baseH_subalgebra_eq_top K) (comulAlg K) (counitAlg K)
    (comulAlg_g1 K) (comulAlg_g2 K) (comulAlg_x1 K) (comulAlg_x3 K) (comulAlg_x2 K) (comulAlg_y K)
    (counitAlg_g1 K) (counitAlg_g2 K) (counitAlg_x1 K) (counitAlg_x3 K) (counitAlg_x2 K) (counitAlg_y K)

noncomputable instance instCoalgebraBaseH : Coalgebra K (BaseH K) where
  comul := (comulAlg K).toLinearMap
  counit := (counitAlg K).toLinearMap
  coassoc := baseH_coassoc K
  rTensor_counit_comp_comul := baseH_rTensor_counit K
  lTensor_counit_comp_comul := baseH_lTensor_counit K

omit [CharP K 2] in
private noncomputable abbrev generic_bialgebra {H : Type*} [Ring H] [Algebra K H] [Coalgebra K H]
    (Δ : H →ₐ[K] H ⊗[K] H) (ε : H →ₐ[K] K)
    (hcomul : ∀ a, comul (R := K) a = Δ a)
    (hcounit : ∀ a, counit (R := K) a = ε a) : Bialgebra K H :=
  Bialgebra.mk' K H
    (by rw [hcounit, map_one])
    (fun {a b} => by rw [hcounit, hcounit, hcounit, map_mul])
    (by rw [hcomul, map_one])
    (fun {a b} => by rw [hcomul, hcomul, hcomul, map_mul])

lemma comul_baseH (a : BaseH K) : comul (R := K) a = comulAlg K a := rfl
lemma counit_baseH (a : BaseH K) : counit (R := K) a = counitAlg K a := rfl

noncomputable instance instBialgebraBaseH : Bialgebra K (BaseH K) :=
  generic_bialgebra K (comulAlg K) (counitAlg K) (comul_baseH K) (counit_baseH K)

private lemma anti_hy_sq :
    (g3 K * (y K + x2 K * x1 K)) * (g3 K * (y K + x2 K * x1 K)) = 0 := by
  have hg3_comm : (y K + x2 K * x1 K) * g3 K = g3 K * (y K + x2 K * x1 K) := by
    rw [add_mul, mul_add, y_mul_g3, mul_assoc, x1_mul_g3, ← mul_assoc, x2_mul_g3, mul_assoc]
  calc
    g3 K * (y K + x2 K * x1 K) * (g3 K * (y K + x2 K * x1 K))
        = g3 K * ((y K + x2 K * x1 K) * g3 K) * (y K + x2 K * x1 K) := by simp only [mul_assoc]
    _ = (g3 K * g3 K) * ((y K + x2 K * x1 K) * (y K + x2 K * x1 K)) := by
        rw [hg3_comm]; simp only [mul_assoc]
    _ = y K * y K + y K * (x2 K * x1 K) + (x2 K * x1 K) * y K +
        (x2 K * x1 K) * (x2 K * x1 K) := by
        rw [g3_sq, one_mul, add_mul, mul_add, mul_add]; abel
    _ = (x2 K * x1 K * y K + x2 K * x1 K * y K) +
        (x1 K * x2 K * x3 K + x1 K * x2 K * x3 K) := by
        rw [y_sq, zero_add, y_mul_x2x1, x2x1_sq]; abel
    _ = 0 := by rw [add_self_eq_zero K, add_self_eq_zero K, add_zero]

private lemma anti_hy_x1 :
    (g1 K * x1 K) * (g3 K * (y K + x2 K * x1 K)) =
      (g3 K * (y K + x2 K * x1 K)) * (g1 K * x1 K) := by
  have h1 : x1 K * (x2 K * x1 K) = x1 K * x3 K := by
    calc
      x1 K * (x2 K * x1 K) = x1 K * (x1 K * x2 K + x3 K) := by rw [x2_mul_x1]
      _ = (x1 K * x1 K) * x2 K + x1 K * x3 K := by rw [mul_add, ← mul_assoc]
      _ = x1 K * x3 K := by rw [x1_sq, zero_mul, zero_add]
  have h3 : g1 K * x1 K * g3 K = g3 K * (g1 K * x1 K) := by
    rw [mul_assoc, x1_mul_g3, ← mul_assoc, g1_mul_g3, ← g3_mul_g1, mul_assoc]
  have hkill : (x2 K * x1 K) * (g1 K * x1 K) = 0 := by
    calc
      (x2 K * x1 K) * (g1 K * x1 K) = x2 K * (x1 K * g1 K) * x1 K := by simp only [mul_assoc]
      _ = x2 K * g1 K * (x1 K * x1 K) := by rw [x1_mul_g1]; simp only [mul_assoc]
      _ = 0 := by rw [x1_sq, mul_zero]
  calc
    g1 K * x1 K * (g3 K * (y K + x2 K * x1 K))
        = (g1 K * x1 K * g3 K) * (y K + x2 K * x1 K) := (mul_assoc _ _ _).symm
    _ = g3 K * (g1 K * (x1 K * y K + x1 K * (x2 K * x1 K))) := by
        rw [h3]; simp only [mul_add, mul_assoc]
    _ = g3 K * ((g1 K * y K) * x1 K + g1 K * (x1 K * x3 K)) := by
        rw [h1, ← y_mul_x1, mul_add, ← mul_assoc]
    _ = g3 K * ((y K * g1 K + g1 K * x3 K) * x1 K + g1 K * (x1 K * x3 K)) := by
        have hy1 : g1 K * y K = y K * g1 K + g1 K * x3 K := by
          rw [y_mul_g1, add_cancel_self_right K]
        rw [hy1]
    _ = g3 K * (y K * (g1 K * x1 K) + (g1 K * (x3 K * x1 K) + g1 K * (x1 K * x3 K))) := by
        simp only [add_mul, mul_assoc, add_assoc]
    _ = g3 K * (y K * (g1 K * x1 K)) := by
        rw [← x1_mul_x3, add_self_eq_zero K, add_zero]
    _ = g3 K * (y K + x2 K * x1 K) * (g1 K * x1 K) := by
        simp only [mul_add, add_mul, mul_assoc, hkill, mul_zero, add_zero]

private lemma anti_hy_x2 :
    (g2 K * x2 K) * (g3 K * (y K + x2 K * x1 K)) =
      (g3 K * (y K + x2 K * x1 K)) * (g2 K * x2 K) + (g3 K * x3 K) * (g2 K * x2 K) := by
  have h1 : x2 K * (x2 K * x1 K) = 0 := by rw [← mul_assoc, x2_sq, zero_mul]
  have h2 : (x2 K * x1 K) * x2 K = x2 K * x3 K := by
    calc
      (x2 K * x1 K) * x2 K = x2 K * (x1 K * x2 K) := mul_assoc _ _ _
      _ = x2 K * (x2 K * x1 K + x3 K) := by
          have h : x1 K * x2 K = x2 K * x1 K + x3 K := by
            rw [x2_mul_x1, add_cancel_self_right K]
          rw [h]
      _ = x2 K * x3 K := by rw [mul_add, ← mul_assoc, x2_sq, zero_mul, zero_add]
  have h3 : g2 K * x2 K * g3 K = g3 K * (g2 K * x2 K) := by
    rw [mul_assoc, x2_mul_g3, ← mul_assoc, g2_mul_g3, ← g3_mul_g2, mul_assoc]
  have h4 : (x2 K * x1 K) * (g2 K * x2 K) = g2 K * (x2 K * x3 K) := by
    calc
      (x2 K * x1 K) * (g2 K * x2 K) = x2 K * (x1 K * g2 K) * x2 K := by simp only [mul_assoc]
      _ = (x2 K * g2 K) * (x1 K * x2 K) := by rw [x1_mul_g2]; simp only [mul_assoc]
      _ = g2 K * ((x2 K * x1 K) * x2 K) := by rw [x2_mul_g2]; simp only [mul_assoc]
      _ = g2 K * (x2 K * x3 K) := by rw [h2]
  have h5 : g2 K * (x2 K * y K) = y K * (g2 K * x2 K) := by
    calc
      g2 K * (x2 K * y K) = g2 K * (y K * x2 K + x2 K * x3 K) := by
          have hy2 : x2 K * y K = y K * x2 K + x2 K * x3 K := by
            rw [y_mul_x2, add_cancel_self_right K]
          rw [hy2]
      _ = (g2 K * y K) * x2 K + g2 K * (x2 K * x3 K) := by rw [mul_add, ← mul_assoc]
      _ = (y K * g2 K + g2 K * x3 K) * x2 K + g2 K * (x2 K * x3 K) := by
          have hy2 : g2 K * y K = y K * g2 K + g2 K * x3 K := by
            rw [y_mul_g2, add_cancel_self_right K]
          rw [hy2]
      _ = y K * (g2 K * x2 K) + (g2 K * (x2 K * x3 K) + g2 K * (x2 K * x3 K)) := by
          rw [add_mul, mul_assoc, mul_assoc, ← x2_mul_x3]; abel
      _ = y K * (g2 K * x2 K) := by rw [add_self_eq_zero K, add_zero]
  have h6 : g3 K * x3 K * (g2 K * x2 K) = g3 K * (g2 K * (x2 K * x3 K)) := by
    calc
      g3 K * x3 K * (g2 K * x2 K) = g3 K * (x3 K * g2 K) * x2 K := by simp only [mul_assoc]
      _ = g3 K * g2 K * (x3 K * x2 K) := by rw [x3_mul_g2]; simp only [mul_assoc]
      _ = g3 K * (g2 K * (x2 K * x3 K)) := by rw [← x2_mul_x3]; simp only [mul_assoc]
  calc
    g2 K * x2 K * (g3 K * (y K + x2 K * x1 K))
        = (g2 K * x2 K * g3 K) * (y K + x2 K * x1 K) := (mul_assoc _ _ _).symm
    _ = g3 K * (g2 K * (x2 K * y K + x2 K * (x2 K * x1 K))) := by
        rw [h3]; simp only [mul_add, mul_assoc]
    _ = g3 K * (y K * (g2 K * x2 K)) := by rw [h1, add_zero, h5]
    _ = g3 K * (y K * (g2 K * x2 K)) +
        (g3 K * (g2 K * (x2 K * x3 K)) + g3 K * (g2 K * (x2 K * x3 K))) := by
        rw [add_self_eq_zero K, add_zero]
    _ = g3 K * (y K + x2 K * x1 K) * (g2 K * x2 K) + g3 K * x3 K * (g2 K * x2 K) := by
        rw [h6]; simp only [mul_add, add_mul, mul_assoc, h4]; abel

private lemma anti_hx2_x1 :
    (g1 K * x1 K) * (g2 K * x2 K) = (g2 K * x2 K) * (g1 K * x1 K) + g3 K * x3 K := by
  calc
    g1 K * x1 K * (g2 K * x2 K) = g1 K * (x1 K * g2 K) * x2 K := by simp only [mul_assoc]
    _ = g3 K * (x1 K * x2 K) := by rw [x1_mul_g2]; simp only [g3, mul_assoc]
    _ = g3 K * (x2 K * x1 K + x3 K) := by
        have h : x1 K * x2 K = x2 K * x1 K + x3 K := by
          rw [x2_mul_x1, add_cancel_self_right K]
        rw [h]
    _ = g2 K * x2 K * (g1 K * x1 K) + g3 K * x3 K := by
        rw [mul_add]
        refine congrArg (· + g3 K * x3 K) ?_
        calc
          g3 K * (x2 K * x1 K) = (g2 K * g1 K) * x2 K * x1 K := by
            rw [g2_mul_g1, ← g3_def, mul_assoc]
          _ = g2 K * (g1 K * x2 K) * x1 K := by simp only [mul_assoc]
          _ = g2 K * x2 K * (g1 K * x1 K) := by rw [← x2_mul_g1]; simp only [mul_assoc]

private lemma anti_hy_g1 :
    g1 K * (g3 K * (y K + x2 K * x1 K)) =
      (g3 K * (y K + x2 K * x1 K)) * g1 K + (g3 K * x3 K) * g1 K := by
  have hcomm1 : g1 K * (x2 K * x1 K) = (x2 K * x1 K) * g1 K := by
    rw [← mul_assoc, ← x2_mul_g1, mul_assoc, ← x1_mul_g1, ← mul_assoc]
  calc
    g1 K * (g3 K * (y K + x2 K * x1 K))
        = (g3 K * g1 K) * (y K + x2 K * x1 K) := by rw [← mul_assoc, g1_mul_g3, g3_mul_g1]
    _ = g3 K * (g1 K * y K + g1 K * (x2 K * x1 K)) := by rw [mul_assoc, mul_add]
    _ = g3 K * ((y K * g1 K + g1 K * x3 K) + (x2 K * x1 K) * g1 K) := by
        have hy1 : g1 K * y K = y K * g1 K + g1 K * x3 K := by
          rw [y_mul_g1, add_cancel_self_right K]
        rw [hy1, hcomm1]
    _ = g3 K * (y K + x2 K * x1 K) * g1 K + (g3 K * g1 K) * x3 K := by
        simp only [add_mul, mul_add, mul_assoc]; abel
    _ = g3 K * (y K + x2 K * x1 K) * g1 K + (g3 K * x3 K) * g1 K := by
        refine congrArg (g3 K * (y K + x2 K * x1 K) * g1 K + ·) ?_
        rw [mul_assoc, ← x3_mul_g1, ← mul_assoc]

private lemma anti_hy_g2 :
    g2 K * (g3 K * (y K + x2 K * x1 K)) =
      (g3 K * (y K + x2 K * x1 K)) * g2 K + (g3 K * x3 K) * g2 K := by
  have hcomm2 : g2 K * (x2 K * x1 K) = (x2 K * x1 K) * g2 K := by
    rw [← mul_assoc, ← x2_mul_g2, mul_assoc, ← x1_mul_g2, ← mul_assoc]
  calc
    g2 K * (g3 K * (y K + x2 K * x1 K))
        = (g3 K * g2 K) * (y K + x2 K * x1 K) := by rw [← mul_assoc, g2_mul_g3, g3_mul_g2]
    _ = g3 K * (g2 K * y K + g2 K * (x2 K * x1 K)) := by rw [mul_assoc, mul_add]
    _ = g3 K * ((y K * g2 K + g2 K * x3 K) + (x2 K * x1 K) * g2 K) := by
        have hy2 : g2 K * y K = y K * g2 K + g2 K * x3 K := by
          rw [y_mul_g2, add_cancel_self_right K]
        rw [hy2, hcomm2]
    _ = g3 K * (y K + x2 K * x1 K) * g2 K + (g3 K * g2 K) * x3 K := by
        simp only [add_mul, mul_add, mul_assoc]; abel
    _ = g3 K * (y K + x2 K * x1 K) * g2 K + (g3 K * x3 K) * g2 K := by
        refine congrArg (g3 K * (y K + x2 K * x1 K) * g2 K + ·) ?_
        rw [mul_assoc, ← x3_mul_g2, ← mul_assoc]

private lemma anti_hy_x3 :
    (g3 K * x3 K) * (g3 K * (y K + x2 K * x1 K)) =
      (g3 K * (y K + x2 K * x1 K)) * (g3 K * x3 K) := by
  have hx3_comm : x3 K * (y K + x2 K * x1 K) = (y K + x2 K * x1 K) * x3 K := by
    rw [mul_add, add_mul, ← y_mul_x3, ← mul_assoc, ← x2_mul_x3, mul_assoc, ← x1_mul_x3,
      ← mul_assoc]
  have hg3c : g3 K * (y K + x2 K * x1 K) = (y K + x2 K * x1 K) * g3 K := by
    rw [mul_add, add_mul, ← y_mul_g3, ← mul_assoc, ← x2_mul_g3, mul_assoc, ← x1_mul_g3,
      ← mul_assoc]
  calc
    g3 K * x3 K * (g3 K * (y K + x2 K * x1 K))
        = g3 K * (x3 K * g3 K) * (y K + x2 K * x1 K) := by simp only [mul_assoc]
    _ = (g3 K * g3 K) * (x3 K * (y K + x2 K * x1 K)) := by rw [x3_mul_g3]; simp only [mul_assoc]
    _ = (g3 K * g3 K) * ((y K + x2 K * x1 K) * x3 K) := by rw [hx3_comm]
    _ = g3 K * (g3 K * (y K + x2 K * x1 K)) * x3 K := by simp only [mul_assoc]
    _ = g3 K * ((y K + x2 K * x1 K) * g3 K) * x3 K := by rw [hg3c]
    _ = g3 K * (y K + x2 K * x1 K) * (g3 K * x3 K) := by simp only [mul_assoc]

/-- Antipode bundled with its generator evaluations into `(BaseH K)ᵐᵒᵖ`. -/
def antipodeLift :=
  mkBaseHLift K
    (MulOpposite.op (g1 K))
    (MulOpposite.op (g2 K))
    (MulOpposite.op (g1 K * x1 K))
    (MulOpposite.op (g3 K * x3 K))
    (MulOpposite.op (g2 K * x2 K))
    (MulOpposite.op (g3 K * (y K + x2 K * x1 K)))
    (by rw [← MulOpposite.op_mul, g1_sq, MulOpposite.op_one])
    (by rw [← MulOpposite.op_mul, g2_sq, MulOpposite.op_one])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_zero]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc, ← mul_assoc (x1 K), x1_mul_g1, mul_assoc, x1_sq, mul_zero, mul_zero])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_zero]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc, ← mul_assoc (x3 K), x3_mul_g3, mul_assoc, x3_sq, mul_zero, mul_zero])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, g2_mul_g1])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc, x1_mul_g1, ← mul_assoc])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc, x1_mul_g2, ← mul_assoc, ← mul_assoc, g2_mul_g1])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc, x3_mul_g1, ← mul_assoc, ← mul_assoc, g3_mul_g1, g1_mul_g3])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc, x3_mul_g2, ← mul_assoc, ← mul_assoc, g3_mul_g2, g2_mul_g3])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      calc
        g1 K * x1 K * (g3 K * x3 K) = g1 K * (x1 K * g3 K) * x3 K := by simp only [mul_assoc]
        _ = (g1 K * g3 K) * (x1 K * x3 K) := by rw [x1_mul_g3]; simp only [mul_assoc]
        _ = (g3 K * g1 K) * (x3 K * x1 K) := by rw [g1_mul_g3, g3_mul_g1, x1_mul_x3]
        _ = g3 K * (g1 K * x3 K) * x1 K := by simp only [mul_assoc]
        _ = g3 K * x3 K * (g1 K * x1 K) := by rw [← x3_mul_g1]; simp only [mul_assoc])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_zero]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc, ← mul_assoc (x2 K), x2_mul_g2, mul_assoc, x2_sq, mul_zero, mul_zero])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc, x2_mul_g1, ← mul_assoc, ← mul_assoc, g2_mul_g1])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      rw [mul_assoc, x2_mul_g2, ← mul_assoc])
    (by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      refine congrArg MulOpposite.op ?_
      calc
        g3 K * x3 K * (g2 K * x2 K) = g3 K * (x3 K * g2 K) * x2 K := by simp only [mul_assoc]
        _ = (g3 K * g2 K) * (x3 K * x2 K) := by rw [x3_mul_g2]; simp only [mul_assoc]
        _ = (g2 K * g3 K) * (x2 K * x3 K) := by rw [g3_mul_g2, g2_mul_g3, x2_mul_x3]
        _ = g2 K * (g3 K * x2 K) * x3 K := by simp only [mul_assoc]
        _ = g2 K * x2 K * (g3 K * x3 K) := by rw [← x2_mul_g3]; simp only [mul_assoc])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add, anti_hx2_x1])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_zero, anti_hy_sq])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add,
      anti_hy_g1])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add,
      anti_hy_g2])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, anti_hy_x1])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, anti_hy_x3])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add,
      anti_hy_x2])

/-- Antipode as an `AlgHom` into `(BaseH K)ᵐᵒᵖ`. -/
def antipodeOp : BaseH K →ₐ[K] (BaseH K)ᵐᵒᵖ := (antipodeLift K).hom

/-- Antipode as a `K`-linear map `BaseH K →ₗ[K] BaseH K`. -/
def antipodeLM : BaseH K →ₗ[K] BaseH K :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap.comp (antipodeOp K).toLinearMap

lemma antipodeLM_apply (a : BaseH K) : antipodeLM K a = (antipodeOp K a).unop := rfl

lemma antipodeLM_mul (a b : BaseH K) :
    antipodeLM K (a * b) = antipodeLM K b * antipodeLM K a := by
  simp [antipodeLM_apply, map_mul]

lemma antipodeLM_one : antipodeLM K 1 = 1 := by simp [antipodeLM_apply]

@[simp] lemma antipodeLM_g1 : antipodeLM K (g1 K) = g1 K := by
  rw [antipodeLM_apply, antipodeOp, (antipodeLift K).map_g1]; rfl
@[simp] lemma antipodeLM_g2 : antipodeLM K (g2 K) = g2 K := by
  rw [antipodeLM_apply, antipodeOp, (antipodeLift K).map_g2]; rfl
@[simp] lemma antipodeLM_g3 : antipodeLM K (g3 K) = g3 K := by
  simp [g3, antipodeLM_mul, g2_mul_g1]
@[simp] lemma antipodeLM_x1 : antipodeLM K (x1 K) = g1 K * x1 K := by
  rw [antipodeLM_apply, antipodeOp, (antipodeLift K).map_x1]; rfl
@[simp] lemma antipodeLM_x3 : antipodeLM K (x3 K) = g3 K * x3 K := by
  rw [antipodeLM_apply, antipodeOp, (antipodeLift K).map_x3]; rfl
@[simp] lemma antipodeLM_x2 : antipodeLM K (x2 K) = g2 K * x2 K := by
  rw [antipodeLM_apply, antipodeOp, (antipodeLift K).map_x2]; rfl
@[simp] lemma antipodeLM_y : antipodeLM K (y K) = g3 K * (y K + x2 K * x1 K) := by
  rw [antipodeLM_apply, antipodeOp, (antipodeLift K).map_y]; rfl


omit [CharP K 2] in
/-- Left antipode check distributes across multiplication via anti-multiplicativity. -/
lemma leftAntipode_mul_mem {H : Type*} [Ring H] [Bialgebra K H]
    (S : H →ₗ[K] H) (hSmul : ∀ x y : H, S (x * y) = S y * S x) {a b : H}
    (ha : LinearMap.mul' K H (S.rTensor H (comul (R := K) a)) = algebraMap K H (counit (R := K) a))
    (hb : LinearMap.mul' K H (S.rTensor H (comul (R := K) b)) = algebraMap K H (counit (R := K) b)) :
    LinearMap.mul' K H (S.rTensor H (comul (R := K) (a * b))) = algebraMap K H (counit (R := K) (a * b)) := by
  have haddR : ∀ (x y : H) (v : H ⊗[K] H),
      LinearMap.mul' K H ((LinearMap.mulRight K (x + y) ∘ₗ S).rTensor H v) =
      LinearMap.mul' K H ((LinearMap.mulRight K x ∘ₗ S).rTensor H v) +
      LinearMap.mul' K H ((LinearMap.mulRight K y ∘ₗ S).rTensor H v) := by
    intro x y v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel
    | tmul c d => simp [mul_add, add_mul]
  have hmul : ∀ u v : H ⊗[K] H,
      LinearMap.mul' K H (S.rTensor H (u * v)) =
        LinearMap.mul' K H
          ((LinearMap.mulRight K (LinearMap.mul' K H (S.rTensor H u)) ∘ₗ S).rTensor H v) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero =>
      have h0 : (0 : H ⊗[K] H) * v = 0 := zero_mul v
      rw [h0]; simp
    | add u₁ u₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, ih₁, ih₂, map_add, map_add, haddR]
    | tmul a₁ a₂ =>
      induction v using TensorProduct.induction_on with
      | zero =>
        have h0 : (a₁ ⊗ₜ[K] a₂) * (0 : H ⊗[K] H) = 0 := mul_zero _
        rw [h0]; simp
      | add v₁ v₂ jh₁ jh₂ => simp [mul_add, map_add, jh₁, jh₂]
      | tmul b₁ b₂ =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, hSmul, mul_assoc]
  rw [Bialgebra.comul_mul, hmul, ha]
  have hscale : ∀ v : H ⊗[K] H,
      LinearMap.mul' K H
        ((LinearMap.mulRight K (algebraMap K H (counit (R := K) a)) ∘ₗ S).rTensor H v) =
      counit (R := K) a • LinearMap.mul' K H (S.rTensor H v) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add]
    | tmul c d =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mul'_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        smul_mul_assoc]
  rw [hscale, hb, Bialgebra.counit_mul, map_mul, Algebra.smul_def]

omit [CharP K 2] in
/-- Right antipode check distributes across multiplication via anti-multiplicativity. -/
lemma rightAntipode_mul_mem {H : Type*} [Ring H] [Bialgebra K H]
    (S : H →ₗ[K] H) (hSmul : ∀ x y : H, S (x * y) = S y * S x) {a b : H}
    (ha : LinearMap.mul' K H (S.lTensor H (comul (R := K) a)) = algebraMap K H (counit (R := K) a))
    (hb : LinearMap.mul' K H (S.lTensor H (comul (R := K) b)) = algebraMap K H (counit (R := K) b)) :
    LinearMap.mul' K H (S.lTensor H (comul (R := K) (a * b))) = algebraMap K H (counit (R := K) (a * b)) := by
  have haddL : ∀ (x y : H) (u : H ⊗[K] H),
      LinearMap.mul' K H ((LinearMap.mulLeft K (x + y) ∘ₗ S).lTensor H u) =
      LinearMap.mul' K H ((LinearMap.mulLeft K x ∘ₗ S).lTensor H u) +
      LinearMap.mul' K H ((LinearMap.mulLeft K y ∘ₗ S).lTensor H u) := by
    intro x y u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel
    | tmul c d => simp [mul_add, add_mul]
  have hmul : ∀ u v : H ⊗[K] H,
      LinearMap.mul' K H (S.lTensor H (u * v)) =
        LinearMap.mul' K H
          ((LinearMap.mulLeft K (LinearMap.mul' K H (S.lTensor H v)) ∘ₗ S).lTensor H u) := by
    intro u v
    induction u using TensorProduct.induction_on with
    | zero =>
      have h0 : (0 : H ⊗[K] H) * v = 0 := zero_mul v
      rw [h0]; simp
    | add u₁ u₂ ih₁ ih₂ =>
      rw [add_mul, map_add, map_add, ih₁, ih₂]; simp
    | tmul a₁ a₂ =>
      induction v using TensorProduct.induction_on with
      | zero =>
        have h0 : (a₁ ⊗ₜ[K] a₂) * (0 : H ⊗[K] H) = 0 := mul_zero _
        rw [h0]; simp
      | add v₁ v₂ jh₁ jh₂ =>
        rw [mul_add, map_add, map_add, jh₁, jh₂, map_add, map_add, haddL]
      | tmul b₁ b₂ =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, hSmul, mul_assoc]
  rw [Bialgebra.comul_mul, hmul, hb]
  have hscale : ∀ u : H ⊗[K] H,
      LinearMap.mul' K H
        ((LinearMap.mulLeft K (algebraMap K H (counit (R := K) b)) ∘ₗ S).lTensor H u) =
      counit (R := K) b • LinearMap.mul' K H (S.lTensor H u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add]
    | tmul c d =>
      simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mul'_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_smul_comm]
  rw [hscale, ha, Bialgebra.counit_mul, map_mul, Algebra.smul_def, ← map_mul, mul_comm, map_mul]

private noncomputable abbrev generic_hopfAlgebra {H : Type*} [Ring H] [Bialgebra K H]
    (g1' g2' x1' x3' x2' y' : H)
    (hgen : ∀ S : Subalgebra K H,
      g1' ∈ S → g2' ∈ S → x1' ∈ S → x3' ∈ S → x2' ∈ S → y' ∈ S → S = ⊤)
    (hg1_sq : g1' * g1' = 1) (hg2_sq : g2' * g2' = 1)
    (hg2_g1 : g2' * g1' = g1' * g2') (hx2_g1 : x2' * g1' = g1' * x2')
    (S : H →ₗ[K] H) (hSmul : ∀ x y : H, S (x * y) = S y * S x) (hS1 : S 1 = 1)
    (dg1 : comul (R := K) g1' = g1' ⊗ₜ[K] g1')
    (dg2 : comul (R := K) g2' = g2' ⊗ₜ[K] g2')
    (dx1 : comul (R := K) x1' = x1' ⊗ₜ[K] 1 + g1' ⊗ₜ[K] x1')
    (dx3 : comul (R := K) x3' = x3' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] x3')
    (dx2 : comul (R := K) x2' = x2' ⊗ₜ[K] 1 + g2' ⊗ₜ[K] x2')
    (dy  : comul (R := K) y'  = y' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] y' + (g1' * x2') ⊗ₜ[K] x1')
    (eg1 : counit (R := K) g1' = 1) (eg2 : counit (R := K) g2' = 1)
    (ex1 : counit (R := K) x1' = 0) (ex3 : counit (R := K) x3' = 0)
    (ex2 : counit (R := K) x2' = 0) (ey  : counit (R := K) y'  = 0)
    (Sg1 : S g1' = g1') (Sg2 : S g2' = g2')
    (Sx1 : S x1' = g1' * x1') (Sx3 : S x3' = (g1' * g2') * x3')
    (Sx2 : S x2' = g2' * x2') (Sy  : S y'  = (g1' * g2') * (y' + x2' * x1')) :
    HopfAlgebra K H where
  antipode := S
  mul_antipode_rTensor_comul := by
    have hg3_sq : (g1' * g2') * (g1' * g2') = 1 := by
      calc
        g1' * g2' * (g1' * g2') = g1' * (g2' * g1') * g2' := by simp only [mul_assoc]
        _ = (g1' * g1') * (g2' * g2') := by rw [hg2_g1]; simp only [mul_assoc]
        _ = 1 := by rw [hg1_sq, hg2_sq, one_mul]
    have Sg3 : S (g1' * g2') = g1' * g2' := by rw [hSmul, Sg1, Sg2, hg2_g1]
    let A : Subalgebra K H :=
      { carrier := {a | LinearMap.mul' K H (S.rTensor H (comul (R := K) a)) =
          algebraMap K H (counit (R := K) a)}
        mul_mem' := fun ha hb => leftAntipode_mul_mem K S hSmul ha hb
        one_mem' := by
          change LinearMap.mul' K H (S.rTensor H (comul (R := K) (1 : H))) =
            algebraMap K H (counit (R := K) (1 : H))
          rw [Bialgebra.comul_one, Bialgebra.counit_one, Algebra.TensorProduct.one_def,
            LinearMap.rTensor_tmul, LinearMap.mul'_apply, hS1, one_mul, map_one]
        add_mem' := fun {a b} ha hb => by
          change LinearMap.mul' K H (S.rTensor H (comul (R := K) (a + b))) =
            algebraMap K H (counit (R := K) (a + b))
          simp only [map_add]
          exact congrArg₂ (· + ·) ha hb
        zero_mem' := by
          change LinearMap.mul' K H (S.rTensor H (comul (R := K) (0 : H))) =
            algebraMap K H (counit (R := K) (0 : H))
          simp only [map_zero]
        algebraMap_mem' := fun r => by
          change LinearMap.mul' K H (S.rTensor H (comul (R := K) (algebraMap K H r))) =
            algebraMap K H (counit (R := K) (algebraMap K H r))
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul,
            Bialgebra.comul_one, Bialgebra.counit_one, Algebra.TensorProduct.one_def,
            LinearMap.rTensor_tmul, LinearMap.mul'_apply, hS1, one_mul,
            Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one] }
    have htop : A = ⊤ := by
      apply hgen
      · change LinearMap.mul' K H (S.rTensor H (comul (R := K) g1')) =
          algebraMap K H (counit (R := K) g1')
        rw [dg1, eg1, LinearMap.rTensor_tmul, LinearMap.mul'_apply, Sg1, hg1_sq, map_one]
      · change LinearMap.mul' K H (S.rTensor H (comul (R := K) g2')) =
          algebraMap K H (counit (R := K) g2')
        rw [dg2, eg2, LinearMap.rTensor_tmul, LinearMap.mul'_apply, Sg2, hg2_sq, map_one]
      · change LinearMap.mul' K H (S.rTensor H (comul (R := K) x1')) =
          algebraMap K H (counit (R := K) x1')
        rw [dx1, ex1, map_zero, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, LinearMap.mul'_apply, Sx1, Sg1, mul_one, add_self_eq_zero K]
      · change LinearMap.mul' K H (S.rTensor H (comul (R := K) x3')) =
          algebraMap K H (counit (R := K) x3')
        rw [dx3, ex3, map_zero, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, LinearMap.mul'_apply, Sx3, Sg3, mul_one, add_self_eq_zero K]
      · change LinearMap.mul' K H (S.rTensor H (comul (R := K) x2')) =
          algebraMap K H (counit (R := K) x2')
        rw [dx2, ex2, map_zero, map_add, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, LinearMap.mul'_apply, Sx2, Sg2, mul_one, add_self_eq_zero K]
      · change LinearMap.mul' K H (S.rTensor H (comul (R := K) y')) =
          algebraMap K H (counit (R := K) y')
        rw [dy, ey, map_zero]
        simp only [map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply, Sy, Sg3, hSmul, Sx2,
          Sg1, mul_one]
        have hterm : g2' * x2' * g1' * x1' = (g1' * g2') * (x2' * x1') := by
          calc
            g2' * x2' * g1' * x1' = g2' * (x2' * g1') * x1' := by simp only [mul_assoc]
            _ = (g2' * g1') * (x2' * x1') := by rw [hx2_g1]; simp only [mul_assoc]
            _ = (g1' * g2') * (x2' * x1') := by rw [hg2_g1]
        rw [hterm, mul_add]
        calc
          g1' * g2' * y' + g1' * g2' * (x2' * x1') + g1' * g2' * y' + g1' * g2' * (x2' * x1')
              = (g1' * g2' * y' + g1' * g2' * y') +
                (g1' * g2' * (x2' * x1') + g1' * g2' * (x2' * x1')) := by abel
          _ = 0 := by rw [add_self_eq_zero K, add_self_eq_zero K, add_zero]
    refine LinearMap.ext fun a => ?_
    have ha : a ∈ A := by rw [htop]; trivial
    exact ha
  mul_antipode_lTensor_comul := by
    have hg3_sq : (g1' * g2') * (g1' * g2') = 1 := by
      calc
        g1' * g2' * (g1' * g2') = g1' * (g2' * g1') * g2' := by simp only [mul_assoc]
        _ = (g1' * g1') * (g2' * g2') := by rw [hg2_g1]; simp only [mul_assoc]
        _ = 1 := by rw [hg1_sq, hg2_sq, one_mul]
    let A : Subalgebra K H :=
      { carrier := {a | LinearMap.mul' K H (S.lTensor H (comul (R := K) a)) =
          algebraMap K H (counit (R := K) a)}
        mul_mem' := fun ha hb => rightAntipode_mul_mem K S hSmul ha hb
        one_mem' := by
          change LinearMap.mul' K H (S.lTensor H (comul (R := K) (1 : H))) =
            algebraMap K H (counit (R := K) (1 : H))
          rw [Bialgebra.comul_one, Bialgebra.counit_one, Algebra.TensorProduct.one_def,
            LinearMap.lTensor_tmul, LinearMap.mul'_apply, hS1, one_mul, map_one]
        add_mem' := fun {a b} ha hb => by
          change LinearMap.mul' K H (S.lTensor H (comul (R := K) (a + b))) =
            algebraMap K H (counit (R := K) (a + b))
          simp only [map_add]
          exact congrArg₂ (· + ·) ha hb
        zero_mem' := by
          change LinearMap.mul' K H (S.lTensor H (comul (R := K) (0 : H))) =
            algebraMap K H (counit (R := K) (0 : H))
          simp only [map_zero]
        algebraMap_mem' := fun r => by
          change LinearMap.mul' K H (S.lTensor H (comul (R := K) (algebraMap K H r))) =
            algebraMap K H (counit (R := K) (algebraMap K H r))
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul,
            Bialgebra.comul_one, Bialgebra.counit_one, Algebra.TensorProduct.one_def,
            LinearMap.lTensor_tmul, LinearMap.mul'_apply, hS1, one_mul,
            Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one] }
    have htop : A = ⊤ := by
      apply hgen
      · change LinearMap.mul' K H (S.lTensor H (comul (R := K) g1')) =
          algebraMap K H (counit (R := K) g1')
        rw [dg1, eg1, LinearMap.lTensor_tmul, LinearMap.mul'_apply, Sg1, hg1_sq, map_one]
      · change LinearMap.mul' K H (S.lTensor H (comul (R := K) g2')) =
          algebraMap K H (counit (R := K) g2')
        rw [dg2, eg2, LinearMap.lTensor_tmul, LinearMap.mul'_apply, Sg2, hg2_sq, map_one]
      · change LinearMap.mul' K H (S.lTensor H (comul (R := K) x1')) =
          algebraMap K H (counit (R := K) x1')
        rw [dx1, ex1, map_zero, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, LinearMap.mul'_apply, hS1, Sx1, mul_one, ← mul_assoc, hg1_sq,
          one_mul, add_self_eq_zero K]
      · change LinearMap.mul' K H (S.lTensor H (comul (R := K) x3')) =
          algebraMap K H (counit (R := K) x3')
        rw [dx3, ex3, map_zero, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, LinearMap.mul'_apply, hS1, Sx3, mul_one, ← mul_assoc, hg3_sq,
          one_mul, add_self_eq_zero K]
      · change LinearMap.mul' K H (S.lTensor H (comul (R := K) x2')) =
          algebraMap K H (counit (R := K) x2')
        rw [dx2, ex2, map_zero, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, LinearMap.mul'_apply, hS1, Sx2, mul_one, ← mul_assoc, hg2_sq,
          one_mul, add_self_eq_zero K]
      · change LinearMap.mul' K H (S.lTensor H (comul (R := K) y')) =
          algebraMap K H (counit (R := K) y')
        rw [dy, ey, map_zero]
        simp only [map_add, LinearMap.lTensor_tmul, LinearMap.mul'_apply, hS1, Sy, Sx1, mul_one,
          ← mul_assoc, hg3_sq, one_mul]
        have hterm : g1' * x2' * g1' * x1' = x2' * x1' := by
          rw [mul_assoc g1' x2', hx2_g1, ← mul_assoc, hg1_sq, one_mul]
        rw [hterm]
        calc
          y' + (y' + x2' * x1') + x2' * x1'
              = (y' + y') + (x2' * x1' + x2' * x1') := by abel
          _ = 0 := by rw [add_self_eq_zero K, add_self_eq_zero K, add_zero]
    refine LinearMap.ext fun a => ?_
    have ha : a ∈ A := by rw [htop]; trivial
    exact ha

noncomputable instance instHopfAlgebraBaseH : HopfAlgebra K (BaseH K) :=
  generic_hopfAlgebra K (g1 K) (g2 K) (x1 K) (x3 K) (x2 K) (y K)
    (baseH_subalgebra_eq_top K) (g1_sq K) (g2_sq K) (g2_mul_g1 K) (x2_mul_g1 K)
    (antipodeLM K) (antipodeLM_mul K) (antipodeLM_one K)
    (comulAlg_g1 K) (comulAlg_g2 K) (comulAlg_x1 K) (comulAlg_x3 K) (comulAlg_x2 K) (comulAlg_y K)
    (counitAlg_g1 K) (counitAlg_g2 K) (counitAlg_x1 K) (counitAlg_x3 K) (counitAlg_x2 K) (counitAlg_y K)
    (antipodeLM_g1 K) (antipodeLM_g2 K) (antipodeLM_x1 K) (antipodeLM_x3 K) (antipodeLM_x2 K) (antipodeLM_y K)

/-! ### 4.1 The Non-Matched-Pair Order-8 Outer Hopf Automorphism `Σ` -/

private lemma sigma_hy_sq :
    (y K + x2 K * x1 K + x2 K) * (y K + x2 K * x1 K + x2 K) = 0 := by
  have hx2x1_x2 : (x2 K * x1 K) * x2 K = x2 K * x3 K := by
    calc
      (x2 K * x1 K) * x2 K = x2 K * (x1 K * x2 K) := mul_assoc _ _ _
      _ = x2 K * (x2 K * x1 K + x3 K) := by
          have h : x1 K * x2 K = x2 K * x1 K + x3 K := by
            rw [x2_mul_x1, add_cancel_self_right K]
          rw [h]
      _ = x2 K * x3 K := by rw [mul_add, ← mul_assoc, x2_sq, zero_mul, zero_add]
  have hx2_x2x1 : x2 K * (x2 K * x1 K) = 0 := by rw [← mul_assoc, x2_sq, zero_mul]
  calc
    (y K + x2 K * x1 K + x2 K) * (y K + x2 K * x1 K + x2 K)
        = y K * y K + y K * (x2 K * x1 K) + y K * x2 K +
          ((x2 K * x1 K) * y K + (x2 K * x1 K) * (x2 K * x1 K) + (x2 K * x1 K) * x2 K) +
          (x2 K * y K + x2 K * (x2 K * x1 K) + x2 K * x2 K) := by
          simp only [add_mul, mul_add]; abel
    _ = (x2 K * x1 K * y K + x2 K * x1 K * y K) +
        (x1 K * x2 K * x3 K + x1 K * x2 K * x3 K) +
        (x2 K * y K + x2 K * y K) + (x2 K * x3 K + x2 K * x3 K) := by
        rw [y_sq, x2_sq, y_mul_x2x1, y_mul_x2, x2x1_sq, hx2x1_x2, hx2_x2x1]; abel
    _ = 0 := by
        rw [add_self_eq_zero K (x2 K * x1 K * y K), add_self_eq_zero K (x1 K * x2 K * x3 K),
          add_self_eq_zero K (x2 K * y K), add_self_eq_zero K (x2 K * x3 K)]
        simp

private lemma sigma_hy_x1 :
    (y K + x2 K * x1 K + x2 K) * x2 K = x2 K * (y K + x2 K * x1 K + x2 K) := by
  have h1 : (x2 K * x1 K) * x2 K = x2 K * x3 K := by
    calc
      (x2 K * x1 K) * x2 K = x2 K * (x1 K * x2 K) := mul_assoc _ _ _
      _ = x2 K * (x2 K * x1 K + x3 K) := by
          have h : x1 K * x2 K = x2 K * x1 K + x3 K := by
            rw [x2_mul_x1, add_cancel_self_right K]
          rw [h]
      _ = x2 K * x3 K := by rw [mul_add, ← mul_assoc, x2_sq, zero_mul, zero_add]
  have h2 : x2 K * (x2 K * x1 K) = 0 := by rw [← mul_assoc, x2_sq, zero_mul]
  simp only [add_mul, mul_add, y_mul_x2, h1, h2, x2_sq, add_zero]
  rw [add_assoc, add_self_eq_zero K, add_zero]

private lemma sigma_hy_x2 :
    (y K + x2 K * x1 K + x2 K) * (x1 K + 1 + g1 K) =
      (x1 K + 1 + g1 K) * (y K + x2 K * x1 K + x2 K) + (x1 K + 1 + g1 K) * x3 K := by
  have h1 : (x2 K * x1 K) * x1 K = 0 := by rw [mul_assoc, x1_sq, mul_zero]
  have h2 : x1 K * (x2 K * x1 K) = x1 K * x3 K := by
    calc
      x1 K * (x2 K * x1 K) = x1 K * (x1 K * x2 K + x3 K) := by rw [x2_mul_x1]
      _ = x1 K * x3 K := by rw [mul_add, ← mul_assoc, x1_sq, zero_mul, zero_add]
  have h3 : (x2 K * x1 K) * g1 K = g1 K * (x2 K * x1 K) := by
    rw [mul_assoc, x1_mul_g1, ← mul_assoc, x2_mul_g1, mul_assoc]
  calc
    (y K + x2 K * x1 K + x2 K) * (x1 K + 1 + g1 K)
        = (y K * x1 K + y K + y K * g1 K) +
          ((x2 K * x1 K) * x1 K + x2 K * x1 K + (x2 K * x1 K) * g1 K) +
          (x2 K * x1 K + x2 K + x2 K * g1 K) := by
          simp only [add_mul, mul_add, mul_one]; abel
    _ = (x1 K * y K + y K + (g1 K * y K + g1 K * x3 K)) +
        (0 + x2 K * x1 K + g1 K * (x2 K * x1 K)) +
        ((x1 K * x2 K + x3 K) + x2 K + g1 K * x2 K) := by
        rw [y_mul_x1, y_mul_g1, h1, h3, x2_mul_g1, x2_mul_x1]
    _ = (x1 K * y K + x1 K * (x2 K * x1 K) + x1 K * x2 K) +
        (y K + x2 K * x1 K + x2 K) +
        (g1 K * y K + g1 K * (x2 K * x1 K) + g1 K * x2 K) +
        (x1 K * x3 K + x3 K + g1 K * x3 K) := by
        rw [h2]
        have hx13 : x1 K * x3 K + x1 K * x3 K = 0 := add_self_eq_zero K _
        calc
          x1 K * y K + y K + (g1 K * y K + g1 K * x3 K) +
              (0 + x2 K * x1 K + g1 K * (x2 K * x1 K)) +
              (x1 K * x2 K + x3 K + x2 K + g1 K * x2 K)
              = x1 K * y K + y K + (g1 K * y K + g1 K * x3 K) +
                (x2 K * x1 K + g1 K * (x2 K * x1 K)) +
                (x1 K * x2 K + x3 K + x2 K + g1 K * x2 K) +
                (x1 K * x3 K + x1 K * x3 K) := by rw [hx13, zero_add, add_zero]
          _ = _ := by abel
    _ = (x1 K + 1 + g1 K) * (y K + x2 K * x1 K + x2 K) + (x1 K + 1 + g1 K) * x3 K := by
        simp only [add_mul, mul_add, one_mul]; abel

/-- The outer order-8 Hopf automorphism `Σ` bundled with its generator evaluations. -/
def sigmaLift :=
  mkBaseHLift K (g2 K) (g1 K) (x2 K) (x3 K) (x1 K + 1 + g1 K) (y K + x2 K * x1 K + x2 K)
    (g2_sq K)
    (g1_sq K)
    (x2_sq K)
    (x3_sq K)
    (g2_mul_g1 K).symm
    (x2_mul_g2 K)
    (x2_mul_g1 K)
    (x3_mul_g2 K)
    (x3_mul_g1 K)
    (x2_mul_x3 K).symm
    (by
      have h1 : (1 + g1 K) * (1 + g1 K) = 0 := by
        rw [add_sq_charTwo K 1 (g1 K) (by simp), one_mul, g1_sq, add_self_eq_zero K]
      have hcomm : x1 K * (1 + g1 K) = (1 + g1 K) * x1 K := by
        rw [mul_add, add_mul, mul_one, one_mul, x1_mul_g1]
      rw [show x1 K + 1 + g1 K = x1 K + (1 + g1 K) by abel, add_sq_charTwo K _ _ hcomm,
        x1_sq, h1, add_zero])
    (by simp only [add_mul, mul_add, one_mul, mul_one, x1_mul_g2, g2_mul_g1])
    (by simp only [add_mul, mul_add, one_mul, mul_one, x1_mul_g1])
    (by simp only [add_mul, mul_add, one_mul, mul_one, x1_mul_x3, x3_mul_g1])
    (by
      simp only [add_mul, mul_add, one_mul, mul_one, x2_mul_g1]
      have h : x1 K * x2 K = x2 K * x1 K + x3 K := by
        rw [x2_mul_x1, add_cancel_self_right K]
      rw [h]; abel)
    (sigma_hy_sq K)
    (by
      have hc : (x2 K * x1 K) * g2 K = g2 K * (x2 K * x1 K) := by
        rw [mul_assoc, x1_mul_g2, ← mul_assoc, x2_mul_g2, mul_assoc]
      simp only [add_mul, mul_add, y_mul_g2, hc, x2_mul_g2]; abel)
    (by
      have hc : (x2 K * x1 K) * g1 K = g1 K * (x2 K * x1 K) := by
        rw [mul_assoc, x1_mul_g1, ← mul_assoc, x2_mul_g1, mul_assoc]
      simp only [add_mul, mul_add, y_mul_g1, hc, x2_mul_g1]; abel)
    (sigma_hy_x1 K)
    (by
      have hc : (x2 K * x1 K) * x3 K = x3 K * (x2 K * x1 K) := by
        rw [mul_assoc, x1_mul_x3, ← mul_assoc, x2_mul_x3, mul_assoc]
      simp only [add_mul, mul_add, y_mul_x3, hc, x2_mul_x3])
    (sigma_hy_x2 K)

/-- The outer order-8 Hopf automorphism `Σ : BaseH K →ₐ[K] BaseH K`. -/
def sigmaAlg : BaseH K →ₐ[K] BaseH K := (sigmaLift K).hom

@[simp] lemma sigma_g1 : sigmaAlg K (g1 K) = g2 K := (sigmaLift K).map_g1
@[simp] lemma sigma_g2 : sigmaAlg K (g2 K) = g1 K := (sigmaLift K).map_g2
@[simp] lemma sigma_g3 : sigmaAlg K (g3 K) = g3 K := by simp [g3, g2_mul_g1]
@[simp] lemma sigma_x1 : sigmaAlg K (x1 K) = x2 K := (sigmaLift K).map_x1
@[simp] lemma sigma_x3 : sigmaAlg K (x3 K) = x3 K := (sigmaLift K).map_x3
@[simp] lemma sigma_x2 : sigmaAlg K (x2 K) = x1 K + 1 + g1 K := (sigmaLift K).map_x2
@[simp] lemma sigma_y  : sigmaAlg K (y K)  = y K + x2 K * x1 K + x2 K := (sigmaLift K).map_y


lemma counit_comp_sigma : (counitAlg K).comp (sigmaAlg K) = counitAlg K := by
  apply baseH_algHom_ext <;> simp [add_self_eq_zero K]

lemma counit_sigma (a : BaseH K) : counit (R := K) (sigmaAlg K a) = counit (R := K) a :=
  AlgHom.congr_fun (counit_comp_sigma K) a

private lemma generic_comul_comp_sigma {H : Type*} [Ring H] [Algebra K H]
    (g1' g2' x1' x3' x2' y' : H)
    (hext : ∀ {f₁ f₂ : H →ₐ[K] H ⊗[K] H},
      f₁ g1' = f₂ g1' → f₁ g2' = f₂ g2' → f₁ x1' = f₂ x1' → f₁ x3' = f₂ x3' →
      f₁ x2' = f₂ x2' → f₁ y' = f₂ y' → f₁ = f₂)
    (hg2_g1 : g2' * g1' = g1' * g2') (hx2_g1 : x2' * g1' = g1' * x2')
    (Δ : H →ₐ[K] H ⊗[K] H) (σ : H →ₐ[K] H)
    (dg1 : Δ g1' = g1' ⊗ₜ[K] g1') (dg2 : Δ g2' = g2' ⊗ₜ[K] g2')
    (dx1 : Δ x1' = x1' ⊗ₜ[K] 1 + g1' ⊗ₜ[K] x1')
    (dx3 : Δ x3' = x3' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] x3')
    (dx2 : Δ x2' = x2' ⊗ₜ[K] 1 + g2' ⊗ₜ[K] x2')
    (dy  : Δ y'  = y' ⊗ₜ[K] 1 + (g1' * g2') ⊗ₜ[K] y' + (g1' * x2') ⊗ₜ[K] x1')
    (sg1 : σ g1' = g2') (sg2 : σ g2' = g1')
    (sx1 : σ x1' = x2') (sx3 : σ x3' = x3')
    (sx2 : σ x2' = x1' + 1 + g1') (sy : σ y' = y' + x2' * x1' + x2') :
    (Algebra.TensorProduct.map σ σ).comp Δ = Δ.comp σ := by
  have sg3 : σ (g1' * g2') = g1' * g2' := by rw [map_mul, sg1, sg2, hg2_g1]
  apply hext
  · simp only [AlgHom.comp_apply, dg1, dg2, sg1, Algebra.TensorProduct.map_tmul]
  · simp only [AlgHom.comp_apply, dg2, dg1, sg2, Algebra.TensorProduct.map_tmul]
  · simp only [AlgHom.comp_apply, dx1, dx2, sx1, sg1, map_add, map_one,
      Algebra.TensorProduct.map_tmul]
  · simp only [AlgHom.comp_apply, dx3, sx3, sg3, map_add, map_one,
      Algebra.TensorProduct.map_tmul]
  · simp only [AlgHom.comp_apply, dx2, sx2, map_add, map_one, dx1, dg1,
      Algebra.TensorProduct.map_tmul, sg2, Algebra.TensorProduct.one_def, add_tmul, tmul_add]
    have hkill : g1' ⊗ₜ[K] (1 : H) + g1' ⊗ₜ[K] (1 : H) = 0 := add_self_eq_zero K _
    set t1 := x1' ⊗ₜ[K] (1 : H)
    set t2 := (1 : H) ⊗ₜ[K] (1 : H)
    set t3 := g1' ⊗ₜ[K] (1 : H)
    set t4 := g1' ⊗ₜ[K] x1'
    set t5 := g1' ⊗ₜ[K] g1'
    calc
      t1 + t2 + t3 + (t4 + t3 + t5) = (t1 + t4) + t2 + t5 + (t3 + t3) := by abel
      _ = t1 + t4 + t2 + t5 := by rw [hkill, add_zero]
  · simp only [AlgHom.comp_apply, dy, sy, map_add, map_mul, dx2, dx1,
      Algebra.TensorProduct.map_tmul, sg3, sg1, sx2, sx1, map_one, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, add_tmul, tmul_add]
    rw [hg2_g1, hx2_g1]
    set a1 := y' ⊗ₜ[K] (1 : H)
    set a2 := (x2' * x1') ⊗ₜ[K] (1 : H)
    set a3 := x2' ⊗ₜ[K] (1 : H)
    set a4 := (g1' * g2') ⊗ₜ[K] y'
    set a5 := (g1' * g2') ⊗ₜ[K] (x2' * x1')
    set a6 := (g1' * g2') ⊗ₜ[K] x2'
    set a7 := (g2' * x1') ⊗ₜ[K] x2'
    set a8 := g2' ⊗ₜ[K] x2'
    set a9 := (g1' * x2') ⊗ₜ[K] x1'
    have hk1 : a9 + a9 = 0 := add_self_eq_zero K _
    have hk2 : a6 + a6 = 0 := add_self_eq_zero K _
    calc
      a1 + a2 + a3 + (a4 + a5 + a6) + (a7 + a8 + a6)
          = (a1 + a4 + a9) + (a2 + a7 + (a9 + a5)) + (a3 + a8) + (a6 + a6) + (a9 + a9) := by
            rw [hk1, hk2, add_zero, add_zero]
            have h : a1 + a2 + a3 + (a4 + a5 + a6) + (a7 + a8 + a6) =
                (a1 + a4) + (a2 + a7 + a5) + (a3 + a8) + (a6 + a6) := by abel
            have h' : (a1 + a4 + a9) + (a2 + a7 + (a9 + a5)) + (a3 + a8) =
                (a1 + a4) + (a2 + a7 + a5) + (a3 + a8) + (a9 + a9) := by abel
            rw [h, h', hk1, hk2]
      _ = (a1 + a4 + a9) + (a2 + a7 + (a9 + a5)) + (a3 + a8) := by
          rw [hk1, hk2, add_zero, add_zero]

lemma comul_comp_sigma :
    (Algebra.TensorProduct.map (sigmaAlg K) (sigmaAlg K)).comp (comulAlg K) =
      (comulAlg K).comp (sigmaAlg K) :=
  generic_comul_comp_sigma K (g1 K) (g2 K) (x1 K) (x3 K) (x2 K) (y K)
    (fun h1 h2 h3 h4 h5 h6 => baseH_algHom_ext K h1 h2 h3 h4 h5 h6)
    (g2_mul_g1 K) (x2_mul_g1 K) (comulAlg K) (sigmaAlg K)
    (comulAlg_g1 K) (comulAlg_g2 K) (comulAlg_x1 K) (comulAlg_x3 K) (comulAlg_x2 K) (comulAlg_y K)
    (sigma_g1 K) (sigma_g2 K) (sigma_x1 K) (sigma_x3 K) (sigma_x2 K) (sigma_y K)

/-- Powers of `Σ` as `K`-algebra endomorphisms. -/
def sigmaPow (n : ℕ) : BaseH K →ₐ[K] BaseH K :=
  match n with
  | 0 => AlgHom.id K (BaseH K)
  | n + 1 => (sigmaAlg K).comp (sigmaPow n)

lemma sigmaPow_add (m n : ℕ) : sigmaPow K (m + n) = (sigmaPow K m).comp (sigmaPow K n) := by
  induction m with
  | zero => simp [sigmaPow]
  | succ m ih =>
    rw [Nat.succ_add, sigmaPow, ih, sigmaPow, AlgHom.comp_assoc]

lemma sigmaPow_two_g1 : sigmaPow K 2 (g1 K) = g1 K := by simp [sigmaPow]
lemma sigmaPow_two_g2 : sigmaPow K 2 (g2 K) = g2 K := by simp [sigmaPow]
lemma sigmaPow_two_x1 : sigmaPow K 2 (x1 K) = x1 K + 1 + g1 K := by simp [sigmaPow]
lemma sigmaPow_two_x3 : sigmaPow K 2 (x3 K) = x3 K := by simp [sigmaPow]
lemma sigmaPow_two_x2 : sigmaPow K 2 (x2 K) = x2 K + 1 + g2 K := by simp [sigmaPow]
lemma sigmaPow_two_y :
    sigmaPow K 2 (y K) = y K + x3 K + g1 K * x2 K + x1 K + 1 + g1 K := by
  simp only [sigmaPow, AlgHom.comp_apply, AlgHom.id_apply, sigma_y, map_add, map_mul,
    sigma_x2, sigma_x1]
  simp only [add_mul, one_mul, x2_mul_x1]
  have h1 : x1 K * x2 K + x1 K * x2 K = 0 := add_self_eq_zero K _
  have h2 : x2 K + x2 K = 0 := add_self_eq_zero K _
  calc
    y K + (x1 K * x2 K + x3 K) + x2 K + (x1 K * x2 K + x2 K + g1 K * x2 K) +
        (x1 K + 1 + g1 K)
        = y K + x3 K + g1 K * x2 K + x1 K + 1 + g1 K +
          (x1 K * x2 K + x1 K * x2 K) + (x2 K + x2 K) := by abel
    _ = y K + x3 K + g1 K * x2 K + x1 K + 1 + g1 K := by rw [h1, h2, add_zero, add_zero]

lemma sigmaPow_four_g1 : sigmaPow K 4 (g1 K) = g1 K := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, sigmaPow_add]; simp [sigmaPow_two_g1]
lemma sigmaPow_four_g2 : sigmaPow K 4 (g2 K) = g2 K := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, sigmaPow_add]; simp [sigmaPow_two_g2]
lemma sigmaPow_four_x1 : sigmaPow K 4 (x1 K) = x1 K := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, sigmaPow_add]
  simp only [AlgHom.comp_apply, sigmaPow_two_x1, map_add, map_one, sigmaPow_two_g1]
  have h1 : (1 : BaseH K) + 1 = 0 := add_self_eq_zero K 1
  have h2 : g1 K + g1 K = 0 := add_self_eq_zero K (g1 K)
  calc
    x1 K + 1 + g1 K + 1 + g1 K = x1 K + (1 + 1) + (g1 K + g1 K) := by abel
    _ = x1 K := by rw [h1, h2, add_zero, add_zero]
lemma sigmaPow_four_x3 : sigmaPow K 4 (x3 K) = x3 K := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, sigmaPow_add]; simp [sigmaPow_two_x3]
lemma sigmaPow_four_x2 : sigmaPow K 4 (x2 K) = x2 K := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, sigmaPow_add]
  simp only [AlgHom.comp_apply, sigmaPow_two_x2, map_add, map_one, sigmaPow_two_g2]
  have h1 : (1 : BaseH K) + 1 = 0 := add_self_eq_zero K 1
  have h2 : g2 K + g2 K = 0 := add_self_eq_zero K (g2 K)
  calc
    x2 K + 1 + g2 K + 1 + g2 K = x2 K + (1 + 1) + (g2 K + g2 K) := by abel
    _ = x2 K := by rw [h1, h2, add_zero, add_zero]
lemma sigmaPow_four_y : sigmaPow K 4 (y K) = y K + 1 + g3 K := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, sigmaPow_add]
  simp only [AlgHom.comp_apply, sigmaPow_two_y, map_add, map_mul, map_one,
    sigmaPow_two_x3, sigmaPow_two_g1, sigmaPow_two_x2, sigmaPow_two_x1, mul_add, mul_one, ← g3_def]
  have h1 : x3 K + x3 K = 0 := add_self_eq_zero K _
  have h2 : g1 K * x2 K + g1 K * x2 K = 0 := add_self_eq_zero K _
  have h3 : x1 K + x1 K = 0 := add_self_eq_zero K _
  have h4 : (1 : BaseH K) + 1 = 0 := add_self_eq_zero K _
  have h5 : g1 K + g1 K = 0 := add_self_eq_zero K _
  calc
    y K + x3 K + g1 K * x2 K + x1 K + 1 + g1 K + x3 K +
        (g1 K * x2 K + g1 K + g3 K) + (x1 K + 1 + g1 K) + 1 + g1 K
        = y K + 1 + g3 K + (x3 K + x3 K) + (g1 K * x2 K + g1 K * x2 K) +
          (x1 K + x1 K) + (1 + 1) + (g1 K + g1 K) + (g1 K + g1 K) := by abel
    _ = y K + 1 + g3 K := by rw [h1, h2, h3, h4, h5]; simp

lemma sigmaPow_eight : sigmaPow K 8 = AlgHom.id K (BaseH K) := by
  rw [show (8 : ℕ) = 4 + 4 from rfl, sigmaPow_add]
  apply baseH_algHom_ext
  · simp [sigmaPow_four_g1]
  · simp [sigmaPow_four_g2]
  · simp [sigmaPow_four_x1]
  · simp [sigmaPow_four_x3]
  · simp [sigmaPow_four_x2]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, sigmaPow_four_y, map_add, map_one, map_mul,
      g3, sigmaPow_four_g1, sigmaPow_four_g2]
    have h1 : (1 : BaseH K) + 1 = 0 := add_self_eq_zero K _
    have h2 : g1 K * g2 K + g1 K * g2 K = 0 := add_self_eq_zero K _
    calc
      y K + 1 + g1 K * g2 K + 1 + g1 K * g2 K
          = y K + (1 + 1) + (g1 K * g2 K + g1 K * g2 K) := by abel
      _ = y K := by rw [h1, h2, add_zero, add_zero]

/-- `ZMod 8`-indexed action of `Σ` on `BaseH K`. -/
def sigmaZMod (k : ZMod 8) : BaseH K →ₐ[K] BaseH K := sigmaPow K k.val

lemma sigmaPow_mod_eight (n : ℕ) : sigmaPow K n = sigmaPow K (n % 8) := by
  have hdiv : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
  conv_lhs => rw [hdiv, sigmaPow_add]
  have h8 : ∀ q : ℕ, sigmaPow K (8 * q) = AlgHom.id K (BaseH K) := fun q => by
    induction q with
    | zero => simp [sigmaPow]
    | succ q ih => rw [Nat.mul_succ, sigmaPow_add, ih, sigmaPow_eight]; simp
  rw [h8, AlgHom.id_comp]

lemma sigmaZMod_zero : sigmaZMod K 0 = AlgHom.id K (BaseH K) := by
  simp [sigmaZMod, sigmaPow]

lemma sigmaZMod_add (i j : ZMod 8) :
    sigmaZMod K (i + j) = (sigmaZMod K i).comp (sigmaZMod K j) := by
  simp only [sigmaZMod, ZMod.val_add]
  rw [← sigmaPow_mod_eight, sigmaPow_add]

lemma counit_comp_sigmaZMod (k : ZMod 8) : (counitAlg K).comp (sigmaZMod K k) = counitAlg K := by
  change (counitAlg K).comp (sigmaPow K k.val) = counitAlg K
  induction k.val with
  | zero => simp [sigmaPow]
  | succ n ih => rw [sigmaPow, ← AlgHom.comp_assoc, counit_comp_sigma, ih]

omit [CharP K 2] in
private lemma generic_comul_comp_iter {H : Type*} [Ring H] [Algebra K H]
    (Δ : H →ₐ[K] H ⊗[K] H) (σ : H →ₐ[K] H)
    (h1 : (Algebra.TensorProduct.map σ σ).comp Δ = Δ.comp σ)
    (f : ℕ → H →ₐ[K] H) (hf0 : f 0 = AlgHom.id K H) (hfs : ∀ n, f (n + 1) = σ.comp (f n))
    (n : ℕ) :
    (Algebra.TensorProduct.map (f n) (f n)).comp Δ = Δ.comp (f n) := by
  induction n with
  | zero => rw [hf0, Algebra.TensorProduct.map_id]; simp
  | succ n ih =>
    rw [hfs, Algebra.TensorProduct.map_comp, AlgHom.comp_assoc, ih, ← AlgHom.comp_assoc,
      h1, AlgHom.comp_assoc]

lemma comul_comp_sigmaZMod (k : ZMod 8) :
    (Algebra.TensorProduct.map (sigmaZMod K k) (sigmaZMod K k)).comp (comulAlg K) =
      (comulAlg K).comp (sigmaZMod K k) :=
  generic_comul_comp_iter K (comulAlg K) (sigmaAlg K) (comul_comp_sigma K)
    (sigmaPow K) rfl (fun _ => rfl) k.val

end BaseHHopf

/-! ## Section 5: Generic Hopf Smash Product `HopfSmash K H G α` & Locality -/

/-- A `G`-action by `K`-algebra endomorphisms on a `K`-algebra `H`. -/
structure GroupAlgAction (K H G : Type*) [Field K] [Ring H] [Algebra K H]
    [AddCommGroup G] where
  act : G → H →ₐ[K] H
  act_zero : act 0 = AlgHom.id K H
  act_add : ∀ i j : G, act (i + j) = (act i).comp (act j)

/-- A `G`-action by Hopf algebra endomorphisms on a Hopf algebra `H`. -/
structure HopfGroupAction (K H G : Type*) [Field K] [Ring H] [HopfAlgebra K H]
    [AddCommGroup G] extends GroupAlgAction K H G where
  counit_act : ∀ (i : G) (h : H), counit (R := K) (act i h) = counit (R := K) h
  comul_act : ∀ (i : G) (h : H),
    Algebra.TensorProduct.map (act i) (act i) (comul (R := K) h) = comul (R := K) (act i h)

/-- Smash product `H # K[G]` for a finite abelian group `G` acting by `K`-algebra automorphisms. -/
structure HopfSmash (K H G : Type*) [Field K] [Ring H] [Algebra K H]
    [AddCommGroup G] (α : GroupAlgAction K H G) where
  coeff : G → H

namespace HopfSmash

section AlgStruct
variable {K H G : Type*} [Field K] [Ring H] [Algebra K H]
  [AddCommGroup G] {α : GroupAlgAction K H G}

lemma ext' {u v : HopfSmash K H G α} (h : ∀ k, u.coeff k = v.coeff k) : u = v := by
  cases u; cases v; congr; funext k; exact h k

instance : Zero (HopfSmash K H G α) := ⟨⟨fun _ => 0⟩⟩
instance : Add (HopfSmash K H G α) := ⟨fun u v => ⟨fun k => u.coeff k + v.coeff k⟩⟩
instance : Neg (HopfSmash K H G α) := ⟨fun u => ⟨fun k => -u.coeff k⟩⟩
instance : Sub (HopfSmash K H G α) := ⟨fun u v => ⟨fun k => u.coeff k - v.coeff k⟩⟩
instance : SMul K (HopfSmash K H G α) := ⟨fun r u => ⟨fun k => r • u.coeff k⟩⟩

@[simp] lemma zero_coeff (k : G) : (0 : HopfSmash K H G α).coeff k = 0 := rfl
@[simp] lemma add_coeff (u v : HopfSmash K H G α) (k : G) :
    (u + v).coeff k = u.coeff k + v.coeff k := rfl
@[simp] lemma neg_coeff (u : HopfSmash K H G α) (k : G) : (-u).coeff k = -u.coeff k := rfl
@[simp] lemma sub_coeff (u v : HopfSmash K H G α) (k : G) :
    (u - v).coeff k = u.coeff k - v.coeff k := rfl
@[simp] lemma smul_coeff (r : K) (u : HopfSmash K H G α) (k : G) :
    (r • u).coeff k = r • u.coeff k := rfl

lemma act_zero_apply (h : H) : α.act 0 h = h := by
  rw [α.act_zero]; rfl

lemma act_add_apply (i j : G) (h : H) : α.act (i + j) h = α.act i (α.act j h) := by
  rw [α.act_add]; rfl

instance [DecidableEq G] : One (HopfSmash K H G α) := ⟨⟨fun k => if k = 0 then 1 else 0⟩⟩
@[simp] lemma one_coeff [DecidableEq G] (k : G) :
    (1 : HopfSmash K H G α).coeff k = if k = 0 then 1 else 0 := rfl

instance [Fintype G] : Mul (HopfSmash K H G α) :=
  ⟨fun u v => ⟨fun k => ∑ i : G, u.coeff i * α.act i (v.coeff (k - i))⟩⟩
@[simp] lemma mul_coeff [Fintype G] (u v : HopfSmash K H G α) (k : G) :
    (u * v).coeff k = ∑ i : G, u.coeff i * α.act i (v.coeff (k - i)) := rfl

section RingInst
variable [Fintype G] [DecidableEq G]

instance : Ring (HopfSmash K H G α) where
  add := (· + ·)
  add_assoc _ _ _ := ext' fun _ => add_assoc _ _ _
  zero := 0
  zero_add _ := ext' fun _ => zero_add _
  add_zero _ := ext' fun _ => add_zero _
  nsmul := nsmulRec
  add_comm _ _ := ext' fun _ => add_comm _ _
  neg := (-·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := ext' fun _ => sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel _ := ext' fun _ => neg_add_cancel _
  mul := (· * ·)
  mul_assoc u v w := ext' fun k => by
    simp only [mul_coeff, Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fintype.sum_equiv (Equiv.addLeft i).symm _ _ fun j => ?_
    simp only [Equiv.addLeft_symm_apply, map_mul, mul_assoc]
    have hact : α.act j (w.coeff (k - j)) = α.act i (α.act (-i + j) (w.coeff (k - i - (-i + j)))) := by
      have h1 : j = i + (-i + j) := by abel
      have h2 : k - j = (k - i) - (-i + j) := by abel
      rw [h2]
      calc
        α.act j (w.coeff (k - i - (-i + j)))
            = α.act (i + (-i + j)) (w.coeff (k - i - (-i + j))) := congrArg (fun g => α.act g _) h1
        _ = α.act i (α.act (-i + j) (w.coeff (k - i - (-i + j)))) := act_add_apply _ _ _
    have h3 : j - i = -i + j := by abel
    rw [h3, hact]
  one := 1
  one_mul u := ext' fun k => by
    simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single (0 : G)]
    · simp [act_zero_apply]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  mul_one u := ext' fun k => by
    simp only [mul_coeff, one_coeff]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      have hne : k - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ k) h
  zero_mul u := ext' fun k => by simp [mul_coeff]
  mul_zero u := ext' fun k => by simp [mul_coeff]
  left_distrib u v w := ext' fun k => by
    simp only [mul_coeff, add_coeff, map_add, mul_add, Finset.sum_add_distrib]
  right_distrib u v w := ext' fun k => by
    simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  npow := npowRec

instance : Module K (HopfSmash K H G α) where
  one_smul _ := ext' fun _ => one_smul K _
  mul_smul r s _ := ext' fun _ => mul_smul r s _
  smul_zero r := ext' fun _ => smul_zero r
  smul_add r _ _ := ext' fun _ => smul_add r _ _
  add_smul r s _ := ext' fun _ => add_smul r s _
  zero_smul _ := ext' fun _ => zero_smul K _

instance : Algebra K (HopfSmash K H G α) where
  algebraMap :=
    { toFun := fun r => ⟨fun k => if k = 0 then algebraMap K H r else 0⟩
      map_one' := ext' fun k => by by_cases h : k = 0 <;> simp [h]
      map_mul' := fun r s => ext' fun k => by
        simp only [mul_coeff]
        rw [Finset.sum_eq_single (0 : G)]
        · by_cases h : k = 0 <;> simp [h, act_zero_apply]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ 0) h
      map_zero' := ext' fun k => by simp
      map_add' := fun r s => ext' fun k => by by_cases h : k = 0 <;> simp [h] }
  commutes' r u := ext' fun k => by
    simp only [mul_coeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.sum_eq_single (0 : G), Finset.sum_eq_single k]
    · simp [act_zero_apply, Algebra.commutes]
    · intro i _ hi; have hne : k - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi); simp [hne]
    · intro h; exact absurd (Finset.mem_univ k) h
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  smul_def' r u := ext' fun k => by
    simp only [smul_coeff, mul_coeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.sum_eq_single (0 : G)]
    · simp [act_zero_apply, Algebra.smul_def]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h

/-- Linear equivalence `HopfSmash K H G α ≃ₗ[K] (G → H)` for finite-dimensionality. -/
def toFunEquiv : HopfSmash K H G α ≃ₗ[K] (G → H) where
  toFun := coeff
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [FiniteDimensional K H] : FiniteDimensional K (HopfSmash K H G α) :=
  Module.Finite.equiv toFunEquiv.symm

@[simp] lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → HopfSmash K H G α) (k : G) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Basis insertion `ι k h = h # t^k`. -/
def ι (k : G) (h : H) : HopfSmash K H G α := ⟨fun j => if j = k then h else 0⟩

omit [Fintype G] in
@[simp] lemma ι_coeff (k j : G) (h : H) : (ι (α := α) k h).coeff j = if j = k then h else 0 := rfl

omit [Fintype G] in
lemma ι_zero (k : G) : ι (α := α) k 0 = 0 := ext' fun j => by simp
omit [Fintype G] in
lemma ι_add (k : G) (h₁ h₂ : H) : ι (α := α) k (h₁ + h₂) = ι k h₁ + ι k h₂ :=
  ext' fun j => by by_cases h : j = k <;> simp [h]
omit [Fintype G] in
lemma ι_smul (k : G) (r : K) (h : H) : ι (α := α) k (r • h) = r • ι k h :=
  ext' fun j => by by_cases h : j = k <;> simp [h]

omit [Fintype G] in
lemma ι_one_eq_one : ι (α := α) 0 1 = 1 := rfl
lemma ι_algebraMap (r : K) : ι (α := α) 0 (algebraMap K H r) = algebraMap K _ r := rfl

lemma ι_mul (k₁ k₂ : G) (h₁ h₂ : H) :
    ι (α := α) k₁ h₁ * ι k₂ h₂ = ι (k₁ + k₂) (h₁ * α.act k₁ h₂) := by
  apply ext'; intro j
  simp only [mul_coeff, ι_coeff]
  rw [Finset.sum_eq_single k₁]
  · by_cases h : j = k₁ + k₂
    · subst h; simp
    · have hne : j - k₁ ≠ k₂ := fun h' => h (eq_add_of_sub_eq' h')
      simp [h, hne]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ k₁) h

lemma eq_sum_ι (u : HopfSmash K H G α) : u = ∑ k : G, ι k (u.coeff k) := by
  apply ext'; intro j
  simp only [sum_coeff, ι_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Linear insertion `H →ₗ[K] HopfSmash K H G α`. -/
def ιLM (k : G) : H →ₗ[K] HopfSmash K H G α where
  toFun := ι k
  map_add' := ι_add k
  map_smul' := ι_smul k

/-- Linear projection `HopfSmash K H G α →ₗ[K] H`. -/
def projLM (k : G) : HopfSmash K H G α →ₗ[K] H where
  toFun u := u.coeff k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma ιLM_apply (k : G) (h : H) : ιLM (α := α) k h = ι k h := rfl
@[simp] lemma projLM_apply (k : G) (u : HopfSmash K H G α) : projLM (α := α) k u = u.coeff k := rfl

lemma linearMap_ext_ι {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : HopfSmash K H G α →ₗ[K] M} (h : ∀ k x, f (ι k x) = g (ι k x)) : f = g := by
  refine LinearMap.ext fun u => ?_
  rw [eq_sum_ι u, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => h k (u.coeff k)

end RingInst
end AlgStruct

section HopfStruct
variable {K H G : Type*} [Field K] [Ring H] [HopfAlgebra K H]
  [AddCommGroup G] [Fintype G] [DecidableEq G] {β : HopfGroupAction K H G}

/-- Comultiplication on `HopfSmash K H G β.toGroupAlgAction`. -/
noncomputable def comulLM :
    HopfSmash K H G β.toGroupAlgAction →ₗ[K]
      HopfSmash K H G β.toGroupAlgAction ⊗[K] HopfSmash K H G β.toGroupAlgAction :=
  ∑ k : G, (TensorProduct.map (ιLM k) (ιLM k)) ∘ₗ (comul (R := K) (A := H)) ∘ₗ projLM k

/-- Counit on `HopfSmash K H G β.toGroupAlgAction`. -/
noncomputable def counitLM : HopfSmash K H G β.toGroupAlgAction →ₗ[K] K :=
  ∑ k : G, (counit (R := K) (A := H)) ∘ₗ projLM k

/-- Antipode on `HopfSmash K H G β.toGroupAlgAction`. -/
noncomputable def antipodeLM :
    HopfSmash K H G β.toGroupAlgAction →ₗ[K] HopfSmash K H G β.toGroupAlgAction :=
  ∑ k : G, ιLM (-k) ∘ₗ (β.act (-k)).toLinearMap ∘ₗ antipode K (A := H) ∘ₗ projLM k

lemma comulLM_ι (k : G) (h : H) :
    comulLM (β := β) (ι k h) =
      TensorProduct.map (ιLM (α := β.toGroupAlgAction) k) (ιLM (α := β.toGroupAlgAction) k)
        (comul (R := K) h) := by
  simp only [comulLM, LinearMap.sum_apply, LinearMap.comp_apply, projLM_apply, ι_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · intro h'; exact absurd (Finset.mem_univ k) h'

lemma counitLM_ι (k : G) (h : H) : counitLM (β := β) (ι k h) = counit (R := K) h := by
  simp only [counitLM, LinearMap.sum_apply, LinearMap.comp_apply, projLM_apply, ι_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · intro h'; exact absurd (Finset.mem_univ k) h'

lemma antipodeLM_ι (k : G) (h : H) :
    antipodeLM (β := β) (ι k h) = ι (-k) (β.act (-k) (antipode K h)) := by
  simp only [antipodeLM, LinearMap.sum_apply, LinearMap.comp_apply, projLM_apply, ι_coeff]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi, ι_zero]
  · intro h'; exact absurd (Finset.mem_univ k) h'

set_option maxHeartbeats 400000 in
noncomputable instance instCoalgebra : Coalgebra K (HopfSmash K H G β.toGroupAlgAction) where
  comul := comulLM
  counit := counitLM
  coassoc := by
    let ιL : G → H →ₗ[K] HopfSmash K H G β.toGroupAlgAction :=
      fun k => ιLM (α := β.toGroupAlgAction) k
    apply linearMap_ext_ι; intro k h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comulLM_ι]
    have hL : ∀ u : H ⊗[K] H,
        (TensorProduct.assoc K (HopfSmash K H G β.toGroupAlgAction)
            (HopfSmash K H G β.toGroupAlgAction) (HopfSmash K H G β.toGroupAlgAction))
          (comulLM.rTensor (HopfSmash K H G β.toGroupAlgAction) (TensorProduct.map (ιL k) (ιL k) u)) =
        TensorProduct.map (ιL k) (TensorProduct.map (ιL k) (ιL k))
          ((TensorProduct.assoc K H H H) ((comul (R := K)).rTensor H u)) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero =>
        rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ιL, ιLM_apply, comulLM_ι]
        induction comul (R := K) a using TensorProduct.induction_on with
        | zero =>
          rw [map_zero, zero_tmul, map_zero, zero_tmul, map_zero, map_zero]
        | add v₁ v₂ ih₁ ih₂ =>
          rw [map_add, add_tmul, map_add, add_tmul, map_add, map_add, ih₁, ih₂]
        | tmul x y => simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul]; rfl
    have hR : ∀ u : H ⊗[K] H,
        comulLM.lTensor (HopfSmash K H G β.toGroupAlgAction) (TensorProduct.map (ιL k) (ιL k) u) =
        TensorProduct.map (ιL k) (TensorProduct.map (ιL k) (ιL k))
          ((comul (R := K)).lTensor H u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, ιL, ιLM_apply, comulLM_ι]
    change (TensorProduct.assoc K (HopfSmash K H G β.toGroupAlgAction)
            (HopfSmash K H G β.toGroupAlgAction) (HopfSmash K H G β.toGroupAlgAction))
        (comulLM.rTensor (HopfSmash K H G β.toGroupAlgAction)
          (TensorProduct.map (ιL k) (ιL k) (comul (R := K) h))) =
      comulLM.lTensor (HopfSmash K H G β.toGroupAlgAction)
        (TensorProduct.map (ιL k) (ιL k) (comul (R := K) h))
    rw [hL, hR]
    have hco : (TensorProduct.assoc K H H H) ((comul (R := K)).rTensor H (comul (R := K) h)) =
        (comul (R := K)).lTensor H (comul (R := K) h) :=
      LinearMap.congr_fun (Coalgebra.coassoc (R := K) (A := H)) h
    rw [hco]
  rTensor_counit_comp_comul := by
    let ιL : G → H →ₗ[K] HopfSmash K H G β.toGroupAlgAction :=
      fun k => ιLM (α := β.toGroupAlgAction) k
    apply linearMap_ext_ι; intro k h
    simp only [LinearMap.comp_apply, comulLM_ι]
    have hL : ∀ u : H ⊗[K] H,
        counitLM.rTensor (HopfSmash K H G β.toGroupAlgAction) (TensorProduct.map (ιL k) (ιL k) u) =
        TensorProduct.map LinearMap.id (ιL k) ((counit (R := K)).rTensor H u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.id_apply,
          ιL, ιLM_apply, counitLM_ι]
    change counitLM.rTensor (HopfSmash K H G β.toGroupAlgAction)
        (TensorProduct.map (ιL k) (ιL k) (comul (R := K) h)) =
      (1 : K) ⊗ₜ[K] ι k h
    rw [hL]
    have hc : (counit (R := K)).rTensor H (comul (R := K) h) = (1 : K) ⊗ₜ[K] h :=
      LinearMap.congr_fun (Coalgebra.rTensor_counit_comp_comul (R := K) (A := H)) h
    rw [hc]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, ιL, ιLM_apply]
  lTensor_counit_comp_comul := by
    let ιL : G → H →ₗ[K] HopfSmash K H G β.toGroupAlgAction :=
      fun k => ιLM (α := β.toGroupAlgAction) k
    apply linearMap_ext_ι; intro k h
    simp only [LinearMap.comp_apply, comulLM_ι]
    have hL : ∀ u : H ⊗[K] H,
        counitLM.lTensor (HopfSmash K H G β.toGroupAlgAction) (TensorProduct.map (ιL k) (ιL k) u) =
        TensorProduct.map (ιL k) LinearMap.id ((counit (R := K)).lTensor H u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.id_apply,
          ιL, ιLM_apply, counitLM_ι]
    change counitLM.lTensor (HopfSmash K H G β.toGroupAlgAction)
        (TensorProduct.map (ιL k) (ιL k) (comul (R := K) h)) =
      ι k h ⊗ₜ[K] (1 : K)
    rw [hL]
    have hc : (counit (R := K)).lTensor H (comul (R := K) h) = h ⊗ₜ[K] (1 : K) :=
      LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := K) (A := H)) h
    rw [hc]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, ιL, ιLM_apply]

noncomputable instance instBialgebra : Bialgebra K (HopfSmash K H G β.toGroupAlgAction) :=
  Bialgebra.mk' K (HopfSmash K H G β.toGroupAlgAction)
    (by change counitLM (ι 0 1) = 1; rw [counitLM_ι, Bialgebra.counit_one])
    (fun {u v} => by
      change counitLM (u * v) = counitLM u * counitLM v
      rw [eq_sum_ι u, eq_sum_ι v, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [ι_mul, counitLM_ι, counitLM_ι, counitLM_ι, Bialgebra.counit_mul, β.counit_act])
    (by
      change comulLM (ι 0 1) = 1
      rw [comulLM_ι, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
        TensorProduct.map_tmul, ιLM_apply, ι_one_eq_one, ← Algebra.TensorProduct.one_def])
    (fun {u v} => by
      let ιL : G → H →ₗ[K] HopfSmash K H G β.toGroupAlgAction :=
        fun k => ιLM (α := β.toGroupAlgAction) k
      change comulLM (u * v) = comulLM u * comulLM v
      have hmul_ι : ∀ (k₁ k₂ : G) (a b : H),
          comulLM (β := β) (ι k₁ a * ι k₂ b) = comulLM (ι k₁ a) * comulLM (ι k₂ b) := by
        intro k₁ k₂ a b
        rw [ι_mul, comulLM_ι, comulLM_ι, comulLM_ι, Bialgebra.comul_mul, ← β.comul_act k₁ b]
        have hstep : ∀ (x y : H ⊗[K] H),
            TensorProduct.map (ιL (k₁ + k₂)) (ιL (k₁ + k₂))
              (x * Algebra.TensorProduct.map (β.act k₁) (β.act k₁) y) =
            TensorProduct.map (ιL k₁) (ιL k₁) x * TensorProduct.map (ιL k₂) (ιL k₂) y := by
          intro x y
          induction x using TensorProduct.induction_on with
          | zero =>
            have h0 : (0 : H ⊗[K] H) * Algebra.TensorProduct.map (β.act k₁) (β.act k₁) y = 0 :=
              zero_mul _
            rw [h0, map_zero, map_zero, zero_mul]
          | add x₁ x₂ ih₁ ih₂ => rw [add_mul, map_add, map_add, ih₁, ih₂, add_mul]
          | tmul a₁ a₂ =>
            induction y using TensorProduct.induction_on with
            | zero =>
              have h0 : (a₁ ⊗ₜ[K] a₂) *
                  Algebra.TensorProduct.map (β.act k₁) (β.act k₁) (0 : H ⊗[K] H) = 0 := by
                rw [map_zero, mul_zero]
              rw [h0, map_zero, map_zero, mul_zero]
            | add y₁ y₂ jh₁ jh₂ => rw [map_add, mul_add, map_add, map_add, jh₁, jh₂, mul_add]
            | tmul b₁ b₂ =>
              simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                TensorProduct.map_tmul, ιL, ιLM_apply, ι_mul]
        exact hstep (comul (R := K) a) (comul (R := K) b)
      rw [eq_sum_ι u, eq_sum_ι v, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => hmul_ι k₁ k₂ (u.coeff k₁) (v.coeff k₂))

set_option maxHeartbeats 400000 in
noncomputable instance instHopfAlgebra : HopfAlgebra K (HopfSmash K H G β.toGroupAlgAction) where
  antipode := antipodeLM
  mul_antipode_rTensor_comul := by
    let ιL : G → H →ₗ[K] HopfSmash K H G β.toGroupAlgAction :=
      fun k => ιLM (α := β.toGroupAlgAction) k
    apply linearMap_ext_ι; intro k h
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
    change LinearMap.mul' K (HopfSmash K H G β.toGroupAlgAction)
        (antipodeLM.rTensor (HopfSmash K H G β.toGroupAlgAction) (comulLM (ι k h))) =
      algebraMap K (HopfSmash K H G β.toGroupAlgAction) (counitLM (ι k h))
    rw [comulLM_ι, counitLM_ι]
    have hstep : ∀ u : H ⊗[K] H,
        LinearMap.mul' K (HopfSmash K H G β.toGroupAlgAction)
          (antipodeLM.rTensor (HopfSmash K H G β.toGroupAlgAction) (TensorProduct.map (ιL k) (ιL k) u)) =
        ι (α := β.toGroupAlgAction) 0 (β.act (-k) (LinearMap.mul' K H ((antipode K).rTensor H u))) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero, ι_zero]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, map_add, map_add, ι_add, ih₁, ih₂]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          ιL, ιLM_apply, antipodeLM_ι, ι_mul, neg_add_cancel, map_mul]
    change LinearMap.mul' K (HopfSmash K H G β.toGroupAlgAction)
        (antipodeLM.rTensor (HopfSmash K H G β.toGroupAlgAction)
          (TensorProduct.map (ιL k) (ιL k) (comul (R := K) h))) = _
    rw [hstep]
    have hant : LinearMap.mul' K H ((antipode K).rTensor H (comul (R := K) h)) =
        algebraMap K H (counit (R := K) h) :=
      LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := K) (A := H)) h
    rw [hant, AlgHom.commutes, ι_algebraMap]
  mul_antipode_lTensor_comul := by
    let ιL : G → H →ₗ[K] HopfSmash K H G β.toGroupAlgAction :=
      fun k => ιLM (α := β.toGroupAlgAction) k
    apply linearMap_ext_ι; intro k h
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply]
    change LinearMap.mul' K (HopfSmash K H G β.toGroupAlgAction)
        (antipodeLM.lTensor (HopfSmash K H G β.toGroupAlgAction) (comulLM (ι k h))) =
      algebraMap K (HopfSmash K H G β.toGroupAlgAction) (counitLM (ι k h))
    rw [comulLM_ι, counitLM_ι]
    have hstep : ∀ u : H ⊗[K] H,
        LinearMap.mul' K (HopfSmash K H G β.toGroupAlgAction)
          (antipodeLM.lTensor (HopfSmash K H G β.toGroupAlgAction) (TensorProduct.map (ιL k) (ιL k) u)) =
        ι (α := β.toGroupAlgAction) 0 (LinearMap.mul' K H ((antipode K).lTensor H u)) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero, map_zero, map_zero, ι_zero]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, map_add, map_add, ι_add, ih₁, ih₂]
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
          ιL, ιLM_apply, antipodeLM_ι, ι_mul, add_neg_cancel]
        rw [← act_add_apply, add_neg_cancel, act_zero_apply]
    change LinearMap.mul' K (HopfSmash K H G β.toGroupAlgAction)
        (antipodeLM.lTensor (HopfSmash K H G β.toGroupAlgAction)
          (TensorProduct.map (ιL k) (ιL k) (comul (R := K) h))) = _
    rw [hstep]
    have hant : LinearMap.mul' K H ((antipode K).lTensor H (comul (R := K) h)) =
        algebraMap K H (counit (R := K) h) :=
      LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := K) (A := H)) h
    rw [hant, ι_algebraMap]

end HopfStruct
end HopfSmash

/-! ### 5.1 Generic Locality Criterion and Nilpotency Proofs -/

section Locality
variable (K : Type*) [Field K] [CharP K 2]

omit [CharP K 2] in
/-- If `ε : A →ₐ[K] K` has every element of `ker ε` nilpotent, then `A` is a local ring. -/
lemma isLocalRing_of_algHom_nilpotent_ker {A : Type*} [Ring A] [Algebra K A]
    (ε : A →ₐ[K] K) (hnil : ∀ x : A, ε x = 0 → IsNilpotent x) : IsLocalRing A := by
  have hunit_of_ne : ∀ a : A, ε a ≠ 0 → IsUnit a := by
    intro a ha
    have h1 : IsNilpotent ((ε a)⁻¹ • a - 1) := by
      apply hnil
      simp [ha]
    have hu : IsUnit (1 + ((ε a)⁻¹ • a - 1)) := h1.isUnit_one_add
    have heq : 1 + ((ε a)⁻¹ • a - 1) = (ε a)⁻¹ • a := by abel
    rw [heq] at hu
    have hsc : IsUnit (algebraMap K A (ε a)) := (IsUnit.mk0 (ε a) ha).map (algebraMap K A)
    have hprod : algebraMap K A (ε a) * ((ε a)⁻¹ • a) = a := by
      rw [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ ha, one_smul]
    rw [← hprod]
    exact hsc.mul hu
  have : Nontrivial A := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have hε : ε 1 = ε 0 := congrArg ε h
    simp at hε
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : ε a = 0
  · right
    apply hunit_of_ne
    simp [ha]
  · left
    exact hunit_of_ne a ha

/-- Convolution in `ZMod 8 → K`. -/
def conv8 (f g : ZMod 8 → K) (k : ZMod 8) : K := ∑ i : ZMod 8, f i * g (k - i)

lemma add_sq_comm_charTwo (a b : K) : (a + b) * (a + b) = a * a + b * b := by
  have h : a * b + b * a = 0 := by rw [mul_comm b a]; exact add_self_eq_zero K _
  calc
    (a + b) * (a + b) = a * a + b * b + (a * b + b * a) := by
      simp only [add_mul, mul_add]; abel
    _ = a * a + b * b := by rw [h, add_zero]

lemma sum_zmod8 {M : Type*} [AddCommMonoid M] (f : ZMod 8 → M) :
    ∑ i : ZMod 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 :=
  Fin.sum_univ_eight f

omit [CharP K 2] in
lemma conv8_expand (g h : ZMod 8 → K) (k : ZMod 8) :
    conv8 K g h k = g 0 * h (k - 0) + g 1 * h (k - 1) + g 2 * h (k - 2) + g 3 * h (k - 3) +
      g 4 * h (k - 4) + g 5 * h (k - 5) + g 6 * h (k - 6) + g 7 * h (k - 7) :=
  sum_zmod8 fun i : ZMod 8 => g i * h (k - i)

lemma conv8_sq_0 (g : ZMod 8 → K) : conv8 K g g 0 = (g 0 + g 4) * (g 0 + g 4) := by
  rw [conv8_expand, add_sq_comm_charTwo]
  have s0 : (0 : ZMod 8) - 0 = 0 := by decide
  have s1 : (0 : ZMod 8) - 1 = 7 := by decide
  have s2 : (0 : ZMod 8) - 2 = 6 := by decide
  have s3 : (0 : ZMod 8) - 3 = 5 := by decide
  have s4 : (0 : ZMod 8) - 4 = 4 := by decide
  have s5 : (0 : ZMod 8) - 5 = 3 := by decide
  have s6 : (0 : ZMod 8) - 6 = 2 := by decide
  have s7 : (0 : ZMod 8) - 7 = 1 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6, s7, mul_comm (g 5) (g 3), mul_comm (g 6) (g 2),
    mul_comm (g 7) (g 1)]
  have h1 := add_self_eq_zero K (g 1 * g 7)
  have h2 := add_self_eq_zero K (g 2 * g 6)
  have h3 := add_self_eq_zero K (g 3 * g 5)
  calc
    g 0 * g 0 + g 1 * g 7 + g 2 * g 6 + g 3 * g 5 + g 4 * g 4 + g 3 * g 5 + g 2 * g 6 +
        g 1 * g 7
        = g 0 * g 0 + g 4 * g 4 + (g 1 * g 7 + g 1 * g 7) + (g 2 * g 6 + g 2 * g 6) +
          (g 3 * g 5 + g 3 * g 5) := by abel
    _ = g 0 * g 0 + g 4 * g 4 := by rw [h1, h2, h3, add_zero, add_zero, add_zero]

lemma conv8_sq_1 (g : ZMod 8 → K) : conv8 K g g 1 = 0 := by
  rw [conv8_expand]
  have s0 : (1 : ZMod 8) - 0 = 1 := by decide
  have s1 : (1 : ZMod 8) - 1 = 0 := by decide
  have s2 : (1 : ZMod 8) - 2 = 7 := by decide
  have s3 : (1 : ZMod 8) - 3 = 6 := by decide
  have s4 : (1 : ZMod 8) - 4 = 5 := by decide
  have s5 : (1 : ZMod 8) - 5 = 4 := by decide
  have s6 : (1 : ZMod 8) - 6 = 3 := by decide
  have s7 : (1 : ZMod 8) - 7 = 2 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6, s7, mul_comm (g 1) (g 0), mul_comm (g 5) (g 4),
    mul_comm (g 6) (g 3), mul_comm (g 7) (g 2)]
  have h0 := add_self_eq_zero K (g 0 * g 1)
  have h2 := add_self_eq_zero K (g 2 * g 7)
  have h3 := add_self_eq_zero K (g 3 * g 6)
  have h4 := add_self_eq_zero K (g 4 * g 5)
  calc
    g 0 * g 1 + g 0 * g 1 + g 2 * g 7 + g 3 * g 6 + g 4 * g 5 + g 4 * g 5 + g 3 * g 6 +
        g 2 * g 7
        = (g 0 * g 1 + g 0 * g 1) + (g 2 * g 7 + g 2 * g 7) + (g 3 * g 6 + g 3 * g 6) +
          (g 4 * g 5 + g 4 * g 5) := by abel
    _ = 0 := by rw [h0, h2, h3, h4, add_zero, add_zero, add_zero]

lemma conv8_sq_2 (g : ZMod 8 → K) : conv8 K g g 2 = (g 1 + g 5) * (g 1 + g 5) := by
  rw [conv8_expand, add_sq_comm_charTwo]
  have s0 : (2 : ZMod 8) - 0 = 2 := by decide
  have s1 : (2 : ZMod 8) - 1 = 1 := by decide
  have s2 : (2 : ZMod 8) - 2 = 0 := by decide
  have s3 : (2 : ZMod 8) - 3 = 7 := by decide
  have s4 : (2 : ZMod 8) - 4 = 6 := by decide
  have s5 : (2 : ZMod 8) - 5 = 5 := by decide
  have s6 : (2 : ZMod 8) - 6 = 4 := by decide
  have s7 : (2 : ZMod 8) - 7 = 3 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6, s7, mul_comm (g 2) (g 0), mul_comm (g 6) (g 4),
    mul_comm (g 7) (g 3)]
  have h0 := add_self_eq_zero K (g 0 * g 2)
  have h3 := add_self_eq_zero K (g 3 * g 7)
  have h4 := add_self_eq_zero K (g 4 * g 6)
  calc
    g 0 * g 2 + g 1 * g 1 + g 0 * g 2 + g 3 * g 7 + g 4 * g 6 + g 5 * g 5 + g 4 * g 6 +
        g 3 * g 7
        = g 1 * g 1 + g 5 * g 5 + (g 0 * g 2 + g 0 * g 2) + (g 3 * g 7 + g 3 * g 7) +
          (g 4 * g 6 + g 4 * g 6) := by abel
    _ = g 1 * g 1 + g 5 * g 5 := by rw [h0, h3, h4, add_zero, add_zero, add_zero]

lemma conv8_sq_3 (g : ZMod 8 → K) : conv8 K g g 3 = 0 := by
  rw [conv8_expand]
  have s0 : (3 : ZMod 8) - 0 = 3 := by decide
  have s1 : (3 : ZMod 8) - 1 = 2 := by decide
  have s2 : (3 : ZMod 8) - 2 = 1 := by decide
  have s3 : (3 : ZMod 8) - 3 = 0 := by decide
  have s4 : (3 : ZMod 8) - 4 = 7 := by decide
  have s5 : (3 : ZMod 8) - 5 = 6 := by decide
  have s6 : (3 : ZMod 8) - 6 = 5 := by decide
  have s7 : (3 : ZMod 8) - 7 = 4 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6, s7, mul_comm (g 2) (g 1), mul_comm (g 3) (g 0),
    mul_comm (g 6) (g 5), mul_comm (g 7) (g 4)]
  have h0 := add_self_eq_zero K (g 0 * g 3)
  have h1 := add_self_eq_zero K (g 1 * g 2)
  have h4 := add_self_eq_zero K (g 4 * g 7)
  have h5 := add_self_eq_zero K (g 5 * g 6)
  calc
    g 0 * g 3 + g 1 * g 2 + g 1 * g 2 + g 0 * g 3 + g 4 * g 7 + g 5 * g 6 + g 5 * g 6 +
        g 4 * g 7
        = (g 0 * g 3 + g 0 * g 3) + (g 1 * g 2 + g 1 * g 2) + (g 4 * g 7 + g 4 * g 7) +
          (g 5 * g 6 + g 5 * g 6) := by abel
    _ = 0 := by rw [h0, h1, h4, h5, add_zero, add_zero, add_zero]

lemma conv8_sq_4 (g : ZMod 8 → K) : conv8 K g g 4 = (g 2 + g 6) * (g 2 + g 6) := by
  rw [conv8_expand, add_sq_comm_charTwo]
  have s0 : (4 : ZMod 8) - 0 = 4 := by decide
  have s1 : (4 : ZMod 8) - 1 = 3 := by decide
  have s2 : (4 : ZMod 8) - 2 = 2 := by decide
  have s3 : (4 : ZMod 8) - 3 = 1 := by decide
  have s4 : (4 : ZMod 8) - 4 = 0 := by decide
  have s5 : (4 : ZMod 8) - 5 = 7 := by decide
  have s6 : (4 : ZMod 8) - 6 = 6 := by decide
  have s7 : (4 : ZMod 8) - 7 = 5 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6, s7, mul_comm (g 3) (g 1), mul_comm (g 4) (g 0),
    mul_comm (g 7) (g 5)]
  have h0 := add_self_eq_zero K (g 0 * g 4)
  have h1 := add_self_eq_zero K (g 1 * g 3)
  have h5 := add_self_eq_zero K (g 5 * g 7)
  calc
    g 0 * g 4 + g 1 * g 3 + g 2 * g 2 + g 1 * g 3 + g 0 * g 4 + g 5 * g 7 + g 6 * g 6 +
        g 5 * g 7
        = g 2 * g 2 + g 6 * g 6 + (g 0 * g 4 + g 0 * g 4) + (g 1 * g 3 + g 1 * g 3) +
          (g 5 * g 7 + g 5 * g 7) := by abel
    _ = g 2 * g 2 + g 6 * g 6 := by rw [h0, h1, h5, add_zero, add_zero, add_zero]

lemma conv8_sq_5 (g : ZMod 8 → K) : conv8 K g g 5 = 0 := by
  rw [conv8_expand]
  have s0 : (5 : ZMod 8) - 0 = 5 := by decide
  have s1 : (5 : ZMod 8) - 1 = 4 := by decide
  have s2 : (5 : ZMod 8) - 2 = 3 := by decide
  have s3 : (5 : ZMod 8) - 3 = 2 := by decide
  have s4 : (5 : ZMod 8) - 4 = 1 := by decide
  have s5 : (5 : ZMod 8) - 5 = 0 := by decide
  have s6 : (5 : ZMod 8) - 6 = 7 := by decide
  have s7 : (5 : ZMod 8) - 7 = 6 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6, s7, mul_comm (g 3) (g 2), mul_comm (g 4) (g 1),
    mul_comm (g 5) (g 0), mul_comm (g 7) (g 6)]
  have h0 := add_self_eq_zero K (g 0 * g 5)
  have h1 := add_self_eq_zero K (g 1 * g 4)
  have h2 := add_self_eq_zero K (g 2 * g 3)
  have h6 := add_self_eq_zero K (g 6 * g 7)
  calc
    g 0 * g 5 + g 1 * g 4 + g 2 * g 3 + g 2 * g 3 + g 1 * g 4 + g 0 * g 5 + g 6 * g 7 +
        g 6 * g 7
        = (g 0 * g 5 + g 0 * g 5) + (g 1 * g 4 + g 1 * g 4) + (g 2 * g 3 + g 2 * g 3) +
          (g 6 * g 7 + g 6 * g 7) := by abel
    _ = 0 := by rw [h0, h1, h2, h6, add_zero, add_zero, add_zero]

lemma conv8_sq_6 (g : ZMod 8 → K) : conv8 K g g 6 = (g 3 + g 7) * (g 3 + g 7) := by
  rw [conv8_expand, add_sq_comm_charTwo]
  have s0 : (6 : ZMod 8) - 0 = 6 := by decide
  have s1 : (6 : ZMod 8) - 1 = 5 := by decide
  have s2 : (6 : ZMod 8) - 2 = 4 := by decide
  have s3 : (6 : ZMod 8) - 3 = 3 := by decide
  have s4 : (6 : ZMod 8) - 4 = 2 := by decide
  have s5 : (6 : ZMod 8) - 5 = 1 := by decide
  have s6 : (6 : ZMod 8) - 6 = 0 := by decide
  have s7 : (6 : ZMod 8) - 7 = 7 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6, s7, mul_comm (g 4) (g 2), mul_comm (g 5) (g 1),
    mul_comm (g 6) (g 0)]
  have h0 := add_self_eq_zero K (g 0 * g 6)
  have h1 := add_self_eq_zero K (g 1 * g 5)
  have h2 := add_self_eq_zero K (g 2 * g 4)
  calc
    g 0 * g 6 + g 1 * g 5 + g 2 * g 4 + g 3 * g 3 + g 2 * g 4 + g 1 * g 5 + g 0 * g 6 +
        g 7 * g 7
        = g 3 * g 3 + g 7 * g 7 + (g 0 * g 6 + g 0 * g 6) + (g 1 * g 5 + g 1 * g 5) +
          (g 2 * g 4 + g 2 * g 4) := by abel
    _ = g 3 * g 3 + g 7 * g 7 := by rw [h0, h1, h2, add_zero, add_zero, add_zero]

lemma conv8_sq_7 (g : ZMod 8 → K) : conv8 K g g 7 = 0 := by
  rw [conv8_expand]
  have s0 : (7 : ZMod 8) - 0 = 7 := by decide
  have s1 : (7 : ZMod 8) - 1 = 6 := by decide
  have s2 : (7 : ZMod 8) - 2 = 5 := by decide
  have s3 : (7 : ZMod 8) - 3 = 4 := by decide
  have s4 : (7 : ZMod 8) - 4 = 3 := by decide
  have s5 : (7 : ZMod 8) - 5 = 2 := by decide
  have s6 : (7 : ZMod 8) - 6 = 1 := by decide
  have s7 : (7 : ZMod 8) - 7 = 0 := by decide
  rw [s0, s1, s2, s3, s4, s5, s6, s7, mul_comm (g 4) (g 3), mul_comm (g 5) (g 2),
    mul_comm (g 6) (g 1), mul_comm (g 7) (g 0)]
  have h0 := add_self_eq_zero K (g 0 * g 7)
  have h1 := add_self_eq_zero K (g 1 * g 6)
  have h2 := add_self_eq_zero K (g 2 * g 5)
  have h3 := add_self_eq_zero K (g 3 * g 4)
  calc
    g 0 * g 7 + g 1 * g 6 + g 2 * g 5 + g 3 * g 4 + g 3 * g 4 + g 2 * g 5 + g 1 * g 6 +
        g 0 * g 7
        = (g 0 * g 7 + g 0 * g 7) + (g 1 * g 6 + g 1 * g 6) + (g 2 * g 5 + g 2 * g 5) +
          (g 3 * g 4 + g 3 * g 4) := by abel
    _ = 0 := by rw [h0, h1, h2, h3, add_zero, add_zero, add_zero]

lemma conv8_pow8_zero (f : ZMod 8 → K) (hsum : ∑ i : ZMod 8, f i = 0) :
    let f2 := conv8 K f f
    let f4 := conv8 K f2 f2
    ∀ k : ZMod 8, conv8 K f4 f4 k = 0 := by
  intro f2 f4 k
  have hsum' : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 = 0 := by
    rw [← sum_zmod8 f]; exact hsum
  have hf2_1 : f2 1 = 0 := conv8_sq_1 K f
  have hf2_3 : f2 3 = 0 := conv8_sq_3 K f
  have hf2_5 : f2 5 = 0 := conv8_sq_5 K f
  have hf2_7 : f2 7 = 0 := conv8_sq_7 K f
  have hf4_1 : f4 1 = 0 := conv8_sq_1 K f2
  have hf4_2 : f4 2 = 0 := by change conv8 K f2 f2 2 = 0; rw [conv8_sq_2, hf2_1, hf2_5, add_zero, mul_zero]
  have hf4_3 : f4 3 = 0 := conv8_sq_3 K f2
  have hf4_5 : f4 5 = 0 := conv8_sq_5 K f2
  have hf4_6 : f4 6 = 0 := by change conv8 K f2 f2 6 = 0; rw [conv8_sq_6, hf2_3, hf2_7, add_zero, mul_zero]
  have hf4_7 : f4 7 = 0 := conv8_sq_7 K f2
  have hfin : ∀ a : ZMod 8, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
    decide
  rcases hfin k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [conv8_sq_0]
    have h40 : f4 0 = (f2 0 + f2 4) * (f2 0 + f2 4) := conv8_sq_0 K f2
    have h44 : f4 4 = (f2 2 + f2 6) * (f2 2 + f2 6) := conv8_sq_4 K f2
    have hsum2 : (f2 0 + f2 4) + (f2 2 + f2 6) = 0 := by
      have h20 : f2 0 = (f 0 + f 4) * (f 0 + f 4) := conv8_sq_0 K f
      have h22 : f2 2 = (f 1 + f 5) * (f 1 + f 5) := conv8_sq_2 K f
      have h24 : f2 4 = (f 2 + f 6) * (f 2 + f 6) := conv8_sq_4 K f
      have h26 : f2 6 = (f 3 + f 7) * (f 3 + f 7) := conv8_sq_6 K f
      rw [h20, h22, h24, h26, ← add_sq_comm_charTwo K (f 0 + f 4) (f 2 + f 6),
        ← add_sq_comm_charTwo K (f 1 + f 5) (f 3 + f 7), ← add_sq_comm_charTwo K]
      have hre : (f 0 + f 4 + (f 2 + f 6)) + (f 1 + f 5 + (f 3 + f 7)) =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by abel
      rw [hre, hsum', mul_zero]
    rw [h40, h44, ← add_sq_comm_charTwo K, hsum2, mul_zero, mul_zero]
  · exact conv8_sq_1 K f4
  · rw [conv8_sq_2, hf4_1, hf4_5, add_zero, mul_zero]
  · exact conv8_sq_3 K f4
  · rw [conv8_sq_4, hf4_2, hf4_6, add_zero, mul_zero]
  · exact conv8_sq_5 K f4
  · rw [conv8_sq_6, hf4_3, hf4_7, add_zero, mul_zero]
  · exact conv8_sq_7 K f4

/-- Weight function for the 6-bit monomial filtration (giving `x3` weight 2, max weight 7). -/
def filtWt (b1 b2 b3 b4 b5 b6 : Bool) : ℕ :=
  b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + 2 * b6.toNat

lemma filtWt_le_seven (b1 b2 b3 b4 b5 b6 : Bool) : filtWt b1 b2 b3 b4 b5 b6 ≤ 7 := by
  have hb : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
  have h1 := hb b1; have h2 := hb b2; have h3 := hb b3
  have h4 := hb b4; have h5 := hb b5; have h6 := hb b6
  dsimp only [filtWt]; omega

/-- Ordered 6-bit monomial `(if b1 then a1 else 1) * ... * (if b6 then a6 else 1)`. -/
def filtMon {H : Type*} [Monoid H] (a1 a2 a3 a4 a5 a6 : H)
    (b1 b2 b3 b4 b5 b6 : Bool) : H :=
  (if b1 then a1 else 1) * (if b2 then a2 else 1) * (if b3 then a3 else 1) *
  (if b4 then a4 else 1) * (if b5 then a5 else 1) * (if b6 then a6 else 1)

/-- Weight-`n` filtration submodule spanned by `filtMon` of weight `≥ n`. -/
def filtSub {H : Type*} [Ring H] [Algebra K H] (a1 a2 a3 a4 a5 a6 : H) (n : ℕ) :
    Submodule K H :=
  Submodule.span K { x : H | ∃ b1 b2 b3 b4 b5 b6,
    filtWt b1 b2 b3 b4 b5 b6 ≥ n ∧ x = filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 }

omit [CharP K 2] in
lemma filtMon_mem {H : Type*} [Ring H] [Algebra K H] (a1 a2 a3 a4 a5 a6 : H)
    (n : ℕ) (b1 b2 b3 b4 b5 b6 : Bool) (hw : filtWt b1 b2 b3 b4 b5 b6 ≥ n) :
    filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 ∈ filtSub K a1 a2 a3 a4 a5 a6 n :=
  Submodule.subset_span ⟨b1, b2, b3, b4, b5, b6, hw, rfl⟩

omit [CharP K 2] in
lemma filtSub_anti {H : Type*} [Ring H] [Algebra K H] (a1 a2 a3 a4 a5 a6 : H)
    {m n : ℕ} (hmn : m ≤ n) :
    filtSub K a1 a2 a3 a4 a5 a6 n ≤ filtSub K a1 a2 a3 a4 a5 a6 m :=
  Submodule.span_mono fun _ ⟨b1, b2, b3, b4, b5, b6, hw, hx⟩ =>
    ⟨b1, b2, b3, b4, b5, b6, le_trans hmn hw, hx⟩

omit [CharP K 2] in
lemma filtSub_eight_bot {H : Type*} [Ring H] [Algebra K H] (a1 a2 a3 a4 a5 a6 : H) :
    filtSub K a1 a2 a3 a4 a5 a6 8 = ⊥ := by
  unfold filtSub
  rw [eq_bot_iff, Submodule.span_le]
  rintro _ ⟨b1, b2, b3, b4, b5, b6, hw, rfl⟩
  have h7 := filtWt_le_seven b1 b2 b3 b4 b5 b6
  omega

omit [CharP K 2] in
lemma filtSub_mul_right_of_mon {H : Type*} [Ring H] [Algebra K H]
    (a1 a2 a3 a4 a5 a6 g : H)
    (hg : ∀ n b1 b2 b3 b4 b5 b6, filtWt b1 b2 b3 b4 b5 b6 ≥ n →
      filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 * g ∈ filtSub K a1 a2 a3 a4 a5 a6 (n + 1)) :
    ∀ n h, h ∈ filtSub K a1 a2 a3 a4 a5 a6 n → h * g ∈ filtSub K a1 a2 a3 a4 a5 a6 (n + 1) := by
  intro n h hh
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨b1, b2, b3, b4, b5, b6, hw, rfl⟩; exact hg n b1 b2 b3 b4 b5 b6 hw
  · rw [zero_mul]; exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
  · intro x y _ _ ihx ihy; rw [add_mul]; exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).add_mem ihx ihy
  · intro c x _ ihx; rw [smul_mul_assoc]; exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).smul_mem c ihx

omit [CharP K 2] in
lemma filtMon_mul_a6 {H : Type*} [Ring H] [Algebra K H]
    (a1 a2 a3 a4 a5 a6 : H) (ha6_sq : a6 * a6 = 0)
    (n : ℕ) (b1 b2 b3 b4 b5 b6 : Bool) (hw : filtWt b1 b2 b3 b4 b5 b6 ≥ n) :
    filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 * a6 ∈ filtSub K a1 a2 a3 a4 a5 a6 (n + 1) := by
  unfold filtMon
  cases b6
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 b3 b4 b5 true
      (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
  · simp only [↓reduceIte, mul_assoc, ha6_sq, mul_zero]
    exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem

omit [CharP K 2] in
lemma filtMon_mul_a5 {H : Type*} [Ring H] [Algebra K H]
    (a1 a2 a3 a4 a5 a6 : H) (ha5_sq : a5 * a5 = 0) (ha5_a6 : a5 * a6 = a6 * a5)
    (n : ℕ) (b1 b2 b3 b4 b5 b6 : Bool) (hw : filtWt b1 b2 b3 b4 b5 b6 ≥ n) :
    filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 * a5 ∈ filtSub K a1 a2 a3 a4 a5 a6 (n + 1) := by
  have hc6 : (if b6 then a6 else 1) * a5 = a5 * (if b6 then a6 else 1) := by
    cases b6 <;> simp [ha5_a6]
  unfold filtMon
  rw [mul_assoc _ (if b6 then a6 else 1) a5, hc6, ← mul_assoc,
    mul_assoc _ (if b5 then a5 else 1) a5]
  cases b5
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 b3 b4 true b6
      (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
  · simp only [↓reduceIte, ha5_sq, mul_zero, zero_mul]
    exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem

omit [CharP K 2] in
lemma filtMon_mul_a4 {H : Type*} [Ring H] [Algebra K H]
    (a1 a2 a3 a4 a5 a6 : H)
    (ha4_sq : a4 * a4 = 0) (ha6_sq : a6 * a6 = 0)
    (ha4_a6 : a4 * a6 = a6 * a4) (ha5_a4 : a5 * a4 = a4 * a5 + a4 * a6)
    (n : ℕ) (b1 b2 b3 b4 b5 b6 : Bool) (hw : filtWt b1 b2 b3 b4 b5 b6 ≥ n) :
    filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 * a4 ∈ filtSub K a1 a2 a3 a4 a5 a6 (n + 1) := by
  have hc6 : (if b6 then a6 else 1) * a4 = a4 * (if b6 then a6 else 1) := by
    cases b6 <;> simp [ha4_a6]
  unfold filtMon
  rw [mul_assoc _ (if b6 then a6 else 1) a4, hc6, ← mul_assoc,
    mul_assoc _ (if b5 then a5 else 1) a4]
  cases b5
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [mul_assoc _ (if b4 then a4 else 1) a4]
    cases b4
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      have hstep : (if b1 then a1 else 1) * (if b2 then a2 else 1) * (if b3 then a3 else 1) *
          a4 * (if b6 then a6 else 1) = filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 true false b6 := by
        simp [filtMon]
      rw [hstep]
      exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 b3 true false b6
        (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
    · simp only [↓reduceIte, ha4_sq, mul_zero, zero_mul]
      exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
  · simp only [↓reduceIte, ha5_a4, mul_add, add_mul]
    apply (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).add_mem
    · rw [← mul_assoc _ a4 a5, mul_assoc _ (if b4 then a4 else 1) a4]
      cases b4
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 b3 true true b6
          (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
      · simp only [↓reduceIte, ha4_sq, mul_zero, zero_mul]
        exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
    · rw [← mul_assoc _ a4 a6, mul_assoc _ (if b4 then a4 else 1) a4]
      cases b4
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [mul_assoc _ a6 (if b6 then a6 else 1)]
        cases b6
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          have hstep : (if b1 then a1 else 1) * (if b2 then a2 else 1) * (if b3 then a3 else 1) *
              a4 * a6 = filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 true false true := by
            simp [filtMon]
          rw [hstep]
          exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 b3 true false true
            (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
        · simp only [↓reduceIte, ha6_sq, mul_zero]
          exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
      · simp only [↓reduceIte, ha4_sq, mul_zero, zero_mul]
        exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem

omit [CharP K 2] in
lemma filtMon_mul_a3 {H : Type*} [Ring H] [Algebra K H]
    (a1 a2 a3 a4 a5 a6 : H)
    (ha3_sq : a3 * a3 = 0) (ha6_sq : a6 * a6 = 0)
    (ha6_a3 : a6 * a3 = a3 * a6) (ha5_a3 : a5 * a3 = a3 * a5)
    (ha5_a6 : a5 * a6 = a6 * a5) (ha4_a3 : a4 * a3 = a3 * a4 + a6)
    (n : ℕ) (b1 b2 b3 b4 b5 b6 : Bool) (hw : filtWt b1 b2 b3 b4 b5 b6 ≥ n) :
    filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 * a3 ∈ filtSub K a1 a2 a3 a4 a5 a6 (n + 1) := by
  have hc6 : (if b6 then a6 else 1) * a3 = a3 * (if b6 then a6 else 1) := by
    cases b6 <;> simp [ha6_a3]
  have hc5 : (if b5 then a5 else 1) * a3 = a3 * (if b5 then a5 else 1) := by
    cases b5 <;> simp [ha5_a3]
  unfold filtMon
  rw [mul_assoc _ (if b6 then a6 else 1) a3, hc6, ← mul_assoc,
    mul_assoc _ (if b5 then a5 else 1) a3, hc5, ← mul_assoc,
    mul_assoc _ (if b4 then a4 else 1) a3]
  cases b4
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [mul_assoc _ (if b3 then a3 else 1) a3]
    cases b3
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      have hstep : (if b1 then a1 else 1) * (if b2 then a2 else 1) * a3 *
          (if b5 then a5 else 1) * (if b6 then a6 else 1) =
          filtMon a1 a2 a3 a4 a5 a6 b1 b2 true false b5 b6 := by
        simp [filtMon]
      rw [hstep]
      exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 true false b5 b6
        (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
    · simp only [↓reduceIte, ha3_sq, mul_zero, zero_mul]
      exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
  · simp only [↓reduceIte, ha4_a3, mul_add, add_mul]
    apply (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).add_mem
    · rw [← mul_assoc _ a3 a4, mul_assoc _ (if b3 then a3 else 1) a3]
      cases b3
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 true true b5 b6
          (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
      · simp only [↓reduceIte, ha3_sq, mul_zero, zero_mul]
        exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
    · have h56 : a6 * (if b5 then a5 else 1) = (if b5 then a5 else 1) * a6 := by
        cases b5 <;> simp [ha5_a6]
      rw [mul_assoc _ a6 (if b5 then a5 else 1), h56, ← mul_assoc,
        mul_assoc _ a6 (if b6 then a6 else 1)]
      cases b6
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        have hstep : (if b1 then a1 else 1) * (if b2 then a2 else 1) * (if b3 then a3 else 1) *
            (if b5 then a5 else 1) * a6 = filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 false b5 true := by
          simp [filtMon]
        rw [hstep]
        exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 b3 false b5 true
          (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
      · simp only [↓reduceIte, ha6_sq, mul_zero]
        exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem

omit [CharP K 2] in
lemma filtMon_mul_a2 {H : Type*} [Ring H] [Algebra K H]
    (a1 a2 a3 a4 a5 a6 : H)
    (ha2_sq : a2 * a2 = 0) (ha6_sq : a6 * a6 = 0)
    (ha6_a2 : a6 * a2 = a2 * a6) (ha4_a2 : a4 * a2 = a2 * a4) (ha3_a2 : a3 * a2 = a2 * a3)
    (ha5_a2 : a5 * a2 = a2 * a5 + a6 + a2 * a6)
    (n : ℕ) (b1 b2 b3 b4 b5 b6 : Bool) (hw : filtWt b1 b2 b3 b4 b5 b6 ≥ n) :
    filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 * a2 ∈ filtSub K a1 a2 a3 a4 a5 a6 (n + 1) := by
  have hc6 : (if b6 then a6 else 1) * a2 = a2 * (if b6 then a6 else 1) := by
    cases b6 <;> simp [ha6_a2]
  have hc4 : (if b4 then a4 else 1) * a2 = a2 * (if b4 then a4 else 1) := by
    cases b4 <;> simp [ha4_a2]
  have hc3 : (if b3 then a3 else 1) * a2 = a2 * (if b3 then a3 else 1) := by
    cases b3 <;> simp [ha3_a2]
  have hmain : (if b1 then a1 else 1) * (if b2 then a2 else 1) * (if b3 then a3 else 1) *
      (if b4 then a4 else 1) * a2 * (if b5 then a5 else 1) * (if b6 then a6 else 1) ∈
      filtSub K a1 a2 a3 a4 a5 a6 (n + 1) := by
    rw [mul_assoc _ (if b4 then a4 else 1) a2, hc4, ← mul_assoc,
      mul_assoc _ (if b3 then a3 else 1) a2, hc3, ← mul_assoc,
      mul_assoc _ (if b2 then a2 else 1) a2]
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 true b3 b4 b5 b6
        (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
    · simp only [↓reduceIte, ha2_sq, mul_zero, zero_mul]
      exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
  unfold filtMon
  rw [mul_assoc _ (if b6 then a6 else 1) a2, hc6, ← mul_assoc,
    mul_assoc _ (if b5 then a5 else 1) a2]
  cases b5
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hmain
    exact hmain
  · simp only [↓reduceIte, ha5_a2, mul_add, add_mul]
    apply (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).add_mem
    · apply (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).add_mem
      · rw [← mul_assoc _ a2 a5]
        simp only [↓reduceIte] at hmain
        exact hmain
      · rw [mul_assoc _ a6 (if b6 then a6 else 1)]
        cases b6
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          have hstep : (if b1 then a1 else 1) * (if b2 then a2 else 1) * (if b3 then a3 else 1) *
              (if b4 then a4 else 1) * a6 = filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 false true := by
            simp [filtMon]
          rw [hstep]
          exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 b3 b4 false true
            (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
        · simp only [↓reduceIte, ha6_sq, mul_zero]
          exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
    · rw [← mul_assoc _ a2 a6, mul_assoc _ (if b4 then a4 else 1) a2, hc4, ← mul_assoc,
        mul_assoc _ (if b3 then a3 else 1) a2, hc3, ← mul_assoc,
        mul_assoc _ (if b2 then a2 else 1) a2]
      cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [mul_assoc _ a6 (if b6 then a6 else 1)]
        cases b6
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          have hstep : (if b1 then a1 else 1) * a2 * (if b3 then a3 else 1) *
              (if b4 then a4 else 1) * a6 = filtMon a1 a2 a3 a4 a5 a6 b1 true b3 b4 false true := by
            simp [filtMon]
          rw [hstep]
          exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 true b3 b4 false true
            (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
        · simp only [↓reduceIte, ha6_sq, mul_zero]
          exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
      · simp only [↓reduceIte, ha2_sq, mul_zero, zero_mul]
        exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem

omit [CharP K 2] in
lemma filtMon_mul_a1 {H : Type*} [Ring H] [Algebra K H]
    (a1 a2 a3 a4 a5 a6 : H)
    (ha1_sq : a1 * a1 = 0) (ha6_sq : a6 * a6 = 0)
    (ha6_a1 : a6 * a1 = a1 * a6) (ha4_a1 : a4 * a1 = a1 * a4)
    (ha3_a1 : a3 * a1 = a1 * a3) (ha2_a1 : a2 * a1 = a1 * a2)
    (ha5_a1 : a5 * a1 = a1 * a5 + a6 + a1 * a6)
    (n : ℕ) (b1 b2 b3 b4 b5 b6 : Bool) (hw : filtWt b1 b2 b3 b4 b5 b6 ≥ n) :
    filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 * a1 ∈ filtSub K a1 a2 a3 a4 a5 a6 (n + 1) := by
  have hc6 : (if b6 then a6 else 1) * a1 = a1 * (if b6 then a6 else 1) := by
    cases b6 <;> simp [ha6_a1]
  have hc4 : (if b4 then a4 else 1) * a1 = a1 * (if b4 then a4 else 1) := by
    cases b4 <;> simp [ha4_a1]
  have hc3 : (if b3 then a3 else 1) * a1 = a1 * (if b3 then a3 else 1) := by
    cases b3 <;> simp [ha3_a1]
  have hc2 : (if b2 then a2 else 1) * a1 = a1 * (if b2 then a2 else 1) := by
    cases b2 <;> simp [ha2_a1]
  have hmain : (if b1 then a1 else 1) * (if b2 then a2 else 1) * (if b3 then a3 else 1) *
      (if b4 then a4 else 1) * a1 * (if b5 then a5 else 1) * (if b6 then a6 else 1) ∈
      filtSub K a1 a2 a3 a4 a5 a6 (n + 1) := by
    rw [mul_assoc _ (if b4 then a4 else 1) a1, hc4, ← mul_assoc,
      mul_assoc _ (if b3 then a3 else 1) a1, hc3, ← mul_assoc,
      mul_assoc _ (if b2 then a2 else 1) a1, hc2, ← mul_assoc]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) true b2 b3 b4 b5 b6
        (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
    · simp only [↓reduceIte, ha1_sq, zero_mul]
      exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
  unfold filtMon
  rw [mul_assoc _ (if b6 then a6 else 1) a1, hc6, ← mul_assoc,
    mul_assoc _ (if b5 then a5 else 1) a1]
  cases b5
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hmain
    exact hmain
  · simp only [↓reduceIte, ha5_a1, mul_add, add_mul]
    apply (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).add_mem
    · apply (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).add_mem
      · rw [← mul_assoc _ a1 a5]
        simp only [↓reduceIte] at hmain
        exact hmain
      · rw [mul_assoc _ a6 (if b6 then a6 else 1)]
        cases b6
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          have hstep : (if b1 then a1 else 1) * (if b2 then a2 else 1) * (if b3 then a3 else 1) *
              (if b4 then a4 else 1) * a6 = filtMon a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 false true := by
            simp [filtMon]
          rw [hstep]
          exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) b1 b2 b3 b4 false true
            (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
        · simp only [↓reduceIte, ha6_sq, mul_zero]
          exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
    · rw [← mul_assoc _ a1 a6, mul_assoc _ (if b4 then a4 else 1) a1, hc4, ← mul_assoc,
        mul_assoc _ (if b3 then a3 else 1) a1, hc3, ← mul_assoc,
        mul_assoc _ (if b2 then a2 else 1) a1, hc2, ← mul_assoc]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [mul_assoc _ a6 (if b6 then a6 else 1)]
        cases b6
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          have hstep : a1 * (if b2 then a2 else 1) * (if b3 then a3 else 1) *
              (if b4 then a4 else 1) * a6 = filtMon a1 a2 a3 a4 a5 a6 true b2 b3 b4 false true := by
            simp [filtMon]
          rw [hstep]
          exact filtMon_mem K a1 a2 a3 a4 a5 a6 (n + 1) true b2 b3 b4 false true
            (by simp only [filtWt, Bool.toNat_true, Bool.toNat_false] at hw ⊢; omega)
        · simp only [↓reduceIte, ha6_sq, mul_zero]
          exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem
      · simp only [↓reduceIte, ha1_sq, zero_mul]
        exact (filtSub K a1 a2 a3 a4 a5 a6 (n + 1)).zero_mem

/-- Generic filtration on an abstract `H` with the relations of `BaseH K`, proving `(ker ε)^8 = 0`
in the strong form needed for smash-product nilpotency. -/
lemma generic_ker_counit_filtration8 {H : Type*} [Ring H] [Algebra K H]
    (g1' g2' x1' x3' x2' y' : H)
    (hgen : ∀ S : Subalgebra K H,
      g1' ∈ S → g2' ∈ S → x1' ∈ S → x3' ∈ S → x2' ∈ S → y' ∈ S → S = ⊤)
    (ε : H →ₐ[K] K)
    (hε_g1 : ε g1' = 1) (hε_g2 : ε g2' = 1)
    (hε_x1 : ε x1' = 0) (hε_x3 : ε x3' = 0) (hε_x2 : ε x2' = 0) (hε_y : ε y' = 0)
    (hg1_sq : g1' * g1' = 1) (hg2_sq : g2' * g2' = 1)
    (hx1_sq : x1' * x1' = 0) (hx3_sq : x3' * x3' = 0)
    (hx2_sq : x2' * x2' = 0) (hy_sq : y' * y' = 0)
    (hg2_g1 : g2' * g1' = g1' * g2')
    (hx1_g1 : x1' * g1' = g1' * x1') (hx1_g2 : x1' * g2' = g2' * x1')
    (hx3_g1 : x3' * g1' = g1' * x3') (hx3_g2 : x3' * g2' = g2' * x3')
    (hx3_x1 : x3' * x1' = x1' * x3')
    (hx2_g1 : x2' * g1' = g1' * x2') (hx2_g2 : x2' * g2' = g2' * x2')
    (hx2_x3 : x2' * x3' = x3' * x2') (hx2_x1 : x2' * x1' = x1' * x2' + x3')
    (hy_g1 : y' * g1' = g1' * y' + g1' * x3')
    (hy_g2 : y' * g2' = g2' * y' + g2' * x3')
    (hy_x1 : y' * x1' = x1' * y') (hy_x3 : y' * x3' = x3' * y')
    (hy_x2 : y' * x2' = x2' * y' + x2' * x3') :
    ∃ F : ℕ → Submodule K H,
      (1 : H) ∈ F 0 ∧
      F 8 = ⊥ ∧
      (∀ n h a, h ∈ F n → ε a = 0 → h * a ∈ F (n + 1)) := by
  let a1 : H := 1 + g1'
  let a2 : H := 1 + g2'
  have ha1_sq : a1 * a1 = 0 := by
    simp only [a1, add_mul, mul_add, one_mul, mul_one, hg1_sq]
    have h1 := add_self_eq_zero K (1 : H)
    have h2 := add_self_eq_zero K g1'
    calc
      1 + g1' + (g1' + 1) = (1 + 1) + (g1' + g1') := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  have ha2_sq : a2 * a2 = 0 := by
    simp only [a2, add_mul, mul_add, one_mul, mul_one, hg2_sq]
    have h1 := add_self_eq_zero K (1 : H)
    have h2 := add_self_eq_zero K g2'
    calc
      1 + g2' + (g2' + 1) = (1 + 1) + (g2' + g2') := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  have ha2_a1 : a2 * a1 = a1 * a2 := by
    simp only [a1, a2, add_mul, mul_add, one_mul, mul_one, hg2_g1]; abel
  have hx1_a1 : x1' * a1 = a1 * x1' := by simp only [a1, mul_add, add_mul, mul_one, one_mul, hx1_g1]
  have hx1_a2 : x1' * a2 = a2 * x1' := by simp only [a2, mul_add, add_mul, mul_one, one_mul, hx1_g2]
  have hx2_a1 : x2' * a1 = a1 * x2' := by simp only [a1, mul_add, add_mul, mul_one, one_mul, hx2_g1]
  have hx2_a2 : x2' * a2 = a2 * x2' := by simp only [a2, mul_add, add_mul, mul_one, one_mul, hx2_g2]
  have hx3_a1 : x3' * a1 = a1 * x3' := by simp only [a1, mul_add, add_mul, mul_one, one_mul, hx3_g1]
  have hx3_a2 : x3' * a2 = a2 * x3' := by simp only [a2, mul_add, add_mul, mul_one, one_mul, hx3_g2]
  have hy_a1 : y' * a1 = a1 * y' + x3' + a1 * x3' := by
    have h1 : g1' = 1 + a1 := by
      simp only [a1]; rw [← add_assoc, add_self_eq_zero K (1 : H), zero_add]
    calc
      y' * a1 = y' + (g1' * y' + g1' * x3') := by simp only [a1, mul_add, mul_one, hy_g1]
      _ = (y' + g1' * y') + (1 + a1) * x3' := by rw [← add_assoc, ← h1]
      _ = a1 * y' + x3' + a1 * x3' := by simp only [a1, add_mul, one_mul, add_assoc]
  have hy_a2 : y' * a2 = a2 * y' + x3' + a2 * x3' := by
    have h2 : g2' = 1 + a2 := by
      simp only [a2]; rw [← add_assoc, add_self_eq_zero K (1 : H), zero_add]
    calc
      y' * a2 = y' + (g2' * y' + g2' * x3') := by simp only [a2, mul_add, mul_one, hy_g2]
      _ = (y' + g2' * y') + (1 + a2) * x3' := by rw [← add_assoc, ← h2]
      _ = a2 * y' + x3' + a2 * x3' := by simp only [a2, add_mul, one_mul, add_assoc]
  let F := filtSub K a1 a2 x1' x2' y' x3'
  have hF_a1 := filtSub_mul_right_of_mon K a1 a2 x1' x2' y' x3' a1
    (filtMon_mul_a1 K a1 a2 x1' x2' y' x3' ha1_sq hx3_sq hx3_a1 hx2_a1 hx1_a1 ha2_a1 hy_a1)
  have hF_a2 := filtSub_mul_right_of_mon K a1 a2 x1' x2' y' x3' a2
    (filtMon_mul_a2 K a1 a2 x1' x2' y' x3' ha2_sq hx3_sq hx3_a2 hx2_a2 hx1_a2 hy_a2)
  have hF_a3 := filtSub_mul_right_of_mon K a1 a2 x1' x2' y' x3' x1'
    (filtMon_mul_a3 K a1 a2 x1' x2' y' x3' hx1_sq hx3_sq hx3_x1 hy_x1 hy_x3 hx2_x1)
  have hF_a4 := filtSub_mul_right_of_mon K a1 a2 x1' x2' y' x3' x2'
    (filtMon_mul_a4 K a1 a2 x1' x2' y' x3' hx2_sq hx3_sq hx2_x3 hy_x2)
  have hF_a5 := filtSub_mul_right_of_mon K a1 a2 x1' x2' y' x3' y'
    (filtMon_mul_a5 K a1 a2 x1' x2' y' x3' hy_sq hy_x3)
  have hF_a6 := filtSub_mul_right_of_mon K a1 a2 x1' x2' y' x3' x3'
    (filtMon_mul_a6 K a1 a2 x1' x2' y' x3' hx3_sq)
  have h1_F0 : (1 : H) ∈ F 0 := by
    have h1eq : (1 : H) = filtMon a1 a2 x1' x2' y' x3' false false false false false false := by
      simp [filtMon]
    rw [h1eq]; exact filtMon_mem K a1 a2 x1' x2' y' x3' 0 false false false false false false (by decide)
  have hF0_top : ∀ z : H, z ∈ F 0 := by
    let S : Subalgebra K H :=
      { carrier := { z : H | ∀ h ∈ F 0, h * z ∈ F 0 }
        mul_mem' := fun ha hb h hh => by rw [← mul_assoc]; exact hb _ (ha h hh)
        one_mem' := fun h hh => by simpa using hh
        add_mem' := fun ha hb h hh => by rw [mul_add]; exact (F 0).add_mem (ha h hh) (hb h hh)
        zero_mem' := fun h _ => by rw [mul_zero]; exact (F 0).zero_mem
        algebraMap_mem' := fun c h hh => by
          rw [← Algebra.commutes, ← Algebra.smul_def]; exact (F 0).smul_mem c hh }
    have hS_top : S = ⊤ := by
      apply hgen
      · intro h hh
        have hg1eq : g1' = 1 + a1 := by
          simp only [a1]; rw [← add_assoc, add_self_eq_zero K (1 : H), zero_add]
        rw [hg1eq, mul_add, mul_one]
        exact (F 0).add_mem hh (filtSub_anti K _ _ _ _ _ _ (Nat.zero_le 1) (hF_a1 0 h hh))
      · intro h hh
        have hg2eq : g2' = 1 + a2 := by
          simp only [a2]; rw [← add_assoc, add_self_eq_zero K (1 : H), zero_add]
        rw [hg2eq, mul_add, mul_one]
        exact (F 0).add_mem hh (filtSub_anti K _ _ _ _ _ _ (Nat.zero_le 1) (hF_a2 0 h hh))
      · intro h hh; exact filtSub_anti K _ _ _ _ _ _ (Nat.zero_le 1) (hF_a3 0 h hh)
      · intro h hh; exact filtSub_anti K _ _ _ _ _ _ (Nat.zero_le 1) (hF_a6 0 h hh)
      · intro h hh; exact filtSub_anti K _ _ _ _ _ _ (Nat.zero_le 1) (hF_a4 0 h hh)
      · intro h hh; exact filtSub_anti K _ _ _ _ _ _ (Nat.zero_le 1) (hF_a5 0 h hh)
    intro z
    have hzS : z ∈ S := hS_top ▸ show z ∈ (⊤ : Subalgebra K H) from trivial
    simpa [one_mul] using hzS 1 h1_F0
  have hker_F1 : ∀ a : H, ε a = 0 → a ∈ F 1 := by
    have hε_a1 : ε a1 = 0 := by simp [a1, hε_g1, add_self_eq_zero K]
    have hε_a2 : ε a2 = 0 := by simp [a2, hε_g2, add_self_eq_zero K]
    have hsub : ∀ z ∈ F 0, z - algebraMap K H (ε z) ∈ F 1 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨b1, b2, b3, b4, b5, b6, _, rfl⟩
        by_cases h0 : b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false
        · rcases h0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          have h1eq : filtMon a1 a2 x1' x2' y' x3' false false false false false false = 1 := by
            simp [filtMon]
          rw [h1eq, map_one, map_one, sub_self]; exact (F 1).zero_mem
        · have hdisj : b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true ∨ b6 = true := by
            by_contra h
            push Not at h
            exact h0 ⟨Bool.eq_false_iff.mpr h.1, Bool.eq_false_iff.mpr h.2.1,
              Bool.eq_false_iff.mpr h.2.2.1, Bool.eq_false_iff.mpr h.2.2.2.1,
              Bool.eq_false_iff.mpr h.2.2.2.2.1, Bool.eq_false_iff.mpr h.2.2.2.2.2⟩
          have hw1 : filtWt b1 b2 b3 b4 b5 b6 ≥ 1 := by
            rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl <;>
              (simp only [filtWt, Bool.toNat_true]; omega)
          have hε0 : ε (filtMon a1 a2 x1' x2' y' x3' b1 b2 b3 b4 b5 b6) = 0 := by
            simp only [filtMon, map_mul]
            rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hε_a1, hε_a2, hε_x1, hε_x2, hε_y, hε_x3]
          rw [hε0, map_zero, sub_zero]
          exact filtMon_mem K a1 a2 x1' x2' y' x3' 1 b1 b2 b3 b4 b5 b6 hw1
      · simp [(F 1).zero_mem]
      · intro x y _ _ ihx ihy
        have heq : (x + y) - algebraMap K H (ε (x + y)) =
            (x - algebraMap K H (ε x)) + (y - algebraMap K H (ε y)) := by
          rw [map_add, map_add]; abel
        rw [heq]; exact (F 1).add_mem ihx ihy
      · intro c x _ ihx
        have heq : (c • x) - algebraMap K H (ε (c • x)) = c • (x - algebraMap K H (ε x)) := by
          rw [map_smul, smul_eq_mul, map_mul, ← Algebra.smul_def, smul_sub]
        rw [heq]; exact (F 1).smul_mem c ihx
    intro a ha
    have h1 := hsub a (hF0_top a)
    simpa [ha] using h1
  have hF_mul_F1 : ∀ n h a, h ∈ F n → a ∈ F 1 → h * a ∈ F (n + 1) := by
    intro n h a hh ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨b1, b2, b3, b4, b5, b6, hw, rfl⟩
      have step : ∀ {k : ℕ} {x : H} (b : Bool) {g : H}
          (hg : ∀ m y, y ∈ F m → y * g ∈ F (m + 1)),
          x ∈ F k → x * (if b then g else 1) ∈ F (k + b.toNat) := by
        intro k x b g hg hx
        cases b
        · simpa using hx
        · simpa using hg k x hx
      have h1 := step b1 hF_a1 hh
      have h2 := step b2 hF_a2 h1
      have h3 := step b3 hF_a3 h2
      have h4 := step b4 hF_a4 h3
      have h5 := step b5 hF_a5 h4
      have h6 := step b6 hF_a6 h5
      have hge : n + 1 ≤ n + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat := by
        dsimp only [filtWt] at hw; omega
      have hassoc : h * filtMon a1 a2 x1' x2' y' x3' b1 b2 b3 b4 b5 b6 =
          h * (if b1 then a1 else 1) * (if b2 then a2 else 1) * (if b3 then x1' else 1) *
            (if b4 then x2' else 1) * (if b5 then y' else 1) * (if b6 then x3' else 1) := by
        simp only [filtMon, mul_assoc]
      rw [hassoc]
      exact filtSub_anti K _ _ _ _ _ _ hge h6
    · rw [mul_zero]; exact (F (n + 1)).zero_mem
    · intro x y _ _ ihx ihy; rw [mul_add]; exact (F (n + 1)).add_mem ihx ihy
    · intro c x _ ihx; rw [mul_smul_comm]; exact (F (n + 1)).smul_mem c ihx
  exact ⟨F, h1_F0, filtSub_eight_bot K a1 a2 x1' x2' y' x3',
    fun n h a hh ha => hF_mul_F1 n h a hh (hker_F1 a ha)⟩

/-- Any `HopfSmash K H (ZMod 8)` in char 2 whose base `H` has a length-8 `ker ε`-filtration is local. -/
lemma generic_smash_zmod8_isLocalRing {H : Type*} [Ring H] [HopfAlgebra K H]
    (β : HopfGroupAction K H (ZMod 8))
    (hfilt : ∃ F : ℕ → Submodule K H,
      (1 : H) ∈ F 0 ∧ F 8 = ⊥ ∧
      (∀ n h a, h ∈ F n → counit (R := K) a = 0 → h * a ∈ F (n + 1))) :
    IsLocalRing (HopfSmash K H (ZMod 8) β.toGroupAlgAction) := by
  rcases hfilt with ⟨F, h1_F0, hF8_bot, hF_step⟩
  let εA : HopfSmash K H (ZMod 8) β.toGroupAlgAction →ₐ[K] K :=
    Bialgebra.counitAlgHom K (HopfSmash K H (ZMod 8) β.toGroupAlgAction)
  apply isLocalRing_of_algHom_nilpotent_ker K εA
  intro a ha
  have hconv : ∀ (x y : HopfSmash K H (ZMod 8) β.toGroupAlgAction) (k : ZMod 8),
      counit (R := K) ((x * y).coeff k) =
        conv8 K (fun i => counit (R := K) (x.coeff i))
                (fun i => counit (R := K) (y.coeff i)) k := by
    intro x y k
    simp only [HopfSmash.mul_coeff, map_sum, conv8]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Bialgebra.counit_mul, β.counit_act]
  have hsum0 : ∑ i : ZMod 8, counit (R := K) (a.coeff i) = 0 := by
    change HopfSmash.counitLM (β := β) a = 0 at ha
    simpa [HopfSmash.counitLM] using ha
  let a2 := a * a
  let a4 := a2 * a2
  let a8 := a4 * a4
  have ha8_pow : a ^ 8 = a8 := by
    have h2 : a ^ 2 = a2 := by simp [a2, pow_two]
    have h4 : a ^ 4 = a4 := by
      calc a ^ 4 = a ^ (2 + 2) := rfl
        _ = a ^ 2 * a ^ 2 := pow_add a 2 2
        _ = a4 := by rw [h2]
    calc a ^ 8 = a ^ (4 + 4) := rfl
      _ = a ^ 4 * a ^ 4 := pow_add a 4 4
      _ = a8 := by rw [h4]
  have ha8_ker : ∀ k : ZMod 8, counit (R := K) (a8.coeff k) = 0 := by
    intro k
    have hc2 : (fun i => counit (R := K) (a2.coeff i)) =
        conv8 K (fun i => counit (R := K) (a.coeff i)) (fun i => counit (R := K) (a.coeff i)) :=
      funext (hconv a a)
    have hc4 : (fun i => counit (R := K) (a4.coeff i)) =
        conv8 K (fun i => counit (R := K) (a2.coeff i)) (fun i => counit (R := K) (a2.coeff i)) :=
      funext (hconv a2 a2)
    have hc8 : counit (R := K) (a8.coeff k) =
        conv8 K (fun i => counit (R := K) (a4.coeff i)) (fun i => counit (R := K) (a4.coeff i)) k :=
      hconv a4 a4 k
    rw [hc8, hc4, hc2]
    exact conv8_pow8_zero K (fun i => counit (R := K) (a.coeff i)) hsum0 k
  have hpow_F : ∀ (n : ℕ) (k : ZMod 8), (a8 ^ n).coeff k ∈ F n := by
    intro n
    induction n with
    | zero =>
      intro k
      simp only [pow_zero, HopfSmash.one_coeff]
      split_ifs
      · exact h1_F0
      · exact (F 0).zero_mem
    | succ n ih =>
      intro k
      rw [pow_succ, HopfSmash.mul_coeff]
      refine (F (n + 1)).sum_mem fun i _ => ?_
      exact hF_step n _ _ (ih i) (by rw [β.counit_act]; exact ha8_ker (k - i))
  refine ⟨64, ?_⟩
  calc a ^ 64 = a ^ (8 * 8) := rfl
    _ = (a ^ 8) ^ 8 := pow_mul a 8 8
    _ = a8 ^ 8 := by rw [ha8_pow]
    _ = 0 := by
      apply HopfSmash.ext'; intro k
      have hk : (a8 ^ 8).coeff k ∈ F 8 := hpow_F 8 k
      rw [hF8_bot, Submodule.mem_bot] at hk
      exact hk

end Locality

/-! ## Section 6: Right Integral, 5-Commutator Identity, and Non-Symmetry -/

section NonSymmetry
variable (K : Type*) [Field K] [CharP K 2]


omit [CharP K 2] in
/-- If a nonzero right integral `Λ` of a bialgebra `A` lies in `[A, A]` (specifically a sum of
5 commutators), then `A` is NOT a symmetric `K`-algebra. -/
lemma not_isSymmetricAlgebra_of_commutator_integral {A : Type*} [Ring A] [Bialgebra K A]
    (Λ : A) (hΛ_ne : Λ ≠ 0)
    (hΛ_int : ∀ a : A, Λ * a = counit (R := K) a • Λ)
    (u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 : A)
    (hΛ_comm : Λ = (u1 * v1 - v1 * u1) + (u2 * v2 - v2 * u2) + (u3 * v3 - v3 * u3) +
      (u4 * v4 - v4 * u4) + (u5 * v5 - v5 * u5)) :
    ¬ OMA.S_mo_202339.IsSymmetricAlgebra K A := by
  rintro ⟨φ, hL, hR⟩
  have htr : ∀ u v : A, φ 1 (u * v - v * u) = 0 := by
    intro u v
    rw [map_sub]
    have h1 : φ 1 (u * v) = φ u v := by simpa [one_mul] using (hR 1 u v).symm
    have h2 : φ 1 (v * u) = φ u v := by simpa [mul_one] using (hL u 1 v).symm
    rw [h1, h2, sub_self]
  have hφ1Λ : φ 1 Λ = 0 := by
    rw [hΛ_comm, map_add, map_add, map_add, map_add, htr, htr, htr, htr, htr]
    simp
  have hφΛ_zero : φ Λ = 0 := by
    ext x
    have h1 : φ Λ x = φ (1 * Λ) x := by rw [one_mul]
    rw [h1, hR 1 Λ x, hΛ_int x, map_smul, hφ1Λ, smul_zero, LinearMap.zero_apply]
  exact hΛ_ne (φ.injective (by rw [hφΛ_zero, map_zero]))

omit [CharP K 2] in
/-- Generic right-integral property of `lamH = (1 + g1) * (1 + g2) * x1 * x2 * x3 * y`. -/
lemma generic_lamH_rightIntegral {H : Type*} [Ring H] [Bialgebra K H]
    (g1' g2' x1' x3' x2' y' : H)
    (hgen : ∀ S : Subalgebra K H,
      g1' ∈ S → g2' ∈ S → x1' ∈ S → x3' ∈ S → x2' ∈ S → y' ∈ S → S = ⊤)
    (hε_g1 : counit (R := K) g1' = 1) (hε_g2 : counit (R := K) g2' = 1)
    (hε_x1 : counit (R := K) x1' = 0) (hε_x3 : counit (R := K) x3' = 0)
    (hε_x2 : counit (R := K) x2' = 0) (hε_y : counit (R := K) y' = 0)
    (hg1_sq : g1' * g1' = 1) (hg2_sq : g2' * g2' = 1)
    (hx1_sq : x1' * x1' = 0) (hx3_sq : x3' * x3' = 0)
    (hx2_sq : x2' * x2' = 0) (hy_sq : y' * y' = 0)
    (hg2_g1 : g2' * g1' = g1' * g2')
    (hx1_g1 : x1' * g1' = g1' * x1') (hx1_g2 : x1' * g2' = g2' * x1')
    (hx3_g1 : x3' * g1' = g1' * x3') (hx3_g2 : x3' * g2' = g2' * x3')
    (hx3_x1 : x3' * x1' = x1' * x3')
    (hx2_g1 : x2' * g1' = g1' * x2') (hx2_g2 : x2' * g2' = g2' * x2')
    (hx2_x3 : x2' * x3' = x3' * x2') (hx2_x1 : x2' * x1' = x1' * x2' + x3')
    (hy_g1 : y' * g1' = g1' * y' + g1' * x3')
    (hy_g2 : y' * g2' = g2' * y' + g2' * x3')
    (hy_x1 : y' * x1' = x1' * y') (hy_x3 : y' * x3' = x3' * y')
    (hy_x2 : y' * x2' = x2' * y' + x2' * x3') :
    let lam := (1 + g1') * (1 + g2') * x1' * x2' * x3' * y'
    ∀ h : H, lam * h = counit (R := K) h • lam := by
  intro lam
  let S : Subalgebra K H :=
    { carrier := { h : H | lam * h = counit (R := K) h • lam }
      mul_mem' := fun {a b} ha hb => by
        change lam * (a * b) = counit (R := K) (a * b) • lam
        rw [← mul_assoc, ha, smul_mul_assoc, hb, smul_smul, Bialgebra.counit_mul]
      one_mem' := by change lam * 1 = counit (R := K) 1 • lam; simp [Bialgebra.counit_one]
      add_mem' := fun {a b} ha hb => by
        change lam * (a + b) = counit (R := K) (a + b) • lam
        rw [mul_add, ha, hb, map_add, add_smul]
      zero_mem' := by change lam * 0 = counit (R := K) 0 • lam; simp
      algebraMap_mem' := fun r => by
        change lam * algebraMap K H r = counit (R := K) (algebraMap K H r) • lam
        rw [Bialgebra.counit_algebraMap, ← Algebra.commutes, ← Algebra.smul_def] }
  have hS_top : S = ⊤ := by
    apply hgen
    · change lam * g1' = counit (R := K) g1' • lam
      rw [hε_g1, one_smul]
      have hx3yg1 : x3' * (y' * g1') = g1' * x3' * y' := by
        rw [hy_g1, mul_add, ← mul_assoc, hx3_g1, mul_assoc, ← mul_assoc x3' g1' x3', hx3_g1,
          mul_assoc, hx3_sq, mul_zero, add_zero, ← mul_assoc]
      have h1g1 : (1 + g1') * g1' = 1 + g1' := by
        rw [add_mul, one_mul, hg1_sq, add_comm]
      calc
        (1 + g1') * (1 + g2') * x1' * x2' * x3' * y' * g1'
            = (1 + g1') * (1 + g2') * x1' * x2' * (x3' * (y' * g1')) := by simp only [mul_assoc]
        _ = (1 + g1') * (1 + g2') * x1' * (x2' * g1') * x3' * y' := by
            rw [hx3yg1]; simp only [mul_assoc]
        _ = (1 + g1') * (1 + g2') * (x1' * g1') * x2' * x3' * y' := by
            rw [hx2_g1]; simp only [mul_assoc]
        _ = (1 + g1') * ((1 + g2') * g1') * x1' * x2' * x3' * y' := by
            rw [hx1_g1]; simp only [mul_assoc]
        _ = ((1 + g1') * g1') * (1 + g2') * x1' * x2' * x3' * y' := by
            have hc : (1 + g2') * g1' = g1' * (1 + g2') := by
              rw [add_mul, mul_add, one_mul, mul_one, hg2_g1]
            rw [hc]; simp only [mul_assoc]
        _ = lam := by rw [h1g1]
    · change lam * g2' = counit (R := K) g2' • lam
      rw [hε_g2, one_smul]
      have hx3yg2 : x3' * (y' * g2') = g2' * x3' * y' := by
        rw [hy_g2, mul_add, ← mul_assoc, hx3_g2, mul_assoc, ← mul_assoc x3' g2' x3', hx3_g2,
          mul_assoc, hx3_sq, mul_zero, add_zero, ← mul_assoc]
      have h1g2 : (1 + g2') * g2' = 1 + g2' := by
        rw [add_mul, one_mul, hg2_sq, add_comm]
      calc
        (1 + g1') * (1 + g2') * x1' * x2' * x3' * y' * g2'
            = (1 + g1') * (1 + g2') * x1' * x2' * (x3' * (y' * g2')) := by simp only [mul_assoc]
        _ = (1 + g1') * (1 + g2') * x1' * (x2' * g2') * x3' * y' := by
            rw [hx3yg2]; simp only [mul_assoc]
        _ = (1 + g1') * (1 + g2') * (x1' * g2') * x2' * x3' * y' := by
            rw [hx2_g2]; simp only [mul_assoc]
        _ = (1 + g1') * ((1 + g2') * g2') * x1' * x2' * x3' * y' := by
            rw [hx1_g2]; simp only [mul_assoc]
        _ = lam := by rw [h1g2]
    · change lam * x1' = counit (R := K) x1' • lam
      rw [hε_x1, zero_smul]
      have hx213 : (x2' * x1') * x3' = x1' * x2' * x3' := by
        rw [hx2_x1, add_mul, hx3_sq, add_zero]
      calc
        (1 + g1') * (1 + g2') * x1' * x2' * x3' * y' * x1'
            = (1 + g1') * (1 + g2') * x1' * x2' * (x3' * x1') * y' := by
            rw [mul_assoc _ y' x1', hy_x1]; simp only [mul_assoc]
        _ = (1 + g1') * (1 + g2') * x1' * ((x2' * x1') * x3') * y' := by
            rw [hx3_x1]; simp only [mul_assoc]
        _ = (1 + g1') * (1 + g2') * (x1' * x1') * x2' * x3' * y' := by
            rw [hx213]; simp only [mul_assoc]
        _ = 0 := by rw [hx1_sq]; simp
    · change lam * x3' = counit (R := K) x3' • lam
      rw [hε_x3, zero_smul]
      calc
        (1 + g1') * (1 + g2') * x1' * x2' * x3' * y' * x3'
            = (1 + g1') * (1 + g2') * x1' * x2' * (x3' * x3') * y' := by
            rw [mul_assoc _ y' x3', hy_x3]; simp only [mul_assoc]
        _ = 0 := by rw [hx3_sq]; simp
    · change lam * x2' = counit (R := K) x2' • lam
      rw [hε_x2, zero_smul]
      have hx3yx2 : x3' * (y' * x2') = x2' * x3' * y' := by
        rw [hy_x2, mul_add, ← mul_assoc, ← hx2_x3, mul_assoc, ← mul_assoc x3' x2' x3', ← hx2_x3,
          mul_assoc, hx3_sq, mul_zero, add_zero, ← mul_assoc]
      calc
        (1 + g1') * (1 + g2') * x1' * x2' * x3' * y' * x2'
            = (1 + g1') * (1 + g2') * x1' * x2' * (x3' * (y' * x2')) := by simp only [mul_assoc]
        _ = (1 + g1') * (1 + g2') * x1' * (x2' * x2') * x3' * y' := by
            rw [hx3yx2]; simp only [mul_assoc]
        _ = 0 := by rw [hx2_sq]; simp
    · change lam * y' = counit (R := K) y' • lam
      rw [hε_y, zero_smul]
      rw [mul_assoc _ y' y', hy_sq, mul_zero]
  intro h
  have hh : h ∈ S := hS_top ▸ show h ∈ (⊤ : Subalgebra K H) from trivial
  exact hh

omit [CharP K 2] in
/-- Right-integral property of `Lambda = ⟨fun _ => lamH⟩` in `HopfSmash K H (ZMod 8)`. -/
lemma generic_Lambda_rightIntegral {H : Type*} [Ring H] [HopfAlgebra K H]
    (β : HopfGroupAction K H (ZMod 8))
    (lamH : H) (hlam : ∀ h : H, lamH * h = counit (R := K) h • lamH) :
    let Λ : HopfSmash K H (ZMod 8) β.toGroupAlgAction := ⟨fun _ => lamH⟩
    ∀ a : HopfSmash K H (ZMod 8) β.toGroupAlgAction, Λ * a = counit (R := K) a • Λ := by
  intro Λ a
  apply HopfSmash.ext'; intro k
  simp only [HopfSmash.mul_coeff, HopfSmash.smul_coeff]
  change ∑ i : ZMod 8, lamH * β.act i (a.coeff (k - i)) =
    (HopfSmash.counitLM (β := β) a) • lamH
  have h1 : ∑ i : ZMod 8, lamH * β.act i (a.coeff (k - i)) =
      (∑ i : ZMod 8, counit (R := K) (a.coeff (k - i))) • lamH := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlam, β.counit_act]
  rw [h1]
  congr 1
  change ∑ i : ZMod 8, counit (R := K) (a.coeff (k - i)) =
    ∑ j : ZMod 8, counit (R := K) (a.coeff j)
  exact Fintype.sum_equiv (Equiv.subLeft k) _ _ fun _ => rfl

/-- Generic 5-commutator decomposition of `Λ = ⟨fun _ => lamH⟩` in `HopfSmash K H (ZMod 8)`. -/
lemma generic_five_commutator_identity {H : Type*} [Ring H] [HopfAlgebra K H]
    (β : HopfGroupAction K H (ZMod 8))
    (g1' g2' x1' x3' x2' y' : H)
    (hg1_sq : g1' * g1' = 1)
    (hx1_sq : x1' * x1' = 0) (hx3_sq : x3' * x3' = 0)
    (hx2_sq : x2' * x2' = 0) (hy_sq : y' * y' = 0)
    (hg2_g1 : g2' * g1' = g1' * g2')
    (hx1_g1 : x1' * g1' = g1' * x1') (hx1_g2 : x1' * g2' = g2' * x1')
    (hx3_g1 : x3' * g1' = g1' * x3') (hx3_g2 : x3' * g2' = g2' * x3')
    (hx3_x1 : x3' * x1' = x1' * x3')
    (hx2_g1 : x2' * g1' = g1' * x2') (hx2_g2 : x2' * g2' = g2' * x2')
    (hx2_x3 : x2' * x3' = x3' * x2') (hx2_x1 : x2' * x1' = x1' * x2' + x3')
    (hy_g1 : y' * g1' = g1' * y' + g1' * x3')
    (hy_g2 : y' * g2' = g2' * y' + g2' * x3')
    (hy_x1 : y' * x1' = x1' * y') (hy_x3 : y' * x3' = x3' * y')
    (hy_x2 : y' * x2' = x2' * y' + x2' * x3')
    (hs1_g1 : β.act 1 g1' = g2') (hs1_g2 : β.act 1 g2' = g1')
    (hs1_x1 : β.act 1 x1' = x2') (hs1_x3 : β.act 1 x3' = x3')
    (hs1_x2 : β.act 1 x2' = x1' + 1 + g1')
    (hs1_y : β.act 1 y' = y' + x2' * x1' + x2')
    (hs2_x1 : β.act 2 x1' = x1' + 1 + g1')
    (hs4_g1 : β.act 4 g1' = g1') (hs4_x1 : β.act 4 x1' = x1')
    (hs4_y : β.act 4 y' = y' + 1 + g1' * g2') :
    let lamH := (1 + g1') * (1 + g2') * x1' * x2' * x3' * y'
    let Λ : HopfSmash K H (ZMod 8) β.toGroupAlgAction := ⟨fun _ => lamH⟩
    ∃ u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 : HopfSmash K H (ZMod 8) β.toGroupAlgAction,
      Λ = (u1 * v1 - v1 * u1) + (u2 * v2 - v2 * u2) + (u3 * v3 - v3 * u3) +
        (u4 * v4 - v4 * u4) + (u5 * v5 - v5 * u5) := by
  intro lamH Λ
  let w1 : H := (1 + g1') * x1' * x2' * x3' * y'
  let w2 : H := (1 + g2') * x1' * x2' * x3' * y'
  let w0 : H := (1 + g1' * g2') * x1' * x2' * y'
  have hact_add : ∀ (i j : ZMod 8) (h : H), β.act (i + j) h = β.act i (β.act j h) :=
    HopfSmash.act_add_apply
  have hact2_g1 : β.act 2 g1' = g1' := by
    rw [show (2 : ZMod 8) = 1 + 1 by decide, hact_add, hs1_g1, hs1_g2]
  have hact3_g1 : β.act 3 g1' = g2' := by
    rw [show (3 : ZMod 8) = 1 + 2 by decide, hact_add, hact2_g1, hs1_g1]
  have hact5_g1 : β.act 5 g1' = g2' := by
    rw [show (5 : ZMod 8) = 1 + 4 by decide, hact_add, hs4_g1, hs1_g1]
  have hact7_g1 : β.act 7 g1' = g2' := by
    rw [show (7 : ZMod 8) = 3 + 4 by decide, hact_add, hs4_g1, hact3_g1]
  have hact6_x1 : β.act 6 x1' = x1' + 1 + g1' := by
    rw [show (6 : ZMod 8) = 4 + 2 by decide, hact_add, hs2_x1, map_add, map_add, map_one,
      hs4_x1, hs4_g1]
  have hx3yg1 : x3' * (y' * g1') = g1' * x3' * y' := by
    rw [hy_g1, mul_add, ← mul_assoc, hx3_g1, mul_assoc, ← mul_assoc x3' g1' x3', hx3_g1,
      mul_assoc, hx3_sq, mul_zero, add_zero, ← mul_assoc]
  have hx3yg2 : x3' * (y' * g2') = g2' * x3' * y' := by
    rw [hy_g2, mul_add, ← mul_assoc, hx3_g2, mul_assoc, ← mul_assoc x3' g2' x3', hx3_g2,
      mul_assoc, hx3_sq, mul_zero, add_zero, ← mul_assoc]
  have h1g1 : (1 + g1') * g1' = 1 + g1' := by rw [add_mul, one_mul, hg1_sq, add_comm]
  have hg11 : g1' * (1 + g1') = 1 + g1' := by rw [mul_add, mul_one, hg1_sq, add_comm]
  have hg1_w1 : g1' * w1 = w1 := by
    simp only [w1, ← mul_assoc, hg11]
  have hw1_g2 : w1 * g2' = g2' * w1 := by
    calc
      (1 + g1') * x1' * x2' * x3' * y' * g2'
          = (1 + g1') * x1' * x2' * (x3' * (y' * g2')) := by simp only [mul_assoc]
      _ = (1 + g1') * x1' * (x2' * g2') * x3' * y' := by rw [hx3yg2]; simp only [mul_assoc]
      _ = (1 + g1') * (x1' * g2') * x2' * x3' * y' := by rw [hx2_g2]; simp only [mul_assoc]
      _ = ((1 + g1') * g2') * x1' * x2' * x3' * y' := by rw [hx1_g2]; simp only [mul_assoc]
      _ = g2' * w1 := by
          have hc : (1 + g1') * g2' = g2' * (1 + g1') := by
            rw [add_mul, mul_add, one_mul, mul_one, hg2_g1]
          rw [hc]; simp only [w1, mul_assoc]
  have hw1_g1 : w1 * g1' = w1 := by
    calc
      (1 + g1') * x1' * x2' * x3' * y' * g1'
          = (1 + g1') * x1' * x2' * (x3' * (y' * g1')) := by simp only [mul_assoc]
      _ = (1 + g1') * x1' * (x2' * g1') * x3' * y' := by rw [hx3yg1]; simp only [mul_assoc]
      _ = (1 + g1') * (x1' * g1') * x2' * x3' * y' := by rw [hx2_g1]; simp only [mul_assoc]
      _ = ((1 + g1') * g1') * x1' * x2' * x3' * y' := by rw [hx1_g1]; simp only [mul_assoc]
      _ = w1 := by rw [h1g1]
  have h1g2_w1 : (1 + g2') * w1 = lamH := by
    have hc : (1 + g2') * (1 + g1') = (1 + g1') * (1 + g2') := by
      simp only [add_mul, mul_add, one_mul, mul_one, hg2_g1]; abel
    simp only [w1, lamH, ← mul_assoc, hc]
  have h1g1_w2 : (1 + g1') * w2 = lamH := by
    simp only [w2, lamH, ← mul_assoc]
  have hw2_g1 : w2 * g1' = g1' * w2 := by
    calc
      (1 + g2') * x1' * x2' * x3' * y' * g1'
          = (1 + g2') * x1' * x2' * (x3' * (y' * g1')) := by simp only [mul_assoc]
      _ = (1 + g2') * x1' * (x2' * g1') * x3' * y' := by rw [hx3yg1]; simp only [mul_assoc]
      _ = (1 + g2') * (x1' * g1') * x2' * x3' * y' := by rw [hx2_g1]; simp only [mul_assoc]
      _ = ((1 + g2') * g1') * x1' * x2' * x3' * y' := by rw [hx1_g1]; simp only [mul_assoc]
      _ = g1' * w2 := by
          have hc : (1 + g2') * g1' = g1' * (1 + g2') := by
            rw [add_mul, mul_add, one_mul, mul_one, hg2_g1]
          rw [hc]; simp only [w2, mul_assoc]
  have hw2_x1 : w2 * x1' = 0 := by
    have hx213 : (x2' * x1') * x3' = x1' * x2' * x3' := by
      rw [hx2_x1, add_mul, hx3_sq, add_zero]
    calc
      (1 + g2') * x1' * x2' * x3' * y' * x1'
          = (1 + g2') * x1' * x2' * (x3' * x1') * y' := by
          rw [mul_assoc _ y' x1', hy_x1]; simp only [mul_assoc]
      _ = (1 + g2') * x1' * ((x2' * x1') * x3') * y' := by
          rw [hx3_x1]; simp only [mul_assoc]
      _ = (1 + g2') * (x1' * x1') * x2' * x3' * y' := by
          rw [hx213]; simp only [mul_assoc]
      _ = 0 := by rw [hx1_sq]; simp
  have hx1_w2 : x1' * w2 = 0 := by
    have hc : x1' * (1 + g2') = (1 + g2') * x1' := by
      rw [mul_add, add_mul, mul_one, one_mul, hx1_g2]
    calc
      x1' * ((1 + g2') * x1' * x2' * x3' * y')
          = (x1' * (1 + g2')) * x1' * x2' * x3' * y' := by simp only [mul_assoc]
      _ = (1 + g2') * (x1' * x1') * x2' * x3' * y' := by rw [hc]; simp only [mul_assoc]
      _ = 0 := by rw [hx1_sq]; simp
  have hw1_y : w1 * y' = 0 := by
    simp only [w1, mul_assoc, hy_sq, mul_zero]
  have hy_w1 : y' * w1 = 0 := by
    have hy1g1 : y' * (1 + g1') = (1 + g1') * y' + g1' * x3' := by
      rw [mul_add, add_mul, mul_one, one_mul, hy_g1, ← add_assoc]
    have hx3x123 : x3' * x1' * x2' * x3' = 0 := by
      calc
        x3' * x1' * x2' * x3' = x1' * (x3' * x2') * x3' := by
            rw [hx3_x1]; simp only [mul_assoc]
        _ = x1' * x2' * (x3' * x3') := by rw [← hx2_x3]; simp only [mul_assoc]
        _ = 0 := by rw [hx3_sq, mul_zero]
    calc
      y' * ((1 + g1') * x1' * x2' * x3' * y')
          = (y' * (1 + g1')) * x1' * x2' * x3' * y' := by simp only [mul_assoc]
      _ = (1 + g1') * (y' * x1') * x2' * x3' * y' + g1' * (x3' * x1' * x2' * x3') * y' := by
          rw [hy1g1]; simp only [add_mul, mul_assoc]
      _ = (1 + g1') * x1' * (y' * x2') * x3' * y' := by
          rw [hx3x123, mul_zero, zero_mul, add_zero, hy_x1]; simp only [mul_assoc]
      _ = (1 + g1') * x1' * x2' * (y' * x3') * y' +
            (1 + g1') * x1' * x2' * (x3' * x3') * y' := by
          rw [hy_x2]; simp only [mul_add, add_mul, mul_assoc]
      _ = (1 + g1') * x1' * x2' * x3' * (y' * y') := by
          rw [hx3_sq, mul_zero, zero_mul, add_zero, hy_x3]; simp only [mul_assoc]
      _ = 0 := by rw [hy_sq, mul_zero]
  have hw0_y : w0 * y' = 0 := by simp only [w0, mul_assoc, hy_sq, mul_zero]
  have hy_w0 : y' * w0 = (1 + g1' * g2') * x1' * x2' * x3' * y' := by
    have hy_g3 : y' * (g1' * g2') = (g1' * g2') * y' := by
      calc
        y' * (g1' * g2') = (y' * g1') * g2' := (mul_assoc _ _ _).symm
        _ = (g1' * y' + g1' * x3') * g2' := by rw [hy_g1]
        _ = g1' * (y' * g2') + g1' * (x3' * g2') := by simp only [add_mul, mul_assoc]
        _ = g1' * (g2' * y' + g2' * x3') + g1' * (g2' * x3') := by rw [hy_g2, hx3_g2]
        _ = (g1' * g2') * y' + (g1' * g2' * x3' + g1' * g2' * x3') := by
            simp only [mul_add, mul_assoc]; abel
        _ = (g1' * g2') * y' := by rw [add_self_eq_zero K, add_zero]
    have hy1g3 : y' * (1 + g1' * g2') = (1 + g1' * g2') * y' := by
      rw [mul_add, add_mul, mul_one, one_mul, hy_g3]
    calc
      y' * ((1 + g1' * g2') * x1' * x2' * y')
          = (y' * (1 + g1' * g2')) * x1' * x2' * y' := by simp only [mul_assoc]
      _ = (1 + g1' * g2') * (y' * x1') * x2' * y' := by rw [hy1g3]; simp only [mul_assoc]
      _ = (1 + g1' * g2') * x1' * (y' * x2') * y' := by rw [hy_x1]; simp only [mul_assoc]
      _ = (1 + g1' * g2') * x1' * x2' * (y' * y') +
            (1 + g1' * g2') * x1' * x2' * x3' * y' := by
          rw [hy_x2]; simp only [mul_add, add_mul, mul_assoc]
      _ = (1 + g1' * g2') * x1' * x2' * x3' * y' := by rw [hy_sq, mul_zero, zero_add]
  have hs1_w2 : β.act 1 w2 = w1 := by
    have h1g1_sq : (1 + g1') * (1 + g1') = 0 := by
      simp only [add_mul, mul_add, one_mul, mul_one, hg1_sq]
      have h1 := add_self_eq_zero K (1 : H)
      have h2 := add_self_eq_zero K g1'
      calc
        1 + g1' + (g1' + 1) = (1 + 1) + (g1' + g1') := by abel
        _ = 0 := by rw [h1, h2, add_zero]
    have hx2_1g1 : x2' * (1 + g1') = (1 + g1') * x2' := by
      rw [mul_add, add_mul, mul_one, one_mul, hx2_g1]
    have hstep1 : (1 + g1') * x2' * (x1' + 1 + g1') = (1 + g1') * x2' * x1' := by
      rw [show x1' + 1 + g1' = x1' + (1 + g1') from add_assoc _ _ _, mul_add,
        mul_assoc (1 + g1') x2' (1 + g1'), hx2_1g1, ← mul_assoc, h1g1_sq, zero_mul, add_zero]
    have hstep2 : (1 + g1') * x2' * x1' * x3' = (1 + g1') * x1' * x2' * x3' := by
      rw [mul_assoc (1 + g1') x2' x1', hx2_x1, mul_add, add_mul, mul_assoc _ x3' x3',
        hx3_sq, mul_zero, add_zero, ← mul_assoc]
    have hkill1 : x2' * x3' * (x2' * x1') = 0 := by
      calc
        x2' * x3' * (x2' * x1') = x2' * (x3' * x2') * x1' := by simp only [mul_assoc]
        _ = (x2' * x2') * x3' * x1' := by rw [← hx2_x3]; simp only [mul_assoc]
        _ = 0 := by rw [hx2_sq]; simp
    have hkill2 : x2' * x3' * x2' = 0 := by
      calc
        x2' * x3' * x2' = x2' * (x3' * x2') := mul_assoc _ _ _
        _ = (x2' * x2') * x3' := by rw [← hx2_x3]; simp only [mul_assoc]
        _ = 0 := by rw [hx2_sq, zero_mul]
    calc
      β.act 1 ((1 + g2') * x1' * x2' * x3' * y')
          = (1 + g1') * x2' * (x1' + 1 + g1') * x3' * (y' + x2' * x1' + x2') := by
          simp only [map_mul, map_add, map_one, hs1_g2, hs1_x1, hs1_x2, hs1_x3, hs1_y]
      _ = (1 + g1') * x1' * x2' * x3' * (y' + x2' * x1' + x2') := by rw [hstep1, hstep2]
      _ = w1 + (1 + g1') * x1' * (x2' * x3' * (x2' * x1')) +
            (1 + g1') * x1' * (x2' * x3' * x2') := by
          simp only [w1, mul_add, mul_assoc]
      _ = w1 := by simp only [hkill1, hkill2, mul_zero, add_zero]
  let ι : ZMod 8 → H → HopfSmash K H (ZMod 8) β.toGroupAlgAction := HopfSmash.ι
  let u1 := ι 1 w1 + ι 3 w1 + ι 5 w1 + ι 7 w1
  let v1 := ι 0 g1'
  let u2 := ι 2 w2 + ι 6 w2
  let v2 := ι 0 x1'
  let u3 := ι 4 w1
  let v3 := ι 0 y'
  let u4 := ι 0 w0
  let v4 := ι 0 y'
  let u5 := ι 7 w2
  let v5 := ι 1 1
  refine ⟨u1, v1, u2, v2, u3, v3, u4, v4, u5, v5, ?_⟩
  have hc1 : u1 * v1 - v1 * u1 = ι 1 lamH + ι 3 lamH + ι 5 lamH + ι 7 lamH := by
    rw [sub_eq_add_charTwo K]
    simp only [u1, v1, ι, add_mul, mul_add, HopfSmash.ι_mul, add_zero, zero_add,
      HopfSmash.act_zero_apply, hs1_g1, hact3_g1, hact5_g1, hact7_g1, hw1_g2, hg1_w1]
    have hsum : g2' * w1 + w1 = lamH := by
      rw [← h1g2_w1, add_mul, one_mul, add_comm]
    calc
      (HopfSmash.ι (α := β.toGroupAlgAction) 1 (g2' * w1) + HopfSmash.ι 3 (g2' * w1) +
          HopfSmash.ι 5 (g2' * w1) + HopfSmash.ι 7 (g2' * w1)) +
        (HopfSmash.ι 1 w1 + HopfSmash.ι 3 w1 + HopfSmash.ι 5 w1 + HopfSmash.ι 7 w1)
          = (HopfSmash.ι 1 (g2' * w1) + HopfSmash.ι 1 w1) +
            (HopfSmash.ι 3 (g2' * w1) + HopfSmash.ι 3 w1) +
            (HopfSmash.ι 5 (g2' * w1) + HopfSmash.ι 5 w1) +
            (HopfSmash.ι 7 (g2' * w1) + HopfSmash.ι 7 w1) := by abel
      _ = HopfSmash.ι 1 lamH + HopfSmash.ι 3 lamH + HopfSmash.ι 5 lamH + HopfSmash.ι 7 lamH := by
          simp only [← HopfSmash.ι_add, hsum]
  have hc2 : u2 * v2 - v2 * u2 = ι 2 lamH + ι 6 lamH := by
    rw [sub_eq_add_charTwo K]
    simp only [u2, v2, ι, add_mul, mul_add, HopfSmash.ι_mul, add_zero, zero_add,
      HopfSmash.act_zero_apply, hs2_x1, hact6_x1, hx1_w2, HopfSmash.ι_zero, add_zero]
    have hsum : w2 * x1' + w2 * 1 + w2 * g1' = lamH := by
      rw [hw2_x1, zero_add, mul_one, hw2_g1, ← h1g1_w2, add_mul, one_mul]
    rw [hsum]
  have hc3 : u3 * v3 - v3 * u3 = ι 4 lamH := by
    rw [sub_eq_add_charTwo K]
    simp only [u3, v3, ι, HopfSmash.ι_mul, add_zero, zero_add, HopfSmash.act_zero_apply,
      hs4_y, hy_w1, HopfSmash.ι_zero, add_zero]
    have hsum : w1 * (y' + 1 + g1' * g2') = lamH := by
      rw [mul_add, mul_add, hw1_y, zero_add, mul_one, ← mul_assoc, hw1_g1, hw1_g2,
        ← h1g2_w1, add_mul, one_mul]
    rw [hsum]
  have hc4 : u4 * v4 - v4 * u4 = ι 0 ((1 + g1' * g2') * x1' * x2' * x3' * y') := by
    rw [sub_eq_add_charTwo K]
    simp only [u4, v4, ι, HopfSmash.ι_mul, add_zero, HopfSmash.act_zero_apply,
      hw0_y, hy_w0, HopfSmash.ι_zero, zero_add]
  have hc5 : u5 * v5 - v5 * u5 = ι 0 (w2 + w1) := by
    rw [sub_eq_add_charTwo K]
    have h71 : (7 : ZMod 8) + 1 = 0 := by decide
    have h17 : (1 : ZMod 8) + 7 = 0 := by decide
    simp only [u5, v5, ι, HopfSmash.ι_mul, h71, h17, map_one, mul_one, one_mul, hs1_w2,
      ← HopfSmash.ι_add]
  have hc45 : (u4 * v4 - v4 * u4) + (u5 * v5 - v5 * u5) = ι 0 lamH := by
    rw [hc4, hc5, ← HopfSmash.ι_add]
    congr 1
    have hcoef : (1 + g1' * g2') + ((1 + g2') + (1 + g1')) = (1 + g1') * (1 + g2') := by
      have h11 := add_self_eq_zero K (1 : H)
      calc
        (1 + g1' * g2') + ((1 + g2') + (1 + g1'))
            = (1 + g2' + g1' + g1' * g2') + (1 + 1) := by abel
        _ = 1 + g2' + g1' + g1' * g2' := by rw [h11, add_zero]
        _ = (1 + g1') * (1 + g2') := by simp only [add_mul, mul_add, one_mul, mul_one]; abel
    calc
      (1 + g1' * g2') * x1' * x2' * x3' * y' + (w2 + w1)
          = ((1 + g1' * g2') + ((1 + g2') + (1 + g1'))) * x1' * x2' * x3' * y' := by
          simp only [w1, w2, add_mul]
      _ = lamH := by rw [hcoef]
  rw [hc1, hc2, hc3, add_assoc _ (u4 * v4 - v4 * u4), hc45]
  have hsum_all : (ι 1 lamH + ι 3 lamH + ι 5 lamH + ι 7 lamH) +
      (ι 2 lamH + ι 6 lamH) + ι 4 lamH + ι 0 lamH = Λ := by
    apply HopfSmash.ext'; intro k
    have hcoeff : ∀ (j : ZMod 8), (ι j lamH).coeff k = if k = j then lamH else 0 := fun j => rfl
    simp only [HopfSmash.add_coeff, hcoeff]
    have hfin : ∀ a : ZMod 8, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
      decide
    rcases hfin k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (if (0 : ZMod 8) = 1 then lamH else 0) + (if (0 : ZMod 8) = 3 then lamH else 0) +
        (if (0 : ZMod 8) = 5 then lamH else 0) + (if (0 : ZMod 8) = 7 then lamH else 0) +
        ((if (0 : ZMod 8) = 2 then lamH else 0) + (if (0 : ZMod 8) = 6 then lamH else 0)) +
        (if (0 : ZMod 8) = 4 then lamH else 0) + (if (0 : ZMod 8) = 0 then lamH else 0) = lamH
      simp [show ¬((0 : ZMod 8) = 1) by decide, show ¬((0 : ZMod 8) = 2) by decide,
        show ¬((0 : ZMod 8) = 3) by decide, show ¬((0 : ZMod 8) = 4) by decide,
        show ¬((0 : ZMod 8) = 5) by decide, show ¬((0 : ZMod 8) = 6) by decide,
        show ¬((0 : ZMod 8) = 7) by decide]
    · change (if (1 : ZMod 8) = 1 then lamH else 0) + (if (1 : ZMod 8) = 3 then lamH else 0) +
        (if (1 : ZMod 8) = 5 then lamH else 0) + (if (1 : ZMod 8) = 7 then lamH else 0) +
        ((if (1 : ZMod 8) = 2 then lamH else 0) + (if (1 : ZMod 8) = 6 then lamH else 0)) +
        (if (1 : ZMod 8) = 4 then lamH else 0) + (if (1 : ZMod 8) = 0 then lamH else 0) = lamH
      simp [show ¬((1 : ZMod 8) = 0) by decide, show ¬((1 : ZMod 8) = 2) by decide,
        show ¬((1 : ZMod 8) = 3) by decide, show ¬((1 : ZMod 8) = 4) by decide,
        show ¬((1 : ZMod 8) = 5) by decide, show ¬((1 : ZMod 8) = 6) by decide,
        show ¬((1 : ZMod 8) = 7) by decide]
    · change (if (2 : ZMod 8) = 1 then lamH else 0) + (if (2 : ZMod 8) = 3 then lamH else 0) +
        (if (2 : ZMod 8) = 5 then lamH else 0) + (if (2 : ZMod 8) = 7 then lamH else 0) +
        ((if (2 : ZMod 8) = 2 then lamH else 0) + (if (2 : ZMod 8) = 6 then lamH else 0)) +
        (if (2 : ZMod 8) = 4 then lamH else 0) + (if (2 : ZMod 8) = 0 then lamH else 0) = lamH
      simp [show ¬((2 : ZMod 8) = 0) by decide, show ¬((2 : ZMod 8) = 1) by decide,
        show ¬((2 : ZMod 8) = 3) by decide, show ¬((2 : ZMod 8) = 4) by decide,
        show ¬((2 : ZMod 8) = 5) by decide, show ¬((2 : ZMod 8) = 6) by decide,
        show ¬((2 : ZMod 8) = 7) by decide]
    · change (if (3 : ZMod 8) = 1 then lamH else 0) + (if (3 : ZMod 8) = 3 then lamH else 0) +
        (if (3 : ZMod 8) = 5 then lamH else 0) + (if (3 : ZMod 8) = 7 then lamH else 0) +
        ((if (3 : ZMod 8) = 2 then lamH else 0) + (if (3 : ZMod 8) = 6 then lamH else 0)) +
        (if (3 : ZMod 8) = 4 then lamH else 0) + (if (3 : ZMod 8) = 0 then lamH else 0) = lamH
      simp [show ¬((3 : ZMod 8) = 0) by decide, show ¬((3 : ZMod 8) = 1) by decide,
        show ¬((3 : ZMod 8) = 2) by decide, show ¬((3 : ZMod 8) = 4) by decide,
        show ¬((3 : ZMod 8) = 5) by decide, show ¬((3 : ZMod 8) = 6) by decide,
        show ¬((3 : ZMod 8) = 7) by decide]
    · change (if (4 : ZMod 8) = 1 then lamH else 0) + (if (4 : ZMod 8) = 3 then lamH else 0) +
        (if (4 : ZMod 8) = 5 then lamH else 0) + (if (4 : ZMod 8) = 7 then lamH else 0) +
        ((if (4 : ZMod 8) = 2 then lamH else 0) + (if (4 : ZMod 8) = 6 then lamH else 0)) +
        (if (4 : ZMod 8) = 4 then lamH else 0) + (if (4 : ZMod 8) = 0 then lamH else 0) = lamH
      simp [show ¬((4 : ZMod 8) = 0) by decide, show ¬((4 : ZMod 8) = 1) by decide,
        show ¬((4 : ZMod 8) = 2) by decide, show ¬((4 : ZMod 8) = 3) by decide,
        show ¬((4 : ZMod 8) = 5) by decide, show ¬((4 : ZMod 8) = 6) by decide,
        show ¬((4 : ZMod 8) = 7) by decide]
    · change (if (5 : ZMod 8) = 1 then lamH else 0) + (if (5 : ZMod 8) = 3 then lamH else 0) +
        (if (5 : ZMod 8) = 5 then lamH else 0) + (if (5 : ZMod 8) = 7 then lamH else 0) +
        ((if (5 : ZMod 8) = 2 then lamH else 0) + (if (5 : ZMod 8) = 6 then lamH else 0)) +
        (if (5 : ZMod 8) = 4 then lamH else 0) + (if (5 : ZMod 8) = 0 then lamH else 0) = lamH
      simp [show ¬((5 : ZMod 8) = 0) by decide, show ¬((5 : ZMod 8) = 1) by decide,
        show ¬((5 : ZMod 8) = 2) by decide, show ¬((5 : ZMod 8) = 3) by decide,
        show ¬((5 : ZMod 8) = 4) by decide, show ¬((5 : ZMod 8) = 6) by decide,
        show ¬((5 : ZMod 8) = 7) by decide]
    · change (if (6 : ZMod 8) = 1 then lamH else 0) + (if (6 : ZMod 8) = 3 then lamH else 0) +
        (if (6 : ZMod 8) = 5 then lamH else 0) + (if (6 : ZMod 8) = 7 then lamH else 0) +
        ((if (6 : ZMod 8) = 2 then lamH else 0) + (if (6 : ZMod 8) = 6 then lamH else 0)) +
        (if (6 : ZMod 8) = 4 then lamH else 0) + (if (6 : ZMod 8) = 0 then lamH else 0) = lamH
      simp [show ¬((6 : ZMod 8) = 0) by decide, show ¬((6 : ZMod 8) = 1) by decide,
        show ¬((6 : ZMod 8) = 2) by decide, show ¬((6 : ZMod 8) = 3) by decide,
        show ¬((6 : ZMod 8) = 4) by decide, show ¬((6 : ZMod 8) = 5) by decide,
        show ¬((6 : ZMod 8) = 7) by decide]
    · change (if (7 : ZMod 8) = 1 then lamH else 0) + (if (7 : ZMod 8) = 3 then lamH else 0) +
        (if (7 : ZMod 8) = 5 then lamH else 0) + (if (7 : ZMod 8) = 7 then lamH else 0) +
        ((if (7 : ZMod 8) = 2 then lamH else 0) + (if (7 : ZMod 8) = 6 then lamH else 0)) +
        (if (7 : ZMod 8) = 4 then lamH else 0) + (if (7 : ZMod 8) = 0 then lamH else 0) = lamH
      simp [show ¬((7 : ZMod 8) = 0) by decide, show ¬((7 : ZMod 8) = 1) by decide,
        show ¬((7 : ZMod 8) = 2) by decide, show ¬((7 : ZMod 8) = 3) by decide,
        show ¬((7 : ZMod 8) = 4) by decide, show ¬((7 : ZMod 8) = 5) by decide,
        show ¬((7 : ZMod 8) = 6) by decide]
  exact hsum_all.symm

end NonSymmetry

/-! ## Section 7: The 512-Dimensional Counterexample `A512 K` and Main Disproof -/

section CounterexampleA512
variable (K : Type*) [Field K] [CharP K 2]

/-- The order-8 Hopf automorphism `Σ` packaged as a `HopfGroupAction` of `ZMod 8` on `BaseH K`. -/
def sigmaHopfAction : HopfGroupAction K (BaseH K) (ZMod 8) where
  act := sigmaZMod K
  act_zero := sigmaZMod_zero K
  act_add := sigmaZMod_add K
  counit_act i h := AlgHom.congr_fun (counit_comp_sigmaZMod K i) h
  comul_act i h := AlgHom.congr_fun (comul_comp_sigmaZMod K i) h

/-- The 512-dimensional local non-symmetric Hopf algebra `A512 K = BaseH K # K[C_8]`
over any field `K` of characteristic 2. -/
abbrev A512 := HopfSmash K (BaseH K) (ZMod 8) (sigmaHopfAction K).toGroupAlgAction

instance instIsLocalRingA512 : IsLocalRing (A512 K) :=
  generic_smash_zmod8_isLocalRing K (sigmaHopfAction K)
    (generic_ker_counit_filtration8 K (g1 K) (g2 K) (x1 K) (x3 K) (x2 K) (y K)
      (baseH_subalgebra_eq_top K) (counitAlg K)
      (counitAlg_g1 K) (counitAlg_g2 K) (counitAlg_x1 K)
      (counitAlg_x3 K) (counitAlg_x2 K) (counitAlg_y K)
      (g1_sq K) (g2_sq K) (x1_sq K) (x3_sq K) (x2_sq K) (y_sq K)
      (g2_mul_g1 K) (x1_mul_g1 K) (x1_mul_g2 K)
      (x3_mul_g1 K) (x3_mul_g2 K) (x1_mul_x3 K).symm
      (x2_mul_g1 K) (x2_mul_g2 K) (x2_mul_x3 K) (x2_mul_x1 K)
      (y_mul_g1 K) (y_mul_g2 K) (y_mul_x1 K) (y_mul_x3 K) (y_mul_x2 K))

/-- Nonzero unimodular integral `Λ = ∑_{k : ZMod 8} lamH # t^k` of `A512 K`. -/
def Lambda : A512 K := ⟨fun _ => lamH K⟩

lemma Lambda_ne_zero : Lambda K ≠ 0 := fun h =>
  lamH_ne_zero K (congrArg (fun u : A512 K => u.coeff 0) h)

lemma Lambda_rightIntegral (a : A512 K) :
    Lambda K * a = counit (R := K) a • Lambda K :=
  generic_Lambda_rightIntegral K (sigmaHopfAction K) (lamH K)
    (generic_lamH_rightIntegral K (g1 K) (g2 K) (x1 K) (x3 K) (x2 K) (y K)
      (baseH_subalgebra_eq_top K)
      (counitAlg_g1 K) (counitAlg_g2 K) (counitAlg_x1 K)
      (counitAlg_x3 K) (counitAlg_x2 K) (counitAlg_y K)
      (g1_sq K) (g2_sq K) (x1_sq K) (x3_sq K) (x2_sq K) (y_sq K)
      (g2_mul_g1 K) (x1_mul_g1 K) (x1_mul_g2 K)
      (x3_mul_g1 K) (x3_mul_g2 K) (x1_mul_x3 K).symm
      (x2_mul_g1 K) (x2_mul_g2 K) (x2_mul_x3 K) (x2_mul_x1 K)
      (y_mul_g1 K) (y_mul_g2 K) (y_mul_x1 K) (y_mul_x3 K) (y_mul_x2 K)) a

/-- `A512 K` is not a symmetric `K`-algebra for any field `K` of characteristic 2. -/
theorem not_isSymmetricAlgebra_A512 : ¬ OMA.S_mo_202339.IsSymmetricAlgebra K (A512 K) := by
  have hcomm :=
    generic_five_commutator_identity K (sigmaHopfAction K)
      (g1 K) (g2 K) (x1 K) (x3 K) (x2 K) (y K)
      (g1_sq K) (x1_sq K) (x3_sq K) (x2_sq K) (y_sq K)
      (g2_mul_g1 K) (x1_mul_g1 K) (x1_mul_g2 K)
      (x3_mul_g1 K) (x3_mul_g2 K) (x1_mul_x3 K).symm
      (x2_mul_g1 K) (x2_mul_g2 K) (x2_mul_x3 K) (x2_mul_x1 K)
      (y_mul_g1 K) (y_mul_g2 K) (y_mul_x1 K) (y_mul_x3 K) (y_mul_x2 K)
      (by change sigmaPow K 1 (g1 K) = g2 K; simp [sigmaPow])
      (by change sigmaPow K 1 (g2 K) = g1 K; simp [sigmaPow])
      (by change sigmaPow K 1 (x1 K) = x2 K; simp [sigmaPow])
      (by change sigmaPow K 1 (x3 K) = x3 K; simp [sigmaPow])
      (by change sigmaPow K 1 (x2 K) = x1 K + 1 + g1 K; simp [sigmaPow])
      (by change sigmaPow K 1 (y K) = y K + x2 K * x1 K + x2 K; simp [sigmaPow])
      (sigmaPow_two_x1 K) (sigmaPow_four_g1 K) (sigmaPow_four_x1 K) (sigmaPow_four_y K)
  rcases hcomm with ⟨u1, v1, u2, v2, u3, v3, u4, v4, u5, v5, hΛ⟩
  exact not_isSymmetricAlgebra_of_commutator_integral K (Lambda K) (Lambda_ne_zero K)
    (Lambda_rightIntegral K) u1 v1 u2 v2 u3 v3 u4 v4 u5 v5 hΛ

end CounterexampleA512

/-- Over EVERY field `K` of characteristic 2, there exists a finite-dimensional local Hopf algebra
over `K` (namely the 512-dimensional `A512 K`) that is NOT a symmetric `K`-algebra. -/
theorem exists_local_hopf_not_isSymmetricAlgebra_of_char_two.{u}
    (K : Type u) [Field K] [CharP K 2] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra K A) (_ : HopfAlgebra K A)
      (_ : FiniteDimensional K A) (_ : IsLocalRing A),
      ¬ OMA.S_mo_202339.IsSymmetricAlgebra K A :=
  ⟨A512 K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isSymmetricAlgebra_A512 K⟩

end LocalHopfCharTwoCounterexample

/-- **Main Disproof of MathOverflow 202339 (`OMA.S_mo_202339.main`):**
Over `K = ZMod 2` (`𝔽₂`), the 512-dimensional local Hopf algebra `A512 (ZMod 2)` is not symmetric. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202339.main) := by
  intro hall
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact LocalHopfCharTwoCounterexample.not_isSymmetricAlgebra_A512 (ZMod 2)
    (hall (ZMod 2) (LocalHopfCharTwoCounterexample.A512 (ZMod 2)))

