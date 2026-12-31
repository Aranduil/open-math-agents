import OMAReductions.R_mo_374016_R1_H1_R1
import Mathlib

open Fintype renaming card → fc, equivFin → eF,
  prod_boole → pB, sum_prod_type → sPT, sum_equiv → sE, card_fin → cfN
open Function renaming Injective → iF, Surjective → sF
open Real renaming logb → lb, logb_le_logb_of_le → lbM

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/Erdos20.erdos_20.R1.H2.R1.H2.lean (via LTS Wiki)

/-!
# Uniform Word-Sunflower Bound from a Planar Spectral Point (`mo-374016.R1.H1.R1.H2`)

Adapted from `proofs/Erdos20.erdos_20.R1.H2.R1.H2.lean` (Copyright OpenAI,
adapted from `openai/math@3344da59991ed94f9ba711217b29c1d760badfa6`, Apache-2.0; see LICENSE).
Conditional consumer only: existence of a planar spectral point with normalized Gaussian
mean-width one-bit prices remains a hypothesis.
-/

open Finset
open Real renaming sqrt → sQ, logb_rpow_eq_mul_logb_of_pos → lP, rpow_pos_of_pos → rP, logb_self_eq_one → lbI, logb_mul → lM
open Quotient renaming inductionOn₂ → q2, inductionOn₃ → q3, inductionOn → qI, sound → qS
open Equiv renaming prodSumDistrib → psD, arrowProdEquivProdArrow → aP, symm_apply_apply → iA
open Classical renaming choice → pC
open Subsingleton renaming elim → uE
open Fin renaming cases → fC, sum_univ_succ → sS
open Finset renaming induction_on → fI, sup'_insert → sI
open _root_.Nat renaming mul_le_mul_left → lL, mul_le_mul_right → leMulR
open Finset renaming sum_congr → sC, insert_nonempty → nE
open Sum renaming inr → sR, inl → sL
open _root_.Nat renaming cast_mul → nM, cast_add → nA, cast_one → nO
open Equiv renaming refl → eR
noncomputable section
open scoped BigOperators Classical


private abbrev FT (α : Type*) := Fintype α
private abbrev FS (α : Type*) := Finset α

private abbrev Fld (α : Type*) := Field α
private abbrev CS (α : Type*) := CommSemiring α
private abbrev InhP (α : Sort*) := Nonempty α
private abbrev DEq (α : Sort*) := DecidableEq α
private abbrev Fn (n : ℕ) := Fin n


alias mA := mul_assoc
alias aA := add_assoc
alias gA := congrArg
alias gF := congrFun
alias mC := mul_comm
alias zM := zero_mul
alias m0 := mul_zero
alias aC := add_comm
alias iM := one_mul
alias m1 := mul_one
namespace OAI.LinearAlgebra.SpectralBooks

-- Source module: OAI.LinearAlgebra.SpectralBooks.Crossing

/-
# Expanding a restriction of a power of a direct sum of wires

A wire is given by the sum of the coordinate basis tensors indexed by its possible
bit strings. Direct sum tags those basis tensors at every site, while tensor power
takes tuples of independently chosen basis tensors. We expand arbitrary local linear
images of these tensors into an ordinary sum of networks with the same output legs.
-/

namespace Crossing

variable {I : Type*} [FT I] {F : Type*} [CS F]

/-- An ordered description of an unoriented wire between distinct sites. -/
structure Wire (I : Type*) where
  left : I
  right : I
  distinct : left ≠ right
  width : ℕ

/-- A local index has one bit per wire bit at an endpoint and no bits elsewhere. -/
abbrev Wire.Leg (e : Wire I) (i : I) :=
  {_t : Fn e.width // i = e.left ∨ i = e.right} → Bool

/-- Coefficients of a tensor presented as a finite sum of coordinate basis tensors. -/
def basisTensor {A : I → Type*} {S : Type*} [FT S]
    (term : S → ∀ i, A i) (x : ∀ i, A i) : F :=
  ∑ s, if x = term s then 1 else 0

/-- The matrix-coefficient definition of restriction by local linear maps. -/
def IsRestriction {A B : I → Type*} [∀ i, FT (A i)]
    (X : (∀ i, B i) → F) (Y : (∀ i, A i) → F) : Prop :=
  ∃ M : ∀ i, B i → A i → F, ∀ x,
    X x = ∑ a, Y a * ∏ i, M i (x i) (a i)

/-- Applying matrices to a sum of basis tensors sums the transformed pure tensors. -/
lemma restriction_basisTensor_iff {A B : I → Type*} [∀ i, FT (A i)]
    {S : Type*} [FT S] (term : S → ∀ i, A i) (X : (∀ i, B i) → F) :
    IsRestriction X (basisTensor term) ↔
      ∃ M : ∀ i, B i → A i → F, ∀ x, X x = ∑ s, ∏ i, M i (x i) (term s i) := by
  unfold IsRestriction basisTensor
  congr! 3 with M x
  simp_rw [sum_mul, ite_mul, iM, zM]
  rw [sum_comm]
  simp

end Crossing

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.Restriction

/-
# Composition and reindexing of tensor restrictions
-/

namespace SiteTensor

open Crossing

variable {I : Type*} [FT I] {F : Type*} [CS F]
  {A B C : I → Type*} [∀ i, FT (A i)]

/-- Relabeling the coordinate basis at each site gives a restriction. -/
lemma restrict_of_equiv {X : (∀ i, B i) → F} {Y : (∀ i, A i) → F}
    (e : ∀ i, B i ≃ A i) (h : ∀ x, X x = Y (λ i ↦ e i (x i))) :
    IsRestriction X Y := by
  refine ⟨λ i b a ↦ if a = e i b then 1 else 0, λ x ↦ ?_⟩
  rw [h x]
  simp_rw [pB]
  have heq (a : ∀ i, A i) : (∀ i, a i = e i (x i)) ↔ a = λ i ↦ e i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Identity matrices give the reflexive restriction. -/
lemma restrict_refl (X : (∀ i, A i) → F) : IsRestriction X X :=
  restrict_of_equiv (λ i ↦ eR (A i)) λ _ ↦ rfl

/-- Local matrix multiplication composes two restrictions. -/
lemma restrict_trans [∀ i, FT (B i)] {X : (∀ i, C i) → F}
    {Y : (∀ i, B i) → F} {Z : (∀ i, A i) → F}
    (hXY : IsRestriction X Y) (hYZ : IsRestriction Y Z) : IsRestriction X Z := by
  obtain ⟨M, hM⟩ := hXY
  obtain ⟨N, hN⟩ := hYZ
  refine ⟨λ i c a ↦ ∑ b, N i b a * M i c b, λ x ↦ ?_⟩
  rw [hM x]
  simp_rw [hN, sum_mul, Fintype.prod_sum, mul_sum, prod_mul_distrib,
    mA]
  exact sum_comm

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.Raw

/- # Finite coefficient tensors and local restriction

The coordinate type at each site is arbitrary and finite. Keeping the local
types in the format lets the tensor product use pairs of basis indices and the
direct sum use disjoint unions. Mutual restriction identifies changes of basis
and redundant local dimensions.
-/

namespace SiteTensor

universe v u w

/-- A finite local format, together with the tensor's coefficients. -/
structure Raw (I : Type u) (K : Type w) where
  Leg : I → Type v
  finL : ∀ i, FT (Leg i)
  cf : (∀ i, Leg i) → K

instance Raw.instFintypeLeg {I : Type u} {K : Type w} (X : Raw.{v} I K) (i : I) :
    FT (X.Leg i) := X.finL i

namespace Raw

variable {I : Type u} {K : Type w}

/-- Restriction by one matrix at each site, expressed in the chosen bases. -/
abbrev Restricts [FT I] [CS K] (X Y : Raw.{v} I K) :=
  Crossing.IsRestriction X.cf Y.cf

/-- The equivalence relation used to form the tensor semiring. -/
def Equivalent [FT I] [CS K] (X Y : Raw.{v} I K) : Prop :=
  X.Restricts Y ∧ Y.Restricts X

/-- Mutual restriction is a setoid by composition of local matrices. -/
def setoid (I : Type u) (K : Type w) [FT I] [CS K] : Setoid (Raw.{v} I K) where
  r := Equivalent
  iseqv := ⟨λ X ↦ ⟨restrict_refl X.cf, restrict_refl X.cf⟩,
    λ h ↦ And.symm h, λ h g ↦ ⟨restrict_trans h.1 g.1, restrict_trans g.2 h.2⟩⟩

/-- Relabeling each coordinate basis by a bijection preserves mutual restriction. -/
lemma reindex_equivalent [FT I] [CS K] {X Y : Raw.{v} I K}
    (e : ∀ i, X.Leg i ≃ Y.Leg i) (h : ∀ x, X.cf x = Y.cf (λ i ↦ e i (x i))) :
    X.Equivalent Y := by
  refine ⟨restrict_of_equiv e h, restrict_of_equiv (λ i ↦ (e i).symm) ?_⟩
  intro y
  simpa using (h (λ i ↦ (e i).symm (y i))).symm

/-- The empty local format represents the additive identity. -/
def zero (I : Type u) (K : Type w) [Zero K] : Raw.{v} I K :=
  ⟨λ _ ↦ PEmpty, λ _ ↦ inferInstance, λ _ ↦ 0⟩

/-- The scalar unit has one basis vector at each site. -/
def one (I : Type u) (K : Type w) [One K] : Raw.{v} I K :=
  ⟨λ _ ↦ PUnit, λ _ ↦ inferInstance, λ _ ↦ 1⟩

/-- Tensor multiplication groups the two local factors at each site. -/
def mul [Mul K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨λ i ↦ X.Leg i × Y.Leg i, λ _ ↦ inferInstance,
    λ x ↦ X.cf (λ i ↦ (x i).1) * Y.cf (λ i ↦ (x i).2)⟩

/-- The common-label diagonal, with one summand per label. -/
def diagonal (I : Type u) (K : Type w) (α : Type v) [FT α] [CS K] : Raw.{v} I K :=
  ⟨λ _ ↦ α, λ _ ↦ inferInstance, λ x ↦ ∑ a : α, if x = λ _ ↦ a then 1 else 0⟩

end Raw

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.Product

/-
# Products preserve tensor restriction

The site matrices for two restrictions act on paired basis indices by their
Kronecker products.
-/

namespace SiteTensor

variable {I F : Type*} [FT I] [CS F]
  {A B C D : I → Type*} [∀ i, FT (A i)] [∀ i, FT (B i)]

/-- The tensor product of two local restrictions is a local restriction. -/
lemma restrict_product
    {X : (∀ i, A i) → F} {Y : (∀ i, B i) → F}
    {X' : (∀ i, C i) → F} {Y' : (∀ i, D i) → F}
    (hX : Crossing.IsRestriction X' X) (hY : Crossing.IsRestriction Y' Y) :
    Crossing.IsRestriction
      (λ a : ∀ i, C i × D i => X' (λ i ↦ (a i).1) * Y' (λ i ↦ (a i).2))
      (λ a : ∀ i, A i × B i => X (λ i ↦ (a i).1) * Y (λ i ↦ (a i).2)) := by
  obtain ⟨M, hM⟩ := hX
  obtain ⟨N, hN⟩ := hY
  refine ⟨λ i x a ↦ M i x.1 a.1 * N i x.2 a.2, λ x ↦ ?_⟩
  dsimp
  rw [hM, hN, sum_mul_sum, ← Fintype.sum_prod_type']
  refine sE (aP I A B).symm _ _ λ a ↦ ?_
  simp only [prod_mul_distrib]
  ac_rfl

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.SumDef

/- # Direct sums in coordinates

The direct sum of tensors extends their coefficient functions by zero along the
two summand inclusions at every site and adds the resulting coefficients.
-/

namespace SiteTensor

variable {X Y Z K : Type*} [FT X]

/-- Push coefficients forward by summing on fibers. -/
def pushCoeff [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ x, if f x = y then T x else 0

/-- Successive pushes sum over the fibers of the composite. -/
lemma pushCoeff_comp [AddCommMonoid K] [FT Y]
    (g : Y → Z) (f : X → Y) (T : X → K) :
    pushCoeff g (pushCoeff f T) = pushCoeff (g ∘ f) T := by
  funext z
  unfold pushCoeff
  have hs (y : Y) : (if g y = z then ∑ x, if f x = y then T x else 0 else 0) =
      ∑ x, if g y = z then if f x = y then T x else 0 else 0 := by
    by_cases h : g y = z <;> simp [h]
  simp_rw [hs]
  rw [sum_comm]
  apply sC rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- Fiberwise summation preserves addition. -/
lemma pushCoeff_add [AddCommMonoid K] (f : X → Y) (T U : X → K) :
    pushCoeff f (T + U) = pushCoeff f T + pushCoeff f U := by
  funext y
  simp only [pushCoeff, Pi.add_apply, ← sum_add_distrib]
  apply sC rfl
  intro x _
  split <;> simp

/-- A bijection transports each coefficient to its new index. -/
lemma pushCoeff_equiv [AddCommMonoid K] (e : X ≃ Y) (T : X → K) (y : Y) :
    pushCoeff e T y = T (e.symm y) := by
  simp [pushCoeff, ← e.eq_symm_apply]

/-- Contracting a pushed tensor pulls the test coefficients back. -/
lemma sum_pushCoeff_mul [Semiring K] [FT Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, pushCoeff f T y * g y = ∑ x, T x * g (f x) := by
  simp only [pushCoeff, sum_mul, ite_mul, zM]
  rw [sum_comm]
  simp

variable {I : Type*} [FT I] {A B : I → Type*}
    [∀ i, FT (A i)] [∀ i, FT (B i)] [AddCommMonoid K]

/-- Block direct sum, with a copy of the summand label at every site. -/
def sumCoeff (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (y : ∀ i, A i ⊕ B i) : K :=
  pushCoeff (λ x i ↦ sL (x i)) T y + pushCoeff (λ x i ↦ sR (x i)) U y

/-- The all-left block carries the first tensor. -/
lemma sumCoeff_inl [InhP I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i) : sumCoeff T U (λ i ↦ sL (x i)) = T x := by
  have hl (y : ∀ i, A i) : (λ i ↦ (sL (y i) : A i ⊕ B i)) =
      (λ i ↦ sL (x i)) ↔ y = x := by
    simp [funext_iff]
  have hr (y : ∀ i, B i) : (λ i ↦ (sR (y i) : A i ⊕ B i)) ≠
      (λ i ↦ sL (x i)) := by
    intro h
    cases gF h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- The all-right block carries the second tensor. -/
lemma sumCoeff_inr [InhP I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, B i) : sumCoeff T U (λ i ↦ sR (x i)) = U x := by
  have hr (y : ∀ i, B i) : (λ i ↦ (sR (y i) : A i ⊕ B i)) =
      (λ i ↦ sR (x i)) ↔ y = x := by
    simp [funext_iff]
  have hl (y : ∀ i, A i) : (λ i ↦ (sL (y i) : A i ⊕ B i)) ≠
      (λ i ↦ sR (x i)) := by
    intro h
    cases gF h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- Every mixed block has zero coefficient. -/
lemma sumCoeff_mixed (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (y : ∀ i, A i ⊕ B i)
    (hl : ∀ x : ∀ i, A i, (λ i ↦ sL (x i)) ≠ y)
    (hr : ∀ x : ∀ i, B i, (λ i ↦ sR (x i)) ≠ y) :
    sumCoeff T U y = 0 := by
  simp [sumCoeff, pushCoeff, hl, hr]

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.Ops

/- # Direct sum of finite coefficient tensors -/

namespace SiteTensor.Raw

universe v u w

variable {I : Type u} {K : Type w} [FT I]

/-- The direct sum uses a disjoint union at every site. -/
def add [AddCommMonoid K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨λ i ↦ X.Leg i ⊕ Y.Leg i, λ _ ↦ inferInstance, sumCoeff X.cf Y.cf⟩

/-- Tensoring the local restricting maps restricts a product. -/
lemma mul_restricts [CS K] {X Y U V : Raw.{v} I K}
    (h : X.Restricts Y) (h' : U.Restricts V) : (X.mul U).Restricts (Y.mul V) :=
  restrict_product h h'

end SiteTensor.Raw

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.Quotient

/- # Tensor classes ordered by restriction

Mutual restriction identifies precisely those tensors with the same upper and lower
bounds in the local restriction preorder.
-/

namespace SiteTensor

universe v u w

/-- Finite site tensors up to mutual restriction. -/
def TensorClass (I : Type u) (K : Type w) [FT I] [CS K] :=
  Quotient (Raw.setoid.{v} I K)

variable {I : Type u} {K : Type w} [FT I] [CS K]

/-- Pass a coefficient tensor to its class under mutual restriction. -/
def ofRaw (X : Raw.{v} I K) : TensorClass.{v} I K :=
  Quotient.mk _ X

lemma ofRaw_eq_iff {X Y : Raw.{v} I K} :
    ofRaw X = ofRaw Y ↔ X.Equivalent Y := Quotient.eq

instance : LE (TensorClass.{v} I K) where
  le := Quotient.lift₂ Raw.Restricts λ _ _ _ _ hX hY ↦ propext
    ⟨λ h ↦ restrict_trans hX.2 (restrict_trans h hY.1),
     λ h ↦ restrict_trans hX.1 (restrict_trans h hY.2)⟩

instance : PartialOrder (TensorClass.{v} I K) where
  le_refl X := qI X λ x ↦ restrict_refl x.cf
  le_trans X Y Z := q3 X Y Z λ _ _ _ ↦ restrict_trans
  le_antisymm X Y := q2 X Y λ _ _ h g ↦ qS ⟨h, g⟩

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.Sum

/- # Direct sums preserve tensor restrictions -/

namespace SiteTensor

open Crossing

variable {I : Type*} [FT I] {K : Type*} [CS K]
  {A B C D : I → Type*} [∀ i, FT (A i)] [∀ i, FT (B i)]
    [∀ i, FT (C i)] [∀ i, FT (D i)]

omit [∀ i, FT (C i)] in
/-- Pushing output indices after a restriction sums the rows of each local matrix
over the corresponding fibers. -/
lemma pushCoeff_restriction {X : (∀ i, B i) → K} {T : (∀ i, A i) → K}
    (M : ∀ i, B i → A i → K)
    (hM : ∀ x, X x = ∑ a, T a * ∏ i, M i (x i) (a i))
    (f : ∀ i, B i → C i) (y : ∀ i, C i) :
    pushCoeff (λ x i ↦ f i (x i)) X y =
      ∑ a, T a * ∏ i, ∑ b, if f i b = y i then M i b (a i) else 0 := by
  simp only [Fintype.prod_sum, mul_sum, Fintype.prod_ite_zero, mul_ite, m0]
  rw [sum_comm]
  unfold pushCoeff
  refine sC rfl λ x _ ↦ ?_
  rw [hM x, funext_iff]
  split <;> simp [*]

/-- Apply the two given restrictions on their respective diagonal blocks. -/
lemma restrict_sum {X : (∀ i, B i) → K} {Y : (∀ i, D i) → K}
    {T : (∀ i, A i) → K} {U : (∀ i, C i) → K}
    (h : IsRestriction X T) (h' : IsRestriction Y U) :
    IsRestriction (sumCoeff X Y) (sumCoeff T U) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, hN⟩ := h'
  let L (i : I) : B i ⊕ D i → A i ⊕ C i → K
    | .inl b, .inl a => M i b a
    | .inr d, .inr c => N i d c
    | _, _ => 0
  refine ⟨L, λ y ↦ ?_⟩
  simp only [sumCoeff, add_mul, sum_add_distrib, sum_pushCoeff_mul]
  rw [pushCoeff_restriction M hM, pushCoeff_restriction N hN]
  congr 1
  · refine sC rfl λ a _ ↦ gA (T a * ·) ?_
    refine prod_congr rfl λ i _ ↦ ?_
    cases y i <;> simp [L]
  · refine sC rfl λ c _ ↦ gA (U c * ·) ?_
    refine prod_congr rfl λ i _ ↦ ?_
    cases y i <;> simp [L]

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.AddLaws

/-
# Relabeling laws for direct sums of site tensors
-/

namespace SiteTensor

variable {I K : Type*} [FT I] [AddCommMonoid K]
  {A B C : I → Type*} [∀ i, FT (A i)] [∀ i, FT (B i)] [∀ i, FT (C i)]

lemma pushCoeff_relabel {X Y Z : Type*} [FT X]
    (e : Y ≃ Z) (f : X → Y) (g : X → Z) (h : ∀ x, e (f x) = g x)
    (T : X → K) (y : Y) : pushCoeff f T y = pushCoeff g T (e y) := by
  unfold pushCoeff
  refine sC rfl λ x _ ↦ ?_
  rw [← h, e.injective.eq_iff]

lemma pushCoeff_add_apply {X Y : Type*} [FT X]
    (f : X → Y) (T U : X → K) (y : Y) :
    pushCoeff f (λ x ↦ T x + U x) y = pushCoeff f T y + pushCoeff f U y :=
  gF (pushCoeff_add f T U) y

/-- Interchanging the two summands interchanges their tags at every site. -/
lemma sumCoeff_comm (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i ⊕ B i) :
    sumCoeff T U x = sumCoeff U T (λ i ↦ Equiv.sumComm _ _ (x i)) := by
  let e := Equiv.piCongrRight λ i ↦ Equiv.sumComm (A i) (B i)
  unfold sumCoeff
  rw [aC]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (λ _ ↦ rfl) U x)
    (pushCoeff_relabel e _ _ (λ _ ↦ rfl) T x)

/-- Reassociating three direct summands reassociates their tags site by site. -/
lemma sumCoeff_assoc (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (V : (∀ i, C i) → K)
    (x : ∀ i, (A i ⊕ B i) ⊕ C i) :
    sumCoeff (sumCoeff T U) V x =
      sumCoeff T (sumCoeff U V) (λ i ↦ Equiv.sumAssoc _ _ _ (x i)) := by
  let e := Equiv.piCongrRight λ i ↦ Equiv.sumAssoc (A i) (B i) (C i)
  unfold sumCoeff
  simp_rw [pushCoeff_add_apply, pushCoeff_comp, aA]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (λ _ ↦ rfl) T x)
    (congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (λ _ ↦ rfl) U x)
      (pushCoeff_relabel e _ _ (λ _ ↦ rfl) V x))

/-- Adding the tensor with empty local bases on the right preserves coefficients. -/
lemma sumCoeff_zero [∀ i, IsEmpty (B i)] (T : (∀ i, A i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff T (0 : (∀ i, B i) → K) x = T (λ i ↦ Equiv.sumEmpty _ _ (x i)) := by
  let e := Equiv.piCongrRight λ i ↦ Equiv.sumEmpty (A i) (B i)
  unfold sumCoeff
  rw [pushCoeff_relabel e _ (eR _) (λ _ ↦ rfl) T, pushCoeff_equiv]
  simp only [pushCoeff, Pi.zero_apply, ite_self, sum_const_zero, add_zero]
  rfl

/-- Adding the tensor with empty local bases on the left preserves coefficients. -/
lemma zero_sumCoeff [∀ i, IsEmpty (A i)] (U : (∀ i, B i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff (0 : (∀ i, A i) → K) U x = U (λ i ↦ Equiv.emptySum _ _ (x i)) := by
  rw [sumCoeff_comm, sumCoeff_zero]
  rfl

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.MulLaws

/- # Multiplication laws for finite tensors up to mutual restriction -/

namespace SiteTensor.Raw

variable {I K : Type*} [FT I] [CS K]

/-- The tensor product is associative after relabeling the paired bases. -/
lemma mul_assoc_equivalent (X Y Z : Raw I K) :
    ((X.mul Y).mul Z).Equivalent (X.mul (Y.mul Z)) := by
  apply reindex_equivalent (λ _ ↦ Equiv.prodAssoc _ _ _)
  intro x
  apply mA

/-- Swapping the local product factors commutes the tensor product. -/
lemma mul_comm_equivalent (X Y : Raw I K) :
    (X.mul Y).Equivalent (Y.mul X) := by
  apply reindex_equivalent (λ _ ↦ Equiv.prodComm _ _)
  intro x
  apply mC

/-- Dropping the singleton basis index identifies a unit product with its other factor. -/
lemma one_mul_equivalent (X : Raw I K) : ((one I K).mul X).Equivalent X := by
  apply reindex_equivalent (λ _ ↦ Equiv.punitProd _)
  intro x
  apply iM

/-- Tensoring with the empty tensor gives an empty basis at each site. -/
lemma zero_mul_equivalent [InhP I] (X : Raw I K) :
    ((zero I K).mul X).Equivalent (zero I K) := by
  apply reindex_equivalent (λ _ ↦ Equiv.pemptyProd _)
  intro x
  exact (x (Classical.arbitrary I)).1.elim

end SiteTensor.Raw

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.Distrib

/- # Tensor product distributes over the direct sum

The relabeling at each site sends a paired index with a left (respectively,
right) tag to a left (respectively, right) tagged pair. All sites must choose
the same tag for a coefficient of the direct sum to contribute.
-/

namespace SiteTensor

variable {I K : Type*} [FT I] [InhP I] [CS K]
  {A B C : I → Type*} [∀ i, FT (A i)] [∀ i, FT (B i)] [∀ i, FT (C i)]

/-- Left distributivity of the coefficient tensor product over the direct
sum, up to the canonical relabeling at each site. -/
lemma sumCoeff_product_distrib (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (V : (∀ i, C i) → K) (x : ∀ i, A i × (B i ⊕ C i)) :
    T (λ i ↦ (x i).1) * sumCoeff U V (λ i ↦ (x i).2) =
      sumCoeff (λ y : ∀ i, A i × B i => T (λ i ↦ (y i).1) * U (λ i ↦ (y i).2))
        (λ y : ∀ i, A i × C i => T (λ i ↦ (y i).1) * V (λ i ↦ (y i).2))
        (λ i ↦ psD _ _ _ (x i)) := by
  let u (i : I) := (x i).1
  let v (i : I) := (x i).2
  change T u * sumCoeff U V v = sumCoeff _ _ (λ i ↦ psD _ _ _ (u i, v i))
  generalize v = w
  by_cases hl : ∃ y : ∀ i, B i, (λ i ↦ sL (y i)) = w
  · obtain ⟨y, rfl⟩ := hl
    simp only [Equiv.prodSumDistrib_apply_left, sumCoeff_inl]
  by_cases hr : ∃ y : ∀ i, C i, (λ i ↦ sR (y i)) = w
  · obtain ⟨y, rfl⟩ := hr
    simp only [Equiv.prodSumDistrib_apply_right, sumCoeff_inr]
  have hleft (z : ∀ i, A i × B i) :
      (λ i ↦ sL (z i)) ≠ (λ i ↦ psD _ _ _ (u i, w i)) := by
    intro eq
    refine hl ⟨λ i ↦ (z i).2, funext λ i ↦ ?_⟩
    have h := gA (λ t ↦ ((psD (A i) (B i) (C i)).symm t).2)
      (gF eq i)
    simpa using h
  have hright (z : ∀ i, A i × C i) :
      (λ i ↦ sR (z i)) ≠ (λ i ↦ psD _ _ _ (u i, w i)) := by
    intro eq
    refine hr ⟨λ i ↦ (z i).2, funext λ i ↦ ?_⟩
    have h := gA (λ t ↦ ((psD (A i) (B i) (C i)).symm t).2)
      (gF eq i)
    simpa using h
  rw [sumCoeff_mixed _ _ _ (not_exists.mp hl) (not_exists.mp hr),
    sumCoeff_mixed _ _ _ hleft hright, m0]

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.TensorSemiring

/- # The semiring of tensors up to mutual restriction

The sites, coefficient semiring, and finite coordinate spaces at each site
are arbitrary. Addition is the block direct sum and multiplication is the
tensor product grouped at each site. Both operations preserve local restriction.
-/

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [FT I] [CS K]

instance : Add (TensorClass.{v} I K) where
  add := Quotient.map₂ Raw.add λ _ _ h _ _ g ↦
    ⟨restrict_sum h.1 g.1, restrict_sum h.2 g.2⟩

instance : Mul (TensorClass.{v} I K) where
  mul := Quotient.map₂ Raw.mul λ _ _ h _ _ g ↦
    ⟨Raw.mul_restricts h.1 g.1, Raw.mul_restricts h.2 g.2⟩

instance : Zero (TensorClass.{v} I K) := ⟨ofRaw (Raw.zero I K)⟩
instance : One (TensorClass.{v} I K) := ⟨ofRaw (Raw.one I K)⟩

lemma ofRaw_add (X Y : Raw.{v} I K) : ofRaw (X.add Y) = ofRaw X + ofRaw Y := rfl

lemma ofRaw_mul (X Y : Raw.{v} I K) : ofRaw (X.mul Y) = ofRaw X * ofRaw Y := rfl

lemma ofRaw_zero : ofRaw (Raw.zero.{v} I K) = 0 := rfl

lemma ofRaw_one : ofRaw (Raw.one.{v} I K) = 1 := rfl

lemma class_add_comm (X Y : TensorClass.{v} I K) : X + Y = Y + X :=
  q2 X Y λ x y ↦ qS <|
    Raw.reindex_equivalent (λ _ ↦ Equiv.sumComm _ _) (sumCoeff_comm x.cf y.cf)

lemma class_zero_add (X : TensorClass.{v} I K) : 0 + X = X := by
  let (i : I) : IsEmpty ((Raw.zero.{v} I K).Leg i) := inferInstanceAs (IsEmpty PEmpty)
  exact
  qI X λ x ↦ qS <|
    Raw.reindex_equivalent (λ _ ↦ Equiv.emptySum _ _) (zero_sumCoeff x.cf)

lemma class_mul_comm (X Y : TensorClass.{v} I K) : X * Y = Y * X :=
  q2 X Y λ x y ↦ qS (x.mul_comm_equivalent y)

lemma class_one_mul (X : TensorClass.{v} I K) : 1 * X = X :=
  qI X λ x ↦ qS (x.one_mul_equivalent)

variable [InhP I]

lemma class_zero_mul (X : TensorClass.{v} I K) : 0 * X = 0 :=
  qI X λ x ↦ qS (x.zero_mul_equivalent)

lemma class_left_distrib (X Y Z : TensorClass.{v} I K) :
    X * (Y + Z) = X * Y + X * Z :=
  q3 X Y Z λ x y z ↦ qS <|
    Raw.reindex_equivalent (λ _ ↦ psD _ _ _)
      (sumCoeff_product_distrib x.cf y.cf z.cf)

/-- The restriction classes form the tensor semiring of the manuscript. -/
instance : CS (TensorClass.{v} I K) where
  add_assoc X Y Z := q3 X Y Z λ x y z ↦ qS <|
    Raw.reindex_equivalent (λ _ ↦ Equiv.sumAssoc _ _ _) (sumCoeff_assoc x.cf y.cf z.cf)
  add_comm := class_add_comm
  zero_add := class_zero_add
  add_zero X := (class_add_comm X 0).trans (class_zero_add X)
  nsmul := nsmulRec
  mul_assoc X Y Z := q3 X Y Z λ x y z ↦
    qS (x.mul_assoc_equivalent y z)
  mul_comm := class_mul_comm
  one_mul := class_one_mul
  mul_one X := (class_mul_comm X 1).trans (class_one_mul X)
  zero_mul := class_zero_mul
  mul_zero X := (class_mul_comm X 0).trans (class_zero_mul X)
  left_distrib := class_left_distrib
  right_distrib X Y Z := by rw [class_mul_comm, class_left_distrib, class_mul_comm Z X, class_mul_comm Z Y]

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.MaskDiagonal

/- # Common-label diagonals in a fixed space of sites

On the support a local basis index is a label. Off the support the local
space has one basis index. The type of functions from the membership
proposition implements both cases in one coordinate format.
-/

namespace SiteTensor

variable {I : Type*} [FT I]

abbrev MaskLeg (S : FS I) (α : Type) (i : I) := i ∈ S → α

/-- A partial diagonal in the ambient site set `I`. -/
def Raw.maskDiagonal (K : Type*) [Fld K] (S : FS I) (α : Type) [FT α] :
    Raw.{0} I K :=
  ⟨MaskLeg S α, λ _ ↦ Fintype.ofFinite _, Crossing.basisTensor (λ (a : α) i (_ : i ∈ S) ↦ a)⟩

/-- Pairing independent terms in two basis presentations is multiplication
in the tensor semiring, up to the indicated local changes of coordinates. -/
lemma basisTensor_paired_eq_mul {K : Type*} [Fld K]
    {A B C : I → Type} [∀ i, FT (A i)] [∀ i, FT (B i)] [∀ i, FT (C i)]
    {J L : Type} [FT J] [FT L] (a : J → ∀ i, A i) (b : L → ∀ i, B i)
    (c : J × L → ∀ i, C i) (e : ∀ i, C i ≃ A i × B i)
    (h : ∀ s t i, e i (c (s,t) i) = (a s i, b t i)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (I := I) (K := K) ⟨A, inferInstance, Crossing.basisTensor a⟩ *
        ofRaw (I := I) (K := K) ⟨B, inferInstance, Crossing.basisTensor b⟩ := by
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent e
  intro x
  change Crossing.basisTensor c x = Crossing.basisTensor a (λ i ↦ (e i (x i)).1) *
    Crossing.basisTensor b (λ i ↦ (e i (x i)).2)
  simp only [Crossing.basisTensor, sPT, sum_mul_sum]
  apply sC rfl
  intro s _
  apply sC rfl
  intro t _
  have heq : x = c (s, t) ↔ ((λ i ↦ (e i (x i)).1) = a s ∧
      (λ i ↦ (e i (x i)).2) = b t) := by
    constructor
    · rintro rfl
      exact ⟨funext λ i ↦ gA Prod.fst (h s t i), funext λ i ↦ gA Prod.snd (h s t i)⟩
    · rintro ⟨ha,hb⟩
      funext i
      exact (e i).injective ((Prod.ext (gF ha i) (gF hb i)).trans (h s t i).symm)
  by_cases ha : (λ i ↦ (e i (x i)).1) = a s <;> simp [heq, ha]

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.PolynomialOverhead
section

/- # Removing polynomial overheads from tensor-power inequalities -/

open Filter
open scoped Topology NNReal

/-- A uniformly bounded error between all natural multiples forces equality. -/
lemma eq_of_nat_mul_close {a b C : ℝ}
    (h : ∀ m : ℕ, |(m : ℝ) * (a - b)| ≤ C) : a = b := by
  by_contra hab
  obtain ⟨m, hm⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.2 hab)) C
  rw [nsmul_eq_mul] at hm
  have hbd := h m
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hbd
  exact hm.not_ge hbd

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.DimensionLaw
section

/- # Logarithmic dependence on wire dimension

Restricting a wire to fewer labels is monotone, and tensoring wires multiplies
the number of labels. Comparing powers with consecutive powers of two then
determines every positive-dimensional value from the binary wire.
-/

/-- Every nondecreasing wire price that adds on products of positive dimensions
equals its binary price times the logarithm of the dimension. -/
lemma dimension_price_eq_logb {p : ℕ → ℝ} (hmn : ∀ i j, 0 < i → i ≤ j → p i ≤ p j)
    (hone : p 1 = 0) (hmul : ∀ i j, 0 < i → 0 < j → p (i * j) = p i + p j)
    {q : ℕ} (hq : 0 < q) : p q = p 2 * lb 2 q := by
  have hp (i : ℕ) (hi : 0 < i) (n : ℕ) : p (i ^ n) = n * p i := by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ, hmul _ _ (pow_pos hi _) hi, ih, Nat.cast_succ, add_mul, iM]
  have hp2 : 0 ≤ p 2 := by simpa [hone] using hmn 1 2 (by decide) (by decide)
  have happrox (k : ℕ) : k * p q ≤ k * (p 2 * lb 2 q) + p 2 ∧
      k * (p 2 * lb 2 q) ≤ k * p q + p 2 := by
    let b := Nat.log 2 (q ^ k)
    have hlo : 2 ^ b ≤ q ^ k := Nat.pow_log_le_self _ (pow_pos hq _).ne'
    have hhi : q ^ k ≤ 2 ^ (b + 1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hplo := hmn _ _ (pow_pos (by decide : 0 < 2) _) hlo
    have hphi := hmn _ _ (pow_pos hq _) hhi
    rw [hp _ (by decide) _, hp _ hq _] at hplo
    rw [hp _ hq _, hp _ (by decide) _, Nat.cast_add_one] at hphi
    have hl := lbM (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ b) (by exact_mod_cast hlo : (2 : ℝ)^b ≤ (q : ℝ)^k)
    have hu := lbM (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (q : ℝ)^k) (by exact_mod_cast hhi : (q : ℝ)^k ≤ (2 : ℝ)^(b+1))
    simp only [Real.logb_pow, lbI (by norm_num : (1 : ℝ) < 2),
      Nat.cast_add_one, m1] at hl hu
    constructor <;> nlinarith only [hphi, hplo, mul_le_mul_of_nonneg_left hl hp2,
      mul_le_mul_of_nonneg_left hu hp2]
  apply eq_of_nat_mul_close (C := p 2)
  intro k
  rw [abs_le, mul_sub]
  obtain ⟨hu, hl⟩ := happrox k
  constructor <;> linarith

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.NatSpectralExponent
section

/- # Natural diagonal evaluations

Monotonicity on positive integer diagonals and multiplicativity force their
evaluation to be a single power, determined by the binary diagonal.
-/

open Real
open scoped NNReal

variable {A : Type*} [Semiring A] (v : A →* ℝ≥0)
  (hmn : ∀ {a b : ℕ}, 0 < a → a ≤ b → v (a : A) ≤ v (b : A))

include hmn in
lemma spectral_natCast_one_le (n : ℕ) (hn : 0 < n) : 1 ≤ v (n : A) := by
  simpa using hmn (a := 1) (b := n) (by decide) hn

include hmn in
lemma spectral_natCast_logb_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    logb 2 (v (a : A)) ≤ logb 2 (v (b : A)) :=
  logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast zero_lt_one.trans_le (spectral_natCast_one_le v hmn a ha))
    (by exact_mod_cast hmn ha hab)

include hmn in
/-- The logarithmic price of the `n`-diagonal is the binary price times
`log₂ n`. -/
lemma spectral_natCast_logb (n : ℕ) (hn : 0 < n) :
    logb 2 (v (n : A)) = logb 2 (v (2 : A)) * logb 2 n := by
  refine dimension_price_eq_logb (p := λ i ↦ logb 2 (v (i : A)))
    (λ _ _ ↦ spectral_natCast_logb_mono v hmn) (by simp) ?_ hn
  intro i j hi hj
  have hpos {k : ℕ} (hk : 0 < k) : (v (k : A) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (spectral_natCast_one_le v hmn k hk)).ne'
  rw [nM, map_mul, NNReal.coe_mul, logb_mul (hpos hi) (hpos hj)]

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.Spectrum
section

/-
# Compactness of the normalized spectrum

The direct sum and tensor product of restriction classes give a semiring. It suffices here that
each class is a restriction of a natural number, represented by a diagonal tensor. We view a
point as a function into the nonnegative reals with the topology of pointwise convergence.
-/

open Set NNReal

variable {S : Type*} [Semiring S]

/-- Normalized restriction-monotone semiring homomorphisms, as their pointwise evaluations. -/
def normalizedSpectrum (restricts : S → S → Prop) : Set (S → ℝ≥0) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    (∀ x y, f (x * y) = f x * f y) ∧ ∀ x y, restricts x y → f x ≤ f y}

/-- A spectral point preserves the semiring operations. -/
def normalizedSpectrum.toRingHom {restricts : S → S → Prop}
    (f : normalizedSpectrum restricts) : S →+* ℝ≥0 where
  toFun := f.1
  map_zero' := f.2.1
  map_one' := f.2.2.1
  map_add' := f.2.2.2.1
  map_mul' := f.2.2.2.2.1

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.PriceSelection
section

/-
# Doubling via the normalized spectrum

The rank bound makes the space of normalized spectral points compact. On the
multiplicative monoid of nonzero tensors, taking logarithms gives additive
real-valued maps. The subsequent selection argument uses the restriction
expansion from strict comparison and the permutation-stretch estimate.
-/

open scoped NNReal

variable {A : Type*} [CS A] {res : A → A → Prop}

/-- The log price is nonnegative because every nonzero tensor restricts to the unit. -/
lemma one_le_spectral_value (f : normalizedSpectrum res) {t : A} (ht : res 1 t) :
    1 ≤ f.val t := by
  simpa only [f.property.2.1] using f.property.2.2.2.2 1 t ht

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteSpectrum
section

/-
# Finite-party diagonal bounds and simultaneous extension constraints

Each coordinate tensor is a restriction of the full diagonal indexed by its
coordinate positions. Conversely a nonzero coefficient supplies a restriction
to the scalar unit. The resulting bounds give compactness for spectral
evaluations, which lets the old tensor prices in a site extension be prescribed
simultaneously once every finite list can be matched.
-/

open scoped BigOperators Classical NNReal

namespace Crossing

variable {I K : Type*} [FT I] [InhP I] [Fld K]
  {B : I → Type*} [∀ i, FT (B i)]

/-- A single nonzero coefficient makes the scalar unit a local linear image. -/
lemma unit_restricts_of_nonzero {T : (∀ i, B i) → K} (h : T ≠ 0) :
    IsRestriction (λ _ : I → PUnit ↦ (1 : K)) T := by
  obtain ⟨a, ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! hn
    exact h (funext hn)
  let o : I := pC inferInstance
  let M (i : I) (_ : PUnit) (b : B i) : K :=
    (if b = a i then 1 else 0) * (if i = o then (T a)⁻¹ else 1)
  refine ⟨M, λ _ ↦ ?_⟩
  have hprod (b : ∀ i, B i) :
      (∏ i, M i PUnit.unit (b i)) = if b = a then (T a)⁻¹ else 0 := by
    simp only [M, prod_mul_distrib, pB, ← funext_iff]
    simp
  simp [hprod, mul_ite, ha]

end Crossing

namespace SiteTensor.Raw

universe v

/-- Conversely the multiplicative unit is a restriction of every nonzero tensor. -/
lemma one_restricts_of_nonzero {I : Type*} [FT I] [InhP I]
    {K : Type*} [Fld K] (X : Raw.{v} I K) (h : X.cf ≠ 0) :
    (one I K).Restricts X :=
  Crossing.unit_restricts_of_nonzero h

end SiteTensor.Raw

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nonzero

/- # Nonzero tensors up to restriction -/

namespace SiteTensor

universe v u w

variable {I : Type u} [FT I] {K : Type w}
  [CS K]

/-- A tensor represents zero precisely when every coefficient vanishes. -/
lemma ofRaw_eq_zero_iff (X : Raw.{v} I K) : ofRaw X = 0 ↔ X.cf = 0 := by
  change ofRaw X = ofRaw (Raw.zero I K) ↔ _
  rw [ofRaw_eq_iff]
  constructor
  · rintro ⟨⟨M, hM⟩, _⟩
    funext x
    simpa [Raw.zero] using hM x
  · intro h
    constructor
    · refine ⟨λ _ _ _ ↦ 0, λ x ↦ ?_⟩
      simp [Raw.zero, h]
    · refine ⟨λ _ _ _ ↦ 0, λ y ↦ ?_⟩
      simp [Raw.zero, h]

instance [InhP I] [Nontrivial K] : Nontrivial (TensorClass.{v} I K) := by
  refine ⟨⟨1, 0, λ h ↦ ?_⟩⟩
  have h' := (ofRaw_eq_zero_iff (Raw.one.{v} I K)).mp h
  exact one_ne_zero (gF h' (λ _ ↦ PUnit.unit))

instance [InhP I] [NoZeroDivisors K] : NoZeroDivisors (TensorClass.{v} I K) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} := by
    induction a using qI with | h X =>
    induction b using qI with | h Y =>
    change ofRaw (X.mul Y) = 0 → ofRaw X = 0 ∨ ofRaw Y = 0
    simp only [ofRaw_eq_zero_iff]
    intro h
    by_cases hX : X.cf = 0
    · exact Or.inl hX
    · apply Or.inr
      obtain ⟨x, hx⟩ : ∃ x, X.cf x ≠ 0 := by
        by_contra! h0
        exact hX (funext h0)
      funext y
      exact (mul_eq_zero.1 (gF h (λ i ↦ (x i, y i)))).resolve_left hx

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.RawLogPrice
section

/-
# Scaled logarithmic prices on finite-site tensor classes

A nonzero field tensor restricts to the scalar unit, so every normalized point takes
values in `{0} ∪ [1,∞)`. Lean's convention `log 0 = 0` therefore extends a log
price monotonically to the zero tensor.
-/

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [FT I] [InhP I] [Fld K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))

/-- The price of a raw tensor at a normalized spectral point and a common scale. -/
def rawLogPrice (c : ℝ) (X : Raw.{v} I K) : ℝ :=
  c * lb 2 (φ.val (ofRaw X) : ℝ)

/-- The positivity needed when taking the logarithm of a nonzero tensor. -/
lemma one_le_raw_spectralValue (X : Raw.{v} I K) (h : X.cf ≠ 0) :
    1 ≤ φ.val (ofRaw X) :=
  one_le_spectral_value φ (X.one_restricts_of_nonzero h)

/-- The zero tensor has price zero. -/
lemma rawLogPrice_zero (c : ℝ) (X : Raw.{v} I K) (h : X.cf = 0) :
    rawLogPrice φ c X = 0 := by
  simp [rawLogPrice, (ofRaw_eq_zero_iff X).mpr h, φ.property.1]

/-- At a nonnegative scale every tensor has nonnegative price. -/
lemma rawLogPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (X : Raw.{v} I K) :
    0 ≤ rawLogPrice φ c X := by
  by_cases h : X.cf = 0
  · rw [rawLogPrice_zero φ c X h]
  · apply mul_nonneg hc (Real.logb_nonneg (by norm_num) _)
    exact_mod_cast one_le_raw_spectralValue φ X h

/-- Scaled log price respects the actual local-matrix restriction preorder,
including when a restriction annihilates the input. -/
lemma rawLogPrice_mono {c : ℝ} (hc : 0 ≤ c) {X Y : Raw.{v} I K}
    (h : X.Restricts Y) : rawLogPrice φ c X ≤ rawLogPrice φ c Y := by
  by_cases hX : X.cf = 0
  · rw [rawLogPrice_zero φ c X hX]
    exact rawLogPrice_nonneg φ hc _
  · apply mul_le_mul_of_nonneg_left _ hc
    apply lbM (by norm_num)
    · exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
    · exact_mod_cast φ.property.2.2.2.2 (ofRaw X) (ofRaw Y) h

/-- Multiplicativity of a normalized point gives additivity of price on nonzero
tensor factors. -/
lemma rawLogPrice_mul (c : ℝ) (X Y : Raw.{v} I K)
    (hX : X.cf ≠ 0) (hY : Y.cf ≠ 0) :
    rawLogPrice φ c (X.mul Y) = rawLogPrice φ c X + rawLogPrice φ c Y := by
  have pos (T : Raw.{v} I K) (h : T.cf ≠ 0) : (φ.val (ofRaw T) : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (one_le_raw_spectralValue φ T h)).ne'
  simp only [rawLogPrice, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul,
    lM (pos X hX) (pos Y hY), mul_add]

end SiteTensor

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.MaskDiagonalPrice

/- # Prices of partial diagonals on a fixed set of sites

The same spectral point evaluates all the partial diagonals. Their positive
label dimensions form a monotone multiplicative family, so its entire
logarithmic price law is determined by the binary label.
-/

namespace SiteTensor

open scoped Classical NNReal

variable {I K : Type*} [FT I] [DEq I] [Fld K]

/-- A partial diagonal coefficient tests consistency with any specified occupied site. -/
lemma Raw.maskDiagonal_coeff_at (S : FS I) {i₀ : I} (hi₀ : i₀ ∈ S)
    {α : Type} [FT α] (x : ∀ i, MaskLeg S α i) :
    (Raw.maskDiagonal K S α).cf x = if ∀ (i : I) (hi : i ∈ S), x i hi = x i₀ hi₀ then 1 else 0 := by
  unfold Raw.maskDiagonal Crossing.basisTensor
  dsimp only
  rw [sum_eq_single (x i₀ hi₀)]
  · simp only [funext_iff]
  · intro a _ hne
    exact if_neg λ ha ↦ hne (gF (gF ha i₀) hi₀).symm
  · simp

omit [DEq I] in
/-- Selecting one input coefficient at each output basis index is a local restriction. -/
lemma Raw.restrict_by_read {X Y : Raw.{0} I K} (g : ∀ i, X.Leg i → Y.Leg i)
    (hcoeff : ∀ x, X.cf x = Y.cf (λ i ↦ g i (x i))) : X.Restricts Y := by
  refine ⟨λ i x y ↦ if y = g i x then 1 else 0, λ x ↦ ?_⟩
  rw [hcoeff x]
  simp_rw [pB]
  have heq (y : ∀ i, Y.Leg i) : (∀ i, y i = g i (x i)) ↔ y = λ i ↦ g i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Projecting the labels at all occupied sites realizes embeddings of label sets. -/
lemma Raw.maskDiagonal_restricts_of_embedding (S : FS I) (hS : S.Nonempty)
    {α β : Type} [FT α] [FT β] (e : α ↪ β) :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K S β) := by
  obtain ⟨i₀, hi₀⟩ := hS
  let g (i : I) (x : MaskLeg S α i) : MaskLeg S β i := λ hi ↦ e (x hi)
  apply Raw.restrict_by_read (X := Raw.maskDiagonal K S α) (Y := Raw.maskDiagonal K S β) g
  intro x
  calc
    _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi₀ x
    _ = _ := ?_
    _ = _ := (Raw.maskDiagonal_coeff_at (K := K) S hi₀ (λ i ↦ g i (x i))).symm
  simp [g]

lemma ofRaw_maskDiagonal_equiv (S : FS I) (hS : S.Nonempty)
    {α β : Type} [FT α] [FT β] (e : α ≃ β) :
    ofRaw (Raw.maskDiagonal K S α) = ofRaw (Raw.maskDiagonal K S β) :=
  ofRaw_eq_iff.mpr ⟨Raw.maskDiagonal_restricts_of_embedding S hS e.toEmbedding,
    Raw.maskDiagonal_restricts_of_embedding S hS e.symm.toEmbedding⟩

omit [DEq I] in
/-- Multiplicativity in the dimension, using independent pairs of labels. -/
lemma ofRaw_maskDiagonal_prod (S : FS I) (α β : Type) [FT α] [FT β] :
    ofRaw (Raw.maskDiagonal K S (α × β)) =
      ofRaw (Raw.maskDiagonal K S α) * ofRaw (Raw.maskDiagonal K S β) := by
  let a (x : α) (i : I) (_ : i ∈ S) := x
  let b (x : β) (i : I) (_ : i ∈ S) := x
  let c (x : α × β) (i : I) (_ : i ∈ S) := x
  let e (i : I) : MaskLeg S (α × β) i ≃ MaskLeg S α i × MaskLeg S β i :=
    { toFun := λ f ↦ (λ j ↦ (f j).1, λ j ↦ (f j).2)
      invFun := λ f j ↦ (f.1 j, f.2 j)
      left_inv := λ _ ↦ rfl
      right_inv := λ _ ↦ rfl }
  let : ∀ i, FT (MaskLeg S α i) := (Raw.maskDiagonal K S α).finL
  let : ∀ i, FT (MaskLeg S β i) := (Raw.maskDiagonal K S β).finL
  let : ∀ i, FT (MaskLeg S (α × β) i) := (Raw.maskDiagonal K S (α × β)).finL
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S α) (B := MaskLeg S β)
    (C := MaskLeg S (α × β)) a b c e (λ _ _ _ ↦ rfl)

variable [InhP I]

/-- The natural label dimensions as a monoid homomorphism into tensor classes. -/
def maskDiagonalHom (K : Type*) [Fld K] (S : FS I) (hS : S.Nonempty) :
    ℕ →* TensorClass.{0} I K where
  toFun n := ofRaw (Raw.maskDiagonal K S (Fn n))
  map_one' := by
    obtain ⟨i, hi⟩ := hS
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (X := Raw.maskDiagonal K S (Fn 1)) (Y := Raw.one I K)
      (λ j ↦ Equiv.ofUnique (MaskLeg S (Fn 1) j) PUnit)
    intro x
    calc
      _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi x
      _ = _ := if_pos (λ _ _ ↦ uE (α := Fn 1) _ _)
  map_mul' n m := (ofRaw_maskDiagonal_equiv S hS finProdFinEquiv.symm).trans
    (ofRaw_maskDiagonal_prod S (Fn n) (Fn m))

/-- Increasing dimension gives a restriction comparison inside the fixed ambient format. -/
lemma maskDiagonalHom_mono (S : FS I) (hS : S.Nonempty) : Monotone (maskDiagonalHom K S hS) :=
  λ _ _ h ↦ Raw.maskDiagonal_restricts_of_embedding S hS (Fin.castLEEmb h)

/-- Exact base-two price of a common label on a nonempty support. -/
lemma maskDiagonal_log_price
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))
    (S : FS I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    lb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fn q))) : ℝ) =
      lb 2 (φ.val (ofRaw (Raw.maskDiagonal K S (Fn 2))) : ℝ) * lb 2 q := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (maskDiagonalHom K S hS)
  apply spectral_natCast_logb (A := ℕ) (v := v) _ q hq
  intro a b _ hab
  exact φ.property.2.2.2.2 _ _ (maskDiagonalHom_mono S hS hab)

omit [InhP I] in
/-- A partial diagonal on a nonempty support with at least one label is nonzero. -/
lemma Raw.maskDiagonal_ne_zero (S : FS I) (hS : S.Nonempty)
    (α : Type) [FT α] [InhP α] : (Raw.maskDiagonal K S α).cf ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  let a : α := pC inferInstance
  intro hzero
  have h := gF hzero (λ _ _ ↦ a)
  change (Raw.maskDiagonal K S α).cf (λ _ _ ↦ a) = 0 at h
  exact one_ne_zero (by simpa only [Raw.maskDiagonal_coeff_at (K := K) S hi (λ _ _ ↦ a),
    implies_true, ite_true] using h)

omit [InhP I] in
/-- Deleting occurrences of the common label is a local restriction. -/
lemma Raw.maskDiagonal_restricts_of_subset {S T : FS I} (h : S ⊆ T)
    (α : Type) [FT α] :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K T α) := by
  let c (a : α) (i : I) (_ : i ∈ T) := a
  let : ∀ i, FT (MaskLeg T α i) := (Raw.maskDiagonal K T α).finL
  apply (Crossing.restriction_basisTensor_iff (F := K) (A := MaskLeg T α) (B := MaskLeg S α)
    c (Raw.maskDiagonal K S α).cf).mpr
  refine ⟨λ i x y ↦ if x = (λ hi ↦ y (h hi)) then 1 else 0, λ x ↦ ?_⟩
  simp only [Raw.maskDiagonal, Crossing.basisTensor, pB, c, funext_iff]

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

/-- The common binary label price at the chosen sites, evaluated at a single
ambient spectral point and scale. -/
def maskDiagonalPrice (c : ℝ) (S : FS I) : ℝ := rawLogPrice φ c (Raw.maskDiagonal K S (Fn 2))

lemma rawLogPrice_maskDiagonal (c : ℝ) (S : FS I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    rawLogPrice φ c (Raw.maskDiagonal K S (Fn q)) = maskDiagonalPrice φ c S * lb 2 q := by
  unfold maskDiagonalPrice rawLogPrice
  rw [maskDiagonal_log_price φ S hS hq, mA]

lemma maskDiagonalPrice_mono {c : ℝ} (hc : 0 ≤ c) : Monotone (maskDiagonalPrice φ c) :=
  λ _ _ h ↦ rawLogPrice_mono φ hc (Raw.maskDiagonal_restricts_of_subset h (Fn 2))

omit [DEq I] in
lemma maskDiagonalPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (S : FS I) :
    0 ≤ maskDiagonalPrice φ c S := rawLogPrice_nonneg φ hc _

end SiteTensor

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.DiagonalRaw

/- # Diagonal tensors and their direct sums -/

namespace SiteTensor.Raw

universe v
variable (I K : Type*) [FT I] [CS K]

/-- The common-label diagonal only depends on the label type up to equivalence. -/
lemma diagonal_equiv {α β : Type v} [FT α] [FT β] (e : α ≃ β) :
    (diagonal I K α).Equivalent (diagonal I K β) := by
  apply reindex_equivalent (λ _ ↦ e)
  intro (x : I → α)
  simp only [diagonal]
  refine sE e _ _ λ a ↦ ?_
  have h : (λ i ↦ e (x i)) = (λ _ ↦ e a) ↔ x = (λ _ ↦ a) := by
    simp [funext_iff]
  congr! 1
  exact h.symm

/-- The empty diagonal is the zero tensor. -/
lemma diagonal_empty_equivalent :
    (diagonal I K PEmpty.{v + 1}).Equivalent (zero I K) := by
  apply reindex_equivalent (λ _ ↦ eR _)
  intro x
  simp [diagonal]

/-- The one-label diagonal is the scalar unit. -/
lemma diagonal_unit_equivalent :
    (diagonal I K PUnit.{v + 1}).Equivalent (one I K) := by
  apply reindex_equivalent (X := diagonal I K _) (Y := one I K) (λ _ ↦ eR _)
  intro (x : I → PUnit.{v + 1})
  simp [diagonal, one, uE x (λ _ ↦ PUnit.unit)]

lemma push_constant_labels (α : Type v) [FT α] {Y : Type*}
    (f : (I → α) → Y) (y : Y) :
    pushCoeff f (diagonal I K α).cf y =
      ∑ a : α, if f (λ _ ↦ a) = y then 1 else 0 := by
  let c (a : α) : I → α := λ _ ↦ a
  have hc : (diagonal I K α).cf = pushCoeff c (λ _ ↦ 1) := by
    funext x
    apply sC rfl
    intro a _
    change (if x = c a then (1 : K) else 0) = (if c a = x then 1 else 0)
    congr! 1
    exact eq_comm
  rw [hc, pushCoeff_comp]
  rfl

/-- A direct sum of diagonals has all the labels of the disjoint union. -/
lemma diagonal_sum_equivalent (α β : Type v) [FT α] [FT β] :
    ((diagonal I K α).add (diagonal I K β)).Equivalent (diagonal I K (α ⊕ β)) := by
  apply reindex_equivalent (X := (diagonal I K α).add (diagonal I K β))
    (Y := diagonal I K (α ⊕ β)) (λ _ ↦ eR _)
  intro (x : I → α ⊕ β)
  let f (y : I → α) (i : I) : α ⊕ β := sL (y i)
  let g (y : I → β) (i : I) : α ⊕ β := sR (y i)
  change pushCoeff f (diagonal I K α).cf x +
    pushCoeff g (diagonal I K β).cf x = (diagonal I K (α ⊕ β)).cf x
  rw [push_constant_labels I K α, push_constant_labels I K β]
  simp only [diagonal, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) <;> apply sC rfl <;> intro a _ <;>
    congr! 1 <;> exact eq_comm

end SiteTensor.Raw

-- Source module: OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal

/- # Natural numbers in the tensor semiring -/

namespace SiteTensor

universe v
variable (I K : Type*) [FT I] [InhP I] [CS K]

/-- A natural number in the tensor semiring is the class of the common-label
diagonal of that size. -/
lemma ofRaw_diagonal_eq_natCast (α : Type v) [FT α] :
    ofRaw (Raw.diagonal I K α) = (fc α : TensorClass.{v} I K) := by
  refine Fintype.induction_empty_option (P := λ β _ ↦
    ofRaw (Raw.diagonal I K β) = (fc β : TensorClass.{v} I K)) ?_ ?_ ?_ α
  · intro β γ _ e ih
    let := Fintype.ofEquiv γ e.symm
    rw [← Fintype.card_congr e, ← ih]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_equiv I K e.symm)
  · rw [Fintype.card_pempty, Nat.cast_zero, ← ofRaw_zero]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_empty_equivalent I K)
  · intro β _ ih
    rw [Fintype.card_option, nA, nO, ← ih, ← ofRaw_one]
    have h := Raw.diagonal_equiv I K (Equiv.optionEquivSumPUnit.{v} β)
    rw [ofRaw_eq_iff.mpr h, ← ofRaw_eq_iff.mpr (Raw.diagonal_sum_equivalent I K β PUnit.{v + 1}),
      ofRaw_add, ofRaw_eq_iff.mpr (Raw.diagonal_unit_equivalent I K)]

lemma ofRaw_diagonal_fin_eq_natCast (n : ℕ) :
    ofRaw (Raw.diagonal I K (Fn n)) = (n : TensorClass.{0} I K) := by
  simpa only [cfN] using ofRaw_diagonal_eq_natCast I K (Fn n)

end SiteTensor

end OAI.LinearAlgebra.SpectralBooks

namespace OAI.Combinatorics.Sunflower

-- Source module: OAI.Combinatorics.Sunflower.Tensor
section

/-
# Coefficient calculus for simultaneous local maps

A local matrix is indexed by its output basis followed by its input basis.
The coefficient formulas retain the matrices, which allows each site to choose
its matrix as a function of a control.
-/

open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {S K : Type*} [FT S]
  {A B C D : S → Type*}

/-- Apply one local matrix at each site to a coefficient tensor. -/
def contract [CS K] [∀ i, FT (A i)]
    (M : ∀ i, B i → A i → K) (T : (∀ i, A i) → K) (x : ∀ i, B i) : K :=
  ∑ a, T a * ∏ i, M i (x i) (a i)

/-- Expand a tensor given as a sum of coordinate basis tensors before applying local matrices. -/
lemma contract_basisTensor [CS K] [∀ i, FT (A i)]
    {L : Type*} [FT L] (M : ∀ i, B i → A i → K) (f : L → ∀ i, A i) (x : ∀ i, B i) :
    contract M (Crossing.basisTensor f) x =
      ∑ l, ∏ i, M i (x i) (f l i) := by
  unfold contract Crossing.basisTensor
  simp_rw [sum_mul, ite_mul, iM, zM]
  rw [sum_comm]
  simp

/-- A common label is summed once, also when only a subset of the sites holds it. -/
lemma contract_maskDiagonal [Fld K] (P : FS S) (L : Type) [FT L]
    (M : ∀ i, B i → (Raw.maskDiagonal K P L).Leg i → K) (x : ∀ i, B i) :
    contract M (Raw.maskDiagonal K P L).cf x =
      ∑ l : L, ∏ i, M i (x i) (λ _ ↦ l) :=
  contract_basisTensor M (λ (l : L) _ _ => l) x

/-- Independent resources transform under the Kronecker products of their local matrices. -/
lemma contract_mul [CS K] [∀ i, FT (A i)] [∀ i, FT (C i)]
    (M : ∀ i, B i → A i → K) (N : ∀ i, D i → C i → K)
    (T : (∀ i, A i) → K) (U : (∀ i, C i) → K) (x : ∀ i, B i × D i) :
    contract (λ i (v : B i × D i) (a : A i × C i) => M i v.1 a.1 * N i v.2 a.2)
        (λ a ↦ T (λ i ↦ (a i).1) * U (λ i ↦ (a i).2)) x =
      contract M T (λ i ↦ (x i).1) * contract N U (λ i ↦ (x i).2) := by
  unfold contract
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  refine sE (aP S A C) _ _ λ a ↦ ?_
  simp only [prod_mul_distrib]
  ac_rfl

/-- Map each diagonal block into the same target and add its image. -/
lemma contract_addBlocks [CS K] [∀ i, FT (A i)] [∀ i, FT (B i)]
    (M : ∀ i, C i → A i → K) (N : ∀ i, C i → B i → K)
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    contract (λ i c ↦ Sum.elim (M i c) (N i c)) (sumCoeff T U) =
      contract M T + contract N U := by
  funext x
  simp only [contract, sumCoeff, add_mul, sum_add_distrib, sum_pushCoeff_mul,
    Pi.add_apply, Sum.elim_inl, Sum.elim_inr]

/-- Multiplying a single site's matrix by a scalar scales the output. -/
lemma contract_scaleAt [CS K] [∀ i, FT (A i)]
    (j : S) (z : K) (M : ∀ i, B i → A i → K) (T : (∀ i, A i) → K) (x : ∀ i, B i) :
    contract (λ i b a ↦ (if i = j then z else 1) * M i b a) T x = z * contract M T x := by
  simp only [contract, prod_mul_distrib, prod_ite_eq', mem_univ,
    ite_true, mul_sum]
  exact sC rfl λ _ _ ↦ by ac_rfl

/-- Subtract the second block by changing the sign at one site. -/
lemma contract_subBlocks [CommRing K] [∀ i, FT (A i)] [∀ i, FT (B i)]
    (j : S) (M : ∀ i, C i → A i → K) (N : ∀ i, C i → B i → K)
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (x : ∀ i, C i) :
    contract (λ i c ↦ Sum.elim (M i c) (λ b ↦ (if i = j then -1 else 1) * N i c b))
        (sumCoeff T U) x =
      contract M T x - contract N U x := by
  rw [contract_addBlocks, Pi.add_apply, contract_scaleAt]
  ring

end

-- Source module: OAI.Combinatorics.Sunflower.Control
section

/- A local matrix may be chosen by a symbol at the same site. A symbol carried
as a basis index can itself select such a matrix while being retained. -/

open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace Control

variable {I : Type*} {C D A B E : I → Type*}

/-- Local matrices indexed by classical controls, with output rows first. -/
abbrev Map (C A B : I → Type*) := ∀ i, C i → B i → A i → ℂ

/-- The coefficient obtained by applying the chosen local matrices. -/
def eval [FT I] [∀ i, FT (A i)] (M : Map C A B)
    (c : ∀ i, C i) (X : (∀ i, A i) → ℂ) (b : ∀ i, B i) : ℂ :=
  contract (λ i ↦ M i (c i)) X b

/-- Apply a function to each control before reading it. -/
def pre (f : ∀ i, D i → C i) (M : Map C A B) : Map D A B :=
  λ i d ↦ M i (f i d)

lemma eval_pre [FT I] [∀ i, FT (A i)]
    (f : ∀ i, D i → C i) (M : Map C A B) (d : ∀ i, D i)
    (X : (∀ i, A i) → ℂ) (b : ∀ i, B i) :
    eval (pre f M) d X b = eval M (λ i ↦ f i (d i)) X b := rfl

/-- The identity acts on every branch of the external control. -/
def idMap {C A : I → Type*} : Map C A A :=
  λ _ _ b a ↦ if a = b then 1 else 0

lemma eval_idMap [FT I] [∀ i, FT (A i)]
    (c : ∀ i, C i) (X : (∀ i, A i) → ℂ) (b : ∀ i, A i) :
    eval idMap c X b = X b := by
  simp [eval, contract, idMap, pB, ← funext_iff, mul_ite]

/-- Only the selected rows influence an output coefficient. -/
lemma eval_congr_at [FT I] [∀ i, FT (A i)]
    {M : Map C A B} {N : Map D A B} {c : ∀ i, C i} {d : ∀ i, D i}
    (X : (∀ i, A i) → ℂ) {b : ∀ i, B i}
    (h : ∀ i a, M i (c i) (b i) a = N i (d i) (b i) a) :
    eval M c X b = eval N d X b := by
  simp only [eval, contract, h]

/-- The output control index selects a block. Within each block the auxiliary
matrix can use both the external control and the retained basis label. -/
def retainMap (M : Map (λ i ↦ D i × C i) A B) :
    Map D (λ i ↦ C i × A i) (λ i ↦ C i × B i) :=
  λ i d y x ↦ if x.1 = y.1 then M i (d, y.1) y.2 x.2 else 0

/-- A block diagonal matrix acts on each slice with precisely its own controls.
The input tensor may correlate the retained labels with the auxiliary indices. -/
lemma eval_retainMap [FT I] [∀ i, FT (A i)] [∀ i, FT (C i)]
    (M : Map (λ i ↦ D i × C i) A B) (d : ∀ i, D i)
    (X : (∀ i, C i × A i) → ℂ) (y : ∀ i, C i × B i) :
    eval (retainMap M) d X y =
      eval M (λ i ↦ (d i, (y i).1))
        (λ a ↦ X (λ i ↦ ((y i).1, a i))) (λ i ↦ (y i).2) := by
  change (∑ x, X x * ∏ i, (if (x i).1 = (y i).1 then M i (d i, (y i).1) (y i).2 (x i).2 else 0)) = _
  let e := aP I C A
  calc
    _ = ∑ p : (∀ i, C i) × (∀ i, A i),
        X (λ i ↦ (p.1 i,p.2 i)) *
          ∏ i, (if p.1 i = (y i).1 then M i (d i,(y i).1) (y i).2 (p.2 i) else 0) :=
      sE e _ _ (λ _ ↦ rfl)
    _ = _ := by
      rw [sPT, sum_comm]
      simp_rw [Fintype.prod_ite_zero, ← funext_iff, mul_ite, m0]
      simp [eval, contract]

/-- Tensoring independent factors with the same controls. -/
def prodMap {A' B' : I → Type*} (M : Map C A B) (N : Map C A' B') :
    Map C (λ i ↦ A i × A' i) (λ i ↦ B i × B' i) :=
  λ i c y x ↦ M i c y.1 x.1 * N i c y.2 x.2

lemma eval_prodMap [FT I] {A' B' : I → Type*}
    [∀ i, FT (A i)] [∀ i, FT (A' i)]
    (M : Map C A B) (N : Map C A' B') (c : ∀ i, C i)
    (X : (∀ i, A i) → ℂ) (Y : (∀ i, A' i) → ℂ) (b : ∀ i, B i × B' i) :
    eval (prodMap M N) c (λ a ↦ X (λ i ↦ (a i).1) * Y (λ i ↦ (a i).2)) b =
      eval M c X (λ i ↦ (b i).1) * eval N c Y (λ i ↦ (b i).2) :=
  contract_mul (λ i ↦ M i (c i)) (λ i ↦ N i (c i)) X Y b

/-- The distinguished site's sign changes the second summand to its negative. -/
def diffMap {A' : I → Type*} (j : I) (M : Map C A B) (N : Map C A' B) :
    Map C (λ i ↦ A i ⊕ A' i) B :=
  λ i c b ↦ Sum.elim (M i c b) (λ a ↦ (if i = j then -1 else 1) * N i c b a)

lemma eval_diffMap [FT I] {A' : I → Type*}
    [∀ i, FT (A i)] [∀ i, FT (A' i)]
    (j : I) (M : Map C A B) (N : Map C A' B) (c : ∀ i, C i)
    (X : (∀ i, A i) → ℂ) (Y : (∀ i, A' i) → ℂ) (b : ∀ i, B i) :
    eval (diffMap j M N) c (sumCoeff X Y) b = eval M c X b - eval N c Y b :=
  contract_subBlocks j (λ i ↦ M i (c i)) (λ i ↦ N i (c i)) X Y b

end Control
end

-- Source module: OAI.Combinatorics.Sunflower.Basic
section

/- # Sunflowers in set families and in word families -/

variable {ι I α β : Type*}

/-- Every entry of the tuple has the same value. This includes the empty tuple. -/
def IsConstant (f : ι → β) : Prop :=
  ∀ i j, f i = f j

/-- One coordinate of a sunflower has either a common symbol or pairwise distinct symbols. -/
def Admissible (f : ι → β) : Prop :=
  IsConstant f ∨ iF f

/-- Each coordinate of the tuple of words is admissible. -/
def WordAdmissible (w : ι → I → β) : Prop :=
  ∀ c, Admissible (λ i ↦ w i c)

/-- Every admissible ordered tuple of words in the family repeats one word. -/
def WordFree (r : ℕ) (W : FS (I → β)) : Prop :=
  ∀ w : Fn r → I → β, (∀ i, w i ∈ W) → WordAdmissible w → IsConstant w

end

-- Source module: OAI.Combinatorics.Sunflower.Rules
section

/- # The two-anchor implication system -/

variable {G I α : Type*}

/-- Equality of the symbols on the two antecedents obliges the target to agree. -/
structure Rule (G : Type*) where
  left : G
  right : G
  target : G
  deriving DecidableEq, Fintype

def Rule.Holds (q : Rule G) (f : G → α) : Prop :=
  f q.left = f q.right → f q.left = f q.target

lemma Rule.not_holds_iff (q : Rule G) (f : G → α) :
    ¬ q.Holds f ↔ f q.left = f q.right ∧ f q.left ≠ f q.target := by
  simp [Rule.Holds]

/-- In the fourth rule each unordered pair of satellites occurs once. -/
inductive IsAnchorRule [LT G] (A B : G) : Rule G → Prop where
  | anchors (i : G) (hiA : i ≠ A) (hiB : i ≠ B) :
      IsAnchorRule A B ⟨A, B, i⟩
  | left (i : G) (hiA : i ≠ A) (hiB : i ≠ B) :
      IsAnchorRule A B ⟨A, i, B⟩
  | right (i : G) (hiA : i ≠ A) (hiB : i ≠ B) :
      IsAnchorRule A B ⟨B, i, A⟩
  | satellites (i j : G) (hiA : i ≠ A) (hiB : i ≠ B) (hjA : j ≠ A) (hjB : j ≠ B)
      (hij : i < j) : IsAnchorRule A B ⟨i, j, A⟩

lemma IsAnchorRule.distinct [Preorder G] {A B : G} {q : Rule G}
    (hq : IsAnchorRule A B q) (hAB : A ≠ B) :
    q.left ≠ q.right ∧ q.left ≠ q.target ∧ q.right ≠ q.target := by
  cases hq with
  | anchors i hiA hiB => exact ⟨hAB, hiA.symm, hiB.symm⟩
  | left i hiA hiB => exact ⟨hiA.symm, hAB, hiB⟩
  | right i hiA hiB => exact ⟨hiB.symm, hAB.symm, hiA⟩
  | satellites i j hiA _ hjA _ hij => exact ⟨ne_of_lt hij, hiA, hjA⟩

def anchorRules [FT G] [LT G] (A B : G) : FS (Rule G) := by
  exact univ.filter (IsAnchorRule A B)

lemma mem_anchorRules [FT G] [LT G] {A B : G} {q : Rule G} :
    q ∈ anchorRules A B ↔ IsAnchorRule A B q := by
  simp [anchorRules]

/-- With groups numbered by `Fin (n+2)`, the four geometric constructions
suffice to discharge a property of every rule. -/
lemma anchorRules_fin_cases {n : ℕ} {P : Rule (Fn (n + 2)) → Prop}
    (ab : ∀ i : Fn n, P ⟨0, 1, i.succ.succ⟩)
    (az : ∀ i : Fn n, P ⟨0, i.succ.succ, 1⟩)
    (bz : ∀ i : Fn n, P ⟨1, i.succ.succ, 0⟩)
    (zz : ∀ i j : Fn n, i < j → P ⟨i.succ.succ, j.succ.succ, 0⟩)
    {q : Rule (Fn (n + 2))} (hq : q ∈ anchorRules 0 1) : P q := by
  have satellite (i : Fn (n + 2)) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      ∃ j : Fn n, j.succ.succ = i := by
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi0
    have hj : j ≠ 0 := λ h ↦ hi1 (h ▸ Fin.succ_zero_eq_one)
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact ⟨j', rfl⟩
  cases mem_anchorRules.mp hq with
  | anchors i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact ab i
  | left i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact az i
  | right i hiA hiB =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    exact bz i
  | satellites i j hiA hiB hjA hjB hij =>
    obtain ⟨i, rfl⟩ := satellite i hiA hiB
    obtain ⟨j, rfl⟩ := satellite j hjA hjB
    exact zz i j (by simpa using hij)

/-- For unequal anchor symbols, every remaining group has a symbol different from either
anchor, and the satellite-pair rules make these remaining symbols pairwise different. -/
lemma admissible_of_isAnchorRule [LinearOrder G] {A B : G} (f : G → α)
    (hr : ∀ q, IsAnchorRule A B q → q.Holds f) : Admissible f := by
  by_cases hab : f A = f B
  · left
    have hall (i : G) : f A = f i := by
      by_cases hiA : i = A
      · rw [hiA]
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact hr _ (.anchors i hiA hiB) hab
    exact λ i j ↦ (hall i).symm.trans (hall j)
  · right
    have left_ne {i : G} (hiA : i ≠ A) : f A ≠ f i := by
      by_cases hiB : i = B
      · simpa only [hiB] using hab
      exact λ h ↦ hab (hr _ (.left i hiA hiB) h)
    have right_ne {i : G} (hiB : i ≠ B) : f B ≠ f i := by
      by_cases hiA : i = A
      · simpa only [hiA] using (Ne.symm hab)
      exact λ h ↦ hab (hr _ (.right i hiA hiB) h).symm
    intro i j hij
    by_contra hne
    by_cases hiA : i = A
    · subst i
      exact left_ne (Ne.symm hne) hij
    by_cases hjA : j = A
    · subst j
      exact left_ne hne hij.symm
    by_cases hiB : i = B
    · subst i
      exact right_ne (Ne.symm hne) hij
    by_cases hjB : j = B
    · subst j
      exact right_ne hne hij.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact left_ne hiA (hr _ (.satellites i j hiA hiB hjA hjB hlt) hij).symm
    · exact left_ne hjA (hr _ (.satellites j i hjA hjB hiA hiB hgt) hij.symm).symm

lemma admissible_of_anchorRules [FT G] [LinearOrder G] {A B : G} (_hAB : A ≠ B)
    (f : G → α) (h : ∀ q ∈ anchorRules A B, q.Holds f) : Admissible f :=
  admissible_of_isAnchorRule f λ q hq ↦ h q (mem_anchorRules.mpr hq)

/-- A nonconstant assignment of words from a free family must violate some rule at some
coordinate. This gives the zero factor in the expansion of the controlled restriction. -/
lemma exists_violated_anchorRule {r : ℕ} {W : FS (I → α)} (hfree : WordFree r W)
    {A B : Fn r} (hAB : A ≠ B) (w : Fn r → I → α) (hmem : ∀ i, w i ∈ W)
    (h : ¬ IsConstant w) :
    ∃ c q, q ∈ anchorRules A B ∧ ¬ q.Holds (λ i ↦ w i c) := by
  by_contra hn
  apply h
  apply hfree w hmem
  intro c
  apply admissible_of_anchorRules hAB
  intro q hq
  by_contra hv
  exact hn ⟨c, q, hq, hv⟩

end

-- Source module: OAI.Combinatorics.Sunflower.Comparison
section

/- # Comparing a word family with the full diagonal

The input word indices agree inside each group of sites. Keeping these
indices while applying the local tests leaves exactly the full diagonal.
-/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace Comparison

variable {S G : Type*} [FT S]

/-- The sites labeled by one group. -/
def fiber (group : S → G) (j : G) : FS S :=
  univ.filter λ s ↦ group s = j

lemma mem_fiber {group : S → G} {j : G} {s : S} :
    s ∈ fiber group j ↔ group s = j := by simp [fiber]

lemma fiber_nonempty {group : S → G} (h : sF group) (j : G) :
    (fiber group j).Nonempty := by
  obtain ⟨s, hs⟩ := h j
  exact ⟨s, mem_fiber.2 hs⟩

/-- Coefficient predicate for independent word indices on the selected groups. -/
def Compatible (group : S → G) (J : FS G) {L : Type*} (x : S → L) : Prop :=
  ∀ s t, group s ∈ J → group s = group t → x s = x t

def groupTensor (group : S → G) (J : FS G) (L : Type) [FT L] : Raw.{0} S ℂ :=
  ⟨λ _ ↦ L, λ _ ↦ inferInstance, λ x ↦ if Compatible group J x then 1 else 0⟩

omit [FT S] in
lemma groupTensor_ne_zero (group : S → G) (J : FS G)
    (L : Type) [FT L] [InhP L] : (groupTensor group J L).cf ≠ 0 := by
  let l : L := pC inferInstance
  intro h
  have H := gF h (λ _ ↦ l)
  change (if Compatible group J (λ _ ↦ l) then (1 : ℂ) else 0) = 0 at H
  simp [Compatible] at H

lemma groupTensor_insert_restricts_mul [DEq S] [DEq G]
    (group : S → G) (hsur : sF group) (j : G) (J : FS G)
    (L : Type) [FT L] :
    (groupTensor group (insert j J) L).Restricts
      ((groupTensor group J L).mul (Raw.maskDiagonal ℂ (fiber group j) L)) := by
  obtain ⟨s₀, hs₀⟩ := fiber_nonempty hsur j
  apply Raw.restrict_by_read (λ s x ↦ (x, λ _ ↦ x))
  intro (x : S → L)
  change (if Compatible group (insert j J) x then (1 : ℂ) else 0) =
    (if Compatible group J x then 1 else 0) *
      (Raw.maskDiagonal ℂ (fiber group j) L).cf (λ s _ ↦ x s)
  rw [Raw.maskDiagonal_coeff_at (K := ℂ) (α := L) _ hs₀ (λ s _ ↦ x s)]
  have hh : Compatible group (insert j J) x ↔ Compatible group J x ∧
      ∀ s, s ∈ fiber group j → x s = x s₀ := by
    constructor
    · intro H
      exact ⟨λ s t hs hst ↦ H s t (mem_insert_of_mem hs) hst,
        λ s hs ↦ H s s₀ (by simp [mem_fiber.1 hs])
          ((mem_fiber.1 hs).trans (mem_fiber.1 hs₀).symm)⟩
    · rintro ⟨H, Hj⟩ s t hs hst
      rcases mem_insert.mp hs with he | he
      · exact (Hj s (mem_fiber.2 he)).trans (Hj t (mem_fiber.2 (hst.symm.trans he))).symm
      · exact H s t he hst
  split_ifs <;> simp_all

lemma groupTensor_price_le [DEq S] [InhP S] [DEq G]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))
    (group : S → G) (hsur : sF group) (J : FS G)
    (L : Type) [FT L] [InhP L] :
    rawLogPrice φ 1 (groupTensor group J L) ≤
      ∑ j ∈ J, rawLogPrice φ 1 (Raw.maskDiagonal ℂ (fiber group j) L) := by
  induction J using fI with
  | empty =>
    have h : (groupTensor group ∅ L).Restricts (Raw.one S ℂ) := by
      apply Raw.restrict_by_read (λ _ _ ↦ PUnit.unit)
      intro x
      simp [groupTensor, Compatible, Raw.one]
    simpa [rawLogPrice, ofRaw_one, φ.property.2.1] using
      rawLogPrice_mono φ (by norm_num : (0 : ℝ) ≤ 1) h
  | @insert j J hj ih =>
    have h := rawLogPrice_mono φ (by norm_num : (0 : ℝ) ≤ 1)
      (groupTensor_insert_restricts_mul group hsur j J L)
    rw [rawLogPrice_mul φ 1 _ _ (groupTensor_ne_zero _ _ _)
      (Raw.maskDiagonal_ne_zero _ (fiber_nonempty hsur j) L)] at h
    rw [sum_insert hj, aC]
    exact h.trans (add_le_add_left ih _)

/-- A fixed resource and return tensor with a local matrix for every control value. -/
structure Device (S C : Type*) where
  R : Raw.{0} S ℂ
  Q : Raw.{0} S ℂ
  R_ne : R.cf ≠ 0
  Q_ne : Q.cf ≠ 0
  M : ∀ s, C → Q.Leg s → R.Leg s → ℂ

variable {C : Type*}

def Device.out (D : Device S C) (c : S → C) : (∀ s, D.Q.Leg s) → ℂ :=
  contract (λ s ↦ D.M s (c s)) D.R.cf

variable [InhP S]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))

def Device.cost (D : Device S C) : ℝ := rawLogPrice φ 1 D.R - rawLogPrice φ 1 D.Q

omit [FT S] [InhP S] in
lemma raw_mul_nonzero (X Y : Raw.{0} S ℂ)
    (hX : X.cf ≠ 0) (hY : Y.cf ≠ 0) : (X.mul Y).cf ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hX
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hY
  exact Function.ne_iff.mpr ⟨λ i ↦ (a i, b i), mul_ne_zero ha hb⟩

def Device.parallel (D E : Device S C) : Device S C where
  R := D.R.mul E.R
  Q := D.Q.mul E.Q
  R_ne := raw_mul_nonzero _ _ D.R_ne E.R_ne
  Q_ne := raw_mul_nonzero _ _ D.Q_ne E.Q_ne
  M s c b a := D.M s c b.1 a.1 * E.M s c b.2 a.2

omit [InhP S] in
lemma Device.out_parallel (D E : Device S C) (c : S → C)
    (b : ∀ s, D.Q.Leg s × E.Q.Leg s) :
    (D.parallel E).out c b = D.out c (λ s ↦ (b s).1) * E.out c (λ s ↦ (b s).2) :=
  contract_mul _ _ _ _ _

lemma Device.cost_parallel (D E : Device S C) :
    (D.parallel E).cost φ = D.cost φ + E.cost φ := by
  unfold Device.cost
  change rawLogPrice _ _ (D.R.mul E.R) - rawLogPrice _ _ (D.Q.mul E.Q) = _
  rw [rawLogPrice_mul _ _ _ _ D.R_ne E.R_ne, rawLogPrice_mul _ _ _ _ D.Q_ne E.Q_ne]
  ring

def Device.unit (S C : Type*) : Device S C where
  R := Raw.one S ℂ
  Q := Raw.one S ℂ
  R_ne := λ h ↦ one_ne_zero (gF h (λ _ ↦ PUnit.unit))
  Q_ne := λ h ↦ one_ne_zero (gF h (λ _ ↦ PUnit.unit))
  M _ _ _ _ := 1

omit [InhP S] in
lemma Device.out_unit (c : S → C) : (Device.unit S C).out c = (Raw.one S ℂ).cf := by
  funext b
  change (∑ _ : S → PUnit, (1 : ℂ) * ∏ _ : S, (1 : ℂ)) = 1
  simp

/-- Parallel execution of the tests preserves the return tensor on all good
controls. A single failed test annihilates the entire output. -/
lemma parallel_tests {J : Type*} (ids : FS J)
    (D : J → Device S C) (good : (S → C) → Prop) (bad : J → (S → C) → Prop)
    (hgood : ∀ j ∈ ids, ∀ c, good c → (D j).out c = (D j).Q.cf)
    (hbad : ∀ j ∈ ids, ∀ c, bad j c → (D j).out c = 0) :
    ∃ T : Device S C, T.cost φ = ∑ j ∈ ids, (D j).cost φ ∧
      (∀ c, good c → T.out c = T.Q.cf) ∧
      ∀ j ∈ ids, ∀ c, bad j c → T.out c = 0 := by
  induction ids using fI with
  | empty =>
    exact ⟨Device.unit S C, by simp [Device.cost, Device.unit],
      λ c _ ↦ Device.out_unit c, by simp⟩
  | @insert j ids hj ih =>
    obtain ⟨T, hcost, hpres, hkill⟩ := ih
      (λ k hk ↦ hgood k (mem_insert_of_mem hk))
      (λ k hk ↦ hbad k (mem_insert_of_mem hk))
    refine ⟨(D j).parallel T, by rw [Device.cost_parallel, hcost, sum_insert hj], ?_, ?_⟩
    · intro c hc
      funext b
      rw [Device.out_parallel (D j) T c b, hgood j (mem_insert_self ..) c hc, hpres c hc]
      rfl
    · intro k hk c hc
      funext b
      rw [Device.out_parallel (D j) T c b]
      rcases mem_insert.mp hk with rfl | hk
      · rw [hbad k (mem_insert_self ..) c hc]
        simp
      · rw [hkill k hk c hc]
        simp

omit [FT S] in
lemma diagonal_coeff (L : Type) [FT L] (x : S → L) :
    (Raw.diagonal S ℂ L).cf x = if IsConstant x then 1 else 0 := by
  let s : S := pC inferInstance
  simp only [Raw.diagonal]
  rw [sum_eq_single (x s)]
  · have he : x = (λ _ ↦ x s) ↔ IsConstant x :=
      ⟨λ h i j ↦ (gF h i).trans (gF h j).symm, λ h ↦ funext λ i ↦ h i s⟩
    simp [he]
  · intro b _ hbs
    exact if_neg (λ h ↦ (hbs (gF h s).symm).elim)
  · simp

/-- The retained word indices give an ordinary local restriction. A coefficient
of the input already vanishes if its indices disagree within a group. On all
remaining nonconstant indices at least one local test gives zero. -/
lemma diagonal_restricts_filtered [FT G] (group : S → G)
    {L : Type} [FT L] (D : Device S L)
    (hpres : ∀ c, IsConstant c → D.out c = D.Q.cf)
    (hkill : ∀ c, Compatible group univ c → ¬ IsConstant c → D.out c = 0) :
    ((Raw.diagonal S ℂ L).mul D.Q).Restricts ((groupTensor group univ L).mul D.R) := by
  let N : Control.Map (λ _ : S => Unit × L) D.R.Leg D.Q.Leg := λ i p ↦ D.M i p.2
  refine ⟨λ s ↦ Control.retainMap N s (), ?_⟩
  intro (y : ∀ s, L × D.Q.Leg s)
  let c : S → L := λ s ↦ (y s).1
  let b : ∀ s, D.Q.Leg s := λ s ↦ (y s).2
  change (Raw.diagonal S ℂ L).cf c * D.Q.cf b =
    Control.eval (Control.retainMap N) (λ _ ↦ ())
      ((groupTensor group univ L).mul D.R).cf y
  rw [Control.eval_retainMap N (λ _ ↦ ()) ((groupTensor group univ L).mul D.R).cf y]
  change _ = ∑ a, ((if Compatible group univ c then (1 : ℂ) else 0) * D.R.cf a) *
    ∏ s, D.M s (c s) (b s) (a s)
  simp_rw [mA]
  rw [← mul_sum]
  change _ = (if Compatible group univ c then (1 : ℂ) else 0) * D.out c b
  rw [diagonal_coeff]
  by_cases he : IsConstant c
  · have hm : Compatible group univ c := λ s t _ _ ↦ he s t
    simp [he, hm, hpres c he]
  · by_cases hm : Compatible group univ c
    · simp [he, hm, hkill c hm he]
    · simp [he, hm]

/-- Monotonicity of the spectral point applied to the restriction, followed by
the log-price laws for word labels and independent resources. -/
lemma diagonal_price_bound [FT G] [DEq S] [DEq G]
    (group : S → G) (hsur : sF group)
    {L : Type} [FT L] [InhP L] (D : Device S L)
    (hpres : ∀ c, IsConstant c → D.out c = D.Q.cf)
    (hkill : ∀ c, Compatible group univ c → ¬ IsConstant c → D.out c = 0) :
    (1 - ∑ j, maskDiagonalPrice φ 1 (fiber group j)) * lb 2 (fc L) ≤
      D.cost φ := by
  have h := rawLogPrice_mono φ (by norm_num : (0 : ℝ) ≤ 1)
    (diagonal_restricts_filtered group D hpres hkill)
  have dne : (Raw.diagonal S ℂ L).cf ≠ 0 := by
    let l : L := pC inferInstance
    intro hz
    have H := gF hz (λ _ ↦ l)
    change (Raw.diagonal S ℂ L).cf (λ _ ↦ l) = 0 at H
    rw [diagonal_coeff] at H
    simp [IsConstant] at H
  rw [rawLogPrice_mul φ 1 _ _ dne D.Q_ne, rawLogPrice_mul φ 1 _ _
    (groupTensor_ne_zero group univ L) D.R_ne] at h
  have hdf : rawLogPrice φ 1 (Raw.diagonal S ℂ L) = lb 2 (fc L) := by
    have hv := map_natCast (normalizedSpectrum.toRingHom φ) (fc L)
    change φ.val (fc L : TensorClass.{0} S ℂ) = (fc L : NNReal) at hv
    simp [rawLogPrice, ofRaw_diagonal_eq_natCast, hv]
  rw [hdf] at h
  have hm := groupTensor_price_le φ group hsur univ L
  have prc (j : G) : rawLogPrice φ 1 (Raw.maskDiagonal ℂ (fiber group j) L) =
      maskDiagonalPrice φ 1 (fiber group j) * lb 2 (fc L) := by
    have hh := ofRaw_maskDiagonal_equiv (K := ℂ) (fiber group j) (fiber_nonempty hsur j)
      (eF L)
    calc
      _ = rawLogPrice φ 1 (Raw.maskDiagonal ℂ (fiber group j) (Fn (fc L))) :=
        gA (λ x ↦ (1 : ℝ) * lb 2 (φ.val x : ℝ)) hh
      _ = _ := rawLogPrice_maskDiagonal φ 1 _ (fiber_nonempty hsur j) Fintype.card_pos
  simp_rw [prc] at hm
  rw [← sum_mul] at hm
  unfold Device.cost
  linarith

/-- Read a specified function of the local word index as the control. -/
def Device.pre {B : Type*} (D : Device S C) (f : B → C) : Device S B where
  R := D.R
  Q := D.Q
  R_ne := D.R_ne
  Q_ne := D.Q_ne
  M s b := D.M s (f b)

/-- Proposition 2.1 for the two-anchor forcing rules. One fixed device for
each rule is used once at each coordinate. The index type for the diagonal
is small even when the coordinate alphabet lies in a higher universe. -/
lemma wordComparison [DEq S] {r k : ℕ} {α : Type*}
    (group : S → Fn r) (hsur : sF group)
    (A B : Fn r) (hAB : A ≠ B) (W : FS (Fn k → α))
    (hW : W.Nonempty) (hfree : WordFree r W) (cost : Rule (Fn r) → ℝ)
    (tests : ∀ q ∈ anchorRules A B, ∃ D : Device S α, D.cost φ ≤ cost q ∧
      (∀ x, D.out (λ _ ↦ x) = D.Q.cf) ∧
      ∀ f : Fn r → α, ¬ q.Holds f → D.out (f ∘ group) = 0) :
    (1 - ∑ j, maskDiagonalPrice φ 1 (fiber group j)) * lb 2 W.card ≤
      (k : ℝ) * ∑ q ∈ anchorRules A B, cost q := by
  let Q := ↥(anchorRules A B)
  let L := Fn W.card
  let : InhP L := Fin.pos_iff_nonempty.mp (card_pos.mpr hW)
  let e : L ≃ W := W.equivFin.symm
  let word (i : L) : Fn k → α := (e i).val
  have inj : iF word := Subtype.val_injective.comp e.injective
  have hw (i : L) : word i ∈ W := (e i).property
  choose D hcost hpres hkill using λ q : Q => tests q.val q.property
  let test (z : Fn k × Q) : Device S L := (D z.2).pre (λ a ↦ word a z.1)
  let bad (z : Fn k × Q) (c : S → L) := ∃ v : Fn r → L,
      c = v ∘ group ∧ ¬ z.2.val.Holds (λ i ↦ word (v i) z.1)
  have hg (z : Fn k × Q) (c : S → L) (hc : IsConstant c) :
      (test z).out c = (test z).Q.cf := by
    let s₀ : S := pC inferInstance
    change (D z.2).out (λ s ↦ word (c s) z.1) = (D z.2).Q.cf
    have he : (λ s ↦ word (c s) z.1) = (λ _ ↦ word (c s₀) z.1) :=
      funext λ s ↦ gA (λ x ↦ word x z.1) (hc s s₀)
    rw [he, hpres]
  have hb (z : Fn k × Q) (c : S → L) (hc : bad z c) : (test z).out c = 0 := by
    obtain ⟨v, rfl, hv⟩ := hc
    exact hkill z.2 (λ i ↦ word (v i) z.1) hv
  obtain ⟨T, hprice, hpass, hfail⟩ := parallel_tests φ univ test IsConstant bad
    (λ z _ ↦ hg z) (λ z _ ↦ hb z)
  have hd (c : S → L) (hm : Compatible group univ c) (hc : ¬ IsConstant c) :
      T.out c = 0 := by
    choose rep hrep using hsur
    let v : Fn r → L := c ∘ rep
    have he : c = v ∘ group := funext λ s ↦
      hm s (rep (group s)) (mem_univ _) (hrep _).symm
    have hnc : ¬ IsConstant (λ i ↦ word (v i)) := by
      intro hconstant
      apply hc
      intro s t
      rw [gF he s, gF he t]
      exact inj (hconstant (group s) (group t))
    obtain ⟨i, q, hq, hqv⟩ := exists_violated_anchorRule hfree hAB (λ g ↦ word (v g))
      (λ g ↦ hw (v g)) hnc
    exact hfail (i, ⟨q, hq⟩) (mem_univ _) c ⟨v, he, hqv⟩
  have hdiag := diagonal_price_bound φ group hsur T hpass hd
  rw [hprice] at hdiag
  have hcst : ∑ z : Fn k × Q, (test z).cost φ ≤ (k : ℝ) * ∑ q ∈ anchorRules A B, cost q := by
    calc
      _ ≤ ∑ z : Fn k × Q, cost z.2.val := sum_le_sum λ z _ ↦ hcost z.2
      _ = _ := by
        rw [sPT]
        simp [Q, sum_attach]
  exact (by simpa [L] using hdiag.trans hcst)

end Comparison
end

-- Source module: OAI.Combinatorics.Sunflower.Copy
section

/- The single-target convex-hull copying construction. A shared binary string indexed
by the alphabet supplies a sign at each possible label. Deleting the control position
at each source leaves a shared string just one bit shorter. -/

open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace Copy

abbrev Bits (n : ℕ) := Fn n → Bool

def sign (b : Bool) : ℂ := if b then -1 else 1

lemma sign_average {n : ℕ} (i j : Fn (n + 1)) (v : Bits n) :
    (∑ b : Bool, sign b / 2 * sign ((i.insertNth (α := λ _ ↦ Bool) b v) j)) =
      if i = j then 1 else 0 := by
  cases j using i.succAboveCases with
  | x => norm_num [Fintype.sum_bool, sign]
  | p j =>
    simp only [Fin.insertNth_apply_succAbove, Fin.ne_succAbove, ite_false, Fintype.sum_bool]
    cases v j <;> norm_num [sign]

variable {I : Type*} [FT I] [DEq I]

/-- Input and returned resource for copying one label to site `z` from the sources `P`. -/
abbrev inp (P : FS I) (z : I) (n : ℕ) : Raw.{0} I ℂ :=
  Raw.maskDiagonal ℂ (insert z P) (Bits (n + 1))

abbrev returned (P : FS I) (n : ℕ) : Raw.{0} I ℂ :=
  Raw.maskDiagonal ℂ P (Bits n)

/-- Each local matrix reads its own control. At the target `z`, the control is the
desired output index of the copied vector, or the symbol to compare against. -/
def matrix (P : FS I) (z s₀ : I) (n : ℕ) (s : I) (label : Fn (n + 1))
    (x : (returned P n).Leg s) (y : (inp P z n).Leg s) : ℂ :=
  let t : Bits (n+1) := if h : s ∈ insert z P then y h else λ _ ↦ false
  (if (∀ h : s ∈ P, x h = label.removeNth t) then 1 else 0) *
    (if s = s₀ then sign (t label) / 2 else 1) *
    (if s = z then sign (t label) else 1)

lemma basis_product {P : FS I} {z s₀ : I} (h₀ : s₀ ∈ P)
    {n : ℕ} (ct : I → Fn (n+1)) (i : Fn (n+1)) (hc : ∀ s ∈ P, ct s = i)
    (x : ∀ s, (returned P n).Leg s) (t : Bits (n+1)) :
    (∏ s, matrix P z s₀ n s (ct s) (x s) (λ _ ↦ t)) =
      (if x = (λ _ _ ↦ i.removeNth t) then 1 else 0) *
      (sign (t i) / 2) * sign (t (ct z)) := by
  have hlocal (s : I) :
      matrix P z s₀ n s (ct s) (x s) (λ _ ↦ t) =
        (if (∀ h : s ∈ P, x s h = i.removeNth t) then 1 else 0) *
        (if s = s₀ then sign (t i) / 2 else 1) *
        (if s = z then sign (t (ct z)) else 1) := by
    by_cases h : s ∈ P
    · have hi := hc s h
      have h' : s ∈ insert z P := mem_insert_of_mem h
      by_cases hz : s = z
      · subst s; simp [matrix, hi, h']
      · simp [matrix, hi, h', hz]
    · have hne : s ≠ s₀ := λ he ↦ h (he ▸ h₀)
      by_cases hz : s = z
      · subst s; simp [matrix, h, hne]
      · simp [matrix, h, hne, hz]
  simp_rw [hlocal]
  rw [prod_mul_distrib, prod_mul_distrib, pB]
  have hh : (∀ s (h : s ∈ P), x s h = i.removeNth t) ↔ x = (λ _ _ ↦ i.removeNth t) :=
    ⟨λ H ↦ funext λ s ↦ funext λ h ↦ H s h, λ H ↦ by rw [H]; simp⟩
  simp [hh]

lemma sum_delete {n : ℕ} (i j : Fn (n+1)) (u : Bits n → ℂ) :
    (∑ t : Bits (n+1), u (i.removeNth t) * (sign (t i) / 2) * sign (t j)) =
      (if i = j then 1 else 0) * ∑ v, u v := by
  let term (t : Bits (n+1)) := u (i.removeNth t) * (sign (t i) / 2) * sign (t j)
  let e := Fin.insertNthEquiv (λ _ : Fn (n+1) ↦ Bool) i
  calc
    _ = ∑ bv : Bool × Bits n, term (e bv) := (e.sum_comp term).symm
    _ = ∑ v : Bits n, ∑ b : Bool, term (e (b,v)) :=
      (sPT _).trans sum_comm
    _ = ∑ v : Bits n, u v * (if i = j then 1 else 0) := by
      apply sC rfl
      intro v _
      calc
        _ = ∑ b : Bool, u v * (sign b / 2 * sign ((i.insertNth (α := λ _ ↦ Bool) b v) j)) := by
          apply sC rfl
          intro b _
          change u (i.removeNth (i.insertNth (α := λ _ ↦ Bool) b v)) *
            (sign ((i.insertNth (α := λ _ ↦ Bool) b v) i) / 2) * _ = _
          simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same, mA]
          rfl
        _ = _ := by rw [← mul_sum, sign_average]
    _ = _ := (sum_mul _ _ _).symm.trans (mC _ _)

lemma deleted_sum {P : FS I} {z s₀ : I} (h₀ : s₀ ∈ P) {n : ℕ}
    (ct : I → Fn (n+1)) (i : Fn (n+1)) (hc : ∀ s ∈ P, ct s = i)
    (x : ∀ s, (returned P n).Leg s) :
    (∑ t : Bits (n+1), ∏ s, matrix P z s₀ n s (ct s) (x s) (λ _ ↦ t)) =
      (if i = ct z then 1 else 0) * (returned P n).cf x := by
  calc
    _ = ∑ t : Bits (n+1), (if x = (λ _ _ ↦ i.removeNth t) then 1 else 0) *
        (sign (t i) / 2) * sign (t (ct z)) :=
      sC rfl (λ t _ ↦ basis_product h₀ ct i hc x t)
    _ = _ := by
      simp only [returned, Raw.maskDiagonal, Crossing.basisTensor]
      convert sum_delete i (ct z)
        (λ v ↦ if x = (λ (s : I) (_ : s ∈ P) ↦ v) then 1 else 0) using 1
      all_goals congr 1
      apply sC
      · ext t
        simp
      · intro t _
        split_ifs with h₁ h₂ h₂
        · rfl
        · exact (h₂ (h₁.trans (by funext s h; rfl))).elim
        · exact (h₁ (h₂.trans (by funext s h; rfl))).elim
        · rfl

/-- The coefficient identity for the controlled conversion. It gives a basis vector
at the target, tensored with the returned partial diagonal, on the common-source promise. -/
lemma matrix_apply {P : FS I} {z s₀ : I} (h₀ : s₀ ∈ P) {n : ℕ}
    (ct : I → Fn (n+1)) (i : Fn (n+1)) (hc : ∀ s ∈ P, ct s = i)
    (x : ∀ s, (returned P n).Leg s) :
    contract (λ s ↦ matrix P z s₀ n s (ct s)) (inp P z n).cf x =
      (if i = ct z then 1 else 0) * (returned P n).cf x := by
  exact (contract_maskDiagonal (K := ℂ) (B := λ s ↦ (returned P n).Leg s)
    (insert z P) (Bits (n+1)) (λ s ↦ matrix P z s₀ n s (ct s)) x).trans
      (deleted_sum h₀ ct i hc x)

variable [InhP I]

lemma price_bits (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (c : ℝ) {P : FS I} (hP : P.Nonempty) (n : ℕ) :
    rawLogPrice φ c (Raw.maskDiagonal ℂ P (Fn n → Bool)) = maskDiagonalPrice φ c P * n := by
  have hcard : fc (Fn n → Bool) = 2 ^ n := by simp
  let e : (Fn n → Bool) ≃ Fn (2 ^ n) := Fintype.equivFinOfCardEq hcard
  have hp : rawLogPrice φ c (Raw.maskDiagonal ℂ P (Fn n → Bool)) =
      rawLogPrice φ c (Raw.maskDiagonal ℂ P (Fn (2 ^ n))) :=
    gA (λ x ↦ c * lb 2 (φ.val x : ℝ)) (ofRaw_maskDiagonal_equiv P hP e)
  rw [hp, rawLogPrice_maskDiagonal φ c P hP (by positivity)]
  simp [Real.logb_pow]

/-- When adjoining the target preserves the diagonal price, testing an alphabet
of any size costs exactly the price of one extra source bit. -/
lemma cost_eq {P : FS I} {z : I}
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop)) (hP : P.Nonempty)
    (c : ℝ) (h : maskDiagonalPrice φ c (insert z P) = maskDiagonalPrice φ c P) (n : ℕ) :
    rawLogPrice φ c (inp P z n) - rawLogPrice φ c (returned P n) = maskDiagonalPrice φ c P := by
  unfold inp returned
  rw [price_bits φ c (nE z P), price_bits φ c hP, h]
  push_cast
  ring

end Copy
end

-- Source module: OAI.Combinatorics.Sunflower.Placement.Sites

/- Sites, groups, and fibers for the planar sunflower placement. -/

namespace Placement

/-- Each anchor has an endpoint at each extreme height and one site at each satellite
height. Each satellite group consists of a single site. -/
abbrev Site (n : ℕ) := Fn (n + 2) ⊕ (Fn (n + 2) ⊕ Fn n)

variable {n : ℕ}

def a (j : Fn (n + 2)) : Site n := sL j
def b (j : Fn (n + 2)) : Site n := sR (sL j)
def z (i : Fn n) : Site n := sR (sR i)

/-- The index of the anchor site at the height of satellite `i`. -/
def interior (i : Fn n) : Fn (n + 2) := i.succ.castSucc

/-- Group 0 is the first anchor, group 1 the second, and group `i+2` a satellite. -/
def group : Site n → Fn (n + 2)
  | sL _ => 0
  | sR (sL _) => 1
  | sR (sR i) => i.succ.succ

lemma group_a (j : Fn (n + 2)) : group (a j) = 0 := rfl
lemma group_b (j : Fn (n + 2)) : group (b j) = 1 := rfl
lemma group_z (i : Fn n) : group (z i) = i.succ.succ := rfl

lemma zero_ne_one : (0 : Fn (n + 2)) ≠ 1 := by
  intro h
  have h' := gA Fin.val h
  simp at h'

lemma sat_ne_zero (i : Fn n) : i.succ.succ ≠ (0 : Fn (n + 2)) := by
  intro h
  have h' := gA Fin.val h
  simp at h'

lemma sat_ne_one (i : Fn n) : i.succ.succ ≠ (1 : Fn (n + 2)) := by
  intro h
  have h' := gA Fin.val h
  simp at h'

def fiber (g : Fn (n + 2)) : FS (Site n) := univ.filter (group · = g)

lemma mem_fiber {s : Site n} {g : Fn (n + 2)} : s ∈ fiber g ↔ group s = g := by
  simp [fiber]

lemma fiber_zero : fiber (0 : Fn (n + 2)) = univ.image a := by
  ext s
  rcases s with j | (j | i)
  · exact iff_of_true (mem_fiber.2 (group_a j)) (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
  · simp [mem_fiber, group, a, zero_ne_one.symm]
  · simp [mem_fiber, group, a]

lemma fiber_one : fiber (1 : Fn (n + 2)) = univ.image b := by
  ext s
  rcases s with j | (j | i)
  · simp [mem_fiber, group, b]
  · exact iff_of_true (mem_fiber.2 (group_b j)) (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
  · simp [mem_fiber, group, b, sat_ne_one]

lemma fiber_satellite (i : Fn n) : fiber i.succ.succ = {z i} := by
  ext s
  rcases s with j | (j | k)
  · simp [mem_fiber, group, z, (sat_ne_zero i).symm]
  · simp [mem_fiber, group, z, (sat_ne_one i).symm]
  · simp [mem_fiber, group, z]

lemma fiber_nonempty (g : Fn (n + 2)) : (fiber g).Nonempty := by
  refine fC ?_ (λ g' ↦ ?_) g
  · exact ⟨a 0, mem_fiber.2 rfl⟩
  refine fC ?_ (λ i ↦ ?_) g'
  · exact ⟨b 0, mem_fiber.2 rfl⟩
  · exact ⟨z i, mem_fiber.2 rfl⟩

lemma group_surjective : sF (@group n) :=
  λ g ↦ let ⟨s, hs⟩ := fiber_nonempty g; ⟨s, mem_fiber.1 hs⟩

end Placement

-- Source module: OAI.Combinatorics.Sunflower.Placement.RuleSites

/- # Source and target sites of an anchor rule -/

namespace Placement

variable {n : ℕ} {q : Rule (Fn (n + 2))}

/-- The three groups of locally readable sites for one ordered rule. -/
structure RuleSites {n : ℕ} (q : Rule (Fn (n + 2))) where
  L : FS (Site n)
  R : FS (Site n)
  T : FS (Site n)
  hL : L.Nonempty
  hR : R.Nonempty
  hT : T.Nonempty
  left_sub : L ⊆ fiber q.left
  right_sub : R ⊆ fiber q.right
  target_sub : T ⊆ fiber q.target

namespace RuleSites

variable (d : RuleSites q)

/-- An equality filter at positive gap or a width-preserving copy to one target. -/
def Works (w : FS (Site n) → ℝ) : Prop :=
  0 < w (d.L ∪ d.R) + w d.T - w ((d.L ∪ d.R) ∪ d.T) ∨
    ∃ s, d.T = {s} ∧ w (insert s (d.L ∪ d.R)) = w (d.L ∪ d.R)

lemma disjoint (hlt : q.left ≠ q.target) (hrt : q.right ≠ q.target) :
    Disjoint (d.L ∪ d.R) d.T := by
  refine disjoint_left.mpr ?_
  intro x hx ht
  have he := mem_fiber.1 (d.target_sub ht)
  rcases mem_union.mp hx with h | h
  · exact hlt ((mem_fiber.1 (d.left_sub h)).symm.trans he)
  · exact hrt ((mem_fiber.1 (d.right_sub h)).symm.trans he)

lemma antecedent_const {α : Type*} (f : Fn (n + 2) → α) (h : f q.left = f q.right) :
    ∀ s ∈ d.L ∪ d.R, f (group s) = f q.left := by
  intro s hs
  rcases mem_union.mp hs with hL | hR
  · rw [mem_fiber.1 (d.left_sub hL)]
  · rw [mem_fiber.1 (d.right_sub hR), h]

lemma target_const {α : Type*} (f : Fn (n + 2) → α) :
    ∀ s ∈ d.T, f (group s) = f q.target :=
  λ _ hs ↦ gA f (mem_fiber.1 (d.target_sub hs))

lemma works_normalize {w v : FS (Site n) → ℝ} {D : ℝ} (hD : 0 < D)
    (h : ∀ s : FS (Site n), s.Nonempty → v s = w s / D)
    (hw : d.Works w) : d.Works v := by
  have hp := d.hL.mono (subset_union_left (s₂ := d.R))
  rcases hw with hg | ⟨s, hs, he⟩
  · left
    rw [h _ hp, h _ d.hT, h _ (hp.mono subset_union_left), ← add_div, ← sub_div]
    exact div_pos hg hD
  · right
    exact ⟨s, hs, by rw [h _ (nE ..), he, h _ hp]⟩

end RuleSites

end Placement

end OAI.Combinatorics.Sunflower

namespace OAI.LinearAlgebra.SpectralBooks

-- Source module: OAI.LinearAlgebra.SpectralBooks.Width
section

/-
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a finite nonempty set of sites. -/
def support (S : FS E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (λ x ↦ ⟪u, x⟫)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Gaussian mean width, normalized to give a segment its Euclidean length. -/
def meanWidth (S : FS E) (hS : S.Nonempty) : ℝ :=
  sQ (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E

lemma integrable_support (S : FS E) (hS : S.Nonempty) :
    Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (λ x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (λ (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _ (p := λ f : E → ℝ ↦ Integrable f (stdGaussian E))
    (λ _ hf _ hg ↦ hf.sup hg) (λ x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.MinkowskiSupport
section

/- # Support functions of Minkowski sums and continuity of Gaussian mean width -/

open MeasureTheory ProbabilityTheory Metric Filter
open scoped RealInnerProductSpace Pointwise Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support functions add under Minkowski addition of finite configurations. -/
lemma support_add (S T : FS E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E) :
    support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  apply le_antisymm
  · apply Finset.sup'_le
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    rw [inner_add_right]
    exact add_le_add (S.le_sup' (λ v ↦ ⟪u, v⟫) hx) (T.le_sup' (λ v ↦ ⟪u, v⟫) hy)
  · obtain ⟨x, hx, ex⟩ := exists_mem_eq_sup' hS (λ v ↦ ⟪u, v⟫)
    obtain ⟨y, hy, ey⟩ := exists_mem_eq_sup' hT (λ v ↦ ⟪u, v⟫)
    rw [ex, ey, ← inner_add_right]
    exact (S + T).le_sup' (λ v ↦ ⟪u, v⟫) (add_mem_add hx hy)

/-- Adjoining sites in the convex hull preserves the support function. -/
lemma support_union_of_subset_convexHull {S T : FS E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) (u : E) :
    support (S ∪ T) (hS.mono subset_union_left) u = support S hS u := by
  have hc : Convex ℝ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _
  have hbd : (S : Set E) ⊆ {v : E | ⟪u, v⟫ ≤ support S hS u} :=
    λ _ hx ↦ le_sup' (λ w : E ↦ ⟪u, w⟫) hx
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact hbd h
    · exact convexHull_min hbd hc (hT h)
  · apply Finset.sup'_le
    intro x hx
    exact le_sup' _ (mem_union_left T hx)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Adjoining finitely many points in the convex hull preserves mean width. -/
lemma meanWidth_union_of_subset_convexHull {S T : FS E} (hS : S.Nonempty)
    (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    meanWidth (S ∪ T) (hS.mono subset_union_left) = meanWidth S hS := by
  simp only [meanWidth, funext (support_union_of_subset_convexHull hS hT)]

lemma meanWidth_add (S T : FS E) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth (S + T) (hS.add hT) = meanWidth S hS + meanWidth T hT := by
  simp only [meanWidth, support_add S T hS hT, integral_add (integrable_support S hS) (integrable_support T hT),
    mul_add]

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.GaussianAbsolute
section

/- # Absolute first moment of the standard Gaussian -/

open MeasureTheory ProbabilityTheory Real Set

/-- The Gaussian normalization used for the mean width gives a segment of length two
when its endpoints are the two unit vectors on the real line. -/
lemma normalized_integral_abs_gaussianReal :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := λ x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, hpos, m1] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert hfull using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, m1, sub_zero, smul_eq_mul]
  rw [← mA, ← mA, mul_inv_cancel₀ (by positivity), iM, mC]
  congr 2
  ring

end

-- Source module: OAI.LinearAlgebra.SpectralBooks.TriangleWidth

/- # Gaussian mean width of segments and triangles -/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma normalized_integral_abs_inner (x : E) :
    sQ (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) =
      ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mC]

lemma twice_range_of_three (a b c : ℝ) :
    2 * (max a (max b c) + max (-a) (max (-b) (-c))) =
      |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

lemma integral_precomp_neg (f : E → ℝ) (hf : AEStronglyMeasurable f (stdGaussian E)) :
    (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/-- The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices. -/
lemma meanWidth_triangle [DEq E] (a b c : E) :
    meanWidth {a, b, c} (nE _ _) =
      (dist a b + dist b c + dist c a) / 2 := by
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (λ u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (λ u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) :
      2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using
      twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := gA (λ g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
    integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
    integral_add (hproj (a - b)).abs (hproj (b - c)).abs] at heq
  have hs : support {a, b, c} (nE _ _) = f := by
    funext u
    simp only [support, sI (nE _ _),
      sI (singleton_nonempty _), Finset.sup'_singleton, f]
  unfold meanWidth
  rw [hs]
  simp only [dist_eq_norm]
  linarith only [gA (sQ (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
lemma meanWidth_pair [DEq E] (a b : E) :
    meanWidth {a, b} (nE _ _) = dist a b := by
  simpa [dist_comm b a] using meanWidth_triangle a b b

end OAI.LinearAlgebra.SpectralBooks

namespace OAI.Combinatorics.Sunflower

-- Source module: OAI.Combinatorics.Sunflower.Planar
section

/- The finite planar configurations used for the anchor and satellite rules. -/

open scoped Classical Pointwise
open OAI.LinearAlgebra.SpectralBooks

namespace Planar

abbrev Plane := EuclideanSpace ℝ (Fn 2)

def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

lemma xy_zero (x y : ℝ) : xy x y 0 = x := rfl
lemma xy_one (x y : ℝ) : xy x y 1 = y := rfl

lemma xy_eq_iff {x y x' y' : ℝ} : xy x y = xy x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨gA (λ p : Plane ↦ p 0) h, gA (λ p : Plane ↦ p 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

lemma xy_add (x y u v : ℝ) : xy x y + xy u v = xy (x+u) (y+v) := by
  ext i
  fin_cases i <;> rfl

lemma dist_xy (x y u v : ℝ) :
    dist (xy x y) (xy u v) = sQ ((x-u)^2 + (y-v)^2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, xy_zero, xy_one]

lemma dist_xy_horiz (x u y : ℝ) : dist (xy x y) (xy u y) = |x-u| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

lemma dist_xy_vert (x y v : ℝ) : dist (xy x y) (xy x v) = |y-v| := by
  simp [dist_xy, Real.sqrt_sq_eq_abs]

def rectangle (a b c d : ℝ) : FS Plane := {xy a c, xy a d, xy b c, xy b d}

lemma rectangle_nonempty (a b c d : ℝ) : (rectangle a b c d).Nonempty :=
  nE _ _

lemma meanWidth_congr {S T : FS Plane} (h : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    meanWidth S hS = meanWidth T hT := by subst T; rfl

lemma meanWidth_rectangle (a b c d : ℝ) :
    meanWidth (rectangle a b c d) (rectangle_nonempty ..) = |a-b| + |c-d| := by
  let : DEq Plane := Classical.decEq _
  let H : FS Plane := {xy a 0,xy b 0}
  let V : FS Plane := {xy 0 c,xy 0 d}
  have he : H + V = rectangle a b c d := by
    ext z
    simp only [H,V,rectangle,mem_add,mem_insert, mem_singleton]
    constructor
    · rintro ⟨x, (rfl|rfl), y, (rfl|rfl), rfl⟩ <;> simp [xy_add]
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨_,Or.inl rfl,_,Or.inl rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inl rfl,_,Or.inr rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inr rfl,_,Or.inl rfl, by simp [xy_add]⟩
      · exact ⟨_,Or.inr rfl,_,Or.inr rfl, by simp [xy_add]⟩
  have h := meanWidth_add H V (nE _ _) (nE _ _)
  have hH : H.Nonempty := nE _ _
  have hV : V.Nonempty := nE _ _
  refine (meanWidth_congr he.symm _ (hH.add hV)).trans ?_
  simpa only [H,V,meanWidth_pair,dist_xy_horiz,dist_xy_vert] using h

lemma vertical_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {x a y b : ℝ}
    (ha : a ≤ y) (hb : y ≤ b) (h1 : xy x a ∈ C) (h2 : xy x b ∈ C) : xy x y ∈ C := by
  have hseg : y ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha,hb⟩
  obtain ⟨s,t,hs,ht,hst,hy⟩ := hseg
  have h := hC h1 h2 hs ht hst
  have he : s • xy x a + t • xy x b = xy x y := by
    ext i
    fin_cases i
    · change s*x+t*x = x
      rw [← add_mul,hst,iM]
    · exact hy
  rwa [he] at h

lemma horizontal_mem_of_convex {C : Set Plane} (hC : Convex ℝ C) {a x b y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (h1 : xy a y ∈ C) (h2 : xy b y ∈ C) : xy x y ∈ C := by
  have hseg : x ∈ segment ℝ a b := by rw [segment_eq_Icc (ha.trans hb)]; exact ⟨ha,hb⟩
  obtain ⟨s,t,hs,ht,hst,hx⟩ := hseg
  have h := hC h1 h2 hs ht hst
  have he : s • xy a y + t • xy b y = xy x y := by
    ext i
    fin_cases i
    · exact hx
    · change s*y+t*y = y
      rw [← add_mul,hst,iM]
  rwa [he] at h

lemma xy_mem_hull_vpair (x : ℝ) {a y b : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy x a, xy x b} : FS Plane) : Set Plane) :=
  vertical_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

lemma xy_mem_hull_hpair {a x b : ℝ} (y : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    xy x y ∈ convexHull ℝ (↑({xy a y, xy b y} : FS Plane) : Set Plane) :=
  horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))

lemma xy_mem_hull_rectangle {a x b c y d : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    xy x y ∈ convexHull ℝ (rectangle a b c d : Set Plane) := by
  apply horizontal_mem_of_convex (convex_convexHull ℝ _) ha hb
  all_goals
    apply vertical_mem_of_convex (convex_convexHull ℝ _) hc hd <;>
      apply subset_convexHull ℝ _ <;> simp [rectangle]

lemma vertical_offset_cost {y t h : ℝ} (hy : y ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hh : t ≤ |h|) :
    y + t^2/4 ≤ sQ (h^2 + y^2) := by
  apply Real.le_sqrt_of_sq_le
  have hth : t^2 ≤ h^2 := by simpa only [sq_abs] using (sq_le_sq₀ ht0 (abs_nonneg h)).2 hh
  have htt : t^2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.2 hy),
    mul_nonneg (sq_nonneg t) (sub_nonneg.2 htt)]

lemma meanWidth_triangle_vertical_lower {a z y t : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hz : t ≤ |a-z|) :
    1+t^2/4 ≤ meanWidth {xy a 0,xy a 1,xy z y} (nE _ _) := by
  rw [meanWidth_triangle, dist_xy_vert, dist_xy, dist_comm (xy z y), dist_xy]
  have h₁ := vertical_offset_cost (h := a-z) (y := 1-y) (by linarith) ht0 ht1 hz
  have h₂ := vertical_offset_cost (h := a-z) hy1 ht0 ht1 hz
  simp only [zero_sub, neg_sq, abs_neg, abs_one]
  linarith

end Planar
end

-- Source module: OAI.Combinatorics.Sunflower.Placement
section

/- # The planar anchor and satellite placement

The anchor lines are one unit tall and slightly more than one unit apart.
The satellites have evenly spaced heights.  The perturbation of the right
anchor is quadratic in the distance from the left anchor to the satellites. -/

open OAI.LinearAlgebra.SpectralBooks OAI.Combinatorics.Sunflower.Planar

namespace Placement

variable {n : ℕ}

/-- Horizontal distance of the satellites from the left anchor. -/
def offset (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ)+1))

/-- Distance between the two anchor lines. -/
def spanX (n : ℕ) : ℝ := 1 + (offset n)^2/8

def height (j : Fn (n+2)) : ℝ := (j.val : ℝ) / ((n : ℝ)+1)

lemma height_zero : height (0 : Fn (n+2)) = 0 := by simp [height]

lemma height_top : height (Fin.last (n+1)) = 1 := by
  simp [height, show (n : ℝ) + 1 ≠ 0 by positivity]

lemma height_nonneg (j : Fn (n+2)) : 0 ≤ height j := by unfold height; positivity

lemma height_le_one (j : Fn (n+2)) : height j ≤ 1 := by
  rw [height, div_le_one (by positivity)]
  exact_mod_cast Nat.le_of_lt_succ j.isLt

lemma height_injective : iF (@height n) := by
  intro i j h
  apply Fin.ext
  have h' := (div_left_inj' (by positivity : (n : ℝ)+1 ≠ 0)).mp h
  exact_mod_cast h'

lemma interior_injective : iF (@interior n) := by
  intro i j h
  apply Fin.ext
  have := gA Fin.val h
  simpa [interior] using this

lemma offset_pos (n : ℕ) : 0 < offset n := by unfold offset; positivity

lemma offset_le_quarter (n : ℕ) : offset n ≤ 1/4 := by
  rw [offset, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hn : (0:ℝ) ≤ n := by positivity
  linarith

lemma one_lt_spanX (n : ℕ) : 1 < spanX n := by
  have h := sq_pos_of_pos (offset_pos n)
  unfold spanX
  linarith

lemma offset_lt_spanX (n : ℕ) : offset n < spanX n := by
  linarith [offset_le_quarter n, one_lt_spanX n]

lemma row_spacing {i j : Fn n} (hij : i < j) :
    offset n < height (interior j) - height (interior i) := by
  have h : (i.val : ℝ) + 1 ≤ j.val := mod_cast hij
  simp only [offset, height, interior, Fin.val_castSucc, Fin.val_succ, nA, nO]
  have d : 0 < (n:ℝ)+1 := by positivity
  field_simp
  linarith

def position : Site n → Plane
  | .inl j => xy 0 (height j)
  | .inr (.inl j) => xy (spanX n) (height j)
  | .inr (.inr i) => xy (offset n) (height (interior i))

lemma position_a (j : Fn (n+2)) : position (a j) = xy 0 (height j) := rfl
lemma position_b (j : Fn (n+2)) : position (b j) = xy (spanX n) (height j) := rfl
lemma position_z (i : Fn n) : position (z i) = xy (offset n) (height (interior i)) := rfl

lemma position_injective : iF (@position n) := by
  have hs : spanX n ≠ 0 := ne_of_gt (by linarith [one_lt_spanX n])
  have ht := (offset_pos n).ne'
  have hts := (offset_lt_spanX n).ne
  rintro (j|j|i) (k|k|l) h <;>
    simp only [position, xy_eq_iff] at h <;>
    first | exact gA _ (height_injective h.2)
          | exact gA (λ i ↦ sR (sR i)) (interior_injective (height_injective h.2))
          | exact gA (λ j ↦ sR (sL j)) (height_injective h.2)
          | exact (hs h.1).elim | exact (hs h.1.symm).elim
          | exact (ht h.1).elim | exact (ht h.1.symm).elim
          | exact (hts h.1).elim | exact (hts h.1.symm).elim

def embedding (n : ℕ) : Site n ↪ Plane := ⟨position, position_injective⟩

lemma coe_embedding (n : ℕ) : ⇑(embedding n) = position := rfl

/-- The unnormalized semiperimeter of a group of sites. -/
def width (S : FS (Site n)) : ℝ :=
  if h : S.Nonempty then meanWidth (S.map (embedding n)) h.map else 0

lemma width_eq (S : FS (Site n)) (h : S.Nonempty) :
    width S = meanWidth (S.map (embedding n)) h.map := by simp [width, h]

lemma width_of_hull {S : FS (Site n)} {V : FS Plane} (hV : V.Nonempty)
    (hVS : V ⊆ S.map (embedding n))
    (hh : (↑(S.map (embedding n)) : Set Plane) ⊆ convexHull ℝ (V : Set Plane)) :
    width S = meanWidth V hV := by
  have hs : S.Nonempty := map_nonempty.mp (hV.mono hVS)
  rw [width_eq _ hs]
  have h := meanWidth_union_of_subset_convexHull hV hh
  refine (meanWidth_congr ?_ _ _).trans h
  ext p
  simp only [mem_union]
  exact ⟨Or.inr, λ hp ↦ hp.elim (λ hv ↦ hVS hv) id⟩

def endsA (n : ℕ) : FS (Site n) := {a 0, a (Fin.last (n+1))}
def endsB (n : ℕ) : FS (Site n) := {b 0, b (Fin.last (n+1))}
def triA (i : Fn n) : FS (Site n) := insert (z i) (endsA n)
def triB (i : Fn n) : FS (Site n) := insert (z i) (endsB n)
def bracket (i : Fn n) : FS (Site n) := {a (interior i), b (interior i)}
def satPair (i j : Fn n) : FS (Site n) := {z i, z j}
def matchPair (i j : Fn n) : FS (Site n) := {a (interior i), a (interior j)}

lemma image_endsA (n : ℕ) : (endsA n).map (embedding n) = {xy 0 0, xy 0 1} := by
  simp [endsA, coe_embedding, position_a, height_zero, height_top]
lemma image_endsB (n : ℕ) :
    (endsB n).map (embedding n) = {xy (spanX n) 0, xy (spanX n) 1} := by
  simp [endsB, coe_embedding, position_b, height_zero, height_top]

lemma width_endsA (n : ℕ) : width (endsA n) = 1 := by
  rw [width_eq (endsA n) (nE _ _)]
  simp [image_endsA, meanWidth_pair, dist_xy_vert]
lemma width_endsB (n : ℕ) : width (endsB n) = 1 := by
  rw [width_eq (endsB n) (nE _ _)]
  simp [image_endsB, meanWidth_pair, dist_xy_vert]

lemma position_in_rect (s : Site n) :
    position s ∈ convexHull ℝ (rectangle 0 (spanX n) 0 1 : Set Plane) := by
  have h := (offset_lt_spanX n).le
  have h' := (offset_pos n).le
  rcases s with j | j | i <;> apply xy_mem_hull_rectangle <;>
    first | exact height_nonneg _ | exact height_le_one _ | linarith

lemma rectangle_eq_ends (n : ℕ) :
    rectangle 0 (spanX n) 0 1 = ((endsA n ∪ endsB n).map (embedding n)) := by
  ext p
  simp only [rectangle, map_union, image_endsA, image_endsB, mem_insert,
    mem_singleton, mem_union]
  tauto

lemma width_of_corners {S : FS (Site n)} (h : endsA n ∪ endsB n ⊆ S) :
    width S = 1 + spanX n := by
  have hsub : rectangle 0 (spanX n) 0 1 ⊆ S.map (embedding n) := by
    rw [rectangle_eq_ends]
    exact map_subset_map.mpr h
  have hh : (↑(S.map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (rectangle 0 (spanX n) 0 1 : Set Plane) := by
    intro p hp
    obtain ⟨s, -, rfl⟩ := mem_map.mp hp
    exact position_in_rect s
  rw [width_of_hull (rectangle_nonempty ..) hsub hh, meanWidth_rectangle]
  simp [abs_of_pos (by linarith [one_lt_spanX n] : 0 < spanX n), aC]

lemma width_univ (n : ℕ) : width (univ : FS (Site n)) = 1 + spanX n :=
  width_of_corners (subset_univ _)

lemma width_fiber_of_anchor (u : Fn (n+2) → Site n) (x : ℝ)
    (hu : ∀ j, position (u j) = xy x (height j)) :
    width (univ.image u) = 1 := by
  have he (j : Fn (n+2)) : xy x (height j) ∈ (univ.image u).map (embedding n) :=
    mem_map.mpr ⟨u j, mem_image.mpr ⟨j, mem_univ _, rfl⟩, hu _⟩
  have hsub : {xy x 0,xy x 1} ⊆ (univ.image u).map (embedding n) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simpa only [height_zero] using he 0
    · obtain rfl := mem_singleton.mp hp
      simpa only [height_top] using he (Fin.last (n+1))
  have hh : (↑((univ.image u).map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (↑({xy x 0,xy x 1} : FS Plane) : Set Plane) := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := mem_image.mp hs
    change position (u j) ∈ _
    rw [hu]
    exact xy_mem_hull_vpair x (height_nonneg _) (height_le_one _)
  rw [width_of_hull (nE _ _) hsub hh, meanWidth_pair]
  simp [dist_xy_vert]

lemma width_fiber_zero (n : ℕ) : width (fiber (0 : Fn (n+2))) = 1 := by
  rw [fiber_zero]
  exact width_fiber_of_anchor a 0 position_a

lemma width_fiber_one (n : ℕ) : width (fiber (1 : Fn (n+2))) = 1 := by
  rw [fiber_one]
  exact width_fiber_of_anchor b (spanX n) position_b

lemma width_singleton (s : Site n) : width {s} = 0 := by
  rw [width_eq _ (singleton_nonempty _)]
  simpa [coe_embedding] using meanWidth_pair (position s) (position s)

lemma width_groups_sum (n : ℕ) : ∑ g : Fn (n+2), width (fiber g) = 2 := by
  rw [sS, sS]
  simp only [Fin.succ_zero_eq_one, width_fiber_zero, width_fiber_one, fiber_satellite, width_singleton]
  norm_num

lemma deficit_pos (n : ℕ) :
    0 < width (univ : FS (Site n)) - ∑ g : Fn (n+2), width (fiber g) := by
  rw [width_univ, width_groups_sum]
  linarith [one_lt_spanX n]

lemma bracket_copy (i : Fn n) :
    width (bracket i ∪ {z i}) = width (bracket i) := by
  let V := (bracket i).map (embedding n)
  have hb : (bracket i).Nonempty := nE _ _
  have hV : V.Nonempty := hb.map
  have hV' : V =
      {xy 0 (height (interior i)), xy (spanX n) (height (interior i))} := by
    simp [V, bracket, coe_embedding, position_a, position_b]
  have hh : (↑(({z i} : FS _).map (embedding n)) : Set Plane) ⊆
      convexHull ℝ (V : Set Plane) := by
    intro p hp
    have hp' : p = position (z i) := by simpa [coe_embedding] using hp
    rw [hp', position_z, hV']
    exact xy_mem_hull_hpair _ (offset_pos n).le (offset_lt_spanX n).le
  have hh' := meanWidth_union_of_subset_convexHull hV hh
  rw [width_eq _ (hb.mono subset_union_left), width_eq _ hb]
  refine (meanWidth_congr ?_ _ _).trans hh'
  ext p
  simp [V]

lemma triangle_bound (u : Fn (n+2) → Site n) (x : ℝ) (i : Fn n)
    (hu : ∀ j, position (u j) = xy x (height j)) (hx : offset n ≤ |x-offset n|) :
    1 + (offset n)^2/4 ≤ width {z i, u 0, u (Fin.last (n+1))} := by
  rw [width_eq _ (nE _ _)]
  have h := meanWidth_triangle_vertical_lower (a := x) (z := offset n)
    (height_nonneg (interior i)) (height_le_one _)
    (offset_pos n).le (by linarith [offset_le_quarter n]) hx
  refine h.trans_eq (meanWidth_congr ?_ _ _)
  ext p
  simp only [map_insert,map_singleton,coe_embedding,hu,height_zero,height_top,
    position_z,mem_insert,mem_singleton]
  tauto

lemma gap_left (i : Fn n) :
    0 < width (triA i) + width (endsB n) - width (triA i ∪ endsB n) := by
  have hh : endsA n ∪ endsB n ⊆ triA i ∪ endsB n :=
    union_subset_union (subset_insert _ _) (Subset.refl _)
  rw [width_of_corners hh, width_endsB]
  have h := triangle_bound a 0 i position_a (by simpa using (le_abs_self (offset n)))
  change 1 + (offset n)^2/4 ≤ width (triA i) at h
  unfold spanX
  nlinarith [sq_pos_of_pos (offset_pos n)]

lemma gap_right (i : Fn n) :
    0 < width (triB i) + width (endsA n) - width (triB i ∪ endsA n) := by
  have hh : endsA n ∪ endsB n ⊆ triB i ∪ endsA n := by
    rw [union_comm]
    exact union_subset_union (subset_insert _ _) (Subset.refl _)
  rw [width_of_corners hh, width_endsA]
  have hx : offset n ≤ |spanX n - offset n| := by
    rw [abs_of_pos (sub_pos.2 (offset_lt_spanX n))]
    linarith [one_lt_spanX n, offset_le_quarter n]
  have h := triangle_bound b (spanX n) i position_b hx
  change 1 + (offset n)^2/4 ≤ width (triB i) at h
  unfold spanX
  nlinarith [sq_pos_of_pos (offset_pos n)]

lemma gap_satellites {i j : Fn n} (hij : i < j) :
    0 < width (satPair i j) + width (matchPair i j) -
      width (satPair i j ∪ matchPair i j) := by
  have S : (satPair i j).Nonempty := nE _ _
  have M : (matchPair i j).Nonempty := nE _ _
  have hrect : (satPair i j ∪ matchPair i j).map (embedding n) =
      rectangle (offset n) 0 (height (interior i)) (height (interior j)) := by
    ext p
    simp only [satPair,matchPair,rectangle,map_union,map_insert,map_singleton,
      coe_embedding,position_z,position_a,mem_union,mem_insert,mem_singleton]
    tauto
  rw [width_eq _ S, width_eq _ M, width_eq _ (S.mono subset_union_left)]
  have he := meanWidth_rectangle (offset n) 0 (height (interior i)) (height (interior j))
  rw [(meanWidth_congr hrect _ (rectangle_nonempty ..)).trans he]
  simp only [satPair,matchPair,map_insert,map_singleton,
    coe_embedding,position_z,position_a,meanWidth_pair,dist_xy_vert,
    sub_zero,abs_of_pos (offset_pos n)]
  rw [abs_of_neg (by linarith [row_spacing hij,offset_pos n] :
    height (interior i) - height (interior j) < 0)]
  linarith [row_spacing hij]

end Placement
end

-- Source module: OAI.Combinatorics.Sunflower.Placement.Rules

/- The finite planar placement realizes the geometric condition for every anchor rule
and has a positive global comparison deficit, all in one complex spectral point. -/

namespace Placement

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {n : ℕ}

lemma endsA_subset_fiber (n : ℕ) : endsA n ⊆ fiber 0 := by
  simp [endsA, insert_subset_iff, mem_fiber, group_a]

lemma endsB_subset_fiber (n : ℕ) : endsB n ⊆ fiber 1 := by
  simp [endsB, insert_subset_iff, mem_fiber, group_b]

lemma exists_rule_sites (q : Rule (Fn (n + 2))) (hq : q ∈ anchorRules 0 1) :
    ∃ d : RuleSites q, d.Works width := by
  apply anchorRules_fin_cases (P := λ q ↦ ∃ d : RuleSites q, d.Works width) _ _ _ _ hq
  · intro i
    refine ⟨⟨{a (interior i)}, {b (interior i)}, {z i}, by simp, by simp, by simp,
        by simp [mem_fiber, group_a], by simp [mem_fiber, group_b], by simp [mem_fiber, group_z]⟩,
        Or.inr ⟨z i, rfl, ?_⟩⟩
    change width (insert (z i) ({a (interior i)} ∪ {b (interior i)})) =
      width ({a (interior i)} ∪ {b (interior i)})
    rw [singleton_union]
    simpa only [bracket, union_singleton] using bracket_copy i
  · intro i
    refine ⟨⟨endsA n, {z i}, endsB n, by simp [endsA], by simp, by simp [endsB],
        endsA_subset_fiber n, by simp [mem_fiber, group_z], endsB_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triA, union_singleton] using gap_left i
  · intro i
    refine ⟨⟨endsB n, {z i}, endsA n, by simp [endsB], by simp, by simp [endsA],
        endsB_subset_fiber n, by simp [mem_fiber, group_z], endsA_subset_fiber n⟩, Or.inl ?_⟩
    simpa [triB, union_singleton] using gap_right i
  · intro i j hij
    refine ⟨⟨{z i}, {z j}, matchPair i j, by simp, by simp, by simp [matchPair],
        by simp [mem_fiber, group_z], by simp [mem_fiber, group_z],
        by simp [matchPair, insert_subset_iff, mem_fiber, group_a]⟩, Or.inl ?_⟩
    simpa [satPair] using gap_satellites hij

/-- A fixed complex point and placement for the `n+2` groups, chosen before the
alphabet or word length. -/
lemma priced_placement (n : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop))
    (hD' : 0 < width (univ : FS (Site n)))
    (prc : ∀ (s : FS (Site n)), s.Nonempty →
      maskDiagonalPrice φ 1 s = width s / width (univ : FS (Site n))) :
    0 < 1 - ∑ g : Fn (n + 2), maskDiagonalPrice φ 1 (fiber g) ∧
      ∀ q ∈ anchorRules (0 : Fn (n + 2)) 1,
        ∃ d : RuleSites q, d.Works (maskDiagonalPrice φ 1) := by
  constructor
  · simp_rw [λ g ↦ prc (fiber g) (fiber_nonempty g)]
    rw [← sum_div, sub_pos, div_lt_one hD']
    exact sub_pos.1 (deficit_pos n)
  · intro q hq
    obtain ⟨d, hd⟩ := exists_rule_sites q hq
    exact ⟨d, d.works_normalize hD' prc hd⟩

end Placement

-- Source module: OAI.Combinatorics.Sunflower.Binary

/- # Pair names for the binary equality filter

For a nonzero direction, eliminate one pivot coordinate by adding a multiple of the
direction. Deleting this coordinate then names the coset of the two-element subgroup.
-/

namespace Binary

abbrev Word (b : ℕ) := Fn b → ZMod 2
abbrev Direction (b : ℕ) := {p : Word b // p ≠ 0}

lemma card_word (b : ℕ) : fc (Word b) = 2 ^ b := by
  simp [Word, ZMod.card]

instance {b : ℕ} : InhP (Direction (b + 1)) :=
  ⟨⟨λ _ ↦ 1, λ h ↦ one_ne_zero (gF h 0)⟩⟩

lemma has_pivot {b : ℕ} (p : Direction b) : ∃ i, p.val i = 1 := by
  by_contra! h
  exact p.property (funext λ i ↦
    (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ (h i))

def pivot {b : ℕ} (p : Direction b) : Fn b :=
  Classical.choose (has_pivot p)

lemma pivot_bit {b : ℕ} (p : Direction b) : p.val (pivot p) = 1 :=
  Classical.choose_spec (has_pivot p)

/-- The smaller alphabet names each unordered pair in direction `p`. -/
def pairName {b : ℕ} (p : Direction (b + 1)) (x : Word (b + 1)) : Word b :=
  λ i ↦ x ((pivot p).succAbove i) + x (pivot p) * p.val ((pivot p).succAbove i)

lemma pairName_eq_iff {b : ℕ} (p : Direction (b + 1)) (x y : Word (b + 1)) :
    pairName p x = pairName p y ↔ x = y ∨ p.val = x + y := by
  constructor
  · intro he
    have hn (i) : x i + x (pivot p) * p.val i = y i + y (pivot p) * p.val i := by
      rcases (pivot p).eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · rw [pivot_bit]
        exact (show ∀ a b : ZMod 2, a + a * 1 = b + b * 1 by decide) _ _
      · exact gF he j
    by_cases hs : x (pivot p) = y (pivot p)
    · exact Or.inl (funext λ i ↦ add_right_cancel ((hs ▸ hn i) : _))
    · exact Or.inr (funext λ i ↦
        (show ∀ a b c d e : ZMod 2, a ≠ b → c + a * e = d + b * e → e = c + d by decide)
          _ _ _ _ _ hs (hn i))
  · rintro (rfl | he)
    · rfl
    · have hp : 1 = x (pivot p) + y (pivot p) := (pivot_bit p).symm.trans (gF he _)
      funext i
      simp only [pairName, he, Pi.add_apply]
      exact (show ∀ a b c d : ZMod 2, 1 = a + b →
        c + a * (c + d) = d + b * (c + d) by decide) _ _ _ _ hp

lemma word_add_self {b : ℕ} (x : Word b) : x + x = 0 :=
  funext λ i ↦ (show ∀ a : ZMod 2, a + a = 0 by decide) (x i)

end Binary

-- Source module: OAI.Combinatorics.Sunflower.CorrectionSpec
section

/- # Local maps for correcting the binary equality test -/

open OAI.LinearAlgebra.SpectralBooks.SiteTensor

open Binary Control

variable {I : Type*} [FT I]

/-- The correction block emits the shared difference when the promised labels disagree. -/
def CorrectionMaps (P T : FS I) (b : ℕ) (U V : Raw.{0} I ℂ) : Prop :=
  ∃ M : Map (λ _ : I => Word (b+1)) U.Leg
      (V.mul (Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1)))).Leg,
    ∀ x y (c : I → Word (b+1)), (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) →
      ∀ o, eval M c U.cf o = V.cf (λ i ↦ (o i).1) *
        ∑ p : Direction (b+1), if p.val = x + y then
          (if (λ i ↦ (o i).2) = (λ _ _ ↦ p) then 1 else 0) else 0

end

-- Source module: OAI.Combinatorics.Sunflower.Filter

/- # One recursive step of the binary equality filter

The first input block preserves a shared direction and runs the smaller filter on the
pair names in that direction. The second block removes the direction left by a mismatch.
-/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

open Binary Control

variable {I : Type*} [FT I]

/-- A promised equality test need only specify its values on controls constant on
each of its two designated sets of sites. -/
def EqualityMaps (P T : FS I) (A : Type) (R Q : Raw.{0} I ℂ) : Prop :=
  ∃ M : Map (λ _ : I => A) R.Leg Q.Leg, ∀ x y (c : I → A),
    (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
      eval M c R.cf o = if x = y then Q.cf o else 0

def readDir {K : FS I} {b : ℕ} (i : I)
    (a : MaskLeg K (Direction (b+1)) i) : Direction (b+1) :=
  if h : i ∈ K then a h else pC inferInstance

def matchMap (K : FS I) {b : ℕ} {R Q : Raw.{0} I ℂ}
    (V : Raw.{0} I ℂ) (M : Map (λ _ : I => Word b) R.Leg Q.Leg) :
    let D := Raw.maskDiagonal ℂ K (Direction (b+1))
    Map (λ _ : I => Word (b+1)) (R.mul (V.mul D)).Leg (Q.mul (V.mul D)).Leg :=
  λ i c o a ↦ M i (pairName (readDir i o.2.2) c) o.1 a.1 *
    (if a.2 = o.2 then 1 else 0)

lemma matchMap_eval {P T : FS I} {b : ℕ} {R Q : Raw.{0} I ℂ}
    (V : Raw.{0} I ℂ) (M : Map (λ _ : I => Word b) R.Leg Q.Leg)
    (hM : ∀ x y (c : I → Word b), (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
      eval M c R.cf o = if x = y then Q.cf o else 0)
    (x y : Word (b+1)) (c : I → Word (b+1))
    (hcP : ∀ i ∈ P, c i = x) (hcT : ∀ i ∈ T, c i = y) :
    let K := P ∪ T
    let D := Raw.maskDiagonal ℂ K (Direction (b+1))
    ∀ o : ∀ i, (Q.mul (V.mul D)).Leg i,
      eval (matchMap K V M) c (R.mul (V.mul D)).cf o =
        Q.cf (λ i ↦ (o i).1) * V.cf (λ i ↦ (o i).2.1) *
        ∑ p : Direction (b+1), if pairName p x = pairName p y then
          (if (λ i ↦ (o i).2.2) = (λ _ _ ↦ p) then 1 else 0) else 0 := by
  intro K D o
  let dir (i : I) := readDir (K := K) i (o i).2.2
  let names (i : I) := pairName (dir i) (c i)
  let N := pre (λ i w ↦ pairName (dir i) w) M
  have h :
      eval (matchMap K V M) c (R.mul (V.mul D)).cf o =
        eval M names R.cf (λ i ↦ (o i).1) *
          (V.cf (λ i ↦ (o i).2.1) * D.cf (λ i ↦ (o i).2.2)) := by
    calc
      _ = eval (prodMap N idMap) c (R.mul (V.mul D)).cf o := by
        apply eval_congr_at
        intros
        rfl
      _ = _ := by
        change eval (prodMap N idMap) c
          (λ a ↦ R.cf (λ i ↦ (a i).1) * (V.mul D).cf (λ i ↦ (a i).2)) o = _
        erw [eval_prodMap N idMap c R.cf (V.mul D).cf o, eval_idMap]
        rfl
  rw [h]
  dsimp only [D, Raw.maskDiagonal, Crossing.basisTensor]
  simp only [mul_sum]
  refine sC rfl λ p _ ↦ ?_
  by_cases hp : (λ i ↦ (o i).2.2) = (λ _ _ ↦ p)
  · have hd (i) (hi : i ∈ K) : dir i = p := by
      simp [dir, readDir, hi, gF hp i]
    have hP (i) (hi : i ∈ P) : names i = pairName p x := by
      simp [names, hd i (mem_union_left T hi), hcP i hi]
    have hT (i) (hi : i ∈ T) : names i = pairName p y := by
      simp [names, hd i (mem_union_right P hi), hcT i hi]
    rw [hM _ _ names hP hT]
    by_cases hxy : pairName p x = pairName p y <;> simp [hp, hxy]
  · by_cases hn : pairName p x = pairName p y
    all_goals simp only [hn, ↓reduceIte]
    all_goals repeat' split
    all_goals first | contradiction | simp
    exact Or.inr (if_neg hp)

/-- Zero-bit labels are all equal, so the scalar identity is the starting filter. -/
lemma equalityMaps_one (P T : FS I) :
    EqualityMaps P T (Word 0) (Raw.one I ℂ) (Raw.one I ℂ) := by
  refine ⟨idMap, λ x y c _ _ o ↦ ?_⟩
  simp [eval_idMap, uE x y]

/-- A direct sum runs the smaller filter in each matching direction and
subtracts its unique erroneous output on unequal inputs. -/
lemma filter_step_maps (j : I) {P T : FS I} {b : ℕ} {R Q U V : Raw.{0} I ℂ}
    (hM : EqualityMaps P T (Word b) R Q) (hC : CorrectionMaps P T b U V) :
    let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1))
    EqualityMaps P T (Word (b+1)) ((R.mul (V.mul D)).add (Q.mul U)) (Q.mul (V.mul D)) := by
  intro D
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C, hC⟩ := hC
  let L := matchMap (P ∪ T) V M
  let N := prodMap (idMap (A := Q.Leg)) C
  refine ⟨diffMap j L N, λ x y c hcP hcT o ↦ ?_⟩
  erw [eval_diffMap j L N c (R.mul (V.mul D)).cf (Q.mul U).cf o]
  rw [show eval L c (R.mul (V.mul D)).cf o = _ from
    matchMap_eval V M (λ a d e h1 h2 z ↦ by
      have h := hM a d e h1 h2 z
      by_cases h' : a = d <;> simpa [h'] using h) x y c hcP hcT o]
  change _ - eval (prodMap (idMap (A := Q.Leg)) C) c
    (λ a ↦ Q.cf (λ i ↦ (a i).1) * U.cf (λ i ↦ (a i).2)) o = _
  erw [eval_prodMap (idMap (A := Q.Leg)) C c Q.cf U.cf o, eval_idMap, hC x y c hcP hcT]
  by_cases he : x = y
  · subst y
    have hn (p : Direction (b+1)) : p.val ≠ 0 := p.property
    simp only [word_add_self, hn, ↓reduceIte, sum_const_zero, m0, sub_zero]
    dsimp only [Raw.mul, D, Raw.maskDiagonal, Crossing.basisTensor]
    rw [← mA]
    congr 1
    refine sC rfl λ p _ ↦ ?_
    split
    · exact if_pos ‹_›
    · exact if_neg ‹_›

  · simp only [pairName_eq_iff, he, false_or, ite_false]
    ring

end OAI.Combinatorics.Sunflower

namespace OAI.LinearAlgebra.SpectralBooks

open scoped Classical NNReal

open SiteTensor

/-- When every site is occupied, the masked diagonal is the full diagonal. -/
lemma SiteTensor.ofRaw_maskDiagonal_univ {I F : Type*} [FT I] [Fld F]
    (α : Type) [FT α] :
    ofRaw (Raw.maskDiagonal F (univ : FS I) α) = ofRaw (Raw.diagonal I F α) := by
  let e (i : I) : MaskLeg univ α i ≃ α :=
    { toFun := λ g ↦ g (mem_univ i)
      invFun := λ a _ ↦ a
      left_inv := λ _ ↦ rfl
      right_inv := λ _ ↦ rfl }
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Raw.diagonal]
  refine sC rfl λ a _ ↦ ?_
  congr 1
  apply propext
  constructor
  · rintro rfl
    rfl
  · exact λ h ↦ funext (λ i ↦ funext (λ _ ↦ gF h i))

end OAI.LinearAlgebra.SpectralBooks

namespace OAI.Combinatorics.Sunflower

-- Source module: OAI.Combinatorics.Sunflower.Prices
section

/- # Diagonal prices and the equality-filter cost recurrence -/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {I F : Type*} [FT I] [InhP I] [Fld F]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop))

/-- Naming the labels by any finite nonempty alphabet preserves the price formula. -/
lemma rawLogPrice_maskDiagonal_card (c : ℝ) (S : FS I) (hS : S.Nonempty)
    (α : Type) [FT α] [InhP α] :
    rawLogPrice φ c (Raw.maskDiagonal F S α) =
      maskDiagonalPrice φ c S * lb 2 (fc α) := by
  have he := ofRaw_maskDiagonal_equiv (K := F) S hS (eF α)
  calc
    _ = rawLogPrice φ c (Raw.maskDiagonal F S (Fn (fc α))) :=
      gA (λ z ↦ c * lb 2 (φ.val z : ℝ)) he
    _ = _ := rawLogPrice_maskDiagonal φ c S hS Fintype.card_pos

/-- The value before taking logarithms, for an arbitrary finite alphabet. -/
lemma spectralValue_maskDiagonal_card (S : FS I) (hS : S.Nonempty)
    (α : Type) [FT α] [InhP α] :
    (φ.val (ofRaw (Raw.maskDiagonal F S α)) : ℝ) =
      (fc α : ℝ) ^ maskDiagonalPrice φ 1 S := by
  have hp : 0 < (φ.val (ofRaw (Raw.maskDiagonal F S α)) : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le
      (one_le_raw_spectralValue φ _ (Raw.maskDiagonal_ne_zero S hS α))
  have hc : 0 < (fc α : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn hp
    (rP hc _)
  rw [lP hc]
  simpa only [rawLogPrice, iM] using rawLogPrice_maskDiagonal_card φ 1 S hS α

/-- The full support costs one unit per shared bit at every normalized point. -/
lemma maskDiagonalPrice_univ (c : ℝ) :
    maskDiagonalPrice φ c (univ : FS I) = c := by
  have hv := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} I F) = 2 at hv
  simp [maskDiagonalPrice, rawLogPrice, ofRaw_maskDiagonal_univ, ofRaw_diagonal_fin_eq_natCast, hv]

lemma maskDiagonalPrice_le_one (S : FS I) : maskDiagonalPrice φ 1 S ≤ 1 := by
  simpa only [maskDiagonalPrice_univ] using
    maskDiagonalPrice_mono φ (zero_le_one : (0 : ℝ) ≤ 1) (subset_univ S)

/-- Value of a raw tensor as a real number. -/
abbrev spectralValue (X : Raw.{0} I F) : ℝ := (φ.val (ofRaw X) : ℝ)

lemma spectralValue_pos {X : Raw.{0} I F} (h : X.cf ≠ 0) : 0 < spectralValue φ X := by
  exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X h)

lemma spectralValue_mul (X Y : Raw.{0} I F) :
    spectralValue φ (X.mul Y) = spectralValue φ X * spectralValue φ Y := by
  simp only [spectralValue, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul]

lemma spectralValue_add (X Y : Raw.{0} I F) :
    spectralValue φ (X.add Y) = spectralValue φ X + spectralValue φ Y := by
  simp only [spectralValue, ofRaw_add, φ.property.2.2.1, NNReal.coe_add]

/-- The exact ratio recurrence for one equality-filter step, with `D` the
diagonal bearing the nonzero matching index. The direct sum is taken on the
whole set of sites, so the denominator retains the ambient price of `D`. -/
lemma spectralRatio_filter_step (R Q U V D : Raw.{0} I F)
    (hQ : Q.cf ≠ 0) (hV : V.cf ≠ 0) (hD : D.cf ≠ 0) :
    spectralValue φ ((R.mul (V.mul D)).add (Q.mul U)) /
        spectralValue φ (Q.mul (V.mul D)) =
      spectralValue φ R / spectralValue φ Q +
        spectralValue φ U / (spectralValue φ V * spectralValue φ D) := by
  simp only [spectralValue_add, spectralValue_mul]
  field_simp [(spectralValue_pos φ hQ).ne', (spectralValue_pos φ hV).ne',
    (spectralValue_pos φ hD).ne']

end

-- Source module: OAI.Combinatorics.Sunflower.Summability
section

/- # Summing the costs of recursive equality tests -/

/-- Each increment uses up at most the difference between two successive
terms of a geometrically decreasing reserve. -/
lemma filterRatio_bounded_of_affine {f : ℕ → ℝ} {A d : ℝ} (hd : 0 < d)
    (hstep : ∀ b : ℕ, f (b + 1) ≤ f b + (2 : ℝ) ^ (A - d * (b : ℝ))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b, f b ≤ M := by
  let q := (2 : ℝ) ^ (-d)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hd)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  let reserve := (2 : ℝ) ^ A / (1 - q)
  have hr : reserve * (1 - q) = (2 : ℝ) ^ A := by
    exact div_mul_cancel₀ _ (sub_ne_zero.2 hq.ne')
  have hr₀ : 0 ≤ reserve := div_nonneg (Real.rpow_nonneg (by norm_num) _) (sub_nonneg.2 hq.le)
  have budget (b : ℕ) : f b + reserve * q ^ b ≤ f 0 + reserve := by
    induction b with
    | zero => simp
    | succ b ih =>
      have h := hstep b
      rw [show A - d * (b : ℝ) = A + -d * (b : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul_natCast (by norm_num)] at h
      change f (b + 1) ≤ f b + (2 : ℝ) ^ A * q ^ b at h
      rw [← hr] at h
      rw [pow_succ]
      linarith only [h, ih]
  refine ⟨max 1 (f 0 + reserve), le_max_left .., λ b ↦ ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg hr₀ (pow_nonneg hq₀ _))).trans
    ((budget b).trans (le_max_right ..))

/-- There are at least `2^b` nonzero matching indices on `b+1` bits. -/
lemma matchingIndex_log_lower (b : ℕ) :
    (b : ℝ) ≤ lb 2 ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
  have h : 2 ^ b ≤ 2 ^ (b + 1) - 1 := by
    have hp : 0 < 2 ^ b := pow_pos (by decide) _
    rw [pow_succ]
    omega
  have h' : (2 : ℝ) ^ b ≤ ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := mod_cast h
  have hp : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := (pow_pos (by norm_num) _).trans_le h'
  apply (Real.le_logb_iff_rpow_le (by norm_num) hp).2
  simpa using h'

/-- Dividing a correction by the price of all nonzero matching indices
leaves an exponentially decaying increment. The correction cost is measured
in base-two logarithms. -/
lemma filterIncrement_le_of_cost (b : ℕ) {u v θ d B : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hθ : 0 ≤ θ)
    (hc : lb 2 u - lb 2 v ≤ (θ - d) * ((b : ℝ) + 1) + B) :
    u / (v * ((2 ^ (b + 1) - 1 : ℕ) : ℝ) ^ θ) ≤
      (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := by
  have hl : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : b + 1 ≠ 0))
  have hpow := rP hl θ
  apply (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hu (mul_pos hv hpow))).1
  rw [Real.logb_div hu.ne' (mul_pos hv hpow).ne', lM hv.ne' hpow.ne',
    lP hl]
  linarith only [hc, mul_le_mul_of_nonneg_left (matchingIndex_log_lower b) hθ]

/-- For any strictly positive gap a single integral coding parameter makes
the two broadcast overhead slopes strictly smaller than half the gap. -/
lemma exists_broadcastParameter {θ g : ℝ} (hg : 0 < g) :
    ∃ h : ℕ, 1 ≤ h ∧ (12 / (h : ℝ)) * θ < g / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (24 * θ / g)
  refine ⟨n + 1, by omega, ?_⟩
  have hn' : 24 * θ < (n : ℝ) * g := (div_lt_iff₀ hg).mp hn
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (↑(n + 1) : ℝ))).mpr
  push_cast
  linarith

end

-- Source module: OAI.Combinatorics.Sunflower.Alphabet
section

/- # Transporting an arbitrary finite alphabet to binary words -/

variable {I α β : Type*}

/-- A one-hot encoding into `n` bits works for every cardinal, including zero. -/
def Binary.alphabetEmbedding (n : ℕ) : Fn n ↪ Binary.Word n where
  toFun x i := if x = i then 1 else 0
  inj' x y h := by
    by_contra hne
    exact hne (show y = x by simpa using gF h x).symm

end

-- Source module: OAI.Combinatorics.Sunflower.FilterBound
section

/- # A uniform price for testing equality

The resource ratio at each step increases by the cost of one correction divided
by the value of the diagonal of all nonzero directions. A strictly positive
gap makes the resulting increments summable independently of the alphabet.
-/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

open Binary Control

variable {I : Type*} [FT I] [InhP I]

lemma coeff_ne_zero_of_value_pos
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    {X : Raw.{0} I ℂ} (hX : 0 < spectralValue φ X) : X.cf ≠ 0 := by
  intro h
  simp [spectralValue, (ofRaw_eq_zero_iff X).mpr h, φ.property.1] at hX

omit [InhP I] in
/-- A filter remains correct after restricting its controls to an embedded alphabet. -/
lemma EqualityMaps.precompose {P T : FS I} {R Q : Raw.{0} I ℂ}
    {A B : Type} (e : B ↪ A) (h : EqualityMaps P T A R Q) :
    EqualityMaps P T B R Q := by
  obtain ⟨M, hM⟩ := h
  refine ⟨pre (λ _ ↦ e) M, ?_⟩
  intro x y c hc₁ hc₂ o
  rw [eval_pre, hM (e x) (e y) (λ i ↦ e (c i))
    (λ i hi ↦ gA e (hc₁ i hi)) (λ i hi ↦ gA e (hc₂ i hi))]
  simp

lemma bounded_filter_induction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : FS I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hbase : EqualityMaps P T (Word 0) (Raw.one I ℂ) (Raw.one I ℂ))
    (hstep : ∀ (b : ℕ) (R Q : Raw.{0} I ℂ), EqualityMaps P T (Word b) R Q →
      ∃ U V : Raw.{0} I ℂ, U.cf ≠ 0 ∧ V.cf ≠ 0 ∧
        rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
          (maskDiagonalPrice φ 1 (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
        let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b + 1))
        EqualityMaps P T (Word (b + 1))
          ((R.mul (V.mul D)).add (Q.mul U)) (Q.mul (V.mul D))) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.cf ≠ 0 ∧ Q.cf ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fn n) R Q := by
  let θ := maskDiagonalPrice φ 1 (P ∪ T)
  let f : ℕ → ℝ := Nat.rec 1 (λ b f ↦ f + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)))
  have hf (b : ℕ) : f (b + 1) = f b + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := rfl
  obtain ⟨M, hM, hbd⟩ := filterRatio_bounded_of_affine hd (λ b ↦ (hf b).le)
  have hlevels (b : ℕ) : ∃ R Q : Raw.{0} I ℂ, R.cf ≠ 0 ∧ Q.cf ≠ 0 ∧
      spectralValue φ R / spectralValue φ Q ≤ f b ∧ EqualityMaps P T (Word b) R Q := by
    induction b with
    | zero =>
      have hn : (Raw.one.{0} I ℂ).cf ≠ 0 := by
        exact λ he ↦ one_ne_zero (gF he (λ _ ↦ PUnit.unit))
      refine ⟨_, _, hn, hn, ?_, hbase⟩
      simp [f, (spectralValue_pos φ hn).ne']
    | succ b ih =>
      obtain ⟨R, Q, hR, hQ, hratio, hmaps⟩ := ih
      obtain ⟨U, V, hU, hV, hc, hnext⟩ := hstep b R Q hmaps
      let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1))
      have hD : D.cf ≠ 0 := Raw.maskDiagonal_ne_zero _ hK _
      have hvalD : spectralValue φ D = ((2 ^ (b+1) - 1 : ℕ) : ℝ) ^ θ := by
        simpa [D, θ] using spectralValue_maskDiagonal_card φ (P ∪ T) hK (Direction (b+1))
      have hinc := filterIncrement_le_of_cost b (d := d) (B := B) (spectralValue_pos φ hU)
        (spectralValue_pos φ hV) (maskDiagonalPrice_nonneg φ zero_le_one (P ∪ T))
        (by simpa [rawLogPrice, spectralValue] using hc)
      have hR' : 0 < spectralValue φ ((R.mul (V.mul D)).add (Q.mul U)) := by
        simp only [spectralValue_add, spectralValue_mul]
        exact add_pos (mul_pos (spectralValue_pos φ hR)
          (mul_pos (spectralValue_pos φ hV) (spectralValue_pos φ hD)))
          (mul_pos (spectralValue_pos φ hQ) (spectralValue_pos φ hU))
      have hQ' : 0 < spectralValue φ (Q.mul (V.mul D)) := by
        simp only [spectralValue_mul]
        exact mul_pos (spectralValue_pos φ hQ)
          (mul_pos (spectralValue_pos φ hV) (spectralValue_pos φ hD))
      refine ⟨_, _, coeff_ne_zero_of_value_pos φ hR', coeff_ne_zero_of_value_pos φ hQ', ?_, hnext⟩
      rw [spectralRatio_filter_step φ R Q U V D hQ hV hD, hvalD, hf]
      exact add_le_add hratio hinc
  refine ⟨lb 2 M, λ n ↦ ?_⟩
  obtain ⟨R, Q, hR, hQ, hratio, hmaps⟩ := hlevels n
  refine ⟨R, Q, hR, hQ, ?_, hmaps.precompose (alphabetEmbedding n)⟩
  have hposR := spectralValue_pos φ hR
  have hposQ := spectralValue_pos φ hQ
  have hl := lbM (by norm_num : (1 : ℝ) < 2)
    (div_pos hposR hposQ) (hratio.trans (hbd n))
  simpa [rawLogPrice, spectralValue, Real.logb_div hposR.ne' hposQ.ne'] using hl

/-- Corrections with a strictly smaller slope than the price of the direction
diagonal yield bounded-cost equality filters for every finite alphabet. -/
lemma exists_equality_filter_of_corrections
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : FS I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hcorr : ∀ b : ℕ, ∃ U V : Raw.{0} I ℂ, U.cf ≠ 0 ∧ V.cf ≠ 0 ∧
      rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
        (maskDiagonalPrice φ 1 (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
      CorrectionMaps P T b U V) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.cf ≠ 0 ∧ Q.cf ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fn n) R Q := by
  apply bounded_filter_induction φ P T hK hd (B := B)
  · exact equalityMaps_one P T
  · intro b R Q hmaps
    obtain ⟨U, V, hU, hV, hc, hC⟩ := hcorr b
    exact ⟨U, V, hU, hV, hc, filter_step_maps (pC inferInstance) hmaps hC⟩

end

-- Source module: OAI.Combinatorics.Sunflower.Fourier
section

/- # Character matrices for a shared-label resource

A mask diagonal with the character group as labels implements a zero-sum
constraint. Each matrix can depend on a local control and a local output index.
-/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {I : Type*} [FT I]

/-- Contracting matrices with a partial diagonal only sums over its shared label. -/
lemma maskDiagonal_apply {α : Type} [FT α] (K : FS I)
    (M : ∀ i, MaskLeg K α i → ℂ) :
    (∑ a : ∀ i, (Raw.maskDiagonal ℂ K α).Leg i,
      (Raw.maskDiagonal ℂ K α).cf a * ∏ i, M i (a i)) =
      ∑ t : α, ∏ i, M i (λ _ ↦ t) :=
  contract_maskDiagonal (K := ℂ) (B := λ _ ↦ Unit) K α (λ i _ ↦ M i) (λ _ ↦ ())

variable {Γ : Type} [AddCommGroup Γ] [FT Γ] {C B : I → Type*}

/-- The matrix at each site evaluates the shared character on its local
contribution. A designated site supplies the single normalization factor. -/
def fourierMatrix (K : FS I) (i₀ : I) (phase : ∀ i, C i → B i → Γ)
    (i : I) (c : C i) (x : B i) (a : MaskLeg K (AddChar Γ ℂ) i) : ℂ :=
  (if i = i₀ then (fc Γ : ℂ)⁻¹ else 1) *
  if h : i ∈ K then a h (phase i c x) else 1

omit [FT Γ] in
lemma char_sum {ι : Type*} (s : FS ι) (f : ι → Γ) (χ : AddChar Γ ℂ) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using fI with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

/-- Fourier contraction implements the indicator that the sum of the local
contributions in the mask vanishes. -/
lemma fourierMatrix_apply (K : FS I) (i₀ : I) (phase : ∀ i, C i → B i → Γ)
    (c : ∀ i, C i) (x : ∀ i, B i) :
    (∑ a : ∀ i, (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).Leg i,
      (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).cf a *
        ∏ i, fourierMatrix K i₀ phase i (c i) (x i) (a i)) =
      if (∑ i ∈ K, phase i (c i) (x i)) = 0 then (1 : ℂ) else 0 := by
  rw [maskDiagonal_apply]
  have hterm (χ : AddChar Γ ℂ) :
      (∏ i, fourierMatrix K i₀ phase i (c i) (x i) (λ _ ↦ χ)) =
        (fc Γ : ℂ)⁻¹ * χ (∑ i ∈ K, phase i (c i) (x i)) := by
    simp only [fourierMatrix, prod_mul_distrib, prod_ite_eq', mem_univ,
      ite_true, char_sum]
    congr 1
    simp [prod_ite_mem, univ_inter]
  simp_rw [hterm]
  rw [← mul_sum, AddChar.sum_apply_eq_ite]
  split_ifs <;> simp [Fintype.card_ne_zero]

/-- The controlled-map form used for composing the zero-sum predicate with
other restrictions. -/
lemma eval_fourierMatrix (K : FS I) (i₀ : I) (phase : ∀ i, C i → B i → Γ)
    (c : ∀ i, C i) (x : ∀ i, B i) :
    @Control.eval I C (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).Leg B _
        (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).finL
        (fourierMatrix K i₀ phase) c (Raw.maskDiagonal ℂ K (AddChar Γ ℂ)).cf x =
      if (∑ i ∈ K, phase i (c i) (x i)) = 0 then (1 : ℂ) else 0 :=
  fourierMatrix_apply K i₀ phase c x

end

-- Source module: OAI.Combinatorics.Sunflower.BroadcastCode
section

/- # Finite codes for broadcasting a common label -/

/-- A code for broadcasting a shared label. Each control point lies on the same
sphere. For a fixed control point the source indices lie on another sphere,
in a hyperplane perpendicular to that control. -/
structure BroadcastCode (m q N : ℕ) where
  H : Fn N ↪ (Fn m → Fn q)
  V : Fn N → Fn N ↪ (Fn m → Fn q)
  H_norm : ∀ x y, (∑ j, (H x j : ℕ) ^ 2) = ∑ j, (H y j : ℕ) ^ 2
  V_norm : ∀ x y z, (∑ j, (V x y j : ℕ) ^ 2) = ∑ j, (V x z j : ℕ) ^ 2
  dot_eq : ∀ x y z, (∑ j, (H x j : ℕ) * (V x y j : ℕ)) =
                      ∑ j, (H x j : ℕ) * (V x z j : ℕ)

namespace BroadcastCode

lemma exists_constant_embedding {α β : Type*} [FT α] [FT β]
    [InhP β] {N : ℕ} (f : α → β)
    (h : fc β * N ≤ fc α) :
    ∃ e : Fn N ↪ α, ∀ x y, f (e x) = f (e y) := by
  obtain ⟨v, hv⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fn N) (by simpa using hv)
  have hf (x : Fn N) : f (e x) = v := by
    simpa using he (Set.mem_range_self x)
  exact ⟨e, λ x y ↦ (hf x).trans (hf y).symm⟩

def dot {m q : ℕ} (a b : Fn m → Fn q) : ℕ :=
  ∑ j, (a j : ℕ) * (b j : ℕ)

lemma dot_le {m q : ℕ} (a b : Fn m → Fn q) :
    dot a b ≤ m * (q - 1) ^ 2 := by
  have hab (j : Fn m) : (a j : ℕ) * (b j : ℕ) ≤ (q - 1) ^ 2 := by
    have ha := (a j).isLt
    have hb := (b j).isLt
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    _ ≤ ∑ _j : Fn m, (q - 1) ^ 2 := sum_le_sum λ j _ ↦ hab j
    _ = _ := by simp

/-- Squared norms and inner products take at most `1 + m * (q-1)^2`
values each. The product bound guarantees enough labels even when both are
prescribed by a common fiber. -/
lemma nonempty_of_card {m q N : ℕ}
    (h : (1 + m * (q - 1) ^ 2) ^ 2 * N ≤ q ^ m) :
    InhP (BroadcastCode m q N) := by
  let B := 1 + m * (q - 1) ^ 2
  have hB : 0 < B := by dsimp [B]; omega
  let : NeZero B := ⟨Nat.ne_of_gt hB⟩
  let val (a b : Fn m → Fn q) : Fn B := ⟨dot a b, by
    have := dot_le a b
    dsimp [B]
    omega⟩
  let radius (b : Fn m → Fn q) := val b b
  have h₂ : fc (Fn B × Fn B) * N ≤ fc (Fn m → Fn q) := by
    simpa [B, pow_two] using h
  obtain ⟨H, hH⟩ := exists_constant_embedding
    (λ b : Fn m → Fn q => (radius b, radius b)) h₂
  have hV (x : Fn N) := exists_constant_embedding
    (λ b : Fn m → Fn q => (radius b, val (H x) b)) h₂
  choose V hV using hV
  refine ⟨⟨H, V, ?_, ?_, ?_⟩⟩
  · intro x y
    simpa [radius, val, dot, pow_two] using
      gA (λ z : Fn B × Fn B => z.1.val) (hH x y)
  · intro x y z
    simpa [radius, val, dot, pow_two] using
      gA (λ p : Fn B × Fn B => p.1.val) (hV x y z)
  · intro x y z
    exact gA (λ p : Fn B × Fn B => p.2.val) (hV x y z)

end BroadcastCode
end

-- Source module: OAI.Combinatorics.Sunflower.BroadcastParameters

/-
# Parameter bounds for broadcasting a shared label

For the qualitative sunflower theorem, the broadcast slope may exceed one by
any prescribed positive amount.  Fix the box dimension `h + 6` in advance,
then increase its side length with the number of bits.  This gives slope
`1 + 6 / h` with an additive constant independent of the alphabet.
-/

namespace BroadcastParameters

/-- The dimension of the integer box. Six coordinates pay for two pigeonhole losses. -/
def dim (h : ℕ) : ℕ := h + 6

/-- Bit depth of each coordinate. -/
def depth (h b : ℕ) : ℕ := b / h + dim h + 2

def side (h b : ℕ) : ℕ := 2 ^ depth h b

/-- Every coordinate of either side of the broadcast relation lies below this modulus. -/
def modulus (h b nS : ℕ) : ℕ := 2 ^ (depth h b + nS)

def bits (h b nS : ℕ) : ℕ := (depth h b + nS) * dim h

lemma modulus_pos (h b nS : ℕ) : 0 < modulus h b nS := by
  unfold modulus
  positivity

lemma side_pos (h b : ℕ) : 0 < side h b := by
  unfold side
  positivity

lemma modulus_pow_dim (h b nS : ℕ) :
    modulus h b nS ^ dim h = 2 ^ bits h b nS := by
  rw [modulus, bits, pow_mul]

lemma no_wrap (h b nS : ℕ) :
    nS * (side h b - 1) < modulus h b nS := by
  rw [modulus, pow_add, mC (2 ^ depth h b)]
  exact lt_of_le_of_lt (lL _ (Nat.sub_le (side h b) 1))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := nS)) (side_pos h b))

lemma box_bucket_bound (h b : ℕ) :
    1 + dim h * (side h b - 1)^2 ≤ (side h b)^3 := by
  let m := dim h
  let q := side h b
  have hmq : m + 1 ≤ q := by
    have hmd : m ≤ depth h b :=
      (Nat.le_add_left m (b / h)).trans (Nat.le_add_right _ 2)
    have hd := Nat.lt_two_pow_self (n := depth h b)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hmd hd)
  have hq : 0 < q := side_pos h b
  have sq : 1 ≤ q^2 := Nat.succ_le_of_lt (pow_pos hq 2)
  calc
    1 + m * (q - 1)^2 ≤ q^2 + m * q^2 := by
      gcongr
      exact Nat.sub_le _ _
    _ = (m + 1) * q^2 := by ring
    _ ≤ q * q^2 := leMulR _ hmq
    _ = q^3 := by ring

lemma code_capacity {h : ℕ} (hh : 0 < h) (b : ℕ) :
    (1 + dim h * (side h b - 1)^2)^2 * 2^b ≤ side h b ^ dim h := by
  have hb : b ≤ depth h b * h := by
    have hr := Nat.mod_lt b hh
    have hdiv := Nat.div_add_mod b h
    unfold depth
    rw [Nat.add_mul, Nat.add_mul, mC (b / h)]
    omega
  have hcap : 2^b ≤ side h b ^ h := by
    rw [side, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hb
  calc
    _ ≤ ((side h b)^3)^2 * side h b ^ h := by
      gcongr
      exact box_bucket_bound h b
    _ = side h b ^ (h + 6) := by rw [← pow_mul, pow_add, mC]

/-- A size bound on the exponent of the diagonal resource. The overhead is
independent of the bit length once the slope parameter and sites are fixed. -/
lemma bits_le {h : ℕ} (hh : 0 < h) (b nS : ℕ) :
    (bits h b nS : ℝ) ≤ (1 + 6 / (h : ℝ)) * b +
      (dim h : ℝ) * ((dim h : ℝ) + 2 + nS) := by
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hdiv : ((b / h : ℕ) : ℝ) ≤ b / h := Nat.cast_div_le
  unfold bits depth
  push_cast
  calc
    _ ≤ ((b : ℝ) / h + dim h + 2 + nS) * dim h := by gcongr
    _ = _ := by
      unfold dim
      push_cast
      field_simp
      ring

end BroadcastParameters

-- Source module: OAI.Combinatorics.Sunflower.Rigidity
section

/- Rigidity of the integer relation used to broadcast a shared label. -/

open Finset

lemma sphere_rigidity_int {D Z : Type*} [FT D] [FT Z]
    (u : D → ℤ) (w : Z → D → ℤ)
    (hn : ∀ z, ∑ i, (w z i)^2 = ∑ i, (u i)^2)
    (hd : ∑ z, ∑ i, u i * w z i = fc Z * ∑ i, (u i)^2) :
    ∀ z, w z = u := by
  have hdist (z : Z) :
      ∑ i, (w z i - u i)^2 = 2 * ((∑ i, (u i)^2) - ∑ i, u i * w z i) := by
    calc
      _ = ∑ i, ((w z i)^2 + (u i)^2 - 2 * (u i * w z i)) :=
        sC rfl λ i _ ↦ by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hn]; ring
  have hz : ∑ z, ∑ i, (w z i - u i)^2 = 0 := by
    simp_rw [hdist]
    rw [← mul_sum, sum_sub_distrib, hd, sum_const, card_univ, nsmul_eq_mul]
    ring
  intro z
  have hz' := (sum_eq_zero_iff_of_nonneg (λ z _ ↦ sum_nonneg
    λ i _ ↦ sq_nonneg (w z i - u i))).mp hz z (mem_univ _)
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (λ i _ ↦ sq_nonneg (w z i - u i))).mp
    hz' i (mem_univ _)
  exact sub_eq_zero.1 ((sq_eq_zero_iff).mp hi)

lemma sphere_rigidity {D Z : Type*} [FT D] [FT Z]
    (u : D → ℕ) (w : Z → D → ℕ)
    (hn : ∀ z, ∑ i, (w z i)^2 = ∑ i, (u i)^2)
    (hd : ∑ z, ∑ i, u i * w z i = fc Z * ∑ i, (u i)^2) :
    ∀ z, w z = u := by
  have he := sphere_rigidity_int (λ i ↦ (u i : ℤ)) (λ z i ↦ (w z i : ℤ))
    (λ z ↦ by exact_mod_cast hn z) (mod_cast hd)
  intro z
  funext i
  exact_mod_cast gF (he z) i

lemma dot_sum {D Z : Type*} [FT D] [FT Z]
    (u : D → ℕ) (w : Z → D → ℕ) :
    ∑ i, u i * (∑ z, w z i) = ∑ z, ∑ i, u i * w z i := by
  simp_rw [mul_sum]
  exact sum_comm

lemma dot_multiple {D : Type*} [FT D]
    (u v : D → ℕ) (c : ℕ) :
    ∑ i, u i * (c * v i) = c * ∑ i, u i * v i := by
  rw [mul_sum]
  exact sC rfl λ i _ ↦ Nat.mul_left_comm _ _ _

/-- On a common sphere for targets and a common spherical slice for sources,
the integer broadcast relation picks out the desired diagonal exactly.
The distinguished source has value `v₀` and the other sources are indexed by `J`. -/
lemma broadcast_relation_iff {D Z J : Type*} [FT D] [FT Z] [FT J]
    (u v₀ : D → ℕ) (g : Z → D → ℕ) (v : J → D → ℕ)
    (hg : ∀ z, ∑ i, (g z i)^2 = ∑ i, (u i)^2)
    (hv : ∀ j, ∑ i, (v j i)^2 = ∑ i, (v₀ i)^2)
    (huv : ∀ j, ∑ i, u i * v j i = ∑ i, u i * v₀ i) :
    (∀ i, (∑ z, g z i) + fc J * v₀ i = fc Z * u i + ∑ j, v j i) ↔
      (∀ z, g z = u) ∧ ∀ j, v j = v₀ := by
  constructor
  · intro h
    have hpair := sC (s₁ := (univ : FS D)) rfl
      (λ i _ ↦ gA (u i * ·) (h i))
    simp only [Nat.mul_add, sum_add_distrib, dot_sum, dot_multiple] at hpair
    simp_rw [huv] at hpair
    simp only [sum_const, card_univ, nsmul_eq_mul] at hpair
    have htarget : ∀ z, g z = u := by
      apply sphere_rigidity u g hg
      simpa only [sq, Nat.cast_id, Nat.add_right_cancel_iff] using hpair
    have hsource (i : D) : (∑ j, v j i) = fc J * v₀ i := by
      simpa only [htarget, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.add_left_cancel_iff]
        using (h i).symm
    refine ⟨htarget, sphere_rigidity v₀ v hv ?_⟩
    simp_rw [sq]
    rw [← dot_sum, ← dot_multiple]
    simp_rw [hsource]
  · rintro ⟨ht, hs⟩ i
    simp [ht, hs]

lemma sum_box_le {q : ℕ} {I : Type*} [FT I] (f : I → ℕ) (hf : ∀ x, f x ≤ q - 1) :
    ∑ x, f x ≤ fc I * (q - 1) := by
  simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : FS I))
    (g := λ _ ↦ q - 1) (λ x _ ↦ hf x)

/-- The same test inside a product of cyclic groups. The modulus exceeds
both sides of the coordinatewise integer equation. -/
lemma broadcast_mod_relation_iff {D Z J : Type*} [FT D] [FT Z] [FT J]
    {q L : ℕ} (hL : (fc Z + fc J) * (q - 1) < L)
    (u v₀ : D → ℕ) (g : Z → D → ℕ) (v : J → D → ℕ)
    (bu : ∀ i, u i ≤ q - 1) (bv₀ : ∀ i, v₀ i ≤ q - 1)
    (bg : ∀ z i, g z i ≤ q - 1) (bv : ∀ j i, v j i ≤ q - 1)
    (hg : ∀ z, ∑ i, (g z i)^2 = ∑ i, (u i)^2)
    (hv : ∀ j, ∑ i, (v j i)^2 = ∑ i, (v₀ i)^2)
    (huv : ∀ j, ∑ i, u i * v j i = ∑ i, u i * v₀ i) :
    ((∑ z, λ i ↦ (g z i : ZMod L)) + fc J • (λ i ↦ (v₀ i : ZMod L)) =
       fc Z • (λ i ↦ (u i : ZMod L)) + ∑ j, λ i ↦ (v j i : ZMod L)) ↔
      (∀ z, g z = u) ∧ ∀ j, v j = v₀ := by
  rw [← broadcast_relation_iff u v₀ g v hg hv huv]
  rw [add_mul] at hL
  constructor
  · intro h i
    have h₁ := lt_of_le_of_lt (Nat.add_le_add (sum_box_le (g · i) (bg · i))
      (lL _ (bv₀ i))) hL
    have h₂ := lt_of_le_of_lt (Nat.add_le_add (lL _ (bu i))
      (sum_box_le (v · i) (bv · i))) hL
    have e : (((∑ z, g z i) + fc J * v₀ i : ℕ) : ZMod L) =
        ((fc Z * u i + ∑ j, v j i : ℕ) : ZMod L) := by
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul,
        Pi.mul_apply, Pi.natCast_apply, nM, nA, Nat.cast_sum] using gF h i
    simpa only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using
      gA ZMod.val e
  · intro h
    funext i
    simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul,
      Pi.mul_apply, Pi.natCast_apply, nM, nA, Nat.cast_sum] using
      gA (Nat.cast (R := ZMod L)) (h i)

end

-- Source module: OAI.Combinatorics.Sunflower.Broadcast
section

/- # Controlled broadcasting by character orthogonality -/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {I A : Type} [FT I] [DEq I] [FT A]

/-- A restriction controlled at its source sites that reproduces the common
source label at the target sites while returning a fixed resource. -/
def Broadcasts (P T : FS I) (A : Type) (R Q : Raw.{0} I ℂ) : Prop :=
  ∃ M : Control.Map (λ _ : I => A) R.Leg (λ i ↦ Q.Leg i × MaskLeg T A i),
    ∀ (a : A) (c : I → A), (∀ i ∈ P, c i = a) →
      ∀ y, Control.eval M c R.cf y = Q.cf (λ i ↦ (y i).1) *
        (if (λ i ↦ (y i).2) = (λ _ _ ↦ a) then 1 else 0)

/-- The distinguished source contributes both the control and the reference
source index. Other source indices enter with negative sign. -/
def phase {Γ : Type} [AddCommGroup Γ] (P T : FS I) (s : I)
    (H : A → Γ) (V : A → A → Γ) (i : I) (c : A)
    (y : MaskLeg P A i × MaskLeg T A i) : Γ :=
  if hp : i ∈ P then
    if i = s then (P.erase s).card • V c (y.1 hp) - T.card • H c
    else -V c (y.1 hp)
  else if ht : i ∈ T then H (y.2 ht) else 0

omit [FT I] [FT A] in
lemma sum_phase {Γ : Type} [AddCommGroup Γ] (P T : FS I)
    (hPT : Disjoint P T) (s : I) (hs : s ∈ P)
    (H : A → Γ) (V : A → A → Γ) (a : A) (c : I → A)
    (hc : ∀ i ∈ P, c i = a) (y : ∀ i, MaskLeg P A i × MaskLeg T A i) :
    (∑ i ∈ P ∪ T, phase P T s H V i (c i) (y i)) = 0 ↔
      (∑ z : T, H ((y z).2 z.property)) + (P.erase s).card • V a ((y s).1 hs) =
        T.card • H a + ∑ j : P.erase s, V a ((y j).1 (mem_of_mem_erase j.property)) := by
  let f (i : I) := phase P T s H V i (c i) (y i)
  have hex : (∑ i ∈ P.erase s, f i) =
      -(∑ j : P.erase s, V a ((y j).1 (mem_of_mem_erase j.property))) := by
    rw [← sum_coe_sort, ← sum_neg_distrib]
    apply sC rfl
    intro j _
    have h := mem_erase.mp j.property
    simp [f, phase, h.1, h.2, hc j h.2]
  have htar : (∑ i ∈ T, f i) = ∑ z : T, H ((y z).2 z.property) := by
    rw [← sum_coe_sort]
    apply sC rfl
    intro z _
    have hz : (z : I) ∉ P := λ hp ↦ disjoint_left.mp hPT hp z.property
    simp [f, phase, hz, z.property]
  have hsrc : f s = (P.erase s).card • V a ((y s).1 hs) - T.card • H a := by
    simp [f, phase, hs, hc s hs]
  change (∑ i ∈ P ∪ T, f i) = 0 ↔ _
  rw [sum_union hPT, ← sum_erase_add P f hs, hex, hsrc, htar]
  constructor
  · intro h
    apply sub_eq_zero.1
    convert h using 1; abel
  · intro h
    convert sub_eq_zero.2 h using 1; abel

omit [FT I] [FT A] in
lemma zero_sum_agrees {m q N L : ℕ} (d : BroadcastCode m q N) (e : A ≃ Fn N)
    (P T : FS I) (hPT : Disjoint P T) (s : I) (hs : s ∈ P)
    (hL : (T.card + (P.erase s).card) * (q-1) < L)
    (a : A) (c : I → A) (hc : ∀ i ∈ P, c i = a)
    (y : ∀ i, MaskLeg P A i × MaskLeg T A i) :
    (∑ i ∈ P ∪ T, phase P T s
      (λ x j ↦ ((d.H (e x) j : ℕ) : ZMod L))
      (λ x t j ↦ ((d.V (e x) (e t) j : ℕ) : ZMod L)) i (c i) (y i)) = 0 ↔
      (∀ i (hi : i ∈ P), (y i).1 hi = (y s).1 hs) ∧
      ((λ i ↦ (y i).2) = (λ _ _ ↦ a)) := by
  rw [sum_phase P T hPT s hs _ _ a c hc]
  let h (x : A) (i : Fn m) : ℕ := d.H (e x) i
  let v (x : A) (i : Fn m) : ℕ := d.V (e a) (e x) i
  let idx (j : P.erase s) := (y j).1 (mem_of_mem_erase j.property)
  let tar (z : T) := (y z).2 z.property
  let t₀ := (y s).1 hs
  have hinj : iF h := by
    intro x z he
    exact e.injective (d.H.injective (funext λ i ↦ Fin.ext (gF he i)))
  have vinj : iF v := by
    intro x z he
    exact e.injective ((d.V (e a)).injective (funext λ i ↦ Fin.ext (gF he i)))
  have hb (x : Fn q) : x.val ≤ q - 1 := by have := x.isLt; omega
  have rel := broadcast_mod_relation_iff (D := Fn m) (Z := T) (J := P.erase s)
    (q := q) (L := L) (by simpa using hL) (h a) (v t₀)
    (λ z ↦ h (tar z)) (λ j ↦ v (idx j))
    (λ i ↦ hb _) (λ i ↦ hb _) (λ z i ↦ hb _) (λ j i ↦ hb _)
    (λ z ↦ d.H_norm _ _) (λ j ↦ d.V_norm _ _ _) (λ j ↦ d.dot_eq _ _ _)
  simp only [Fintype.card_coe] at rel
  refine rel.trans ?_
  constructor
  · rintro ⟨ht,hp⟩
    constructor
    · intro i hi
      by_cases hsame : i = s
      · subst i; rfl
      · exact vinj (hp ⟨i, mem_erase.mpr ⟨hsame, hi⟩⟩)
    · funext i hi
      exact hinj (ht ⟨i, hi⟩)
  · rintro ⟨hp, ht⟩
    exact ⟨λ z ↦ gA h (gF (gF ht z) z.property),
      λ j ↦ gA v (hp j (mem_of_mem_erase j.property))⟩

lemma broadcasts_code {m q N L : ℕ} [NeZero L]
    (d : BroadcastCode m q N) (e : A ≃ Fn N) (P T : FS I) (hPT : Disjoint P T)
    (s : I) (hs : s ∈ P) (hL : (T.card + (P.erase s).card) * (q-1) < L) :
    Broadcasts P T A (Raw.maskDiagonal ℂ (P ∪ T) (AddChar (Fn m → ZMod L) ℂ))
      (Raw.maskDiagonal ℂ P A) := by
  let H (x : A) (j : Fn m) : ZMod L := (d.H (e x) j : ℕ)
  let V (x t : A) (j : Fn m) : ZMod L := (d.V (e x) (e t) j : ℕ)
  refine ⟨fourierMatrix (P ∪ T) s (phase P T s H V), ?_⟩
  intro a c hc y
  change ∀ i, MaskLeg P A i × MaskLeg T A i at y
  refine (eval_fourierMatrix (P ∪ T) s (phase P T s H V) c y).trans ?_
  rw [Raw.maskDiagonal_coeff_at (K := ℂ) P hs (λ i ↦ (y i).1)]
  have hz : (∑ i ∈ P ∪ T, phase P T s H V i (c i) (y i)) = 0 ↔ _ :=
    zero_sum_agrees d e P T hPT s hs hL a c hc y
  rw [hz]
  split_ifs <;> simp_all

/-- The alphabet-independent additive cost paid for a chosen broadcast slope. -/
def broadcastOverhead (nS h : ℕ) : ℝ :=
  (BroadcastParameters.dim h : ℝ) * ((BroadcastParameters.dim h : ℝ) + 2 + nS)

/-- On a shared control, broadcast its label to every target and recover a
fixed tensor at the sources. Increasing the fixed parameter h makes the excess
slope arbitrarily small, uniformly in b. -/
lemma exists_broadcast [InhP I] [InhP A]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : FS I) (hP : P.Nonempty) (_hT : T.Nonempty) (hPT : Disjoint P T)
    {h : ℕ} (hh : 0 < h) (b : ℕ) (hA : fc A = 2^b) :
    ∃ R Q : Raw.{0} I ℂ, R.cf ≠ 0 ∧ Q.cf ≠ 0 ∧ Broadcasts P T A R Q ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤
        (maskDiagonalPrice φ 1 (P ∪ T) - maskDiagonalPrice φ 1 P + 6/(h:ℝ)) * b +
          broadcastOverhead (fc I) h := by
  obtain ⟨s, hs⟩ := hP
  let nS := fc I
  let L := BroadcastParameters.modulus h b nS
  let m := BroadcastParameters.dim h
  let q := BroadcastParameters.side h b
  let : NeZero L := ⟨(BroadcastParameters.modulus_pos _ _ _).ne'⟩
  obtain ⟨code⟩ := BroadcastCode.nonempty_of_card (BroadcastParameters.code_capacity hh b)
  let e : A ≃ Fn (2^b) := Fintype.equivOfCardEq (by simpa using hA)
  have hcard : T.card + (P.erase s).card ≤ nS := by
    have hle := (P ∪ T).card_le_univ
    rw [card_union_of_disjoint hPT] at hle
    have he := card_erase_le (s := P) (a := s)
    omega
  have hn : (T.card + (P.erase s).card) * (q-1) < L :=
    (leMulR _ hcard).trans_lt (BroadcastParameters.no_wrap h b nS)
  let D := AddChar (Fn m → ZMod L) ℂ
  have hk : (P ∪ T).Nonempty := ⟨s, mem_union_left _ hs⟩
  refine ⟨Raw.maskDiagonal ℂ (P ∪ T) D, Raw.maskDiagonal ℂ P A,
    Raw.maskDiagonal_ne_zero _ hk _, Raw.maskDiagonal_ne_zero _ ⟨s,hs⟩ _,
    broadcasts_code code e P T hPT s hs hn, ?_⟩
  have dcard : fc D = 2 ^ BroadcastParameters.bits h b nS := by
    simp [D, AddChar.card_eq, ZMod.card, L, m, BroadcastParameters.modulus_pow_dim]
  rw [rawLogPrice_maskDiagonal_card φ 1 _ hk D,
    rawLogPrice_maskDiagonal_card φ 1 _ ⟨s, hs⟩ A, dcard, hA]
  push_cast
  simp only [Real.logb_pow, lbI (by norm_num : 1 < (2:ℝ)), m1]
  have wpos := maskDiagonalPrice_nonneg φ (by norm_num : 0 ≤ (1:ℝ)) (P ∪ T)
  have wle := maskDiagonalPrice_le_one φ (P ∪ T)
  have hbits := BroadcastParameters.bits_le hh b nS
  change _ ≤ _ + broadcastOverhead nS h
  have costnn : 0 ≤ broadcastOverhead nS h := by unfold broadcastOverhead; positivity
  have hover : 0 ≤ 6 / (h : ℝ) * (b : ℝ) + broadcastOverhead nS h := by positivity
  have hu := mul_le_mul_of_nonneg_left hbits wpos
  have hv := mul_le_mul_of_nonneg_right wle hover
  unfold broadcastOverhead at *
  linarith only [hu, hv]

end

-- Source module: OAI.Combinatorics.Sunflower.Correction
section

/- The error correction in one equality-test step. A row of the output contains
a proposed direction at each site. At a target this row and the external symbol
determine the row to read from the first broadcast, and its direction selects
the local map of the return broadcast. -/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {I : Type*} [FT I] {A D : Type}

/-- A nonzero direction survives exactly when all its local labels agree with
the announced difference. -/
lemma sum_label_eq_indicator [FT D]
    (K : FS I) (hK : K.Nonempty) (code : D → A) (hc : iF code)
    (q : ∀ i, MaskLeg K D i) (z : A) :
    (∑ d : D, if code d = z then (if q = (λ _ _ ↦ d) then (1 : ℂ) else 0) else 0) =
      if ∀ i (h : i ∈ K), code (q i h) = z then 1 else 0 := by
  obtain ⟨j,hj⟩ := hK
  by_cases ha : ∀ i (h : i ∈ K), code (q i h) = z
  · let d := q j hj
    have hd : code d = z := ha j hj
    have hq : q = λ _ _ ↦ d := by
      funext i hi
      exact hc ((ha i hi).trans hd.symm)
    rw [if_pos ha]
    rw [sum_eq_single d]
    · simp [hd, hq]
    · intro e _ he
      exact if_neg (λ h ↦ he (hc (h.trans hd.symm)))
    · simp
  · rw [if_neg ha]
    apply sum_eq_zero
    intro d _
    by_cases hd : code d = z
    · have hn : q ≠ (λ _ _ ↦ d) := by
        intro h
        apply ha
        intro i hi
        simpa [h] using hd
      simp [hd, hn]
    · simp [hd]

/-- Two common-label broadcasts implement the nonzero correction term.
The label decoder may omit a symbol, as it does for the omitted zero direction
in a binary matching. -/
lemma correction_maps_general [FT D]
    (P T : FS I) (hT : T.Nonempty)
    (code : D → A) (hc : iF code)
    (decode : D → A → A) (delta : A → A → A)
    (hdecode : ∀ p x y, decode p y = x ↔ code p = delta x y)
    (R₁ Q₁ R₂ Q₂ : Raw.{0} I ℂ)
    (M : Control.Map (λ _ : I => A) R₁.Leg (λ i ↦ Q₁.Leg i × MaskLeg T A i))
    (N : Control.Map (λ _ : I => A) R₂.Leg (λ i ↦ Q₂.Leg i × MaskLeg P A i))
    (hM : ∀ x c, (∀ i ∈ P, c i = x) → ∀ o,
      Control.eval M c R₁.cf o =
        Q₁.cf (λ i ↦ (o i).1) * (if (λ i ↦ (o i).2) = (λ _ _ ↦ x) then 1 else 0))
    (hN : ∀ x c, (∀ i ∈ T, c i = x) → ∀ o,
      Control.eval N c R₂.cf o =
        Q₂.cf (λ i ↦ (o i).1) * (if (λ i ↦ (o i).2) = (λ _ _ ↦ x) then 1 else 0)) :
    ∃ W : Control.Map (λ _ : I => A) (R₁.mul R₂).Leg
      (λ i ↦ (Q₁.mul Q₂).Leg i × MaskLeg (P ∪ T) D i),
      ∀ x y c, (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
        Control.eval W c (R₁.mul R₂).cf o =
          (Q₁.mul Q₂).cf (λ i ↦ (o i).1) *
          ∑ p : D, if code p = delta x y then
            (if (λ i ↦ (o i).2) = (λ _ _ ↦ p) then 1 else 0) else 0 := by
  let left (i : I) (c : A) (q : MaskLeg (P ∪ T) D i) : MaskLeg T A i :=
    λ hi ↦ decode (q (mem_union_right P hi)) c
  let right (i : I) (q : MaskLeg (P ∪ T) D i) : MaskLeg P A i :=
    λ hi ↦ code (q (mem_union_left T hi))
  let ct (i : I) (c : A) (q : MaskLeg (P ∪ T) D i) :=
    if hi : i ∈ T then code (q (mem_union_right P hi)) else c
  refine ⟨λ i c o a ↦
    M i c (o.1.1, left i c o.2) a.1 *
      N i (ct i c o.2) (o.1.2, right i o.2) a.2, ?_⟩
  intro x y c hP hT' o
  let q (i : I) := (o i).2
  let a₁ (i : I) := ((o i).1.1, left i (c i) (q i))
  let a₂ (i : I) := ((o i).1.2, right i (q i))
  let c₂ (i : I) := ct i (c i) (q i)
  have hfac :
      Control.eval (λ i c o a ↦
        M i c (o.1.1, left i c o.2) a.1 *
        N i (ct i c o.2) (o.1.2, right i o.2) a.2) c (R₁.mul R₂).cf o =
        Control.eval M c R₁.cf a₁ * Control.eval N c₂ R₂.cf a₂ := by
    exact contract_mul (λ i ↦ M i (c i)) (λ i ↦ N i (c₂ i))
      R₁.cf R₂.cf (λ i ↦ (a₁ i, a₂ i))
  rw [hfac, hM x c hP]
  rw [sum_label_eq_indicator (P ∪ T) (hT.mono (subset_union_right)) code hc q]
  let z := delta x y
  have ht : ((λ i ↦ (a₁ i).2) = λ _ _ ↦ x) ↔
      ∀ i (hi : i ∈ T), code (q i (mem_union_right P hi)) = z := by
    constructor
    · intro hh i hi
      apply (hdecode _ x y).1
      rw [← hT' i hi]
      exact gF (gF hh i) hi
    · intro hh
      funext i hi
      change decode _ (c i) = x
      rw [hT' i hi]
      exact (hdecode _ x y).2 (hh i hi)
  have hp : ((λ i ↦ (a₂ i).2) = λ _ _ ↦ z) ↔
      ∀ i (hi : i ∈ P), code (q i (mem_union_left T hi)) = z := by
    constructor
    · exact λ hh i hi ↦ gF (gF hh i) hi
    · exact λ hh ↦ funext λ i ↦ funext (hh i)
  have hu : (∀ i (hi : i ∈ P ∪ T), code (q i hi) = z) ↔
      ((∀ i (hi : i ∈ P), code (q i (mem_union_left T hi)) = z) ∧
        (∀ i (hi : i ∈ T), code (q i (mem_union_right P hi)) = z)) := by
    constructor
    · exact λ h ↦ ⟨λ i hi ↦ h i _, λ i hi ↦ h i _⟩
    · rintro ⟨p,t⟩ i hi
      rcases mem_union.1 hi with hip | hit
      · exact p i hip
      · exact t i hit
  rw [if_congr ht rfl rfl]
  by_cases h : ∀ i (hi : i ∈ T), code (q i (mem_union_right P hi)) = z
  · have hc₂ : ∀ i ∈ T, c₂ i = z := by
      intro i hi
      simpa [c₂, ct, hi] using h i hi
    rw [if_pos h, hN z c₂ hc₂, if_congr hp rfl rfl]
    change _ = _ * (if ∀ i (hi : i ∈ P ∪ T), code (q i hi) = z then 1 else 0)
    rw [if_congr hu rfl rfl]
    rw [if_congr (and_iff_left h) rfl rfl]
    simp only [m1, mA, Raw.mul, a₁, a₂]
  · have hn : ¬ ∀ i (hi : i ∈ P ∪ T), code (q i hi) = z := λ H ↦ h (hu.1 H).2
    rw [if_neg h, if_neg hn]
    simp only [m0, zM]

lemma binary_decode {b : ℕ} (p : Binary.Direction b) (x y : Binary.Word b) :
    p.val + y = x ↔ p.val = x + y := by
  have bit : ∀ a v w : ZMod 2, a + w = v ↔ a = v + w := by decide
  exact ⟨λ h ↦ funext λ i ↦ (bit _ _ _).mp (gF h i),
    λ h ↦ funext λ i ↦ (bit _ _ _).mpr (gF h i)⟩

/-- Pairing the forward and return broadcasts produces the binary correction. -/
lemma correction_maps {J : Type} [FT J] [DEq J] {b : ℕ}
    (P T : FS J) (hT : T.Nonempty)
    (R₁ Q₁ R₂ Q₂ : Raw.{0} J ℂ)
    (h₁ : Broadcasts P T (Binary.Word (b+1)) R₁ Q₁)
    (h₂ : Broadcasts T P (Binary.Word (b+1)) R₂ Q₂) :
    CorrectionMaps P T b (R₁.mul R₂) (Q₁.mul Q₂) := by
  obtain ⟨M,hM⟩ := h₁
  obtain ⟨N,hN⟩ := h₂
  obtain ⟨W,hW⟩ := correction_maps_general (A := Binary.Word (b+1)) (D := Binary.Direction (b+1))
    P T hT Subtype.val Subtype.val_injective
    (λ p y ↦ p.val + y) (· + ·) (binary_decode (b := b+1)) R₁ Q₁ R₂ Q₂ M N
    (λ x c hc o ↦ by
      rw [hM x c hc o]
      split_ifs <;> rfl)
    (λ x c hc o ↦ by
      rw [hN x c hc o]
      split_ifs <;> rfl)
  refine ⟨W, ?_⟩
  intro x y c hp ht o
  refine (hW x y c hp ht o).trans ?_
  apply gA (_ * ·)
  apply sC rfl
  intro p _
  split_ifs <;> try rfl
  all_goals
    rename_i h₁ h₂
    first | exact False.elim (h₂ h₁) | exact False.elim (h₁ h₂)

lemma nonzero_product {J : Type} [FT J] [InhP J] (X Y : Raw.{0} J ℂ)
    (hX : X.cf ≠ 0) (hY : Y.cf ≠ 0) : (X.mul Y).cf ≠ 0 := by
  apply (ofRaw_eq_zero_iff _).not.mp
  rw [ofRaw_mul]
  exact mul_ne_zero ((ofRaw_eq_zero_iff _).not.mpr hX) ((ofRaw_eq_zero_iff _).not.mpr hY)

/-- The positive gap reduces the cost slope of the two broadcasts below the
price of the shared correction index once the fixed parameter is large enough. -/
lemma exists_correction {J : Type} [FT J] [InhP J] [DEq J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J ℂ → _ → Prop))
    (P T : FS J) (hP : P.Nonempty) (hT : T.Nonempty) (hPT : Disjoint P T)
    {h : ℕ} (hh : 0 < h) (b : ℕ) :
    ∃ U V : Raw.{0} J ℂ, U.cf ≠ 0 ∧ V.cf ≠ 0 ∧ CorrectionMaps P T b U V ∧
      rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
        (maskDiagonalPrice φ 1 (P ∪ T) -
          (maskDiagonalPrice φ 1 P + maskDiagonalPrice φ 1 T - maskDiagonalPrice φ 1 (P ∪ T)) +
          12 / (h : ℝ)) * (b+1 : ℕ) + 2 * broadcastOverhead (fc J) h := by
  obtain ⟨R₁,Q₁,hR₁,hQ₁,hB₁,e₁⟩ :=
    exists_broadcast (A := Binary.Word (b+1)) φ P T hP hT hPT hh _ (Binary.card_word _)
  obtain ⟨R₂,Q₂,hR₂,hQ₂,hB₂,e₂⟩ :=
    exists_broadcast (A := Binary.Word (b+1)) φ T P hT hP hPT.symm hh _ (Binary.card_word _)
  refine ⟨_, _, nonzero_product _ _ hR₁ hR₂, nonzero_product _ _ hQ₁ hQ₂,
    correction_maps P T hT R₁ Q₁ R₂ Q₂ hB₁ hB₂, ?_⟩
  rw [rawLogPrice_mul φ 1 _ _ hR₁ hR₂, rawLogPrice_mul φ 1 _ _ hQ₁ hQ₂]
  rw [union_comm T P] at e₂
  linear_combination e₁ + e₂

end

-- Source module: OAI.Combinatorics.Sunflower.PositiveFilter
section

/- # Alphabet-uniform filtering at a positive diagonal gap -/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- A positive partial-diagonal gap admits equality tests at a common bounded
price for all finite alphabets. Each local matrix uses only its own control. -/
lemma exists_equality_filter {I : Type} [FT I] [InhP I] [dec : DEq I]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : FS I) (hP : P.Nonempty) (hT : T.Nonempty) (hPT : Disjoint P T)
    (hg : 0 < maskDiagonalPrice φ 1 P + maskDiagonalPrice φ 1 T - maskDiagonalPrice φ 1 (P ∪ T)) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.cf ≠ 0 ∧ Q.cf ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fn n) R Q := by
  have hdec := uE dec (Classical.decEq I)
  subst dec
  let g := maskDiagonalPrice φ 1 P + maskDiagonalPrice φ 1 T - maskDiagonalPrice φ 1 (P ∪ T)
  have hpos : 0 < g := hg
  obtain ⟨h, hh, he⟩ := exists_broadcastParameter (θ := 1) hpos
  rw [m1] at he
  apply exists_equality_filter_of_corrections φ P T
    (hP.mono subset_union_left) (half_pos hpos)
    (B := 2 * broadcastOverhead (fc I) h)
  intro b
  obtain ⟨U,V,hU,hV,hcor,hcost⟩ := exists_correction φ P T hP hT hPT (by omega : 0 < h) b
  refine ⟨U,V,hU,hV,hcost.trans ?_,hcor⟩
  push_cast
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp [g] at he ⊢
  linarith only [he]

end

-- Source module: OAI.Combinatorics.Sunflower.RuleDevices
section

/- # Uniform controlled tests for the planar anchor rules

The local matrices read the control at their own site. Under a violated implication
the selected antecedent sites have one common symbol and the target sites another.
The same device preserves its return tensor when all controls agree.
-/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace RuleDevices

open Comparison Placement

variable {S : Type} [FT S] [DEq S] [InhP S]

/-- A width-preserving copy to a single target gives an equality test. The extra
unused symbol lets every finite alphabet, including the empty one, embed in the
positive-sized label set of the copying construction. -/
lemma copyFilter
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))
    (P : FS S) (s : S) (hP : P.Nonempty)
    (hw : maskDiagonalPrice φ 1 (insert s P) = maskDiagonalPrice φ 1 P) :
    ∃ B : ℝ, ∀ m : ℕ, ∃ R Q : Raw.{0} S ℂ,
      R.cf ≠ 0 ∧ Q.cf ≠ 0 ∧ rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ B ∧
      EqualityMaps P {s} (Fn m) R Q := by
  obtain ⟨t, ht⟩ := hP
  refine ⟨maskDiagonalPrice φ 1 P, λ m ↦
    ⟨Copy.inp P s m, Copy.returned P m,
      Raw.maskDiagonal_ne_zero _ (nE ..) _,
      Raw.maskDiagonal_ne_zero _ ⟨t, ht⟩ _,
      (Copy.cost_eq φ ⟨t, ht⟩ 1 hw m).le, ?_⟩⟩
  refine ⟨λ j u ↦ Copy.matrix P s t m j u.castSucc, ?_⟩
  intro x y c hL hT o
  have hc : c s = y := hT s (mem_singleton_self s)
  have h := Copy.matrix_apply (z := s) ht (λ j ↦ (c j).castSucc) x.castSucc
    (λ j hj ↦ gA Fin.castSucc (hL j hj)) o
  refine h.trans ?_
  by_cases he : x = y <;> simp [hc, he]

variable {n : ℕ} {q : Rule (Fn (n+2))}
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop))

/-- Uniform price and behavior of a single implication test. -/
def UniformRule (q : Rule (Fn (n+2))) : Prop :=
  ∃ B : ℝ, ∀ m : ℕ, ∃ D : Comparison.Device (Site n) (Fn m), D.cost φ ≤ B ∧
    (∀ u, D.out (λ _ ↦ u) = D.Q.cf) ∧
    ∀ f : Fn (n+2) → Fn m, ¬ q.Holds f → D.out (f ∘ group) = 0

lemma exists_rule_device (hq : q ∈ anchorRules 0 1) (d : RuleSites q)
    (hw : d.Works (maskDiagonalPrice φ 1)) : UniformRule φ q := by
  have hP := d.hL.mono (subset_union_left (s₂ := d.R))
  have hd := (mem_anchorRules.mp hq).distinct (Fin.zero_ne_one : (0 : Fn (n+2)) ≠ 1)
  have hex : ∃ B : ℝ, ∀ m : ℕ, ∃ R Q : Raw.{0} (Site n) ℂ,
      R.cf ≠ 0 ∧ Q.cf ≠ 0 ∧ rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ B ∧
      EqualityMaps (d.L ∪ d.R) d.T (Fn m) R Q := by
    rcases hw with hgap | ⟨s, hT, he⟩
    · exact exists_equality_filter φ _ _ hP d.hT (d.disjoint hd.2.1 hd.2.2) hgap
    · rw [hT]
      exact copyFilter φ _ _ hP he
  obtain ⟨B, hB⟩ := hex
  refine ⟨B, λ m ↦ ?_⟩
  obtain ⟨R, Q, hR, hQ, hcost, M, hM⟩ := hB m
  let D : Comparison.Device (Site n) (Fn m) := ⟨R, Q, hR, hQ, M⟩
  refine ⟨D, hcost, ?_, ?_⟩
  · intro u
    funext o
    exact (hM u u (λ _ ↦ u) (λ _ _ ↦ rfl) (λ _ _ ↦ rfl) o).trans (by simp [D])
  · intro f hv
    obtain ⟨he, hne⟩ := (q.not_holds_iff f).mp hv
    funext o
    exact (hM _ _ (f ∘ group) (d.antecedent_const f he) (d.target_const f) o).trans
      (by simp [hne])

/-- One spectral point supplies positive group deficit and all rule tests with
bounds chosen before the alphabet size. -/
lemma devices_of_prices (n : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop))
    (hD : 0 < width (univ : FS (Site n)))
    (prc : ∀ (s : FS (Site n)), s.Nonempty →
      maskDiagonalPrice φ 1 s = width s / width (univ : FS (Site n))) :
    0 < 1 - ∑ g, maskDiagonalPrice φ 1 (Placement.fiber g) ∧
        ∀ q ∈ anchorRules (0 : Fn (n+2)) 1, UniformRule φ q := by
  obtain ⟨hdef, hgeo⟩ := priced_placement n φ hD prc
  refine ⟨hdef, λ q hq ↦ ?_⟩
  obtain ⟨d, hw⟩ := hgeo q hq
  exact exists_rule_device φ hq d hw

end RuleDevices
end

-- Source module: OAI.Combinatorics.Sunflower.Rounding

/- # Exponential bounds for coloring and word comparisons -/

/-- A positive coefficient of `log₂ N` in a uniform word comparison gives a
single natural base for every word length and alphabet. -/
lemma exists_natBase_of_logb_bound {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ k N : ℕ,
      (0 < N → ρ * lb 2 N ≤ (k : ℝ) * c) → N ≤ D ^ k := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((2 : ℝ) ^ (c / ρ))
  have hpos : 0 < (D : ℝ) := (rP (by norm_num) _).trans hD
  have hD' : 0 < D := mod_cast hpos
  refine ⟨D, hD', ?_⟩
  intro k N h
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  have hlog : lb 2 N ≤ (c / ρ) * k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    simpa only [mC] using h hN
  have hcard := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (mod_cast hN)).mp hlog
  rw [Real.rpow_mul_natCast (by norm_num)] at hcard
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hD.le k
  exact_mod_cast hcard.trans hpow

end OAI.Combinatorics.Sunflower

end

-- Source module: OAI.Combinatorics.Sunflower.Bound
section

/- # The fixed-base Erdős–Rado sunflower theorem -/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- For each number of petals, the planar configuration gives one base for all
word lengths and all finite alphabets. -/
lemma bound_of_prices (n : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Placement.Site n) ℂ → _ → Prop))
    (hd : 0 < Placement.width (univ : FS (Placement.Site n)))
    (hp : ∀ (s : FS (Placement.Site n)), s.Nonempty →
      maskDiagonalPrice φ 1 s = Placement.width s / Placement.width (univ : FS (Placement.Site n))) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ (k m : ℕ) (W : FS (Fn k → Fn m)),
      WordFree (n+2) W → W.card ≤ D ^ k := by
  classical
  obtain ⟨hgap, htests⟩ := RuleDevices.devices_of_prices n φ hd hp
  let rules := anchorRules (0 : Fn (n + 2)) 1
  let cost (q : Rule (Fn (n + 2))) : ℝ :=
    if h : q ∈ rules then (htests q h).choose else 0
  let ρ := 1 - ∑ j, maskDiagonalPrice φ 1 (Placement.fiber j)
  obtain ⟨D, hD, hbd⟩ := exists_natBase_of_logb_bound (ρ := ρ) hgap (∑ q ∈ rules, cost q)
  refine ⟨D, hD, λ k m W hfree ↦ hbd k W.card (λ hpos ↦ ?_)⟩
  have hfiber (j : Fn (n + 2)) :
      Comparison.fiber Placement.group j = Placement.fiber j := by
    ext s
    simp only [Comparison.mem_fiber, Placement.mem_fiber]
  have hc := Comparison.wordComparison φ Placement.group Placement.group_surjective 0 1
    Fin.zero_ne_one W (card_pos.mp hpos) hfree cost (by
      intro q hq
      simpa only [cost, dif_pos (show q ∈ rules from hq)] using (htests q hq).choose_spec m)
  simpa only [ρ, rules, hfiber] using hc

end Sunflower
end Combinatorics
end OAI
end

/- Coordinate adapter adapted from TheWaler (Theorem / Grok Bot), open-math-agents PR 4572, commit 5589df772152438e2b768fcd02053dc78d1bda47. The word estimate below uses the separate OpenAI bound_of_prices consumer. -/

namespace OMAPort

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.Combinatorics.Sunflower

abbrev T (I : Type) := Σ d : I → ℕ, (∀ i, Fn (d i)) → ℂ

section
variable {I : Type} [FT I] [DEq I]

/-- Reading one coordinate at each site against Kronecker deltas. -/
lemma sum_read {A : I → Type} [∀ i, FT (A i)] [∀ i, DEq (A i)]
    (F : (∀ i, A i) → ℂ) (g : ∀ i, A i) :
    ∑ z, F z * ∏ i, (if g i = z i then (1 : ℂ) else 0) = F g := by
  classical
  rw [sum_eq_single g]
  · simp
  · intro b _ hb
    obtain ⟨i, hi⟩ : ∃ i, g i ≠ b i := by
      by_contra h
      push Not at h
      exact hb (funext λ i ↦ (h i).symm)
    rw [prod_eq_zero (mem_univ i) (if_neg hi), m0]
  · simp

variable (Φ : T I → ℝ)
  (hmn : ∀ X Y : T I,
        (∃ A : ∀ i, Matrix (Fn (Y.1 i)) (Fn (X.1 i)) ℂ,
          ∀ y, Y.2 y = ∑ z, (∏ i, A i (y i) (z i)) * X.2 z) → Φ Y ≤ Φ X)
include hmn

/-- Reading coordinates through maps: the smaller tensor is a restriction. -/
lemma read_le {X S : T I} (g : ∀ i, Fn (X.1 i) → Fn (S.1 i))
    (h : ∀ x, X.2 x = S.2 (λ i ↦ g i (x i))) : Φ X ≤ Φ S := by
  apply hmn S X
  refine ⟨λ i p q ↦ if g i p = q then 1 else 0, λ y ↦ ?_⟩
  rw [h y, ← sum_read S.2 (λ i ↦ g i (y i))]
  exact sC rfl λ z _ ↦ mC _ _

/-- The coordinate presentation of a raw tensor. -/
noncomputable def toSig (X : Raw.{0} I ℂ) : T I :=
  ⟨λ i ↦ fc (X.Leg i), λ z ↦ X.cf (λ i ↦ (eF (X.Leg i)).symm (z i))⟩

omit hmn [FT I] [DEq I] in
lemma toSig_snd (X : Raw.{0} I ℂ) (z) :
    (toSig X).2 z = X.cf (λ i ↦ (eF (X.Leg i)).symm (z i)) := rfl

lemma raw_read_le {X : Raw.{0} I ℂ} {S : T I} (g : ∀ i, X.Leg i → Fn (S.1 i))
    (h : ∀ x, X.cf x = S.2 (λ i ↦ g i (x i))) : Φ (toSig X) ≤ Φ S :=
  read_le Φ hmn (X := toSig X) (λ i p ↦ g i ((eF (X.Leg i)).symm p))
    (λ _ ↦ h _)

lemma read_raw_le {X : Raw.{0} I ℂ} {S : T I} (g : ∀ i, Fn (S.1 i) → X.Leg i)
    (h : ∀ z, S.2 z = X.cf (λ i ↦ g i (z i))) : Φ S ≤ Φ (toSig X) :=
  read_le Φ hmn (X := S) (S := toSig X) (λ i p ↦ eF (X.Leg i) (g i p))
    (λ z ↦ by rw [h z]; show _ = X.cf _; simp)

lemma raw_eq {X : Raw.{0} I ℂ} {S : T I} (e : ∀ i, X.Leg i ≃ Fn (S.1 i))
    (h : ∀ x, X.cf x = S.2 (λ i ↦ e i (x i))) : Φ (toSig X) = Φ S :=
  le_antisymm (raw_read_le Φ hmn (λ i ↦ e i) h)
    (read_raw_le Φ hmn (λ i ↦ (e i).symm) λ z ↦ by simp [h])

lemma raw_mono {X Y : Raw.{0} I ℂ} (h : X.Restricts Y) : Φ (toSig X) ≤ Φ (toSig Y) := by
  obtain ⟨M, hM⟩ := h
  apply hmn (toSig Y) (toSig X)
  refine ⟨λ i p q ↦ M i ((eF _).symm p) ((eF _).symm q),
    λ y ↦ ?_⟩
  simp only [toSig_snd]
  rw [hM]
  have key := sE (Equiv.piCongrRight λ i ↦ (eF (Y.Leg i))).symm
    (λ z ↦ (∏ i, M i ((eF (X.Leg i)).symm (y i))
      ((eF (Y.Leg i)).symm (z i))) *
        Y.cf (λ i ↦ (eF (Y.Leg i)).symm (z i)))
    (λ a ↦ Y.cf a * ∏ i, M i ((eF (X.Leg i)).symm (y i)) (a i))
    (λ z ↦ by rw [mC]; rfl)
  refine Eq.trans ?_ (Eq.trans key.symm ?_)
  · convert rfl
  · rfl

end

section
variable {I : Type} [FT I] [DEq I]

/-- The coordinate direct sum, as in the target statement. -/
def sigAdd (X Y : T I) : T I :=
  ⟨λ i ↦ X.1 i + Y.1 i, λ z ↦
          if h : ∀ i, (z i : ℕ) < X.1 i then X.2 (λ i ↦ ⟨z i, h i⟩)
          else if h' : ∀ i, X.1 i ≤ z i then
            Y.2 (λ i ↦ ⟨z i - X.1 i, by have h2 : (z i : ℕ) < X.1 i + Y.1 i := (z i).2; have := h' i; omega⟩)
          else 0⟩

/-- The coordinate tensor product, as in the target statement. -/
def sigMul (X Y : T I) : T I :=
  ⟨λ i ↦ X.1 i * Y.1 i, λ z ↦ X.2 (λ i ↦ (finProdFinEquiv.symm (z i)).1) *
          Y.2 (λ i ↦ (finProdFinEquiv.symm (z i)).2)⟩

/-- The one-bit partial diagonal on `S`, as in the target statement. -/
def maskSig (S : FS I) : T I :=
  ⟨λ i ↦ if i ∈ S then 2 else 1,
          λ z ↦ if ∀ i ∈ S, ∀ j ∈ S, (z i : ℕ) = z j then 1 else 0⟩

noncomputable def addEquiv (X Y : Raw.{0} I ℂ) (i : I) :
    X.Leg i ⊕ Y.Leg i ≃ Fn (fc (X.Leg i) + fc (Y.Leg i)) :=
  (Equiv.sumCongr (eF _) (eF _)).trans finSumFinEquiv

noncomputable def mulEquiv (X Y : Raw.{0} I ℂ) (i : I) :
    X.Leg i × Y.Leg i ≃ Fn (fc (X.Leg i) * fc (Y.Leg i)) :=
  (Equiv.prodCongr (eF _) (eF _)).trans finProdFinEquiv

omit [FT I] [DEq I] in
lemma mulEquiv_symm (X Y : Raw.{0} I ℂ) (i : I) (p : X.Leg i × Y.Leg i) :
    finProdFinEquiv.symm (mulEquiv X Y i p) =
      (eF _ p.1, eF _ p.2) := by
  rw [mulEquiv, Equiv.trans_apply, iA]; rfl

omit [FT I] [DEq I] in
lemma addEquiv_inl (X Y : Raw.{0} I ℂ) (i : I) (a : X.Leg i) :
    ((addEquiv X Y i (sL a) : Fn _) : ℕ) = (eF _ a : ℕ) := by
  rw [addEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left, Fin.val_castAdd]

omit [FT I] [DEq I] in
lemma addEquiv_inr (X Y : Raw.{0} I ℂ) (i : I) (b : Y.Leg i) :
    ((addEquiv X Y i (sR b) : Fn _) : ℕ) = fc (X.Leg i) + (eF _ b : ℕ) := by
  rw [addEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, Fin.val_natAdd]

lemma mul_coeff (X Y : Raw.{0} I ℂ) (x : ∀ i, X.Leg i × Y.Leg i) :
    (X.mul Y).cf x = (sigMul (toSig X) (toSig Y)).2 (λ i ↦ mulEquiv X Y i (x i)) := by
  dsimp only [sigMul, toSig, Raw.mul]
  simp only [mulEquiv_symm, iA]

lemma add_coeff [InhP I] (X Y : Raw.{0} I ℂ) (x : ∀ i, X.Leg i ⊕ Y.Leg i) :
    (X.add Y).cf x = (sigAdd (toSig X) (toSig Y)).2 (λ i ↦ addEquiv X Y i (x i)) := by
  classical
  show sumCoeff X.cf Y.cf x = _
  dsimp only [sigAdd, toSig]
  by_cases hL : ∀ i, ∃ a, x i = sL a
  · choose a ha using hL
    obtain rfl : x = λ i ↦ sL (a i) := funext ha
    rw [sumCoeff_inl]
    have hlt : ∀ i, ((addEquiv X Y i (sL (a i)) : Fn _) : ℕ) < fc (X.Leg i) := by
      intro i; rw [addEquiv_inl]; exact (eF _ (a i)).isLt
    rw [dif_pos hlt]
    congr 1
    funext i
    apply (eF _).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (addEquiv_inl X Y i (a i)).symm
  · by_cases hR : ∀ i, ∃ b, x i = sR b
    · choose b hb using hR
      obtain rfl : x = λ i ↦ sR (b i) := funext hb
      rw [sumCoeff_inr]
      obtain ⟨i₀⟩ := ‹InhP I›
      have hnlt : ¬ ∀ i, ((addEquiv X Y i (sR (b i)) : Fn _) : ℕ) < fc (X.Leg i) := by
        intro h; have := h i₀; rw [addEquiv_inr] at this
        omega
      have hge : ∀ i, fc (X.Leg i) ≤ ((addEquiv X Y i (sR (b i)) : Fn _) : ℕ) := by
        intro i; rw [addEquiv_inr]; exact Nat.le_add_right _ _
      rw [dif_neg hnlt, dif_pos hge]
      congr 1
      funext i
      apply (eF _).injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [addEquiv_inr]
      omega
    · push Not at hL hR
      obtain ⟨i, hi⟩ := hL
      obtain ⟨j, hj⟩ := hR
      rw [sumCoeff_mixed]
      · obtain ⟨b, hb⟩ : ∃ b, x i = sR b := by
          rcases h : x i with a | b
          · exact absurd h (hi a)
          · exact ⟨b, rfl⟩
        obtain ⟨a, ha⟩ : ∃ a, x j = sL a := by
          rcases h : x j with a | b
          · exact ⟨a, rfl⟩
          · exact absurd h (hj b)
        have h1 : ¬ ∀ k, ((addEquiv X Y k (x k) : Fn _) : ℕ) < fc (X.Leg k) := by
          intro h; have := h i; rw [hb, addEquiv_inr] at this
          omega
        have h2 : ¬ ∀ k, fc (X.Leg k) ≤ ((addEquiv X Y k (x k) : Fn _) : ℕ) := by
          intro h; have := h j; rw [ha, addEquiv_inl] at this
          have := (eF _ a).isLt
          omega
        rw [dif_neg h1, dif_neg h2]
      · intro a h; exact hi (a i) (gF h i).symm
      · intro b h; exact hj (b j) (gF h j).symm

end

section
variable {I : Type} [FT I] [DEq I]

/-- Reading a mask leg as a coordinate. -/
def maskTo (S : FS I) (i : I) (f : MaskLeg S (Fn 2) i) : Fn (if i ∈ S then 2 else 1) :=
  ⟨if h : i ∈ S then (f h : ℕ) else 0, by
    split_ifs with h
    · exact (f h).isLt
    · exact Nat.zero_lt_one⟩

/-- Reading a coordinate as a mask leg. -/
def maskFrom (S : FS I) (i : I) (z : Fn (if i ∈ S then 2 else 1)) : MaskLeg S (Fn 2) i :=
  λ h ↦ ⟨z, by have := z.isLt; simp only [h, if_true] at this; exact this⟩

lemma maskTo_val (S : FS I) (i : I) (hi : i ∈ S) (f : MaskLeg S (Fn 2) i) :
    ((maskTo S i f : Fn _) : ℕ) = (f hi : ℕ) := by
  simp [maskTo, hi]

lemma mask_le (Φ : T I → ℝ) (hmn : ∀ X Y : T I,
        (∃ A : ∀ i, Matrix (Fn (Y.1 i)) (Fn (X.1 i)) ℂ,
          ∀ y, Y.2 y = ∑ z, (∏ i, A i (y i) (z i)) * X.2 z) → Φ Y ≤ Φ X)
    (S : FS I) (hS : S.Nonempty) :
    Φ (toSig (Raw.maskDiagonal ℂ S (Fn 2))) = Φ (maskSig S) := by
  obtain ⟨i₀, hi₀⟩ := hS
  apply le_antisymm
  · refine raw_read_le Φ hmn (S := maskSig S) (λ i f ↦ maskTo S i f) (λ x ↦ ?_)
    refine (Raw.maskDiagonal_coeff_at S hi₀ x).trans ?_
    show _ = if ∀ i ∈ S, ∀ j ∈ S, ((maskTo S i (x i) : Fn _) : ℕ) = maskTo S j (x j) then 1 else 0
    by_cases hc : ∀ (i : I) (hi : i ∈ S), x i hi = x i₀ hi₀
    · rw [if_pos hc, if_pos]
      intro i hi j hj
      exact (maskTo_val S i hi (x i)).trans ((gA Fin.val (hc i hi)).trans
        ((gA Fin.val (hc j hj)).symm.trans (maskTo_val S j hj (x j)).symm))
    · rw [if_neg hc, if_neg]
      intro hall
      apply hc
      intro i hi
      apply Fin.ext
      have := hall i hi i₀ hi₀
      exact (maskTo_val S i hi (x i)).symm.trans (this.trans (maskTo_val S i₀ hi₀ (x i₀)))
  · refine read_raw_le Φ hmn (X := Raw.maskDiagonal ℂ S (Fn 2)) (S := maskSig S)
      (λ i z ↦ maskFrom S i z) (λ z ↦ ?_)
    refine Eq.trans ?_ (Raw.maskDiagonal_coeff_at S hi₀ (λ i ↦ maskFrom S i (z i))).symm
    show (if ∀ i ∈ S, ∀ j ∈ S, (z i : ℕ) = z j then (1 : ℂ) else 0) = _
    by_cases hc : ∀ i ∈ S, ∀ j ∈ S, (z i : ℕ) = z j
    · rw [if_pos hc, if_pos]
      intro i hi
      exact Fin.ext (hc i hi i₀ hi₀)
    · rw [if_neg hc, if_neg]
      intro hall
      apply hc
      intro i hi j hj
      have h1 := gA Fin.val (hall i hi)
      have h2 := gA Fin.val (hall j hj)
      exact h1.trans h2.symm

end

variable {I : Type} [FT I] [DEq I]

/-- The spectral point on tensor classes induced by a coordinate spectral point. -/
noncomputable def phiClass (Φ : T I → ℝ) (h0 : ∀ X, 0 ≤ Φ X) (hmn : ∀ X Y : T I,
        (∃ A : ∀ i, Matrix (Fn (Y.1 i)) (Fn (X.1 i)) ℂ,
          ∀ y, Y.2 y = ∑ z, (∏ i, A i (y i) (z i)) * X.2 z) → Φ Y ≤ Φ X) :
    TensorClass.{0} I ℂ → NNReal :=
  Quotient.lift (s := Raw.setoid.{0} I ℂ) (λ X ↦ ⟨Φ (toSig X), h0 _⟩)
    (λ _ _ h ↦ Subtype.ext (le_antisymm (raw_mono Φ hmn h.1) (raw_mono Φ hmn h.2)))

lemma phiClass_mem [InhP I] (Φ : T I → ℝ) (h0 : ∀ X, 0 ≤ Φ X)
    (h1 : Φ ⟨λ _ ↦ 1, λ _ ↦ 1⟩ = 1)
    (hz : ∀ X : T I, (∀ z, X.2 z = 0) → Φ X = 0)
    (hmn : ∀ X Y : T I,
        (∃ A : ∀ i, Matrix (Fn (Y.1 i)) (Fn (X.1 i)) ℂ,
          ∀ y, Y.2 y = ∑ z, (∏ i, A i (y i) (z i)) * X.2 z) → Φ Y ≤ Φ X)
    (hmul : ∀ X Y : T I, Φ (sigMul X Y) = Φ X * Φ Y)
    (hadd : ∀ X Y : T I, Φ (sigAdd X Y) = Φ X + Φ Y) :
    phiClass Φ h0 hmn ∈ normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    show Φ (toSig (Raw.zero I ℂ)) = 0
    exact hz _ (λ _ ↦ rfl)
  · apply Subtype.ext
    show Φ (toSig (Raw.one I ℂ)) = 1
    rw [raw_eq Φ hmn (S := ⟨λ _ ↦ 1, λ _ ↦ 1⟩) (λ _ ↦ ⟨λ _ ↦ 0, λ _ ↦ PUnit.unit, λ _ ↦ rfl,
        λ _ ↦ uE _ _⟩)
      (λ _ ↦ rfl)]
    exact h1
  · intro x y
    refine q2 (s₁ := Raw.setoid.{0} I ℂ) (s₂ := Raw.setoid.{0} I ℂ) x y
      λ X Y ↦ ?_
    apply Subtype.ext
    show Φ (toSig (X.add Y)) = Φ (toSig X) + Φ (toSig Y)
    rw [raw_eq Φ hmn (S := sigAdd (toSig X) (toSig Y)) (addEquiv X Y) (add_coeff X Y)]
    exact hadd _ _
  · intro x y
    refine q2 (s₁ := Raw.setoid.{0} I ℂ) (s₂ := Raw.setoid.{0} I ℂ) x y
      λ X Y ↦ ?_
    apply Subtype.ext
    show Φ (toSig (X.mul Y)) = Φ (toSig X) * Φ (toSig Y)
    rw [raw_eq Φ hmn (S := sigMul (toSig X) (toSig Y)) (mulEquiv X Y) (mul_coeff X Y)]
    exact hmul _ _
  · intro x y
    refine q2 (s₁ := Raw.setoid.{0} I ℂ) (s₂ := Raw.setoid.{0} I ℂ) x y
      λ X Y h ↦ ?_
    exact raw_mono Φ hmn h

end OMAPort

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.Combinatorics.Sunflower OMAPort
open scoped Classical
theorem OMA.solution : OMA.R_mo_374016_R1_H1_R1.H2 := by
  intro r hr
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  let _ : Nontrivial (Placement.Site n) := ⟨⟨sL 0, sR (sL 0), Sum.inl_ne_inr⟩⟩
  refine ⟨Placement.Site n, inferInstance, inferInstance, inferInstance, Placement.embedding n, ?_⟩
  rintro Φ ⟨h0, h1, hz, hmn, hmul, hadd, hprice⟩
  let φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Placement.Site n) ℂ → _ → Prop) :=
    ⟨phiClass Φ h0 hmn, phiClass_mem Φ h0 h1 hz hmn hmul hadd⟩
  apply bound_of_prices n φ
  · rw [Placement.width_univ]
    linarith [Placement.one_lt_spanX n]
  · intro S hS
    unfold maskDiagonalPrice rawLogPrice
    rw [iM]
    change lb 2 (Φ (toSig (Raw.maskDiagonal ℂ S (Fn 2)))) = _
    rw [mask_le Φ hmn S hS]
    refine (hprice S hS).trans ?_
    rw [Placement.width_eq S hS,
      Placement.width_eq _ univ_nonempty]
    simp only [meanWidth, support, Finset.sup'_map]
    rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr (by positivity)).ne']
    all_goals rfl
