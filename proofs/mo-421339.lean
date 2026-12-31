import OMAStatements.S_mo_421339
noncomputable section
open scoped BigOperators
open Finset
abbrev YD := YoungDiagram
abbrev EP := Equiv.Perm
abbrev GLG := Matrix.GeneralLinearGroup
lemma sc {α β : Type*} [AddCommMonoid β] {s : Finset α} {f g : α → β}
 (h : ∀ x ∈ s, f x = g x) : ∑ x ∈ s, f x = ∑ x ∈ s, g x := Finset.sum_congr rfl h
abbrev Cc {α : Sort*} {p : α → Prop} (h : ∃ x, p x) : α :=
 Classical.choose h
abbrev Cs {α : Sort*} {p : α → Prop} (h : ∃ x, p x) : p (Cc h) :=
 Classical.choose_spec h
abbrev psg {α : Type*} [DecidableEq α] [Fintype α] : EP α →* ℤˣ :=
 Equiv.Perm.sign
lemma sEm {α : Type*} [Mul α] (a b : α) : a • b = a * b := smul_eq_mul a b
open Function (comp_apply comp_def)
open Nat (zero_le le_of_not_lt cast_ne_zero lt_succ_self)
lemma lR (n k : ℕ) : n ≤ n + k := Nat.le_add_right n k
lemma lP {α : Type*} {l : List α} (h : l ≠ []) : 0 < l.length :=
 List.length_pos_of_ne_nil h
lemma mC {α : Type*} (a : α) {b : α} {l : List α} (h : b ∈ l) : b ∈ a :: l :=
 List.mem_cons_of_mem a h
lemma mS {α : Type*} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self
lemma fC {α : Type*} {l : List α} {L : List (List α)} :
 (l :: L).flatten = l ++ L.flatten := List.flatten_cons
lemma cD {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
 (t \ s).card = t.card - s.card := Finset.card_sdiff_of_subset h
abbrev cG {α : Sort*} {β : α → Sort*} {f g : ∀ x, β x} (h : f = g) (x : α) :
 f x = g x := congrFun h x
open Or (inl inr)
open Equiv (Perm refl permCongr_apply)
open Module (Basis Dual compHom)
open LinearMap (mulLeft mem_ker mem_range_self)
open Equiv (sumCongr sum_comp arrowCongr prod_comp)
open LinearEquiv (ofBijective ofInjective)
open Fintype (equivFinOfCardEq)
open Matrix (one_apply det_apply toLin')
open Fin (castLE castLEEmb last)
open Module.Basis (ofVectorSpace ofVectorSpaceIndex)
open Submodule (span iSup_induction' subtype_injective neg_mem)
open DFunLike (coe)
theorem mU {G : Type*} [Semigroup G] (a b c : G) : a * b * c = a * (b * c) :=
 mul_assoc a b c
theorem sSS {M α : Type*} [Monoid M] [MulAction M α] (a b : M) (x : α) :
 a • b • x = (a * b) • x := smul_smul a b x
theorem sSu {α β : Type*} [AddCommMonoid β] {s : Finset α} {f : α → β} (a : α)
 (h₀ : ∀ b ∈ s, b ≠ a → f b = 0) (h₁ : a ∉ s → f a = 0) : ∑ x ∈ s, f x = f a :=
 Finset.sum_eq_single a h₀ h₁
lemma mUn {α : Type*} [Fintype α] (x : α) : x ∈ Finset.univ := Finset.mem_univ x
theorem sAD {α β : Type*} [AddCommMonoid β] {s : Finset α} {f g : α → β} :
 ∑ x ∈ s, (f x + g x) = ∑ x ∈ s, f x + ∑ x ∈ s, g x := Finset.sum_add_distrib
theorem mSm {α β : Type*} [NonUnitalNonAssocSemiring β] (s : Finset α) (f : α → β)
 (a : β) : a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := Finset.mul_sum s f a
theorem eqE {α β : Sort*} {f g : α ≃ β} (h : ∀ x, f x = g x) : f = g :=
 Equiv.ext h
theorem lmE {R S M₁ M₂ : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
 [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R M₁] [Module S M₂] {f g : M₁ →ₛₗ[σ] M₂}
 (h : ∀ x, f x = g x) : f = g := LinearMap.ext h
theorem pSa {ι : Type*} {M : ι → Type*} {α : Type*} [∀ i, SMul α (M i)]
 (a : α) (f : ∀ i, M i) (i : ι) : (a • f) i = a • f i := rfl
theorem sMA {R A : Type*} [NonUnitalNonAssocSemiring A] [SMul R A]
 [IsScalarTower R A A] (r : R) (a b : A) : r • a * b = r • (a * b) :=
 smul_mul_assoc r a b
theorem mSC {R A : Type*} [NonUnitalNonAssocSemiring A] [SMul R A]
 [SMulCommClass R A A] (r : R) (a b : A) : a * r • b = r • (a * b) :=
 mul_smul_comm r a b
abbrev cA {α β : Sort*} {a₁ a₂ : α} (f : α → β) (h : a₁ = a₂) : f a₁ = f a₂ :=
 congrArg f h
abbrev sE {α : Sort*} {p : α → Prop} {a₁ a₂ : Subtype p} (h : a₁.1 = a₂.1) :
 a₁ = a₂ := Subtype.ext h
abbrev pSg {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, Zero (M i)]
 (i : ι) (x : M i) : ∀ j, M j := Pi.single i x
lemma sMs {k G : Type*} [Semiring k] [Mul G] (a b : G) (r s : k) :
 MonoidAlgebra.single a r * MonoidAlgebra.single b s =
 MonoidAlgebra.single (a * b) (r * s) := MonoidAlgebra.single_mul_single a b r s
abbrev fS {α β : Sort*} (f : α → β) : Prop := Function.Surjective f
abbrev fB {α β : Sort*} (f : α → β) : Prop := Function.Bijective f
theorem mA {F α β : Type*} [FunLike F α β] [Add α] [Add β] [AddHomClass F α β]
 (f : F) (x y : α) : f (x + y) = f x + f y := map_add f x y
theorem mM {F α β : Type*} [FunLike F α β] [Mul α] [Mul β] [MulHomClass F α β]
 (f : F) (x y : α) : f (x * y) = f x * f y := map_mul f x y
theorem mZ {F α β : Type*} [FunLike F α β] [Zero α] [Zero β] [ZeroHomClass F α β]
 (f : F) : f 0 = 0 := map_zero f
theorem mSu {F α β ι : Type*} [AddCommMonoid α] [AddCommMonoid β] [FunLike F α β]
 [AddMonoidHomClass F α β] (f : F) (g : ι → α) (s : Finset ι) :
 f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := map_sum f g s
theorem sEZ {G : Type*} [AddGroup G] {a b : G} : a - b = 0 ↔ a = b := sub_eq_zero
theorem mAd {R : Type*} [Mul R] [Add R] [LeftDistribClass R] (a b c : R) :
 a * (b + c) = a * b + a * c := mul_add a b c
theorem aMl {R : Type*} [Mul R] [Add R] [RightDistribClass R] (a b c : R) :
 (a + b) * c = a * c + b * c := add_mul a b c
theorem oM {M : Type*} [MulOneClass M] (a : M) : 1 * a = a := one_mul a
theorem mO {M : Type*} [MulOneClass M] (a : M) : a * 1 = a := mul_one a
theorem mZe {M : Type*} [MulZeroClass M] (a : M) : a * 0 = 0 := mul_zero a
theorem zM {M : Type*} [MulZeroClass M] (a : M) : 0 * a = 0 := zero_mul a
theorem mX {F R M N : Type*} [FunLike F M N] [SMul R M] [SMul R N]
 [MulActionHomClass F R M N] (f : F) (r : R) (x : M) : f (r • x) = r • f x := map_smul f r x
lemma sD {α : Type*} [DecidableEq α] {s t : Finset α} {a : α}
 (h : a ∈ s \ t) : a ∈ s ∧ a ∉ t := Finset.mem_sdiff.mp h
lemma sI {α : Type*} [DecidableEq α] {s t : Finset α} {a : α}
 (h : a ∈ s ∧ a ∉ t) : a ∈ s \ t := Finset.mem_sdiff.mpr h
lemma fM {α : Type*} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α}
 (h : a ∈ s.filter p) : a ∈ s ∧ p a := Finset.mem_filter.mp h
lemma fR {α : Type*} {p : α → Prop} [DecidablePred p] {s : Finset α} {a : α}
 (h : a ∈ s ∧ p a) : a ∈ s.filter p := Finset.mem_filter.mpr h
lemma gEM {α : Type*} {l : List α} {i : ℕ} (h : i < l.length) :
 l[i] ∈ l := List.getElem_mem h
lemma gSN {α : Type*} {l : List α} {i j : ℕ} {a : α} (h : i ≠ j)
 (hj : j < (l.set i a).length) : (l.set i a)[j] = l[j]'(by simpa using hj) :=
 List.getElem_set_ne h hj
lemma gSS {α : Type*} {l : List α} {i : ℕ} {a : α} (hi : i < (l.set i a).length) :
 (l.set i a)[i] = a := List.getElem_set_self hi
lemma iP {c : Prop} [Decidable c] {α : Sort*} {t e : α} (hc : c) :
 (if c then t else e) = t := if_pos hc
lemma iN {c : Prop} [Decidable c] {α : Sort*} {t e : α} (hc : ¬c) :
 (if c then t else e) = e := if_neg hc
lemma sMS {α : Type*} (a : α) : a ∈ ({a} : Set α) := Set.mem_singleton a
lemma oSI {α : Type*} {a b : α} : (some a = some b) = (a = b) :=
 Option.some.injEq a b
lemma gRL {μ : YD} {i : ℕ} {h : i < μ.rowLens.length} :
 μ.rowLens[i] = μ.rowLen i := YoungDiagram.get_rowLens
abbrev oRL := YoungDiagram.ofRowLens
lemma pSA {ι M : Type*} [DecidableEq ι] [Zero M] (i : ι) (x : M) (j : ι) :
 Pi.single (M := fun _ => M) i x j = if j = i then x else 0 := by
 by_cases h : j = i <;> simp [h]
lemma mCm {G : Type*} [CommMagma G] (a b : G) : a * b = b * a := mul_comm a b
lemma lSt {α : Type*} {l : List α} {i : ℕ} {a : α} :
 (l.set i a).length = l.length := List.length_set
lemma mFN {α : Type*} {L : List (List α)} {a : α} :
 a ∈ L.flatten ↔ ∃ l ∈ L, a ∈ l := List.mem_flatten
lemma lLL {α : Type*} [Preorder α] {a b c : α} (h₁ : a < b) (h₂ : b ≤ c) :
 a < c := lt_of_lt_of_le h₁ h₂
lemma lDL {α : Type*} {xs : List α} :
 xs.dropLast.length = xs.length - 1 := List.length_dropLast
lemma mAt {α : Type*} (s : Finset α) (x : {x // x ∈ s}) :
 x ∈ s.attach := Finset.mem_attach s x
lemma lAp {α : Type*} {s t : List α} :
 (s ++ t).length = s.length + t.length := List.length_append
lemma lSg {α : Type*} {a : α} : [a].length = 1 := List.length_singleton
lemma mAp {α : Type*} {a : α} {s t : List α} :
 a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t := List.mem_append
abbrev fRg (n : ℕ) : Finset ℕ := Finset.range n
lemma mRg {n m : ℕ} : m ∈ Finset.range n ↔ m < n := Finset.mem_range
lemma lLE {α : Type*} [PartialOrder α] {a b : α} (h₁ : a ≤ b) (h₂ : a ≠ b) :
 a < b := lt_of_le_of_ne h₁ h₂
lemma lEQ {α : Type*} [LT α] {a b c : α} (h₁ : a < b) (h₂ : b = c) :
 a < c := lt_of_lt_of_eq h₁ h₂
lemma sEz {α β : Type*} [AddCommMonoid β] {s : Finset α} {f : α → β}
 (h : ∀ x ∈ s, f x = 0) : ∑ x ∈ s, f x = 0 := Finset.sum_eq_zero h
lemma gCZ {α : Type*} {a : α} {as : List α} {h : 0 < (a :: as).length} :
 (a :: as)[0] = a := List.getElem_cons_zero a as h
lemma gCS {α : Type*} {a : α} {as : List α} {i : ℕ}
 {h : i + 1 < (a :: as).length} : (a :: as)[i + 1] = as[i]'(by simpa using h) :=
 List.getElem_cons_succ a as i h
abbrev mDR := MonoidAlgebra.mapDomainRingHom
lemma pCA {α β : Type*} (e : α ≃ β) (σ : EP α) (x : β) :
 e.permCongr σ x = e (σ (e.symm x)) := Equiv.permCongr_apply e σ x
lemma gAL {α : Type*} {as bs : List α} {i : ℕ} (hi : i < as.length) :
 (as ++ bs)[i]'(by simp; omega) = as[i] := List.getElem_append_left hi
lemma mDS {k G H : Type*} [Semiring k] {f : G → H} {a : G} {b : k} :
 MonoidAlgebra.mapDomain f (MonoidAlgebra.single a b) = MonoidAlgebra.single (f a) b :=
 MonoidAlgebra.mapDomain_single
lemma mIG {α : Type*} {l : List α} {a : α} :
 a ∈ l ↔ ∃ (i : ℕ) (h : i < l.length), l[i] = a := List.mem_iff_getElem
lemma pIG {α : Type*} {R : α → α → Prop} {l : List α} :
 l.Pairwise R ↔ ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j → R l[i] l[j] :=
 List.pairwise_iff_getElem
lemma lPC {α : Type*} {R : α → α → Prop} {a : α} {l : List α} :
 (a :: l).Pairwise R ↔ (∀ a' ∈ l, R a a') ∧ l.Pairwise R := List.pairwise_cons
lemma lMS {α : Type*} {a b : α} : a ∈ [b] ↔ a = b := List.mem_singleton
lemma fMS {α : Type*} {a b : α} : a ∈ ({b} : Finset α) ↔ a = b := Finset.mem_singleton
lemma zMm {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
 (p : Submodule R M) : (0 : M) ∈ p := Submodule.zero_mem p
lemma aMS (A : Type*) {R M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
 [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] (r : R) (x : M) :
 algebraMap R A r • x = r • x := IsScalarTower.algebraMap_smul A r x
abbrev oVI (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :=
 Module.Basis.ofVectorSpaceIndex K V
abbrev oVS (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :=
 Module.Basis.ofVectorSpace K V
lemma nAp {α : Type*} {l₁ l₂ : List α} :
 (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := List.nodup_append
lemma iIm {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
 [Module R M] [Module R N] (f : M →ₗ[R] N) :
 Function.Injective f ↔ ∀ x, f x = 0 → x = 0 := injective_iff_map_eq_zero f
lemma dAG {α : Type*} {l : List α} (h : l ≠ []) :
 l.dropLast ++ [l.getLast h] = l := List.dropLast_append_getLast h
section FileP1
open MonoidAlgebra
namespace P1
abbrev PA (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) := MonoidAlgebra K (EP S)
def RowPerm (S : Finset (ℕ × ℕ)) : Subgroup (EP S) where
 carrier := {σ | ∀ x : S, (σ x).1.1 = x.1.1}
 mul_mem' {_σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
 one_mem' _ := rfl
 inv_mem' {σ} hσ x := (hσ (σ⁻¹ x)).symm.trans (cA (fun y : S => y.1.1) (σ.apply_symm_apply x))
def ColPerm (S : Finset (ℕ × ℕ)) : Subgroup (EP S) where
 carrier := {τ | ∀ x : S, (τ x).1.2 = x.1.2}
 mul_mem' {_σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
 one_mem' _ := rfl
 inv_mem' {σ} hσ x := (hσ (σ⁻¹ x)).symm.trans (cA (fun y : S => y.1.2) (σ.apply_symm_apply x))
@[simp] lemma mem_rowPerm_iff {S : Finset (ℕ × ℕ)} {σ : EP S} :
 σ ∈ RowPerm S ↔ ∀ x : S, (σ x).1.1 = x.1.1 := Iff.rfl
@[simp] lemma mem_colPerm_iff {S : Finset (ℕ × ℕ)} {τ : EP S} :
 τ ∈ ColPerm S ↔ ∀ x : S, (τ x).1.2 = x.1.2 := Iff.rfl
lemma a0 (S : Finset (ℕ × ℕ)) {σ : EP S}
 (hr : σ ∈ RowPerm S) (hc : σ ∈ ColPerm S) : σ = 1 := by
 ext x
 · exact mem_rowPerm_iff.mp hr x
 · exact mem_colPerm_iff.mp hc x
def rF (S : Finset (ℕ × ℕ)) : Finset (EP S) :=
 open Classical in univ.filter (fun σ : EP S => σ ∈ RowPerm S)
def cF (S : Finset (ℕ × ℕ)) : Finset (EP S) :=
 open Classical in univ.filter (fun τ : EP S => τ ∈ ColPerm S)
@[simp] lemma mRF {S : Finset (ℕ × ℕ)} {σ : EP S} :
 σ ∈ rF S ↔ σ ∈ RowPerm S := by
 classical simp [rF]
@[simp] lemma mCF {S : Finset (ℕ × ℕ)} {τ : EP S} :
 τ ∈ cF S ↔ τ ∈ ColPerm S := by
 classical simp [cF]
def aE (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) : PA K S := ∑ σ ∈ rF S, single σ (1 : K)
def bE (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) : PA K S :=
 ∑ τ ∈ cF S, single τ ((psg τ : ℤ) : K)
lemma a3 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 (σ : EP S) (c : K) : single σ c = c • single σ (1 : K) := by
 rw [smul_single, sEm, mO]
def pS (K : Type*) [CommRing K] {S : Finset (ℕ × ℕ)} :
 PA K S →ₗ[K] PA K S where
 toFun x := x.coeff.sum fun σ c => single σ⁻¹ c
 map_add' x y := by
  change (x.coeff + y.coeff).sum (fun σ c => single σ⁻¹ c) = _
  exact Finsupp.sum_add_index' (fun _ => single_zero _) (fun _ _ _ => single_add _ _ _)
 map_smul' r x := by
  change (r • x.coeff).sum (fun σ c => single σ⁻¹ c) = r • _
  rw [Finsupp.sum_smul_index' (fun _ => single_zero _), Finsupp.smul_sum]
  refine sc fun σ _ => ?_
  change single σ⁻¹ (r * x.coeff σ) = r • single σ⁻¹ (x.coeff σ); rw [smul_single, sEm]
lemma a4 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 (σ : EP S) (c : K) : pS K (single σ c) = single σ⁻¹ c := by
 change (single σ c).coeff.sum (fun τ d => single τ⁻¹ d) = single σ⁻¹ c
 rw [coeff_single, Finsupp.sum_single_index (h := fun τ d => single τ⁻¹ d) (single_zero _)]
lemma a5 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)} (x : PA K S) :
 pS K (pS K x) = x := by
 induction x using MonoidAlgebra.induction_linear with
 | zero => simp
 | add x y hx hy => simp [mA, hx, hy]
 | single σ c => simp [a4]
lemma a6 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)} (x y : PA K S) :
 pS K (x * y) = pS K y * pS K x := by
 induction x using MonoidAlgebra.induction_linear with
 | zero => simp
 | add x₁ x₂ h₁ h₂ => simp [aMl, mAd, mA, h₁, h₂]
 | single σ c =>
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => simp [mAd, aMl, mA, h₁, h₂]
  | single τ d =>
   simp [sMs, a4, mul_inv_rev, mCm]
lemma a7 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 (x : PA K S) (σ : EP S) : (pS K x).coeff σ = x.coeff σ⁻¹ := by
 induction x using MonoidAlgebra.induction_linear with
 | zero => simp
 | add x y hx hy => simp [mA, hx, hy]
 | single τ c =>
  classical
  simp only [a4, coeff_single, Finsupp.single_apply]
  by_cases h : τ⁻¹ = σ
  · have : τ = σ⁻¹ := by rw [← h, inv_inv]
    simp [h, this]
  · have : τ ≠ σ⁻¹ := fun ht => h (by rw [ht, inv_inv])
    simp [h, this]
lemma a8 {K : Type*} [CommRing K] (S : Finset (ℕ × ℕ)) :
 pS K (aE K S) = aE K S := by
 simp only [aE, mSu, a4]
 refine sum_nbij' (·⁻¹) (·⁻¹) ?_ ?_ ?_ ?_ ?_ <;> intro σ hσ
 · exact mRF.mpr ((RowPerm S).inv_mem (mRF.mp hσ))
 · exact mRF.mpr ((RowPerm S).inv_mem (mRF.mp hσ))
 · exact inv_inv σ
 · exact inv_inv σ
 · rfl
lemma a9 {K : Type*} [CommRing K] (S : Finset (ℕ × ℕ)) :
 pS K (bE K S) = bE K S := by
 simp only [bE, mSu, a4]
 refine sum_nbij' (·⁻¹) (·⁻¹) ?_ ?_ ?_ ?_ ?_ <;> intro σ hσ
 · exact mCF.mpr ((ColPerm S).inv_mem (mCF.mp hσ))
 · exact mCF.mpr ((ColPerm S).inv_mem (mCF.mp hσ))
 · exact inv_inv σ
 · exact inv_inv σ
 · simp [Perm.sign_inv]
lemma b0 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 {σ : EP S} (hσ : σ ∈ RowPerm S) :
 single σ (1 : K) * aE K S = aE K S := by
 simp only [aE, mSm, sMs, oM]
 refine sum_nbij' (σ * ·) (σ⁻¹ * ·) ?_ ?_ ?_ ?_ ?_ <;> intro τ hτ
 · exact mRF.mpr ((RowPerm S).mul_mem hσ (mRF.mp hτ))
 · exact mRF.mpr ((RowPerm S).mul_mem ((RowPerm S).inv_mem hσ) (mRF.mp hτ))
 · exact inv_mul_cancel_left σ τ
 · exact mul_inv_cancel_left σ τ
 · rfl
lemma aElem_mul_single {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 {σ : EP S} (hσ : σ ∈ RowPerm S) :
 aE K S * single σ (1 : K) = aE K S := by
 have := cA (pS K) (b0 (K := K) ((RowPerm S).inv_mem hσ))
 simpa [a6, a8, a4] using this
lemma b1 (K : Type*) [CommRing K] {α : Type*} [DecidableEq α] [Fintype α]
 (τ : EP α) :
 ((psg τ : ℤ) : K) * ((psg τ : ℤ) : K) = 1 := by
 have hz : (psg τ : ℤ) * (psg τ : ℤ) = 1 := by
  rcases Int.units_eq_one_or (psg τ) with h | h <;> simp [h]
 calc ((psg τ : ℤ) : K) * ((psg τ : ℤ) : K)
   = (((psg τ : ℤ) * (psg τ : ℤ) : ℤ) : K) := (Int.cast_mul _ _).symm
  _ = ((1 : ℤ) : K) := by rw [hz]
  _ = 1 := Int.cast_one
lemma single_mul_bElem {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 {τ : EP S} (hτ : τ ∈ ColPerm S) :
 single τ (1 : K) * bE K S = ((psg τ : ℤ) : K) • bE K S := by
 simp only [bE, mSm, sMs, oM, smul_sum, smul_single, sEm]
 refine sum_nbij' (τ * ·) (τ⁻¹ * ·) ?_ ?_ ?_ ?_ ?_ <;> intro ρ hρ
 · exact mCF.mpr ((ColPerm S).mul_mem hτ (mCF.mp hρ))
 · exact mCF.mpr ((ColPerm S).mul_mem ((ColPerm S).inv_mem hτ) (mCF.mp hρ))
 · exact inv_mul_cancel_left τ ρ
 · exact mul_inv_cancel_left τ ρ
 · congr 1; rw [mM, Units.val_mul, Int.cast_mul, ← mU, b1, oM]
lemma b2 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 {τ : EP S} (hτ : τ ∈ ColPerm S) :
 bE K S * single τ (1 : K) = ((psg τ : ℤ) : K) • bE K S := by
 have := cA (pS K) (single_mul_bElem (K := K) ((ColPerm S).inv_mem hτ))
 simpa [a6, a9, a4, mX, Perm.sign_inv] using this
lemma aElem_mul_aElem {K : Type*} [CommRing K] (S : Finset (ℕ × ℕ)) :
 aE K S * aE K S = ((rF S).card : K) • aE K S := by
 calc aE K S * aE K S
   = ∑ σ ∈ rF S, single σ (1 : K) * aE K S := by rw [aE, sum_mul]
  _ = ∑ _σ ∈ rF S, aE K S :=
   sc fun σ hσ => b0 (mRF.mp hσ)
  _ = ((rF S).card : K) • aE K S := by rw [sum_const, Nat.cast_smul_eq_nsmul K]
lemma bElem_mul_bElem {K : Type*} [CommRing K] (S : Finset (ℕ × ℕ)) :
 bE K S * bE K S = ((cF S).card : K) • bE K S := by
 calc bE K S * bE K S
   = ∑ τ ∈ cF S, single τ ((psg τ : ℤ) : K) * bE K S := by rw [bE, sum_mul]
  _ = ∑ τ ∈ cF S,
   ((psg τ : ℤ) : K) • (single τ (1 : K) * bE K S) := by
   refine sc fun τ _ => by rw [← sMA, a3]
  _ = ∑ _τ ∈ cF S, bE K S := by
       refine sc fun τ hτ => ?_
       rw [single_mul_bElem (mCF.mp hτ), sSS, b1, one_smul]
  _ = ((cF S).card : K) • bE K S := by rw [sum_const, Nat.cast_smul_eq_nsmul K]
lemma b3 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)} (z : PA K S) :
 z = ∑ σ : EP S, single σ (z.coeff σ) := by
 classical
 apply coeff_injective; ext τ; simp [coeff_sum, coeff_single]
lemma b4 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 (x y : PA K S) :
 (x * pS K y).coeff 1 = ∑ σ : EP S, x.coeff σ * y.coeff σ := by
 classical
 conv_lhs => rw [b3 x, b3 (pS K y)]
 simp only [sum_mul, mSm, sMs, coeff_sum, Finsupp.finsetSum_apply,
  coeff_single, Finsupp.single_apply, a7]
 rw [sum_comm]
 refine sc fun σ _ => ?_
 rw [sSu σ⁻¹]
 · simp
 · intro τ _ hτ
   have hne : σ * τ ≠ 1 := fun h => hτ (eq_inv_of_mul_eq_one_right h)
   simp [hne]
 · intro h; exact absurd (mUn _) h
lemma b5 {S : Finset (ℕ × ℕ)} (y : PA ℚ S) :
 y * pS ℚ y = 0 ↔ y = 0 := by
 constructor
 · intro h
   have h0 : ∑ σ : EP S, (y.coeff σ) ^ 2 = 0 := by
    have := cA (fun z : PA ℚ S => z.coeff 1) h
    simpa [b4, sq] using this
   have hall : ∀ σ : EP S, (y.coeff σ) ^ 2 = 0 := fun σ =>
    (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h0 σ (mUn _)
   apply coeff_injective; ext σ; exact pow_eq_zero_iff (by norm_num) |>.mp (hall σ)
 · rintro rfl; simp
lemma b6 {S : Finset (ℕ × ℕ)} (y : PA ℚ S) :
 pS ℚ y * y = 0 ↔ y = 0 := by
 constructor
 · intro h
   have h' : pS ℚ y * pS ℚ (pS ℚ y) = 0 := by simpa [a5] using h
   have := (b5 (pS ℚ y)).mp h'
   simpa [a5] using cA (pS ℚ) this
 · rintro rfl; simp
lemma b7 {S : Finset (ℕ × ℕ)} (a b r : PA ℚ S) (α β : ℚ)
 (ha : pS ℚ a = a) (hb : pS ℚ b = b)
 (ha2 : a * a = α • a) (hb2 : b * b = β • b)
 (h : a * b * a * b * r = 0) : a * b * r = 0 := by
 have hy : b * a * b * r = 0 := by
  refine (b6 (b * a * b * r)).mp ?_
  have hstar : pS ℚ (b * a * b * r) = pS ℚ r * b * a * b := by rw [a6, a6, a6, ha, hb, mU, mU]
  calc pS ℚ (b * a * b * r) * (b * a * b * r)
    = pS ℚ r * b * a * (b * b) * a * b * r := by rw [hstar]; simp only [mU]
   _ = β • (pS ℚ r * b * (a * b * a * b * r)) := by rw [hb2, mSC, sMA, sMA, sMA]; simp only [mU]
   _ = 0 := by rw [h, mZe, smul_zero]
 refine (b6 (a * b * r)).mp ?_
 have hstar2 : pS ℚ (a * b * r) = pS ℚ r * b * a := by rw [a6, a6, ha, hb, mU]
 calc pS ℚ (a * b * r) * (a * b * r)
   = pS ℚ r * b * (a * a) * b * r := by rw [hstar2]; simp only [mU]
  _ = α • (pS ℚ r * (b * a * b * r)) := by rw [ha2, mSC, sMA, sMA]; simp only [mU]
  _ = 0 := by rw [hy, mZe, smul_zero]
lemma b8 {S : Finset (ℕ × ℕ)} (r : PA ℚ S)
 (h : aE ℚ S * bE ℚ S * aE ℚ S * bE ℚ S * r = 0) :
 aE ℚ S * bE ℚ S * r = 0 :=
 b7 (aE ℚ S) (bE ℚ S) r ((rF S).card : ℚ) ((cF S).card : ℚ)
  (a8 S) (a9 S) (aElem_mul_aElem S) (bElem_mul_bElem S) h
def b9 {K : Type*} [Field K] [CharZero K] {S : Finset (ℕ × ℕ)}
 (f : K →ₗ[ℚ] ℚ) : PA K S →ₗ[ℚ] PA ℚ S where
 toFun x := .ofCoeff (Finsupp.mapRange.linearMap f x.coeff)
 map_add' x y := by apply coeff_injective; exact mA (Finsupp.mapRange.linearMap f) x.coeff y.coeff
 map_smul' q x := by apply coeff_injective; exact mX (Finsupp.mapRange.linearMap f) q x.coeff
lemma c3 {K : Type*} [Field K] [CharZero K] {S : Finset (ℕ × ℕ)}
 (f : K →ₗ[ℚ] ℚ) (x : PA K S) (σ : EP S) :
 (b9 f x).coeff σ = f (x.coeff σ) := rfl
lemma c4 {K : Type*} [Field K] [CharZero K] {S : Finset (ℕ × ℕ)}
 (f : K →ₗ[ℚ] ℚ) (σ : EP S) (c : K) :
 b9 f (single σ c) = single σ (f c) := by
 classical
 apply coeff_injective; ext τ; simp [c3, coeff_single, Finsupp.single_apply]
 split_ifs <;> simp
lemma c5 {K : Type*} [Field K] [CharZero K] {S : Finset (ℕ × ℕ)}
 (f : K →ₗ[ℚ] ℚ) (z : PA ℚ S) (w : PA K S) :
 b9 f (MonoidAlgebra.mapAlgHom (EP S) (Algebra.ofId ℚ K) z * w) = z * b9 f w := by
 induction z using MonoidAlgebra.induction_linear with
 | zero => simp
 | add z₁ z₂ h₁ h₂ => simp [aMl, mA, h₁, h₂]
 | single σ q =>
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => rw [mAd, mA, h₁, h₂, mA, mAd]
  | single τ k =>
   simp only [mapAlgHom_single, sMs, c4]; congr 1
   rw [Algebra.ofId_apply, ← Algebra.smul_def, mX, sEm]
lemma c6 {K : Type*} [Field K] [CharZero K] {S : Finset (ℕ × ℕ)}
 (r : PA K S)
 (h : aE K S * bE K S * aE K S * bE K S * r = 0) :
 aE K S * bE K S * r = 0 := by
 let mapQK : PA ℚ S →ₐ[ℚ] PA K S := MonoidAlgebra.mapAlgHom (EP S) (Algebra.ofId ℚ K)
 have hmap_a : mapQK (aE ℚ S) = aE K S := by simp [mapQK, aE, mSu, mapAlgHom_single]
 have hmap_b : mapQK (bE ℚ S) = bE K S := by simp [mapQK, bE, mSu, mapAlgHom_single]
 let B := oVS ℚ K
 have hres : ∀ i, aE ℚ S * bE ℚ S * b9 (B.coord i) r = 0 := by
  intro i
  refine b8 _ ?_
  have := cA (b9 (B.coord i)) h
  rw [← hmap_a, ← hmap_b] at this; simpa [mU, mapQK, c5, mZ] using this
 apply coeff_injective; ext σ
 refine B.repr.injective (Finsupp.ext fun i => ?_)
 have hi := cA (fun z : PA ℚ S => z.coeff σ) (hres i)
 have hp : b9 (B.coord i) (aE K S * bE K S * r) = aE ℚ S * bE ℚ S * b9 (B.coord i) r := by
  rw [← hmap_a, ← hmap_b, mU, c5, c5, mU]
 have : (b9 (B.coord i) (aE K S * bE K S * r)).coeff σ =
  (B.repr ((aE K S * bE K S * r).coeff σ)) i := rfl
 rw [← this, hp, hi]
 simp
end P1
end FileP1
section FileP2
open MonoidAlgebra
namespace P2
open MonoidAlgebra
open P1
def cElem (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) : PA K S := bE K S * aE K S
def c7 {S₁ S₂ : Finset (ℕ × ℕ)} (e : S₁ ≃ S₂) :
 EP S₁ ≃* EP S₂ where
 toEquiv := Equiv.permCongr e
 map_mul' σ τ := by apply eqE; intro x; simp [pCA, Perm.mul_apply]
lemma mapDomainRingHom_single' {K : Type*} [CommRing K] {G H : Type*} [Monoid G] [Monoid H]
 (f : G →* H) (g : G) (c : K) :
 mDR K f (single g c) = single (f g) c := by
 simp [mDR, mapDomain]
lemma c8 {K : Type*} [Field K] [CharZero K]
 {S₁ S₂ : Finset (ℕ × ℕ)} (e : S₁ ≃ S₂) (σ : EP S₂)
 {x₁ x₂ : S₁} (hne : x₁ ≠ x₂) (hrow : x₁.1.1 = x₂.1.1)
 (hcol : (σ (e x₁)).1.2 = (σ (e x₂)).1.2) :
 bE K S₂ * single σ (1 : K) * mDR K (c7 e).toMonoidHom (aE K S₁) = 0 := by
 classical
 set t : EP S₁ := Equiv.swap x₁ x₂
 have ht_row : t ∈ RowPerm S₁ := by
  intro x
  by_cases h1 : x = x₁
  · subst h1; simpa [t] using hrow.symm
  · by_cases h2 : x = x₂
    · subst h2; simpa [t] using hrow
    · simp [t, Equiv.swap_apply_of_ne_of_ne h1 h2]
 set s : EP S₂ := Equiv.swap (σ (e x₁)) (σ (e x₂))
 have hs_col : s ∈ ColPerm S₂ := by
  intro y
  by_cases h1 : y = σ (e x₁)
  · subst h1; simpa [s] using hcol.symm
  · by_cases h2 : y = σ (e x₂)
    · subst h2; simpa [s] using hcol
    · simp [s, Equiv.swap_apply_of_ne_of_ne h1 h2]
 have hs_ne : σ (e x₁) ≠ σ (e x₂) := fun h => hne (e.injective (σ.injective h))
 have hs_sign : psg s = -1 := Perm.sign_swap hs_ne
 have hcomm : s * σ = σ * c7 e t := by
  apply eqE; intro y; change s (σ y) = σ (e (t (e.symm y)))
  by_cases h1 : y = e x₁
  · subst h1; simp [s, t]
  · by_cases h2 : y = e x₂
    · subst h2; simp [s, t]
    · have hy1 : e.symm y ≠ x₁ := fun h => h1 (by rw [← h, e.apply_symm_apply])
      have hy2 : e.symm y ≠ x₂ := fun h => h2 (by rw [← h, e.apply_symm_apply])
      have hsy1 : σ y ≠ σ (e x₁) := fun h => h1 (σ.injective h)
      have hsy2 : σ y ≠ σ (e x₂) := fun h => h2 (σ.injective h)
      simp [s, t, Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne hsy1 hsy2]
 set a₁ := mDR K (c7 e).toMonoidHom (aE K S₁)
 have ht_fix : single (c7 e t) (1 : K) * a₁ = a₁ := by
  have := cA (mDR K (c7 e).toMonoidHom)
   (b0 (K := K) ht_row)
  simpa [a₁, mM, mapDomainRingHom_single'] using this
 have hneg : bE K S₂ * single σ (1 : K) * a₁ = -(bE K S₂ * single σ (1 : K) * a₁) := by
  calc bE K S₂ * single σ (1 : K) * a₁
    = bE K S₂ * single σ (1 : K) * (single (c7 e t) (1 : K) * a₁) := by rw [ht_fix]
   _ = bE K S₂ * single (σ * c7 e t) (1 : K) * a₁ := by rw [← mU, mU (bE K S₂), sMs, mO]
   _ = bE K S₂ * single (s * σ) (1 : K) * a₁ := by rw [← hcomm]
   _ = (bE K S₂ * single s (1 : K)) * single σ (1 : K) * a₁ := by
        rw [mU (bE K S₂), mU (bE K S₂), sMs, mO, mU]
   _ = (((psg s : ℤ) : K) • bE K S₂) * single σ (1 : K) * a₁ := by rw [b2 hs_col]
   _ = -(bE K S₂ * single σ (1 : K) * a₁) := by simp [hs_sign]
 have h2 : (2 : K) • (bE K S₂ * single σ (1 : K) * a₁) = 0 := by
  rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hneg
 exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
def Dominates (μ ν : YD) : Prop := ∀ k : ℕ, ∑ i ∈ range k, ν.rowLen i ≤ ∑ i ∈ range k, μ.rowLen i
lemma c9 (μ : YD) (k : ℕ) :
 (μ.cells.filter (fun x => x.1 < k)).card = ∑ i ∈ range k, μ.rowLen i := by
 have hbi : μ.cells.filter (fun x => x.1 < k) =
  (range k).biUnion (fun i => (range (μ.rowLen i)).image (fun j => (i, j))) := by
  ext ⟨i, j⟩; simp only [mem_filter, YoungDiagram.mem_cells, mem_biUnion, mRg, mem_image]
  constructor
  · rintro ⟨hij, hi⟩; exact ⟨i, hi, j, μ.mem_iff_lt_rowLen.mp hij, rfl⟩
  · rintro ⟨i', hi', j', hj', he⟩; cases he; exact ⟨μ.mem_iff_lt_rowLen.mpr hj', hi'⟩
 rw [hbi, card_biUnion]
 · refine sc fun i _ => ?_
   rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_range]
 · intro i₁ _ i₂ _ hne
   change Disjoint _ _; rw [disjoint_left]; rintro ⟨i, j⟩ h₁ h₂; simp only [mem_image, mRg] at h₁ h₂
   obtain ⟨_, _, e1⟩ := h₁; obtain ⟨_, _, e2⟩ := h₂
   exact hne (Prod.mk.inj (e1.trans e2.symm)).1
lemma d0 (μ : YD) (k : ℕ) :
 ∑ i ∈ range k, μ.rowLen i = ∑ j ∈ range (μ.rowLen 0), min k (μ.colLen j) := by
 rw [← c9]
 have hbi : μ.cells.filter (fun x => x.1 < k) = (range (μ.rowLen 0)).biUnion (fun j =>
   (range (min k (μ.colLen j))).image (fun i => (i, j))) := by
  ext ⟨i, j⟩
  simp only [mem_filter, YoungDiagram.mem_cells, mem_biUnion, mRg, mem_image, lt_min_iff]
  constructor
  · rintro ⟨hij, hi⟩
    refine ⟨j, ?_, i, ⟨hi, μ.mem_iff_lt_colLen.mp hij⟩, rfl⟩
    exact μ.mem_iff_lt_rowLen.mp
     (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨zero_le i, le_rfl⟩) hij)
  · rintro ⟨j', _, i', ⟨hi', hcol⟩, he⟩
    cases he
    exact ⟨μ.mem_iff_lt_colLen.mpr hcol, hi'⟩
 rw [hbi, card_biUnion]
 · refine sc fun j _ => ?_
   rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_range]
 · intro j₁ _ j₂ _ hne
   change Disjoint _ _; rw [disjoint_left]; rintro ⟨i, j⟩ h₁ h₂; simp only [mem_image, mRg] at h₁ h₂
   obtain ⟨_, _, e1⟩ := h₁; obtain ⟨_, _, e2⟩ := h₂
   exact hne (Prod.mk.inj (e1.trans e2.symm)).2
lemma d1 (μ : YD) (k : ℕ) :
 (μ.cells.attach.filter (fun x => x.1.1 < k)).card = (μ.cells.filter (fun x => x.1 < k)).card := by
 refine card_bij (fun x _ => x.1) ?_ ?_ ?_
 · intro x hx; exact fR ⟨x.2, (fM hx).2⟩
 · intro _ _ _ _ h; exact sE h
 · intro y hy
   have hy' := fM hy
   exact ⟨⟨y, hy'.1⟩, fR ⟨mAt _ _, hy'.2⟩, rfl⟩
lemma d2 {μ ν : YD} (φ : ν.cells ≃ μ.cells)
 (hinj : ∀ x₁ x₂ : ν.cells, x₁.1.1 = x₂.1.1 → (φ x₁).1.2 = (φ x₂).1.2 → x₁ = x₂) :
 Dominates μ ν := by
 intro k
 have hcol_le : ∀ j ∈ range (μ.rowLen 0),
  ((ν.cells.attach.filter (fun x => x.1.1 < k ∧ (φ x).1.2 = j))).card ≤ min k (μ.colLen j) := by
  intro j _; apply le_min
  · calc (ν.cells.attach.filter (fun x => x.1.1 < k ∧ (φ x).1.2 = j)).card
      ≤ (range k).card := by
          refine card_le_card_of_injOn (fun x => x.1.1) ?_ ?_
          · intro x hx; exact mRg.mpr (fM hx).2.1
          · intro x₁ hx₁ x₂ hx₂ he
            have h₁ := (fM hx₁).2.2
            have h₂ := (fM hx₂).2.2
            exact hinj x₁ x₂ he (h₁.trans h₂.symm)
     _ = k := card_range k
  · calc (ν.cells.attach.filter (fun x => x.1.1 < k ∧ (φ x).1.2 = j)).card
      ≤ (range (μ.colLen j)).card := by
          refine card_le_card_of_injOn (fun x => (φ x).1.1) ?_ ?_
          · intro x hx
            have hcol := (fM hx).2.2
            have hmem : ((φ x).1.1, j) ∈ μ := hcol ▸ (φ x).2
            exact mRg.mpr (μ.mem_iff_lt_colLen.mp hmem)
          · intro x₁ hx₁ x₂ hx₂ he
            have h₁ := (fM hx₁).2.2
            have h₂ := (fM hx₂).2.2
            exact φ.injective (sE (Prod.ext he (h₁.trans h₂.symm)))
     _ = μ.colLen j := card_range _
 have hsum_eq : ∑ j ∈ range (μ.rowLen 0),
  (ν.cells.attach.filter (fun x => x.1.1 < k ∧ (φ x).1.2 = j)).card =
  ∑ i ∈ range k, ν.rowLen i := by
  rw [← card_biUnion]
  · have hbi : (range (μ.rowLen 0)).biUnion
     (fun j => ν.cells.attach.filter (fun x => x.1.1 < k ∧ (φ x).1.2 = j)) =
     ν.cells.attach.filter (fun x => x.1.1 < k) := by
     ext x; simp only [mem_biUnion, mRg, mem_filter, mAt, true_and]
     constructor
     · rintro ⟨_, _, hx, _⟩; exact hx
     · intro hx
       refine ⟨(φ x).1.2, ?_, hx, rfl⟩
       exact μ.mem_iff_lt_rowLen.mp
        (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨zero_le (φ x).1.1, le_rfl⟩) (φ x).2)
    rw [hbi, d1, c9]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _; rw [disjoint_left]; intro x h₁ h₂
    exact hne ((fM h₁).2.2.symm.trans (fM h₂).2.2)
 rw [d0 μ k, ← hsum_eq]; exact sum_le_sum hcol_le
lemma d3 {μ : YD} (σ : EP μ.cells)
 (hinj : ∀ x₁ x₂ : μ.cells, x₁.1.1 = x₂.1.1 → (σ x₁).1.2 = (σ x₂).1.2 → x₁ = x₂) :
 ∃ q ∈ ColPerm μ.cells, ∃ p ∈ RowPerm μ.cells, σ = q * p := by
 have hcnt : ∀ k j, j ∈ range (μ.rowLen 0) →
  (μ.cells.attach.filter (fun x => x.1.1 < k ∧ (σ x).1.2 = j)).card = min k (μ.colLen j) := by
  intro k
  have hcol_le : ∀ j ∈ range (μ.rowLen 0),
   (μ.cells.attach.filter (fun x => x.1.1 < k ∧ (σ x).1.2 = j)).card ≤ min k (μ.colLen j) := by
   intro j _; apply le_min
   · calc (μ.cells.attach.filter (fun x => x.1.1 < k ∧ (σ x).1.2 = j)).card
       ≤ (range k).card := by
           refine card_le_card_of_injOn (fun x => x.1.1) ?_ ?_
           · intro x hx; exact mRg.mpr (fM hx).2.1
           · intro x₁ hx₁ x₂ hx₂ he
             exact hinj x₁ x₂ he
              ((fM hx₁).2.2.trans (fM hx₂).2.2.symm)
      _ = k := card_range k
   · calc (μ.cells.attach.filter (fun x => x.1.1 < k ∧ (σ x).1.2 = j)).card
       ≤ (range (μ.colLen j)).card := by
           refine card_le_card_of_injOn (fun x => (σ x).1.1) ?_ ?_
           · intro x hx
             exact mRg.mpr
              (μ.mem_iff_lt_colLen.mp ((fM hx).2.2 ▸ (σ x).2))
           · intro x₁ hx₁ x₂ hx₂ he
             exact σ.injective (sE (Prod.ext he
              ((fM hx₁).2.2.trans (fM hx₂).2.2.symm)))
      _ = μ.colLen j := card_range _
  have hsum_eq : ∑ j ∈ range (μ.rowLen 0),
   (μ.cells.attach.filter (fun x => x.1.1 < k ∧ (σ x).1.2 = j)).card =
   ∑ j ∈ range (μ.rowLen 0), min k (μ.colLen j) := by
   rw [← d0 μ k, ← card_biUnion]
   · have hbi : (range (μ.rowLen 0)).biUnion
      (fun j => μ.cells.attach.filter (fun x => x.1.1 < k ∧ (σ x).1.2 = j)) =
      μ.cells.attach.filter (fun x => x.1.1 < k) := by
      ext x; simp only [mem_biUnion, mRg, mem_filter, mAt, true_and]
      constructor
      · rintro ⟨_, _, hx, _⟩; exact hx
      · intro hx
        refine ⟨(σ x).1.2, μ.mem_iff_lt_rowLen.mp
         (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨zero_le (σ x).1.1, le_rfl⟩) (σ x).2),
         hx, rfl⟩
     rw [hbi, d1, c9]
   · intro j₁ _ j₂ _ hne
     change Disjoint _ _; rw [disjoint_left]; intro x h₁ h₂
     exact hne ((fM h₁).2.2.symm.trans (fM h₂).2.2)
  intro j hj; exact (sum_eq_sum_iff_of_le hcol_le).mp hsum_eq j hj
 have hmem_p : ∀ x : μ.cells, (x.1.1, (σ x).1.2) ∈ μ.cells := by
  intro x
  set r := x.1.1
  set j := (σ x).1.2
  have hj_lt : j < μ.rowLen 0 := μ.mem_iff_lt_rowLen.mp
   (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨zero_le (σ x).1.1, le_rfl⟩) (σ x).2)
  have hj_mem : j ∈ range (μ.rowLen 0) := mRg.mpr hj_lt
  have h1 := hcnt r j hj_mem
  have h2 := hcnt (r + 1) j hj_mem
  have hlt_card : (μ.cells.attach.filter (fun y => y.1.1 < r ∧ (σ y).1.2 = j)).card <
   (μ.cells.attach.filter (fun y => y.1.1 < r + 1 ∧ (σ y).1.2 = j)).card := by
   refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
   · intro y hy
     simp only [mem_filter, mAt, true_and] at hy ⊢; exact ⟨Nat.lt_succ_of_lt hy.1, hy.2⟩
   · intro he
     have hx_in : x ∈ μ.cells.attach.filter (fun y => y.1.1 < r + 1 ∧ (σ y).1.2 = j) :=
      fR ⟨mAt _ _, lt_succ_self r, rfl⟩
     rw [← he] at hx_in
     exact lt_irrefl r (fM hx_in).2.1
  rw [h1, h2] at hlt_card
  have hr_lt : r < μ.colLen j := by omega
  exact μ.mem_iff_lt_colLen.mpr hr_lt
 let pFun : μ.cells → μ.cells := fun x => ⟨(x.1.1, (σ x).1.2), hmem_p x⟩
 have hp_inj : Function.Injective pFun := by
  intro x₁ x₂ h
  have he := cA Subtype.val h
  exact hinj x₁ x₂ (Prod.mk.inj he).1 (Prod.mk.inj he).2
 let p : EP μ.cells := Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp hp_inj)
 have hp_row : p ∈ RowPerm μ.cells := fun _ => rfl
 let q : EP μ.cells := σ * p⁻¹
 have hq_col : q ∈ ColPerm μ.cells := by
  intro y; change (σ (p⁻¹ y)).1.2 = y.1.2
  have := cA (fun z : μ.cells => z.1.2) (p.apply_symm_apply y)
  exact this
 exact ⟨q, hq_col, p, hp_row, by simp [q]⟩
lemma d4 {K : Type*} [Field K] [CharZero K] (μ : YD)
 (z : PA K μ.cells) :
 ∃ c : K, bE K μ.cells * z * aE K μ.cells = c • cElem K μ.cells := by
 induction z using induction_linear with
 | zero => exact ⟨0, by simp⟩
 | add z₁ z₂ h₁ h₂ =>
  obtain ⟨c₁, hc₁⟩ := h₁; obtain ⟨c₂, hc₂⟩ := h₂
  exact ⟨c₁ + c₂, by rw [mAd, aMl, hc₁, hc₂, add_smul]⟩
 | single σ α =>
  by_cases hinj : ∀ x₁ x₂ : μ.cells, x₁.1.1 = x₂.1.1 → (σ x₁).1.2 = (σ x₂).1.2 → x₁ = x₂
  · obtain ⟨q, hq, p, hp, rfl⟩ := d3 σ hinj
    refine ⟨α * ((psg q : ℤ) : K), ?_⟩
    have hsingle : single (q * p) α = α • (single q (1 : K) * single p (1 : K)) := by
     rw [sMs, mO, smul_single, sEm, mO]
    rw [hsingle, mSC, sMA, mU (bE K μ.cells), mU (single q (1 : K)), b0 hp, ← mU (bE K μ.cells),
     b2 hq, sMA, sSS, cElem]
  · push Not at hinj
    obtain ⟨x₁, x₂, hrow, hcol, hne⟩ := hinj
    have h0 := c8 (K := K) (refl μ.cells) σ hne hrow hcol
    have hmap : mDR K (c7 (refl μ.cells)).toMonoidHom
     (aE K μ.cells) = aE K μ.cells := by
     simp only [aE, mSu, mapDomainRingHom_single']
     refine sc fun ρ _ => ?_
     apply coeff_injective
     change Finsupp.single (refl μ.cells * ρ * (refl μ.cells)⁻¹) (1 : K) = Finsupp.single ρ (1 : K)
     have hρ : refl μ.cells * ρ * (refl μ.cells)⁻¹ = ρ := by apply eqE; intro x; rfl
     rw [hρ]
    rw [hmap] at h0
    refine ⟨0, ?_⟩
    have hsingle : single σ α = α • single σ (1 : K) := by rw [smul_single, sEm, mO]
    rw [hsingle, mSC, sMA, h0, smul_zero, zero_smul]
lemma d5 {K : Type*} [Field K] [CharZero K] (μ : YD) :
 ∃ h : K, cElem K μ.cells * cElem K μ.cells = h • cElem K μ.cells := by
 obtain ⟨h, hh⟩ := d4 μ (aE K μ.cells * bE K μ.cells)
 exact ⟨h, by simpa [cElem, mU] using hh⟩
lemma d6 {K : Type*} [CommRing K] (S : Finset (ℕ × ℕ)) :
 (cElem K S).coeff 1 = 1 := by
 classical
 simp only [cElem, aE, bE, sum_mul, mSm, sMs,
  coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply, mO]
 rw [sSu 1]
 · rw [sSu 1]
   · simp
   · intro τ hτ hne; rw [iN (by simpa using hne)]
   · intro h; exact absurd (mCF.mpr (ColPerm S).one_mem) h
 · intro σ hσ hne
   refine sEz fun τ hτ => ?_
   have hmul_ne : τ * σ ≠ 1 := by
    intro heq
    have hσ_eq : τ = σ⁻¹ := eq_inv_of_mul_eq_one_left heq
    have hτ_row : τ ∈ RowPerm S := hσ_eq ▸ (RowPerm S).inv_mem (mRF.mp hσ)
    have hτ1 : τ = 1 := a0 S hτ_row (mCF.mp hτ)
    exact hne (by rw [hτ1, oM] at heq; exact heq)
   simp [hmul_ne]
 · intro h; exact absurd (mRF.mpr (RowPerm S).one_mem) h
lemma d7 {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 (z : PA K S) (σ : EP S) :
 (z * single σ (1 : K)).coeff σ = z.coeff 1 := by
 classical
 have hz : z = ∑ τ : EP S, single τ (z.coeff τ) := by
  apply coeff_injective; ext ρ; simp [coeff_sum, coeff_single]
 conv_lhs => rw [hz]
 simp only [sum_mul, sMs, mO, coeff_sum, Finsupp.finsetSum_apply,
  coeff_single, Finsupp.single_apply]
 rw [sSu 1]
 · simp
 · intro τ _ hτ
   have : τ * σ ≠ σ := fun he => hτ (mul_right_cancel (he.trans (oM σ).symm))
   rw [iN this]
 · intro h; exact absurd (mUn _) h
lemma d8 {K : Type*} [Field K] [CharZero K] (μ : YD) :
 ∃ h : K, h ≠ 0 ∧ cElem K μ.cells * cElem K μ.cells = h • cElem K μ.cells := by
 obtain ⟨h, hh⟩ := d5 (K := K) μ
 refine ⟨h, ?_, hh⟩
 intro h0; rw [h0, zero_smul] at hh
 let L : PA K μ.cells →ₗ[K] PA K μ.cells := mulLeft K (cElem K μ.cells)
 have hL2 : L.comp L = 0 := lmE fun x => by
  change cElem K μ.cells * (cElem K μ.cells * x) = 0; rw [← mU, hh, zM]
 have hnil : IsNilpotent L := ⟨2, by
  apply lmE; intro x; change (L.comp L) x = 0
  rw [hL2]; rfl⟩
 have htr_zero : LinearMap.trace K (PA K μ.cells) L = 0 :=
  (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
 let b : Basis (EP μ.cells) K (PA K μ.cells) := Finsupp.basisSingleOne.map (coeffLinearEquiv K).symm
 have htr_eq : LinearMap.trace K (PA K μ.cells) L = (Fintype.card (EP μ.cells) : K) := by
  rw [LinearMap.trace_eq_matrix_trace K b L, Matrix.trace]
  have hdiag : ∀ σ : EP μ.cells, (LinearMap.toMatrix b b L) σ σ = 1 := by
   intro σ; rw [LinearMap.toMatrix_apply]
   have hb1 : b σ = single σ (1 : K) := by
    apply coeff_injective; change (Finsupp.basisSingleOne σ) = (single σ (1 : K)).coeff
    rw [coeff_single, Finsupp.basisSingleOne]; rfl
   have hb2 : ∀ z : PA K μ.cells, b.repr z σ = z.coeff σ := fun z => by
    simp [b, Basis.map_repr, Finsupp.basisSingleOne_repr, coeffLinearEquiv]
   rw [hb1, hb2]; change (cElem K μ.cells * single σ (1 : K)).coeff σ = 1; rw [d7, d6]
  simp [Matrix.diag, hdiag]
 rw [htr_eq] at htr_zero; exact (cast_ne_zero.mpr (Fintype.card_ne_zero)) htr_zero
lemma d9 {K : Type*} [Field K] [CharZero K]
 {μ ν : YD} (hnot : ¬ Dominates μ ν) (e : ν.cells ≃ μ.cells)
 (w : PA K μ.cells) :
 bE K μ.cells * w * mDR K (c7 e).toMonoidHom (aE K ν.cells) = 0 := by
 induction w using induction_linear with
 | zero => simp
 | add w₁ w₂ h₁ h₂ => rw [mAd, aMl, h₁, h₂, add_zero]
 | single σ α =>
  have hex : ∃ x₁ x₂ : ν.cells, x₁ ≠ x₂ ∧ x₁.1.1 = x₂.1.1 ∧ (σ (e x₁)).1.2 = (σ (e x₂)).1.2 := by
   by_contra hall
   push Not at hall
   refine hnot (d2 (e.trans σ) ?_)
   intro x₁ x₂ hrow hcol
   by_contra hne'
   exact hall x₁ x₂ hne' hrow hcol
  obtain ⟨x₁, x₂, hne', hrow, hcol⟩ := hex
  have h0 := c8 (K := K) e σ hne' hrow hcol
  have hsingle : single σ α = α • single σ (1 : K) := by rw [smul_single, sEm, mO]
  rw [hsingle, mSC, sMA, h0, smul_zero]
lemma e3 {K : Type*} [Field K] [CharZero K]
 {μ ν : YD} (hne : μ ≠ ν) :
 (∀ (e : ν.cells ≃ μ.cells) (z : PA K μ.cells), cElem K μ.cells * z *
   mDR K (c7 e).toMonoidHom (cElem K ν.cells) = 0) ∨
 (∀ (e : μ.cells ≃ ν.cells) (z : PA K ν.cells), cElem K ν.cells * z *
   mDR K (c7 e).toMonoidHom (cElem K μ.cells) = 0) := by
 have hnot : ¬ (Dominates μ ν ∧ Dominates ν μ) := by
  rintro ⟨h1, h2⟩; apply hne; ext ⟨i, j⟩
  have hrow_eq : ∀ r, ν.rowLen r = μ.rowLen r := by
   intro r
   have ha := le_antisymm (h1 (r + 1)) (h2 (r + 1))
   have hb := le_antisymm (h1 r) (h2 r)
   rw [sum_range_succ, sum_range_succ, hb] at ha; omega
  exact (μ.mem_iff_lt_rowLen.trans (by rw [← hrow_eq i]; exact ν.mem_iff_lt_rowLen.symm))
 by_cases hdom : Dominates μ ν
 · right
   have hnot' : ¬ Dominates ν μ := fun h => hnot ⟨hdom, h⟩
   intro e z
   let φ := mDR K (c7 e).toMonoidHom
   calc cElem K ν.cells * z * φ (cElem K μ.cells)
     = bE K ν.cells * (aE K ν.cells * z * φ (bE K μ.cells)) * φ (aE K μ.cells) := by
         simp only [cElem, mM, mU]
    _ = 0 := d9 hnot' e _
 · left
   intro e z
   let φ := mDR K (c7 e).toMonoidHom
   calc cElem K μ.cells * z * φ (cElem K ν.cells)
     = bE K μ.cells * (aE K μ.cells * z * φ (bE K ν.cells)) * φ (aE K ν.cells) := by
         simp only [cElem, mM, mU]
    _ = 0 := d9 hdom e _
end P2
end FileP2
section FileP3
open MonoidAlgebra
namespace P3
open P1
def cSp (ν lam : YD) (hsub : lam ≤ ν) :
 (ν.cells \ lam.cells : Finset (ℕ × ℕ)) ⊕ (lam.cells : Finset (ℕ × ℕ)) ≃ ν.cells where
 toFun
  | Sum.inl x => ⟨x.1, (sD x.2).1⟩
  | Sum.inr y => ⟨y.1, hsub y.2⟩
 invFun z :=
  open Classical in
  if hz : z.1 ∈ lam.cells then Sum.inr ⟨z.1, hz⟩
  else Sum.inl ⟨z.1, sI ⟨z.2, hz⟩⟩
 left_inv s :=
  open Classical in
  match s with
  | Sum.inl x => dif_neg (sD x.2).2
  | Sum.inr y => dif_pos y.2
 right_inv z := by
  classical
  by_cases hz : z.1 ∈ lam.cells
  · simp [hz]
  · simp [hz]
def eL {ν lam : YD} (hsub : lam ≤ ν) :
 EP (ν.cells \ lam.cells : Finset (ℕ × ℕ)) →* EP ν.cells where
 toFun σ := (cSp ν lam hsub).permCongr (Perm.sumCongrHom _ _ (σ, 1))
 map_one' := by apply eqE; intro x; simp [pCA]
 map_mul' σ τ := by apply eqE; intro x; simp [pCA, Perm.mul_apply]
def eR {ν lam : YD} (hsub : lam ≤ ν) :
 EP lam.cells →* EP ν.cells where
 toFun τ := (cSp ν lam hsub).permCongr (Perm.sumCongrHom _ _ (1, τ))
 map_one' := by apply eqE; intro x; simp [pCA]
 map_mul' σ τ := by apply eqE; intro x; simp [pCA, Perm.mul_apply]
lemma e4 {ν lam : YD} (hsub : lam ≤ ν)
 (σ : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ)))
 (y : lam.cells) :
 eL hsub σ ⟨y.1, hsub y.2⟩ = ⟨y.1, hsub y.2⟩ := by
 change cSp ν lam hsub (sumCongr σ 1 ((cSp ν lam hsub).symm
  (cSp ν lam hsub (Sum.inr y)))) = cSp ν lam hsub (Sum.inr y)
 simp
lemma e5 {ν lam : YD} (hsub : lam ≤ ν)
 (σ : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ)))
 (x : (ν.cells \ lam.cells : Finset (ℕ × ℕ))) :
 eL hsub σ ⟨x.1, (sD x.2).1⟩ = ⟨(σ x).1, (sD (σ x).2).1⟩ := by
 change cSp ν lam hsub (sumCongr σ 1 ((cSp ν lam hsub).symm
  (cSp ν lam hsub (Sum.inl x)))) = cSp ν lam hsub (Sum.inl (σ x))
 simp
lemma e6 {ν lam : YD} (hsub : lam ≤ ν)
 (τ : EP lam.cells) (y : lam.cells) :
 eR hsub τ ⟨y.1, hsub y.2⟩ = ⟨(τ y).1, hsub (τ y).2⟩ := by
 change cSp ν lam hsub (sumCongr 1 τ ((cSp ν lam hsub).symm
  (cSp ν lam hsub (Sum.inr y)))) = cSp ν lam hsub (Sum.inr (τ y))
 simp
lemma e7 {ν lam : YD} (hsub : lam ≤ ν)
 (τ : EP lam.cells) (x : (ν.cells \ lam.cells : Finset (ℕ × ℕ))) :
 eR hsub τ ⟨x.1, (sD x.2).1⟩ = ⟨x.1, (sD x.2).1⟩ := by
 change cSp ν lam hsub (sumCongr 1 τ ((cSp ν lam hsub).symm
  (cSp ν lam hsub (Sum.inl x)))) = cSp ν lam hsub (Sum.inl x)
 simp
lemma e8 {ν lam : YD} (hsub : lam ≤ ν)
 (σ : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ))) (τ : EP lam.cells) :
 eL hsub σ * eR hsub τ = eR hsub τ * eL hsub σ := by
 apply eqE; intro z
 by_cases hz : z.1 ∈ lam.cells
 · change eL hsub σ (eR hsub τ ⟨z.1, hsub hz⟩) = eR hsub τ (eL hsub σ ⟨z.1, hsub hz⟩)
   rw [e6 hsub τ ⟨z.1, hz⟩, e4 hsub σ ⟨(τ ⟨z.1, hz⟩).1, (τ ⟨z.1, hz⟩).2⟩,
    e4 hsub σ ⟨z.1, hz⟩, e6 hsub τ ⟨z.1, hz⟩]
 · have hx : z.1 ∈ ν.cells \ lam.cells := sI ⟨z.2, hz⟩
   change eL hsub σ (eR hsub τ ⟨z.1, (sD hx).1⟩) = eR hsub τ (eL hsub σ ⟨z.1, (sD hx).1⟩)
   rw [e7 hsub τ ⟨z.1, hx⟩, e5 hsub σ ⟨z.1, hx⟩, e7 hsub τ ⟨(σ ⟨z.1, hx⟩).1, (σ ⟨z.1, hx⟩).2⟩]
lemma e9 {ν lam : YD} (hsub : lam ≤ ν)
 {σ₁ σ₂ : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ))}
 {τ₁ τ₂ : EP lam.cells}
 (h : eL hsub σ₁ * eR hsub τ₁ = eL hsub σ₂ * eR hsub τ₂) :
 σ₁ = σ₂ ∧ τ₁ = τ₂ := by
 constructor
 · apply eqE; intro x
   have hx := cA (fun π : EP ν.cells => (π ⟨x.1, (sD x.2).1⟩).1) h
   change (eL hsub σ₁ (eR hsub τ₁ ⟨x.1, (sD x.2).1⟩)).1 =
    (eL hsub σ₂ (eR hsub τ₂ ⟨x.1, (sD x.2).1⟩)).1 at hx
   rw [e7, e7, e5, e5] at hx; exact sE hx
 · apply eqE; intro y
   have hy := cA (fun π : EP ν.cells => (π ⟨y.1, hsub y.2⟩).1) h
   change (eL hsub σ₁ (eR hsub τ₁ ⟨y.1, hsub y.2⟩)).1 =
    (eL hsub σ₂ (eR hsub τ₂ ⟨y.1, hsub y.2⟩)).1 at hy
   rw [e6, e6, e4, e4] at hy; exact sE hy
lemma f3 {ν lam : YD} (hsub : lam ≤ ν)
 {σ τ : EP ν.cells} (hσ : σ ∈ RowPerm ν.cells) (hτ : τ ∈ ColPerm ν.cells)
 (hpres : ∀ y : ν.cells, y.1 ∈ lam.cells → (σ (τ y)).1 ∈ lam.cells) :
 (∀ y : ν.cells, y.1 ∈ lam.cells → (τ y).1 ∈ lam.cells) ∧
 (∀ y : ν.cells, y.1 ∈ lam.cells → (σ y).1 ∈ lam.cells) := by
 have hτ_iff : ∀ y : ν.cells, y.1 ∈ lam.cells → (τ y).1 ∈ lam.cells := by
  have hall : ∀ r : ℕ, ∀ z : ν.cells, z.1.1 = r → (τ⁻¹ z).1 ∈ lam.cells → z.1 ∈ lam.cells := by
   intro r
   induction r using Nat.strong_induction_on with
   | _ r ih =>
    have hprev : ∀ r' < r, ∀ z : ν.cells, z.1.1 = r' →
     ((τ⁻¹ z).1 ∈ lam.cells ↔ z.1 ∈ lam.cells) := by
     intro r' hr'
     have hsub' : (ν.cells.attach.filter (fun z => z.1.1 = r' ∧ (τ⁻¹ z).1 ∈ lam.cells)) ⊆
      (ν.cells.attach.filter (fun z => z.1.1 = r' ∧ z.1 ∈ lam.cells)) := by
      intro z hz
      have hz' := fM hz
      exact fR ⟨mAt _ _, hz'.2.1, ih r' hr' z hz'.2.1 hz'.2.2⟩
     have hcard_eq : (ν.cells.attach.filter (fun z => z.1.1 = r' ∧ (τ⁻¹ z).1 ∈ lam.cells)).card =
      (ν.cells.attach.filter (fun z => z.1.1 = r' ∧ z.1 ∈ lam.cells)).card := by
      have hbi_all : ∀ w : ν.cells, (σ w).1 ∈ lam.cells ↔ (τ⁻¹ w).1 ∈ lam.cells := by
       set S₁ := ν.cells.attach.filter (fun w => (τ⁻¹ w).1 ∈ lam.cells)
       set S₂ := ν.cells.attach.filter (fun w => (σ w).1 ∈ lam.cells)
       have hS12 : S₁ ⊆ S₂ := by
        intro w hw
        have hw' := (fM hw).2
        have := hpres (τ⁻¹ w) hw'
        have htw : τ (τ⁻¹ w) = w := τ.apply_symm_apply w
        rw [htw] at this; exact fR ⟨mAt _ _, this⟩
       have hc1 : S₁.card = lam.cells.card := by
        refine card_bij (fun w _ => (τ⁻¹ w).1) ?_ ?_ ?_
        · intro w hw; exact (fM hw).2
        · intro _ _ _ _ h; exact τ⁻¹.injective (sE h)
        · intro y hy; exact ⟨τ ⟨y, hsub hy⟩, fR ⟨mAt _ _, by simp [hy]⟩, by simp⟩
       have hc2 : S₂.card = lam.cells.card := by
        refine card_bij (fun w _ => (σ w).1) ?_ ?_ ?_
        · intro w hw; exact (fM hw).2
        · intro _ _ _ _ h; exact σ.injective (sE h)
        · intro y hy; exact ⟨σ⁻¹ ⟨y, hsub hy⟩, fR ⟨mAt _ _, by simp [hy]⟩, by simp⟩
       have hSeq : S₁ = S₂ := eq_of_subset_of_card_le hS12 (by omega)
       intro w
       have := Finset.ext_iff.mp hSeq w
       simpa [S₁, S₂] using this.symm
      refine card_bij (fun z _ => σ z) ?_ ?_ ?_
      · intro z hz
        have hz' := (fM hz).2
        exact fR
         ⟨mAt _ _, (hσ z).trans hz'.1, (hbi_all z).mpr hz'.2⟩
      · intro _ _ _ _ h; exact σ.injective h
      · intro z hz
        have hz' := (fM hz).2
        refine ⟨σ⁻¹ z, fR ⟨mAt _ _, ?_, ?_⟩, σ.apply_symm_apply z⟩
        · exact ((hσ (σ⁻¹ z)).symm.trans (cA (fun u : ν.cells => u.1.1) (σ.apply_symm_apply
         z))).trans hz'.1
        · exact (hbi_all (σ⁻¹ z)).mp (by simpa [σ.apply_symm_apply] using hz'.2)
     have hEq := eq_of_subset_of_card_le hsub' (by omega)
     intro z hz
     have := Finset.ext_iff.mp hEq z
     simpa [hz] using this
    intro z hzr hτz
    set c := z.1.2
    suffices hc : r < lam.colLen c by
     exact lam.mem_iff_lt_colLen.mpr (by rw [hzr]; exact hc)
    by_contra hge
    have hcol_le : lam.colLen c ≤ r := le_of_not_lt hge
    have hmem_inj : ∀ i ∈ insert r (range (lam.colLen c)),
     ∃ hν : (i, c) ∈ ν.cells, (τ⁻¹ ⟨(i, c), hν⟩).1 ∈ lam.cells := by
     intro i hi
     rcases mem_insert.mp hi with hi_eq | hlt
     · subst hi_eq
       have hz_eq : (i, c) = z.1 := Prod.ext hzr.symm rfl
       refine ⟨hz_eq ▸ z.2, ?_⟩
       have hsub_eq : (⟨(i, c), hz_eq ▸ z.2⟩ : ν.cells) = z := sE hz_eq
       rw [hsub_eq]; exact hτz
     · have hi_lt : i < lam.colLen c := mRg.mp hlt
       have hmem_lam : (i, c) ∈ lam.cells := lam.mem_iff_lt_colLen.mpr hi_lt
       refine ⟨hsub hmem_lam, (hprev i (lLL hi_lt hcol_le)
        ⟨(i, c), hsub hmem_lam⟩ rfl).mpr hmem_lam⟩
    have hcard_le : (insert r (range (lam.colLen c))).card ≤ (range (lam.colLen c)).card := by
     refine card_le_card_of_injOn (fun i =>
      if hi : (i, c) ∈ ν.cells then (τ⁻¹ ⟨(i, c), hi⟩).1.1 else 0) ?_ ?_
     · intro i hi
       obtain ⟨hν, hτi⟩ := hmem_inj i hi
       simp only [dif_pos hν]
       have hcol_eq : (τ⁻¹ ⟨(i, c), hν⟩).1.2 = c := ((ColPerm ν.cells).inv_mem hτ) ⟨(i, c), hν⟩
       have hmem' : ((τ⁻¹ ⟨(i, c), hν⟩).1.1, c) ∈ lam.cells := by
        have hp : ((τ⁻¹ ⟨(i, c), hν⟩).1.1, c) = (τ⁻¹ ⟨(i, c), hν⟩).1 := Prod.ext rfl hcol_eq.symm
        exact hp.symm ▸ hτi
       exact mRg.mpr (lam.mem_iff_lt_colLen.mp hmem')
     · intro i₁ hi₁ i₂ hi₂ he
       obtain ⟨hν₁, _⟩ := hmem_inj i₁ hi₁
       obtain ⟨hν₂, _⟩ := hmem_inj i₂ hi₂
       simp only [dif_pos hν₁, dif_pos hν₂] at he
       have hc₁ : (τ⁻¹ ⟨(i₁, c), hν₁⟩).1.2 = c := ((ColPerm ν.cells).inv_mem hτ) ⟨(i₁, c), hν₁⟩
       have hc₂ : (τ⁻¹ ⟨(i₂, c), hν₂⟩).1.2 = c := ((ColPerm ν.cells).inv_mem hτ) ⟨(i₂, c), hν₂⟩
       have heq := τ⁻¹.injective (sE (Prod.ext he (hc₁.trans hc₂.symm)))
       exact (Prod.mk.inj (cA Subtype.val heq)).1
    rw [card_insert_of_notMem (by simp; omega), card_range] at hcard_le; omega
  intro y hy
  have h := hall (τ y).1.1 (τ y) rfl (by simpa using hy)
  exact h
 exact ⟨hτ_iff, by
  intro y hy
  have h1 : ∀ w : ν.cells, w.1 ∈ lam.cells → (τ w).1 ∈ lam.cells := hτ_iff
  have hcard : (lam.cells.attach.image (fun u => τ ⟨u.1, hsub u.2⟩)) =
   lam.cells.attach.image (fun u => (⟨u.1, hsub u.2⟩ : ν.cells)) := by
   refine eq_of_subset_of_card_le ?_ ?_
   · intro w hw
     simp only [mem_image, mAt, true_and] at hw ⊢
     obtain ⟨u, rfl⟩ := hw
     exact ⟨⟨(τ ⟨u.1, hsub u.2⟩).1, h1 ⟨u.1, hsub u.2⟩ u.2⟩, rfl⟩
   · have hci1 : (lam.cells.attach.image (fun u => τ ⟨u.1, hsub u.2⟩)).card =
    lam.cells.attach.card :=
      card_image_of_injective _ (fun _ _ h => sE (cA (fun x : ν.cells => x.1) (τ.injective h)))
     have hci2 : (lam.cells.attach.image (fun u => (⟨u.1, hsub u.2⟩ : ν.cells))).card =
      lam.cells.attach.card :=
      card_image_of_injective _ (fun _ _ h => sE (cA (fun x : ν.cells => x.1) h))
     omega
  have hmem : y ∈ lam.cells.attach.image (fun u => (⟨u.1, hsub u.2⟩ : ν.cells)) := by
   simp only [mem_image, mAt, true_and]; exact ⟨⟨y.1, hy⟩, rfl⟩
  rw [← hcard] at hmem; simp only [mem_image, mAt, true_and] at hmem
  obtain ⟨u, hu⟩ := hmem
  rw [← hu]
  exact hpres ⟨u.1, hsub u.2⟩ u.2⟩
end P3
end FileP3
section FileP4
open MonoidAlgebra
namespace P4
open P1
structure SkewSYT (S : Finset (ℕ × ℕ)) where
 toFun : S → Fin S.card
 bijective : fB toFun
 row_strict : ∀ a b : S, a.1.1 = b.1.1 → a.1.2 < b.1.2 → toFun a < toFun b
 col_strict : ∀ a b : S, a.1.2 = b.1.2 → a.1.1 < b.1.1 → toFun a < toFun b
lemma SkewSYT.ext {S : Finset (ℕ × ℕ)} {T₁ T₂ : SkewSYT S}
 (h : ∀ x : S, T₁.toFun x = T₂.toFun x) : T₁ = T₂ := by
 cases T₁; cases T₂; simp only [SkewSYT.mk.injEq]; exact funext h
def SkewSYT.toEquiv {S : Finset (ℕ × ℕ)} (T : SkewSYT S) : S ≃ Fin S.card :=
 Equiv.ofBijective T.toFun T.bijective
instance {S : Finset (ℕ × ℕ)} : Fintype (SkewSYT S) :=
 Fintype.ofInjective (fun T : SkewSYT S => T.toFun) (fun _ _ h => SkewSYT.ext (cG h))
def f4 {S : Finset (ℕ × ℕ)} (T : SkewSYT S) (r : ℕ) : ℕ :=
 ∑ x ∈ S.attach.filter (fun x => x.1.1 = r), (T.toFun x).val
def f5 {S : Finset (ℕ × ℕ)} (R : ℕ) (T₁ T₂ : SkewSYT S) : Prop :=
 ∃ r < R, (∀ r' < r, f4 T₁ r' = f4 T₂ r') ∧ f4 T₁ r < f4 T₂ r
lemma f6 {S : Finset (ℕ × ℕ)} {R : ℕ} (hR : ∀ x : S, x.1.1 < R)
 {T T' : SkewSYT S} {σ τ : EP S}
 (hσ : σ ∈ RowPerm S) (hτ : τ ∈ ColPerm S)
 (heq : ∀ x : S, T'.toFun (σ x) = T.toFun (τ x)) :
 (σ = 1 ∧ τ = 1 ∧ T' = T) ∨ f5 R T T' := by
 by_cases hτ1 : τ = 1
 · left
   subst hτ1
   have hT' : ∀ x : S, T'.toFun (σ x) = T.toFun x := fun x => by simpa using heq x
   have hσ1 : σ = 1 := by
    by_contra hne
    have hex : ∃ x : S, σ x ≠ x := by by_contra hall; push Not at hall; exact hne (eqE hall)
    obtain ⟨x₀, hx₀⟩ := hex
    set r := x₀.1.1
    set moved := S.attach.filter (fun x => x.1.1 = r ∧ σ x ≠ x)
    have hm_ne : moved.Nonempty := ⟨x₀, fR ⟨mAt _ _, rfl, hx₀⟩⟩
    obtain ⟨x, hx_mem, hx_min⟩ := moved.exists_min_image (fun y => y.1.2) hm_ne
    have hxr : x.1.1 = r := (fM hx_mem).2.1
    have hxm : σ x ≠ x := (fM hx_mem).2.2
    have hlt_x : x.1.2 < (σ x).1.2 := by
     have hcol_ne : (σ x).1.2 ≠ x.1.2 := fun hc =>
      hxm (sE (Prod.ext (hσ x) hc))
     by_contra hge
     have hlt' : (σ x).1.2 < x.1.2 := lLE (le_of_not_lt hge) hcol_ne
     have hσ_fix : σ (σ x) = σ x := by
      by_contra hm2
      have hmem2 : σ x ∈ moved := fR ⟨mAt _ _, (hσ x).trans hxr, hm2⟩
      exact not_le_of_gt hlt' (hx_min (σ x) hmem2)
     exact hxm (σ.injective hσ_fix)
    have hinv_ne : σ⁻¹ x ≠ x := fun h => hxm (by
     have := cA σ h; simpa [σ.apply_symm_apply] using this.symm)
    have hlt_inv : x.1.2 < (σ⁻¹ x).1.2 := by
     have hmem_i : σ⁻¹ x ∈ moved := fR
      ⟨mAt _ _, (((RowPerm S).inv_mem hσ) x).trans hxr,
       fun h => hinv_ne (h.symm.trans (σ.apply_symm_apply x))⟩
     have hle := hx_min (σ⁻¹ x) hmem_i
     have hne_c : (σ⁻¹ x).1.2 ≠ x.1.2 := fun hc =>
      hinv_ne (sE (Prod.ext (((RowPerm S).inv_mem hσ) x) hc))
     exact lLE hle hne_c.symm
    have h1 : T'.toFun x < T'.toFun (σ x) := T'.row_strict x (σ x) (hσ x).symm hlt_x
    have h2 : T.toFun x < T.toFun (σ⁻¹ x) := T.row_strict x (σ⁻¹ x) (((RowPerm S).inv_mem hσ)
     x).symm hlt_inv
    have h3 : T'.toFun x = T.toFun (σ⁻¹ x) := by
     have := hT' (σ⁻¹ x); simpa [σ.apply_symm_apply] using this
    have h4 : T'.toFun (σ x) = T.toFun x := hT' x
    rw [h3, h4] at h1; exact lt_asymm h1 h2
   refine ⟨hσ1, rfl, ?_⟩
   subst hσ1; exact SkewSYT.ext fun x => by simpa using hT' x
 · right
   have hex : ∃ x : S, τ x ≠ x := by by_contra hall; push Not at hall; exact hτ1 (eqE hall)
   set moved := S.attach.filter (fun x => τ x ≠ x)
   have hm_ne : moved.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hex
    exact ⟨x₀, fR ⟨mAt _ _, hx₀⟩⟩
   obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := moved.exists_min_image (fun y => y.1.1) hm_ne
   set r₀ := x₀.1.1
   have hfix_lt : ∀ x : S, x.1.1 < r₀ → τ x = x := by
    intro x hx
    by_contra hm
    have := hx₀_min x (fR ⟨mAt _ _, hm⟩)
    exact not_le_of_gt hx this
   have hrow_eq_sum : ∀ r < r₀, f4 T r = f4 T' r := by
    intro r hr; unfold f4
    symm
    refine sum_bij (fun x _ => σ⁻¹ x) ?_ ?_ ?_ ?_
    · intro x hx
      have hxr := (fM hx).2
      exact fR ⟨mAt _ _, (((RowPerm S).inv_mem hσ) x).trans hxr⟩
    · intro _ _ _ _ h; exact σ⁻¹.injective h
    · intro y hy
      have hyr := (fM hy).2
      exact ⟨σ y, fR ⟨mAt _ _, (hσ y).trans hyr⟩, by simp⟩
    · intro x hx
      have hxr := (fM hx).2
      have h1 := heq (σ⁻¹ x)
      have hss : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      rw [hss] at h1
      have hτfix : τ (σ⁻¹ x) = σ⁻¹ x :=
       hfix_lt (σ⁻¹ x) (by rw [((RowPerm S).inv_mem hσ) x, hxr]; exact hr)
      rw [hτfix] at h1; exact cA Fin.val h1
   refine ⟨r₀, hR x₀, hrow_eq_sum, ?_⟩
   have hrow_T' : f4 T' r₀ = ∑ x ∈ S.attach.filter (fun x => x.1.1 = r₀), (T.toFun (τ x)).val := by
    unfold f4
    symm
    refine sum_bij (fun x _ => σ x) ?_ ?_ ?_ ?_
    · intro x hx; exact fR ⟨mAt _ _, (hσ x).trans (fM hx).2⟩
    · intro _ _ _ _ h; exact σ.injective h
    · intro y hy
      exact ⟨σ⁻¹ y, fR
       ⟨mAt _ _, (((RowPerm S).inv_mem hσ) y).trans (fM hy).2⟩,
       σ.apply_symm_apply y⟩
    · intro x _; exact cA Fin.val (heq x).symm
   rw [hrow_T']; unfold f4
   refine sum_lt_sum ?_ ?_
   · intro x hx
     have hxr := (fM hx).2
     have hge : x.1.1 ≤ (τ x).1.1 := by
      by_contra hlt
      have hlt' : (τ x).1.1 < r₀ := by rw [← hxr]; exact Nat.lt_of_not_ge hlt
      have := hfix_lt (τ x) hlt'
      have heq_x : τ x = x := τ.injective this
      rw [heq_x] at hlt'; omega
     rcases lt_or_eq_of_le hge with hlt | he
     · exact le_of_lt (T.col_strict x (τ x) (hτ x).symm hlt)
     · have : τ x = x := sE (Prod.ext he.symm (hτ x))
       rw [this]
   · refine ⟨x₀, fR ⟨mAt _ _, rfl⟩, ?_⟩
     have hxm : τ x₀ ≠ x₀ := (fM hx₀_mem).2
     have hge : x₀.1.1 ≤ (τ x₀).1.1 := by
      by_contra hlt
      have := hfix_lt (τ x₀) (Nat.lt_of_not_ge hlt)
      exact hxm (τ.injective this)
     have hne_r : (τ x₀).1.1 ≠ x₀.1.1 := fun he =>
      hxm (sE (Prod.ext he (hτ x₀)))
     exact T.col_strict x₀ (τ x₀) (hτ x₀).symm (lLE hge hne_r.symm)
lemma f7 {S : Finset (ℕ × ℕ)} (R : ℕ) (T : SkewSYT S) : ¬ f5 R T T := by
 rintro ⟨r, _, _, hlt⟩; exact lt_irrefl _ hlt
lemma rowSumLt_trans {S : Finset (ℕ × ℕ)} {R : ℕ} {T₁ T₂ T₃ : SkewSYT S}
 (h₁ : f5 R T₁ T₂) (h₂ : f5 R T₂ T₃) : f5 R T₁ T₃ := by
 obtain ⟨r₁, hr₁, he₁, hl₁⟩ := h₁
 obtain ⟨r₂, hr₂, he₂, hl₂⟩ := h₂
 rcases lt_trichotomy r₁ r₂ with h | rfl | h
 · exact ⟨r₁, hr₁, fun r' hr' => (he₁ r' hr').trans (he₂ r' (lt_trans hr' h)), by rwa [← he₂ r₁ h]⟩
 · exact ⟨r₁, hr₁, fun r' hr' => (he₁ r' hr').trans (he₂ r' hr'), lt_trans hl₁ hl₂⟩
 · exact ⟨r₂, hr₂, fun r' hr' => (he₁ r' (lt_trans hr' h)).trans (he₂ r' hr'), by rwa [he₁ r₂ h]⟩
theorem f8 (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ))
 (T₀ : S ≃ Fin S.card) :
 LinearIndependent K (fun T : SkewSYT S =>
  aE K S * bE K S * single (T₀.trans T.toEquiv.symm) (1 : K)) := by
 classical
 set R : ℕ := (S.sup Prod.fst) + 1
 have hR : ∀ x : S, x.1.1 < R := fun x =>
  Nat.lt_succ_of_le (le_sup (f := Prod.fst) x.2)
 rw [Fintype.linearIndependent_iff]; intro α hsum
 by_contra hne
 push Not at hne
 set supp := univ.filter (fun T : SkewSYT S => α T ≠ 0)
 have hsupp_ne : supp.Nonempty := by
  obtain ⟨T, hT⟩ := hne
  exact ⟨T, fR ⟨mUn _, hT⟩⟩
 have hmin : ∃ T' ∈ supp, ∀ T ∈ supp, ¬ f5 R T T' := by
  let score : SkewSYT S → List ℕ := fun T => (List.range R).map (f4 T)
  obtain ⟨T', hT', hle⟩ := supp.exists_min_image score hsupp_ne
  refine ⟨T', hT', fun T hT hlt => ?_⟩
  obtain ⟨r, hr, he, hl⟩ := hlt
  have hlex : ∀ (l : List ℕ) (f g : ℕ → ℕ), (∃ a ∈ l, (∀ b ∈ l, b < a → f b = g b) ∧ f a < g a) →
   l.Pairwise (· < ·) → l.map f < l.map g := by
   intro l f g
   induction l with
   | nil => rintro ⟨_, h, _⟩; exact absurd h (by simp)
   | cons hd tl ih =>
    rintro ⟨a, ha, hprev, hlt'⟩ hsorted; rw [lPC] at hsorted
    by_cases h : a = hd
    · subst h; exact List.Lex.rel hlt'
    · have hlt_ha : hd < a := hsorted.1 a ((List.mem_cons.mp ha).resolve_left h)
      have hhd : f hd = g hd := hprev hd (mS ..) hlt_ha
      rw [List.map_cons, List.map_cons, hhd]
      exact List.Lex.cons (ih ⟨a, (List.mem_cons.mp ha).resolve_left h,
       fun b hb hba => hprev b (mC hd hb) hba, hlt'⟩ hsorted.2)
  have hscore_lt : score T < score T' := hlex (List.range R) (f4 T) (f4 T')
    ⟨r, List.mem_range.mpr hr, fun b _ hbr => he b hbr, hl⟩ List.pairwise_lt_range
  exact not_le_of_gt hscore_lt (hle T hT)
 obtain ⟨T', hT'_mem, hT'_min⟩ := hmin
 have h0 := cA (fun z : PA K S => z.coeff (T₀.trans T'.toEquiv.symm)) hsum
 simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply, sEm,
  coeff_zero, Finsupp.zero_apply] at h0
 have hterm : ∀ T : SkewSYT S,
  α T * (aE K S * bE K S * single (T₀.trans T.toEquiv.symm) (1 : K)).coeff
   (T₀.trans T'.toEquiv.symm) = if T = T' then α T' else 0 := by
  intro T
  by_cases hT : α T = 0
  · by_cases hEq : T = T'
    · subst hEq; exact absurd hT (fM hT'_mem).2
    · simp [hT, hEq]
  · have hT_mem : T ∈ supp := fR ⟨mUn _, hT⟩
    have hsum_rw : (aE K S * bE K S * single (T₀.trans T.toEquiv.symm) (1 : K)).coeff
     (T₀.trans T'.toEquiv.symm) =
     ∑ σ ∈ rF S, ∑ τ ∈ cF S, (if σ * τ * (T₀.trans T.toEquiv.symm) = T₀.trans T'.toEquiv.symm
       then ((psg τ : ℤ) : K) else 0) := by
     simp only [aE, bE, sum_mul, mSm, sMs, oM, mO,
      coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
     exact sum_comm
    rw [hsum_rw]
    by_cases hEq : T = T'
    · subst hEq
      simp only [↓reduceIte]
      have h1 : ∑ σ ∈ rF S, ∑ τ ∈ cF S,
       (if σ * τ * (T₀.trans T.toEquiv.symm) = T₀.trans T.toEquiv.symm
        then ((psg τ : ℤ) : K) else 0) = 1 := by
       rw [sSu 1]
       · rw [sSu 1]
         · simp
         · intro τ hτ hτne
           refine iN fun he => hτne ?_
           have htri := f6 hR (RowPerm S).one_mem
            ((ColPerm S).inv_mem (mCF.mp hτ))
            (T := T) (T' := T) (σ := 1) (τ := τ⁻¹) ?_
           · rcases htri with ⟨_, hi, _⟩ | hlt
             · exact inv_eq_one.mp hi
             · exact absurd hlt (f7 R T)
           · intro x
             have hx := cA (fun π : EP S =>
              T.toEquiv (π (T₀.symm (T.toEquiv (τ⁻¹ x))))) he
             have hx' : T.toEquiv x = T.toEquiv (τ⁻¹ x) := by simpa [Perm.mul_apply] using hx
             exact hx'
         · intro h; exact absurd (mCF.mpr (ColPerm S).one_mem) h
       · intro σ hσ hσne
         refine sEz fun τ hτ => iN fun he => hσne ?_
         have htri := f6 hR (mRF.mp hσ)
          ((ColPerm S).inv_mem (mCF.mp hτ)) (T := T) (T' := T) ?_
         · rcases htri with ⟨hσ1, _, _⟩ | hlt
           · exact hσ1
           · exact absurd hlt (f7 R T)
         · intro x
           have hx := cA (fun π : EP S =>
            T.toEquiv (π (T₀.symm (T.toEquiv (τ⁻¹ x))))) he
           have hx' : T.toEquiv (σ x) = T.toEquiv (τ⁻¹ x) := by simpa [Perm.mul_apply] using hx
           exact hx'
       · intro h; exact absurd (mRF.mpr (RowPerm S).one_mem) h
      rw [h1, mO]
    · simp only [iN hEq]
      have hzero : ∑ σ ∈ rF S, ∑ τ ∈ cF S,
       (if σ * τ * (T₀.trans T.toEquiv.symm) = T₀.trans T'.toEquiv.symm
        then ((psg τ : ℤ) : K) else 0) = 0 := by
       refine sEz fun σ hσ => sEz fun τ hτ => iN fun he => ?_
       have htri := f6 hR (mRF.mp hσ)
        ((ColPerm S).inv_mem (mCF.mp hτ)) (T := T) (T' := T') ?_
       · rcases htri with ⟨_, _, hTT'⟩ | hlt
         · exact hEq hTT'.symm
         · exact hT'_min T hT_mem hlt
       · intro x
         have hx := cA (fun π : EP S =>
          T'.toEquiv (π (T₀.symm (T.toEquiv (τ⁻¹ x))))) he
         have hx' : T'.toEquiv (σ x) = T.toEquiv (τ⁻¹ x) := by simpa [Perm.mul_apply] using hx
         exact hx'
      rw [hzero, mZe]
 simp_rw [hterm] at h0
 simp at h0
 exact (fM hT'_mem).2 h0
end P4
end FileP4
section FileP5
namespace P5
open List
def bR (x : ℕ) : List ℕ → List ℕ × Option ℕ
 | [] => ([x], none)
 | y :: ys =>
  if x < y then (x :: ys, some y)
  else
   let (ys', out) := bR x ys
   (y :: ys', out)
def unbumpRow (y : ℕ) : List ℕ → List ℕ × ℕ
 | [] => ([], y)
 | [a] => ([y], a)
 | a :: b :: rest =>
  if b < y then
   let (r', out) := unbumpRow y (b :: rest)
   (a :: r', out)
  else (y :: b :: rest, a)
def iT (x : ℕ) : List (List ℕ) → List (List ℕ) × ℕ
 | [] => ([[x]], 0)
 | r :: rs =>
  match bR x r with
  | (r', none) => (r' :: rs, 0)
  | (r', some y) =>
   let (rs', k) := iT y rs
   (r' :: rs', k + 1)
def removeTab : ℕ → List (List ℕ) → List (List ℕ) × ℕ
 | 0, [] => ([], 0)
 | 0, r :: rs =>
  match r.dropLast, r.getLast? with
  | [], some y => (rs, y)
  | r', some y => (r' :: rs, y)
  | _, none => (rs, 0)
 | _ + 1, [] => ([], 0)
 | k + 1, r :: rs =>
  let (rs', y) := removeTab k rs
  let (r', x) := unbumpRow y r
  (r' :: rs', x)
lemma f9 {x y : ℕ} {r r' : List ℕ}
 (hr : r.Pairwise (· < ·)) (hxn : x ∉ r) (h : bR x r = (r', some y)) :
 r'.length = r.length ∧
 ∃ j, ∃ hj : j < r.length, r[j] = y ∧ (∀ (hjr' : j < r'.length), r'[j] = x) ∧
  (∀ i (hi : i < r.length) (hir' : i < r'.length), i ≠ j → r'[i] = r[i]) ∧
  (∀ i (hi : i < j), r[i]'(lt_trans hi hj) < x) ∧
  x < y := by
 induction r generalizing r' with
 | nil => simp [bR] at h
 | cons a as ih =>
  have hcons := lPC.mp hr
  unfold bR at h
  by_cases hxa : x < a
  · simp only [iP hxa, Prod.mk.injEq, oSI] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, 0, by simp, rfl, fun _ => rfl, ?_, ?_, hxa⟩
    · intro i hi hir' hne
      cases i with
      | zero => exact absurd rfl hne
      | succ i' => rfl
    · intro i hi; omega
  · simp only [iN hxa] at h
    cases hb : bR x as with
    | mk as' o =>
     rw [hb] at h; simp only [Prod.mk.injEq] at h
     obtain ⟨rfl, rfl⟩ := h
     obtain ⟨hlen, j, hj, hrj, hr'j, hother, hlt, hxy⟩ := ih hcons.2 (fun hm => hxn (mC a hm)) hb
     refine ⟨by simp [hlen], j + 1, by simp [hj], hrj, fun hjr' => hr'j (by simpa using hjr'), ?_,
      ?_, hxy⟩
     · intro i hi hir' hne
       cases i with
       | zero => rfl
       | succ i' => exact hother i' (by simpa using hi) (by simpa using hir') (by omega)
     · intro i hi
       cases i with
       | zero =>
        have hax_le : a ≤ x := le_of_not_lt hxa
        have hne_ax : a ≠ x := fun he => hxn (he ▸ mS ..)
        exact lLE hax_le hne_ax
       | succ i' => exact hlt i' (by omega)
lemma g3 {y : ℕ} {r : List ℕ}
 (hr : r.Pairwise (· < ·)) (hne : r ≠ []) (h0 : r[0]'(lP hne) < y) :
 (unbumpRow y r).1.length = r.length ∧
 ∃ j, ∃ hj : j < r.length, r[j] = (unbumpRow y r).2 ∧
  (∀ (hjr' : j < (unbumpRow y r).1.length), (unbumpRow y r).1[j] = y) ∧
  (∀ i (hi : i < r.length) (hir' : i < (unbumpRow y r).1.length),
   i ≠ j → (unbumpRow y r).1[i] = r[i]) ∧
  (∀ i (hi : i < r.length), j < i → y ≤ r[i]) ∧
  (unbumpRow y r).2 < y := by
 induction r with
 | nil => exact absurd rfl hne
 | cons a as ih =>
  cases as with
  | nil =>
   refine ⟨rfl, 0, by simp, rfl, fun _ => rfl, ?_, ?_, h0⟩
   · intro i hi hir' hne'; cases i with
     | zero => exact absurd rfl hne'
     | succ i' => simp at hi
   · intro i hi hgt; simp at hi; omega
  | cons b rest =>
   have hcons := lPC.mp hr
   unfold unbumpRow
   by_cases hby : b < y
   · simp only [iP hby]
     obtain ⟨hlen, j, hj, hrj, hr'j, hother, hge, hlt⟩ := ih hcons.2 (cons_ne_nil b rest) hby
     refine ⟨by simp [hlen], j + 1, Nat.succ_lt_succ hj, hrj,
      fun hjr' => hr'j (by simpa using hjr'), ?_, ?_, hlt⟩
     · intro i hi hir' hne'
       cases i with
       | zero => rfl
       | succ i' => exact hother i' (by simpa using hi) (by simpa using hir') (by omega)
     · intro i hi hgt
       cases i with
       | zero => omega
       | succ i' => exact hge i' (by simpa using hi) (by omega)
   · simp only [iN hby]
     refine ⟨rfl, 0, by simp, rfl, fun _ => rfl, ?_, ?_, h0⟩
     · intro i hi hir' hne'; cases i with
       | zero => exact absurd rfl hne'
       | succ i' => rfl
     · intro i hi hgt
       cases i with
       | zero => omega
       | succ i' =>
        cases i' with
        | zero => exact le_of_not_lt hby
        | succ i'' =>
         have hbr := lPC.mp hcons.2
         have hlt' : b < (b :: rest)[i'' + 1]'(by simpa using hi) := hbr.1 _ (gEM _)
         exact le_trans (le_of_not_lt hby) (le_of_lt hlt')
lemma g4 {y : ℕ} {r r' : List ℕ} {x : ℕ}
 (hr : r.Pairwise (· < ·)) (hne : r ≠ [])
 (h0 : r[0]'(lP hne) < y) (hy : y ∉ r)
 (h : unbumpRow y r = (r', x)) :
 bR x r' = (r, some y) := by
 induction r generalizing r' x with
 | nil => exact absurd rfl hne
 | cons a as ih =>
  cases as with
  | nil =>
   simp only [unbumpRow, Prod.mk.injEq] at h
   obtain ⟨rfl, rfl⟩ := h
   have hay : a < y := h0
   simp [bR, hay]
  | cons b rest =>
   have hcons := lPC.mp hr
   have hyas : y ∉ b :: rest := fun hm => hy (mC a hm)
   unfold unbumpRow at h
   by_cases hby : b < y
   · simp only [iP hby] at h
     cases hu : unbumpRow y (b :: rest) with
     | mk r'' out =>
      rw [hu] at h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih' := ih hcons.2 (cons_ne_nil b rest) hby hyas hu
      have hax : a < out := by
       obtain ⟨_, j, hj, hrj, _, _, _, _⟩ := g3 hcons.2 (cons_ne_nil b rest) hby
       rw [hu] at hrj
       have hmem : out ∈ b :: rest := by
        have hval : (b :: rest)[j] = out := hrj
        rw [← hval]; exact gEM hj
       exact hcons.1 out hmem
      unfold bR; rw [iN (not_lt.mpr (le_of_lt hax)), ih']
   · simp only [iN hby, Prod.mk.injEq] at h
     obtain ⟨rfl, rfl⟩ := h
     have hay : a < y := h0
     unfold bR; rw [iP hay]
lemma g5 {y : ℕ} {r r' : List ℕ} {x : ℕ}
 (hr : r.Pairwise (· < ·)) (hne : r ≠ [])
 (h0 : r[0]'(lP hne) < y) (hy : y ∉ r)
 (h : unbumpRow y r = (r', x)) :
 r'.Pairwise (· < ·) := by
 induction r generalizing r' x with
 | nil => exact absurd rfl hne
 | cons a as ih =>
  cases as with
  | nil =>
   simp only [unbumpRow, Prod.mk.injEq] at h
   obtain ⟨rfl, rfl⟩ := h
   simp
  | cons b rest =>
   have hcons := lPC.mp hr
   have hyas : y ∉ b :: rest := fun hm => hy (mC a hm)
   have hyb : y ≠ b := fun he => hyas (he ▸ mS ..)
   unfold unbumpRow at h
   by_cases hby : b < y
   · simp only [iP hby] at h
     cases hu : unbumpRow y (b :: rest) with
     | mk r'' out =>
      rw [hu] at h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hpw := ih hcons.2 (cons_ne_nil b rest) hby hyas hu
      rw [lPC]
      refine ⟨fun z hz => ?_, hpw⟩
      obtain ⟨hlen, j, hj, _, hr'j, hother, _, _⟩ := g3 hcons.2 (cons_ne_nil b rest) hby
      rw [hu] at hlen hr'j hother
      obtain ⟨i, hi, rfl⟩ := mIG.mp hz
      by_cases hij : i = j
      · subst hij; rw [hr'j (by omega)]; exact h0
      · have hir : i < (b :: rest).length := by
         have hlen' : r''.length = (b :: rest).length := hlen
         omega
        rw [hother i hir hi hij]; exact hcons.1 _ (gEM _)
   · simp only [iN hby, Prod.mk.injEq] at h
     obtain ⟨rfl, rfl⟩ := h
     have hlt_yb : y < b := lLE (le_of_not_lt hby) hyb
     have hbr := lPC.mp hcons.2
     rw [lPC]
     refine ⟨fun z hz => ?_, hcons.2⟩
     rcases mem_cons.mp hz with rfl | hr'
     · exact hlt_yb
     · exact lt_trans hlt_yb (hbr.1 z hr')
lemma g6 {x : ℕ} {r : List ℕ} (hr : r.Pairwise (· < ·)) (hxn : x ∉ r) :
 (bR x r).1.Pairwise (· < ·) := by
 induction r with
 | nil => simp [bR]
 | cons a as ih =>
  have hcons := lPC.mp hr
  have hxa : x ≠ a := fun h => hxn (h ▸ mS ..)
  have hxas : x ∉ as := fun h => hxn (mC a h)
  unfold bR
  by_cases hlt : x < a
  · simp only [iP hlt]; exact lPC.mpr ⟨fun b hb => lt_trans hlt (hcons.1 b hb), hcons.2⟩
  · simp only [iN hlt]
    have hax : a < x := lLE (le_of_not_lt hlt) hxa.symm
    have hmem : ∀ z ∈ (bR x as).1, z = x ∨ z ∈ as := by
     clear hlt hax ih hxn hxas hxa hr hcons
     induction as generalizing x with
     | nil => simp [bR]
     | cons b bs ihb =>
      intro z hz; unfold bR at hz
      by_cases hxb : x < b
      · simp only [iP hxb] at hz
        rcases mem_cons.mp hz with rfl | h
        · exact inl rfl
        · exact inr (mC b h)
      · simp only [iN hxb] at hz
        cases hb : bR x bs with
        | mk bs' out =>
         rw [hb] at hz
         rcases mem_cons.mp hz with rfl | h
         · exact inr (mS ..)
         · rcases ihb z (by rw [hb]; exact h) with rfl | hbs
           · exact inl rfl
           · exact inr (mC b hbs)
    cases hb : bR x as with
    | mk as' out =>
     have hpw := ih hcons.2 hxas
     rw [hb] at hpw
     exact lPC.mpr ⟨fun z hz => by
      rcases hmem z (by rw [hb]; exact hz) with rfl | hza
      · exact hax
      · exact hcons.1 z hza, hpw⟩
structure ValidTab (t : List (List ℕ)) : Prop where
 nonempty : ∀ r ∈ t, r ≠ []
 row_strict : ∀ r ∈ t, r.Pairwise (· < ·)
 len_anti : ∀ i, ∀ hi : i + 1 < t.length, (t[i + 1]).length ≤ (t[i]'(by omega)).length
 col_strict : ∀ i, ∀ hi : i + 1 < t.length, ∀ j, ∀ hj : j < (t[i + 1]).length,
  (t[i]'(by omega))[j]'(lLL hj (len_anti i hi)) < (t[i + 1])[j]
 nodup : t.flatten.Nodup
lemma bumpRow_length_none' {x : ℕ} {r r' : List ℕ} (h : bR x r = (r', none)) :
 r'.length = r.length + 1 := by
 induction r generalizing r' with
 | nil => simp [bR] at h; subst h; rfl
 | cons a as ih =>
  unfold bR at h
  by_cases hxa : x < a
  · simp [hxa] at h
  · simp only [iN hxa] at h
    cases hb : bR x as with
    | mk as' o =>
     rw [hb] at h; simp only [Prod.mk.injEq] at h
     obtain ⟨rfl, rfl⟩ := h
     simp [ih hb]
lemma g7 {x : ℕ} {r r' : List ℕ} {o : Option ℕ}
 (hr : r.Pairwise (· < ·)) (h : bR x r = (r', o))
 (j : ℕ) (hj : j < r.length) (hjr' : j < r'.length) :
 r'[j] ≤ r[j] := by
 induction r generalizing r' j with
 | nil => simp at hj
 | cons a as ih =>
  have hcons := lPC.mp hr
  unfold bR at h
  by_cases hxa : x < a
  · simp only [iP hxa, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases j with
    | zero => exact le_of_lt hxa
    | succ j' => exact le_rfl
  · simp only [iN hxa] at h
    cases hb : bR x as with
    | mk as' out =>
     rw [hb] at h; simp only [Prod.mk.injEq] at h
     obtain ⟨rfl, rfl⟩ := h
     cases j with
     | zero => exact le_rfl
     | succ j' => exact ih hcons.2 hb j' (by simpa using hj) (by simpa using hjr')
lemma g8 {x : ℕ} {r r' : List ℕ}
 (hr : r.Pairwise (· < ·)) (h : bR x r = (r', none)) :
 r' = r ++ [x] ∧ ∀ z ∈ r, z ≤ x := by
 induction r generalizing r' with
 | nil => simp [bR] at h; exact ⟨h.symm, by simp⟩
 | cons a as ih =>
  unfold bR at h
  by_cases hxa : x < a
  · simp [hxa] at h
  · simp only [iN hxa] at h
    cases hb : bR x as with
    | mk as' out =>
     rw [hb] at h; simp only [Prod.mk.injEq] at h
     obtain ⟨rfl, rfl⟩ := h
     obtain ⟨he, hle⟩ := ih (lPC.mp hr).2 hb
     exact ⟨by simp [he], fun z hz => by
      rcases mem_cons.mp hz with rfl | has
      · exact le_of_not_lt hxa
      · exact hle z has⟩
lemma g9 {x y : ℕ} {r r' : List ℕ} (h : bR x r = (r', some y)) :
 y ∈ r := by
 induction r generalizing r' with
 | nil => simp [bR] at h
 | cons a as ih =>
  unfold bR at h
  by_cases hxa : x < a
  · simp only [iP hxa, Prod.mk.injEq, oSI] at h
    rw [← h.2]; exact mS ..
  · simp only [iN hxa] at h
    cases hb : bR x as with
    | mk as' out =>
     rw [hb] at h; simp only [Prod.mk.injEq] at h; exact mC a (ih (by rw [hb, h.2]))
lemma h5 {x : ℕ} {r : List ℕ} (hr : r.Nodup) (hxn : x ∉ r) {z : ℕ} :
 z ∈ (bR x r).1 ↔ (z = x ∨ z ∈ r) ∧ (bR x r).2 ≠ some z := by
 induction r with
 | nil => simp [bR]
 | cons a as ih =>
  rw [nodup_cons] at hr
  have hxas : x ∉ as := fun h => hxn (mC a h)
  unfold bR
  by_cases hlt : x < a
  · simp only [iP hlt]
    constructor
    · intro hz
      rcases mem_cons.mp hz with rfl | hzas
      · exact ⟨inl rfl, fun he => lt_irrefl _ ((Option.some.inj he) ▸ hlt)⟩
      · exact ⟨inr (mC a hzas), fun he => hr.1 ((Option.some.inj he) ▸ hzas)⟩
    · rintro ⟨rfl | hza, hne⟩
      · exact mS ..
      · rcases mem_cons.mp hza with rfl | hzas
        · exact absurd rfl hne
        · exact mC _ hzas
  · simp only [iN hlt]
    have ih' := ih hr.2 hxas
    constructor
    · intro hz
      rcases mem_cons.mp hz with rfl | hza
      · refine ⟨inr (mS ..), fun he => hr.1 (by
         cases hb : bR x as with
         | mk as' o =>
          rw [hb] at he
          have ho : o = some z := he
          exact g9 (hb.trans (cA (Prod.mk as') ho)))⟩
      · obtain ⟨hmem, hne⟩ := ih'.mp hza
        exact ⟨hmem.elim inl (fun h => inr (mC a h)), hne⟩
    · rintro ⟨rfl | hza, hne⟩
      · exact mC a (ih'.mpr ⟨inl rfl, hne⟩)
      · rcases mem_cons.mp hza with rfl | hzas
        · exact mS ..
        · exact mC a (ih'.mpr ⟨inr hzas, hne⟩)
lemma h6 {x : ℕ} {t : List (List ℕ)} (ht : ValidTab t) (hx : x ∉ t.flatten) :
 ValidTab (iT x t).1 := by
 induction t generalizing x with
 | nil =>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; simp [iT] at hr; subst hr; simp
  · intro r hr; simp [iT] at hr; subst hr; simp
  · intro i hi; simp [iT] at hi
  · intro i hi; simp [iT] at hi
  · simp [iT]
 | cons r rs ih =>
  have hrr : r.Pairwise (· < ·) := ht.row_strict r (mS ..)
  have hne_r : r ≠ [] := ht.nonempty r (mS ..)
  have hxr : x ∉ r := fun h => hx (by simp [fC, h])
  have hxrs : x ∉ rs.flatten := fun h => hx (by simp [fC, h])
  have hnd := nAp.mp (by simpa [fC] using ht.nodup)
  have hrs_valid : ValidTab rs := ⟨ fun r' h => ht.nonempty r' (mC r h),
   fun r' h => ht.row_strict r' (mC r h),
   fun i hi => ht.len_anti (i + 1) (by simpa using hi),
   fun i hi j hj => ht.col_strict (i + 1) (by simpa using hi) j (by simpa using hj),
   hnd.2.1⟩
  unfold iT
  cases hb : bR x r with
  | mk r' o =>
   cases o with
   | none =>
    obtain ⟨rfl, _⟩ := g8 hrr hb
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases mem_cons.mp hs with rfl | h'
      · exact append_ne_nil_of_right_ne_nil r (cons_ne_nil x [])
      · exact ht.nonempty s (mC r h')
    · intro s hs
      rcases mem_cons.mp hs with rfl | h'
      · have hpw := g6 hrr hxr; rwa [hb] at hpw
      · exact ht.row_strict s (mC r h')
    · intro i hi
      cases i with
      | zero =>
       have h0 := ht.len_anti 0 (by simpa using hi)
       simp at h0 ⊢; omega
      | succ i' => exact ht.len_anti (i' + 1) (by simpa using hi)
    · intro i hi j hj
      cases i with
      | zero =>
       have hcs := ht.col_strict 0 (by simpa using hi) j (by simpa using hj)
       have hlt_r : j < r.length := lLL (by simpa using hj) (ht.len_anti 0 (by simpa using hi))
       simp only [gCZ, gCS, gAL hlt_r]; exact hcs
      | succ i' => exact ht.col_strict (i' + 1) (by simpa using hi) j (by simpa using hj)
    · rw [fC, nAp]
      refine ⟨by
       have hpw := g6 hrr hxr
       rw [hb] at hpw; exact hpw.nodup, hnd.2.1, ?_⟩
      intro a ha b hb' heq; subst heq
      rcases mAp.mp ha with har | hax
      · exact hnd.2.2 a har a hb' rfl
      · have : a = x := lMS.mp hax
        subst this; exact hxrs hb'
   | some y =>
    obtain ⟨hlen_r, j, hj, hrj, hr'j, hother, hlt_j, hxy⟩ := f9 hrr hxr hb
    have hy_r : y ∈ r := hrj ▸ gEM hj
    have hy_rs : y ∉ rs.flatten := fun hm => hnd.2.2 y hy_r y hm rfl
    have hih := ih hrs_valid hy_rs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases mem_cons.mp hs with rfl | h'
      · exact ne_nil_of_length_pos (by
         have hpos : 0 < r.length := lP hne_r
         omega)
      · exact hih.nonempty s h'
    · intro s hs
      rcases mem_cons.mp hs with rfl | h'
      · have hpw := g6 hrr hxr; rwa [hb] at hpw
      · exact hih.row_strict s h'
    · intro i hi
      cases i with
      | zero =>
       cases rs with
       | nil =>
        simp [iT]
        have hpos : 0 < r.length := lP hne_r
        omega
       | cons r1 rs1 =>
        unfold iT at hi ⊢
        cases hb1 : bR y r1 with
        | mk r1' o1 =>
         simp only [hb1] at hi ⊢
         cases o1 with
         | none =>
          obtain ⟨rfl, hle1⟩ := g8 (ht.row_strict r1 (by simp)) hb1
          have hj_ge : r1.length ≤ j := by
           by_contra hlt
           have hlt' : j < r1.length := Nat.lt_of_not_ge hlt
           have h1 : r[j] < r1[j] := ht.col_strict 0 (by simp) j hlt'
           rw [hrj] at h1; exact not_lt_of_ge (hle1 _ (gEM hlt')) h1
          simp only [gCZ, gCS, lAp, lSg, hlen_r]; omega
         | some z =>
          have hlen1 := (f9 (ht.row_strict r1 (by simp))
           (fun hm => hy_rs (by simp [fC, hm])) hb1).1
          have h0 : r1.length ≤ r.length := ht.len_anti 0 (by simp)
          simp only [gCZ, gCS, hlen_r, hlen1]; exact h0
      | succ i' => exact hih.len_anti i' (by simpa using hi)
    · intro i hi j' hj'
      cases i with
      | zero =>
       cases rs with
       | nil =>
        simp [iT] at hj' ⊢
        have : j' = 0 := by omega
        subst this
        by_cases hj0 : 0 = j
        · subst hj0; rw [hr'j (by rw [hlen_r]; exact lP hne_r)]; exact hxy
        · have h0j : 0 < j := by omega
          rw [hother 0 (lP hne_r)
           (by rw [hlen_r]; exact lP hne_r) hj0]
          exact lt_trans (hlt_j 0 h0j) hxy
       | cons r1 rs1 =>
        have hr1_pw : r1.Pairwise (· < ·) := ht.row_strict r1 (by simp)
        unfold iT at hj' ⊢
        cases hb1 : bR y r1 with
        | mk r1' o1 =>
         simp only [hb1] at hj' ⊢
         cases o1 with
         | none =>
          obtain ⟨rfl, hle1⟩ := g8 hr1_pw hb1
          have hj_ge : r1.length ≤ j := by
           by_contra hlt
           have hlt' : j < r1.length := Nat.lt_of_not_ge hlt
           have h1 : r[j] < r1[j] := ht.col_strict 0 (by simp) j hlt'
           rw [hrj] at h1; exact not_lt_of_ge (hle1 _ (gEM hlt')) h1
          by_cases hjlt : j' < r1.length
          · simp only [gCZ, gCS, gAL hjlt]
            exact lt_of_le_of_lt
             (g7 hrr hb j'
              (lLL hjlt (ht.len_anti 0 (by simp)))
              (by rw [hlen_r]; exact lLL hjlt (ht.len_anti 0 (by simp))))
             (ht.col_strict 0 (by simp) j' hjlt)
          · have hj_eq : j' = r1.length := by
             have hlt1 : j' < (r1 ++ [y]).length := hj'
             simp only [lAp, lSg] at hlt1; omega
            subst hj_eq; simp only [gCZ, gCS, getElem_append_right le_rfl, Nat.sub_self, gCZ]
            by_cases he : r1.length = j
            · subst he; rw [hr'j (by rw [hlen_r]; exact hj)]; exact hxy
            · have hlt' : r1.length < j := lLE hj_ge he
              rw [hother r1.length (lt_trans hlt' hj) (by rw [hlen_r]; exact lt_trans hlt' hj) he]
              exact lt_trans (hlt_j r1.length hlt') hxy
         | some z =>
          obtain ⟨hlen1, j1, hj1, _, hr1'j, hother1, hlt_j1, _⟩ :=
           f9 hr1_pw (fun hm => hy_rs (by simp [fC, hm])) hb1
          have hj1_le : j1 ≤ j := by
           by_contra hgt
           have hlt_jj1 : j < j1 := Nat.lt_of_not_ge hgt
           have hj_lt1 : j < r1.length := lt_trans hlt_jj1 hj1
           have h1 : r[j] < r1[j] := ht.col_strict 0 (by simp) j hj_lt1
           rw [hrj] at h1
           have h2 : r1[j] < y := hlt_j1 j hlt_jj1
           exact lt_asymm h1 h2
          have hj'_r1 : j' < r1.length := by
           have hlt1 : j' < r1'.length := hj'
           omega
          by_cases hj'1 : j' = j1
          · subst hj'1
            simp only [gCZ, gCS, hr1'j (by omega)]
            by_cases he : j' = j
            · subst he; rw [hr'j (by rw [hlen_r]; exact hj)]; exact hxy
            · rw [hother j' (lLL hj'_r1 (ht.len_anti 0 (by simp)))
               (by rw [hlen_r]; exact lLL hj'_r1 (ht.len_anti 0 (by simp))) he]
              exact lt_trans (hlt_j j' (lLE hj1_le he)) hxy
          · simp only [gCZ, gCS]
            rw [hother1 j' hj'_r1 hj' hj'1]
            exact lt_of_le_of_lt
             (g7 hrr hb j'
              (lLL hj'_r1 (ht.len_anti 0 (by simp)))
              (by rw [hlen_r]; exact lLL hj'_r1 (ht.len_anti 0 (by simp))))
             (ht.col_strict 0 (by simp) j' hj'_r1)
      | succ i' => exact hih.col_strict i' (by simpa using hi) j' (by simpa using hj')
    · rw [fC, nAp]
      have hpw_r' : r'.Pairwise (· < ·) := by
       have := g6 hrr hxr; rwa [hb] at this
      have hmem_r' : ∀ a, a ∈ r' ↔ (a = x ∨ a ∈ r) ∧ a ≠ y := fun a => by
       have := h5 hrr.nodup hxr (z := a)
       rw [hb] at this; simpa [ne_comm, eq_comm] using this
      refine ⟨hpw_r'.nodup, hih.nodup, ?_⟩
      intro a ha b hb' heq; subst heq
      have ha' := (hmem_r' a).mp ha
      have hmem_rs' : a ∈ (iT y rs).1.flatten ↔ a = y ∨ a ∈ rs.flatten := by
       have hrec : ∀ (u : List (List ℕ)) (w : ℕ), ValidTab u → w ∉ u.flatten →
        ∀ q, q ∈ (iT w u).1.flatten ↔ q = w ∨ q ∈ u.flatten := by
        intro u
        induction u with
        | nil => intro w _ _ q; simp [iT]
        | cons u0 us ihu =>
         intro w hu hw q
         have hu0 := hu.row_strict u0 (mS ..)
         have hwu0 : w ∉ u0 := fun hm => hw (by simp [fC, hm])
         have hwus : w ∉ us.flatten := fun hm => hw (by simp [fC, hm])
         have hnd_u := nAp.mp (by simpa [fC] using hu.nodup)
         have hus_v : ValidTab us := ⟨ fun s hs => hu.nonempty s (mC u0 hs),
          fun s hs => hu.row_strict s (mC u0 hs),
          fun i hi => hu.len_anti (i + 1) (by simpa using hi),
          fun i hi j hj => hu.col_strict (i + 1) (by simpa using hi) j (by simpa using hj),
          hnd_u.2.1⟩
         unfold iT
         cases hbu : bR w u0 with
         | mk u0' ou =>
          cases ou with
          | none =>
           have hmo := h5 hu0.nodup hwu0 (z := q)
           rw [hbu] at hmo
           simp only [fC, mAp, hmo, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
           tauto
          | some v =>
           have hmo := h5 hu0.nodup hwu0 (z := q)
           rw [hbu] at hmo
           have hvu0 : v ∈ u0 := g9 hbu
           have hvus : v ∉ us.flatten := fun hm => hnd_u.2.2 v hvu0 v hm rfl
           have hri := ihu v hus_v hvus q
           simp only [fC, mAp, hmo, hri, ne_eq, oSI]
           constructor
           · rintro (⟨hq, hqv⟩ | hq)
             · exact hq.elim inl (fun h => inr (inl h))
             · rcases hq with rfl | h'
               · exact inr (inl hvu0)
               · exact inr (inr h')
           · rintro (rfl | hq | hq)
             · exact inl ⟨inl rfl, fun he => by subst he; exact hwu0 hvu0⟩
             · by_cases hqv : q = v
               · exact inr (inl hqv)
               · exact inl ⟨inr hq, fun he => hqv he.symm⟩
             · exact inr (inr hq)
       exact hrec rs y hrs_valid hy_rs a
      rcases hmem_rs'.mp hb' with rfl | hars
      · exact ha'.2 rfl
      · rcases ha'.1 with rfl | har
        · exact hxrs hars
        · exact hnd.2.2 a har a hars rfl
lemma h7 {x : ℕ} {t : List (List ℕ)} (ht : ValidTab t) (hx : x ∉ t.flatten) (z : ℕ) :
 z ∈ (iT x t).1.flatten ↔ z = x ∨ z ∈ t.flatten := by
 induction t generalizing x z with
 | nil => simp [iT]
 | cons r rs ih =>
  have hrr := ht.row_strict r (mS ..)
  have hxr : x ∉ r := fun hm => hx (by simp [fC, hm])
  have hnd := nAp.mp (by simpa [fC] using ht.nodup)
  have hrs_v : ValidTab rs := ⟨ fun s hs => ht.nonempty s (mC r hs),
   fun s hs => ht.row_strict s (mC r hs),
   fun i hi => ht.len_anti (i + 1) (by simpa using hi),
   fun i hi j hj => ht.col_strict (i + 1) (by simpa using hi) j (by simpa using hj),
   hnd.2.1⟩
  unfold iT
  cases hb : bR x r with
  | mk r' o =>
   have hmo := h5 hrr.nodup hxr (z := z)
   rw [hb] at hmo
   cases o with
   | none =>
    simp only [fC, mAp, hmo, ne_eq, reduceCtorEq, not_false_eq_true, and_true]
    tauto
   | some y =>
    have hyr : y ∈ r := g9 hb
    have hyrs : y ∉ rs.flatten := fun hm => hnd.2.2 y hyr y hm rfl
    have hri := ih hrs_v hyrs z
    simp only [fC, mAp, hmo, hri, ne_eq, oSI]
    constructor
    · rintro (⟨hz, hzy⟩ | hz)
      · exact hz.elim inl (fun h => inr (inl h))
      · rcases hz with rfl | h'
        · exact inr (inl hyr)
        · exact inr (inr h')
    · rintro (rfl | hz | hz)
      · exact inl ⟨inl rfl, fun he => by subst he; exact hxr hyr⟩
      · by_cases hzy : z = y
        · exact inr (inl hzy)
        · exact inl ⟨inr hz, fun he => hzy he.symm⟩
      · exact inr (inr hz)
lemma h8 {x : ℕ} {t : List (List ℕ)} (ht : ValidTab t) (hx : x ∉ t.flatten) :
 let k := (iT x t).2
 k ≤ t.length ∧
 (k = t.length → (iT x t).1.map length = t.map length ++ [1]) ∧
 (∀ hk : k < t.length, (iT x t).1.length = t.length ∧
  (iT x t).1.map length = (t.map length).set k ((t[k]).length + 1)) := by
 induction t generalizing x with
 | nil => simp [iT]
 | cons r rs ih =>
  have hrr := ht.row_strict r (mS ..)
  have hnd := nAp.mp (by simpa [fC] using ht.nodup)
  have hrs_v : ValidTab rs := ⟨ fun s hs => ht.nonempty s (mC r hs),
   fun s hs => ht.row_strict s (mC r hs),
   fun i hi => ht.len_anti (i + 1) (by simpa using hi),
   fun i hi j hj => ht.col_strict (i + 1) (by simpa using hi) j (by simpa using hj),
   hnd.2.1⟩
  unfold iT
  cases hb : bR x r with
  | mk r' o =>
   cases o with
   | none =>
    have hlen := bumpRow_length_none' hb
    refine ⟨zero_le _, fun h => by simp at h, fun _ => ⟨rfl, by simp [hlen]⟩⟩
   | some y =>
    have hxr : x ∉ r := fun hm => hx (by simp [fC, hm])
    have hlen := (f9 hrr hxr hb).1
    have hyr : y ∈ r := g9 hb
    have hyrs : y ∉ rs.flatten := fun hm => hnd.2.2 y hyr y hm rfl
    obtain ⟨hk, heq, hlt⟩ := ih hrs_v hyrs
    refine ⟨Nat.succ_le_succ hk, fun h => ?_, fun h => ?_⟩
    · have h' : (iT y rs).2 = rs.length := by simpa using h
      simp [hlen, heq h']
    · have h' : (iT y rs).2 < rs.length := by simpa using h
      obtain ⟨hL, hS⟩ := hlt h'
      exact ⟨by simp [hL], by simp [hlen, hS]⟩
lemma h9 {y : ℕ} {r r' : List ℕ} {x : ℕ}
 (hr : r.Pairwise (· < ·)) (hne : r ≠ [])
 (h0 : r[0]'(lP hne) < y) (hy : y ∉ r)
 (h : unbumpRow y r = (r', x)) (z : ℕ) :
 z ∈ r' ↔ (z = y ∨ z ∈ r) ∧ z ≠ x := by
 obtain ⟨hlen, j, hj, hrj, hr'j, hother, _, _⟩ := g3 hr hne h0
 rw [h] at hlen hrj hr'j hother; change r'.length = r.length at hlen; change r[j] = x at hrj
 change ∀ hjr' : j < r'.length, r'[j] = y at hr'j
 change ∀ i (hi : i < r.length) (hir' : i < r'.length), i ≠ j → r'[i] = r[i] at hother
 constructor
 · intro hz
   obtain ⟨i, hi, rfl⟩ := mIG.mp hz
   by_cases hij : i = j
   · subst hij
     rw [hr'j hi]; exact ⟨inl rfl, fun he => hy (he ▸ hrj ▸ gEM hj)⟩
   · rw [hother i (by omega) hi hij]
     refine ⟨inr (gEM _), fun he => ?_⟩
     have hval : r[i]'(by omega) = r[j] := he.trans hrj.symm
     exact hij ((hr.nodup.getElem_inj_iff).mp hval)
 · rintro ⟨rfl | hzr, hzx⟩
   · rw [← hr'j (by omega)]; exact gEM _
   · obtain ⟨i, hi, rfl⟩ := mIG.mp hzr
     have hij : i ≠ j := fun he => hzx (by subst he; exact hrj)
     rw [← hother i hi (by omega) hij]; exact gEM _
def IsRemovableRow (t : List (List ℕ)) (k : ℕ) : Prop :=
 ∃ hk : k < t.length, ∀ hk1 : k + 1 < t.length, (t[k + 1]).length < (t[k]).length
lemma i0 {u : List (List ℕ)} (hu : ValidTab u) (hnu : u ≠ [])
 {w : ℕ} (hw : w ∈ u.flatten) :
 (u[0]'(lP hnu))[0]'
  (lP (hu.nonempty _ (gEM (lP hnu)))) ≤ w := by
 induction u with
 | nil => exact absurd rfl hnu
 | cons u0 us ihu =>
  have hu0 := hu.row_strict u0 (mS ..)
  have hne0 := hu.nonempty u0 (mS ..)
  have hmem : w ∈ u0 ∨ w ∈ us.flatten := by rw [fC, mAp] at hw; exact hw
  rcases hmem with hw0 | hws
  · obtain ⟨j, hj, rfl⟩ := mIG.mp hw0
    cases j with
    | zero => exact le_rfl
    | succ j' => exact le_of_lt (pIG.mp hu0 0 (j' + 1)
     (lP hne0) hj (Nat.succ_pos _))
  · cases us with
    | nil => simp at hws
    | cons u1 us1 =>
     have hus_v : ValidTab (u1 :: us1) := ⟨ fun s hs => hu.nonempty s (mC u0 hs),
      fun s hs => hu.row_strict s (mC u0 hs),
      fun i hi => hu.len_anti (i + 1) (by simpa using hi),
      fun i hi j hj => hu.col_strict (i + 1) (by simpa using hi) j (by simpa using hj),
      (nAp.mp (by simpa [fC] using hu.nodup)).2.1⟩
     have h01' := hu.col_strict 0 (by simp) 0
      (lP (hu.nonempty u1 (by simp)))
     exact le_trans (le_of_lt h01') (ihu hus_v (cons_ne_nil _ _) hws)
lemma i3 {r1 r1' : List ℕ} {rs1 rs1' : List (List ℕ)} {k y : ℕ}
 (ht : ValidTab (r1 :: rs1)) (hrem : IsRemovableRow (r1 :: rs1) k)
 (h : removeTab k (r1 :: rs1) = (r1' :: rs1', y)) :
 ∃ hle : r1'.length ≤ r1.length,
 ∃ j1, ∃ hj1 : j1 < r1.length, r1[j1] = y ∧
  (∀ i (hi : i < r1'.length), i ≠ j1 → r1[i]'(lLL hi hle) ≤ r1'[i]) ∧
  (∀ hj1' : j1 < r1'.length, y < r1'[j1]) := by
 cases k with
 | zero =>
  have hne1 := ht.nonempty r1 (mS ..)
  have hlast := getLast?_eq_some_getLast hne1
  have hdl_ne : r1.dropLast ≠ [] := by
   intro hd; simp [removeTab, hd, hlast] at h
   have hrs1 : rs1 = [] := by
    cases rs1 with
    | nil => rfl
    | cons r2 rs2 =>
     have hlt := hrem.2 (by simp)
     have hl1 : r1.length = 1 := by
      have := lDL (xs := r1); rw [hd] at this; simp at this
      have := lP hne1; omega
     have := lP (ht.nonempty r2 (by simp))
     change r2.length < r1.length at hlt; omega
   subst hrs1; exact absurd h.1 (by simp)
  have hmatch : r1' = r1.dropLast ∧ y = r1.getLast hne1 := by
   rw [removeTab, hlast] at h
   cases hd : r1.dropLast with
   | nil => exact absurd hd hdl_ne
   | cons a as =>
    rw [hd] at h; simp only [Prod.mk.injEq, cons.injEq] at h; exact ⟨h.1.1.symm, h.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hmatch
  have hdl_len : r1.dropLast.length = r1.length - 1 := lDL
  refine ⟨by omega, r1.length - 1, by have := lP hne1; omega,
   (getLast_eq_getElem hne1).symm, ?_, fun hlt => by omega⟩
  intro i hi _; exact le_of_eq (getElem_dropLast hi).symm
 | succ k' =>
  cases hrt : removeTab k' rs1 with
  | mk rs1'' y1 =>
   have hne1 := ht.nonempty r1 (mS ..)
   have hpw1 := ht.row_strict r1 (mS ..)
   have hrs1_v : ValidTab rs1 := ⟨ fun s hs => ht.nonempty s (mC r1 hs),
    fun s hs => ht.row_strict s (mC r1 hs),
    fun i hi => ht.len_anti (i + 1) (by simpa using hi),
    fun i hi j hj => ht.col_strict (i + 1) (by simpa using hi) j (by simpa using hj),
    (nAp.mp (by simpa [fC] using ht.nodup)).2.1⟩
   have hrem1 : IsRemovableRow rs1 k' := ⟨by have := hrem.1; simp at this; omega,
     fun hk1 => by have := hrem.2 (Nat.succ_lt_succ hk1); simpa using this⟩
   have hy1_mem : y1 ∈ rs1.flatten := by
    have hmem_rem : ∀ (u : List (List ℕ)) (m : ℕ), ValidTab u → IsRemovableRow u m →
     (removeTab m u).2 ∈ u.flatten := by
     intro u m hu hm
     induction u generalizing m with
     | nil => exact absurd hm.1 (by simp)
     | cons u0 us ihu =>
      cases m with
      | zero =>
       have hne0 := hu.nonempty u0 (mS ..)
       have hl := getLast?_eq_some_getLast hne0
       rw [removeTab, hl]
       have : u0.getLast hne0 ∈ u0 := getLast_mem hne0
       cases u0.dropLast <;> simp [fC, this]
      | succ m' =>
       have hndu := nAp.mp (by simpa [fC] using hu.nodup)
       have hus_v : ValidTab us := ⟨ fun s hs => hu.nonempty s (mC u0 hs),
        fun s hs => hu.row_strict s (mC u0 hs),
        fun i hi => hu.len_anti (i + 1) (by simpa using hi),
        fun i hi j hj => hu.col_strict (i + 1) (by simpa using hi) j (by simpa using hj),
        hndu.2.1⟩
       have hm' : IsRemovableRow us m' := ⟨by have := hm.1; simp at this; omega,
         fun hk1 => by have := hm.2 (Nat.succ_lt_succ hk1); simpa using this⟩
       have hwy := ihu m' hus_v hm'
       cases hrm : removeTab m' us with
       | mk us' wy =>
        rw [hrm] at hwy
        have hlt0 : u0[0]'(lP (hu.nonempty u0 (by simp))) < wy := by
         cases us with
         | nil => exact absurd hwy (by simp)
         | cons u1 us1 =>
          exact lLL
           (hu.col_strict 0 (by simp) 0 (lP (hu.nonempty u1 (by simp))))
           (i0 hus_v (cons_ne_nil _ _) hwy)
        have hsp := g3 (hu.row_strict u0 (by simp)) (hu.nonempty u0 (by simp)) hlt0
        simp only [removeTab, hrm]
        obtain ⟨_, j0, hj0, hrej, _⟩ := hsp
        have : (unbumpRow wy u0).2 ∈ u0 := by rw [← hrej]; exact gEM hj0
        exact mem_append_left _ this
    have := hmem_rem rs1 k' hrs1_v hrem1
    rwa [hrt] at this
   have hr1_lt_y1 : r1[0]'(lP hne1) < y1 := by
    cases rs1 with
    | nil => exact absurd hy1_mem (by simp)
    | cons r2 rs2 =>
     exact lLL
      (ht.col_strict 0 (by simp) 0 (lP (ht.nonempty r2 (by simp))))
      (i0 hrs1_v (cons_ne_nil _ _) hy1_mem)
   cases hu : unbumpRow y1 r1 with
   | mk r1'' x1 =>
    simp only [removeTab, hrt, hu, Prod.mk.injEq, cons.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨hlen, j1, hj1, hrj1, hr'j1, hother1, _, hlt_xy⟩ := g3 hpw1 hne1 hr1_lt_y1
    rw [hu] at hlen hrj1 hr'j1 hother1 hlt_xy; change r1''.length = r1.length at hlen
    change r1[j1] = x1 at hrj1; change ∀ hj' : j1 < r1''.length, r1''[j1] = y1 at hr'j1
    change ∀ i (hi : i < r1.length) (hi' : i < r1''.length), i ≠ j1 → r1''[i] = r1[i] at hother1
    change x1 < y1 at hlt_xy
    refine ⟨le_of_eq hlen, j1, hj1, hrj1, ?_, fun hj' => by rw [hr'j1 hj']; exact hlt_xy⟩
    intro i hi hne; rw [hother1 i (by omega) hi hne]
lemma i4 {t : List (List ℕ)} {k : ℕ} (ht : ValidTab t) (hrem : IsRemovableRow t k) :
 let (t', x) := removeTab k t
 ValidTab t' ∧
 x ∈ t.flatten ∧
 (∀ z, z ∈ t'.flatten ↔ z ∈ t.flatten ∧ z ≠ x) ∧
 iT x t' = (t, k) ∧
 (k = t.length - 1 ∧ (t[k]'hrem.1).length = 1 → t'.map length = (t.map length).dropLast) ∧
 ((t[k]'hrem.1).length > 1 → t'.map length = (t.map length).set k ((t[k]'hrem.1).length - 1)) := by
 induction t generalizing k with
 | nil => exact absurd hrem.1 (by simp)
 | cons r rs ih =>
  have hrr := ht.row_strict r (mS ..)
  have hne_r := ht.nonempty r (mS ..)
  have hnd := nAp.mp (by simpa [fC] using ht.nodup)
  have hrs_v : ValidTab rs := ⟨ fun s hs => ht.nonempty s (mC r hs),
   fun s hs => ht.row_strict s (mC r hs),
   fun i hi => ht.len_anti (i + 1) (by simpa using hi),
   fun i hi j hj => ht.col_strict (i + 1) (by simpa using hi) j (by simpa using hj),
   hnd.2.1⟩
  cases k with
  | zero =>
   have hlast : r.getLast? = some (r.getLast hne_r) := getLast?_eq_some_getLast hne_r
   have hsplit : r = r.dropLast ++ [r.getLast hne_r] := (dAG hne_r).symm
   set y := r.getLast hne_r
   have hy_r : y ∈ r := getLast_mem hne_r
   have hy_ge : ∀ z ∈ r.dropLast, z < y := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mIG.mp hz
    have hi_lt : i < r.length - 1 := by simpa [lDL] using hi
    have h1 : r.dropLast[i] = r[i]'(by omega) := getElem_dropLast hi
    have h2 : y = r[r.length - 1]'(by omega) := getLast_eq_getElem hne_r
    rw [h1, h2]; exact pIG.mp hrr i (r.length - 1) (by omega) (by omega) (by omega)
   have hb_app : bR y r.dropLast = (r, none) := by
    have hnone : ∀ (l : List ℕ) (w : ℕ), (∀ z ∈ l, z ≤ w) → bR w l = (l ++ [w], none) := by
     intro l w hl
     induction l with
     | nil => rfl
     | cons a as iha =>
      unfold bR; rw [iN (not_lt.mpr (hl a (mS ..))), iha (fun z hz => hl z (mC a hz))]
      simp
    have := hnone r.dropLast y (fun z hz => le_of_lt (hy_ge z hz))
    rwa [← hsplit] at this
   by_cases hlen1 : r.dropLast = []
   ·
    have hrs_nil : rs = [] := by
     cases rs with
     | nil => rfl
     | cons r1 rs1 =>
      have hlt := hrem.2 (by simp)
      have hr_eq : r.length = 1 := by rw [hsplit, hlen1]; simp
      have hpos : 0 < r1.length := lP (ht.nonempty r1 (by simp))
      change r1.length < r.length at hlt; omega
    subst hrs_nil; simp only [removeTab, hlen1, hlast]
    have hr_eq : r = [y] := by rw [hsplit, hlen1]; rfl
    refine ⟨⟨by simp, by simp, by simp, by simp, by simp⟩,
     by simp [fC, hy_r], ?_, by simp [hr_eq, iT],
     fun _ => by simp, fun h => by
      have h1 : r.length = 1 := by rw [hr_eq]; simp
      change r.length > 1 at h
      omega⟩
    intro z
    rw [hr_eq]; simp
   · simp only [removeTab]
     have hmatch : (match r.dropLast, r.getLast? with
      | [], some y => (rs, y)
      | r', some y => (r' :: rs, y)
      | _, none => (rs, 0)) = (r.dropLast :: rs, y) := by
      rw [hlast]
      cases hd : r.dropLast with
      | nil => exact absurd hd hlen1
      | cons a as => rfl
     rw [hmatch]
     have hpw_dl : r.dropLast.Pairwise (· < ·) := Pairwise.sublist (dropLast_sublist r) hrr
     refine ⟨?_, by simp [fC, hy_r], ?_, ?_, ?_, ?_⟩
     · refine ⟨?_, ?_, ?_, ?_, ?_⟩
       · intro s hs
         rcases mem_cons.mp hs with rfl | h'
         · exact hlen1
         · exact hrs_v.nonempty s h'
       · intro s hs
         rcases mem_cons.mp hs with rfl | h'
         · exact hpw_dl
         · exact hrs_v.row_strict s h'
       · intro i hi
         cases i with
         | zero =>
          have hlt := hrem.2 (by simpa using hi)
          have hdl : r.dropLast.length = r.length - 1 := lDL
          simp only [gCZ, gCS] at hlt ⊢; omega
         | succ i' => exact hrs_v.len_anti i' (by simpa using hi)
       · intro i hi j hj
         cases i with
         | zero =>
          have hlt := hrem.2 (by simpa using hi)
          have hdl : r.dropLast.length = r.length - 1 := lDL
          have hcs := ht.col_strict 0 (by simpa using hi) j (by simpa using hj)
          simp only [gCZ, gCS] at hcs ⊢
          have hj_dl : j < r.dropLast.length := by
           have hlt' : j < (r.dropLast :: rs)[1].length := hj
           have : (r.dropLast :: rs)[1].length < r.length := hlt
           omega
          have hget : r.dropLast[j]'hj_dl = r[j]'(by omega) := getElem_dropLast hj_dl
          exact hget.symm ▸ hcs
         | succ i' => exact hrs_v.col_strict i' (by simpa using hi) j (by simpa using hj)
       · rw [fC, nAp]
         refine ⟨hpw_dl.nodup, hnd.2.1, fun a ha b hb he =>
          hnd.2.2 a (dropLast_subset r ha) b hb he⟩
     · intro z
       rw [fC, fC, mAp, mAp]
       constructor
       · rintro (hz | hz)
         · exact ⟨inl (dropLast_subset r hz), fun he => by exact lt_irrefl _ (he ▸ hy_ge z hz)⟩
         · exact ⟨inr hz, fun he => by subst he; exact hnd.2.2 y hy_r y hz rfl⟩
       · rintro ⟨hz | hz, hne⟩
         · rw [hsplit] at hz
           rcases mAp.mp hz with h' | h'
           · exact inl h'
           · exact absurd (lMS.mp h') hne
         · exact inr hz
     · simp [iT, hb_app]
     · intro ⟨_, hl1⟩
       have : r.dropLast = [] := by
        have h1 : r.length = 1 := hl1
        rw [← length_eq_zero_iff, lDL]; omega
       exact absurd this hlen1
     · intro _; simp [lDL]
  | succ k' =>
   have hrem_rs : IsRemovableRow rs k' := ⟨by have := hrem.1; simp at this; omega,
     fun hk1 => by have := hrem.2 (Nat.succ_lt_succ hk1); simpa using this⟩
   cases hrt : removeTab k' rs with
   | mk rs' y =>
    obtain ⟨hrs'_v, hy_rs, hmem_rs', hinv_rs, hsh1, hsh2⟩ := ih hrs_v hrem_rs
    rw [hrt] at hrs'_v hy_rs hmem_rs' hinv_rs hsh1 hsh2
    have hy_not_r : y ∉ r := fun hm => hnd.2.2 y hm y hy_rs rfl
    have hr0_lt_y : r[0]'(lP hne_r) < y := by
     cases rs with
     | nil => exact absurd hy_rs (by simp)
     | cons r1 rs1 =>
      exact lLL
       (ht.col_strict 0 (by simp) 0 (lP (ht.nonempty r1 (by simp))))
       (i0 hrs_v (cons_ne_nil _ _) hy_rs)
    cases hu : unbumpRow y r with
    | mk r' x =>
     simp only [removeTab, hrt, hu]
     have hpw_r' := g5 hrr hne_r hr0_lt_y hy_not_r hu
     have ⟨hlen_r', j, hj, hrj, hr'j, hother, hge_j, hxy⟩ := g3 hrr hne_r hr0_lt_y
     rw [hu] at hlen_r' hrj hr'j hother hxy; change r'.length = r.length at hlen_r'
     change r[j] = x at hrj; change ∀ hjr' : j < r'.length, r'[j] = y at hr'j
     change ∀ i (hi : i < r.length) (hir' : i < r'.length), i ≠ j → r'[i] = r[i] at hother
     change x < y at hxy
     have hx_r : x ∈ r := by rw [← hrj]; exact gEM hj
     have hbu := g4 hrr hne_r hr0_lt_y hy_not_r hu
     have hmem_r' := h9 hrr hne_r hr0_lt_y hy_not_r hu
     refine ⟨?_, by simp [fC, hx_r], ?_, ?_, ?_, ?_⟩
     · refine ⟨?_, ?_, ?_, ?_, ?_⟩
       · intro s hs
         rcases mem_cons.mp hs with rfl | h'
         · exact ne_nil_of_length_pos (by
            have := lP hne_r; omega)
         · exact hrs'_v.nonempty s h'
       · intro s hs
         rcases mem_cons.mp hs with rfl | h'
         · exact hpw_r'
         · exact hrs'_v.row_strict s h'
       · intro i hi
         cases i with
         | zero =>
          cases rs with
          | nil => exact absurd hy_rs (by simp)
          | cons r1 rs1 =>
           cases rs' with
           | nil => simp at hi
           | cons r1' rs1' =>
            have hhp := (i3 hrs_v hrem_rs hrt).1
            have h0 : r1.length ≤ r.length := ht.len_anti 0 (by simp)
            simp only [gCZ, gCS]; omega
         | succ i' => exact hrs'_v.len_anti i' (by simpa using hi)
       · intro i hi j' hj'
         cases i with
         | zero =>
          cases rs with
          | nil => exact absurd hy_rs (by simp)
          | cons r1 rs1 =>
           cases rs' with
           | nil => simp at hi
           | cons r1' rs1' =>
            obtain ⟨hle1, j1, hj1, hr1j1, hge1, hgt1⟩ := i3 hrs_v hrem_rs hrt
            have h0 : r1.length ≤ r.length := ht.len_anti 0 (by simp)
            have hj1_le_j : j1 ≤ j := by
             by_contra hgt
             have hjj1 : j < j1 := Nat.lt_of_not_ge hgt
             have h1 : y ≤ r[j1]'(lLL hj1 h0) := hge_j j1 (lLL hj1 h0) hjj1
             have h2 : r[j1]'(lLL hj1 h0) < r1[j1] := ht.col_strict 0 (by simp) j1 hj1
             rw [hr1j1] at h2; exact not_lt_of_ge h1 h2
            simp only [gCZ, gCS] at hj' ⊢
            by_cases hj'j : j' = j
            · subst hj'j
              rw [hr'j (by omega)]
              by_cases he : j' = j1
              · subst he; exact hr1j1 ▸ hgt1 hj'
              · have hlt1 : j1 < j' := lLE hj1_le_j (Ne.symm he)
                have hr1_lt : r1[j1] < r1[j']'(by omega) :=
                 pIG.mp (ht.row_strict r1 (by simp)) j1 j' hj1 (by omega) hlt1
                rw [hr1j1] at hr1_lt; exact lLL hr1_lt (hge1 j' hj' he)
            · rw [hother j' (by omega) (by omega) hj'j]
              by_cases hj'1 : j' = j1
              · subst hj'1; exact lt_trans (hr1j1 ▸ ht.col_strict 0 (by simp) j' hj1) (hgt1 hj')
              · exact lLL
                 (ht.col_strict 0 (by simp) j' (show j' < r1.length by omega))
                 (hge1 j' hj' hj'1)
         | succ i' => exact hrs'_v.col_strict i' (by simpa using hi) j' (by simpa using hj')
       · rw [fC, nAp]
         refine ⟨hpw_r'.nodup, hrs'_v.nodup, fun a ha b hb he => ?_⟩
         subst he
         have ha' := (hmem_r' a).mp ha
         have hb' := (hmem_rs' a).mp hb
         rcases ha'.1 with rfl | har
         · exact hb'.2 rfl
         · exact hnd.2.2 a har a hb'.1 rfl
     · intro z
       rw [fC, fC, mAp, mAp, hmem_r' z, hmem_rs' z]
       constructor
       · rintro (⟨rfl | hz, hne⟩ | ⟨hz, hzy⟩)
         · exact ⟨inr hy_rs, hne⟩
         · exact ⟨inl hz, hne⟩
         · exact ⟨inr hz, fun he => hnd.2.2 x hx_r z hz he.symm⟩
       · rintro ⟨hz | hz, hzx⟩
         · exact inl ⟨inr hz, hzx⟩
         · by_cases hzy : z = y
           · exact inl ⟨inl hzy, hzx⟩
           · exact inr ⟨hz, hzy⟩
     · simp [iT, hbu, hinv_rs]
     · intro ⟨hk_eq, hl1⟩
       have h1 := hsh1 ⟨by simp at hk_eq ⊢; omega, hl1⟩
       have hrs_ne : (map length rs) ≠ [] := by
        cases rs with
        | nil => simp at hy_rs
        | cons _ _ => simp
       rw [List.map_cons, List.map_cons, hlen_r', h1, dropLast_cons_of_ne_nil hrs_ne]
     · intro hgt
       have h2 := hsh2 hgt
       simp [hlen_r', h2]
lemma bumpRow_length_some' (x : ℕ) (r : List ℕ) (y : ℕ) (h : (bR x r).2 = some y) :
 (bR x r).1.length = r.length := by
 induction r with
 | nil => simp [bR] at h
 | cons a as ih =>
  unfold bR at h ⊢; split_ifs at h ⊢ with hxa
  · simp
  · cases hb : bR x as with
    | mk as' out =>
     rw [hb] at h
     have := ih (by rw [hb]; exact h)
     rw [hb] at this; simp [this]
lemma bumpRow_lt_some' {x : ℕ} {r : List ℕ} {y : ℕ} (hr : r.Pairwise (· < ·))
 (h : (bR x r).2 = some y) : x < y := by
 induction r with
 | nil => simp [bR] at h
 | cons a as ih =>
  rw [lPC] at hr; unfold bR at h; split_ifs at h with hxa
  · simp only [oSI] at h; rwa [← h]
  · exact ih hr.2 h
lemma i5 {x y : ℕ} {r r' : List ℕ}
 (hr : r.Pairwise (· < ·)) (h : bR x r = (r', some y)) :
 unbumpRow y r' = (r, x) := by
 induction r generalizing r' with
 | nil => simp [bR] at h
 | cons a as ih =>
  rw [lPC] at hr; unfold bR at h; split_ifs at h with hxa
  · simp only [Prod.mk.injEq, oSI] at h
    obtain ⟨rfl, rfl⟩ := h
    cases as with
    | nil => simp [unbumpRow]
    | cons b bs =>
     have hab : a < b := hr.1 b (mS ..)
     simp [unbumpRow, not_lt.mpr (le_of_lt hab)]
  · cases hb : bR x as with
    | mk as' o =>
     rw [hb] at h; simp only [Prod.mk.injEq] at h
     obtain ⟨rfl, rfl⟩ := h
     have ih' := ih hr.2 hb
     cases as' with
     | nil =>
      have hlen := bumpRow_length_some' x as y (by rw [hb])
      rw [hb] at hlen; simp at hlen
      have has : as = [] := eq_nil_of_length_eq_zero hlen.symm
      subst has; simp [bR] at hb
     | cons b bs =>
      have hby : b < y := by
       have hlt : x < y := bumpRow_lt_some' hr.2 (by rw [hb])
       cases as with
       | nil => simp [bR] at hb
       | cons c cs =>
        unfold bR at hb; split_ifs at hb with hxc
        · simp only [Prod.mk.injEq, oSI] at hb
          obtain ⟨he, rfl⟩ := hb
          have : b = x := (cons.inj he).1.symm
          rwa [this]
        · have hcs := lPC.mp hr.2
          cases hc : bR x cs with
          | mk cs' o' =>
           rw [hc] at hb; simp only [Prod.mk.injEq] at hb
           obtain ⟨he, rfl⟩ := hb
           have : b = c := (cons.inj he).1.symm
           rw [this]; exact hcs.1 y (g9 hc)
      simp [unbumpRow, hby, ih']
lemma i6 {x : ℕ} {r : List ℕ} (hr : r.Pairwise (· < ·))
 (h : (bR x r).2 = none) :
 (bR x r).1 = r ++ [x] := by
 induction r with
 | nil => simp [bR]
 | cons a as ih =>
  unfold bR at h ⊢
  by_cases hxa : x < a
  · simp [hxa] at h
  · simp only [iN hxa] at h ⊢
    cases hb : bR x as with
    | mk as' out =>
     rw [hb] at h
     have := ih (lPC.mp hr).2 (by rw [hb]; exact h)
     rw [hb] at this; simpa using this
lemma i7 {x : ℕ} {t : List (List ℕ)}
 (hr : ∀ r ∈ t, r.Pairwise (· < ·)) (hne : ∀ r ∈ t, r ≠ []) :
 removeTab (iT x t).2 (iT x t).1 = (t, x) := by
 induction t generalizing x with
 | nil => simp [iT, removeTab]
 | cons r rs ih =>
  have hrr := hr r (mS ..)
  have hrrs := fun r' h => hr r' (mC r h)
  have hne_r := hne r (mS ..)
  have hne_rs := fun r' h => hne r' (mC r h)
  unfold iT
  cases h : bR x r with
  | mk r' o =>
   cases o with
   | none =>
    have h1 : r' = r ++ [x] := by
     have := i6 hrr (by rw [h])
     rwa [h] at this
    subst h1
    cases r with
    | nil => exact absurd rfl hne_r
    | cons a as =>
     simp only [removeTab]
     have hne_a : as ++ [x] ≠ [] := append_ne_nil_of_right_ne_nil as (cons_ne_nil x [])
     have hd : (a :: as ++ [x]).dropLast = a :: as := by
      rw [cons_append, dropLast_cons_of_ne_nil hne_a, dropLast_concat]
     have hl : (a :: as ++ [x]).getLast? = some x := by
      rw [cons_append, getLast?_cons_of_ne_nil hne_a, getLast?_concat]
     rw [hd, hl]
   | some y =>
    simp only []
    have hrec := ih hrrs hne_rs (x := y)
    simp only [removeTab, hrec]
    have hunb := i5 hrr h
    simp [hunb]
lemma i8 {α β : Type*} (l : List (List α)) (f : α → β) :
 (l.map (map f)).flatten = l.flatten.map f := by
 induction l with
 | nil => rfl
 | cons r rs ih => simp only [List.map_cons, fC, map_append, ih]
lemma i9 {t : List (List ℕ)} (ht : ValidTab t) :
 (t.map length).SortedGE ∧ ∀ x ∈ t.map length, 0 < x := by
 refine ⟨?_, ?_⟩
 · intro i j hij
   have hstep : ∀ a b (hab : a ≤ b) (hb : b < t.length),
    (t[b]'hb).length ≤ (t[a]'(lt_of_le_of_lt hab hb)).length := by
    intro a b hab
    induction b with
    | zero =>
     intro hb; have : a = 0 := by omega
     subst this; exact le_rfl
    | succ b' ih =>
     intro hb
     by_cases he : a = b' + 1
     · subst he; exact le_rfl
     · have h1 := ih (by omega) (by omega)
       have h2 := ht.len_anti b' hb
       omega
   simpa [get_eq_getElem, getElem_map] using
    hstep i.1 j.1 hij (by simpa using j.2)
 · intro x hx
   obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
   exact lP (ht.nonempty r hr)
structure TabOf (μ : YD) (A : Finset ℕ) where
 rows : List (List ℕ)
 valid : ValidTab rows
 shape : rows.map length = μ.rowLens
 mem_iff : ∀ z, z ∈ rows.flatten ↔ z ∈ A
lemma TabOf.ext {μ : YD} {A : Finset ℕ} {t1 t2 : TabOf μ A}
 (h : t1.rows = t2.rows) : t1 = t2 := by
 cases t1; cases t2; simp only [TabOf.mk.injEq]; exact h
instance (μ : YD) (A : Finset ℕ) : Fintype (TabOf μ A) := by
 classical
 have hl : ∀ t : TabOf μ A, t.rows.length = μ.rowLens.length := fun t => by
  have := cA length t.shape; simpa using this
 let enc : TabOf μ A → (Fin μ.rowLens.length → Finset A) := fun t i =>
  (t.rows[i.1]'(by rw [hl t]; exact i.2)).toFinset.subtype (· ∈ A)
 refine Fintype.ofInjective enc ?_
 intro t1 t2 h; apply TabOf.ext
 refine ext_getElem ((hl t1).trans (hl t2).symm) fun i h1 h2 => ?_
 have hfs : enc t1 ⟨i, by rw [← hl t1]; exact h1⟩ = enc t2 ⟨i, by rw [← hl t1]; exact h1⟩ := cG h _
 have hmem : ∀ z, z ∈ t1.rows[i]'h1 ↔ z ∈ t2.rows[i]'h2 := fun z => by
  constructor
  · intro hz
    have hzA : z ∈ A := (t1.mem_iff z).mp (mFN.mpr ⟨_, gEM h1, hz⟩)
    have h1' : (⟨z, hzA⟩ : A) ∈ enc t1 ⟨i, by rw [← hl t1]; exact h1⟩ := by
     simpa [enc, mem_subtype, mem_toFinset] using hz
    rw [hfs] at h1'; simpa [enc, mem_subtype, mem_toFinset] using h1'
  · intro hz
    have hzA : z ∈ A := (t2.mem_iff z).mp (mFN.mpr ⟨_, gEM h2, hz⟩)
    have h2' : (⟨z, hzA⟩ : A) ∈ enc t2 ⟨i, by rw [← hl t1]; exact h1⟩ := by
     simpa [enc, mem_subtype, mem_toFinset] using hz
    rw [← hfs] at h2'; simpa [enc, mem_subtype, mem_toFinset] using h2'
 exact Pairwise.eq_of_mem_iff
  (t1.valid.row_strict _ (gEM h1))
  (t2.valid.row_strict _ (gEM h2)) hmem
abbrev PO (d : ℕ) : Type := {μ : YD // μ.card = d}
lemma j2 (m : ℕ) (f : ℕ → ℕ) :
 ((List.range m).map f).sum = ∑ i ∈ fRg m, f i := by
 induction m with
 | zero => simp
 | succ m ih => rw [range_succ, map_append, sum_append, List.map_singleton,
  List.sum_singleton, ih, Finset.sum_range_succ]
lemma j3 (μ : YD) : μ.card = μ.rowLens.sum := by
 change μ.cells.card = ((List.range (μ.colLen 0)).map μ.rowLen).sum; rw [j2]
 have hpart : μ.cells = (fRg (μ.colLen 0)).biUnion (fun i => μ.row i) := by
  ext ⟨i, j⟩; simp only [mem_biUnion, mRg, YoungDiagram.mem_row_iff]
  constructor
  · intro h
    have h0 : (i, 0) ∈ μ := μ.up_left_mem le_rfl (zero_le j) h
    exact ⟨i, μ.mem_iff_lt_colLen.mp h0, h, rfl⟩
  · rintro ⟨_, _, h, _⟩; exact h
 rw [hpart, card_biUnion]
 · refine sc fun i _ => μ.rowLen_eq_card.symm
 · intro i _ j _ hij
   exact disjoint_left.mpr fun c h1 h2 =>
    hij (((YoungDiagram.mem_row_iff.mp h1).2).symm.trans (YoungDiagram.mem_row_iff.mp h2).2)
instance (d : ℕ) : Fintype (PO d) := by
 classical
 have hbd : ∀ μ : PO d, ∀ r, μ.1.rowLen r < d + 1 := fun μ r => by
  rw [μ.1.rowLen_eq_card]
  have hle : (μ.1.row r).card ≤ μ.1.cells.card :=
   card_le_card (fun c hc => (YoungDiagram.mem_row_iff.mp hc).1)
  have : μ.1.cells.card = d := μ.2
  omega
 refine Fintype.ofInjective (fun μ : PO d =>
  (fun i : Fin d => (⟨μ.1.rowLen i.1, hbd μ i.1⟩ : Fin (d + 1)))) ?_
 intro μ1 μ2 h
 apply sE; ext ⟨i, j⟩
 have hge : ∀ μ : PO d, ∀ r ≥ d, μ.1.rowLen r = 0 := fun μ r hr => by
  by_contra hne
  have hpos : 0 < μ.1.rowLen r := Nat.pos_of_ne_zero hne
  have hc : r + 1 ≤ μ.1.colLen 0 := μ.1.mem_iff_lt_colLen.mp (μ.1.mem_iff_lt_rowLen.mpr hpos)
  have hsub : (fRg (r + 1)).image (fun k => (k, 0)) ⊆ μ.1.cells := by
   intro c hc'
   obtain ⟨k, hk, rfl⟩ := mem_image.mp hc'
   exact μ.1.mem_iff_lt_colLen.mpr (lLL (mRg.mp hk) hc)
  have hle := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).1), card_range] at hle
  have : μ.1.cells.card = d := μ.2
  omega
 have hrl : μ1.1.rowLen i = μ2.1.rowLen i := by
  by_cases hi : i < d
  · exact cA Fin.val (cG h ⟨i, hi⟩)
  · rw [hge μ1 i (by omega), hge μ2 i (by omega)]
 exact μ1.1.mem_iff_lt_rowLen.trans (by rw [hrl]; exact μ2.1.mem_iff_lt_rowLen.symm)
lemma j4 (l : List ℕ) (k : ℕ) (hk : k < l.length) :
 (l.set k (l[k]'hk + 1)).sum = l.sum + 1 := by
 induction l generalizing k with
 | nil => simp at hk
 | cons a as ih =>
  cases k with
  | zero => simp; omega
  | succ k' => simp [ih k' (by simpa using hk)]; omega
def Covers (μ ν : YD) : Prop := μ ≤ ν ∧ ν.card = μ.card + 1
lemma j5 {ν : YD} {ls : List ℕ}
 (hls : ls.SortedGE) (heq : ls = ν.rowLens) :
 oRL ls hls = ν := by
 ext ⟨i, j⟩; change (i, j) ∈ oRL ls hls ↔ (i, j) ∈ ν; rw [YoungDiagram.mem_ofRowLens]
 constructor
 · rintro ⟨hi, hj⟩
   have hi' : i < ν.rowLens.length := by rwa [← heq]
   have hg := cA (fun l => l[i]?) heq
   rw [getElem?_eq_getElem hi, getElem?_eq_getElem hi', gRL] at hg
   exact ν.mem_iff_lt_rowLen.mpr (by rw [← Option.some.inj hg]; exact hj)
 · intro hij
   have hi' : i < ν.rowLens.length := by
    rw [YoungDiagram.length_rowLens]
    exact ν.mem_iff_lt_colLen.mp (ν.up_left_mem le_rfl (zero_le j) hij)
   have hi : i < ls.length := by rwa [heq]
   refine ⟨hi, ?_⟩
   have hg := cA (fun l => l[i]?) heq
   rw [getElem?_eq_getElem hi, getElem?_eq_getElem hi', gRL] at hg
   rw [Option.some.inj hg]; exact ν.mem_iff_lt_rowLen.mp hij
lemma cUC {μ ν : YD} :
 Covers μ ν ↔ ∃ k, (k < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set k (μ.rowLen k + 1)) ∨
  (k = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1]) := by
 constructor
 · rintro ⟨hle, hcard⟩
   have hsd : (ν.cells \ μ.cells).card = 1 := by
    rw [cD hle]
    have : ν.cells.card = μ.cells.card + 1 := hcard
    omega
   obtain ⟨⟨r, c⟩, hrc⟩ := card_eq_one.mp hsd
   have hmem_sdiff : (r, c) ∈ ν.cells \ μ.cells := hrc ▸ Finset.mem_singleton_self _
   have hνrc : (r, c) ∈ ν := (sD hmem_sdiff).1
   have hμrc : (r, c) ∉ μ := (sD hmem_sdiff).2
   have huniq : ∀ p, p ∈ ν → p ∉ μ → p = (r, c) := fun p hp1 hp2 =>
    fMS.mp (hrc ▸ sI ⟨hp1, hp2⟩)
   have hrow_eq : ∀ i, i ≠ r → ν.rowLen i = μ.rowLen i := fun i hir => by
    have hsub : μ.row i = ν.row i := by
     ext ⟨a, b⟩; simp only [YoungDiagram.mem_row_iff]
     constructor
     · rintro ⟨h1, rfl⟩; exact ⟨hle h1, rfl⟩
     · rintro ⟨h1, rfl⟩; exact ⟨by_contra fun hn => hir (Prod.mk.inj (huniq _ h1 hn)).1, rfl⟩
    rw [μ.rowLen_eq_card, ν.rowLen_eq_card, hsub]
   have hc_eq : c = μ.rowLen r := by
    have hge : μ.rowLen r ≤ c := le_of_not_lt (fun hlt => hμrc (μ.mem_iff_lt_rowLen.mpr hlt))
    by_contra hne
    have hlt : μ.rowLen r < c := lLE hge (Ne.symm hne)
    have hmem2 : (r, μ.rowLen r) ∈ ν := ν.up_left_mem le_rfl (le_of_lt hlt) hνrc
    have hnot2 : (r, μ.rowLen r) ∉ μ := fun h => lt_irrefl _ (μ.mem_iff_lt_rowLen.mp h)
    exact hne (Prod.mk.inj (huniq _ hmem2 hnot2)).2.symm
   have hνr : ν.rowLen r = μ.rowLen r + 1 := by
    have hlt : μ.rowLen r < ν.rowLen r := ν.mem_iff_lt_rowLen.mp (hc_eq ▸ hνrc)
    by_contra hne
    have hmem2 : (r, μ.rowLen r + 1) ∈ ν := ν.mem_iff_lt_rowLen.mpr (by omega)
    have hnot2 : (r, μ.rowLen r + 1) ∉ μ := fun h => by
     have := μ.mem_iff_lt_rowLen.mp h; omega
    have := (Prod.mk.inj (huniq _ hmem2 hnot2)).2
    omega
   have hr_le : r ≤ μ.colLen 0 := by
    by_contra hgt
    have hmem2 : (μ.colLen 0, 0) ∈ ν := ν.up_left_mem (by omega) (zero_le c) hνrc
    have hnot2 : (μ.colLen 0, 0) ∉ μ := fun h => lt_irrefl _ (μ.mem_iff_lt_colLen.mp h)
    have := (Prod.mk.inj (huniq _ hmem2 hnot2)).1
    omega
   refine ⟨r, ?_⟩
   by_cases hrl : r < μ.colLen 0
   · left
     refine ⟨by simpa using hrl, ?_⟩
     have hcol_eq : ν.colLen 0 = μ.colLen 0 := by
      apply le_antisymm
      · by_contra hgt
        have hmem : (μ.colLen 0, 0) ∈ ν := ν.mem_iff_lt_colLen.mpr (by omega)
        have hnot : (μ.colLen 0, 0) ∉ μ := fun h => lt_irrefl _ (μ.mem_iff_lt_colLen.mp h)
        have := (Prod.mk.inj (huniq _ hmem hnot)).1
        omega
      · exact Nat.find_mono fun i hi h => hi (hle h)
     refine ext_getElem (by simp [hcol_eq]) fun i h1 h2 => ?_
     rw [gRL]
     by_cases hir : i = r
     · subst hir; simp [hνr]
     · rw [hrow_eq i hir, gSN (Ne.symm hir), gRL]
   · right
     have hr_eq : r = μ.colLen 0 := by omega
     subst hr_eq
     have hμr0 : μ.rowLen (μ.colLen 0) = 0 := by
      by_contra hne
      have : (μ.colLen 0, 0) ∈ μ := μ.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      exact lt_irrefl _ (μ.mem_iff_lt_colLen.mp this)
     have hνr1 : ν.rowLen (μ.colLen 0) = 1 := by rw [hνr, hμr0]
     have hcol_eq : ν.colLen 0 = μ.colLen 0 + 1 := by
      have hge : μ.colLen 0 + 1 ≤ ν.colLen 0 :=
       ν.mem_iff_lt_colLen.mp (ν.mem_iff_lt_rowLen.mpr (by omega))
      by_contra hne
      have hmem : (μ.colLen 0 + 1, 0) ∈ ν := ν.mem_iff_lt_colLen.mpr (by omega)
      have hnot : (μ.colLen 0 + 1, 0) ∉ μ := fun h => by
       have := μ.mem_iff_lt_colLen.mp h; omega
      have := (Prod.mk.inj (huniq _ hmem hnot)).1
      omega
     refine ⟨by simp, ext_getElem (by simp [hcol_eq]) fun i h1 h2 => ?_⟩
     rw [gRL]
     by_cases hi : i < μ.colLen 0
     · rw [hrow_eq i (by omega), gAL (by simpa using hi), gRL]
     · have hie : i = μ.colLen 0 := by simp [hcol_eq] at h1; omega
       subst hie; rw [hνr1, getElem_append_right (by simp)]
       simp
 · rintro ⟨k, ⟨hk, hset⟩ | ⟨hk, happ⟩⟩
   · have hle : μ ≤ ν := by
      intro ⟨i, j⟩ hij
      have hi : i < μ.rowLens.length := by
       rw [YoungDiagram.length_rowLens]
       exact μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (zero_le j) hij)
      have hj : j < μ.rowLen i := μ.mem_iff_lt_rowLen.mp hij
      have hiν : i < ν.rowLens.length := by rw [hset]; simpa using hi
      have hltν : j < ν.rowLens[i]'hiν := by
       have hg := cA (fun l => l[i]?) hset
       rw [getElem?_eq_getElem hiν] at hg
       by_cases hik : i = k
       · subst hik; rw [getElem?_set_self hi] at hg
         have := Option.some.inj hg; omega
       · rw [getElem?_set_ne (Ne.symm hik), getElem?_eq_getElem hi, gRL] at hg
         have he := Option.some.inj hg
         have hgr : ν.rowLens[i]'hiν = ν.rowLen i := gRL
         have hgm : μ.rowLens[i]'hi = μ.rowLen i := gRL
         rw [hgr, he, hgm]; exact hj
      rw [gRL] at hltν; exact ν.mem_iff_lt_rowLen.mpr hltν
     refine ⟨hle, ?_⟩
     rw [j3 μ, j3 ν, hset]; simpa [gRL] using j4 μ.rowLens k hk
   · have hle : μ ≤ ν := by
      intro ⟨i, j⟩ hij
      have hi : i < μ.rowLens.length := by
       rw [YoungDiagram.length_rowLens]
       exact μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (zero_le j) hij)
      have hj : j < μ.rowLen i := μ.mem_iff_lt_rowLen.mp hij
      have hiν : i < ν.rowLens.length := by rw [happ, lAp]; omega
      have hg := cA (fun l => l[i]?) happ
      rw [getElem?_eq_getElem hiν, getElem?_append_left hi, getElem?_eq_getElem hi, gRL, gRL] at hg
      exact ν.mem_iff_lt_rowLen.mpr (by rw [Option.some.inj hg]; exact hj)
     refine ⟨hle, ?_⟩
     rw [j3 μ, j3 ν, happ, sum_append, List.sum_singleton]
lemma j6 {μ ν : YD} {k₁ k₂ : ℕ}
 (h1 : (k₁ < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set k₁ (μ.rowLen k₁ + 1)) ∨
  (k₁ = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1]))
 (h2 : (k₂ < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set k₂ (μ.rowLen k₂ + 1)) ∨
  (k₂ = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1])) :
 k₁ = k₂ := by
 rcases h1 with ⟨hk1, hs1⟩ | ⟨hk1, ha1⟩ <;> rcases h2 with ⟨hk2, hs2⟩ | ⟨hk2, ha2⟩
 · by_contra hne
   have hget := cA (fun l => l[k₁]?) (hs1.symm.trans hs2)
   rw [getElem?_set_self hk1, getElem?_set_ne (Ne.symm hne), getElem?_eq_getElem hk1, gRL] at hget
   exact absurd (Option.some.inj hget) (by omega)
 · have hl := cA length (hs1.symm.trans ha2); simp at hl
 · have hl := cA length (ha1.symm.trans hs2); simp at hl
 · exact hk1.trans hk2.symm
lemma j7 {μ : YD} {A : Finset ℕ} {y : ℕ}
 (t : TabOf μ (A.erase y)) :
 let res := iT y t.rows
 have hy_not : y ∉ t.rows.flatten := fun hm =>
  (mem_erase.mp ((t.mem_iff y).mp hm)).1 rfl
 have hval := h6 t.valid hy_not
 have hrl := i9 hval
 let ν := oRL (res.1.map length) hrl.1
 Covers μ ν ∧
 ((res.2 < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set res.2 (μ.rowLen res.2 + 1)) ∨
  (res.2 = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1])) := by
 intro res hy_not hval hrl ν
 have hsh := h8 t.valid hy_not
 have hν_rl : ν.rowLens = res.1.map length := YoungDiagram.rowLens_ofRowLens_eq_self hrl.2
 have hl : t.rows.length = μ.rowLens.length := by
  have := cA length t.shape; simpa using this
 have hspec : (res.2 < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set res.2 (μ.rowLen res.2 + 1)) ∨
  (res.2 = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1]) := by
  by_cases hkeq : res.2 = t.rows.length
  · right
    refine ⟨hkeq.trans hl, ?_⟩
    rw [hν_rl, hsh.2.1 hkeq, t.shape]
  · left
    have hklt : res.2 < t.rows.length := lLE hsh.1 hkeq
    refine ⟨by omega, ?_⟩
    rw [hν_rl, (hsh.2.2 hklt).2, t.shape]; congr 1
    have hget := cA (fun l => l[res.2]?) t.shape
    rw [getElem?_map, getElem?_eq_getElem hklt,
     getElem?_eq_getElem (by omega : res.2 < μ.rowLens.length),
     gRL] at hget
    exact cA (· + 1) (Option.some.inj hget)
 exact ⟨cUC.mpr ⟨res.2, hspec⟩, hspec⟩
lemma j8 {μ ν : YD} {A : Finset ℕ} {k : ℕ}
 (t' : TabOf ν A)
 (hk_spec : (k < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set k (μ.rowLen k + 1)) ∨
  (k = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1])) :
 IsRemovableRow t'.rows k := by
 have hl' : t'.rows.length = ν.rowLens.length := by
  have := cA length t'.shape; simpa using this
 rcases hk_spec with ⟨hk, hs⟩ | ⟨hk, ha⟩
 · have hk' : k < ν.rowLens.length := by rw [hs, lSt]; exact hk
   refine ⟨by omega, fun hk1 => ?_⟩
   have h1 : (t'.rows[k]'(by omega)).length = μ.rowLen k + 1 := by
    have := cA (fun l => l[k]?) (t'.shape.trans hs)
    rw [getElem?_map, getElem?_eq_getElem (by omega : k < t'.rows.length),
     getElem?_set_self hk] at this
    exact Option.some.inj this
   have hk1_μ : k + 1 < μ.rowLens.length := by
    have : k + 1 < ν.rowLens.length := by omega
    rw [hs, lSt] at this; exact this
   have h2 : (t'.rows[k + 1]'hk1).length = μ.rowLen (k + 1) := by
    have hne : k ≠ k + 1 := by omega
    have := cA (fun l => l[k + 1]?) (t'.shape.trans hs)
    rw [getElem?_map, getElem?_eq_getElem hk1, getElem?_set_ne hne,
     getElem?_eq_getElem hk1_μ, gRL] at this
    exact Option.some.inj this
   have hanti := μ.rowLen_anti k (k + 1) (Nat.le_succ _)
   omega
 · have hlenν : ν.rowLens.length = k + 1 := by rw [ha, lAp]; simp [hk]
   exact ⟨by omega, fun hk1 => by omega⟩
lemma j9 {μ ν : YD} {A : Finset ℕ} {k : ℕ}
 (t' : TabOf ν A)
 (hk_spec : (k < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set k (μ.rowLen k + 1)) ∨
  (k = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1])) :
 (removeTab k t'.rows).1.map length = μ.rowLens := by
 have hrs := i4 t'.valid (j8 t' hk_spec)
 have hl' : t'.rows.length = ν.rowLens.length := by
  have := cA length t'.shape; simpa using this
 rcases hk_spec with ⟨hk, hs⟩ | ⟨hk, ha⟩
 · have hk' : k < ν.rowLens.length := by rw [hs, lSt]; exact hk
   have htk : (t'.rows[k]'(by omega)).length = μ.rowLen k + 1 := by
    have := cA (fun l => l[k]?) (t'.shape.trans hs)
    rw [getElem?_map, getElem?_eq_getElem (by omega : k < t'.rows.length),
     getElem?_set_self hk] at this
    exact Option.some.inj this
   have hpos_k : 0 < μ.rowLen k := by
    have := μ.pos_of_mem_rowLens (μ.rowLens[k]'hk) (gEM hk)
    rwa [gRL] at this
   have hgt : (t'.rows[k]'(by omega)).length > 1 := by omega
   have h2 := hrs.2.2.2.2.2 hgt
   have h3 : t'.rows.map length = μ.rowLens.set k (μ.rowLen k + 1) := t'.shape.trans hs
   rw [h2, h3, htk, Nat.add_sub_cancel, set_set]
   refine ext_getElem (by simp) fun i h1 h2' => ?_
   by_cases hik : i = k
   · subst hik; simp [gRL]
   · exact gSN (Ne.symm hik) _
 · have hlenν : ν.rowLens.length = k + 1 := by rw [ha, lAp]; simp [hk]
   have htk : (t'.rows[k]'(by omega)).length = 1 := by
    have := cA (fun l => l[k]?) (t'.shape.trans ha)
    rw [getElem?_map, getElem?_eq_getElem (by omega : k < t'.rows.length),
     getElem?_append_right (by omega)] at this
    simpa [hk] using this
   rw [hrs.2.2.2.2.1 ⟨by omega, htk⟩, t'.shape, ha, dropLast_concat]
def k0 (μ : YD) (A : Finset ℕ)
 (p : Σ y : A, TabOf μ (A.erase y.1)) :
 Σ ν : {ν : YD // Covers μ ν}, TabOf ν.1 A :=
 have hy_not : p.1.1 ∉ p.2.rows.flatten := fun hm =>
  (mem_erase.mp ((p.2.mem_iff p.1.1).mp hm)).1 rfl
 have hval := h6 p.2.valid hy_not
 have hrl := i9 hval
 let ν := oRL ((iT p.1.1 p.2.rows).1.map length) hrl.1
 have hν_rl : ν.rowLens = (iT p.1.1 p.2.rows).1.map length :=
  YoungDiagram.rowLens_ofRowLens_eq_self (hw := hrl.1) hrl.2
 have hmem : ∀ z, z ∈ (iT p.1.1 p.2.rows).1.flatten ↔ z ∈ A := fun z => by
  rw [h7 p.2.valid hy_not z, p.2.mem_iff z]
  constructor
  · rintro (rfl | hz); exact p.1.2; exact (mem_erase.mp hz).2
  · intro hz
    by_cases hzy : z = p.1.1
    · exact inl hzy
    · exact inr (mem_erase.mpr ⟨hzy, hz⟩)
 ⟨⟨ν, (j7 p.2).1⟩, ⟨(iT p.1.1 p.2.rows).1, hval, hν_rl.symm, hmem⟩⟩
lemma k1 (μ : YD) (A : Finset ℕ)
 (p : Σ y : A, TabOf μ (A.erase y.1)) :
 (k0 μ A p).2.rows = (iT p.1.1 p.2.rows).1 := rfl
def k2 (μ : YD) (A : Finset ℕ)
 (q : Σ ν : {ν : YD // Covers μ ν}, TabOf ν.1 A) :
 Σ y : A, TabOf μ (A.erase y.1) :=
 let k := Cc (cUC.mp q.1.2)
 have hk_spec := Cs (cUC.mp q.1.2)
 have hrs := i4 q.2.valid (j8 q.2 hk_spec)
 ⟨⟨(removeTab k q.2.rows).2, (q.2.mem_iff _).mp hrs.2.1⟩,
  ⟨(removeTab k q.2.rows).1, hrs.1, j9 q.2 hk_spec,
   fun z => by rw [hrs.2.2.1 z, q.2.mem_iff z, mem_erase, and_comm]⟩⟩
lemma k3 {μ : YD} {A : Finset ℕ}
 {a b : ℕ} {ha : a ∈ A} {hb : b ∈ A}
 {t1 : TabOf μ (A.erase a)} {t2 : TabOf μ (A.erase b)}
 (hab : a = b) (hr : t1.rows = t2.rows) :
 (⟨⟨a, ha⟩, t1⟩ : Σ x : A, TabOf μ (A.erase x.1)) = ⟨⟨b, hb⟩, t2⟩ := by
 subst hab; exact Sigma.ext rfl (heq_of_eq (TabOf.ext hr))
lemma k4 {μ : YD} {A : Finset ℕ}
 {μ1 μ2 : YD} {h1 : Covers μ μ1} {h2 : Covers μ μ2}
 {s1 : TabOf μ1 A} {s2 : TabOf μ2 A}
 (hμ : μ1 = μ2) (hr : s1.rows = s2.rows) :
 (⟨⟨μ1, h1⟩, s1⟩ : Σ ν' : {ν' : YD // Covers μ ν'}, TabOf ν'.1 A) =
 ⟨⟨μ2, h2⟩, s2⟩ := by
 subst hμ; exact Sigma.ext rfl (heq_of_eq (TabOf.ext hr))
def k5 (μ : YD) (A : Finset ℕ) :
 (Σ y : A, TabOf μ (A.erase y.1)) ≃ (Σ ν : {ν : YD // Covers μ ν}, TabOf ν.1 A) where
 toFun := k0 μ A
 invFun := k2 μ A
 left_inv p := by
  obtain ⟨⟨y, hy⟩, t⟩ := p
  have hcov_spec := j7 t
  have hk_eq : Cc (cUC.mp hcov_spec.1) = (iT y t.rows).2 := j6 (Cs (cUC.mp hcov_spec.1))
    hcov_spec.2
  have hinv : removeTab (iT y t.rows).2 (iT y t.rows).1 = (t.rows, y) :=
   i7 t.valid.row_strict t.valid.nonempty
  apply k3
  · change (removeTab (Cc (cUC.mp (k0 μ A ⟨⟨y, hy⟩, t⟩).1.2))
     (k0 μ A ⟨⟨y, hy⟩, t⟩).2.rows).2 = y
    rw [k1]
    have hk_eq' : Cc (cUC.mp (k0 μ A ⟨⟨y, hy⟩, t⟩).1.2) = (iT y t.rows).2 := hk_eq
    rw [hk_eq', hinv]
  · change (removeTab (Cc (cUC.mp (k0 μ A ⟨⟨y, hy⟩, t⟩).1.2))
     (k0 μ A ⟨⟨y, hy⟩, t⟩).2.rows).1 = t.rows
    rw [k1]
    have hk_eq' : Cc (cUC.mp (k0 μ A ⟨⟨y, hy⟩, t⟩).1.2) = (iT y t.rows).2 := hk_eq
    rw [hk_eq', hinv]
 right_inv q := by
  obtain ⟨⟨ν, hcov⟩, t'⟩ := q
  set k := Cc (cUC.mp hcov)
  have hk_spec := Cs (cUC.mp hcov)
  have hinv : iT (removeTab k t'.rows).2 (removeTab k t'.rows).1 = (t'.rows, k) :=
   (i4 t'.valid (j8 t' hk_spec)).2.2.2.1
  apply k4
  · apply j5
    change ((iT (removeTab k t'.rows).2 (removeTab k t'.rows).1).1).map length = _
    rw [hinv, t'.shape]
  · change (iT (removeTab k t'.rows).2 (removeTab k t'.rows).1).1 = t'.rows; rw [hinv]
def mapTab {C D : Finset ℕ} (φ : C ≃o D) (t : List (List ℕ)) : List (List ℕ) :=
 open Classical in
 t.map (fun r => r.map (fun x => if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x))
lemma k6 {C D : Finset ℕ} (φ : C ≃o D) {t : List (List ℕ)}
 (ht : ValidTab t) (hm : ∀ z, z ∈ t.flatten ↔ z ∈ C) :
 ValidTab (mapTab φ t) := by
 classical
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 · intro r hr; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr; simpa using ht.nonempty s hs
 · intro r hr; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
   refine pairwise_map.mpr (Pairwise.imp_of_mem ?_ (ht.row_strict s hs))
   intro a b ha hb hab
   have ha' := (hm a).mp (mFN.mpr ⟨s, hs, ha⟩)
   have hb' := (hm b).mp (mFN.mpr ⟨s, hs, hb⟩)
   simp only [dif_pos ha', dif_pos hb']; exact φ.strictMono hab
 · intro i hi; simp only [mapTab, length_map, getElem_map] at hi ⊢; exact ht.len_anti i hi
 · intro i hi j hj; simp only [mapTab, length_map, getElem_map] at hi hj ⊢
   have ha' := (hm (t[i][j]'(lLL hj (ht.len_anti i hi)))).mp
    (mFN.mpr ⟨t[i]'(by omega), gEM (by omega), gEM _⟩)
   have hb' := (hm (t[i + 1][j]'hj)).mp
    (mFN.mpr ⟨t[i + 1]'hi, gEM hi, gEM hj⟩)
   simp only [dif_pos ha', dif_pos hb']; exact φ.strictMono (ht.col_strict i hi j hj)
 · have hfl := i8 t (fun x => if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x)
   change (t.map (map (fun x => if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x))).flatten.Nodup; rw [hfl]
   exact Nodup.map_on (fun a ha b hb he => by
    have ha' := (hm a).mp ha; have hb' := (hm b).mp hb
    simp only [dif_pos ha', dif_pos hb'] at he
    exact cA Subtype.val (φ.injective (sE he))) ht.nodup
lemma k7 {C D : Finset ℕ} (φ : C ≃o D) {t : List (List ℕ)}
 (hm : ∀ z, z ∈ t.flatten ↔ z ∈ C) (z : ℕ) :
 z ∈ (mapTab φ t).flatten ↔ z ∈ D := by
 classical
 have hfl : (mapTab φ t).flatten =
  t.flatten.map (fun x => if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x) :=
  i8 t _
 rw [hfl, List.mem_map]
 constructor
 · rintro ⟨a, ha, rfl⟩
   have ha' := (hm a).mp ha
   simp only [dif_pos ha']; exact (φ ⟨a, ha'⟩).2
 · intro hz; exact ⟨(φ.symm ⟨z, hz⟩).1, (hm _).mpr (φ.symm ⟨z, hz⟩).2, by simp [(φ.symm ⟨z, hz⟩).2]⟩
lemma k8 {C D : Finset ℕ} (φ : C ≃o D) {t : List (List ℕ)}
 (hm : ∀ z, z ∈ t.flatten ↔ z ∈ C) :
 mapTab φ.symm (mapTab φ t) = t := by
 classical
 dsimp [mapTab]; simp only [List.map_map, comp_def]
 have hrow : ∀ r : List ℕ, (∀ x ∈ r, x ∈ C) →
  r.map (fun x => if hy : (if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x) ∈ D then
   (φ.symm ⟨if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x, hy⟩).1
   else if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x) = r := by
  intro r hr
  induction r with
  | nil => rfl
  | cons a as ih =>
   have ha := hr a (mS ..)
   simp only [List.map_cons, dif_pos ha, dif_pos (φ ⟨a, ha⟩).2,
    Subtype.coe_eta, OrderIso.symm_apply_apply,
    ih (fun x hx => hr x (mC a hx))]
 have hgen : ∀ l : List (List ℕ), (∀ z ∈ l.flatten, z ∈ C) →
  l.map (fun r => r.map (fun x => if hy : (if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x) ∈ D then
   (φ.symm ⟨if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x, hy⟩).1
   else if hx : x ∈ C then (φ ⟨x, hx⟩).1 else x)) = l := by
  intro l hl
  induction l with
  | nil => rfl
  | cons r rs ih =>
   simp only [List.map_cons]; congr 1
   · exact hrow r fun x hx => hl x (by rw [fC, mAp]; exact inl hx)
   · exact ih fun x hx => hl x (by rw [fC, mAp]; exact inr hx)
 exact hgen t fun z hz => (hm z).mp hz
lemma k9 (μ : YD) {A B : Finset ℕ} (e : A ≃o B) :
 Fintype.card (TabOf μ A) = Fintype.card (TabOf μ B) :=
 Fintype.card_congr
  { toFun := fun t => ⟨mapTab e t.rows, k6 e t.valid t.mem_iff,
     by simpa [mapTab, comp_def] using t.shape, k7 e t.mem_iff⟩
    invFun := fun t => ⟨mapTab e.symm t.rows, k6 e.symm t.valid t.mem_iff,
     by simpa [mapTab, comp_def] using t.shape, k7 e.symm t.mem_iff⟩
    left_inv := fun t => TabOf.ext (k8 e t.mem_iff)
    right_inv := fun t => TabOf.ext (k8 e.symm t.mem_iff) }
def sTC (μ : YD) : ℕ := Fintype.card (TabOf μ (fRg μ.card))
lemma l0 {d : ℕ} (μ : YD) (hμ : μ.card = d) :
 (d + 1) * sTC μ =
  open Classical in
  ∑ ν ∈ univ.filter (fun ν : PO (d + 1) => μ ≤ ν.1), sTC ν.1 := by
 classical
 have : Fintype {ν : YD // Covers μ ν} := Fintype.ofInjective (fun ν : {ν : YD // Covers μ ν} =>
   (⟨ν.1, ν.2.2.trans (by rw [hμ])⟩ : PO (d + 1)))
   (fun a b h => sE (cA (fun x : PO (d + 1) => x.1) h))
 have heq := Fintype.card_congr (k5 μ (fRg (d + 1)))
 rw [Fintype.card_sigma, Fintype.card_sigma] at heq
 have hlhs : ∑ y : fRg (d + 1), Fintype.card (TabOf μ ((fRg (d + 1)).erase y.1)) =
  (d + 1) * sTC μ := by
  have hconst : ∀ y : fRg (d + 1),
   Fintype.card (TabOf μ ((fRg (d + 1)).erase y.1)) = sTC μ := fun y => by
   have hcard : ((fRg (d + 1)).erase y.1).card = (fRg μ.card).card := by
    rw [card_erase_of_mem y.2, card_range, card_range, hμ]; omega
   exact k9 μ ((orderIsoOfFin _ hcard).symm.trans
    (orderIsoOfFin (fRg μ.card) rfl))
  simp [hconst, card_range]
 rw [← hlhs, heq]
 exact sum_bij (fun (ν : {ν : YD // Covers μ ν}) _ =>
  (⟨ν.1, ν.2.2.trans (by rw [hμ])⟩ : PO (d + 1)))
  (fun ν _ => fR ⟨mUn _, ν.2.1⟩)
  (fun _ _ _ _ h => sE (cA (fun x : PO (d + 1) => x.1) h))
  (fun ν hν => ⟨⟨ν.1, (fM hν).2, ν.2.trans (by rw [hμ])⟩, mUn _, rfl⟩)
  (fun ν _ => by simp [sTC, ν.2.2, hμ])
def delAtRow (k : ℕ) (t : List (List ℕ)) : List (List ℕ) := if h : k < t.length then
  if (t[k]'h).length = 1 then t.dropLast else t.set k ((t[k]'h).dropLast)
 else t
def addAtRow (d k : ℕ) (s : List (List ℕ)) : List (List ℕ) :=
 if h : k < s.length then s.set k (s[k]'h ++ [d]) else s ++ [[d]]
lemma l1 {k : ℕ} {t : List (List ℕ)} (hk : k < t.length)
 (hl1 : (t[k]'hk).length = 1) : delAtRow k t = t.dropLast := by
 simp [delAtRow, hk, hl1]
lemma l2 {k : ℕ} {t : List (List ℕ)} (hk : k < t.length)
 (hl1 : (t[k]'hk).length ≠ 1) : delAtRow k t = t.set k ((t[k]'hk).dropLast) := by
 simp [delAtRow, hk, hl1]
lemma l3 {d k : ℕ} {s : List (List ℕ)} (hk : k < s.length) :
 addAtRow d k s = s.set k (s[k]'hk ++ [d]) := by
 simp [addAtRow, hk]
lemma l4 {d k : ℕ} {s : List (List ℕ)} (hk : ¬ k < s.length) :
 addAtRow d k s = s ++ [[d]] := by
 simp [addAtRow, hk]
lemma l5 {d : ℕ} {ν : YD} (t : TabOf ν (fRg (d + 1)))
 (k : ℕ) (hk : k < t.rows.length) (hdk : d ∈ t.rows[k]'hk) :
 (t.rows[k]'hk).getLast (t.valid.nonempty _ (gEM hk)) = d ∧
 ((t.rows[k]'hk).length = 1 → k = t.rows.length - 1) ∧
 (∀ hk1 : k + 1 < t.rows.length, (t.rows[k + 1]'hk1).length < (t.rows[k]'hk).length) := by
 have hne := t.valid.nonempty _ (gEM hk)
 have hlast_d : (t.rows[k]'hk).getLast hne = d := by
  have hpw := t.valid.row_strict _ (gEM hk)
  have hle : (t.rows[k]'hk).getLast hne ≤ d := Nat.lt_succ_iff.mp (mRg.mp
   ((t.mem_iff _).mp (mFN.mpr ⟨_, gEM hk, getLast_mem hne⟩)))
  obtain ⟨j, hj, hjd⟩ := mIG.mp hdk
  have hge : (t.rows[k]'hk)[j]'hj ≤ (t.rows[k]'hk).getLast hne := by
   rw [getLast_eq_getElem]
   by_cases he : j = (t.rows[k]'hk).length - 1
   · subst he; exact le_rfl
   · exact le_of_lt (pIG.mp hpw j _ hj (by omega) (by omega))
  omega
 refine ⟨hlast_d, fun hl1 => ?_, fun hk1 => ?_⟩
 · by_contra hne'
   have hk1 : k + 1 < t.rows.length := by omega
   have hne1 := t.valid.nonempty _ (gEM hk1)
   have hcol := t.valid.col_strict k hk1 0 (lP hne1)
   have h0 : (t.rows[k]'hk)[0]'(by omega) = d := by
    have := getLast_eq_getElem hne; simp [hl1] at this; exact this.symm.trans hlast_d
   have hbd := mRg.mp ((t.mem_iff (t.rows[k + 1][0]'(lP hne1))).mp
    (mFN.mpr ⟨t.rows[k + 1]'hk1, gEM hk1, gEM _⟩))
   omega
 · by_contra hge
   have hanti := t.valid.len_anti k hk1
   have hpos := lP hne
   have hlt1 : (t.rows[k]'hk).length - 1 < (t.rows[k + 1]'hk1).length := by omega
   have hcol := t.valid.col_strict k hk1 ((t.rows[k]'hk).length - 1) hlt1
   have hl' : (t.rows[k]'hk)[(t.rows[k]'hk).length - 1]'(by omega) = d := by
    rw [← getLast_eq_getElem hne]; exact hlast_d
   have hbd := mRg.mp ((t.mem_iff (t.rows[k + 1][(t.rows[k]'hk).length - 1]'hlt1)).mp
    (mFN.mpr ⟨t.rows[k + 1]'hk1, gEM hk1, gEM hlt1⟩))
   omega
lemma l6 {d : ℕ} {ν : YD} (t : TabOf ν (fRg (d + 1)))
 (k : ℕ) (hk : k < t.rows.length) (hdk : d ∈ t.rows[k]'hk) :
 ValidTab (delAtRow k t.rows) := by
 obtain ⟨_, hk_last1, hk_gt⟩ := l5 t k hk hdk
 have hne_k := t.valid.nonempty _ (gEM hk)
 have hnd_orig := nodup_flatten.mp t.valid.nodup
 by_cases hl1 : (t.rows[k]'hk).length = 1
 · rw [l1 hk hl1]
   refine ⟨?_, ?_, ?_, ?_, ?_⟩
   · intro r hr; exact t.valid.nonempty r (dropLast_subset _ hr)
   · intro r hr; exact t.valid.row_strict r (dropLast_subset _ hr)
   · intro i hi; rw [lDL] at hi
     rw [getElem_dropLast (by omega), getElem_dropLast (by omega)]
     exact t.valid.len_anti i (by omega)
   · intro i hi j hj; rw [lDL] at hi
     have h1 : t.rows.dropLast[i]'(by rw [lDL]; omega) = t.rows[i]'(by omega) := getElem_dropLast _
     have h2 : t.rows.dropLast[i + 1]'(by rw [lDL]; omega) = t.rows[i + 1]'(by omega) :=
      getElem_dropLast _
     simp only [h1, h2] at hj ⊢; exact t.valid.col_strict i (by omega) j hj
   · refine nodup_flatten.mpr
      ⟨fun r hr => (t.valid.row_strict r (dropLast_subset _ hr)).nodup, ?_⟩
     exact Pairwise.sublist (dropLast_sublist _) hnd_orig.2
 · rw [l2 hk hl1]
   refine ⟨?_, ?_, ?_, ?_, ?_⟩
   · intro r hr; obtain ⟨i, hi, rfl⟩ := mIG.mp hr
     by_cases hik : i = k
     · subst hik; rw [gSS]
       have := lP hne_k
       exact ne_nil_of_length_pos (by rw [lDL]; omega)
     · rw [gSN (Ne.symm hik)]; exact t.valid.nonempty _ (gEM (by simpa using hi))
   · intro r hr; obtain ⟨i, hi, rfl⟩ := mIG.mp hr
     by_cases hik : i = k
     · subst hik; rw [gSS]
       exact Pairwise.sublist (dropLast_sublist _)
        (t.valid.row_strict _ (gEM hk))
     · rw [gSN (Ne.symm hik)]; exact t.valid.row_strict _ (gEM (by simpa using hi))
   · intro i hi; rw [lSt] at hi
     by_cases hi1 : i + 1 = k
     · have hgi : (t.rows.set k (t.rows[k]'hk).dropLast)[i]'(by rw [lSt]; omega) =
        t.rows[i]'(by omega) := gSN (show k ≠ i by omega) _
       have hgi1 : (t.rows.set k (t.rows[k]'hk).dropLast)[i + 1]'(by rw [lSt]; omega) =
        (t.rows[k]'hk).dropLast := by subst hi1; exact gSS _
       simp only [hgi, hgi1, lDL]
       have := t.valid.len_anti i hi; subst hi1; omega
     · by_cases hik : i = k
       · subst hik
         rw [gSS, gSN (show i ≠ i + 1 by omega), lDL]
         have := hk_gt (by simpa using hi); omega
       · rw [gSN (Ne.symm hik), gSN (Ne.symm hi1)]; exact t.valid.len_anti i hi
   · intro i hi j hj; rw [lSt] at hi
     by_cases hi1 : i + 1 = k
     · have hgi : (t.rows.set k (t.rows[k]'hk).dropLast)[i]'(by rw [lSt]; omega) =
        t.rows[i]'(by omega) := gSN (show k ≠ i by omega) _
       have hgi1 : (t.rows.set k (t.rows[k]'hk).dropLast)[i + 1]'(by rw [lSt]; omega) =
        (t.rows[k]'hk).dropLast := by subst hi1; exact gSS _
       simp only [hgi, hgi1] at hj ⊢; rw [getElem_dropLast hj]
       have hj' : j < (t.rows[k]'hk).length := by
        have := lDL (xs := t.rows[k]'hk); omega
       have hcs := t.valid.col_strict i hi j (by simpa [hi1] using hj')
       simpa [hi1] using hcs
     · by_cases hik : i = k
       · subst hik
         have hgi : (t.rows.set i (t.rows[i]'hk).dropLast)[i]'(by rw [lSt]; omega) =
          (t.rows[i]'hk).dropLast := gSS _
         have hi' : i + 1 < t.rows.length := by simpa using hi
         have hgi1 : (t.rows.set i (t.rows[i]'hk).dropLast)[i + 1]'(by rw [lSt]; omega) =
          t.rows[i + 1]'hi' := gSN (show i ≠ i + 1 by omega) _
         simp only [hgi, hgi1] at hj ⊢
         have hi' : i + 1 < t.rows.length := by simpa using hi
         have hj_dl : j < (t.rows[i]'hk).dropLast.length := by
          have := hk_gt hi'; rw [lDL]; omega
         rw [getElem_dropLast hj_dl]; exact t.valid.col_strict i hi' j hj
       · have hgi : (t.rows.set k (t.rows[k]'hk).dropLast)[i]'(by rw [lSt]; omega) =
          t.rows[i]'(by omega) := gSN (Ne.symm hik) _
         have hgi1 : (t.rows.set k (t.rows[k]'hk).dropLast)[i + 1]'(by rw [lSt]; omega) =
          t.rows[i + 1]'hi := gSN (Ne.symm hi1) _
         simp only [hgi, hgi1] at hj ⊢; exact t.valid.col_strict i hi j hj
   · refine nodup_flatten.mpr ⟨fun r hr => ?_, ?_⟩
     · obtain ⟨i, hi, rfl⟩ := mIG.mp hr
       by_cases hik : i = k
       · subst hik; rw [gSS]
         exact (Pairwise.sublist (dropLast_sublist _)
          (t.valid.row_strict _ (gEM hk))).nodup
       · rw [gSN (Ne.symm hik)]; exact (t.valid.row_strict _ (gEM (by simpa using hi))).nodup
     · rw [pIG]
       intro i1 i2 h1 h2 hlt a ha1 ha2; rw [lSt] at h1 h2
       have ha1' : a ∈ t.rows[i1]'h1 := by
        by_cases hi1 : i1 = k
        · subst hi1; rw [gSS] at ha1; exact dropLast_subset _ ha1
        · rwa [gSN (Ne.symm hi1)] at ha1
       have ha2' : a ∈ t.rows[i2]'h2 := by
        by_cases hi2 : i2 = k
        · subst hi2; rw [gSS] at ha2; exact dropLast_subset _ ha2
        · rwa [gSN (Ne.symm hi2)] at ha2
       exact pIG.mp hnd_orig.2 i1 i2 h1 h2 hlt ha1' ha2'
lemma l7 {d : ℕ} {ν : YD} (t : TabOf ν (fRg (d + 1)))
 (k : ℕ) (hk : k < t.rows.length) (hdk : d ∈ t.rows[k]'hk) (z : ℕ) :
 z ∈ (delAtRow k t.rows).flatten ↔ z ∈ fRg d := by
 obtain ⟨hlast_d, hk_last1, _⟩ := l5 t k hk hdk
 have hne_k := t.valid.nonempty _ (gEM hk)
 have hnd_orig := nodup_flatten.mp t.valid.nodup
 have hsp_k : t.rows[k]'hk = (t.rows[k]'hk).dropLast ++ [d] := by
  have := (dAG hne_k).symm; rwa [hlast_d] at this
 have hdl_mem : ∀ w, w ∈ (t.rows[k]'hk).dropLast ↔ w ∈ t.rows[k]'hk ∧ w ≠ d := fun w => by
  constructor
  · intro hw; refine ⟨dropLast_subset _ hw, fun he => ?_⟩
    have hnd_k : ((t.rows[k]'hk).dropLast ++ [d]).Nodup :=
     hsp_k ▸ (t.valid.row_strict _ (gEM hk)).nodup
    exact (nAp.mp hnd_k).2.2 w hw d (List.mem_singleton_self d) he
  · rintro ⟨hw, hne⟩; rw [hsp_k, mAp] at hw; exact hw.resolve_right (fun h => hne (lMS.mp h))
 by_cases hl1 : (t.rows[k]'hk).length = 1
 · rw [l1 hk hl1]
   have hke := hk_last1 hl1
   have h0 : (t.rows[k]'hk)[0]'(by omega) = d := by
    have := getLast_eq_getElem hne_k; simp [hl1] at this; exact this.symm.trans hlast_d
   constructor
   · intro hz
     obtain ⟨r, hr, hzr⟩ := mFN.mp hz
     obtain ⟨i, hi, rfl⟩ := mIG.mp hr
     rw [lDL] at hi; rw [getElem_dropLast (by omega)] at hzr
     have hne_d : z ≠ d := fun he =>
      pIG.mp hnd_orig.2 i k (by omega) hk (by omega) hzr (by rwa [he])
     have hlt := mRg.mp ((t.mem_iff z).mp
      (mFN.mpr ⟨_, gEM (by omega), hzr⟩))
     exact mRg.mpr (by omega)
   · intro hz
     have hlt := mRg.mp hz
     obtain ⟨r, hr, hzr⟩ := mFN.mp
      ((t.mem_iff z).mpr (mRg.mpr (by omega)))
     obtain ⟨i, hi, rfl⟩ := mIG.mp hr
     have hik : i ≠ k := fun he => by
      subst he; obtain ⟨j, hj, hzj⟩ := mIG.mp hzr
      have : j = 0 := by omega
      subst this; omega
     have hi_dl : i < t.rows.dropLast.length := by rw [lDL]; omega
     refine mFN.mpr ⟨t.rows.dropLast[i]'hi_dl, gEM hi_dl, ?_⟩
     rwa [getElem_dropLast hi_dl]
 · rw [l2 hk hl1]
   constructor
   · intro hz
     obtain ⟨r, hr, hzr⟩ := mFN.mp hz
     obtain ⟨i, hi, rfl⟩ := mIG.mp hr
     rw [lSt] at hi
     by_cases hik : i = k
     · subst hik; rw [gSS] at hzr
       obtain ⟨hzk, hne_d⟩ := (hdl_mem z).mp hzr
       have hi' : i < t.rows.length := by simpa using hi
       have hlt := mRg.mp ((t.mem_iff z).mp
        (mFN.mpr ⟨t.rows[i]'hi', gEM hi', hzk⟩))
       exact mRg.mpr (by omega)
     · rw [gSN (Ne.symm hik)] at hzr
       have hne_d : z ≠ d := fun he => by
        by_cases hlt : i < k
        · exact pIG.mp hnd_orig.2 i k hi hk hlt hzr (by rwa [he])
        · exact pIG.mp hnd_orig.2 k i hk hi (by omega) (by rwa [he]) hzr
       have hlt := mRg.mp ((t.mem_iff z).mp
        (mFN.mpr ⟨_, gEM hi, hzr⟩))
       exact mRg.mpr (by omega)
   · intro hz
     have hlt := mRg.mp hz
     obtain ⟨r, hr, hzr⟩ := mFN.mp
      ((t.mem_iff z).mpr (mRg.mpr (by omega)))
     obtain ⟨i, hi, rfl⟩ := mIG.mp hr
     have hi_s : i < (t.rows.set k (t.rows[k]'hk).dropLast).length := by rw [lSt]; exact hi
     refine mFN.mpr ⟨(t.rows.set k (t.rows[k]'hk).dropLast)[i]'hi_s, gEM hi_s, ?_⟩
     by_cases hik : i = k
     · subst hik; rw [gSS]; exact (hdl_mem z).mpr ⟨hzr, by omega⟩
     · rw [gSN (Ne.symm hik)]; exact hzr
lemma l8 {d : ℕ} {ν : YD} (t : TabOf ν (fRg (d + 1)))
 (k : ℕ) (hk : k < t.rows.length) (hdk : d ∈ t.rows[k]'hk) :
 let μ := oRL ((delAtRow k t.rows).map length)
  (i9 (l6 t k hk hdk)).1
 Covers μ ν ∧
 ((k < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set k (μ.rowLen k + 1)) ∨
  (k = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1])) := by
 obtain ⟨_, hk_last1, _⟩ := l5 t k hk hdk
 have hne_k := t.valid.nonempty _ (gEM hk)
 have hrl := i9 (l6 t k hk hdk)
 let μ := oRL ((delAtRow k t.rows).map length) hrl.1
 have hμ_rl : μ.rowLens = (delAtRow k t.rows).map length :=
  YoungDiagram.rowLens_ofRowLens_eq_self hrl.2
 have hspec : (k < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set k (μ.rowLen k + 1)) ∨
  (k = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1]) := by
  by_cases hl1 : (t.rows[k]'hk).length = 1
  · right
    have hke := hk_last1 hl1
    have hdm := l1 hk hl1
    have hlenμ : μ.rowLens.length = k := by rw [hμ_rl, hdm, length_map, lDL]; omega
    refine ⟨hlenμ.symm, ?_⟩
    rw [hμ_rl, hdm, ← t.shape]
    have hne_t : t.rows ≠ [] := by intro h; simp [h] at hk
    have hlast : t.rows.getLast hne_t = t.rows[k]'hk := by rw [getLast_eq_getElem]; congr 1; omega
    have hsp_t : t.rows = t.rows.dropLast ++ [t.rows[k]'hk] := by
     have := (dAG hne_t).symm; rwa [hlast] at this
    conv_lhs => rw [hsp_t]
    simp [map_append, hl1]
  · left
    have hdm := l2 hk hl1
    have hlenμ : μ.rowLens.length = t.rows.length := by rw [hμ_rl, hdm, length_map, lSt]
    have hμk : μ.rowLen k = (t.rows[k]'hk).length - 1 := by
     have hkμ : k < μ.rowLens.length := by omega
     have hg : μ.rowLens[k]'hkμ = μ.rowLen k := gRL
     rw [← hg]; simp only [hμ_rl, hdm, getElem_map, gSS, lDL]
    refine ⟨by omega, ?_⟩
    rw [hμ_rl, hdm, ← t.shape]
    have hpos_k := lP hne_k
    refine ext_getElem (by simp) fun i h1 h2 => ?_
    by_cases hik : i = k
    · subst hik; simp [hμk]; omega
    · simp [gSN (Ne.symm hik)]
 exact ⟨cUC.mpr ⟨k, hspec⟩, hspec⟩
lemma l9 {d : ℕ} {μ ν : YD} {k : ℕ}
 (s : TabOf μ (fRg d))
 (hk_spec : (k < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set k (μ.rowLen k + 1)) ∨
  (k = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1])) :
 ValidTab (addAtRow d k s.rows) := by
 have hl_s : s.rows.length = μ.rowLens.length := by
  have := cA length s.shape; simpa using this
 have hd_not : d ∉ s.rows.flatten := fun hm =>
  lt_irrefl d (mRg.mp ((s.mem_iff d).mp hm))
 have hlt_d : ∀ w ∈ s.rows.flatten, w < d := fun w hw =>
  mRg.mp ((s.mem_iff w).mp hw)
 rcases hk_spec with ⟨hk, hs⟩ | ⟨hk, ha⟩
 · have hks : k < s.rows.length := by omega
   rw [l3 hks]
   have hlen_lt : ∀ i (hi1 : i + 1 = k),
    (s.rows[k]'hks).length < (s.rows[i]'(by omega)).length := by
    intro i hi1
    have hne : i ≠ k := by omega
    have hanti_ν := ν.rowLen_anti i (i + 1) (Nat.le_succ _)
    have hg1 : ν.rowLen k = μ.rowLen k + 1 := by
     have h1 := cA (fun l => l[k]?) hs
     rw [getElem?_eq_getElem (by rw [hs, lSt]; exact hk), gRL, getElem?_set_self hk] at h1
     exact Option.some.inj h1
    have hg2 : ν.rowLen i = μ.rowLen i := by
     have h1 := cA (fun l => l[i]?) hs
     rw [getElem?_eq_getElem (by rw [hs, lSt]; omega), gRL, getElem?_set_ne (Ne.symm hne),
      getElem?_eq_getElem (by omega), gRL] at h1
     exact Option.some.inj h1
    have hl1 : (s.rows[i]'(by omega)).length = μ.rowLen i := by
     have h1 := cA (fun l => l[i]?) s.shape
     rw [getElem?_map, getElem?_eq_getElem (by omega : i < s.rows.length),
      getElem?_eq_getElem (by omega : i < μ.rowLens.length),
      gRL] at h1
     exact Option.some.inj h1
    have hl2 : (s.rows[k]'hks).length = μ.rowLen k := by
     have h1 := cA (fun l => l[k]?) s.shape
     rw [getElem?_map, getElem?_eq_getElem hks, getElem?_eq_getElem hk, gRL] at h1
     exact Option.some.inj h1
    rw [hl1, hl2]; rw [hi1] at hanti_ν; omega
   refine ⟨?_, ?_, ?_, ?_, ?_⟩
   · intro r hr; obtain ⟨i, hi, rfl⟩ := mIG.mp hr
     by_cases hik : i = k
     · subst hik; simp
     · rw [gSN (Ne.symm hik)]; exact s.valid.nonempty _ (gEM (by simpa using hi))
   · intro r hr; obtain ⟨i, hi, rfl⟩ := mIG.mp hr
     by_cases hik : i = k
     · subst hik; simp only [gSS]
       refine pairwise_append.mpr ⟨s.valid.row_strict _ (gEM hks),
        pairwise_singleton _ _, fun a ha b hb => ?_⟩
       rw [lMS.mp hb]; exact hlt_d a (mFN.mpr ⟨_, gEM hks, ha⟩)
     · rw [gSN (Ne.symm hik)]; exact s.valid.row_strict _ (gEM (by simpa using hi))
   · intro i hi; rw [lSt] at hi
     by_cases hi1 : i + 1 = k
     · have hgi : (s.rows.set k (s.rows[k]'hks ++ [d]))[i]'(by rw [lSt]; omega) =
        s.rows[i]'(by omega) := gSN (show k ≠ i by omega) _
       have hgi1 : (s.rows.set k (s.rows[k]'hks ++ [d]))[i + 1]'(by rw [lSt]; omega) =
        s.rows[k]'hks ++ [d] := by subst hi1; exact gSS _
       simp only [hgi, hgi1, lAp, lSg]
       have := hlen_lt i hi1; omega
     · by_cases hik : i = k
       · subst hik
         have hgi : (s.rows.set i (s.rows[i]'hks ++ [d]))[i]'(by rw [lSt]; omega) =
          s.rows[i]'hks ++ [d] := gSS _
         have hi' : i + 1 < s.rows.length := by simpa using hi
         have hgi1 : (s.rows.set i (s.rows[i]'hks ++ [d]))[i + 1]'(by rw [lSt]; omega) =
          s.rows[i + 1]'hi' := gSN (show i ≠ i + 1 by omega) _
         simp only [hgi, hgi1, lAp, lSg]
         have := s.valid.len_anti i hi'; omega
       · rw [gSN (Ne.symm hik), gSN (Ne.symm hi1)]; exact s.valid.len_anti i hi
   · intro i hi j hj; rw [lSt] at hi
     by_cases hi1 : i + 1 = k
     · have hgi : (s.rows.set k (s.rows[k]'hks ++ [d]))[i]'(by rw [lSt]; omega) =
        s.rows[i]'(by omega) := gSN (show k ≠ i by omega) _
       have hgi1 : (s.rows.set k (s.rows[k]'hks ++ [d]))[i + 1]'(by rw [lSt]; omega) =
        s.rows[k]'hks ++ [d] := by subst hi1; exact gSS _
       simp only [hgi, hgi1] at hj ⊢
       by_cases hj' : j < (s.rows[k]'hks).length
       · rw [gAL hj']
         have hcs := s.valid.col_strict i hi j (by simpa [hi1] using hj')
         simpa [hi1] using hcs
       · have hje : j = (s.rows[k]'hks).length := by simp at hj; omega
         subst hje
         rw [getElem_append_right le_rfl]; simp only [Nat.sub_self, getElem_singleton]
         exact hlt_d _ (mFN.mpr ⟨_, gEM (by omega : i < s.rows.length), gEM (hlen_lt i hi1)⟩)
     · by_cases hik : i = k
       · subst hik
         have hgi : (s.rows.set i (s.rows[i]'hks ++ [d]))[i]'(by rw [lSt]; omega) =
          s.rows[i]'hks ++ [d] := gSS _
         have hi' : i + 1 < s.rows.length := by simpa using hi
         have hgi1 : (s.rows.set i (s.rows[i]'hks ++ [d]))[i + 1]'(by rw [lSt]; omega) =
          s.rows[i + 1]'hi' := gSN (show i ≠ i + 1 by omega) _
         simp only [hgi, hgi1] at hj ⊢
         have hj' : j < (s.rows[i]'hks).length := lLL hj (s.valid.len_anti i hi')
         rw [gAL hj']; exact s.valid.col_strict i hi' j hj
       · have hgi : (s.rows.set k (s.rows[k]'hks ++ [d]))[i]'(by rw [lSt]; omega) =
          s.rows[i]'(by omega) := gSN (Ne.symm hik) _
         have hgi1 : (s.rows.set k (s.rows[k]'hks ++ [d]))[i + 1]'(by rw [lSt]; omega) =
          s.rows[i + 1]'hi := gSN (Ne.symm hi1) _
         simp only [hgi, hgi1] at hj ⊢; exact s.valid.col_strict i hi j hj
   · have hnd_orig := nodup_flatten.mp s.valid.nodup
     refine nodup_flatten.mpr ⟨fun r hr => ?_, ?_⟩
     · obtain ⟨i, hi, rfl⟩ := mIG.mp hr
       by_cases hik : i = k
       · subst hik; simp only [gSS, nAp]
         exact ⟨(s.valid.row_strict _ (gEM hks)).nodup, nodup_singleton d, fun a ha b hb he =>
           hd_not (by
            have hb' : b = d := lMS.mp hb
            have had : a = d := he.trans hb'
            exact mFN.mpr ⟨s.rows[i]'hks, gEM hks, had ▸ ha⟩)⟩
       · rw [gSN (Ne.symm hik)]; exact (s.valid.row_strict _ (gEM (by simpa using hi))).nodup
     · rw [pIG]
       intro i1 i2 h1 h2 hlt a ha1 ha2; rw [lSt] at h1 h2
       have hdisj : ∀ ⦃x⦄, x ∈ s.rows[i1]'h1 → x ∉ s.rows[i2]'h2 := pIG.mp hnd_orig.2 i1 i2 h1 h2
        hlt
       by_cases hi1 : i1 = k
       · subst hi1
         rw [gSS, mAp, lMS] at ha1; rw [gSN (by omega)] at ha2
         rcases ha1 with ha1 | ha1
         · exact hdisj ha1 ha2
         · have h2' : i2 < s.rows.length := by simpa using h2
           exact hd_not (ha1 ▸ mFN.mpr ⟨s.rows[i2]'h2', gEM h2', ha2⟩)
       · rw [gSN (Ne.symm hi1)] at ha1
         by_cases hi2 : i2 = k
         · subst hi2
           rw [gSS, mAp, lMS] at ha2
           rcases ha2 with ha2 | ha2
           · exact hdisj ha1 ha2
           · have h1' : i1 < s.rows.length := by simpa using h1
             exact hd_not (ha2 ▸ mFN.mpr ⟨s.rows[i1]'h1', gEM h1', ha1⟩)
         · rw [gSN (Ne.symm hi2)] at ha2; exact hdisj ha1 ha2
 · have hks : ¬ k < s.rows.length := by omega
   rw [l4 hks]
   refine ⟨?_, ?_, ?_, ?_, ?_⟩
   · intro r hr; rcases mAp.mp hr with hr | hr
     · exact s.valid.nonempty r hr
     · rw [lMS.mp hr]; simp
   · intro r hr; rcases mAp.mp hr with hr | hr
     · exact s.valid.row_strict r hr
     · rw [lMS.mp hr]; exact pairwise_singleton _ _
   · intro i hi; simp only [lAp, lSg] at hi
     by_cases hi' : i + 1 < s.rows.length
     · rw [gAL hi', gAL (by omega)]; exact s.valid.len_anti i hi'
     · have hie : i + 1 = s.rows.length := by omega
       have hi_lt : i < s.rows.length := by omega
       rw [gAL hi_lt, getElem_append_right (by omega)]
       have hpos := lP (s.valid.nonempty _ (gEM hi_lt))
       simp [hie]; omega
   · intro i hi j hj; simp only [lAp, lSg] at hi
     by_cases hi' : i + 1 < s.rows.length
     · have h1 : (s.rows ++ [[d]])[i]'(by rw [lAp, lSg]; omega) =
        s.rows[i]'(by omega) := gAL (by omega)
       have h2 : (s.rows ++ [[d]])[i + 1]'(by rw [lAp, lSg]; omega) = s.rows[i + 1]'hi' := gAL hi'
       simp only [h1, h2] at hj ⊢; exact s.valid.col_strict i hi' j hj
     · have hie : i + 1 = s.rows.length := by omega
       have hi_lt : i < s.rows.length := by omega
       have h1 : (s.rows ++ [[d]])[i + 1]'(by rw [lAp, lSg]; omega) =
        ([[d]] : List (List ℕ))[i + 1 - s.rows.length]'(by simp [hie]) :=
        getElem_append_right (by omega)
       have h2 : (s.rows ++ [[d]])[i]'(by rw [lAp, lSg]; omega) = s.rows[i]'hi_lt := gAL hi_lt
       simp only [h1, h2] at hj ⊢
       have hj0 : j = 0 := by
        have : j < ([[d]] : List (List ℕ))[0].length := by simpa [hie] using hj
        simp at this; exact this
       subst hj0; simp only [hie, Nat.sub_self, getElem_singleton]
       exact hlt_d _ (mFN.mpr ⟨_, gEM hi_lt, gEM (lP
         (s.valid.nonempty _ (gEM hi_lt)))⟩)
   · rw [flatten_append, flatten_singleton, nAp]
     exact ⟨s.valid.nodup, nodup_singleton d, fun a ha b hb he =>
      hd_not ((lMS.mp hb ▸ he) ▸ ha)⟩
lemma m3 {d : ℕ} {μ ν : YD} {k : ℕ}
 (s : TabOf μ (fRg d))
 (hk_spec : (k < μ.rowLens.length ∧ ν.rowLens = μ.rowLens.set k (μ.rowLen k + 1)) ∨
  (k = μ.rowLens.length ∧ ν.rowLens = μ.rowLens ++ [1])) :
 (addAtRow d k s.rows).map length = ν.rowLens := by
 have hl_s : s.rows.length = μ.rowLens.length := by
  have := cA length s.shape; simpa using this
 rcases hk_spec with ⟨hk, hs⟩ | ⟨hk, ha⟩
 · have hks : k < s.rows.length := by omega
   rw [l3 hks, hs, map_set, s.shape]; congr 1
   have h1 := cA (fun l => l[k]?) s.shape
   rw [getElem?_map, getElem?_eq_getElem hks, getElem?_eq_getElem hk, gRL] at h1
   simp [Option.some.inj h1]
 · have hks : ¬ k < s.rows.length := by omega
   rw [l4 hks, ha, map_append, s.shape]; simp
lemma m4 {d : ℕ} {μ : YD} {k : ℕ}
 (s : TabOf μ (fRg d)) (z : ℕ) :
 z ∈ (addAtRow d k s.rows).flatten ↔ z ∈ fRg (d + 1) := by
 have hfl : z ∈ (addAtRow d k s.rows).flatten ↔ z = d ∨ z ∈ s.rows.flatten := by
  by_cases hks : k < s.rows.length
  · rw [l3 hks]
    constructor
    · intro hw; obtain ⟨r, hr, hwr⟩ := mFN.mp hw
      obtain ⟨i, hi, rfl⟩ := mIG.mp hr
      rw [lSt] at hi
      by_cases hik : i = k
      · subst hik; rw [gSS, mAp, lMS] at hwr
        rcases hwr with hwr | hzd
        · exact inr (mFN.mpr ⟨_, gEM hks, hwr⟩)
        · exact inl hzd
      · rw [gSN (Ne.symm hik)] at hwr; exact inr (mFN.mpr ⟨_, gEM hi, hwr⟩)
    · rintro (hzd | hw)
      · subst hzd
        have hk' : k < (s.rows.set k (s.rows[k]'hks ++ [z])).length := by rw [lSt]; exact hks
        refine mFN.mpr ⟨_, gEM hk', ?_⟩
        rw [gSS]; simp
      · obtain ⟨r, hr, hwr⟩ := mFN.mp hw
        obtain ⟨i, hi, rfl⟩ := mIG.mp hr
        have hi' : i < (s.rows.set k (s.rows[k]'hks ++ [d])).length := by rw [lSt]; exact hi
        refine mFN.mpr ⟨_, gEM hi', ?_⟩
        by_cases hik : i = k
        · subst hik; rw [gSS]; exact mem_append_left _ hwr
        · rw [gSN (Ne.symm hik)]; exact hwr
  · rw [l4 hks, flatten_append, flatten_singleton, mAp, lMS, or_comm]
 rw [hfl, s.mem_iff z, mRg, mRg]; omega
def m5 {d : ℕ} (ν : YD) :
 TabOf ν (fRg (d + 1)) ≃
  (Σ μ : {μ : YD // Covers μ ν}, TabOf μ.1 (fRg d)) where
 toFun t :=
  have hex : ∃ k, ∃ hk : k < t.rows.length, d ∈ t.rows[k]'hk := by
   have hd_fl := (t.mem_iff d).mpr (mRg.mpr (lt_succ_self d))
   obtain ⟨r, hr, hdr⟩ := mFN.mp hd_fl
   obtain ⟨k, hk, rfl⟩ := mIG.mp hr
   exact ⟨k, hk, hdr⟩
  let k := Cc hex
  have hk := (Cs hex).1
  have hdk := (Cs hex).2
  have hval := l6 t k hk hdk
  have hrl := i9 hval
  let μ := oRL ((delAtRow k t.rows).map length) hrl.1
  ⟨⟨μ, (l8 t k hk hdk).1⟩,
   ⟨delAtRow k t.rows, hval, (YoungDiagram.rowLens_ofRowLens_eq_self hrl.2).symm, l7 t k hk hdk⟩⟩
 invFun q :=
  let k := Cc (cUC.mp q.1.2)
  have hk_spec := Cs (cUC.mp q.1.2)
  ⟨addAtRow d k q.2.rows, l9 q.2 hk_spec, m3 q.2 hk_spec, m4 q.2⟩
 left_inv t := TabOf.ext <| by
  dsimp only
  have hex : ∃ k, ∃ hk : k < t.rows.length, d ∈ t.rows[k]'hk := by
   have hd_fl := (t.mem_iff d).mpr (mRg.mpr (lt_succ_self d))
   obtain ⟨r, hr, hdr⟩ := mFN.mp hd_fl
   obtain ⟨k, hk, rfl⟩ := mIG.mp hr
   exact ⟨k, hk, hdr⟩
  set k := Cc hex
  have hk := (Cs hex).1
  have hdk := (Cs hex).2
  obtain ⟨hlast_d, hk_last1, _⟩ := l5 t k hk hdk
  have hcov_spec := l8 t k hk hdk
  have hk_eq : Cc (cUC.mp hcov_spec.1) = k := j6 (Cs (cUC.mp hcov_spec.1))
    hcov_spec.2
  rw [hk_eq]
  have hne_k := t.valid.nonempty _ (gEM hk)
  by_cases hl1 : (t.rows[k]'hk).length = 1
  · rw [l1 hk hl1, l4 (by rw [lDL]; have := hk_last1 hl1; omega)]
    have hke := hk_last1 hl1
    have hne_t : t.rows ≠ [] := by intro h; simp [h] at hk
    have hlast_r : t.rows.getLast hne_t = [d] := by
     have h1 : t.rows.getLast hne_t = t.rows[k]'hk := by rw [getLast_eq_getElem]; congr 1; omega
     rw [h1]
     have hsp := (dAG hne_k).symm
     rw [hlast_d] at hsp
     have hdl : (t.rows[k]'hk).dropLast = [] := eq_nil_of_length_eq_zero (by rw [lDL]; omega)
     rwa [hdl, nil_append] at hsp
    conv_rhs => rw [← dAG hne_t, hlast_r]
  · rw [l2 hk hl1, l3 (by rw [lSt]; exact hk)]
    have hsp : (t.rows[k]'hk).dropLast ++ [d] = t.rows[k]'hk := by
     have := dAG hne_k; rwa [hlast_d] at this
    have hset_eq : (t.rows.set k (t.rows[k]'hk).dropLast).set k
     ((t.rows.set k (t.rows[k]'hk).dropLast)[k]'(by rw [lSt]; exact hk) ++ [d]) =
     t.rows := by
     rw [gSS, hsp, set_set, set_getElem_self]
    exact hset_eq
 right_inv q := by
  obtain ⟨⟨μ, hcov⟩, s⟩ := q
  dsimp only
  set k := Cc (cUC.mp hcov)
  have hk_spec := Cs (cUC.mp hcov)
  have hl_s : s.rows.length = μ.rowLens.length := by
   have := cA length s.shape; simpa using this
  have hd_not : d ∉ s.rows.flatten := fun hm =>
   lt_irrefl d (mRg.mp ((s.mem_iff d).mp hm))
  have hdel_add : delAtRow k (addAtRow d k s.rows) = s.rows := by
   by_cases hks : k < s.rows.length
   · have hne_sk := s.valid.nonempty _ (gEM hks)
     have hlen_ne : ((s.rows.set k (s.rows[k]'hks ++ [d]))[k]'(by rw [lSt]; exact hks)).length ≠
      1 := by
      rw [gSS, lAp, lSg]
      have := lP hne_sk; omega
     rw [l3 hks, l2 (by rw [lSt]; exact hks) hlen_ne]
     simp only [gSS, dropLast_concat, set_set, set_getElem_self]
   · have hke : k = s.rows.length := by rcases hk_spec with ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega
     rw [l4 hks, l1 (by simp [hke]) (by simp [hke]), dropLast_concat]
  have hk_uniq : ∀ k' (hk' : k' < (addAtRow d k s.rows).length),
   d ∈ (addAtRow d k s.rows)[k']'hk' → k' = k := by
   intro k' hk' hdk'
   by_cases hks : k < s.rows.length
   · have h_eq := l3 (d := d) hks
     have hdk'' : d ∈ (s.rows.set k (s.rows[k]'hks ++ [d]))[k']'(by rwa [← h_eq]) := by
      simpa [h_eq] using hdk'
     by_contra hne
     rw [gSN (Ne.symm hne)] at hdk''
     have hk'_s : k' < s.rows.length := by rw [h_eq, lSt] at hk'; exact hk'
     exact hd_not (mFN.mpr ⟨s.rows[k']'hk'_s, gEM hk'_s, hdk''⟩)
   · have h_eq := l4 (d := d) hks
     have hke : k = s.rows.length := by rcases hk_spec with ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega
     have hk'_a : k' < (s.rows ++ [[d]]).length := by rwa [← h_eq]
     have hdk'' : d ∈ (s.rows ++ [[d]])[k']'hk'_a := by simpa [h_eq] using hdk'
     by_cases hlt : k' < s.rows.length
     · rw [gAL hlt] at hdk''; exact absurd (mFN.mpr ⟨s.rows[k']'hlt, gEM hlt, hdk''⟩) hd_not
     · rw [lAp, lSg] at hk'_a; omega
  have hgen : ∀ (k' : ℕ) (hk' : k' < (addAtRow d k s.rows).length)
   (hdk' : d ∈ (addAtRow d k s.rows)[k']'hk')
   (hv : ValidTab (delAtRow k' (addAtRow d k s.rows)))
   (hc : Covers (oRL ((delAtRow k' (addAtRow d k s.rows)).map length)
    (i9 hv).1) ν)
   (hsh : (delAtRow k' (addAtRow d k s.rows)).map length =
    (oRL ((delAtRow k' (addAtRow d k s.rows)).map length)
     (i9 hv).1).rowLens)
   (hm : ∀ z, z ∈ (delAtRow k' (addAtRow d k s.rows)).flatten ↔ z ∈ fRg d),
   (⟨⟨oRL ((delAtRow k' (addAtRow d k s.rows)).map length)
    (i9 hv).1, hc⟩,
    ⟨delAtRow k' (addAtRow d k s.rows), hv, hsh, hm⟩⟩ :
    Σ μ' : {μ' : YD // Covers μ' ν}, TabOf μ'.1 (fRg d)) =
   ⟨⟨μ, hcov⟩, s⟩ := by
   intro k' hk' hdk' hv hc hsh hm
   have hres : delAtRow k' (addAtRow d k s.rows) = s.rows := by
    rw [hk_uniq k' hk' hdk']; exact hdel_add
   have hμ_eq : oRL
    ((delAtRow k' (addAtRow d k s.rows)).map length)
    (i9 hv).1 = μ :=
    j5 _ (by rw [hres, s.shape])
   have hsig : ∀ {μ1 μ2 : YD} (h1 : Covers μ1 ν) (h2 : Covers μ2 ν)
    (s1 : TabOf μ1 (fRg d)) (s2 : TabOf μ2 (fRg d)),
    μ1 = μ2 → s1.rows = s2.rows →
    (⟨⟨μ1, h1⟩, s1⟩ : Σ μ' : {μ' : YD // Covers μ' ν}, TabOf μ'.1 (fRg d)) =
    ⟨⟨μ2, h2⟩, s2⟩ := by
    rintro μ1 μ2 h1 h2 s1 s2 rfl hr; exact Sigma.ext rfl (heq_of_eq (TabOf.ext hr))
   exact hsig _ _ _ _ hμ_eq hres
  have hex_d : ∃ k', ∃ hk' : k' < (addAtRow d k s.rows).length,
   d ∈ (addAtRow d k s.rows)[k']'hk' := by
   by_cases hks : k < s.rows.length
   · rw [l3 hks]; exact ⟨k, by simp [hks], by simp⟩
   · have hke : k = s.rows.length := by rcases hk_spec with ⟨hk, _⟩ | ⟨hk, _⟩ <;> omega
     rw [l4 hks]; exact ⟨k, by simp [hke], by simp [hke]⟩
  exact hgen (Cc hex_d) (Cs hex_d).1
   (Cs hex_d).2 _ _ _ _
lemma m6 {d : ℕ} (ν : YD) (hν : ν.card = d + 1) :
 sTC ν =
  open Classical in
  ∑ μ ∈ univ.filter (fun μ : PO d => μ.1 ≤ ν), sTC μ.1 := by
 classical
 have : Fintype {μ : YD // Covers μ ν} := Fintype.ofInjective (fun μ : {μ : YD // Covers μ ν} =>
   (⟨μ.1, by have := μ.2.2; omega⟩ : PO d))
   (fun a b h => sE (show a.1 = b.1 from cA (fun x : PO d => x.1) h))
 have heq := Fintype.card_congr (m5 (d := d) ν)
 rw [Fintype.card_sigma] at heq; change Fintype.card (TabOf ν (fRg ν.card)) = _; rw [hν, heq]
 exact sum_bij (fun (μ : {μ : YD // Covers μ ν}) _ =>
  (⟨μ.1, by have := μ.2.2; omega⟩ : PO d))
  (fun μ _ => fR ⟨mUn _, μ.2.1⟩)
  (fun a _ b _ h => sE (show a.1 = b.1 from cA (fun x : PO d => x.1) h))
  (fun μ hμ => ⟨⟨μ.1, (fM hμ).2, by rw [hν, μ.2]⟩, mUn _, rfl⟩)
  (fun μ _ => by
   have hc : μ.1.card = d := by have := μ.2.2; omega
   change Fintype.card (TabOf μ.1 (fRg d)) = Fintype.card (TabOf μ.1 (fRg μ.1.card))
   rw [hc])
theorem m7 (d : ℕ) :
 ∑ μ : PO d, (sTC μ.1) ^ 2 = Nat.factorial d := by
 classical
 induction d with
 | zero =>
  have hbot_col : (⊥ : YD).colLen 0 = 0 := by rw [YoungDiagram.colLen, Nat.find_eq_zero]; simp
  have hf0 : sTC ⊥ = 1 := by
   unfold sTC
   have hbc : (⊥ : YD).card = 0 := by simp
   refine Fintype.card_eq_one_iff.mpr
    ⟨⟨[], ⟨by simp, by simp, by simp, by simp, by simp⟩,
     by simp [YoungDiagram.rowLens, hbot_col], by simp [hbc]⟩, fun t => TabOf.ext ?_⟩
   have hl : t.rows.length = 0 := by
    have := cA length t.shape; simpa [YoungDiagram.rowLens, hbot_col] using this
   exact eq_nil_of_length_eq_zero hl
  have huniq : ∀ μ : PO 0, μ = ⟨⊥, by simp⟩ := fun μ => sE <| by
   ext c
   have h0 : μ.1.cells = ∅ := card_eq_zero.mp μ.2
   change c ∈ μ.1.cells ↔ c ∈ (∅ : Finset (ℕ × ℕ)); rw [h0]
  have hfin := sum_eq_single_of_mem (s := (univ : Finset (PO 0)))
   (f := fun μ => (sTC μ.1) ^ 2) ⟨⊥, by simp⟩ (mUn _)
   (fun μ _ hne => absurd (huniq μ) hne)
  rw [hfin]; simp [hf0]
 | succ d ih =>
  calc ∑ ν : PO (d + 1), (sTC ν.1) ^ 2
    = ∑ ν : PO (d + 1), sTC ν.1 * ∑ μ ∈ univ.filter (fun μ : PO d => μ.1 ≤ ν.1), sTC μ.1 := by
        refine sc fun ν _ => by rw [sq, ← m6 ν.1 ν.2]
   _ = ∑ ν : PO (d + 1), ∑ μ : PO d,
    if μ.1 ≤ ν.1 then sTC ν.1 * sTC μ.1 else 0 := by
    refine sc fun ν _ => by
     rw [sum_filter, mSm]
     refine sc fun μ _ => by split_ifs <;> simp
   _ = ∑ μ : PO d, sTC μ.1 *
    ∑ ν ∈ univ.filter (fun ν : PO (d + 1) => μ.1 ≤ ν.1), sTC ν.1 := by
    rw [sum_comm]
    refine sc fun μ _ => by
     rw [sum_filter, mSm]
     refine sc fun ν _ => by split_ifs <;> ring
   _ = ∑ μ : PO d, sTC μ.1 * ((d + 1) * sTC μ.1) := by
        refine sc fun μ _ => by rw [l0 μ.1 μ.2]
   _ = (d + 1) * ∑ μ : PO d, (sTC μ.1) ^ 2 := by rw [mSm]; refine sc fun μ _ => by ring
   _ = Nat.factorial (d + 1) := by rw [ih, Nat.factorial_succ]
end P5
end FileP5
section FileP6
open scoped BigOperators Matrix TensorProduct
namespace P6
open LinearMap (comp_apply add_comp comp_add smul_comp comp_smul coe_mk id_apply add_apply range
 ker)
open Submodule (mem_bot mem_top subset_span zero_mem add_mem smul_mem sum_mem span_induction span_le
 mem_span_singleton)
open MvPolynomial
lemma m8 {K : Type*} [Field K] [Infinite K] {n : ℕ}
 (p : MvPolynomial (Fin n × Fin n) K)
 (h : ∀ g : GLG (Fin n) K, eval (fun ij => g.val ij.1 ij.2) p = 0) :
 p = 0 := by
 let detPoly : MvPolynomial (Fin n × Fin n) K := Matrix.det (fun i j : Fin n => X (i, j))
 have hprod : detPoly * p = 0 := by
  refine funext fun M => ?_
  rw [mM, mZ]
  by_cases hd : Matrix.det (fun i j : Fin n => M (i, j)) = 0
  · have hdet : eval M detPoly = 0 := by
     have hmap := RingHom.map_det (eval M)
      (Matrix.of fun i j : Fin n => (X (i, j) : MvPolynomial (Fin n × Fin n) K))
     have hmat : (eval M).mapMatrix
      (Matrix.of fun i j : Fin n => (X (i, j) : MvPolynomial (Fin n × Fin n) K)) =
      Matrix.of fun i j : Fin n => M (i, j) := by
      ext i j; simp
     rw [hmat] at hmap; exact hmap.trans hd
    rw [hdet, zM]
  · let g : GLG (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (fun i j => M (i, j)) hd
    have hp : eval M p = 0 := by
     have := h g
     exact this
    rw [hp, mZe]
 have hdet_ne : detPoly ≠ 0 := by
  intro h0
  have := cA (eval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then (1 : K) else 0)) h0
  have h1 : eval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then (1 : K) else 0) detPoly = 1 := by
   have hmap := RingHom.map_det
    (eval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then (1 : K) else 0))
    (Matrix.of fun i j : Fin n => (X (i, j) : MvPolynomial (Fin n × Fin n) K))
   have hmat : (eval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then (1 : K) else 0)).mapMatrix
    (Matrix.of fun i j : Fin n => (X (i, j) : MvPolynomial (Fin n × Fin n) K)) =
    (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j; simp [one_apply]
   rw [hmat, Matrix.det_one] at hmap; exact hmap
  rw [h1, mZ] at this; exact one_ne_zero this
 exact (mul_eq_zero.mp hprod).resolve_left hdet_ne
lemma m9 {K : Type*} [Field K] [Infinite K] {n : ℕ}
 {p q : MvPolynomial (Fin n × Fin n) K}
 (h : ∀ g : GLG (Fin n) K, eval (fun ij => g.val ij.1 ij.2) p =
  eval (fun ij => g.val ij.1 ij.2) q) :
 p = q :=
 sEZ.mp (m8 (p - q) fun g => by rw [map_sub, h g, sub_self])
def n0 (K : Type*) [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (M : Matrix (Fin n) (Fin n) K) :
 ((S → Fin n) → K) →ₗ[K] ((S → Fin n) → K) where
 toFun T f := ∑ f' : S → Fin n, (∏ x : S, M (f x) (f' x)) * T f'
 map_add' _ _ := funext fun _ =>
  (sc fun _ _ => mAd _ _ _).trans sAD
 map_smul' c _ := funext fun _ =>
  (sc fun _ _ => mul_left_comm _ c _).trans (mSm _ _ c).symm
theorem n1 {K : Type*} [Field K] [CharZero K]
 (n : ℕ) (S : Finset (ℕ × ℕ)) :
 span K (Set.range fun g : GLG (Fin n) K =>
  n0 K n S g.val) =
  { carrier := {F | ∀ (σ : EP S) (T : (S → Fin n) → K) (f : S → Fin n),
     F (fun h => T (h ∘ σ)) f = F T (f ∘ σ)}
    add_mem' := fun {F G} hF hG σ T f => by
     change (F (fun h => T (h ∘ σ)) f) + (G (fun h => T (h ∘ σ)) f) = _
     rw [hF σ T f, hG σ T f]; rfl
    zero_mem' := fun _ _ _ => rfl
    smul_mem' := fun c F hF σ T f => by
     change c * F (fun h => T (h ∘ σ)) f = c * F T (f ∘ σ)
     rw [hF σ T f] } := by
 classical
 let entry : (((S → Fin n) → K) →ₗ[K] ((S → Fin n) → K)) →
  ((S → Fin n) × (S → Fin n) → K) := fun F p => F (pSg p.2 1) p.1
 have hentry_inj : Function.Injective entry := by
  intro F G hFG
  refine lmE fun T => funext fun f => ?_
  have hT : T = ∑ f' : S → Fin n, T f' • pSg f' (1 : K) := by ext h; simp [pSA]
  conv_lhs => rw [hT]
  conv_rhs => rw [hT]
  simp only [mSu, mX, Finset.sum_apply, pSa, sEm]
  refine sc fun f' _ => ?_
  congr 1; exact cG hFG (f, f')
 have hcomm_iff : ∀ F, (∀ (σ : EP S) (T : (S → Fin n) → K) (f : S → Fin n),
   F (fun h => T (h ∘ σ)) f = F T (f ∘ σ)) ↔
  (∀ (σ : EP S) (f f' : S → Fin n), entry F (f ∘ σ, f' ∘ σ) = entry F (f, f')) := by
  intro F
  constructor
  · intro hF σ f f'
    have := hF σ⁻¹ (pSg (M := fun _ => K) f' 1) (f ∘ σ)
    change F (fun h => (pSg (M := fun _ => K) f' 1) (h ∘ σ.symm)) (f ∘ σ) =
     F (pSg (M := fun _ => K) f' 1) ((f ∘ σ) ∘ σ.symm) at this
    have hff : (f ∘ σ) ∘ σ.symm = f := funext fun x => cA f (σ.apply_symm_apply x)
    rw [hff] at this
    have hsingle2 : (fun h : S → Fin n => (pSg (M := fun _ => K) f' 1) (h ∘ σ.symm)) =
     pSg (f' ∘ σ) (1 : K) := by
     ext h; simp only [pSA]
     have : h ∘ σ.symm = f' ↔ h = f' ∘ σ :=
      ⟨fun hh => by ext x; have := cG hh (σ x); simpa using cA Fin.val this,
       fun hh => by ext x; rw [hh]; simp⟩
     simp [this]
    rw [hsingle2] at this; exact this
  · intro hF σ T f
    have hT : T = ∑ f' : S → Fin n, T f' • pSg f' (1 : K) := by ext h; simp [pSA]
    have hTσ : (fun h => T (h ∘ σ)) = ∑ f' : S → Fin n, T f' • pSg (f' ∘ σ.symm) (1 : K) := by
     ext h; simp only [Finset.sum_apply, pSa, sEm, pSA]; rw [sSu (h ∘ σ)]
     · have : h = (h ∘ σ) ∘ σ.symm := funext fun x => cA h (σ.apply_symm_apply x).symm
       simp only [← this, ↓reduceIte, mO]
     · intro f' _ hf'
       have : h ≠ f' ∘ σ.symm := fun hh => hf' (by ext x; rw [hh]; simp)
       rw [iN this, mZe]
     · intro hm; exact absurd (mUn _) hm
    rw [hTσ]
    conv_rhs => rw [hT]
    simp only [mSu, mX, Finset.sum_apply, pSa, sEm]
    refine sc fun f' _ => ?_
    congr 1
    have h1 := hF σ⁻¹ (f ∘ σ) f'
    change entry F ((f ∘ σ) ∘ σ.symm, f' ∘ σ.symm) = entry F (f ∘ σ, f') at h1
    have hff : (f ∘ σ) ∘ σ.symm = f := funext fun x => cA f (σ.apply_symm_apply x)
    rw [hff] at h1; exact h1
 apply le_antisymm
 · refine span_le.mpr ?_
   rintro _ ⟨g, rfl⟩ σ T f
   change ∑ f' : S → Fin n, (∏ x : S, g.val (f x) (f' x)) * T (f' ∘ σ) =
    ∑ f' : S → Fin n, (∏ x : S, g.val (f (σ x)) (f' x)) * T f'
   rw [← sum_comp (arrowCongr σ (refl (Fin n))) (fun f' =>
    (∏ x : S, g.val (f x) (f' x)) * T (f' ∘ σ))]
   refine sc fun f' _ => ?_
   congr 1
   · change ∏ x : S, g.val (f x) (f' (σ.symm x)) = ∏ x : S, g.val (f (σ x)) (f' x)
     rw [← prod_comp σ (fun x => g.val (f x) (f' (σ.symm x)))]
     simp
   · change T ((fun x => f' (σ.symm x)) ∘ σ) = T f'
     congr 1; ext x; simp
 ·
   intro F hF
   by_contra hnot
   set L := span K (Set.range fun g : GLG (Fin n) K =>
    n0 K n S g.val)
   let q := L.mkQ F
   have hq_ne : q ≠ 0 := fun h => hnot ((Submodule.Quotient.mk_eq_zero L).mp h)
   let B := oVS K ((((S → Fin n) → K) →ₗ[K] ((S → Fin n) → K)) ⧸ L)
   have hex_ψ : ∃ ψ : Dual K ((((S → Fin n) → K) →ₗ[K] ((S → Fin n) → K)) ⧸ L), ψ q ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hq_ne (B.repr.injective (Finsupp.ext fun i => ?_))
    have := hall (B.coord i)
    simpa [Basis.coord_apply] using this
   obtain ⟨ψ, hψ⟩ := hex_ψ
   let φ := ψ.comp L.mkQ
   have hφ_L : ∀ g : GLG (Fin n) K, φ (n0 K n S g.val) = 0 := fun g => by
    change ψ (L.mkQ (n0 K n S g.val)) = 0; change ψ (Submodule.Quotient.mk (n0 K n S g.val)) = 0
    rw [(Submodule.Quotient.mk_eq_zero L).mpr (subset_span ⟨g, rfl⟩), mZ]
   let Eunit : (S → Fin n) × (S → Fin n) → (((S → Fin n) → K) →ₗ[K] ((S → Fin n) → K)) := fun p => {
     toFun := fun T f => if f = p.1 then T p.2 else 0
     map_add' := fun T₁ T₂ => funext fun f => by
      change (if f = p.1 then T₁ p.2 + T₂ p.2 else 0) =
       (if f = p.1 then T₁ p.2 else 0) + (if f = p.1 then T₂ p.2 else 0)
      split_ifs <;> simp
     map_smul' := fun r T => funext fun f => by
      change (if f = p.1 then r * T p.2 else 0) = r * (if f = p.1 then T p.2 else 0)
      split_ifs <;> simp }
   let c : (S → Fin n) × (S → Fin n) → K := fun p => φ (Eunit p)
   have hφ_eq : ∀ G, φ G = ∑ p : (S → Fin n) × (S → Fin n), c p * entry G p := by
    intro G
    have hG : G = ∑ p : (S → Fin n) × (S → Fin n), entry G p • Eunit p := by
     refine lmE fun T => funext fun f => ?_
     have hT : T = ∑ f' : S → Fin n, T f' • pSg f' (1 : K) := by ext h; simp [pSA]
     conv_lhs => rw [hT]
     simp only [mSu, mX, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, pSa, sEm, Eunit, coe_mk, AddHom.coe_mk,
      Fintype.sum_prod_type]
     conv_rhs =>
      rw [sSu f
       (fun f₁ _ hne => sEz fun _ _ => by simp [hne.symm])
       (fun hm => absurd (mUn _) hm)]
     refine sc fun f' _ => by simp [mCm, entry]
    conv_lhs => rw [hG]
    rw [mSu]
    refine sc fun p _ => by rw [mX, sEm, mCm]
   let P : MvPolynomial (Fin n × Fin n) K := ∑ p : (S → Fin n) × (S → Fin n),
     C (c p) * ∏ x : S, X (p.1 x, p.2 x)
   have hP_zero : P = 0 := by
    refine m8 P fun g => ?_
    have heval : eval (fun ij => g.val ij.1 ij.2) P = φ (n0 K n S g.val) := by
     rw [hφ_eq]; simp only [P, mSu, mM, eval_C, map_prod, eval_X]
     refine sc fun p _ => ?_
     congr 1
     change _ = ∑ f' : S → Fin n, (∏ x : S, g.val (p.1 x) (f' x)) * (pSg (M := fun _ => K) p.2 1) f'
     simp [pSA]
    rw [heval, hφ_L g]
   let mono : (S → Fin n) × (S → Fin n) → (Fin n × Fin n →₀ ℕ) :=
    fun p => ∑ x : S, Finsupp.single (p.1 x, p.2 x) 1
   have hmono_eq_iff : ∀ p q : (S → Fin n) × (S → Fin n),
    mono p = mono q ↔ ∃ σ : EP S, q.1 = p.1 ∘ σ ∧ q.2 = p.2 ∘ σ := by
    intro p q
    constructor
    · intro h
      have hperm : ∀ ij : Fin n × Fin n, (univ.filter (fun x : S => (p.1 x, p.2 x) = ij)).card =
       (univ.filter (fun x : S => (q.1 x, q.2 x) = ij)).card := fun ij => by
       have := cA (fun f : Fin n × Fin n →₀ ℕ => f ij) h
       simp only [mono, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_boole] at this
       simpa using this
      have hex_e : ∀ ij : Fin n × Fin n,
       Nonempty ({x : S // (q.1 x, q.2 x) = ij} ≃ {x : S // (p.1 x, p.2 x) = ij}) := fun ij => by
       apply Fintype.card_eq.mp; simpa [Fintype.card_subtype] using (hperm ij).symm
      let eij := fun ij => Classical.choice (hex_e ij)
      let σ : EP S := (Equiv.sigmaFiberEquiv (fun x : S => (q.1 x, q.2 x))).symm.trans
        ((Equiv.sigmaCongrRight eij).trans (Equiv.sigmaFiberEquiv (fun x : S => (p.1 x, p.2 x))))
      refine ⟨σ, funext fun x => ?_, funext fun x => ?_⟩
      · have hx := (eij (q.1 x, q.2 x) ⟨x, rfl⟩).2
        exact (Prod.mk.inj hx).1.symm
      · have hx := (eij (q.1 x, q.2 x) ⟨x, rfl⟩).2
        exact (Prod.mk.inj hx).2.symm
    · rintro ⟨σ, h1, h2⟩
      simp only [mono, h1, h2]
      exact (sum_comp σ (fun x : S => Finsupp.single (p.1 x, p.2 x) 1)).symm
   have hcoeff_zero : ∀ m : Fin n × Fin n →₀ ℕ,
    ∑ p ∈ univ.filter (fun p => mono p = m), c p = 0 := by
    intro m
    have := cA (coeff m) hP_zero
    rw [coeff_zero] at this
    have hprod_eq : ∀ p : (S → Fin n) × (S → Fin n),
     (∏ x : S, (X (p.1 x, p.2 x) : MvPolynomial (Fin n × Fin n) K)) =
      monomial (mono p) 1 := fun p => by
     have : ∀ s : Finset S, (∏ x ∈ s, (X (p.1 x, p.2 x) : MvPolynomial (Fin n × Fin n) K)) =
       monomial (∑ x ∈ s, Finsupp.single (p.1 x, p.2 x) 1) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
       rw [prod_insert ha, sum_insert ha, ih, X, monomial_mul, mO]
     exact this univ
    have hsum_eq : coeff m P = ∑ p : (S → Fin n) × (S → Fin n), if mono p = m then c p else 0 := by
     simp only [P, coeff_sum, coeff_C_mul]
     refine sc fun p _ => ?_
     rw [hprod_eq p, coeff_monomial]
     split_ifs <;> simp
    rw [sum_filter, ← hsum_eq, this]
   have hφF : φ F = 0 := by
    rw [hφ_eq]
    rw [← sum_fiberwise_of_maps_to (s := univ)
     (t := univ.image mono) (g := mono) (fun p _ => mem_image_of_mem mono (mUn p))]
    refine sEz fun m hm => ?_
    obtain ⟨p₀, _, rfl⟩ := mem_image.mp hm
    have hconst : ∀ p ∈ univ.filter (fun p => mono p = mono p₀), entry F p = entry F p₀ := by
     intro p hp
     obtain ⟨σ, h1, h2⟩ := (hmono_eq_iff p₀ p).mp (fM hp).2.symm
     have heq_p : p = (p₀.1 ∘ σ, p₀.2 ∘ σ) := Prod.ext h1 h2
     rw [heq_p]; exact (hcomm_iff F).mp hF σ p₀.1 p₀.2
    calc ∑ p ∈ univ.filter (fun p => mono p = mono p₀), c p * entry F p
      = ∑ p ∈ univ.filter (fun p => mono p = mono p₀), c p * entry F p₀ :=
       sc fun p hp => by rw [hconst p hp]
     _ = (∑ p ∈ univ.filter (fun p => mono p = mono p₀), c p) * entry F p₀ :=
      (sum_mul _ _ _).symm
     _ = 0 := by rw [hcoeff_zero (mono p₀), zM]
   exact hψ hφF
end P6
end FileP6
section FileP7
open MonoidAlgebra
namespace P7
open LinearMap (comp_apply add_comp comp_add smul_comp comp_smul coe_mk id_apply add_apply range
 ker)
open Submodule (mem_bot mem_top subset_span zero_mem add_mem smul_mem sum_mem span_induction span_le
 mem_span_singleton)
abbrev PA (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) := MonoidAlgebra K (EP S)
lemma n2 {K : Type*} [CommRing K] {G : Type*} [Group G] [Fintype G]
 (x y : MonoidAlgebra K G) : (x * y).coeff 1 = (y * x).coeff 1 := by
 classical
 have hx : x = ∑ g : G, single g (x.coeff g) := by
  apply coeff_injective; ext h; simp [coeff_sum, coeff_single]
 have hy : y = ∑ g : G, single g (y.coeff g) := by
  apply coeff_injective; ext h; simp [coeff_sum, coeff_single]
 conv_lhs => rw [hx, hy]
 conv_rhs => rw [hx, hy]
 simp only [sum_mul, mSm, sMs, coeff_sum,
  Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
 rw [sum_comm]
 refine sc fun g _ => sc fun h _ => ?_
 have : h * g = 1 ↔ g * h = 1 := ⟨fun he => mul_eq_one_comm.mp he, fun he => mul_eq_one_comm.mp he⟩
 by_cases hh : h * g = 1
 · rw [iP hh, iP (this.mp hh), mCm]
 · rw [iN hh, iN (fun hg => hh (this.mpr hg))]
lemma n3 {K : Type*} [CommRing K] {G : Type*} [Group G]
 [Fintype G] (x : MonoidAlgebra K G)
 (h : ∀ y : MonoidAlgebra K G, (y * x).coeff 1 = 0) : x = 0 := by
 classical
 apply coeff_injective; ext g
 have := h (single g⁻¹ (1 : K))
 have hx : x = ∑ k : G, single k (x.coeff k) := by
  apply coeff_injective; ext k; simp [coeff_sum, coeff_single]
 rw [hx] at this
 simp only [mSm, sMs, oM, coeff_sum, Finsupp.finsetSum_apply,
  coeff_single, Finsupp.single_apply] at this
 rw [sSu g] at this
 · simpa using this
 · intro k _ hk
   have : g⁻¹ * k ≠ 1 := fun he => hk (by rw [← oM k, ← mul_inv_cancel g, mU, he, mO])
   rw [iN this]
 · intro hm; exact absurd (mUn _) hm
theorem n4 {K : Type*} [Field K] {G : Type*} [Group G]
 [Fintype G] (e : MonoidAlgebra K G) (he : e * e = e) :
 Module.finrank K (range (mulLeft K e)) =
 Module.finrank K (range (LinearMap.mulRight K e)) := by
 set L := range (mulLeft K e)
 set R := range (LinearMap.mulRight K e)
 have h1 : ∀ x ∈ L, (∀ y ∈ R, (y * x).coeff 1 = 0) → x = 0 := by
  rintro x ⟨w, rfl⟩ h
  refine n3 (e * w) fun z => ?_
  have := h (z * e) ⟨z, rfl⟩
  change (z * e * (e * w)).coeff 1 = 0 at this; rw [mU z e, ← mU e e, he] at this; exact this
 have h2 : ∀ y ∈ R, (∀ x ∈ L, (y * x).coeff 1 = 0) → y = 0 := by
  rintro y ⟨w, rfl⟩ h
  refine n3 (w * e) fun z => ?_
  rw [n2]
  have := h (e * z) ⟨z, rfl⟩
  change (w * e * (e * z)).coeff 1 = 0 at this; rw [mU w e, ← mU e e, he] at this
  simpa [mU] using this
 let toDualL : R →ₗ[K] Dual K L :=
  { toFun := fun y =>
     { toFun := fun x => (y.1 * x.1).coeff 1
       map_add' := fun _ _ => by simp [mAd]
       map_smul' := fun r _ => by simp }
    map_add' := fun _ _ => lmE fun _ => by simp [aMl]
    map_smul' := fun r _ => lmE fun _ => by simp }
 let toDualR : L →ₗ[K] Dual K R :=
  { toFun := fun x =>
     { toFun := fun y => (y.1 * x.1).coeff 1
       map_add' := fun _ _ => by simp [aMl]
       map_smul' := fun r _ => by simp }
    map_add' := fun _ _ => lmE fun _ => by simp [mAd]
    map_smul' := fun r _ => lmE fun _ => by simp }
 have hle1 : Module.finrank K R ≤ Module.finrank K L := by
  have hinj : Function.Injective toDualL := fun y₁ y₂ h => by
   have hz : toDualL (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
   have : y₁ - y₂ = 0 := sE (h2 (y₁.1 - y₂.1) (y₁ - y₂).2 fun x hx => by
    have := cA (fun f : Dual K L => f ⟨x, hx⟩) hz
    exact this)
   exact sEZ.mp this
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Subspace.dual_finrank_eq] at h1
 have hle2 : Module.finrank K L ≤ Module.finrank K R := by
  have hinj : Function.Injective toDualR := fun x₁ x₂ h => by
   have hz : toDualR (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
   have : x₁ - x₂ = 0 := sE (h1 (x₁.1 - x₂.1) (x₁ - x₂).2 fun y hy => by
    have := cA (fun f : Dual K R => f ⟨y, hy⟩) hz
    exact this)
   exact sEZ.mp this
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Subspace.dual_finrank_eq] at h1
 exact le_antisymm hle2 hle1
theorem n5 {K : Type*} [Field K] {A : Type*} [Ring A]
 [Algebra K A] [IsSemisimpleModule A A] (e : A) (he : e * e = e) (hne : e ≠ 0)
 (hspan : ∀ z : A, ∃ c : K, e * z * e = c • e) :
 IsSimpleModule A (span A {e}) := by
 set S : Submodule A A := span A {e}
 have he_mem : e ∈ S := subset_span (sMS e)
 refine {
 exists_pair_ne := ⟨⊥, ⊤, fun h => hne (by
  have hmem0 : (⟨e, he_mem⟩ : S) ∈ (⊥ : Submodule A S) := h ▸ mem_top
  exact cA Subtype.val ((mem_bot A).mp hmem0))⟩
 eq_bot_or_eq_top := ?_ }
 · intro U
   by_cases hU : U = ⊥
   · exact inl hU
   · right
     let U' : Submodule A A := U.map S.subtype
     obtain ⟨W, hUW⟩ := exists_isCompl U'
     have he_sup : e ∈ U' ⊔ W := by rw [hUW.sup_eq_top]; trivial
     obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp he_sup
     have hcu : ∃ c : K, e * u = c • e := by
      obtain ⟨u0, hu0, rfl⟩ := hu
      obtain ⟨z, hz⟩ := mem_span_singleton.mp u0.2
      obtain ⟨c, hc⟩ := hspan z
      exact ⟨c, by change e * u0.1 = c • e; rw [← hz]; simpa [sEm, mU] using hc⟩
     obtain ⟨c, hc⟩ := hcu
     have heu_U : e * u ∈ U' := U'.smul_mem e hu
     have hew_W : e * w ∈ W := W.smul_mem e hw
     by_cases hc0 : c = 0
     ·
      have hew : e * w = e := by
       have := cA (e * ·) huw
       rw [mAd, he, hc, hc0, zero_smul, zero_add] at this; exact this
      have hSW : S ≤ W := span_le.mpr fun x hx => by
       rw [Set.mem_singleton_iff.mp hx, ← hew]; exact hew_W
      have hU'bot : U' = ⊥ := by
       refine le_bot_iff.mp ?_
       calc U' ≤ U' ⊓ W := le_inf le_rfl (by
         intro x hx
         obtain ⟨x0, _, rfl⟩ := hx
         exact hSW x0.2)
        _ = ⊥ := hUW.inf_eq_bot
      exfalso; apply hU
      rw [eq_bot_iff]; intro x hx
      have : x.1 ∈ U' := ⟨x, hx, rfl⟩
      rw [hU'bot] at this; exact sE this
     ·
      have he_U : e ∈ U' := by
       have : c⁻¹ • (e * u) = e := by rw [hc, sSS, inv_mul_cancel₀ hc0, one_smul]
       rw [← this, Algebra.smul_def]; exact U'.smul_mem (algebraMap K A c⁻¹) heu_U
      rw [eq_top_iff]; intro x _
      have hxU : x.1 ∈ U' := by
       obtain ⟨z, hz⟩ := mem_span_singleton.mp x.2
       rw [← hz]; exact U'.smul_mem z he_U
      obtain ⟨x0, hx0, heq⟩ := hxU
      exact (sE heq) ▸ hx0
end P7
end FileP7
section FileP8
open scoped BigOperators Matrix TensorProduct
open MonoidAlgebra
namespace P8
open LinearMap (comp_apply add_comp comp_add smul_comp comp_smul coe_mk id_apply add_apply range
 ker)
open Submodule (mem_bot mem_top subset_span zero_mem add_mem smul_mem sum_mem span_induction span_le
 mem_span_singleton)
abbrev TS (K : Type*) (n : ℕ) (S : Finset (ℕ × ℕ)) : Type _ := (S → Fin n) → K
def RowPerm (S : Finset (ℕ × ℕ)) : Subgroup (EP S) where
 carrier := {σ | ∀ x : S, (σ x).1.1 = x.1.1}
 mul_mem' {_σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
 one_mem' _ := rfl
 inv_mem' {σ} hσ x := (hσ (σ⁻¹ x)).symm.trans (cA (fun y : S => y.1.1) (σ.apply_symm_apply x))
def ColPerm (S : Finset (ℕ × ℕ)) : Subgroup (EP S) where
 carrier := {τ | ∀ x : S, (τ x).1.2 = x.1.2}
 mul_mem' {_σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
 one_mem' _ := rfl
 inv_mem' {σ} hσ x := (hσ (σ⁻¹ x)).symm.trans (cA (fun y : S => y.1.2) (σ.apply_symm_apply x))
def n6 (K : Type*) [Semiring K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (σ : EP S) : TS K n S →ₗ[K] TS K n S where
 toFun T f := T (f ∘ σ)
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
def rA (K : Type*) [CommSemiring K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (z : MonoidAlgebra K (EP S)) : TS K n S →ₗ[K] TS K n S :=
 z.coeff.sum fun σ c => c • n6 K n S σ
def glAct (K : Type*) [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (g : GLG (Fin n) K) :
 TS K n S →ₗ[K] TS K n S where
 toFun T f := ∑ f' : S → Fin n, (∏ x : S, g.val (f x) (f' x)) * T f'
 map_add' _ _ := funext fun _ =>
  (sc fun _ _ => mAd _ _ _).trans sAD
 map_smul' c _ := funext fun _ =>
  (sc fun _ _ => mul_left_comm _ c _).trans (mSm _ _ c).symm
def gDA (K : Type*) [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (g : GLG (Fin n) K) :
 TS K n S →ₗ[K] TS K n S where
 toFun T f := ∑ f' : S → Fin n, (∏ x : S, (g⁻¹).val (f' x) (f x)) * T f'
 map_add' _ _ := funext fun _ =>
  (sc fun _ _ => mAd _ _ _).trans sAD
 map_smul' c _ := funext fun _ =>
  (sc fun _ _ => mul_left_comm _ c _).trans (mSm _ _ c).symm
lemma n7 {K : Type*} [Semiring K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (σ₁ σ₂ : EP S) :
 (n6 K n S σ₁).comp (n6 K n S σ₂) = n6 K n S (σ₁ * σ₂) := by
 refine lmE fun T => funext fun f => ?_
 change T ((f ∘ σ₁) ∘ σ₂) = T (f ∘ (σ₁ * σ₂)); rfl
lemma n8 {K : Type*} [CommSemiring K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (σ : EP S) (c : K) :
 rA K n S (single σ c) = c • n6 K n S σ := by
 change (single σ c).coeff.sum (fun τ d => d • n6 K n S τ) = c • n6 K n S σ
 rw [coeff_single, Finsupp.sum_single_index (h := fun τ d => d • n6 K n S τ) (zero_smul _ _)]
lemma n9 {K : Type*} [CommSemiring K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (z₁ z₂ : MonoidAlgebra K (EP S)) :
 rA K n S (z₁ + z₂) = rA K n S z₁ + rA K n S z₂ := by
 change (z₁.coeff + z₂.coeff).sum (fun σ c => c • n6 K n S σ) = _
 exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
lemma o0 {K : Type*} [CommSemiring K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (r : K) (z : MonoidAlgebra K (EP S)) :
 rA K n S (r • z) = r • rA K n S z := by
 induction z using MonoidAlgebra.induction_linear with
 | zero =>
  have h0 : rA K n S 0 = 0 := by change (0 : EP S →₀ K).sum _ = 0; simp
  simp [h0]
 | add z₁ z₂ h₁ h₂ => rw [smul_add, n9, n9, h₁, h₂, smul_add]
 | single σ c =>
  rw [smul_single, sEm, n8, n8, mul_smul]
lemma o3 {K : Type*} [CommSemiring K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (z₁ z₂ : MonoidAlgebra K (EP S)) :
 rA K n S (z₁ * z₂) = (rA K n S z₁).comp (rA K n S z₂) := by
 induction z₁ using MonoidAlgebra.induction_linear with
 | zero =>
  change rA K n S 0 = (rA K n S 0).comp _
  have h0 : rA K n S 0 = 0 := by change (0 : EP S →₀ K).sum _ = 0; simp
  simp [h0]
 | add x₁ x₂ h₁ h₂ => rw [aMl, n9, n9, h₁, h₂, add_comp]
 | single σ c =>
  induction z₂ using MonoidAlgebra.induction_linear with
  | zero =>
   have h0 : rA K n S 0 = 0 := by change (0 : EP S →₀ K).sum _ = 0; simp
   simp [h0]
  | add y₁ y₂ h₁ h₂ => rw [mAd, n9, n9, h₁, h₂, comp_add]
  | single τ d =>
   rw [sMs, n8, n8, n8, smul_comp, comp_smul, sSS, n7]
lemma o4 {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (g : GLG (Fin n) K) (σ : EP S) :
 (glAct K n S g).comp (n6 K n S σ) =
 (n6 K n S σ).comp (glAct K n S g) := by
 refine lmE fun T => funext fun f => ?_
 change ∑ f' : S → Fin n, (∏ x : S, g.val (f x) (f' x)) * T (f' ∘ σ) =
  ∑ f' : S → Fin n, (∏ x : S, g.val (f (σ x)) (f' x)) * T f'
 rw [← sum_comp (arrowCongr σ (refl (Fin n))) (fun f' =>
  (∏ x : S, g.val (f x) (f' x)) * T (f' ∘ σ))]
 refine sc fun f' _ => ?_
 congr 1
 · change ∏ x : S, g.val (f x) (f' (σ.symm x)) = ∏ x : S, g.val (f (σ x)) (f' x)
   rw [← prod_comp σ (fun x => g.val (f x) (f' (σ.symm x)))]
   simp
 · change T ((fun x => f' (σ.symm x)) ∘ σ) = T f'
   congr 1; ext x; simp
lemma o5 {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (g : GLG (Fin n) K) (σ : EP S) :
 (gDA K n S g).comp (n6 K n S σ) =
 (n6 K n S σ).comp (gDA K n S g) := by
 refine lmE fun T => funext fun f => ?_
 change ∑ f' : S → Fin n, (∏ x : S, (g⁻¹).val (f' x) (f x)) * T (f' ∘ σ) =
  ∑ f' : S → Fin n, (∏ x : S, (g⁻¹).val (f' x) (f (σ x))) * T f'
 rw [← sum_comp (arrowCongr σ (refl (Fin n))) (fun f' =>
  (∏ x : S, (g⁻¹).val (f' x) (f x)) * T (f' ∘ σ))]
 refine sc fun f' _ => ?_
 congr 1
 · change ∏ x : S, (g⁻¹).val (f' (σ.symm x)) (f x) = ∏ x : S, (g⁻¹).val (f' x) (f (σ x))
   rw [← prod_comp σ (fun x => (g⁻¹).val (f' (σ.symm x)) (f x))]
   simp
 · change T ((fun x => f' (σ.symm x)) ∘ σ) = T f'
   congr 1; ext x; simp
lemma o6 {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (g : GLG (Fin n) K) (z : MonoidAlgebra K (EP S)) :
 (glAct K n S g).comp (rA K n S z) =
 (rA K n S z).comp (glAct K n S g) := by
 induction z using MonoidAlgebra.induction_linear with
 | zero =>
  have h0 : rA K n S 0 = 0 := by change (0 : EP S →₀ K).sum _ = 0; simp
  simp [h0]
 | add z₁ z₂ h₁ h₂ => rw [n9, comp_add, add_comp, h₁, h₂]
 | single σ c =>
  rw [n8, comp_smul, smul_comp, o4]
lemma o7 {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (g : GLG (Fin n) K) (z : MonoidAlgebra K (EP S)) :
 (gDA K n S g).comp (rA K n S z) =
 (rA K n S z).comp (gDA K n S g) := by
 induction z using MonoidAlgebra.induction_linear with
 | zero =>
  have h0 : rA K n S 0 = 0 := by change (0 : EP S →₀ K).sum _ = 0; simp
  simp [h0]
 | add z₁ z₂ h₁ h₂ => rw [n9, comp_add, add_comp, h₁, h₂]
 | single σ c =>
  rw [n8, comp_smul, smul_comp, o5]
lemma o8 {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (g : GLG (Fin n) K) (x y : TS K n S) :
 ∑ f : S → Fin n, glAct K n S g x f * gDA K n S g y f = ∑ f : S → Fin n, x f * y f := by
 have hmul : ∀ f₁ f₂ : S → Fin n,
  ∑ f : S → Fin n, (∏ s : S, g.val (f s) (f₁ s)) * (∏ s : S, (g⁻¹).val (f₂ s) (f s)) =
   if f₁ = f₂ then 1 else 0 := by
  intro f₁ f₂
  calc ∑ f : S → Fin n, (∏ s : S, g.val (f s) (f₁ s)) * (∏ s : S, (g⁻¹).val (f₂ s) (f s))
    = ∑ f : S → Fin n, ∏ s : S, ((g⁻¹).val (f₂ s) (f s) * g.val (f s) (f₁ s)) := by
        refine sc fun f _ => ?_
        rw [mCm, ← prod_mul_distrib]
   _ = ∏ s : S, ∑ i : Fin n, (g⁻¹).val (f₂ s) i * g.val i (f₁ s) :=
    (Fintype.prod_sum (fun s i => (g⁻¹).val (f₂ s) i * g.val i (f₁ s))).symm
   _ = ∏ s : S, (if f₂ s = f₁ s then (1 : K) else 0) := by
        refine prod_congr rfl fun s _ => ?_
        have hinv : (g⁻¹).val * g.val = 1 := by change ((g⁻¹ * g).val) = 1; rw [inv_mul_cancel]; rfl
        have he := cG (cG hinv (f₂ s)) (f₁ s)
        simpa [Matrix.mul_apply, one_apply] using he
   _ = if f₁ = f₂ then 1 else 0 := by
        by_cases h : f₁ = f₂
        · subst h; simp
        · rw [iN h]
          have hex : ∃ s : S, f₂ s ≠ f₁ s := by
           by_contra hall; push Not at hall; exact h (funext fun s => (hall s).symm)
          obtain ⟨s, hs⟩ := hex
          exact prod_eq_zero (mUn s) (iN hs)
 calc ∑ f : S → Fin n, glAct K n S g x f * gDA K n S g y f
   = ∑ f : S → Fin n, ∑ f₁ : S → Fin n, ∑ f₂ : S → Fin n,
    ((∏ s : S, g.val (f s) (f₁ s)) * (∏ s : S, (g⁻¹).val (f₂ s) (f s))) * (x f₁ * y f₂) := by
       refine sc fun f _ => ?_
       change (∑ f₁, (∏ s, g.val (f s) (f₁ s)) * x f₁) *
        (∑ f₂, (∏ s, (g⁻¹).val (f₂ s) (f s)) * y f₂) = _
       rw [sum_mul]
       refine sc fun f₁ _ => ?_
       rw [mSm]
       refine sc fun f₂ _ => by ring
  _ = ∑ f₁ : S → Fin n, ∑ f₂ : S → Fin n,
   (∑ f : S → Fin n, (∏ s : S, g.val (f s) (f₁ s)) * (∏ s : S, (g⁻¹).val (f₂ s) (f s))) *
    (x f₁ * y f₂) := by
   rw [sum_comm]
   refine sc fun f₁ _ => ?_
   rw [sum_comm]
   refine sc fun f₂ _ => by rw [← sum_mul]
  _ = ∑ f₁ : S → Fin n, x f₁ * y f₁ := by
       refine sc fun f₁ _ => ?_
       rw [sSu f₁]
       · rw [hmul f₁ f₁, iP rfl, oM]
       · intro f₂ _ hne; rw [hmul f₁ f₂, iN hne.symm, zM]
       · intro hm; exact absurd (mUn _) hm
end P8
end FileP8
section FileP9
open MonoidAlgebra
namespace P9
open LinearMap (comp_apply add_comp comp_add smul_comp comp_smul coe_mk id_apply add_apply range
 ker)
open Submodule (mem_bot mem_top subset_span zero_mem add_mem smul_mem sum_mem span_induction span_le
 mem_span_singleton)
section AbstractWedderburn
variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
variable [FiniteDimensional K A] [IsSemisimpleModule A A]
def lId (e : A) : Submodule A A := span A {e}
def tId (e : A) : Submodule A A := ⨆ f : lId e →ₗ[A] A, range f
lemma o9 (e : A) (x : A) : x ∈ lId e ↔ ∃ a : A, a * e = x := mem_span_singleton
lemma p3 (e : A) (a b : A) :
 a * e * b ∈ tId e := by
 let f : lId e →ₗ[A] A :=
  { toFun := fun x => x.1 * b
    map_add' := fun _ _ => aMl _ _ _
    map_smul' := fun r _ => mU r _ b }
 have hmem : a * e ∈ lId e := (o9 e _).mpr ⟨a, rfl⟩
 exact Submodule.mem_iSup_of_mem f (mem_range_self f ⟨a * e, hmem⟩)
lemma p4 (e : A) (x b : A) (hx : x ∈ tId e) :
 x * b ∈ tId e := by
 let mulR : A →ₗ[A] A :=
  { toFun := fun y => y * b
    map_add' := fun _ _ => aMl _ _ _
    map_smul' := fun r _ => mU r _ b }
 have hle : tId e ≤ (tId e).comap mulR := by
  refine iSup_le fun f => ?_
  rintro y ⟨x0, rfl⟩; exact Submodule.mem_iSup_of_mem (mulR.comp f) ⟨x0, rfl⟩
 exact hle hx
lemma p5 (e : A) (he : e * e = e)
 (hspan : ∀ z : A, ∃ c : K, e * z * e = c • e)
 (φ : lId e →ₗ[A] lId e) :
 ∃ c : K, ∀ x, φ x = c • x := by
 have he_mem : e ∈ lId e := subset_span (sMS e)
 obtain ⟨z, hz⟩ := (o9 e _).mp (φ ⟨e, he_mem⟩).2
 obtain ⟨c, hc⟩ := hspan z
 have hfe : (φ ⟨e, he_mem⟩).1 = c • e := by
  have h1 : (φ ⟨e, he_mem⟩).1 = e * (φ ⟨e, he_mem⟩).1 := by
   have := cA Subtype.val (φ.map_smul e ⟨e, he_mem⟩)
   have he_eq : (e • (⟨e, he_mem⟩ : lId e)) = ⟨e, he_mem⟩ := sE he
   rw [he_eq] at this; exact this
  rw [h1, ← hz, ← mU, hc]
 refine ⟨c, fun x => ?_⟩
 obtain ⟨a, ha⟩ := (o9 e x.1).mp x.2
 apply sE
 have hx_eq : x = a • ⟨e, he_mem⟩ := sE (by simpa [sEm] using ha.symm)
 rw [hx_eq, φ.map_smul]; change a * (φ ⟨e, he_mem⟩).1 = c • (a * e); rw [hfe, mSC]
lemma p6 (e₁ e₂ : A) (he₁ : e₁ * e₁ = e₁)
 (horth : ∀ z : A, e₁ * z * e₂ = 0)
 (φ : lId e₁ →ₗ[A] lId e₂) :
 φ = 0 := by
 have he1 : e₁ ∈ lId e₁ := subset_span (sMS e₁)
 have hfe : (φ ⟨e₁, he1⟩).1 = 0 := by
  have h1 : (φ ⟨e₁, he1⟩).1 = e₁ * (φ ⟨e₁, he1⟩).1 := by
   have := cA Subtype.val (φ.map_smul e₁ ⟨e₁, he1⟩)
   have he_eq : (e₁ • (⟨e₁, he1⟩ : lId e₁)) = ⟨e₁, he1⟩ := sE he₁
   rw [he_eq] at this; exact this
  obtain ⟨z, hz⟩ := (o9 e₂ _).mp (φ ⟨e₁, he1⟩).2
  rw [h1, ← hz, ← mU, horth z]
 refine lmE fun x => sE ?_
 obtain ⟨a, ha⟩ := (o9 e₁ x.1).mp x.2
 have hx_eq : x = a • ⟨e₁, he1⟩ := sE (by simpa [sEm] using ha.symm)
 rw [hx_eq, φ.map_smul]; change a * (φ ⟨e₁, he1⟩).1 = 0; rw [hfe, mZe]
lemma p7 {M₁ M₂ : Type*} [AddCommGroup M₁] [Module A M₁]
 [AddCommGroup M₂] [Module A M₂] [IsSimpleModule A M₁] [IsSimpleModule A M₂]
 (h : ∀ f : M₁ →ₗ[A] M₂, f = 0) (g : M₂ →ₗ[A] M₁) : g = 0 := by
 by_contra hg
 have hinj : Function.Injective g := by
  rw [iIm]
  have hker := (eq_bot_or_eq_top (ker g)).resolve_right fun htop =>
   hg (lmE fun x => (mem_ker.mp (htop ▸ mem_top)))
  intro x hx; exact (mem_bot A).mp (hker ▸ hx)
 have hsurj : fS g := by
  have hrange := (eq_bot_or_eq_top (range g)).resolve_left fun hbot =>
   hg (lmE fun x => (mem_bot A).mp (hbot ▸ ⟨x, rfl⟩))
  intro y; exact (hrange ▸ mem_top : y ∈ range g)
 let eqv : M₂ ≃ₗ[A] M₁ := ofBijective g ⟨hinj, hsurj⟩
 have h0 : eqv.symm.toLinearMap = 0 := h eqv.symm.toLinearMap
 haveI : Nontrivial M₂ := IsSimpleModule.nontrivial A M₂
 obtain ⟨x, hx⟩ := exists_ne (0 : M₂)
 have h1 : eqv.symm (eqv x) = 0 := by change eqv.symm.toLinearMap (eqv x) = 0; rw [h0]; rfl
 rw [eqv.symm_apply_apply] at h1; exact hx h1
def p8 (e : A) (he : e * e = e) :
 (lId e →ₗ[A] A) ≃ₗ[K] range (mulLeft K e) where
 toFun f := ⟨f ⟨e, subset_span (sMS e)⟩, by
  refine ⟨f ⟨e, subset_span (sMS e)⟩, ?_⟩
  have := f.map_smul e ⟨e, subset_span (sMS e)⟩
  have he_eq : (e • (⟨e, subset_span (sMS e)⟩ : lId e)) = ⟨e, subset_span (sMS e)⟩ := sE he
  rw [he_eq] at this; exact this.symm⟩
 invFun w :=
  { toFun := fun x => x.1 * w.1
    map_add' := fun _ _ => aMl _ _ _
    map_smul' := fun r _ => mU r _ _ }
 left_inv f := lmE fun x => by
  obtain ⟨a, ha⟩ := (o9 e x.1).mp x.2
  have hx_eq : x = a • ⟨e, subset_span (sMS e)⟩ := sE (by simpa [sEm] using ha.symm)
  rw [hx_eq]; change (a • e) * f ⟨e, subset_span (sMS e)⟩ = (f (a • ⟨e, subset_span (sMS e)⟩))
  rw [f.map_smul, sEm, sEm, mU]; congr 1
  have := f.map_smul e ⟨e, subset_span (sMS e)⟩
  have he_eq : (e • (⟨e, subset_span (sMS e)⟩ : lId e)) = ⟨e, subset_span (sMS e)⟩ := sE he
  rw [he_eq] at this; exact this.symm
 right_inv w := sE <| by
  obtain ⟨z, hz⟩ := w.2
  change e * w.1 = w.1; rw [← hz]; change e * (e * z) = e * z; rw [← mU, he]
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
lemma p9 {M : Type*} [AddCommGroup M] [Module K M] [Module A M]
 [IsScalarTower K A M] [FiniteDimensional K M] (U : Submodule A M) (hU : U ≠ ⊥) :
 ∃ L : Submodule A M, L ≤ U ∧ IsSimpleModule A L := by
 have hpos : ∀ m : ℕ, ∀ V : Submodule A M, V ≠ ⊥ → Module.finrank K (V.restrictScalars K) = m →
  ∃ L : Submodule A M, L ≤ V ∧ IsSimpleModule A L := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
   intro V hV hm
   by_cases hsimp : IsSimpleModule A V
   · exact ⟨V, le_rfl, hsimp⟩
   · haveI : Nontrivial V := by
      obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      exact ⟨⟨⟨x, hx⟩, 0, fun h => hne (cA Subtype.val h)⟩⟩
     have hex : ∃ W : Submodule A V, W ≠ ⊥ ∧ W ≠ ⊤ := by
      by_contra hall; push Not at hall
      refine hsimp { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun W => ?_ }
      by_cases hW : W = ⊥
      · exact inl hW
      · exact inr (hall W hW)
     obtain ⟨W, hWbot, hWtop⟩ := hex
     set W' : Submodule A M := W.map V.subtype
     have hW'le : W' ≤ V := fun _ ⟨y, _, hy⟩ => hy ▸ y.2
     have hW'ne : W' ≠ ⊥ := by
      obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
      intro h0; exact hne (sE ((mem_bot A).mp (h0 ▸ ⟨y, hy, rfl⟩)))
     have hW'lt : Module.finrank K (W'.restrictScalars K) < m := by
      rw [← hm]
      refine Submodule.finrank_lt_finrank_of_lt (lLE hW'le fun heq => hWtop ?_)
      rw [eq_top_iff]; intro y _
      have : y.1 ∈ W'.restrictScalars K := heq.symm ▸ y.2
      obtain ⟨z, hz, hzy⟩ := this
      exact (sE hzy) ▸ hz
     obtain ⟨L, hLW', hL⟩ := ih _ hW'lt W' hW'ne rfl
     exact ⟨L, le_trans hLW' hW'le, hL⟩
 exact hpos (Module.finrank K (U.restrictScalars K)) U hU rfl
lemma q1 (e : A) (he : e * e = e)
 [IsSimpleModule A (lId e)]
 (hspan : ∀ z : A, ∃ c : K, e * z * e = c • e)
 (hdim_eq : Module.finrank K (range (mulLeft K e)) = Module.finrank K ((lId e).restrictScalars K)) :
 Module.finrank K ((tId e).restrictScalars K) =
  Module.finrank K ((lId e).restrictScalars K) ^ 2 := by
 classical
 have hhom_dim : Module.finrank K (lId e →ₗ[A] A) =
  Module.finrank K ((lId e).restrictScalars K) := by
  rw [(p8 e he).finrank_eq, hdim_eq]
 set r := Module.finrank K (lId e →ₗ[A] A)
 let B : Basis (Fin r) K (lId e →ₗ[A] A) := Module.finBasisOfFinrankEq K (lId e →ₗ[A] A) rfl
 let Ψ : (Fin r → lId e) →ₗ[A] A :=
  { toFun := fun v => ∑ i : Fin r, B i (v i)
    map_add' := fun u v => by simp only [Pi.add_apply, mA, sAD]
    map_smul' := fun a v => by simp only [pSa, mX, RingHom.id_apply, smul_sum] }
 have hrange : range Ψ = tId e := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change ∑ i : Fin r, B i (v i) ∈ ⨆ f : lId e →ₗ[A] A, range f
    exact sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (B i) (mem_range_self _ _)
  · refine iSup_le fun f => ?_
    rintro _ ⟨x, rfl⟩
    have hf : f = ∑ i : Fin r, B.repr f i • B i := (B.sum_repr f).symm
    rw [hf, LinearMap.sum_apply]
    refine ⟨fun i => (B.repr f i) • x, ?_⟩
    change ∑ i : Fin r, B i ((B.repr f i) • x) = ∑ i : Fin r, ((B.repr f i) • B i) x
    refine sc fun i _ => ?_
    change B i ((B.repr f i) • x) = (B.repr f i) • B i x
    rw [← aMS A (B.repr f i) x, (B i).map_smul, aMS]
 have hinj : Function.Injective Ψ := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  obtain ⟨L, hLker, hLsimp⟩ := p9 (K := K) (ker Ψ) hne
  haveI := hLsimp
  haveI : Nontrivial L := IsSimpleModule.nontrivial A L
  obtain ⟨v0, hv0_ne⟩ := exists_ne (0 : L)
  have hex_i : ∃ i : Fin r, v0.1 i ≠ 0 := by
   by_contra hall; push Not at hall; exact hv0_ne (sE (funext hall))
  obtain ⟨i, hi⟩ := hex_i
  let πi : L →ₗ[A] lId e :=
   { toFun := fun v => v.1 i
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }
  have hπ_ne : πi ≠ 0 := fun h => hi (cA (fun f => f v0) h)
  have hπ_inj : Function.Injective πi := by
   rw [iIm]
   have hk := (eq_bot_or_eq_top (ker πi)).resolve_right fun htop =>
    hπ_ne (lmE fun v => mem_ker.mp (htop ▸ mem_top))
   intro v hv; exact (mem_bot A).mp (hk ▸ hv)
  have hπ_surj : fS πi := by
   have hr := (eq_bot_or_eq_top (range πi)).resolve_left fun hbot =>
    hπ_ne (lmE fun v => (mem_bot A).mp (hbot ▸ ⟨v, rfl⟩))
   intro x; exact (hr ▸ mem_top : x ∈ range πi)
  let iso : L ≃ₗ[A] lId e := ofBijective πi ⟨hπ_inj, hπ_surj⟩
  have hcoeff : ∀ j : Fin r, ∃ c : K, ∀ x : lId e, (iso.symm x).1 j = c • x := by
   intro j
   let φj : lId e →ₗ[A] lId e :=
    { toFun := fun x => (iso.symm x).1 j
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
   exact p5 e he hspan φj
  choose c hc using hcoeff
  have hci : c i = 1 := by
   have he_mem : e ∈ lId e := subset_span (sMS e)
   have h1 := hc i ⟨e, he_mem⟩
   have h2 : (iso.symm ⟨e, he_mem⟩).1 i = e := cA Subtype.val (iso.apply_symm_apply ⟨e, he_mem⟩)
   have h3 : c i • e = e := by
    have := cA Subtype.val h1; rw [h2] at this; exact this.symm
   by_contra hne1
   have hsub : (c i - 1) • e = 0 := by rw [sub_smul, one_smul, h3, sub_self]
   have he0 : e = 0 := (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)
   have hbot : (⊥ : Submodule A (lId e)) = ⊤ := eq_top_iff.mpr fun x _ => by
    obtain ⟨a, ha⟩ := (o9 e x.1).mp x.2
    have hx0 : x = 0 := sE (by change x.1 = 0; rw [← ha, he0, mZe])
    simp [hx0]
   exact bot_ne_top hbot
  have hlin : ∑ j : Fin r, c j • B j = 0 := by
   refine lmE fun x => ?_
   rw [LinearMap.sum_apply, LinearMap.zero_apply]
   have hmem : (iso.symm x).1 ∈ ker Ψ := hLker (iso.symm x).2
   have hz : Ψ (iso.symm x).1 = 0 := mem_ker.mp hmem
   rw [← hz]
   refine sc fun j _ => ?_
   change c j • B j x = B j ((iso.symm x).1 j); rw [hc j x, ← aMS A (c j) x, (B j).map_smul, aMS]
  have hzero : c i = 0 := by
   have hli := Fintype.linearIndependent_iff.mp B.linearIndependent c hlin
   exact hli i
  simp [hci] at hzero
 have heqv : (Fin r → lId e) ≃ₗ[K] (tId e).restrictScalars K := ofBijective
   ((Ψ.restrictScalars K).codRestrict ((tId e).restrictScalars K)
    fun v => hrange ▸ mem_range_self Ψ v)
   ⟨fun u v h => hinj (cA Subtype.val h), fun y => by
    have hy : y.1 ∈ range Ψ := hrange.symm ▸ y.2
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, sE hv⟩⟩
 rw [← heqv.finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ,
  Fintype.card_fin, sEm, hhom_dim, sq]
 rfl
lemma q2 {ι : Type*} [Fintype ι] {M : Type*}
 [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
 (e : ι → A) (hU : ∀ j, Submodule A M)
 (hsurj : ∀ j, ∃ (r : ℕ) (f : (Fin r → lId (e j)) →ₗ[A] M), range f = hU j)
 {L : Submodule A M} [IsSimpleModule A L] (hL : L ≤ ⨆ j, hU j) :
 ∃ j : ι, ∃ g : L →ₗ[A] lId (e j), g ≠ 0 := by
 choose r f hf using hsurj
 let dom := ∀ j : ι, Fin (r j) → lId (e j)
 let Φ : dom →ₗ[A] M :=
  { toFun := fun v => ∑ j : ι, f j (v j)
    map_add' := fun u v => by
     change ∑ j : ι, f j (u j + v j) = ∑ j : ι, f j (u j) + ∑ j : ι, f j (v j); simp only [mA, sAD]
    map_smul' := fun a v => by
     change ∑ j : ι, f j (a • v j) = a • ∑ j : ι, f j (v j)
     simp only [mX, smul_sum] }
 have hrange : range Φ = ⨆ j, hU j := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j (hf j ▸ mem_range_self _ _)
  · refine iSup_le fun j => ?_
    rw [← hf j]; rintro _ ⟨vj, rfl⟩
    classical
    refine ⟨fun j' => if h : j' = j then h ▸ vj else 0, ?_⟩
    change ∑ j' : ι, f j' (if h : j' = j then h ▸ vj else 0) = f j vj; rw [sSu j]
    · simp
    · intro j' _ hne; simp [hne]
    · intro hm; exact absurd (mUn _) hm
 obtain ⟨C, hKC⟩ := exists_isCompl (ker Φ)
 haveI : Nontrivial L := IsSimpleModule.nontrivial A L
 obtain ⟨x0, hx0⟩ := exists_ne (0 : L)
 have hx_mem : x0.1 ∈ range Φ := hrange.symm ▸ hL x0.2
 let pC : C →ₗ[A] range Φ :=
  (Φ.comp C.subtype).codRestrict (range Φ) (fun c => mem_range_self Φ c.1)
 have hpC_bij : fB pC := by
  constructor
  · intro c₁ c₂ h
    have hz : c₁.1 - c₂.1 ∈ ker Φ := by
     have := cA Subtype.val h
     exact sEZ.mpr this |> fun he => by show Φ (c₁.1 - c₂.1) = 0; rw [map_sub]; exact he
    have hmem : c₁.1 - c₂.1 ∈ ker Φ ⊓ C := ⟨hz, C.sub_mem c₁.2 c₂.2⟩
    rw [hKC.inf_eq_bot] at hmem; exact sE (sEZ.mp ((mem_bot A).mp hmem))
  · rintro ⟨y, v, rfl⟩
    have hv : v ∈ ker Φ ⊔ C := by rw [hKC.sup_eq_top]; trivial
    obtain ⟨k, hk, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
    refine ⟨⟨c, hc⟩, sE ?_⟩
    change Φ c = Φ (k + c); rw [mA, mem_ker.mp hk, zero_add]
 let sec := (ofBijective pC hpC_bij).symm
 let incl : L →ₗ[A] dom :=
  C.subtype.comp (sec.toLinearMap.comp (Submodule.inclusion (hrange.symm ▸ hL)))
 have hincl_ne : incl x0 ≠ 0 := by
  intro h0
  have h1 : Φ (incl x0) = x0.1 := by
   have := cA Subtype.val ((ofBijective pC hpC_bij).apply_symm_apply
    ⟨x0.1, hrange.symm ▸ hL x0.2⟩)
   exact this
  rw [h0, mZ] at h1; exact hx0 (sE h1.symm)
 have hex : ∃ j : ι, ∃ k : Fin (r j), incl x0 j k ≠ 0 := by
  by_contra hall; push Not at hall
  exact hincl_ne (funext fun j => funext fun k => hall j k)
 obtain ⟨j, k, hjk⟩ := hex
 exact ⟨j, {
  toFun := fun v => incl v j k
  map_add' := fun x₁ x₂ => by
   change (incl (x₁ + x₂)) j k = incl x₁ j k + incl x₂ j k
   rw [mA]; rfl
  map_smul' := fun a x₁ => by
   change (incl (a • x₁)) j k = a • incl x₁ j k
   rw [mX]; rfl }, fun h => hjk (cA (fun g => g x0) h)⟩
include K in
lemma q3 {ι : Type*} [Fintype ι] (e : ι → A)
 [∀ i, IsSimpleModule A (lId (e i))]
 (hnom : ∀ i j, i ≠ j → ∀ f : lId (e i) →ₗ[A] lId (e j), f = 0) :
 iSupIndep (fun i => tId (e i)) := by
 classical
 have hsurj : ∀ j : ι, ∃ (r : ℕ) (f : (Fin r → lId (e j)) →ₗ[A] A),
  range f = tId (e j) := fun j => by
  let r := Module.finrank K (lId (e j) →ₗ[A] A)
  let B : Basis (Fin r) K (lId (e j) →ₗ[A] A) :=
   Module.finBasisOfFinrankEq K (lId (e j) →ₗ[A] A) rfl
  refine ⟨r, {
   toFun := fun v => ∑ k : Fin r, B k (v k)
   map_add' := fun _ _ => by simp only [Pi.add_apply, mA, sAD]
   map_smul' := fun a v => by
    change ∑ k : Fin r, B k (a • v k) = a • ∑ k : Fin r, B k (v k)
    simp only [mX, smul_sum] }, ?_⟩
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change ∑ k : Fin r, B k (v k) ∈ ⨆ f : lId (e j) →ₗ[A] A, range f
    exact sum_mem _ fun k _ => Submodule.mem_iSup_of_mem (B k) (mem_range_self _ _)
  · refine iSup_le fun f => ?_
    rintro _ ⟨x, rfl⟩
    have hf : f = ∑ k : Fin r, B.repr f k • B k := (B.sum_repr f).symm
    rw [hf, LinearMap.sum_apply]
    refine ⟨fun k => (B.repr f k) • x, ?_⟩
    change ∑ k : Fin r, B k ((B.repr f k) • x) = ∑ k : Fin r, ((B.repr f k) • B k) x
    refine sc fun k _ => ?_
    change B k ((B.repr f k) • x) = (B.repr f k) • B k x
    rw [← aMS A (B.repr f k) x, (B k).map_smul, aMS]
 rw [iSupIndep_def]; intro i; rw [disjoint_iff]
 by_contra hne
 obtain ⟨L, hLle, hLsimp⟩ := p9 (K := K)
  (tId (e i) ⊓ ⨆ (j) (_ : j ≠ i), tId (e j)) hne
 haveI := hLsimp
 have h1 : ∃ g : L →ₗ[A] lId (e i), g ≠ 0 := by
  have hL1 : L ≤ ⨆ (_ : Unit), tId (e i) := by simpa using le_trans hLle inf_le_left
  obtain ⟨_, g, hg⟩ := q2 (K := K) (fun _ : Unit => e i)
   (fun _ => tId (e i)) (fun _ => hsurj i) hL1
  exact ⟨g, hg⟩
 have h2 : ∃ j : {j : ι // j ≠ i}, ∃ g : L →ₗ[A] lId (e j.1), g ≠ 0 := by
  have hL2 : L ≤ ⨆ j : {j : ι // j ≠ i}, tId (e j.1) := by
   calc L ≤ ⨆ (j) (_ : j ≠ i), tId (e j) := le_trans hLle inf_le_right
    _ = ⨆ j : {j : ι // j ≠ i}, tId (e j.1) := by simp [iSup_subtype]
  exact q2 (K := K) (fun j : {j : ι // j ≠ i} => e j.1)
   (fun j => tId (e j.1)) (fun j => hsurj j.1) hL2
 obtain ⟨g1, hg1⟩ := h1
 obtain ⟨⟨j, hji⟩, g2, hg2⟩ := h2
 have hg1_bij : fB g1 := ⟨by
  rw [iIm]
  have hk := (eq_bot_or_eq_top (ker g1)).resolve_right fun ht =>
   hg1 (lmE fun x => mem_ker.mp (ht ▸ mem_top))
  intro x hx; exact (mem_bot A).mp (hk ▸ hx), by
  have hr := (eq_bot_or_eq_top (range g1)).resolve_left fun hb =>
   hg1 (lmE fun x => (mem_bot A).mp (hb ▸ ⟨x, rfl⟩))
  intro y; exact (hr ▸ mem_top : y ∈ range g1)⟩
 let iso1 := ofBijective g1 hg1_bij
 have h0 : g2.comp iso1.symm.toLinearMap = 0 := hnom i j hji.symm _
 haveI : Nontrivial L := IsSimpleModule.nontrivial A L
 have : g2 = 0 := lmE fun x => by
  have := cA (fun f => f (iso1 x)) h0
  simpa [iso1.symm_apply_apply] using this
 exact hg2 this
lemma q4 (e : A) (he : e * e = e)
 [IsSimpleModule A (lId e)]
 (hspan : ∀ z : A, ∃ c : K, e * z * e = c • e)
 (J : Submodule A A) (hJ_right : ∀ x ∈ J, ∀ b : A, x * b ∈ J)
 (hJ_le : J ≤ tId e) (hJ_ne : J ≠ ⊥) :
 J = tId e := by
 obtain ⟨L, hLJ, hLsimp⟩ := p9 (K := K) J hJ_ne
 haveI := hLsimp
 let r := Module.finrank K (lId e →ₗ[A] A)
 let B : Basis (Fin r) K (lId e →ₗ[A] A) := Module.finBasisOfFinrankEq K (lId e →ₗ[A] A) rfl
 have hsurj : ∃ (f : (Fin r → lId e) →ₗ[A] A), range f = tId e := by
  refine ⟨ {
   toFun := fun v => ∑ k : Fin r, B k (v k)
   map_add' := fun _ _ => by simp only [Pi.add_apply, mA, sAD]
   map_smul' := fun _ _ => by simp only [pSa, mX, RingHom.id_apply, smul_sum] }, ?_⟩
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change ∑ k : Fin r, B k (v k) ∈ ⨆ f : lId e →ₗ[A] A, range f
    exact sum_mem _ fun k _ => Submodule.mem_iSup_of_mem (B k) (mem_range_self _ _)
  · refine iSup_le fun f => ?_
    rintro _ ⟨x, rfl⟩
    have hf : f = ∑ k : Fin r, B.repr f k • B k := (B.sum_repr f).symm
    rw [hf, LinearMap.sum_apply]
    refine ⟨fun k => (B.repr f k) • x, ?_⟩
    change ∑ k : Fin r, B k ((B.repr f k) • x) = ∑ k : Fin r, ((B.repr f k) • B k) x
    refine sc fun k _ => ?_
    change B k ((B.repr f k) • x) = (B.repr f k) • B k x
    rw [← aMS A (B.repr f k) x, (B k).map_smul, aMS]
 obtain ⟨_, g, hg⟩ := q2 (K := K) (fun _ : Unit => e)
  (fun _ => tId e) (fun _ => ⟨r, hsurj⟩) (by simpa using le_trans hLJ hJ_le)
 have hg_bij : fB g := ⟨by
  rw [iIm]
  have hk := (eq_bot_or_eq_top (ker g)).resolve_right fun ht =>
   hg (lmE fun x => mem_ker.mp (ht ▸ mem_top))
  intro x hx; exact (mem_bot A).mp (hk ▸ hx), by
  have hr := (eq_bot_or_eq_top (range g)).resolve_left fun hb =>
   hg (lmE fun x => (mem_bot A).mp (hb ▸ ⟨x, rfl⟩))
  intro y; exact (hr ▸ mem_top : y ∈ range g)⟩
 let iso := ofBijective g hg_bij
 have he_mem : e ∈ lId e := subset_span (sMS e)
 set w : A := (iso.symm ⟨e, he_mem⟩).1
 have hw_J : w ∈ J := hLJ (iso.symm ⟨e, he_mem⟩).2
 have hw_ne : w ≠ 0 := by
  intro h0
  have h1 : iso.symm ⟨e, he_mem⟩ = 0 := sE h0
  have h2 : (⟨e, he_mem⟩ : lId e) = 0 := by
   have := cA iso h1; rwa [iso.apply_symm_apply, mZ] at this
  have he0 : e = 0 := cA Subtype.val h2
  exact bot_ne_top (eq_top_iff.mpr fun x _ => by
   obtain ⟨a, ha⟩ := (o9 e x.1).mp x.2
   exact (mem_bot A).mpr (sE (by change x.1 = 0; rw [← ha, he0, mZe])) :
   (⊥ : Submodule A (lId e)) = ⊤)
 have hew : e * w = w := by
  have := cA Subtype.val ((iso.symm).map_smul e ⟨e, he_mem⟩)
  have he_eq : (e • (⟨e, he_mem⟩ : lId e)) = ⟨e, he_mem⟩ := sE he
  rw [he_eq] at this; exact this.symm
 have hex_z : ∃ z : A, w * z * e ≠ 0 := by
  by_contra hall; push Not at hall
  set J1 : Submodule A A := ⨆ b : A, span A {w * b}
  have hw_J1 : w ∈ J1 := Submodule.mem_iSup_of_mem 1 (subset_span (by simp))
  have hJ1_ne : J1 ≠ ⊥ := fun h => hw_ne ((mem_bot A).mp (h ▸ hw_J1))
  have hJ1_right : ∀ x ∈ J1, ∀ c : A, x * c ∈ J1 := fun x hx c => by
   let mulR : A →ₗ[A] A :=
    { toFun := fun y => y * c
      map_add' := fun _ _ => aMl _ _ _
      map_smul' := fun r _ => mU r _ c }
   have hle : J1 ≤ J1.comap mulR := iSup_le fun b => span_le.mpr fun t ht => by
    rw [Set.mem_singleton_iff.mp ht]
    exact Submodule.mem_iSup_of_mem (b * c) (subset_span (by
     change w * b * c = w * (b * c); rw [mU]))
   exact hle hx
  have hJ1_sq : ∀ x ∈ J1, ∀ y ∈ J1, x * y = 0 := by
   have hgen : ∀ b₁ b₂ a₁ a₂ : A, (a₁ * (w * b₁)) * (a₂ * (w * b₂)) = 0 := fun b₁ b₂ a₁ a₂ => by
    calc (a₁ * (w * b₁)) * (a₂ * (w * b₂))
      = (a₁ * (w * b₁)) * (a₂ * (e * w * b₂)) := by rw [hew]
     _ = a₁ * ((w * (b₁ * a₂) * e) * (w * b₂)) := by simp only [mU]
     _ = 0 := by rw [hall (b₁ * a₂), zM, mZe]
   have hstep : ∀ y ∈ J1, ∀ b₁ a₁ : A, (a₁ * (w * b₁)) * y = 0 := fun y hy b₁ a₁ => by
    refine iSup_induction' (fun b : A => span A {w * b})
     (motive := fun t _ => (a₁ * (w * b₁)) * t = 0) ?_ (by simp) (fun _ _ _ _ h1 h2 => by
      rw [mAd, h1, h2, add_zero]) hy
    intro b₂ t ht
    obtain ⟨a₂, rfl⟩ := mem_span_singleton.mp ht
    exact hgen b₁ b₂ a₁ a₂
   intro x hx y hy
   refine iSup_induction' (fun b : A => span A {w * b})
    (motive := fun t _ => t * y = 0) ?_ (by simp) (fun _ _ _ _ h1 h2 => by
     rw [aMl, h1, h2, add_zero]) hx
   intro b₁ t ht
   obtain ⟨a₁, rfl⟩ := mem_span_singleton.mp ht
   exact hstep y hy b₁ a₁
  obtain ⟨W, hJW⟩ := exists_isCompl J1
  have h1 : (1 : A) ∈ J1 ⊔ W := by rw [hJW.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  have ha_eq : a = a * b := by
   have := cA (a * ·) hab
   rw [mO, mAd, hJ1_sq a ha a ha, zero_add] at this; exact this.symm
  have ha_W : a ∈ W := by rw [ha_eq]; exact W.smul_mem a hb
  have ha0 : a = 0 := (mem_bot A).mp (hJW.inf_eq_bot ▸ ⟨ha, ha_W⟩)
  have h1W : (1 : A) ∈ W := by rw [← hab, ha0, zero_add]; exact hb
  have hW_top : W = ⊤ := eq_top_iff.mpr fun x _ => by simpa using W.smul_mem x h1W
  exact hJ1_ne (by simpa [hW_top] using hJW.inf_eq_bot)
 obtain ⟨z, hz⟩ := hex_z
 have hcw : ∃ c : K, w * z * e = c • e := by
  obtain ⟨c, hc⟩ := hspan (w * z)
  refine ⟨c, ?_⟩
  have : e * (w * z) * e = w * z * e := by rw [← mU e w z, hew]
  rwa [← this]
 obtain ⟨c, hc⟩ := hcw
 have hc_ne : c ≠ 0 := fun h0 => hz (by rw [hc, h0, zero_smul])
 have he_J : e ∈ J := by
  have h1 : w * z * e ∈ J := hJ_right (w * z) (hJ_right w hw_J z) e
  rw [hc] at h1
  have h2 : algebraMap K A c⁻¹ • (c • e) ∈ J := J.smul_mem (algebraMap K A c⁻¹) h1
  have h3 : algebraMap K A c⁻¹ • (c • e) = e := by
   rw [sEm, ← Algebra.smul_def, sSS, inv_mul_cancel₀ hc_ne, one_smul]
  rwa [h3] at h2
 apply le_antisymm hJ_le
 refine iSup_le fun f => ?_
 rintro _ ⟨x, rfl⟩
 obtain ⟨a, ha⟩ := (o9 e x.1).mp x.2
 have hx_eq : x = a • ⟨e, he_mem⟩ := sE (by simpa [sEm] using ha.symm)
 rw [hx_eq, f.map_smul]
 have hfe : e * f ⟨e, he_mem⟩ = f ⟨e, he_mem⟩ := by
  have := f.map_smul e ⟨e, he_mem⟩
  have he_eq : (e • (⟨e, he_mem⟩ : lId e)) = ⟨e, he_mem⟩ := sE he
  rw [he_eq] at this; exact this.symm
 change a * f ⟨e, he_mem⟩ ∈ J; rw [← hfe, ← mU]
 exact hJ_right (a * e) (J.smul_mem a he_J) (f ⟨e, he_mem⟩)
end AbstractWedderburn
end P9
end FileP9
namespace OMA.Sol
open MonoidAlgebra MvPolynomial TensorProduct
open LinearMap (add_comp comp_add smul_comp comp_smul coe_mk
 codRestrict_apply id_apply range ker
 finrank_range_add_finrank_ker range_eq_top ker_eq_bot)
open Submodule (mem_bot mem_top mem_sup_left mem_sup_right mem_iSup_of_mem
 coe_subtype coe_smul_of_tower subset_span add_mem
 sub_mem smul_mem sum_mem span_induction span_le eq_top_of_finrank_eq
 mem_span_singleton finrank_eq_zero)
open Fintype (card_coe sum_prod_type sum_prod_type' prod_sum_type card_congr
 card_eq)
open Finsupp (single_apply finsetSum_apply prod_single_index prod_add_index')
open scoped BigOperators Matrix TensorProduct
open MonoidAlgebra
open OMA.S_mo_421339
open P1 (pS cF rF mCF mRF)
open P4 (SkewSYT)
open P5 (PO)
open P9 (lId tId)
open P3 (eR)
open P1 (a6 a8 a9 b3 a4 c6 a5)
open P2 (c7)
open P3 (e5 e7 e4 e6 e8 e9 f3)
open P5 (m6 m7)
open P6 (n0)
open P8 (n9 o0 o3 n8 o6 o8)
open P9 (p6 o9 p4 p3)
private abbrev rA := OMA.S_mo_421339.rightAct
private abbrev gDA := OMA.S_mo_421339.glDualAct
private abbrev SkM := OMA.S_mo_421339.SkewSchurMod
private abbrev SM := OMA.S_mo_421339.SchurMod
private abbrev pPt := OMA.S_mo_421339.polyPart
abbrev q5 := OMA.S_mo_421339.ambientAct
abbrev q6 := OMA.S_mo_421339.embedSrc
private abbrev aE := OMA.S_mo_421339.aElem
private abbrev bE := OMA.S_mo_421339.bElem
private abbrev TS := OMA.S_mo_421339.TensorSpace
private abbrev cSp := OMA.S_mo_421339.cellSplit
abbrev cI := @OMA.S_mo_421339.combineIdx
abbrev PA (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) := MonoidAlgebra K (EP S)
lemma q7 (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 aE K S = P1.aE K S := by
 classical
 change (∑ σ ∈ univ.filter _, _) = (∑ σ ∈ univ.filter _, _); congr 1
lemma q8 (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 bE K S = P1.bE K S := by
 classical
 change (∑ τ ∈ univ.filter _, _) = (∑ τ ∈ univ.filter _, _); congr 1
lemma q9 (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 aE K S = P1.aE K S := by
 classical
 change (∑ σ ∈ univ.filter _, _) = (∑ σ ∈ univ.filter _, _); congr 1
lemma r3 (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 bE K S = P1.bE K S := by
 classical
 change (∑ τ ∈ univ.filter _, _) = (∑ τ ∈ univ.filter _, _); congr 1
lemma r4 (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 aE K S = P1.aE K S := by
 classical
 change (∑ σ ∈ univ.filter _, _) = (∑ σ ∈ univ.filter _, _); congr 1
lemma r5 (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 bE K S = P1.bE K S := by
 classical
 change (∑ τ ∈ univ.filter _, _) = (∑ τ ∈ univ.filter _, _); congr 1
lemma rEp (K : Type*) [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (z : PA K S) : rA K n S z = P8.rA K n S z := rfl
lemma rAz {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ)) :
 rA K n S 0 = 0 := by
 change (0 : EP S →₀ K).sum _ = 0; simp
lemma rAa {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (a b : PA K S) : rA K n S (a + b) = rA K n S a + rA K n S b :=
 n9 n S a b
lemma rAx {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (c : K) (a : PA K S) : rA K n S (c • a) = c • rA K n S a :=
 o0 n S c a
lemma rAm {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (a b : PA K S) : rA K n S (a * b) = (rA K n S a).comp (rA K n S b) :=
 o3 n S a b
lemma rAs {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (σ : EP S) (c : K) (T : TS K n S) (f : S → Fin n) :
 rA K n S (single σ c) T f = c * T (f ∘ σ) := by
 rw [rEp, n8]; rfl
lemma r6 (K : Type*) [CommRing K] (n : ℕ) (μ : YD) :
 SM K n μ = range (rA K n μ.cells (bE K μ.cells * aE K μ.cells)) := by
 unfold SM OMA.S_mo_421339.SchurMod
 change range ((rA K n μ.cells (bE K μ.cells)).comp (rA K n μ.cells (aE K μ.cells))) = _
 rw [rEp, rEp, ← o3, ← rEp]
lemma r7 (K : Type*) [CommRing K] (n : ℕ) (ν lam : YD) :
 SkM K n ν lam = range (rA K n (ν.cells \ lam.cells)
   (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells))) := by
 unfold SkM OMA.S_mo_421339.SkewSchurMod OMA.S_mo_421339.ExtProd; rw [← LinearMap.range_comp]
 change range ((rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))).comp (rA K n (ν.cells \
  lam.cells) (bE K (ν.cells \ lam.cells)))) = _
 rw [rEp, rEp, ← o3, ← rEp]
lemma aElem_mul_aElem' (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 aE K S * aE K S = ((rF S).card : K) • aE K S := by
 rw [q7]; exact P1.aElem_mul_aElem S
lemma bElem_mul_bElem' (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 bE K S * bE K S = ((cF S).card : K) • bE K S := by
 rw [q8]; exact P1.bElem_mul_bElem S
lemma single_mul_bElem' {K : Type*} [CommRing K] {S : Finset (ℕ × ℕ)}
 {τ : EP S} (hτ : τ ∈ ColPerm S) :
 single τ (1 : K) * bE K S = ((psg τ : ℤ) : K) • bE K S := by
 rw [q8]; exact P1.single_mul_bElem hτ
lemma r8 {K : Type*} [Field K] [CharZero K] (μ : YD) :
 ∃ h : K, h ≠ 0 ∧ (bE K μ.cells * aE K μ.cells) * (bE K μ.cells * aE K μ.cells) =
  h • (bE K μ.cells * aE K μ.cells) := by
 rw [r3, q9]; exact P2.d8 μ
lemma r9 {K : Type*} [Field K] [CharZero K] (μ : YD) :
 ∃ h : K, h ≠ 0 ∧ (aE K μ.cells * bE K μ.cells) * (aE K μ.cells * bE K μ.cells) =
  h • (aE K μ.cells * bE K μ.cells) := by
 obtain ⟨h, hne, hh⟩ := r8 (K := K) μ
 refine ⟨h, hne, ?_⟩
 have h1 := cA (pS K) hh
 rw [q8, q7]; rw [q8, q7] at h1; simpa [a6, a8, a9, mX, mU] using h1
lemma s0 (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 (aE K S * bE K S).coeff 1 = 1 := by
 classical
 rw [q7, q8]
 simp only [P1.aE, P1.bE, sum_mul, mSm,
  sMs, oM, MonoidAlgebra.coeff_sum, finsetSum_apply, coeff_single,
  single_apply]
 have h1s : (1 : EP S) ∈ rF S := mRF.mpr (P1.RowPerm S).one_mem
 have h1c : (1 : EP S) ∈ cF S := mCF.mpr (P1.ColPerm S).one_mem
 rw [sSu 1]
 · rw [sSu 1]
   · simp
   · intro τ _ hτ; simp [hτ]
   · intro h; exact absurd (by simpa [mCF] using (P1.ColPerm S).one_mem) h
 · intro σ hσ hσne
   refine sEz fun τ hτ => iN fun he => hσne ?_
   have hinv : σ = τ⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using he)
   exact P1.a0 S
    (hinv ▸ (P1.RowPerm S).inv_mem
     (mRF.mp (by simpa [mRF] using hτ)))
    (mCF.mp (by simpa [mCF] using hσ))
 · intro h; exact absurd (by simpa [mRF] using (P1.RowPerm S).one_mem) h
lemma s3 (K : Type*) [CommRing K] (S : Finset (ℕ × ℕ)) :
 (bE K S * aE K S).coeff 1 = 1 := by
 have := cA (fun z : PA K S => z.coeff 1)
  (show pS K (aE K S * bE K S) = bE K S * aE K S by
   rw [q7, q8, a6, a8, a9])
 rw [← this, P1.a7, inv_one, s0]
lemma s4 {K : Type*} [CommRing K] [Nontrivial K] (S : Finset (ℕ × ℕ)) :
 aE K S * bE K S ≠ 0 := fun h => by
 have := cA (fun z : PA K S => z.coeff 1) h
 rw [s0] at this; exact one_ne_zero this
lemma s5 {K : Type*} [CommRing K] [Nontrivial K] (S : Finset (ℕ × ℕ)) :
 bE K S * aE K S ≠ 0 := fun h => by
 have := cA (fun z : PA K S => z.coeff 1) h
 rw [s3] at this; exact one_ne_zero this
lemma s6 {K : Type*} [Field K] [CharZero K] (S : Finset (ℕ × ℕ)) :
 aE K S * bE K S * (bE K S * aE K S) ≠ 0 := by
 have hQ : P1.aE ℚ S * P1.bE ℚ S * (P1.bE ℚ S * P1.aE ℚ S) ≠ 0 := fun h => by
  have hs : pS ℚ (P1.aE ℚ S * P1.bE ℚ S) = P1.bE ℚ S * P1.aE ℚ S := by rw [a6, a8, a9]
  rw [← hs] at h
  have h0 := (P1.b5 _).mp h
  rw [← q7, ← q8] at h0; exact s4 S h0
 intro hK
 let mapQK : PA ℚ S →ₐ[ℚ] PA K S := mapAlgHom (EP S) (Algebra.ofId ℚ K)
 have ha : mapQK (P1.aE ℚ S) = aE K S := by rw [q7]; simp [mapQK, P1.aE, mSu, mapAlgHom_single]
 have hb : mapQK (P1.bE ℚ S) = bE K S := by rw [q8]; simp [mapQK, P1.bE, mSu, mapAlgHom_single]
 have heq : mapQK (P1.aE ℚ S * P1.bE ℚ S * (P1.bE ℚ S * P1.aE ℚ S)) = 0 := by
  simp only [mM, ha, hb]; exact hK
 apply hQ; apply MonoidAlgebra.coeff_injective; ext σ
 have := cA (fun z : PA K S => z.coeff σ) heq
 rw [coeff_mapAlgHom] at this; exact (Algebra.ofId ℚ K).injective (by simpa using this)
def eLA (K : Type*) [CommRing K] {ν lam : YD} (hsub : lam ≤ ν) :
 PA K (ν.cells \ lam.cells) →ₐ[K] PA K ν.cells :=
 mapDomainAlgHom K K (P3.eL hsub)
def eRA (K : Type*) [CommRing K] {ν lam : YD} (hsub : lam ≤ ν) :
 PA K lam.cells →ₐ[K] PA K ν.cells :=
 mapDomainAlgHom K K (eR hsub)
def pE {α β : Type*} (e : α ≃ β) : EP α ≃* EP β where
 toFun := e.permCongr
 invFun := e.symm.permCongr
 left_inv σ := eqE fun x => by simp [pCA]
 right_inv τ := eqE fun y => by simp [pCA]
 map_mul' σ τ := eqE fun y => by simp [pCA, Perm.mul_apply]
def mapDomainAlgEquiv' (K : Type*) [CommSemiring K] {G H : Type*}
 [Monoid G] [Monoid H] (e : G ≃* H) :
 MonoidAlgebra K G ≃ₐ[K] MonoidAlgebra K H :=
 let fwd := mapDomainAlgHom K K e.toMonoidHom
 let bwd := mapDomainAlgHom K K e.symm.toMonoidHom
 { fwd with
   invFun := bwd
   left_inv := fun x => by
    change bwd (fwd x) = x
    induction x using induction_linear with
    | zero => simp
    | add a b ha hb => rw [mA, mA, ha, hb]
    | single g c =>
     change mapDomain e.symm (mapDomain e (single g c)) = single g c; simp [mDS]
   right_inv := fun y => by
    change fwd (bwd y) = y
    induction y using induction_linear with
    | zero => simp
    | add a b ha hb => rw [mA, mA, ha, hb]
    | single h c =>
     change mapDomain e (mapDomain e.symm (single h c)) = single h c
     simp [mDS] }
lemma s7 {K : Type*} [CommSemiring K] {G H : Type*}
 [Monoid G] [Monoid H] (e : G ≃* H) (g : G) (c : K) :
 mapDomainAlgEquiv' K e (single g c) = single (e g) c := by
 change mapDomain e (single g c) = single (e g) c; exact mDS
def viaEmbHom' {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
 (e : α ↪ β) : EP α →* EP β where
 toFun σ :=
  open Classical in
  { toFun := fun b => if h : ∃ a, e a = b then e (σ (Cc h)) else b
    invFun := fun b => if h : ∃ a, e a = b then e (σ⁻¹ (Cc h)) else b
    left_inv := fun b => by
     by_cases h : ∃ a, e a = b
     · have ha := Cs h
       have h2 : ∃ a, e a = e (σ (Cc h)) := ⟨_, rfl⟩
       simp only [dif_pos h, dif_pos h2]
       rw [e.injective (Cs h2)]; simp [ha]
     · simp [dif_neg h]
    right_inv := fun b => by
     by_cases h : ∃ a, e a = b
     · have ha := Cs h
       have h2 : ∃ a, e a = e (σ⁻¹ (Cc h)) := ⟨_, rfl⟩
       simp only [dif_pos h, dif_pos h2]
       rw [e.injective (Cs h2)]; simp [ha]
     · simp [dif_neg h] }
 map_one' := eqE fun b => by
  classical by_cases h : ∃ a, e a = b
  · simp only [Equiv.coe_fn_mk, dif_pos h, Perm.one_apply, Cs h]
  · simp [dif_neg h]
 map_mul' σ τ := eqE fun b => by
  classical by_cases h : ∃ a, e a = b
  · have h2 : ∃ a, e a = e (τ (Cc h)) := ⟨_, rfl⟩
    simp only [Equiv.coe_fn_mk, Perm.mul_apply, dif_pos h, dif_pos h2]
    congr 2; exact e.injective (Cs h2).symm
  · simp [Perm.mul_apply, dif_neg h]
lemma s8 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
 (e : α ↪ β) (σ : EP α) (a : α) :
 viaEmbHom' e σ (e a) = e (σ a) := by
 classical
 have h : ∃ x, e x = e a := ⟨a, rfl⟩
 change (if h : ∃ x, e x = e a then e (σ (Cc h)) else e a) = e (σ a)
 rw [dif_pos h]; congr 2; exact e.injective (Cs h)
lemma s9 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
 (e : α ↪ β) (σ : EP α) (b : β) (hb : ¬ ∃ a, e a = b) :
 viaEmbHom' e σ b = b := by
 classical
 change (if h : ∃ x, e x = b then e (σ (Cc h)) else b) = b; exact dif_neg hb
lemma finrank_iSup_eq_sum' {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
 [FiniteDimensional K M] [Fintype ι] (U : ι → Submodule K M) (hind : iSupIndep U) :
 Module.finrank K (↥(⨆ i, U i : Submodule K M)) = ∑ i, Module.finrank K (U i) := by
 classical
 let S : Submodule K M := ⨆ i, U i
 let φ : (∀ i : ι, U i) ≃ₗ[K] S := ofBijective
   ( {
    toFun := fun v => ⟨∑ i, (v i).1, sum_mem S fun i _ =>
    mem_iSup_of_mem i (v i).2⟩
    map_add' := fun u v => sE (by simp [sAD])
    map_smul' := fun c v => sE (by
     change ∑ i, c • (v i).1 = c • ∑ i, (v i).1; exact (smul_sum).symm) } :
    (∀ i : ι, U i) →ₗ[K] S)
   ⟨fun u v h => by
    have hz : ∑ i, ((u i).1 - (v i).1) = 0 := by
     have := cA Subtype.val h
     simp only [sum_sub_distrib]; exact sEZ.mpr this
    funext i; apply sE; apply sEZ.mp
    have hm : (u i).1 - (v i).1 ∈ U i ⊓ ⨆ (j) (_ : j ≠ i), U j := ⟨sub_mem _ (u i).2 (v i).2, by
      have he := add_sum_erase univ (fun j => (u j).1 - (v j).1) (mUn i)
      rw [hz] at he; rw [eq_neg_of_add_eq_zero_left he]
      exact neg_mem _ (sum_mem _ fun j hj =>
       mem_iSup_of_mem j
        (mem_iSup_of_mem (mem_erase.mp hj).1
         (sub_mem _ (u j).2 (v j).2)))⟩
    have hbot : U i ⊓ ⨆ (j) (_ : j ≠ i), U j = ⊥ := disjoint_iff.mp (iSupIndep_def.mp hind i)
    rw [hbot] at hm; exact (mem_bot K).mp hm,
    fun ⟨x, hx⟩ => by
     have hx' : ∃ v : ∀ i, U i, ∑ i, (v i).1 = x := iSup_induction' U
       (motive := fun y _ => ∃ v : ∀ i, U i, ∑ i, (v i).1 = y)
       (fun i y hy => ⟨fun j => if h : j = i then h ▸ ⟨y, hy⟩ else 0, by
        rw [sSu i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hm; exact absurd (mUn _) hm⟩)
       ⟨0, by simp⟩
       (fun _ _ _ _ ⟨v1, h1⟩ ⟨v2, h2⟩ => ⟨v1 + v2, by
        simp [Pi.add_apply, sAD, h1, h2]⟩) hx
     obtain ⟨v, hv⟩ := hx'; exact ⟨v, sE hv⟩⟩
 rw [← φ.finrank_eq, Module.finrank_pi_fintype]
lemma t0 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν)
 (σ : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ))) (c : K) :
 eLA K hsub (single σ c) = single (P3.eL hsub σ) c :=
 mDS
lemma t3 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν)
 (τ : EP lam.cells) (c : K) :
 eRA K hsub (single τ c) = single (eR hsub τ) c :=
 mDS
lemma t4 {K : Type*} [CommRing K] (n : ℕ)
 {ν lam : YD} (hsub : lam ≤ ν)
 (u1 : PA K (ν.cells \ lam.cells)) (u2 : PA K lam.cells)
 (w1 : TS K n (ν.cells \ lam.cells)) (w2 : TS K n lam.cells) :
 rA K n ν.cells (eRA K hsub u2 * eLA K hsub u1)
  (fun c => w1 (c ∘ fun s => ⟨s.1, (sD s.2).1⟩) * w2 (c ∘ fun t => ⟨t.1, hsub t.2⟩)) =
 fun c => rA K n (ν.cells \ lam.cells) u1 w1
  (c ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
  rA K n lam.cells u2 w2 (c ∘ fun t => ⟨t.1, hsub t.2⟩) := by
 induction u1 using induction_linear with
 | zero => simp [rAz]; ext; simp
 | add a b ha hb => rw [mA, mAd, rAa, LinearMap.add_apply, ha, hb, rAa]; ext; simp [aMl]
 | single σ c1 =>
  induction u2 using induction_linear with
  | zero => simp [rAz]; ext; simp
  | add a b ha hb => rw [mA, aMl, rAa, LinearMap.add_apply, ha, hb, rAa]; ext; simp [mAd]
  | single τ c2 =>
   rw [t3, t0, sMs]; funext c; rw [rAs, rAs, rAs]
   have h1 : (c ∘ (eR hsub τ * P3.eL hsub σ)) ∘
    (fun s => ⟨s.1, (sD s.2).1⟩) =
    (c ∘ fun s => ⟨s.1, (sD s.2).1⟩) ∘ σ := by
    funext s; change c (eR hsub τ (P3.eL hsub σ ⟨s.1, (sD s.2).1⟩)) = _
    rw [e5 hsub σ s, e7 hsub τ (σ s)]; rfl
   have h2 : (c ∘ (eR hsub τ * P3.eL hsub σ)) ∘
    (fun t => ⟨t.1, hsub t.2⟩) = (c ∘ fun t => ⟨t.1, hsub t.2⟩) ∘ τ := by
    funext t; change c (eR hsub τ (P3.eL hsub σ ⟨t.1, hsub t.2⟩)) = _
    rw [e4 hsub σ t, e6 hsub τ t]; rfl
   rw [h1, h2]; ring
lemma t5 {n : ℕ} {ν lam : YD} (hsub : lam ≤ ν)
 (a1 : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n) (a2 : lam.cells → Fin n)
 (t : lam.cells) : cI hsub a1 a2 ⟨t.1, hsub t.2⟩ = a2 t := by
 unfold cI OMA.S_mo_421339.combineIdx OMA.S_mo_421339.cellSplit
 change Sum.elim a1 a2 (if h : t.1 ∈ lam.cells then Sum.inr ⟨t.1, h⟩ else _) = a2 t
 rw [dif_pos t.2]; rfl
lemma t6 {n : ℕ} {ν lam : YD} (hsub : lam ≤ ν)
 (a1 : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n) (a2 : lam.cells → Fin n)
 (s : (ν.cells \ lam.cells : Finset (ℕ × ℕ))) :
 cI hsub a1 a2 ⟨s.1, (sD s.2).1⟩ = a1 s := by
 unfold cI OMA.S_mo_421339.combineIdx OMA.S_mo_421339.cellSplit
 change Sum.elim a1 a2 (if h : s.1 ∈ lam.cells then Sum.inr ⟨s.1, h⟩ else
  Sum.inl ⟨s.1, sI ⟨(sD s.2).1, h⟩⟩) = a1 s
 rw [dif_neg (sD s.2).2]; rfl
lemma t7 {K : Type*} [CommRing K] {n : ℕ}
 {ν lam : YD} (hsub : lam ≤ ν)
 (a1 : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n) (a2 : lam.cells → Fin n) :
 pSg (M := fun _ => K) (cI hsub a1 a2) (1 : K) =
 fun c => pSg (M := fun _ => K) a1 (1 : K) (c ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
  pSg (M := fun _ => K) a2 (1 : K) (c ∘ fun t => ⟨t.1, hsub t.2⟩) := by
 funext c; simp only [pSA]
 by_cases h1 : c = cI hsub a1 a2
 · subst h1
   have hc1 : cI hsub a1 a2 ∘ (fun s => ⟨s.1, (sD s.2).1⟩) = a1 :=
    funext fun s => t6 hsub a1 a2 s
   have hc2 : cI hsub a1 a2 ∘ (fun t => ⟨t.1, hsub t.2⟩) = a2 :=
    funext fun t => t5 hsub a1 a2 t
   simp [hc1, hc2]
 · rw [iN h1]; by_contra hne
   have ha1 : c ∘ (fun s => ⟨s.1, (sD s.2).1⟩) = a1 := by by_contra hc; simp [hc] at hne
   have ha2 : c ∘ (fun t => ⟨t.1, hsub t.2⟩) = a2 := by by_contra hc; simp [hc] at hne
   exact h1 (funext fun z => by
    by_cases hz : z.1 ∈ lam.cells
    · rw [show z = ⟨z.1, hsub hz⟩ from rfl, t5 hsub a1 a2 ⟨z.1, hz⟩]; exact cG ha2 ⟨z.1, hz⟩
    · have hs : z.1 ∈ ν.cells \ lam.cells := sI ⟨z.2, hz⟩
      rw [show z = ⟨z.1, (sD hs).1⟩ from rfl, t6 hsub a1 a2 ⟨z.1, hs⟩]
      exact cG ha1 ⟨z.1, hs⟩)
lemma t8 {K : Type*} [CommRing K] {n : ℕ}
 {ν lam : YD} (hsub : lam ≤ ν) (T : TS K n ν.cells) :
 T = ∑ f1 : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n, ∑ f2 : lam.cells → Fin n,
  T (cI hsub f1 f2) • pSg (M := fun _ => K) (cI hsub f1 f2) (1 : K) := by
 funext c
 have hc : c = cI hsub (c ∘ fun s => ⟨s.1, (sD s.2).1⟩)
  (c ∘ fun t => ⟨t.1, hsub t.2⟩) := by
  funext z; by_cases hz : z.1 ∈ lam.cells
  · rw [show z = ⟨z.1, hsub hz⟩ from rfl, t5 hsub _ _ ⟨z.1, hz⟩]; rfl
  · have hs : z.1 ∈ ν.cells \ lam.cells := sI ⟨z.2, hz⟩
    rw [show z = ⟨z.1, (sD hs).1⟩ from rfl, t6 hsub _ _ ⟨z.1, hs⟩]; rfl
 conv_lhs => rw [hc]
 simp only [Finset.sum_apply, pSa, sEm, pSA]; rw [sSu (c ∘ fun s => ⟨s.1, (sD s.2).1⟩)]
 · rw [sSu (c ∘ fun t => ⟨t.1, hsub t.2⟩)]
   · simp [← hc]
   · intro f2 _ hf2; rw [iN (fun he => hf2 (funext fun t => by
      have := cG he ⟨t.1, hsub t.2⟩
      rw [t5] at this; exact this.symm)), mZe]
   · intro hm; exact absurd (mUn _) hm
 · intro f1 _ hf1; refine sEz fun f2 _ => ?_
   rw [iN (fun he => hf1 (funext fun s => by
    have := cG he ⟨s.1, (sD s.2).1⟩
    rw [t6] at this; exact this.symm)), mZe]
 · intro hm; exact absurd (mUn _) hm
lemma eLC {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν)
 (x : PA K (ν.cells \ lam.cells)) (y : PA K lam.cells) :
 eLA K hsub x * eRA K hsub y = eRA K hsub y * eLA K hsub x := by
 induction x using induction_linear with
 | zero => simp
 | add x1 x2 h1 h2 => rw [mA, aMl, mAd, h1, h2]
 | single σ c =>
  induction y using induction_linear with
  | zero => simp
  | add y1 y2 h1 h2 => rw [mA, mAd, aMl, h1, h2]
  | single τ d =>
   rw [t0, t3, sMs, sMs, e8, mCm c d]
lemma t9 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν)
 (x : PA K (ν.cells \ lam.cells)) (y : PA K lam.cells)
 (σ₀ : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ))) (τ₀ : EP lam.cells) :
 (eLA K hsub x * eRA K hsub y).coeff
  (P3.eL hsub σ₀ * eR hsub τ₀) =
 x.coeff σ₀ * y.coeff τ₀ := by
 classical
 have hx := b3 x
 have hy := b3 y
 conv_lhs => rw [hx, hy]
 simp only [mSu, t0, t3, sum_mul, mSm,
  sMs, MonoidAlgebra.coeff_sum, finsetSum_apply, coeff_single, single_apply]
 rw [sum_comm, sSu σ₀]
 · rw [sSu τ₀]
   · simp
   · intro τ _ hτ
     have hne : P3.eL hsub σ₀ * eR hsub τ ≠
      P3.eL hsub σ₀ * eR hsub τ₀ :=
      fun h => hτ (e9 hsub h).2
     rw [iN hne]
   · intro h; exact absurd (mUn _) h
 · intro σ _ hσ
   refine sEz fun τ _ => iN fun h =>
    hσ (e9 hsub h).1
 · intro h; exact absurd (mUn _) h
lemma u3 {K : Type*} [Field K] {ν lam : YD}
 (hsub : lam ≤ ν) (x : PA K (ν.cells \ lam.cells)) (y : PA K lam.cells)
 (h : eLA K hsub x * eRA K hsub y = 0) (hy : y ≠ 0) : x = 0 := by
 have hex : ∃ τ₀ : EP lam.cells, y.coeff τ₀ ≠ 0 := by
  by_contra hall; push Not at hall; exact hy (MonoidAlgebra.coeff_injective (Finsupp.ext hall))
 obtain ⟨τ₀, hτ₀⟩ := hex
 apply MonoidAlgebra.coeff_injective; ext σ₀
 have := cA (fun z : PA K ν.cells =>
  z.coeff (P3.eL hsub σ₀ * eR hsub τ₀)) h
 rw [t9, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
 exact (mul_eq_zero.mp this).resolve_right hτ₀
def u4 (K : Type*) [CommRing K] {ν lam : YD} (hsub : lam ≤ ν) :
 PA K ν.cells →ₗ[K] PA K ν.cells :=
 open Classical in
 { toFun := fun z => z.coeff.sum fun π c =>
    if ∀ y : ν.cells, y.1 ∈ lam.cells → (π y).1 ∈ lam.cells then single π c else 0
   map_add' := fun x y => by
    change (x.coeff + y.coeff).sum _ = _
    exact Finsupp.sum_add_index' (fun _ => by split_ifs <;> simp)
     (fun _ _ _ => by split_ifs <;> simp [single_add])
   map_smul' := fun r x => by
    change (r • x.coeff).sum _ = r • _
    rw [Finsupp.sum_smul_index' (fun _ => by split_ifs <;> simp), Finsupp.smul_sum]
    refine sc fun π _ => ?_
    change (if _ then single π (r * x.coeff π) else 0) = r • (if _ then single π (x.coeff π) else 0)
    split_ifs <;> simp [smul_single, sEm] }
lemma u5 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν)
 (π : EP ν.cells) (c : K) :
 u4 K hsub (single π c) =
  open Classical in
  if ∀ y : ν.cells, y.1 ∈ lam.cells → (π y).1 ∈ lam.cells then single π c else 0 := by
 classical
 change (single π c).coeff.sum (fun π' c' =>
  if ∀ y : ν.cells, y.1 ∈ lam.cells → (π' y).1 ∈ lam.cells then (single π' c' : PA K ν.cells)
  else 0) = _
 rw [coeff_single, Finsupp.sum_single_index (by split_ifs <;> simp)]
lemma u6 {ν lam : YD} (hsub : lam ≤ ν)
 {π : EP ν.cells} (hπ : ∀ y : ν.cells, y.1 ∈ lam.cells → (π y).1 ∈ lam.cells) :
 ∃ (σ : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ))) (τ : EP lam.cells),
  π = P3.eL hsub σ * eR hsub τ ∧
  (π ∈ RowPerm ν.cells ↔ σ ∈ RowPerm (ν.cells \ lam.cells) ∧ τ ∈ RowPerm lam.cells) ∧
  (π ∈ ColPerm ν.cells ↔ σ ∈ ColPerm (ν.cells \ lam.cells) ∧ τ ∈ ColPerm lam.cells) ∧
  psg π = psg σ * psg τ := by
 have hmem_iff : ∀ y : ν.cells, (π y).1 ∈ lam.cells ↔ y.1 ∈ lam.cells := by
  let S1 := lam.cells.attach.image (fun u => (⟨u.1, hsub u.2⟩ : ν.cells))
  have hsub1 : S1.image π ⊆ S1 := by
   intro w hw; simp only [mem_image, S1, mAt, true_and] at hw ⊢
   obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hw
   exact ⟨⟨(π ⟨u.1, hsub u.2⟩).1, hπ ⟨u.1, hsub u.2⟩ u.2⟩, rfl⟩
  have hcard : (S1.image π).card = S1.card := card_image_of_injective _ π.injective
  have heq := eq_of_subset_of_card_le hsub1 (by omega)
  intro y; constructor
  · intro hpy
    have hm : π y ∈ S1 := by simp only [S1, mem_image, mAt, true_and]; exact ⟨⟨(π y).1, hpy⟩, rfl⟩
    rw [← heq] at hm; simp only [S1, mem_image, mAt, true_and] at hm
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hm
    have hy := π.injective hu
    rw [← hy]; exact u.2
  · exact hπ y
 let τFun : lam.cells → lam.cells := fun y => ⟨(π ⟨y.1, hsub y.2⟩).1, hπ ⟨y.1, hsub y.2⟩ y.2⟩
 let σFun : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) →
  (ν.cells \ lam.cells : Finset (ℕ × ℕ)) := fun x =>
  ⟨(π ⟨x.1, (sD x.2).1⟩).1, sI
   ⟨(π ⟨x.1, (sD x.2).1⟩).2, fun hm => (sD x.2).2 ((hmem_iff ⟨x.1, (sD x.2).1⟩).mp hm)⟩⟩
 let τ : EP lam.cells := Equiv.ofBijective τFun
  (Finite.injective_iff_bijective.mp fun a b h => sE
   (cA (fun z : ν.cells => z.1)
    (π.injective (sE (cA (fun u : lam.cells => u.1) h)))))
 let σ : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ)) := Equiv.ofBijective σFun
  (Finite.injective_iff_bijective.mp fun a b h => sE
   (cA (fun z : ν.cells => z.1)
    (π.injective (sE (cA (fun u : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) => u.1) h)))))
 have hfac : π = P3.eL hsub σ * eR hsub τ := by
  apply eqE; intro z
  by_cases hz : z.1 ∈ lam.cells
  · change π ⟨z.1, hsub hz⟩ = P3.eL hsub σ (eR hsub τ ⟨z.1, hsub hz⟩)
    rw [e6 hsub τ ⟨z.1, hz⟩, e4 hsub σ (τ ⟨z.1, hz⟩)]; rfl
  · have hx : z.1 ∈ ν.cells \ lam.cells := sI ⟨z.2, hz⟩
    change π ⟨z.1, (sD hx).1⟩ = P3.eL hsub σ (eR hsub τ ⟨z.1, (sD hx).1⟩)
    rw [e7 hsub τ ⟨z.1, hx⟩, e5 hsub σ ⟨z.1, hx⟩]; rfl
 refine ⟨σ, τ, hfac, ?_, ?_, ?_⟩
 · constructor
   · intro h
     refine ⟨fun x => by have := h ⟨x.1, (sD x.2).1⟩; exact this,
      fun y => by have := h ⟨y.1, hsub y.2⟩; exact this⟩
   · rintro ⟨hσ, hτ⟩ z
     by_cases hz : z.1 ∈ lam.cells
     · rw [hfac]; change (P3.eL hsub σ (eR hsub τ ⟨z.1, hsub hz⟩)).1.1 = z.1.1
       rw [e6 hsub τ ⟨z.1, hz⟩, e4 hsub σ (τ ⟨z.1, hz⟩)]; exact hτ ⟨z.1, hz⟩
     · have hx : z.1 ∈ ν.cells \ lam.cells := sI ⟨z.2, hz⟩
       rw [hfac]; change (P3.eL hsub σ (eR hsub τ ⟨z.1, (sD hx).1⟩)).1.1 = z.1.1
       rw [e7 hsub τ ⟨z.1, hx⟩, e5 hsub σ ⟨z.1, hx⟩]; exact hσ ⟨z.1, hx⟩
 · constructor
   · intro h
     refine ⟨fun x => by have := h ⟨x.1, (sD x.2).1⟩; exact this,
      fun y => by have := h ⟨y.1, hsub y.2⟩; exact this⟩
   · rintro ⟨hσ, hτ⟩ z
     by_cases hz : z.1 ∈ lam.cells
     · rw [hfac]; change (P3.eL hsub σ (eR hsub τ ⟨z.1, hsub hz⟩)).1.2 = z.1.2
       rw [e6 hsub τ ⟨z.1, hz⟩, e4 hsub σ (τ ⟨z.1, hz⟩)]; exact hτ ⟨z.1, hz⟩
     · have hx : z.1 ∈ ν.cells \ lam.cells := sI ⟨z.2, hz⟩
       rw [hfac]; change (P3.eL hsub σ (eR hsub τ ⟨z.1, (sD hx).1⟩)).1.2 = z.1.2
       rw [e7 hsub τ ⟨z.1, hx⟩, e5 hsub σ ⟨z.1, hx⟩]; exact hσ ⟨z.1, hx⟩
 · rw [hfac, mM]
   have hsL : psg (P3.eL hsub σ) = psg σ := by
    change psg ((cSp ν lam hsub).permCongr (sumCongr σ 1)) = _
    rw [Perm.sign_permCongr, Perm.sign_sumCongr, map_one, mO]
   have hsR : psg (eR hsub τ) = psg τ := by
    change psg ((cSp ν lam hsub).permCongr (sumCongr 1 τ)) = _
    rw [Perm.sign_permCongr, Perm.sign_sumCongr, map_one, oM]
   rw [hsL, hsR]
lemma u7 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν)
 (x : PA K ν.cells) {π₂ : EP ν.cells}
 (hpres : ∀ y : ν.cells, y.1 ∈ lam.cells → (π₂ y).1 ∈ lam.cells) (c : K) :
 u4 K hsub (x * single π₂ c) = u4 K hsub x * single π₂ c := by
 classical
 have hiff : ∀ π₁ : EP ν.cells, (∀ y : ν.cells, y.1 ∈ lam.cells → ((π₁ * π₂) y).1 ∈ lam.cells) ↔
  (∀ y : ν.cells, y.1 ∈ lam.cells → (π₁ y).1 ∈ lam.cells) := by
  intro π₁
  obtain ⟨σ, τ, hfac, _, _, _⟩ := u6 hsub hpres
  have hbij : ∀ y : ν.cells, (π₂ y).1 ∈ lam.cells ↔ y.1 ∈ lam.cells := by
   intro y; constructor
   · intro hpy
     by_contra hny
     have hx : y.1 ∈ ν.cells \ lam.cells := sI ⟨y.2, hny⟩
     rw [hfac] at hpy
     have h1 : (P3.eL hsub σ (eR hsub τ ⟨y.1, y.2⟩)).1 = (σ ⟨y.1, hx⟩).1 := by
      change (P3.eL hsub σ (eR hsub τ
       ⟨y.1, (sD hx).1⟩)).1 = _
      rw [e7 hsub τ ⟨y.1, hx⟩, e5 hsub σ ⟨y.1, hx⟩]
     change (P3.eL hsub σ (eR hsub τ ⟨y.1, y.2⟩)).1 ∈ lam.cells at hpy; rw [h1] at hpy
     exact (sD (σ ⟨y.1, hx⟩).2).2 hpy
   · exact hpres y
  constructor
  · intro h y hy
    have := h (π₂⁻¹ y) ((hbij (π₂⁻¹ y)).mp (by simpa [π₂.apply_symm_apply] using hy))
    simpa [Perm.mul_apply, π₂.apply_symm_apply] using this
  · intro h y hy; exact h (π₂ y) (hpres y hy)
 induction x using induction_linear with
 | zero => simp
 | add x1 x2 h1 h2 => rw [aMl, mA, mA, aMl, h1, h2]
 | single π₁ d =>
  rw [sMs, u5, u5]
  by_cases h : ∀ y : ν.cells, y.1 ∈ lam.cells → (π₁ y).1 ∈ lam.cells
  · rw [iP ((hiff π₁).mpr h), iP h, sMs]
  · rw [iN (fun h' => h ((hiff π₁).mp h')), iN h, zM]
lemma u8 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν) :
 u4 K hsub (aE K ν.cells * bE K ν.cells) =
  eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells)) *
  eRA K hsub (aE K lam.cells * bE K lam.cells) := by
 classical
 rw [q7, q8, q7, q8, q7, q8]; simp only [P1.aE, P1.bE, sum_mul, mSm, sMs, oM, mSu, u5, mM, t0, t3]
 let lhsSet := (rF ν.cells ×ˢ cF ν.cells).filter
  (fun p => ∀ y : ν.cells, y.1 ∈ lam.cells → (p.1 (p.2 y)).1 ∈ lam.cells)
 let rhsSet := (rF (ν.cells \ lam.cells) ×ˢ rF lam.cells) ×ˢ
  (cF (ν.cells \ lam.cells) ×ˢ cF lam.cells)
 have hlhs : ∑ τ ∈ cF ν.cells, ∑ σ ∈ rF ν.cells,
  (if ∀ y : ν.cells, y.1 ∈ lam.cells → ((σ * τ) y).1 ∈ lam.cells
   then single (σ * τ) ((psg τ : ℤ) : K) else 0) =
  ∑ p ∈ lhsSet, single (p.1 * p.2) ((psg p.2 : ℤ) : K) := by
  rw [sum_comm, ← sum_product', sum_filter]; rfl
 have hrhs : ∑ σ1 ∈ rF (ν.cells \ lam.cells), ∑ τ1 ∈ cF (ν.cells \ lam.cells),
  ∑ σ2 ∈ rF lam.cells, ∑ τ2 ∈ cF lam.cells,
  single (P3.eL hsub (σ1 * τ1) * eR hsub (σ2 * τ2))
   (((psg τ1 : ℤ) : K) * ((psg τ2 : ℤ) : K)) =
  ∑ q ∈ rhsSet, single
   (P3.eL hsub (q.1.1 * q.2.1) * eR hsub (q.1.2 * q.2.2))
   (((psg q.2.1 : ℤ) : K) * ((psg q.2.2 : ℤ) : K)) := by
  let g (σ1 τ1 : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ)))
   (σ2 τ2 : EP lam.cells) : PA K ν.cells :=
   single (P3.eL hsub (σ1 * τ1) * eR hsub (σ2 * τ2))
    (((psg τ1 : ℤ) : K) * ((psg τ2 : ℤ) : K))
  change ∑ σ1 ∈ _, ∑ τ1 ∈ _, ∑ σ2 ∈ _, ∑ τ2 ∈ _, g σ1 τ1 σ2 τ2 =
   ∑ q ∈ rhsSet, g q.1.1 q.2.1 q.1.2 q.2.2
  rw [show (∑ q ∈ rhsSet, g q.1.1 q.2.1 q.1.2 q.2.2) =
   ∑ p ∈ rF (ν.cells \ lam.cells) ×ˢ rF lam.cells, ∑ t ∈ cF (ν.cells \ lam.cells) ×ˢ cF lam.cells,
     g p.1 t.1 p.2 t.2 from sum_product _ _ _]
  simp_rw [sum_product]
  refine sc fun σ1 _ => ?_
  rw [sum_comm]
 rw [hlhs]
 trans ∑ q ∈ rhsSet, single
  (P3.eL hsub (q.1.1 * q.2.1) * eR hsub (q.1.2 * q.2.2))
  (((psg q.2.1 : ℤ) : K) * ((psg q.2.2 : ℤ) : K))
 · refine sum_bij (fun (p : EP ν.cells × EP ν.cells) hp =>
    let h := f3 hsub
     (mRF.mp (mem_product.mp (fM hp).1).1)
     (mCF.mp (mem_product.mp (fM hp).1).2)
     (fM hp).2
    let hσ := u6 hsub h.2
    let hτ := u6 hsub h.1
    ((Cc hσ, Cc (Cs hσ)), (Cc hτ, Cc (Cs hτ)))) ?_ ?_ ?_ ?_
   · intro p hp
     have hpr := fM hp
     have hσ0 := mRF.mp (mem_product.mp hpr.1).1
     have hτ0 := mCF.mp (mem_product.mp hpr.1).2
     have h := f3 hsub hσ0 hτ0 hpr.2
     have hσ := Cs (Cs (u6 hsub h.2))
     have hτ := Cs (Cs (u6 hsub h.1))
     simp only [rhsSet, mem_product, mRF, mCF]; exact ⟨hσ.2.1.mp hσ0, hτ.2.2.1.mp hτ0⟩
   · intro a ha b hb heq
     have ha' := fM ha; have hb' := fM hb
     have ha_p := f3 hsub
      (mRF.mp (mem_product.mp ha'.1).1)
      (mCF.mp (mem_product.mp ha'.1).2) ha'.2
     have hb_p := f3 hsub
      (mRF.mp (mem_product.mp hb'.1).1)
      (mCF.mp (mem_product.mp hb'.1).2) hb'.2
     have haσ := (Cs (Cs (u6 hsub ha_p.2))).1
     have haτ := (Cs (Cs (u6 hsub ha_p.1))).1
     have hbσ := (Cs (Cs (u6 hsub hb_p.2))).1
     have hbτ := (Cs (Cs (u6 hsub hb_p.1))).1
     have h11 : (Cc (u6 hsub ha_p.2)) = (Cc (u6 hsub hb_p.2)) := cA (fun x => x.1.1) heq
     have h12 : Cc (Cs (u6 hsub ha_p.2)) = Cc (Cs (u6 hsub hb_p.2)) := cA (fun x => x.1.2) heq
     have h21 : (Cc (u6 hsub ha_p.1)) = (Cc (u6 hsub hb_p.1)) := cA (fun x => x.2.1) heq
     have h22 : Cc (Cs (u6 hsub ha_p.1)) = Cc (Cs (u6 hsub hb_p.1)) := cA (fun x => x.2.2) heq
     have h1eq : P3.eL hsub (Cc (u6 hsub ha_p.2)) * eR hsub (Cc (Cs (u6 hsub ha_p.2))) =
      P3.eL hsub (Cc (u6 hsub hb_p.2)) *
      eR hsub (Cc (Cs (u6 hsub hb_p.2))) :=
      congrArg₂ (fun x y => P3.eL hsub x * eR hsub y) h11 h12
     have h2eq : P3.eL hsub (Cc (u6 hsub ha_p.1)) * eR hsub (Cc (Cs (u6 hsub ha_p.1))) =
      P3.eL hsub (Cc (u6 hsub hb_p.1)) *
      eR hsub (Cc (Cs (u6 hsub hb_p.1))) :=
      congrArg₂ (fun x y => P3.eL hsub x * eR hsub y) h21 h22
     exact Prod.ext (haσ.trans (h1eq.trans hbσ.symm)) (haτ.trans (h2eq.trans hbτ.symm))
   · intro q hq
     simp only [rhsSet, mem_product, mRF, mCF] at hq
     let σ := P3.eL hsub q.1.1 * eR hsub q.1.2
     let τ := P3.eL hsub q.2.1 * eR hsub q.2.2
     have hσ_pres : ∀ y : ν.cells, y.1 ∈ lam.cells → (σ y).1 ∈ lam.cells := fun y hy => by
      have hstep1 := e6 hsub q.1.2 ⟨y.1, hy⟩
      have hstep2 := e4 hsub q.1.1 (q.1.2 ⟨y.1, hy⟩)
      change (P3.eL hsub q.1.1 (eR hsub q.1.2 ⟨y.1, hsub hy⟩)).1 ∈ _
      rw [hstep1, hstep2]; exact (q.1.2 ⟨y.1, hy⟩).2
     have hτ_pres : ∀ y : ν.cells, y.1 ∈ lam.cells → (τ y).1 ∈ lam.cells := fun y hy => by
      have hstep1 := e6 hsub q.2.2 ⟨y.1, hy⟩
      have hstep2 := e4 hsub q.2.1 (q.2.2 ⟨y.1, hy⟩)
      change (P3.eL hsub q.2.1 (eR hsub q.2.2 ⟨y.1, hsub hy⟩)).1 ∈ _
      rw [hstep1, hstep2]; exact (q.2.2 ⟨y.1, hy⟩).2
     have hσ_row : σ ∈ RowPerm ν.cells := fun z => by
      by_cases hz : z.1 ∈ lam.cells
      · have hstep1 := e6 hsub q.1.2 ⟨z.1, hz⟩
        have hstep2 := e4 hsub q.1.1 (q.1.2 ⟨z.1, hz⟩)
        change (P3.eL hsub q.1.1 (eR hsub q.1.2 ⟨z.1, hsub hz⟩)).1.1 = _
        rw [hstep1, hstep2]; exact hq.1.2 ⟨z.1, hz⟩
      · have hx := sI ⟨z.2, hz⟩
        have hstep1 := e7 hsub q.1.2 ⟨z.1, hx⟩
        have hstep2 := e5 hsub q.1.1 ⟨z.1, hx⟩
        change (P3.eL hsub q.1.1 (eR hsub q.1.2 ⟨z.1, (sD hx).1⟩)).1.1 = _
        rw [hstep1, hstep2]; exact hq.1.1 ⟨z.1, hx⟩
     have hτ_col : τ ∈ ColPerm ν.cells := fun z => by
      by_cases hz : z.1 ∈ lam.cells
      · have hstep1 := e6 hsub q.2.2 ⟨z.1, hz⟩
        have hstep2 := e4 hsub q.2.1 (q.2.2 ⟨z.1, hz⟩)
        change (P3.eL hsub q.2.1 (eR hsub q.2.2 ⟨z.1, hsub hz⟩)).1.2 = _
        rw [hstep1, hstep2]; exact hq.2.2 ⟨z.1, hz⟩
      · have hx := sI ⟨z.2, hz⟩
        have hstep1 := e7 hsub q.2.2 ⟨z.1, hx⟩
        have hstep2 := e5 hsub q.2.1 ⟨z.1, hx⟩
        change (P3.eL hsub q.2.1 (eR hsub q.2.2 ⟨z.1, (sD hx).1⟩)).1.2 = _
        rw [hstep1, hstep2]; exact hq.2.1 ⟨z.1, hx⟩
     refine ⟨(σ, τ), fR
      ⟨mem_product.mpr ⟨mRF.mpr hσ_row,
       mCF.mpr hτ_col⟩, fun y hy => hσ_pres (τ y) (hτ_pres y hy)⟩, ?_⟩
     have h := f3 hsub hσ_row hτ_col
      (fun y hy => hσ_pres (τ y) (hτ_pres y hy))
     have hσ := (Cs (Cs (u6 hsub h.2))).1
     have hτ := (Cs (Cs (u6 hsub h.1))).1
     have he1 := e9 hsub hσ.symm
     have he2 := e9 hsub hτ.symm
     exact Prod.ext (Prod.ext he1.1 he1.2) (Prod.ext he2.1 he2.2)
   · intro p hp
     have hpr := fM hp
     have h := f3 hsub
      (mRF.mp (mem_product.mp hpr.1).1)
      (mCF.mp (mem_product.mp hpr.1).2) hpr.2
     have hσ := (Cs (Cs (u6 hsub h.2))).1
     have hτ := Cs (Cs (u6 hsub h.1))
     congr 1
     · calc p.1 * p.2
         = (P3.eL hsub (Cc (u6 hsub h.2)) * eR hsub (Cc (Cs (u6 hsub h.2)))) *
          (P3.eL hsub (Cc (u6 hsub h.1)) * eR hsub (Cc (Cs (u6 hsub h.1)))) :=
          congrArg₂ (· * ·) hσ hτ.1
        _ = P3.eL hsub _ * (eR hsub _ * P3.eL hsub _) *
         eR hsub _ := by
         rw [mU, mU, ← mU (eR hsub _)]
        _ = P3.eL hsub _ * (P3.eL hsub _ * eR hsub _) *
         eR hsub _ := by rw [← e8]
        _ = _ := by rw [mM, mM, mU, mU]; simp only [mU]
     · exact (cA (fun u : ℤˣ => ((u : ℤ) : K)) hτ.2.2.2).trans (by rw [Units.val_mul, Int.cast_mul])
 · rw [← hrhs]
   have hsw : ∀ (f : EP (ν.cells \ lam.cells : Finset (ℕ × ℕ)) →
    EP (ν.cells \ lam.cells : Finset (ℕ × ℕ)) →
    EP lam.cells → EP lam.cells → PA K ν.cells),
    (∑ σ1 ∈ rF (ν.cells \ lam.cells), ∑ τ1 ∈ cF (ν.cells \ lam.cells), ∑ σ2 ∈ rF lam.cells,
     ∑ τ2 ∈ cF lam.cells, f σ1 τ1 σ2 τ2) =
    (∑ τ2 ∈ cF lam.cells, ∑ σ2 ∈ rF lam.cells, ∑ τ1 ∈ cF (ν.cells \ lam.cells),
     ∑ σ1 ∈ rF (ν.cells \ lam.cells), f σ1 τ1 σ2 τ2) := fun f => by
    rw [sum_comm]
    trans ∑ τ1 ∈ cF (ν.cells \ lam.cells), ∑ σ2 ∈ rF lam.cells, ∑ σ1 ∈ rF (ν.cells \ lam.cells),
     ∑ τ2 ∈ cF lam.cells, f σ1 τ1 σ2 τ2
    · exact sc fun _ _ => sum_comm
    trans ∑ τ1 ∈ cF (ν.cells \ lam.cells), ∑ σ2 ∈ rF lam.cells, ∑ τ2 ∈ cF lam.cells,
      ∑ σ1 ∈ rF (ν.cells \ lam.cells), f σ1 τ1 σ2 τ2
    · exact sc fun _ _ => sc fun _ _ => sum_comm
    rw [sum_comm]
    trans ∑ σ2 ∈ rF lam.cells, ∑ τ2 ∈ cF lam.cells, ∑ τ1 ∈ cF (ν.cells \ lam.cells),
      ∑ σ1 ∈ rF (ν.cells \ lam.cells), f σ1 τ1 σ2 τ2
    · exact sc fun _ _ => sum_comm
    exact sum_comm
   rw [hsw]
   exact sc fun τ2 _ => sc fun σ2 _ =>
    sc fun τ1 _ => sc fun σ1 _ => by congr 1; simp only [mM, mU]
lemma u9 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν) :
 u4 K hsub (bE K ν.cells * aE K ν.cells) =
  eLA K hsub (bE K (ν.cells \ lam.cells) * aE K (ν.cells \ lam.cells)) *
  eRA K hsub (bE K lam.cells * aE K lam.cells) := by
 have hstar_proj : ∀ z : PA K ν.cells, pS K (u4 K hsub z) = u4 K hsub (pS K z) := by
  intro z; induction z using induction_linear with
  | zero => simp
  | add x y hx hy => simp [mA, hx, hy]
  | single π c =>
   classical
   rw [u5, a4, u5]
   have hiff_aux : ∀ (ρ : EP ν.cells), (∀ y : ν.cells, y.1 ∈ lam.cells → (ρ y).1 ∈ lam.cells) →
    ∀ w : ν.cells, (ρ w).1 ∈ lam.cells ↔ w.1 ∈ lam.cells := fun ρ h => by
    let S1 := lam.cells.attach.image (fun u => (⟨u.1, hsub u.2⟩ : ν.cells))
    have heq := eq_of_subset_of_card_le (s := S1.image ρ) (t := S1) (by
     intro w hw; simp only [mem_image, S1, mAt, true_and] at hw ⊢
     obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hw
     exact ⟨⟨(ρ ⟨u.1, hsub u.2⟩).1, h ⟨u.1, hsub u.2⟩ u.2⟩, rfl⟩)
     (by rw [card_image_of_injective _ ρ.injective])
    intro w; constructor
    · intro hpw
      have hm : ρ w ∈ S1 := by simp only [S1, mem_image, mAt, true_and]; exact ⟨⟨(ρ w).1, hpw⟩, rfl⟩
      rw [← heq] at hm; simp only [S1, mem_image, mAt, true_and] at hm
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hm
      have hwu : (⟨u.1, hsub u.2⟩ : ν.cells) = w := ρ.injective hu
      exact (cA Subtype.val hwu) ▸ u.2
    · exact h w
   have hiff : (∀ y : ν.cells, y.1 ∈ lam.cells → (π y).1 ∈ lam.cells) ↔
    (∀ y : ν.cells, y.1 ∈ lam.cells → (π⁻¹ y).1 ∈ lam.cells) :=
    ⟨fun h y hy => (hiff_aux π h (π⁻¹ y)).mp (by simpa using hy),
     fun h y hy => (hiff_aux π⁻¹ h (π y)).mp (by simpa using hy)⟩
   by_cases h : ∀ y : ν.cells, y.1 ∈ lam.cells → (π y).1 ∈ lam.cells
   · rw [iP h, iP (hiff.mp h), a4]
   · rw [iN h, iN (fun h' => h (hiff.mpr h')), mZ]
 have hstarL : ∀ x : PA K (ν.cells \ lam.cells), pS K (eLA K hsub x) = eLA K hsub (pS K x) := by
  intro x; induction x using induction_linear with
  | zero => simp
  | add a b ha hb => simp [mA, ha, hb]
  | single σ c =>
   rw [t0, a4, a4, t0, map_inv]
 have hstarR : ∀ y : PA K lam.cells, pS K (eRA K hsub y) = eRA K hsub (pS K y) := by
  intro y; induction y using induction_linear with
  | zero => simp
  | add a b ha hb => simp [mA, ha, hb]
  | single τ c =>
   rw [t3, a4, a4, t3, map_inv]
 have h1 := cA (pS K) (u8 (K := K) hsub)
 rw [hstar_proj, a6, a6, hstarR, hstarL] at h1
 have hab_s : ∀ S : Finset (ℕ × ℕ), pS K (aE K S * bE K S) = bE K S * aE K S := fun S => by
  rw [q7, q8, a6, a8, a9]
 rw [← a6, hab_s ν.cells, ← eLC] at h1
 have hL : pS K (bE K (ν.cells \ lam.cells) * aE K (ν.cells \ lam.cells)) =
  aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) := by
  rw [q7, q8, a6, a8, a9]
 have h2 := cA (pS K) (u8 (K := K) hsub)
 rw [hstar_proj, hab_s ν.cells, a6, hstarR, hstarL,
  hab_s lam.cells, hab_s (ν.cells \ lam.cells), ← eLC] at h2
 exact h2
lemma v3 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν)
 (x : PA K ν.cells) (y : PA K (ν.cells \ lam.cells)) :
 u4 K hsub (x * eLA K hsub y) = u4 K hsub x * eLA K hsub y := by
 induction y using induction_linear with
 | zero => simp
 | add y1 y2 h1 h2 => rw [mA, mAd, mA, h1, h2, mAd]
 | single σ c =>
  rw [t0]
  exact u7 hsub x (fun z hz => by
   change (P3.eL hsub σ ⟨z.1, hsub hz⟩).1 ∈ lam.cells
   rw [e4 hsub σ ⟨z.1, hz⟩]; exact hz) c
lemma v4 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν)
 (x : PA K ν.cells) (y : PA K lam.cells) :
 u4 K hsub (x * eRA K hsub y) = u4 K hsub x * eRA K hsub y := by
 induction y using induction_linear with
 | zero => simp
 | add y1 y2 h1 h2 => rw [mA, mAd, mA, h1, h2, mAd]
 | single τ c =>
  rw [t3]
  exact u7 hsub x (fun z hz => by
   change (eR hsub τ ⟨z.1, hsub hz⟩).1 ∈ lam.cells
   rw [e6 hsub τ ⟨z.1, hz⟩]; exact (τ ⟨z.1, hz⟩).2) c
lemma sEi {K : Type*} [Field K] [CharZero K] {ν lam : YD} (hsub : lam ≤ ν)
 (r : PA K (ν.cells \ lam.cells))
 (h : aE K ν.cells * bE K ν.cells * eRA K hsub (bE K lam.cells * aE K lam.cells) *
  eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r) = 0) :
 aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r = 0 := by
 have hp := cA (u4 K hsub) h
 rw [mZ, v3, v4, u8] at hp
 have hre : eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells)) *
  eRA K hsub (aE K lam.cells * bE K lam.cells) *
  eRA K hsub (bE K lam.cells * aE K lam.cells) *
  eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r) =
  eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) *
   aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r) *
  eRA K hsub (aE K lam.cells * bE K lam.cells * (bE K lam.cells * aE K lam.cells)) := by
  calc eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells)) *
    eRA K hsub (aE K lam.cells * bE K lam.cells) *
    eRA K hsub (bE K lam.cells * aE K lam.cells) *
    eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r)
    = eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells)) *
     (eRA K hsub (aE K lam.cells * bE K lam.cells * (bE K lam.cells * aE K lam.cells)) *
      eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r)) := by
        simp only [mM, mU]
   _ = _ := by rw [← eLC]; simp only [mM, mU]
 rw [hre] at hp
 have h0 := u3 hsub _ _ hp (s6 lam.cells)
 rw [q7, q8] at h0 ⊢; exact c6 r h0
lemma sEs {K : Type*} [Field K] [CharZero K] {ν lam : YD}
 (hsub : lam ≤ ν) (r : PA K (ν.cells \ lam.cells))
 (h : aE K ν.cells * bE K ν.cells * eRA K hsub (aE K lam.cells * bE K lam.cells) *
  eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r) = 0) :
 aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r = 0 := by
 have hp := cA (u4 K hsub) h
 rw [mZ, v3, v4, u8] at hp
 obtain ⟨hlam, hlam_ne, hlam_sq⟩ := r9 (K := K) lam
 have hre : eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells)) *
  eRA K hsub (aE K lam.cells * bE K lam.cells) *
  eRA K hsub (aE K lam.cells * bE K lam.cells) *
  eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r) =
  hlam • (eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) *
   aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r) *
  eRA K hsub (aE K lam.cells * bE K lam.cells)) := by
  calc eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells)) *
    eRA K hsub (aE K lam.cells * bE K lam.cells) *
    eRA K hsub (aE K lam.cells * bE K lam.cells) *
    eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r)
    = eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells)) *
     (eRA K hsub (aE K lam.cells * bE K lam.cells * (aE K lam.cells * bE K lam.cells)) *
      eLA K hsub (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells) * r)) := by
        simp only [mM, mU]
   _ = _ := by rw [hlam_sq, mX, sMA, mSC, ← eLC]; simp only [mM, mU]
 rw [hre] at hp
 have hp' := (smul_eq_zero.mp hp).resolve_left hlam_ne
 have h0 := u3 hsub _ _ hp' (s4 lam.cells)
 rw [q7, q8] at h0 ⊢; exact c6 r h0
lemma v5 {K : Type*} [Field K] [CharZero K] {μ ν : YD}
 (hcov : P5.Covers μ ν) (r : PA K μ.cells)
 (h : eRA K hcov.1 (r * (bE K μ.cells * aE K μ.cells)) * (bE K ν.cells * aE K ν.cells) = 0) :
 r * (bE K μ.cells * aE K μ.cells) = 0 := by
 have hproj_left : ∀ x : PA K ν.cells,
  u4 K hcov.1 (eRA K hcov.1 (r * (bE K μ.cells * aE K μ.cells)) * x) =
  eRA K hcov.1 (r * (bE K μ.cells * aE K μ.cells)) * u4 K hcov.1 x := by
  intro x
  have hmul : ∀ (y : PA K μ.cells) (z : PA K ν.cells), u4 K hcov.1 (eRA K hcov.1 y * z) =
   eRA K hcov.1 y * u4 K hcov.1 z := by
   intro y z
   induction y using induction_linear with
   | zero => simp
   | add y1 y2 h1 h2 => rw [mA, aMl, mA, h1, h2, aMl]
   | single τ c =>
    rw [t3]
    induction z using induction_linear with
    | zero => simp
    | add z1 z2 h1 h2 => rw [mAd, mA, mA, h1, h2, mAd]
    | single π d =>
     rw [sMs, u5, u5]
     have hiff : (∀ w : ν.cells, w.1 ∈ μ.cells → ((eR hcov.1 τ * π) w).1 ∈ μ.cells) ↔
      (∀ w : ν.cells, w.1 ∈ μ.cells → (π w).1 ∈ μ.cells) := by
      constructor
      · intro h1 w hw
        have h2 := h1 w hw
        change (eR hcov.1 τ (π w)).1 ∈ μ.cells at h2
        by_contra hnot
        have hx : (π w).1 ∈ ν.cells \ μ.cells := sI ⟨(π w).2, hnot⟩
        have h3 : eR hcov.1 τ (π w) = π w := e7 hcov.1 τ ⟨(π w).1, hx⟩
        rw [h3] at h2; exact hnot h2
      · intro h1 w hw
        change (eR hcov.1 τ ⟨(π w).1, hcov.1 (h1 w hw)⟩).1 ∈ μ.cells
        rw [e6 hcov.1 τ ⟨(π w).1, h1 w hw⟩]; exact (τ ⟨(π w).1, h1 w hw⟩).2
     by_cases h1 : ∀ w : ν.cells, w.1 ∈ μ.cells → (π w).1 ∈ μ.cells
     · rw [iP (hiff.mpr h1), iP h1, sMs]
     · rw [iN (fun h' => h1 (hiff.mp h')), iN h1, mZe]
  exact hmul _ x
 have hp := cA (u4 K hcov.1) h
 rw [mZ, hproj_left, u9] at hp
 have hsd : (ν.cells \ μ.cells).card = 1 := by
  rw [cD hcov.1]
  have : ν.cells.card = μ.cells.card + 1 := hcov.2
  omega
 have htriv : Subsingleton (EP (ν.cells \ μ.cells : Finset (ℕ × ℕ))) := by
  haveI : Subsingleton (ν.cells \ μ.cells : Finset (ℕ × ℕ)) :=
   Fintype.card_le_one_iff_subsingleton.mp (by rw [card_coe, hsd])
  exact ⟨fun a b => eqE fun x => Subsingleton.elim _ _⟩
 have h1_sk : bE K (ν.cells \ μ.cells) * aE K (ν.cells \ μ.cells) = 1 := by
  have : ∀ (S : Finset (ℕ × ℕ)), S.card = 1 → bE K S * aE K S = 1 := fun S hS => by
   haveI : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by rw [card_coe, hS])
   have ha1 : aE K S = 1 := by
    rw [q7, P1.aE]
    have hf : rF S = {1} := by ext σ; simp [mRF, Subsingleton.elim σ 1, (RowPerm S).one_mem]
    rw [hf, sum_singleton]; rfl
   have hb1 : bE K S = 1 := by
    rw [q8, P1.bE]
    have hf : cF S = {1} := by ext τ; simp [mCF, Subsingleton.elim τ 1, (ColPerm S).one_mem]
    rw [hf, sum_singleton]; simp; rfl
   rw [ha1, hb1, mO]
  exact this _ hsd
 rw [h1_sk, map_one, oM, ← mM, mU] at hp
 obtain ⟨hμ, hμ_ne, hμ_sq⟩ := r8 (K := K) μ
 rw [hμ_sq, mSC, mX] at hp
 have hp' := (smul_eq_zero.mp hp).resolve_left hμ_ne
 rw [← mO (eRA K hcov.1 _), ← map_one (eLA K hcov.1), ← eLC] at hp'
 have h1ne : (1 : PA K (ν.cells \ μ.cells)) ≠ 0 := one_ne_zero
 apply MonoidAlgebra.coeff_injective; ext τ₀
 have := cA (fun z : PA K ν.cells =>
  z.coeff (P3.eL hcov.1 1 * eR hcov.1 τ₀)) hp'
 rw [t9, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
 have h1c : (1 : PA K (ν.cells \ μ.cells)).coeff 1 = 1 := by
  rw [MonoidAlgebra.one_def, coeff_single]; exact Finsupp.single_eq_same
 rwa [h1c, oM] at this
section Wedderburn
lemma v6 {K A M ι : Type*} [Semiring K] [Semiring A] [AddCommMonoid M]
 [Module K M] [Module A M] [SMul K A] [IsScalarTower K A M]
 (U : ι → Submodule A M) :
 (⨆ i, (U i).restrictScalars K) ≤ (⨆ i, U i).restrictScalars K :=
 iSup_le fun i _ hx => mem_iSup_of_mem i hx
lemma v7 {K A M ι : Type*} [Semiring K] [Semiring A] [AddCommMonoid M]
 [Module K M] [Module A M] [SMul K A] [IsScalarTower K A M]
 (U : ι → Submodule A M) (x : M) :
 x ∈ (⨆ i, U i).restrictScalars K ↔ x ∈ ⨆ i, (U i).restrictScalars K := by
 constructor
 · intro hx
   exact iSup_induction' U (motive := fun y _ => y ∈ ⨆ i, (U i).restrictScalars K)
    (fun i y hy => mem_iSup_of_mem i hy)
    (zMm _) (fun _ _ _ _ => add_mem _) hx
 · exact fun hx => v6 U hx
abbrev SA (K : Type*) [CommRing K] (d : ℕ) := MonoidAlgebra K (EP (Fin d))
def stE (d : ℕ) (μ : PO d) : μ.1.cells ≃ Fin d := equivFinOfCardEq (by rw [card_coe]; exact μ.2)
def stH (K : Type*) [CommRing K] (d : ℕ) (μ : PO d) :
 PA K μ.1.cells ≃ₐ[K] SA K d :=
 mapDomainAlgEquiv' K (pE (stE d μ))
def v8 (K : Type*) [CommRing K] (d : ℕ) (μ : PO d) :
 SA K d :=
 stH K d μ (bE K μ.1.cells * aE K μ.1.cells)
def eStd (K : Type*) [Field K] [CharZero K] (d : ℕ) (μ : PO d) :
 SA K d :=
 (Cc (r8 (K := K) μ.1))⁻¹ • v8 K d μ
lemma eId {K : Type*} [Field K] [CharZero K] (d : ℕ) (μ : PO d) :
 eStd K d μ * eStd K d μ = eStd K d μ := by
 set c := Cc (r8 (K := K) μ.1)
 have hh := Cs (r8 (K := K) μ.1)
 change (c⁻¹ • v8 K d μ) * (c⁻¹ • v8 K d μ) = c⁻¹ • v8 K d μ; unfold v8
 rw [smul_mul_smul_comm, ← mM, hh.2, mX, sSS, mU, inv_mul_cancel₀ hh.1, mO]
lemma eNz {K : Type*} [Field K] [CharZero K] (d : ℕ) (μ : PO d) :
 eStd K d μ ≠ 0 := by
 set c := Cc (r8 (K := K) μ.1)
 have hh := Cs (r8 (K := K) μ.1)
 intro h0
 have h1 : v8 K d μ = 0 := by
  have := cA (c • ·) h0
  simpa [eStd, c, sSS, mul_inv_cancel₀ hh.1] using this
 have h2 := (stH K d μ).injective (h1.trans (mZ _).symm)
 exact s5 μ.1.cells h2
lemma eSp {K : Type*} [Field K] [CharZero K] (d : ℕ) (μ : PO d)
 (z : SA K d) : ∃ c : K, eStd K d μ * z * eStd K d μ = c • eStd K d μ := by
 set s := Cc (r8 (K := K) μ.1)
 set w := (stH K d μ).symm z
 have hba : ∃ c : K, bE K μ.1.cells * (aE K μ.1.cells * w * bE K μ.1.cells) *
  aE K μ.1.cells = c • (bE K μ.1.cells * aE K μ.1.cells) := by
  rw [r3, q9]; exact P2.d4 μ.1 _
 obtain ⟨c, hc⟩ := hba
 refine ⟨s⁻¹ * c, ?_⟩
 have hz : z = stH K d μ w := ((stH K d μ).apply_symm_apply z).symm
 change (s⁻¹ • v8 K d μ) * z * (s⁻¹ • v8 K d μ) = (s⁻¹ * c) • (s⁻¹ • v8 K d μ); unfold v8
 rw [hz, sMA, sMA, mSC, ← mM, ← mM]
 have hre : (bE K μ.1.cells * aE K μ.1.cells) * w * (bE K μ.1.cells * aE K μ.1.cells) =
  bE K μ.1.cells * (aE K μ.1.cells * w * bE K μ.1.cells) * aE K μ.1.cells := by
  simp only [mU]
 rw [hre, hc, mX, sSS, sSS, sSS]
 congr 1; ring
lemma v9 {K : Type*} [Field K] [CharZero K] (d : ℕ) {μ ν : PO d}
 (hne : μ ≠ ν) :
 (∀ z : SA K d, eStd K d μ * z * eStd K d ν = 0) ∨
 (∀ z : SA K d, eStd K d ν * z * eStd K d μ = 0) := by
 have hne' : μ.1 ≠ ν.1 := fun h => hne (sE h)
 have haux : ∀ (p q : PO d), (∀ (e : q.1.cells ≃ p.1.cells) (w : PA K p.1.cells),
   P2.cElem K p.1.cells * w * mDR K (c7 e).toMonoidHom
     (P2.cElem K q.1.cells) = 0) →
  ∀ z : SA K d, eStd K d p * z * eStd K d q = 0 := fun p q h z => by
  let e : q.1.cells ≃ p.1.cells := (stE d q).trans (stE d p).symm
  have hmap : stH K d p
   (mDR K (c7 e).toMonoidHom
    (P2.cElem K q.1.cells)) = v8 K d q := by
   unfold stH v8 P2.cElem; rw [r3, q9]
   have hcomp : ∀ x : PA K q.1.cells, mapDomainAlgEquiv' K (pE (stE d p))
     (mDR K (c7 e).toMonoidHom x) =
    mapDomainAlgEquiv' K (pE (stE d q)) x := by
    intro x; induction x using induction_linear with
    | zero => simp
    | add a b ha hb => rw [mA, mA, mA, ha, hb]
    | single σ c =>
     simp only [P2.mapDomainRingHom_single', s7]
     congr 1; apply eqE; intro i; simp [pE, c7, e, pCA]
   exact hcomp _
  have h0 := cA (stH K d p) (h e ((stH K d p).symm z))
  rw [mZ, mM, mM, hmap, (stH K d p).apply_symm_apply] at h0
  have heq_p : stH K d p (P2.cElem K p.1.cells) = v8 K d p := by rw [v8, r3, q9]; rfl
  rw [heq_p] at h0
  unfold eStd; rw [sMA, sMA, mSC, h0, smul_zero, smul_zero]
 rcases P2.e3 (K := K) hne' with h | h
 · exact inl (haux μ ν h)
 · exact inr (haux ν μ h)
lemma w0 (K : Type*) [Field K] [CharZero K] (d : ℕ) :
 IsSemisimpleModule (SA K d) (SA K d) := by
 haveI : NeZero (Nat.card (EP (Fin d)) : K) := ⟨cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)⟩
 infer_instance
lemma w3 (K : Type*) [Field K] [CharZero K] (d : ℕ) (μ : PO d) :
 IsSimpleModule (SA K d) (lId (eStd K d μ)) := by
 haveI := w0 K d
 exact P7.n5 (eStd K d μ) (eId d μ)
  (eNz d μ) (eSp d μ)
lemma w4 (K : Type*) [Field K] [CharZero K] (d : ℕ)
 {μ ν : PO d} (hne : μ ≠ ν)
 (f : lId (eStd K d μ) →ₗ[SA K d] lId (eStd K d ν)) :
 f = 0 := by
 haveI := w3 K d μ
 haveI := w3 K d ν
 rcases v9 (K := K) d hne with h | h
 · exact p6 _ _ (eId d μ) h f
 · exact P9.p7 (p6 _ _ (eId d ν) h) f
def w5 (d : ℕ) : EP (Fin d) →* EP (Fin (d + 1)) := viaEmbHom' (Fin.castSuccEmb (n := d))
def stI (K : Type*) [CommRing K] (d : ℕ) : SA K d →ₐ[K] SA K (d + 1) := mapDomainAlgHom K K (w5 d)
lemma w6 {d : ℕ} {μ : PO d} {ν : PO (d + 1)}
 (hcov : P5.Covers μ.1 ν.1) :
 ∃ ρ : EP (Fin (d + 1)), ∀ σ : EP μ.1.cells, pE (stE (d + 1) ν) (eR hcov.1 σ) =
  ρ * w5 d (pE (stE d μ) σ) * ρ⁻¹ := by
 have hsd : (ν.1.cells \ μ.1.cells).card = 1 := by
  rw [cD hcov.1]
  have h1 : ν.1.cells.card = d + 1 := ν.2
  have h2 : μ.1.cells.card = d := μ.2
  omega
 obtain ⟨c0, hc0⟩ := card_eq_one.mp hsd
 have hc0_mem : c0 ∈ ν.1.cells \ μ.1.cells := hc0 ▸ mem_singleton_self c0
 let e0 : Option μ.1.cells ≃ ν.1.cells :=
  { toFun := fun o => match o with
     | none => ⟨c0, (sD hc0_mem).1⟩
     | some y => ⟨y.1, hcov.1 y.2⟩
    invFun := fun z =>
     open Classical in
     if hz : z.1 ∈ μ.1.cells then some ⟨z.1, hz⟩ else none
    left_inv := fun o => by
     classical cases o with
     | none => exact dif_neg (sD hc0_mem).2
     | some y => exact dif_pos y.2
    right_inv := fun z => by
     classical by_cases hz : z.1 ∈ μ.1.cells
     · simp [hz]
     · have hze : z.1 = c0 := fMS.mp (hc0 ▸ sI ⟨z.2, hz⟩)
       simp [hz]; exact sE hze.symm }
 let e : Fin (d + 1) ≃ ν.1.cells := (finSuccEquivLast (n := d)).trans
   { toFun := fun s => match s with
      | some i => e0 (some ((stE d μ).symm i))
      | none => e0 none
     invFun := fun z => match e0.symm z with
      | some y => some (stE d μ y)
      | none => none
     left_inv := fun s => by cases s <;> simp
     right_inv := fun z => by
      cases h : e0.symm z with
      | none =>
       simpa [h] using e0.apply_symm_apply z
      | some y =>
       simpa [h, (stE d μ).symm_apply_apply] using e0.apply_symm_apply z }
 let ρ : EP (Fin (d + 1)) := e.trans (stE (d + 1) ν)
 refine ⟨ρ, fun σ => ?_⟩
 apply eqE; intro i
 have h1 : ∀ j : Fin (d + 1), ρ (w5 d (pE (stE d μ) σ) j) =
  pE (stE (d + 1) ν) (eR hcov.1 σ) (ρ j) := by
  intro j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · have hk_in : w5 d (pE (stE d μ) σ) k.castSucc = ((pE (stE d μ) σ) k).castSucc :=
     s8 Fin.castSuccEmb _ _
    rw [hk_in]
    have hρ_eq : ∀ x : Fin (d + 1), ρ x = stE (d + 1) ν (e x) := fun _ => rfl
    have hpe : ∀ (x : Fin (d + 1)), pE (stE (d + 1) ν) (eR hcov.1 σ) (ρ x) =
     stE (d + 1) ν (eR hcov.1 σ (e x)) := fun x => by
     simp [pE, pCA, ρ]
    rw [hρ_eq, hpe]; congr 1
    have he_k : ∀ x : Fin d,
     e x.castSucc = ⟨((stE d μ).symm x).1, hcov.1 ((stE d μ).symm x).2⟩ := by
     intro x
     change (match finSuccEquivLast (n := d) x.castSucc with
      | some i => e0 (some ((stE d μ).symm i))
      | none => e0 none) = _
     have hfc : finSuccEquivLast (n := d) x.castSucc = some x := finSuccEquivLast_castSucc x
     rw [hfc]; rfl
    rw [he_k, he_k, e6 hcov.1 σ ((stE d μ).symm k)]
    congr 1; simp [pE, pCA]
  · have hlast_fix : w5 d (pE (stE d μ) σ) (last d) = last d := s9 Fin.castSuccEmb _ (last d)
      (fun ⟨k, hk⟩ => Fin.castSucc_ne_last k hk)
    rw [hlast_fix]
    have hpe : pE (stE (d + 1) ν) (eR hcov.1 σ) (ρ (last d)) =
     stE (d + 1) ν (eR hcov.1 σ (e (last d))) := by
     simp [pE, pCA, ρ]
    rw [hpe]; change stE (d + 1) ν (e (last d)) = _; congr 1
    have he_last : e (last d) = ⟨c0, (sD hc0_mem).1⟩ := by simp [e, e0, finSuccEquivLast]
    rw [he_last, e7 hcov.1 σ ⟨c0, hc0_mem⟩]
 have := h1 (ρ⁻¹ i)
 simpa [Perm.mul_apply] using this.symm
lemma w7 (K : Type*) [Field K] [CharZero K] {d : ℕ}
 {μ : PO d} {ν : PO (d + 1)}
 (hcov : P5.Covers μ.1 ν.1) :
 letI : Module (SA K d) (lId (eStd K (d + 1) ν)) := compHom _ (stI K d).toRingHom
 ∃ φ : lId (eStd K d μ) →ₗ[SA K d]
  lId (eStd K (d + 1) ν), φ ≠ 0 := by
 letI : Module (SA K d) (lId (eStd K (d + 1) ν)) := compHom _ (stI K d).toRingHom
 obtain ⟨ρ, hρ⟩ := w6 hcov
 have hconj : ∀ x : PA K μ.1.cells, stH K (d + 1) ν (eRA K hcov.1 x) =
  single ρ (1 : K) * stI K d (stH K d μ x) * single ρ⁻¹ (1 : K) := by
  intro x; induction x using induction_linear with
  | zero => simp
  | add a b ha hb => simp [mA, aMl, mAd, ha, hb]
  | single σ c =>
   rw [t3, stH, stH, s7, s7]
   change single _ c = single ρ (1 : K) * mapDomain (w5 d) (single _ c) * single ρ⁻¹ (1 : K)
   rw [mDS, sMs, sMs, oM, mO, hρ σ]
 let f : lId (eStd K d μ) →ₗ[SA K d]
  lId (eStd K (d + 1) ν) :=
  { toFun := fun x =>
     ⟨stI K d x.1 * single ρ⁻¹ (1 : K) * eStd K (d + 1) ν, (o9 _ _).mpr ⟨_, rfl⟩⟩
    map_add' := fun x y => sE (by simp [mA, aMl])
    map_smul' := fun r x => sE (by
     change stI K d (r * x.1) * single ρ⁻¹ (1 : K) * eStd K (d + 1) ν =
      stI K d r * (stI K d x.1 * single ρ⁻¹ (1 : K) * eStd K (d + 1) ν)
     simp only [mM, mU]) }
 refine ⟨f, fun hf0 => ?_⟩
 have hmem : eStd K d μ ∈ lId (eStd K d μ) := subset_span (sMS _)
 have h0 : stI K d (eStd K d μ) * single ρ⁻¹ (1 : K) * eStd K (d + 1) ν = 0 :=
  cA (fun g => (g ⟨eStd K d μ, hmem⟩).1) hf0
 have h1 : single ρ (1 : K) * stI K d (eStd K d μ) * single ρ⁻¹ (1 : K) * eStd K (d + 1) ν = 0 := by
  rw [mU (single ρ (1 : K)), mU (single ρ (1 : K)), h0, mZe]
 have h1' : stH K (d + 1) ν (eRA K hcov.1 ((stH K d μ).symm (eStd K d μ))) *
  eStd K (d + 1) ν = 0 := by
  rw [hconj, (stH K d μ).apply_symm_apply]; exact h1
 rw [show (stH K d μ).symm (eStd K d μ) = (Cc (r8 (K := K) μ.1))⁻¹ •
   (bE K μ.1.cells * aE K μ.1.cells) by simp [eStd, v8]] at h1'
 unfold eStd v8 at h1'; rw [mX, mX, sMA, mSC, ← mM] at h1'
 have hμ_ne := (Cs (r8 (K := K) μ.1)).1
 have hν_ne := (Cs (r8 (K := K) ν.1)).1
 have h2 := (smul_eq_zero.mp ((smul_eq_zero.mp h1').resolve_left (inv_ne_zero hμ_ne))).resolve_left
  (inv_ne_zero hν_ne)
 have h3 := (stH K (d + 1) ν).injective (h2.trans (mZ _).symm)
 have h4 := v5 hcov 1 (by simpa using h3)
 exact s5 μ.1.cells (by simpa using h4)
lemma w8 {K A M : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
 [IsSemisimpleModule A A]
 [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
 {ι : Type*} [Fintype ι] (e : ι → A)
 [∀ i, IsSimpleModule A (lId (e i))]
 (hnom : ∀ i j, i ≠ j → ∀ f : lId (e i) →ₗ[A] lId (e j), f = 0)
 (U : ι → Submodule A M)
 (hiso : ∀ i, Nonempty (lId (e i) ≃ₗ[A] U i)) :
 iSupIndep U := by
 classical
 have hsurj : ∀ j : ι, ∃ (r : ℕ) (f : (Fin r → lId (e j)) →ₗ[A] M), range f = U j := fun j => by
  obtain ⟨iso⟩ := hiso j
  refine ⟨1, (U j).subtype.comp (iso.toLinearMap.comp (LinearMap.proj 0)), ?_⟩
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; exact (iso (v 0)).2
  · intro y hy; refine ⟨fun _ => iso.symm ⟨y, hy⟩, ?_⟩
    change (iso (iso.symm ⟨y, hy⟩)).1 = y; rw [iso.apply_symm_apply]
 rw [iSupIndep_def]; intro i; rw [disjoint_iff]
 by_contra hne
 have hUi_simp : IsSimpleModule A (U i) := by
  obtain ⟨iso⟩ := hiso i
  have hsimp := (inferInstance : IsSimpleModule A (lId (e i))).toIsSimpleOrder
  exact { toIsSimpleOrder := {
   exists_pair_ne := ⟨⊥, ⊤, fun h => by
    obtain ⟨x, hx⟩ : ∃ x : lId (e i), x ≠ 0 := by
     haveI := (inferInstance : IsSimpleModule A (lId (e i))).nontrivial
     exact exists_ne 0
    have hm : iso x ∈ (⊥ : Submodule A (U i)) := h.symm ▸ mem_top
    exact hx (iso.injective ((mem_bot A).mp hm |>.trans (mZ iso).symm))⟩
   eq_bot_or_eq_top := fun W => by
    rcases (hsimp.eq_bot_or_eq_top (W.comap iso.toLinearMap) : _ ∨ _) with hb | ht
    · left; rw [eq_bot_iff]; intro x hx
      have : iso.symm x ∈ W.comap iso.toLinearMap := by simpa [iso.apply_symm_apply] using hx
      have h0 : iso.symm x = 0 := (mem_bot A).mp (hb ▸ this)
      rw [← iso.apply_symm_apply x, h0, mZ]; exact zMm _
    · right; rw [eq_top_iff]; intro x _
      have : iso.symm x ∈ W.comap iso.toLinearMap := ht ▸ mem_top
      simpa [iso.apply_symm_apply] using this } }
 have hle : U i ≤ ⨆ (j) (_ : j ≠ i), U j := by
  let W : Submodule A (U i) := (⨆ (j) (_ : j ≠ i), U j).comap (U i).subtype
  have hWne : W ≠ ⊥ := by
   obtain ⟨x, hx, hxn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
   intro h0
   have : (⟨x, hx.1⟩ : U i) ∈ (⊥ : Submodule A (U i)) := h0 ▸ hx.2
   exact hxn (cA Subtype.val ((mem_bot A).mp this))
  have hWtop : W = ⊤ := (hUi_simp.eq_bot_or_eq_top W).resolve_left hWne
  intro x hx; exact (hWtop ▸ mem_top : (⟨x, hx⟩ : U i) ∈ W)
 have hL2 : U i ≤ ⨆ j : {j : ι // j ≠ i}, U j.1 := by
  calc U i ≤ ⨆ (j) (_ : j ≠ i), U j := hle
   _ = ⨆ j : {j : ι // j ≠ i}, U j.1 := by simp [iSup_subtype]
 have hres := P9.q2 (K := K) (A := A)
  (ι := {j : ι // j ≠ i})
  (fun j => e j.1) (fun j => U j.1) (fun j => hsurj j.1) (L := U i) hL2
 rcases hres with ⟨⟨j, hji⟩, g, hg⟩
 obtain ⟨iso⟩ := hiso i
 exact hg (by
  have h0 := hnom i j hji.symm (g.comp iso.toLinearMap)
  refine lmE fun x => ?_
  have := cA (fun f => f (iso.symm x)) h0
  simpa [iso.apply_symm_apply] using this)
lemma w9 (K : Type*) [Field K] [CharZero K] {d : ℕ}
 (ν : PO (d + 1)) :
 open Classical in
 ∑ μ ∈ univ.filter (fun μ : PO d => μ.1 ≤ ν.1),
  Module.finrank K ((lId (eStd K d μ)).restrictScalars K) ≤
 Module.finrank K ((lId (eStd K (d + 1) ν)).restrictScalars K) := by
 classical
 letI : Module (SA K d) (lId (eStd K (d + 1) ν)) := compHom _ (stI K d).toRingHom
 haveI : IsScalarTower K (SA K d) (lId (eStd K (d + 1) ν)) := ⟨fun c r x => sE (by
   change stI K d (c • r) * x.1 = c • (stI K d r * x.1)
   rw [mX, sMA])⟩
 let ι := {μ : PO d // μ.1 ≤ ν.1}
 have hcov : ∀ μ : ι, P5.Covers μ.1.1 ν.1 := fun μ =>
  ⟨μ.2, by rw [ν.2, μ.1.2]⟩
 have hhom : ∀ μ : ι, ∃ φ : lId (eStd K d μ.1) →ₗ[SA K d]
  lId (eStd K (d + 1) ν), φ ≠ 0 := fun μ => w7 K (hcov μ)
 choose φ hφ using hhom
 have hinj : ∀ μ : ι, Function.Injective (φ μ) := fun μ => by
  haveI := w3 K d μ.1
  rw [iIm]
  have hk := (eq_bot_or_eq_top (ker (φ μ))).resolve_right fun ht =>
   hφ μ (lmE fun x => mem_ker.mp (ht ▸ mem_top))
  intro x hx; exact (mem_bot _).mp (hk ▸ mem_ker.mpr hx)
 let U : ι → Submodule (SA K d) (lId (eStd K (d + 1) ν)) := fun μ => range (φ μ)
 haveI : ∀ μ : ι, IsSimpleModule (SA K d) (lId (eStd K d μ.1)) := fun μ => w3 K d μ.1
 have hind := w8 (K := K) (fun μ : ι => eStd K d μ.1)
  (fun μ1 μ2 hne f => w4 K d (fun h => hne (sE h)) f) U
  (fun μ => ⟨ofInjective (φ μ) (hinj μ)⟩)
 have hindK : iSupIndep (fun μ : ι => (U μ).restrictScalars K) := by
  rw [iSupIndep_def] at hind ⊢; intro μ
  have h := hind μ
  rw [disjoint_iff] at h ⊢
  ext x; simp only [Submodule.mem_inf, mem_bot]
  constructor
  · intro hx
    have hx2 : x ∈ (⨆ (j) (_ : j ≠ μ), U j).restrictScalars K := by
     have := (v7 (fun j : {j : ι // j ≠ μ} => U j.1) x).mpr (by
      have h2 : x ∈ ⨆ j : {j : ι // j ≠ μ}, (U j.1).restrictScalars K := by
       simpa [iSup_subtype] using hx.2
      exact h2)
     simpa [iSup_subtype] using this
    have hm : x ∈ U μ ⊓ ⨆ (j) (_ : j ≠ μ), U j := ⟨hx.1, hx2⟩
    rw [h] at hm; exact (mem_bot _).mp hm
  · rintro rfl; exact ⟨zMm _, zMm _⟩
 have hfin_le : ∑ μ : ι, Module.finrank K ((U μ).restrictScalars K) ≤
  Module.finrank K ((lId (eStd K (d + 1) ν)).restrictScalars K) := by
  calc ∑ μ : ι, Module.finrank K ((U μ).restrictScalars K)
    = Module.finrank K ↥(⨆ μ : ι, (U μ).restrictScalars K) := (finrank_iSup_eq_sum' _ hindK).symm
   _ ≤ Module.finrank K ((lId (eStd K (d + 1) ν)).restrictScalars K) :=
    Submodule.finrank_le _
 have hsum_eq : ∑ i ∈ univ.filter (fun μ : PO d => μ.1 ≤ ν.1),
  Module.finrank K ((lId (eStd K d i)).restrictScalars K) =
  ∑ μ : ι, Module.finrank K ((U μ).restrictScalars K) :=
  (sum_nbij (fun μ : ι => μ.1)
   (fun μ _ => fR ⟨mUn _, μ.2⟩)
   (fun a _ b _ h => sE h)
   (fun i hi => ⟨⟨i, (fM hi).2⟩, mUn _, rfl⟩)
   (fun μ _ => ((ofInjective (φ μ) (hinj μ)).restrictScalars K).finrank_eq.symm)).symm
 exact hsum_eq ▸ hfin_le
lemma x3 (K : Type*) [Field K] [CharZero K] (d : ℕ)
 (μ : PO d) :
 P5.sTC μ.1 ≤ Module.finrank K ((lId (eStd K d μ)).restrictScalars K) := by
 classical
 induction d with
 | zero =>
  have hf0 : P5.sTC μ.1 = 1 := by
   have h0 : μ.1 = ⊥ := by
    ext c; have hc : μ.1.cells = ∅ := card_eq_zero.mp μ.2
    change c ∈ μ.1.cells ↔ c ∈ (∅ : Finset (ℕ × ℕ)); rw [hc]
   have hbot_col : (⊥ : YD).colLen 0 = 0 := by rw [YoungDiagram.colLen, Nat.find_eq_zero]; simp
   have hbc : (⊥ : YD).card = 0 := by simp
   rw [h0]; unfold P5.sTC
   refine Fintype.card_eq_one_iff.mpr
    ⟨⟨[], ⟨by simp, by simp, by simp, by simp, by simp⟩,
     by simp [YoungDiagram.rowLens, hbot_col], by simp [hbc]⟩, fun t =>
     P5.TabOf.ext (List.eq_nil_of_length_eq_zero (by
      have := cA List.length t.shape
      simpa [YoungDiagram.rowLens, hbot_col] using this))⟩
  rw [hf0]
  have hmem : eStd K 0 μ ∈ lId (eStd K 0 μ) := subset_span (sMS _)
  have hne : (⟨eStd K 0 μ, hmem⟩ : (lId (eStd K 0 μ)).restrictScalars K) ≠ 0 :=
   fun h => eNz 0 μ (cA Subtype.val h)
  haveI : Nontrivial ((lId (eStd K 0 μ)).restrictScalars K) := ⟨⟨_, 0, hne⟩⟩
  exact Module.finrank_pos
 | succ d ih =>
  rw [m6 μ.1 μ.2]; exact le_trans (sum_le_sum fun lam _ => ih lam) (w9 K μ)
theorem x4 (K : Type*) [Field K] [CharZero K] (d : ℕ) :
 (∀ μ : PO d, Module.finrank K ((lId (eStd K d μ)).restrictScalars K) = P5.sTC μ.1) ∧
 (iSupIndep (fun μ : PO d => tId (eStd K d μ))) ∧
 (⨆ μ : PO d, tId (eStd K d μ) = ⊤) ∧
 (∀ μ : PO d, ∀ J : Submodule (SA K d) (SA K d), (∀ x ∈ J, ∀ b : SA K d, x * b ∈ J) →
  J ≤ tId (eStd K d μ) → J ≠ ⊥ →
  J = tId (eStd K d μ)) := by
 classical
 haveI := w0 K d
 haveI : ∀ μ : PO d, IsSimpleModule (SA K d) (lId (eStd K d μ)) := w3 K d
 have hind := P9.q3 (K := K) (eStd K d)
  (fun μ ν hne f => w4 K d hne f)
 have hdim_I : ∀ μ : PO d, Module.finrank K ((tId (eStd K d μ)).restrictScalars K) =
  Module.finrank K ((lId (eStd K d μ)).restrictScalars K) ^ 2 := fun μ =>
  P9.q1 (eStd K d μ) (eId d μ) (eSp d μ)
   ((P7.n4 (eStd K d μ) (eId d μ)).trans
    (LinearEquiv.ofEq _ _ (by
     ext x; exact (o9 _ x).symm)).finrank_eq)
 have hindK : iSupIndep (fun μ : PO d =>
  (tId (eStd K d μ)).restrictScalars K) := by
  rw [iSupIndep_def] at hind ⊢; intro μ
  have h := hind μ
  rw [disjoint_iff] at h ⊢
  ext x; simp only [Submodule.mem_inf, mem_bot]
  constructor
  · intro hx
    have hx2 : x ∈ (⨆ (j) (_ : j ≠ μ), tId (eStd K d j)).restrictScalars K := by
     have := (v7
      (fun j : {j : PO d // j ≠ μ} => tId (eStd K d j.1))
      x).mpr (by simpa [iSup_subtype] using hx.2)
     simpa [iSup_subtype] using this
    have hm : x ∈ tId (eStd K d μ) ⊓
     ⨆ (j) (_ : j ≠ μ), tId (eStd K d j) := ⟨hx.1, hx2⟩
    rw [h] at hm; exact (mem_bot _).mp hm
  · rintro rfl; exact ⟨zMm _, zMm _⟩
 have hdim_A : Module.finrank K (SA K d) = Nat.factorial d := by
  have b : Basis (EP (Fin d)) K (SA K d) := Finsupp.basisSingleOne.map (coeffLinearEquiv K).symm
  rw [Module.finrank_eq_card_basis b, Fintype.card_perm, Fintype.card_fin]
 have hle1 : Nat.factorial d ≤ ∑ μ : PO d,
  Module.finrank K ((lId (eStd K d μ)).restrictScalars K) ^ 2 := by
  rw [← m7 d]; exact sum_le_sum fun μ _ => Nat.pow_le_pow_left (x3 K d μ) 2
 have hle2 : ∑ μ : PO d, Module.finrank K ((lId (eStd K d μ)).restrictScalars K) ^ 2 ≤
  Nat.factorial d := by
  calc ∑ μ : PO d,
    Module.finrank K ((lId (eStd K d μ)).restrictScalars K) ^ 2
    = ∑ μ : PO d, Module.finrank K ((tId (eStd K d μ)).restrictScalars K) :=
     sc fun μ _ => (hdim_I μ).symm
   _ = Module.finrank K ↥(⨆ μ : PO d,
    (tId (eStd K d μ)).restrictScalars K) :=
    (finrank_iSup_eq_sum' _ hindK).symm
   _ ≤ Module.finrank K (SA K d) := Submodule.finrank_le _
   _ = Nat.factorial d := hdim_A
 have hsum_eq : ∑ μ : PO d, (P5.sTC μ.1) ^ 2 = ∑ μ : PO d,
   Module.finrank K ((lId (eStd K d μ)).restrictScalars K) ^ 2 := by
  rw [m7 d]; exact le_antisymm hle1 hle2
 have heq_sq : ∀ μ : PO d, Module.finrank K ((lId (eStd K d μ)).restrictScalars K) =
  P5.sTC μ.1 := fun μ => by
  have hsq := (sum_eq_sum_iff_of_le (fun ν _ =>
   Nat.pow_le_pow_left (x3 K d ν) 2)).mp hsum_eq μ (mUn _)
  exact (Nat.pow_left_injective (by norm_num) hsq).symm
 have htop : ⨆ μ : PO d, tId (eStd K d μ) = ⊤ := by
  have htopK : (⨆ μ : PO d, (tId (eStd K d μ)).restrictScalars K) = ⊤ := eq_top_of_finrank_eq (by
    rw [finrank_iSup_eq_sum' _ hindK, hdim_A, ← m7 d]
    exact sc fun μ _ => by rw [hdim_I, heq_sq])
  rw [eq_top_iff]; intro x _
  have hxK : x ∈ ⨆ μ : PO d, (tId (eStd K d μ)).restrictScalars K := htopK ▸ mem_top
  exact (v7 (K := K) (A := SA K d)
   (fun μ : PO d => tId (eStd K d μ)) x).mpr hxK
 exact ⟨heq_sq, hind, htop, fun μ J hJr hJl hJn =>
  P9.q4 (eStd K d μ) (eId d μ) (eSp d μ) J hJr hJl hJn⟩
end Wedderburn
section SkewSandwich
def x5 {k d : ℕ} (hkd : k ≤ d) : EP (Fin k) →* EP (Fin d) := viaEmbHom' (castLEEmb hkd)
def sIA (K : Type*) [CommRing K] {k d : ℕ} (hkd : k ≤ d) :
 SA K k →ₐ[K] SA K d :=
 mapDomainAlgHom K K (x5 hkd)
lemma x6 {k m : ℕ} {lam : PO k}
 {ν : PO (k + m)} (hsub : lam.1 ≤ ν.1) :
 ∃ ρ : EP (Fin (k + m)), ∀ τ : EP lam.1.cells, pE (stE (k + m) ν) (eR hsub τ) =
  ρ * x5 (lR k m) (pE (stE k lam) τ) * ρ⁻¹ := by
 have hsd : (ν.1.cells \ lam.1.cells).card = m := by
  rw [cD hsub]
  have h1 : ν.1.cells.card = k + m := ν.2
  have h2 : lam.1.cells.card = k := lam.2; omega
 let fSk : (ν.1.cells \ lam.1.cells : Finset (ℕ × ℕ)) ≃ Fin m :=
  equivFinOfCardEq (by rw [card_coe, hsd])
 let e : Fin (k + m) ≃ ν.1.cells := finSumFinEquiv.symm.trans
   ((Equiv.sumComm (Fin k) (Fin m)).trans
    ((sumCongr fSk.symm (stE k lam).symm).trans (cSp ν.1 lam.1 hsub)))
 let ρ : EP (Fin (k + m)) := e.trans (stE (k + m) ν)
 refine ⟨ρ, fun τ => ?_⟩
 apply eqE; intro i
 have h1 : ∀ j : Fin (k + m), ρ (x5 (lR k m) (pE (stE k lam) τ) j) =
  pE (stE (k + m) ν) (eR hsub τ) (ρ j) := by
  intro j
  by_cases hj : j.1 < k
  · let a : Fin k := ⟨j.1, hj⟩
    have hja : j = castLE (lR k m) a := rfl
    rw [hja]
    have hact : x5 (lR k m) (pE (stE k lam) τ)
     (castLE (lR k m) a) =
     castLE (lR k m) ((pE (stE k lam) τ) a) :=
     s8 (castLEEmb _) _ _
    rw [hact]
    have he_k : ∀ x : Fin k, e (castLE (lR k m) x) =
     ⟨((stE k lam).symm x).1, hsub ((stE k lam).symm x).2⟩ := fun x => by
     change (cSp ν.1 lam.1 hsub) (sumCongr fSk.symm (stE k lam).symm
      (Equiv.sumComm _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl x))))) = _
     simp [cSp, OMA.S_mo_421339.cellSplit]
    have hpe : pE (stE (k + m) ν) (eR hsub τ)
     (ρ (castLE (lR k m) a)) =
     stE (k + m) ν (eR hsub τ (e (castLE (lR k m) a))) := by
     simp [pE, pCA, ρ]
    rw [hpe]; change stE (k + m) ν (e _) = _; rw [he_k, he_k, e6 hsub τ ((stE k lam).symm a)]
    congr 1; simp [pE, pCA]
  · let b : Fin m := ⟨j.1 - k, by omega⟩
    have hjb : j = finSumFinEquiv (Sum.inr b) := Fin.ext (by simp [b]; omega)
    have hfix : x5 (lR k m) (pE (stE k lam) τ) j = j := s9 (castLEEmb (lR k m)) _ j
      (fun ⟨x, hx⟩ => by have := cA Fin.val hx; simp at this; omega)
    rw [hfix]
    have hpe : pE (stE (k + m) ν) (eR hsub τ) (ρ j) = stE (k + m) ν (eR hsub τ (e j)) := by
     simp [pE, pCA, ρ]
    rw [hpe]; change stE (k + m) ν (e j) = _; congr 1
    have he_m : e j = ⟨(fSk.symm b).1, (sD (fSk.symm b).2).1⟩ := by
     rw [hjb]
     change (cSp ν.1 lam.1 hsub) (sumCongr fSk.symm (stE k lam).symm
      (Equiv.sumComm _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr b))))) = _
     simp [cSp, OMA.S_mo_421339.cellSplit]
    rw [he_m, e7 hsub τ (fSk.symm b)]
 have := h1 (ρ⁻¹ i)
 simpa [Perm.mul_apply] using this.symm
def x7 {k m : ℕ} (lam : PO k)
 (ν : PO (k + m + 1)) (hsub : lam.1 ≤ ν.1)
 (T : SkewSYT (ν.1.cells \ lam.1.cells)) :
 (ν.1.cells \ lam.1.cells : Finset (ℕ × ℕ)) :=
 have hsd : (ν.1.cells \ lam.1.cells).card = m + 1 := by
  rw [cD hsub]
  have h1 : ν.1.cells.card = k + m + 1 := ν.2
  have h2 : lam.1.cells.card = k := lam.2; omega
 T.toEquiv.symm ⟨m, by omega⟩
lemma x8 {k m : ℕ} (lam : PO k)
 (ν : PO (k + m + 1)) (hsub : lam.1 ≤ ν.1)
 (T : SkewSYT (ν.1.cells \ lam.1.cells)) :
 let c := (x7 lam ν hsub T).1
 (c.1 + 1, c.2) ∉ ν.1.cells ∧ (c.1, c.2 + 1) ∉ ν.1.cells := by
 have hsd : (ν.1.cells \ lam.1.cells).card = m + 1 := by
  rw [cD hsub]
  have h1 : ν.1.cells.card = k + m + 1 := ν.2
  have h2 : lam.1.cells.card = k := lam.2; omega
 intro c
 have hc_mem : c ∈ ν.1.cells \ lam.1.cells := (x7 lam ν hsub T).2
 have hTc : (T.toFun (x7 lam ν hsub T)).val = m := by
  change (T.toEquiv (T.toEquiv.symm ⟨m, by omega⟩)).val = m; simp
 constructor
 · intro h1
   have hnot_lam : (c.1 + 1, c.2) ∉ lam.1.cells := fun hl =>
    (sD hc_mem).2 (lam.1.up_left_mem (Nat.le_succ _) le_rfl hl)
   have hlt : (T.toFun (x7 lam ν hsub T)).val <
    (T.toFun ⟨(c.1 + 1, c.2), sI ⟨h1, hnot_lam⟩⟩).val :=
    T.col_strict (x7 lam ν hsub T)
     ⟨(c.1 + 1, c.2), sI ⟨h1, hnot_lam⟩⟩ rfl (lt_succ_self _)
   have hbd := (T.toFun ⟨(c.1 + 1, c.2), sI ⟨h1, hnot_lam⟩⟩).isLt
   omega
 · intro h1
   have hnot_lam : (c.1, c.2 + 1) ∉ lam.1.cells := fun hl =>
    (sD hc_mem).2 (lam.1.up_left_mem le_rfl (Nat.le_succ _) hl)
   have hlt : (T.toFun (x7 lam ν hsub T)).val <
    (T.toFun ⟨(c.1, c.2 + 1), sI ⟨h1, hnot_lam⟩⟩).val :=
    T.row_strict (x7 lam ν hsub T)
     ⟨(c.1, c.2 + 1), sI ⟨h1, hnot_lam⟩⟩ rfl (lt_succ_self _)
   have hbd := (T.toFun ⟨(c.1, c.2 + 1), sI ⟨h1, hnot_lam⟩⟩).isLt
   omega
def x9 (ν : YD) (c : ℕ × ℕ) (h1 : (c.1 + 1, c.2) ∉ ν.cells)
 (h2 : (c.1, c.2 + 1) ∉ ν.cells) : YD where
 cells := ν.cells.erase c
 isLowerSet := fun a b hab ha => by
  rw [mem_coe, mem_erase] at ha ⊢
  refine ⟨fun he => ?_, ν.isLowerSet hab ha.2⟩
  subst he
  have hlt_or : b.1 < a.1 ∨ b.2 < a.2 := by
   by_contra h; push Not at h
   exact ha.1 (Prod.ext (le_antisymm h.1 hab.1) (le_antisymm h.2 hab.2))
  rcases hlt_or with h1' | h2'
  · exact h1 (ν.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, hab.2⟩) ha.2)
  · exact h2 (ν.isLowerSet (Prod.mk_le_mk.mpr ⟨hab.1, by omega⟩) ha.2)
def y0 {k m : ℕ} (lam : PO k)
 (ν : PO (k + m + 1)) (hsub : lam.1 ≤ ν.1)
 (T : SkewSYT (ν.1.cells \ lam.1.cells)) :
 Σ μ : {μ : PO (k + m) //
  μ ∈ open Classical in univ.filter
   (fun μ : PO (k + m) => lam.1 ≤ μ.1 ∧ μ.1 ≤ ν.1)},
  SkewSYT (μ.1.1.cells \ lam.1.cells) := by
 classical
 have hsd : (ν.1.cells \ lam.1.cells).card = m + 1 := by
  rw [cD hsub]
  have h1 : ν.1.cells.card = k + m + 1 := ν.2
  have h2 : lam.1.cells.card = k := lam.2; omega
 let c := x7 lam ν hsub T
 let hrm := x8 lam ν hsub T
 let μ : YD := x9 ν.1 c.1 hrm.1 hrm.2
 have hμ_card : μ.card = k + m := by
  change (ν.1.cells.erase c.1).card = k + m; rw [card_erase_of_mem (sD c.2).1]
  have h1 : ν.1.cells.card = k + m + 1 := ν.2; omega
 have hlam_μ : lam.1 ≤ μ := fun p hp =>
  mem_erase.mpr ⟨fun he => (sD c.2).2 (he ▸ hp), hsub hp⟩
 have hμ_ν : μ ≤ ν.1 := fun _ hp => mem_of_mem_erase hp
 have hμ_sd : (μ.cells \ lam.1.cells).card = m := by
  rw [cD hlam_μ]
  have h1 : μ.cells.card = k + m := hμ_card
  have h2 : lam.1.cells.card = k := lam.2; omega
 have hsub_s : μ.cells \ lam.1.cells ⊆ ν.1.cells \ lam.1.cells :=
  sdiff_subset_sdiff hμ_ν (subset_refl _)
 have hcm : (T.toFun c).val = m := by
  change (T.toEquiv (T.toEquiv.symm ⟨m, by omega⟩)).val = m; simp
 refine ⟨⟨⟨μ, hμ_card⟩, fR ⟨mUn _, hlam_μ, hμ_ν⟩⟩,
  { toFun := fun x => ⟨(T.toFun ⟨x.1, hsub_s x.2⟩).val, by
     have hlt := (T.toFun ⟨x.1, hsub_s x.2⟩).isLt
     have hne : x.1 ≠ c.1 := (mem_erase.mp (sD x.2).1).1
     have hne_val : T.toFun ⟨x.1, hsub_s x.2⟩ ≠ T.toFun c := fun he =>
      hne (cA Subtype.val (T.bijective.1 he))
     have hvm : (T.toFun ⟨x.1, hsub_s x.2⟩).val ≠ m := fun he =>
      hne_val (Fin.ext (he.trans hcm.symm))
     have hlt_m : (T.toFun ⟨x.1, hsub_s x.2⟩).val < m + 1 := lEQ hlt hsd
     exact lEQ (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt_m) hvm) hμ_sd.symm⟩
    bijective := ⟨fun a b h => by
     have hval : (T.toFun ⟨a.1, hsub_s a.2⟩).val = (T.toFun ⟨b.1, hsub_s b.2⟩).val :=
      cA (fun u : Fin (μ.cells \ lam.1.cells).card => u.val) h
     have hab := T.bijective.1 (Fin.ext hval)
     exact sE (cA (fun u : (ν.1.cells \ lam.1.cells : Finset (ℕ × ℕ)) => u.1) hab),
     fun j => by
     have hjl : j.1 < m := lEQ j.isLt hμ_sd
     let x := T.toEquiv.symm ⟨j.1, lEQ (Nat.lt_succ_of_lt hjl) hsd.symm⟩
     have hne : x.1 ≠ c.1 := fun he => by
      have h1 : x = c := sE he
      have h2 : (T.toEquiv x).val = (T.toEquiv c).val := cA (fun u => (T.toEquiv u).val) h1
      have hx' : (T.toEquiv x).val = j.1 := by simp [x]
      have hc' : (T.toEquiv c).val = m := hcm
      omega
     refine ⟨⟨x.1, sI ⟨mem_erase.mpr
      ⟨hne, (sD x.2).1⟩, (sD x.2).2⟩⟩,
      Fin.ext (by change (T.toEquiv x).val = j.1; simp [x])⟩⟩
    row_strict := fun a b hr hc => T.row_strict ⟨a.1, hsub_s a.2⟩ ⟨b.1, hsub_s b.2⟩ hr hc
    col_strict := fun a b hc hr => T.col_strict ⟨a.1, hsub_s a.2⟩ ⟨b.1, hsub_s b.2⟩ hc hr }⟩
def y3 {k m : ℕ} (lam : PO k)
 (ν : PO (k + m + 1)) (hsub : lam.1 ≤ ν.1)
 (q : Σ μ : {μ : PO (k + m) //
  μ ∈ open Classical in univ.filter
   (fun μ : PO (k + m) => lam.1 ≤ μ.1 ∧ μ.1 ≤ ν.1)},
  SkewSYT (μ.1.1.cells \ lam.1.cells)) :
 SkewSYT (ν.1.cells \ lam.1.cells) := by
 classical
 have hsd : (ν.1.cells \ lam.1.cells).card = m + 1 := by
  rw [cD hsub]
  have h1 : ν.1.cells.card = k + m + 1 := ν.2
  have h2 : lam.1.cells.card = k := lam.2; omega
 let μ := q.1.1.1
 have hlam_μ : lam.1 ≤ μ := (fM q.1.2).2.1
 have hμ_ν : μ ≤ ν.1 := (fM q.1.2).2.2
 have hsd1 : (ν.1.cells \ μ.cells).card = 1 := by
  rw [cD hμ_ν]
  have h1 : ν.1.cells.card = k + m + 1 := ν.2
  have h2 : μ.cells.card = k + m := q.1.1.2; omega
 let c0 := Cc (card_eq_one.mp hsd1)
 have hc0_eq := Cs (card_eq_one.mp hsd1)
 have hc0_mem : c0 ∈ ν.1.cells \ μ.cells := hc0_eq ▸ mem_singleton_self c0
 have hμ_sd : (μ.cells \ lam.1.cells).card = m := by
  rw [cD hlam_μ]
  have h1 : μ.cells.card = k + m := q.1.1.2
  have h2 : lam.1.cells.card = k := lam.2; omega
 let T := q.2
 exact {
  toFun := fun x =>
   if hx : x.1 ∈ μ.cells then
    ⟨(T.toFun ⟨x.1, sI ⟨hx, (sD x.2).2⟩⟩).val, lEQ (Nat.lt_succ_of_lt (lEQ
      (T.toFun ⟨x.1, sI ⟨hx, (sD x.2).2⟩⟩).isLt hμ_sd))
      hsd.symm⟩
   else ⟨m, lEQ (lt_succ_self m) hsd.symm⟩
  bijective := ⟨fun a b h => by
   by_cases ha : a.1 ∈ μ.cells <;> by_cases hb : b.1 ∈ μ.cells
   · simp only [dif_pos ha, dif_pos hb, Fin.mk.injEq] at h
     have hab := T.bijective.1 (a₁ := ⟨a.1, sI ⟨ha, (sD a.2).2⟩⟩)
      (a₂ := ⟨b.1, sI ⟨hb, (sD b.2).2⟩⟩) (Fin.ext h)
     exact sE (cA (fun u : (μ.cells \ lam.1.cells : Finset (ℕ × ℕ)) => u.1) hab)
   · simp only [dif_pos ha, dif_neg hb, Fin.mk.injEq] at h
     have hlt := lEQ
      (T.toFun ⟨a.1, sI ⟨ha, (sD a.2).2⟩⟩).isLt hμ_sd
     omega
   · simp only [dif_neg ha, dif_pos hb, Fin.mk.injEq] at h
     have hlt := lEQ
      (T.toFun ⟨b.1, sI ⟨hb, (sD b.2).2⟩⟩).isLt hμ_sd
     omega
   · have ha' : a.1 = c0 := fMS.mp
      (hc0_eq ▸ sI ⟨(sD a.2).1, ha⟩)
     have hb' : b.1 = c0 := fMS.mp
      (hc0_eq ▸ sI ⟨(sD b.2).1, hb⟩)
     exact sE (ha'.trans hb'.symm),
   fun j => by
     by_cases hj : j.1 < m
     · obtain ⟨x, hx⟩ := T.bijective.2 ⟨j.1, lEQ hj hμ_sd.symm⟩
       refine ⟨⟨x.1, sI
        ⟨hμ_ν (sD x.2).1, (sD x.2).2⟩⟩, ?_⟩
       dsimp only; rw [dif_pos (sD x.2).1]
       rw [Fin.ext_iff]; dsimp only; exact cA (fun z => z.val) hx
     · have hjl : j.1 < m + 1 := lEQ j.isLt hsd
       have hje : j.1 = m := by omega
       have hc0_not : c0 ∉ lam.1.cells := fun hl =>
        (sD hc0_mem).2 (hlam_μ hl)
       refine ⟨⟨c0, sI ⟨(sD hc0_mem).1, hc0_not⟩⟩, ?_⟩
       simp only [dif_neg (sD hc0_mem).2]
       exact Fin.ext hje.symm⟩
  row_strict := fun a b hr hc => by
   by_cases ha : a.1 ∈ μ.cells <;> by_cases hb : b.1 ∈ μ.cells
   · simp only [dif_pos ha, dif_pos hb]; exact T.row_strict _ _ hr hc
   · simp only [dif_pos ha, dif_neg hb]
     have hlt := lEQ
      (T.toFun ⟨a.1, sI ⟨ha, (sD a.2).2⟩⟩).isLt hμ_sd
     exact Fin.mk_lt_mk.mpr hlt
   · exact absurd (μ.up_left_mem (le_of_eq hr) (le_of_lt hc) hb) ha
   · have ha' := fMS.mp
      (hc0_eq ▸ sI ⟨(sD a.2).1, ha⟩)
     have hb' := fMS.mp
      (hc0_eq ▸ sI ⟨(sD b.2).1, hb⟩)
     have := cA Prod.snd (ha'.trans hb'.symm); omega
  col_strict := fun a b hc hr => by
   by_cases ha : a.1 ∈ μ.cells <;> by_cases hb : b.1 ∈ μ.cells
   · simp only [dif_pos ha, dif_pos hb]; exact T.col_strict _ _ hc hr
   · simp only [dif_pos ha, dif_neg hb]
     have hlt := lEQ
      (T.toFun ⟨a.1, sI ⟨ha, (sD a.2).2⟩⟩).isLt hμ_sd
     exact Fin.mk_lt_mk.mpr hlt
   · exact absurd (μ.up_left_mem (le_of_lt hr) (le_of_eq hc) hb) ha
   · have ha' := fMS.mp
      (hc0_eq ▸ sI ⟨(sD a.2).1, ha⟩)
     have hb' := fMS.mp
      (hc0_eq ▸ sI ⟨(sD b.2).1, hb⟩)
     have := cA Prod.fst (ha'.trans hb'.symm); omega }
lemma y4 {k m : ℕ} (lam : PO k)
 (ν : PO (k + m + 1)) (hsub : lam.1 ≤ ν.1) :
 Fintype.card (SkewSYT (ν.1.cells \ lam.1.cells)) =
 open Classical in
 ∑ μ ∈ univ.filter (fun μ : PO (k + m) => lam.1 ≤ μ.1 ∧ μ.1 ≤ ν.1),
  Fintype.card (SkewSYT (μ.1.cells \ lam.1.cells)) := by
 classical
 have hsd_card : (ν.1.cells \ lam.1.cells).card = m + 1 := by
  rw [cD hsub]
  have h1 : ν.1.cells.card = k + m + 1 := ν.2
  have h2 : lam.1.cells.card = k := lam.2; omega
 let μSet := univ.filter (fun μ : PO (k + m) => lam.1 ≤ μ.1 ∧ μ.1 ≤ ν.1)
 have hinv_val : ∀ (q : Σ μ : {μ : PO (k + m) // μ ∈ μSet},
  SkewSYT (μ.1.1.cells \ lam.1.cells)) (x : (ν.1.cells \ lam.1.cells : Finset (ℕ × ℕ))),
  ((y3 lam ν hsub q).toFun x).val = if hx : x.1 ∈ q.1.1.1.cells then
    (q.2.toFun ⟨x.1, sI ⟨hx, (sD x.2).2⟩⟩).val
   else m := fun q x => by
  unfold y3; dsimp only; split_ifs <;> rfl
 have hto_mu : ∀ T, (y0 lam ν hsub T).1.1.1.cells =
  ν.1.cells.erase (x7 lam ν hsub T).1 := fun T => by
  unfold y0; rfl
 have hto_val : ∀ T x, ((y0 lam ν hsub T).2.toFun x).val = (T.toFun ⟨x.1, sdiff_subset_sdiff (fM
   (y0 lam ν hsub T).1.2).2.2 (subset_refl _) x.2⟩).val := fun _ _ => rfl
 let heq : SkewSYT (ν.1.cells \ lam.1.cells) ≃
  (Σ μ : {μ : PO (k + m) // μ ∈ μSet}, SkewSYT (μ.1.1.cells \ lam.1.cells)) :=
  { toFun := y0 lam ν hsub
    invFun := y3 lam ν hsub
    left_inv := fun T => SkewSYT.ext fun x => Fin.ext (by
     rw [hinv_val]
     have hmem : x.1 ∈ (y0 lam ν hsub T).1.1.1.cells ↔
      x.1 ∈ ν.1.cells.erase (x7 lam ν hsub T).1 := by rw [hto_mu]
     by_cases hx : x.1 = (x7 lam ν hsub T).1
     · have hn : x.1 ∉ (y0 lam ν hsub T).1.1.1.cells := fun hm =>
        (mem_erase.mp (hmem.mp hm)).1 hx
       rw [dif_neg hn, sE hx]
       change m = (T.toEquiv (T.toEquiv.symm ⟨m, by omega⟩)).val; simp
     · have hm : x.1 ∈ (y0 lam ν hsub T).1.1.1.cells := hmem.mpr (mem_erase.mpr ⟨hx, (sD x.2).1⟩)
       rw [dif_pos hm, hto_val])
    right_inv := fun q => by
     obtain ⟨⟨⟨μ, hμc⟩, hμm⟩, T⟩ := q
     have hlam_μ := (fM hμm).2.1
     have hμ_ν := (fM hμm).2.2
     have hsd1 : (ν.1.cells \ μ.cells).card = 1 := by
      rw [cD hμ_ν, show ν.1.cells.card = k + m + 1 from ν.2,
       show μ.cells.card = k + m from hμc]; omega
     have hμ_sd : (μ.cells \ lam.1.cells).card = m := by
      rw [cD hlam_μ, show μ.cells.card = k + m from hμc,
       show lam.1.cells.card = k from lam.2]; omega
     obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hsd1
     have hc0_mem : c0 ∈ ν.1.cells \ μ.cells := hc0_eq ▸ mem_singleton_self c0
     have hmax_c0 : (x7 lam ν hsub
      (y3 lam ν hsub ⟨⟨⟨μ, hμc⟩, hμm⟩, T⟩)).1 = c0 := by
      have hv := hinv_val ⟨⟨⟨μ, hμc⟩, hμm⟩, T⟩
       (x7 lam ν hsub (y3 lam ν hsub ⟨⟨⟨μ, hμc⟩, hμm⟩, T⟩))
      have hm0 : ((y3 lam ν hsub ⟨⟨⟨μ, hμc⟩, hμm⟩, T⟩).toFun
       (x7 lam ν hsub (y3 lam ν hsub ⟨⟨⟨μ, hμc⟩, hμm⟩, T⟩))).val = m := by
       change ((y3 lam ν hsub _).toEquiv
        ((y3 lam ν hsub _).toEquiv.symm ⟨m, by omega⟩)).val = m; simp
      rw [hm0] at hv
      by_contra hne
      have hxm : (x7 lam ν hsub
       (y3 lam ν hsub ⟨⟨⟨μ, hμc⟩, hμm⟩, T⟩)).1 ∈ μ.cells := by
       by_contra hn
       exact hne (fMS.mp (hc0_eq ▸ sI
        ⟨(sD (x7 lam ν hsub _).2).1, hn⟩))
      simp only [dif_pos hxm] at hv
      have := (T.toFun ⟨_, sI
       ⟨hxm, (sD (x7 lam ν hsub _).2).2⟩⟩).isLt
      omega
     have hμ_eq : ν.1.cells.erase c0 = μ.cells := by
      ext p; simp only [mem_erase]; constructor
      · rintro ⟨hne, hp⟩; by_contra hnot; exact hne (fMS.mp (hc0_eq ▸ sI ⟨hp, hnot⟩))
      · intro hp; exact ⟨fun he => (sD hc0_mem).2 (he ▸ hp), hμ_ν hp⟩
     have hsig : ∀ (μ1 μ2 : {μ' : PO (k + m) // μ' ∈ μSet})
      (T1 : SkewSYT (μ1.1.1.cells \ lam.1.cells))
      (T2 : SkewSYT (μ2.1.1.cells \ lam.1.cells)),
      μ1.1.1 = μ2.1.1 →
      (∀ p (h1 : p ∈ μ1.1.1.cells \ lam.1.cells) (h2 : p ∈ μ2.1.1.cells \ lam.1.cells),
       (T1.toFun ⟨p, h1⟩).val = (T2.toFun ⟨p, h2⟩).val) →
      (⟨μ1, T1⟩ : Σ μ' : {μ' // μ' ∈ μSet}, SkewSYT (μ'.1.1.cells \ lam.1.cells)) = ⟨μ2, T2⟩ := by
      rintro ⟨⟨μ1, h1⟩, hm1⟩ ⟨⟨μ2, h2⟩, hm2⟩ T1 T2 he hval
      dsimp only at he; subst he
      exact Sigma.ext rfl (heq_of_eq (SkewSYT.ext fun x =>
       Fin.ext (hval x.1 x.2 x.2)))
     refine hsig _ _ _ _ (by ext p; change p ∈ (y0 _ _ _ _).1.1.1.cells ↔ _; rw [hto_mu, hmax_c0,
      hμ_eq]) ?_
     intro p h1 h2
     simp only [hto_val, hinv_val, dif_pos (sD h2).1] }
 have hcard := card_congr heq
 rw [Fintype.card_sigma] at hcard
 exact hcard.trans (sum_subtype μSet (fun _ => Iff.rfl)
  (fun μ : PO (k + m) =>
   Fintype.card (SkewSYT (μ.1.cells \ lam.1.cells)))).symm
lemma y5 (K : Type*) [Field K] [CharZero K] {d : ℕ}
 (ν : PO (d + 1)) :
 letI : Module (SA K d) (lId (eStd K (d + 1) ν)) := compHom _ (stI K d).toRingHom
 ∃ (φ : ∀ μ : {μ : PO d // μ.1 ≤ ν.1}, lId (eStd K d μ.1) →ₗ[SA K d]
  lId (eStd K (d + 1) ν)),
  (∀ μ, Function.Injective (φ μ)) ∧
  (∀ x : lId (eStd K (d + 1) ν), x ∈ ⨆ μ, range (φ μ)) ∧
  iSupIndep (fun μ => range (φ μ)) := by
 classical
 letI : Module (SA K d) (lId (eStd K (d + 1) ν)) := compHom _ (stI K d).toRingHom
 haveI : IsScalarTower K (SA K d) (lId (eStd K (d + 1) ν)) := ⟨fun c r x => sE (by
   change stI K d (c • r) * x.1 = c • (stI K d r * x.1)
   rw [mX, sMA])⟩
 let ι := {μ : PO d // μ.1 ≤ ν.1}
 have hcov : ∀ μ : ι, P5.Covers μ.1.1 ν.1 := fun μ => ⟨μ.2, by rw [ν.2, μ.1.2]⟩
 choose φ hφ using fun μ : ι => w7 K (hcov μ)
 have hinj : ∀ μ : ι, Function.Injective (φ μ) := fun μ => by
  have := w3 K d μ.1
  rw [iIm]
  have hk := (eq_bot_or_eq_top (ker (φ μ))).resolve_right fun ht =>
   hφ μ (lmE fun x => mem_ker.mp (ht ▸ mem_top))
  intro x hx; exact (mem_bot _).mp (hk ▸ mem_ker.mpr hx)
 let U : ι → Submodule (SA K d) (lId (eStd K (d + 1) ν)) := fun μ => range (φ μ)
 haveI : ∀ μ : ι, IsSimpleModule (SA K d) (lId (eStd K d μ.1)) := fun μ => w3 K d μ.1
 have hind := w8 (K := K) (fun μ : ι => eStd K d μ.1)
  (fun μ1 μ2 hne f => w4 K d (fun h => hne (sE h)) f) U
  (fun μ => ⟨ofInjective (φ μ) (hinj μ)⟩)
 have hindK : iSupIndep (fun μ : ι => (U μ).restrictScalars K) := by
  rw [iSupIndep_def] at hind ⊢; intro μ
  have h := hind μ; rw [disjoint_iff] at h ⊢
  ext x; simp only [Submodule.mem_inf, mem_bot]
  constructor
  · intro hx
    have hx2 : x ∈ (⨆ (j) (_ : j ≠ μ), U j).restrictScalars K := by
     have := (v7 (fun j : {j : ι // j ≠ μ} => U j.1) x).mpr
      (by simpa [iSup_subtype] using hx.2)
     simpa [iSup_subtype] using this
    have hm : x ∈ U μ ⊓ ⨆ (j) (_ : j ≠ μ), U j := ⟨hx.1, hx2⟩
    rw [h] at hm; exact (mem_bot _).mp hm
  · rintro rfl; exact ⟨zMm _, zMm _⟩
 have hwd_d := (x4 K d).1
 have hwd_d1 := (x4 K (d + 1)).1 ν
 have hfin_eq : Module.finrank K (↥(⨆ μ : ι, (U μ).restrictScalars K :
  Submodule K (lId (eStd K (d + 1) ν)))) =
  Module.finrank K ((lId (eStd K (d + 1) ν)).restrictScalars K) := by
  rw [finrank_iSup_eq_sum' _ hindK, hwd_d1, m6 ν.1 ν.2]
  exact (sum_nbij (fun μ : ι => μ.1)
   (fun μ _ => fR ⟨mUn _, μ.2⟩)
   (fun a _ b _ h => sE h)
   (fun i hi => ⟨⟨i, (fM hi).2⟩, mUn _, rfl⟩)
   (fun μ _ =>
    ((ofInjective (φ μ) (hinj μ)).restrictScalars K).finrank_eq.symm.trans
     (hwd_d μ.1)))
 have htopK : (⨆ μ : ι, (U μ).restrictScalars K) = ⊤ := eq_top_of_finrank_eq hfin_eq
 refine ⟨φ, hinj, fun x => ?_, hind⟩
 exact (v7 (K := K) (A := SA K d) U x).mpr (htopK ▸ mem_top)
lemma y6 {R ι V : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
 [AddCommGroup V] [Module R V] {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
 (ψ : ∀ τ : ι, U τ →ₗ[R] V)
 (hψ_inj : ∀ τ, Function.Injective (ψ τ))
 (hsp : ∀ x, x ∈ ⨆ τ, range (ψ τ))
 (hind : iSupIndep fun τ => range (ψ τ)) :
 ∃ de : (∀ τ : ι, U τ) ≃ₗ[R] V, ∀ v, de v = ∑ τ, ψ τ (v τ) := by
 refine ⟨ofBijective
  { toFun := fun v => ∑ τ : ι, ψ τ (v τ)
    map_add' := fun u v => by simp only [Pi.add_apply, mA, sAD]
    map_smul' := fun r v => by
     change ∑ τ : ι, ψ τ (r • v τ) = r • ∑ τ : ι, ψ τ (v τ)
     simp only [mX, smul_sum] }
  ⟨fun u v h => by
    have hz : ∑ τ : ι, ψ τ (u τ - v τ) = 0 := by
     simp only [map_sub, sum_sub_distrib]; exact sEZ.mpr h
    funext τ; apply hψ_inj τ; apply sEZ.mp
    have hmem : ψ τ (u τ - v τ) ∈ range (ψ τ) ⊓
     ⨆ (j : ι) (_ : j ≠ τ), range (ψ j) := by
     refine ⟨⟨u τ - v τ, rfl⟩, ?_⟩
     have heq : ψ τ (u τ - v τ) = -(∑ j ∈ univ.erase τ, ψ j (u j - v j)) := by
      have hsum := add_sum_erase univ (fun j => ψ j (u j - v j))
       (mUn τ)
      exact eq_neg_of_add_eq_zero_left (hsum.trans hz)
     rw [heq]; refine neg_mem _ (sum_mem _ fun j hj => ?_)
     exact mem_iSup_of_mem j
      (mem_iSup_of_mem (mem_erase.mp hj).1 ⟨u j - v j, rfl⟩)
    have hbot : range (ψ τ) ⊓ ⨆ (j : ι) (_ : j ≠ τ), range (ψ j) = ⊥ :=
     disjoint_iff.mp (iSupIndep_def.mp hind τ)
    have h0 : ψ τ (u τ - v τ) = 0 := (mem_bot _).mp (hbot ▸ hmem)
    rw [map_sub] at h0; exact h0,
    fun x => iSup_induction' (fun τ : ι => range (ψ τ))
     (motive := fun y _ => ∃ v : ∀ τ : ι, U τ, ∑ τ : ι, ψ τ (v τ) = y)
     (fun τ y hy => by
      obtain ⟨w, rfl⟩ := hy
      exact ⟨fun j => if h : j = τ then h ▸ w else 0, by
       rw [sSu τ]
       · simp
       · intro j _ hj; simp [hj]
       · intro h; exact absurd (mUn _) h⟩)
     ⟨0, by simp⟩
     (fun _ _ _ _ ⟨v1, h1⟩ ⟨v2, h2⟩ => ⟨v1 + v2, by
      simp only [Pi.add_apply, mA, sAD, h1, h2]⟩) (hsp x)⟩, fun _ => rfl⟩
lemma y7 {K : Type*} [Field K] [CharZero K]
 (k : ℕ) (lam ρ : PO k) (hne : lam ≠ ρ)
 (m0 : Module (SA K k) ↥(lId (eStd K k ρ)))
 (hm0 : m0 = (lId (eStd K k ρ)).module)
 (f : @LinearMap (SA K k) (SA K k) _ _ (RingHom.id _)
  ↥(lId (eStd K k lam)) ↥(lId (eStd K k ρ))
  _ _ (lId (eStd K k lam)).module m0) :
 f = 0 := by
 subst hm0; exact w4 K k hne f
lemma y8 (K : Type*) [Field K] [CharZero K]
 (k : ℕ) (lam : PO k) :
 ∀ (m' : ℕ) (ρ : PO (k + m')), ¬ (lam.1 ≤ ρ.1) →
  letI : Module (SA K k) (lId (eStd K (k + m') ρ)) := compHom _ (sIA K (lR k m')).toRingHom
  ∀ f : lId (eStd K k lam) →ₗ[SA K k]
   lId (eStd K (k + m') ρ), f = 0 := by
 intro m'
 induction m' with
 | zero =>
  intro ρ hn f
  have hid : ∀ r : SA K k, sIA K (lR k 0) r = r := fun r => by
   induction r using induction_linear with
   | zero => simp
   | add a b ha hb => simp [mA, ha, hb]
   | single σ c =>
    change mapDomain (x5 (lR k 0)) (single σ c) = single σ c
    rw [mDS]; congr 1; apply eqE; intro i; exact s8 (castLEEmb le_rfl) σ i
  let m0 : Module (SA K k) ↥(lId (eStd K k ρ)) := compHom _ (sIA K (lR k 0)).toRingHom
  have hm0 : m0 = (lId (eStd K k ρ)).module := Module.ext (funext fun r => funext fun x => sE (by
    change sIA K (lR k 0) r * x.1 = r * x.1
    rw [hid r]))
  have hne : lam ≠ ρ := fun he => hn (he ▸ le_rfl)
  exact y7 k lam ρ hne m0 hm0 f
 | succ m' ihm =>
  intro ρ hn f
  letI : Module (SA K (k + m')) (lId (eStd K (k + m' + 1) ρ)) :=
   compHom _ (stI K (k + m')).toRingHom
  obtain ⟨ψ, hψ_inj, hsp, hind⟩ := y5 K ρ
  haveI : IsScalarTower K (SA K (k + m'))
   (lId (eStd K (k + m' + 1) ρ)) :=
   ⟨fun c r x => sE (by
    change stI K (k + m') (c • r) * x.1 = c • (stI K (k + m') r * x.1)
    rw [mX, sMA])⟩
  let ι' := {τ : PO (k + m') // τ.1 ≤ ρ.1}
  haveI : DecidablePred (fun τ : PO (k + m') => τ.1 ≤ ρ.1) := Classical.decPred _
  haveI : DecidableEq ι' := Classical.decEq _
  have hde : ∃ de : (∀ τ : ι', lId (eStd K (k + m') τ.1)) ≃ₗ[SA K (k + m')]
   lId (eStd K (k + m' + 1) ρ), ∀ v, de v = ∑ τ, ψ τ (v τ) :=
   y6 ψ hψ_inj hsp hind
  obtain ⟨de, _⟩ := hde
  have hc' : ∀ r : SA K k, stI K (k + m') (sIA K (lR k m') r) =
   sIA K (lR k (m' + 1)) r := fun r => by
   induction r using induction_linear with
   | zero => simp
   | add a b ha hb => simp [mA, ha, hb]
   | single σ c =>
    simp only [stI, sIA, mapDomainAlgHom_apply, mDS]
    congr 1; apply eqE; intro i
    by_cases hi : i.1 < k
    · let a : Fin k := ⟨i.1, hi⟩
      have h1 : i = (castLE (lR k m') a).castSucc := rfl
      rw [h1, show w5 (k + m') (x5 (lR k m') σ)
       (castLE (lR k m') a).castSucc =
       (x5 (lR k m') σ (castLE (lR k m') a)).castSucc
       from s8 Fin.castSuccEmb _ _,
       show x5 (lR k m') σ (castLE (lR k m') a) = castLE (lR k m') (σ a)
       from s8 (castLEEmb _) _ _]
      exact (s8 (castLEEmb (lR k (m' + 1))) σ a).symm
    · have h1 : x5 (lR k (m' + 1)) σ i = i := s9 _ _ _ (by
        rintro ⟨a, ha⟩; have := cA Fin.val ha; simp at this; omega)
      rw [h1]
      by_cases hi2 : i.1 < k + m'
      · let b : Fin (k + m') := ⟨i.1, hi2⟩
        have h2 : i = b.castSucc := rfl
        rw [h2, show w5 (k + m') _ b.castSucc = (x5 (lR k m') σ b).castSucc
         from s8 Fin.castSuccEmb _ _]
        congr 1; exact s9 _ _ _ (by
         rintro ⟨a, ha⟩
         have hv : a.1 = i.1 := by simpa [b] using cA Fin.val ha
         exact hi (hv ▸ a.2))
      · exact s9 _ _ _ (by
         rintro ⟨b, hb⟩
         have hv : b.1 = i.1 := by simpa using cA Fin.val hb
         exact hi2 (hv ▸ b.2))
  refine DFunLike.ext f 0 fun x => de.symm.injective ((funext fun τ => ?_).trans (mZ de.symm).symm)
  letI : Module (SA K k) (lId (eStd K (k + m') τ.1)) := compHom _ (sIA K (lR k m')).toRingHom
  let fτ : lId (eStd K k lam) →ₗ[SA K k]
   lId (eStd K (k + m') τ.1) :=
   { toFun := fun y => de.symm (f y) τ
     map_add' := fun a b => by rw [mA, mA]; rfl
     map_smul' := fun r y => by
      have hde : ∀ v, de (sIA K (lR k m') r • v) = sIA K (lR k (m' + 1)) r • de v := fun v => by
       rw [← hc' r]; exact de.map_smul _ v
      have hds : de.symm (sIA K (lR k (m' + 1)) r • f y) = sIA K (lR k m') r • de.symm (f y) := by
       apply de.injective; rw [de.apply_symm_apply, hde, de.apply_symm_apply]
      change (de.symm (f (r • y))) τ = _
      letI : Module (SA K k) (lId (eStd K (k + (m' + 1)) ρ)) :=
       compHom _ (sIA K (lR k (m' + 1))).toRingHom
      exact (cG (cA de.symm (f.map_smul r y)) τ).trans (cG hds τ) }
  have hf0 : fτ = 0 := ihm τ.1 (fun hl => hn (le_trans hl τ.2)) fτ
  exact cA (fun g => g x) hf0
lemma y9 {R K V W : Type*} [Semiring R] [Field K]
 [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
 (mV : Module R V) (scV : @SMulCommClass R K V mV.toSMul _)
 (m1 m2 : Module R W)
 (sc1 : @SMulCommClass R K W m1.toSMul _) (sc2 : @SMulCommClass R K W m2.toSMul _)
 (hm : m1 = m2) :
 (letI := mV; letI := scV; letI := m1; letI := sc1; Module.finrank K (V →ₗ[R] W)) =
 (letI := mV; letI := scV; letI := m2; letI := sc2; Module.finrank K (V →ₗ[R] W)) := by
 subst hm
 have hsc : sc1 = sc2 := Subsingleton.elim _ _
 subst hsc; rfl
theorem z3 (K : Type*) [Field K] [CharZero K]
 (k m : ℕ) (lam : PO k) (ν : PO (k + m))
 (hsub : lam.1 ≤ ν.1) :
 letI : Module (SA K k) (lId (eStd K (k + m) ν)) := compHom _ (sIA K (lR k m)).toRingHom
 haveI : IsScalarTower K (SA K k) (lId (eStd K (k + m) ν)) := ⟨fun c r x => sE (by
   change sIA K _ (c • r) * x.1 = c • (sIA K _ r * x.1)
   rw [mX, sMA])⟩
 Module.finrank K (lId (eStd K k lam) →ₗ[SA K k]
  lId (eStd K (k + m) ν)) =
 Fintype.card (SkewSYT (ν.1.cells \ lam.1.cells)) := by
 classical
 induction m with
 | zero =>
  have hlam_eq : lam.1 = ν.1 := by
   have hcard : lam.1.cells.card = ν.1.cells.card := lam.2.trans ν.2.symm
   ext c; have := eq_of_subset_of_card_le hsub (by omega)
   change c ∈ lam.1.cells ↔ c ∈ ν.1.cells; rw [this]
  have hsd0 : ν.1.cells \ lam.1.cells = ∅ := by rw [hlam_eq, Finset.sdiff_self]
  have hcard1 : Fintype.card (SkewSYT (ν.1.cells \ lam.1.cells)) = 1 := by
   rw [hsd0]
   refine Fintype.card_eq_one_iff.mpr
    ⟨⟨fun x => absurd x.2 (notMem_empty _),
     ⟨fun a => absurd a.2 (notMem_empty _), fun j => j.elim0⟩,
     fun a => absurd a.2 (notMem_empty _),
     fun a => absurd a.2 (notMem_empty _)⟩,
     fun T => SkewSYT.ext fun x => absurd x.2 (notMem_empty _)⟩
  rw [hcard1]
  have heq_p : lam = ν := sE hlam_eq
  subst heq_p
  have h1 : ∀ f : lId (eStd K k lam) →ₗ[SA K k]
   lId (eStd K k lam), ∃ c : K, ∀ x, f x = c • x :=
   P9.p5 _ (eId k lam) (eSp k lam)
  haveI : SMulCommClass (SA K k) K (lId (eStd K k lam)) := ⟨fun a c x => sE (by
    change a * (c • x.1) = c • (a * x.1); rw [mSC])⟩
  have hdim1 : Module.finrank K (lId (eStd K k lam) →ₗ[SA K k]
   lId (eStd K k lam)) = 1 := by
   let eK : K ≃ₗ[K] (lId (eStd K k lam) →ₗ[SA K k]
    lId (eStd K k lam)) :=
    ofBijective (LinearMap.toSpanSingleton K _ LinearMap.id)
     ⟨fun c1 c2 hc => by
      have h0 := cA (fun g => (g ⟨eStd K k lam, subset_span (sMS _)⟩).1) hc
      have hsub0 : (c1 - c2) • eStd K k lam = 0 := by rw [sub_smul, sEZ]; exact h0
      exact sEZ.mp ((smul_eq_zero.mp hsub0).resolve_right (eNz k lam)),
      fun f => let ⟨c, hc⟩ := h1 f; ⟨c, lmE fun x => (hc x).symm⟩⟩
   rw [← eK.finrank_eq, Module.finrank_self]
  have hid : sIA K (lR k 0) = AlgHom.id K (SA K k) := by
   apply AlgHom.ext; intro x; induction x using induction_linear with
   | zero => simp
   | add a b ha hb => simp [mA, ha, hb]
   | single σ c =>
    change mapDomain (x5 (lR k 0)) (single σ c) = single σ c; rw [mDS]
    congr 1; apply eqE; intro i; exact s8 (castLEEmb le_rfl) σ i
  let m0 : Module (SA K k) ↥(lId (eStd K k lam)) := compHom _ (sIA K (lR k 0)).toRingHom
  have hm0 : m0 = (lId (eStd K k lam)).module := Module.ext (funext fun r => funext fun x => sE (by
    change sIA K (lR k 0) r * x.1 = r * x.1
    rw [hid]; rfl))
  have sc0 : @SMulCommClass (SA K k) K ↥(lId (eStd K k lam)) m0.toSMul _ :=
   @SMulCommClass.mk (SA K k) K ↥(lId (eStd K k lam))
    m0.toSMul _ (fun a c x => sE (mSC c
     (sIA K (lR k 0) a) x.1))
  exact (y9 (V := lId (eStd K k lam))
   (W := lId (eStd K k lam))
   (lId (eStd K k lam)).module inferInstance
   m0 (lId (eStd K k lam)).module sc0 inferInstance hm0).trans hdim1
 | succ m ih =>
  rw [y4 lam ν hsub]
  letI : Module (SA K (k + m)) (lId (eStd K (k + m + 1) ν)) := compHom _ (stI K (k + m)).toRingHom
  obtain ⟨φ, hinj, hspan, hind⟩ := y5 K ν
  let ι := {μ : PO (k + m) // μ.1 ≤ ν.1}
  haveI : IsScalarTower K (SA K (k + m)) (lId (eStd K (k + m + 1) ν)) := ⟨fun c r x => sE (by
    change stI K (k + m) (c • r) * x.1 = c • (stI K (k + m) r * x.1)
    rw [mX, sMA])⟩
  let dirEquiv : (∀ μ : ι, lId (eStd K (k + m) μ.1)) ≃ₗ[SA K (k + m)]
   lId (eStd K (k + m + 1) ν) :=
   ofBijective
    { toFun := fun v => ∑ μ : ι, φ μ (v μ)
      map_add' := fun u v => by simp only [Pi.add_apply, mA, sAD]
      map_smul' := fun r v => by
       change ∑ μ : ι, φ μ (r • v μ) = r • ∑ μ : ι, φ μ (v μ)
       simp only [mX, smul_sum] }
    ⟨fun u v h => by
      have hz : ∑ μ : ι, φ μ (u μ - v μ) = 0 := by
       simp only [map_sub, sum_sub_distrib]; exact sEZ.mpr h
      funext μ; apply hinj μ; apply sEZ.mp
      have hmem : φ μ (u μ - v μ) ∈ range (φ μ) ⊓
       ⨆ (j : ι) (_ : j ≠ μ), range (φ j) := by
       refine ⟨⟨u μ - v μ, rfl⟩, ?_⟩
       have heq : φ μ (u μ - v μ) = -(∑ j ∈ univ.erase μ, φ j (u j - v j)) := by
        have hadd := add_sum_erase univ (fun j => φ j (u j - v j)) (mUn μ)
        exact eq_neg_of_add_eq_zero_left (hadd.trans hz)
       rw [heq]; refine neg_mem _ (sum_mem _ fun j hj => ?_)
       exact mem_iSup_of_mem j
        (mem_iSup_of_mem (mem_erase.mp hj).1 ⟨u j - v j, rfl⟩)
      have hbot : range (φ μ) ⊓ ⨆ (j : ι) (_ : j ≠ μ), range (φ j) = ⊥ :=
       disjoint_iff.mp (iSupIndep_def.mp hind μ)
      have h0 : φ μ (u μ - v μ) = 0 := (mem_bot _).mp (hbot ▸ hmem)
      rw [map_sub] at h0; exact h0,
      fun x => by
       have hx := hspan x
       refine iSup_induction' (fun μ : ι => range (φ μ))
        (motive := fun y _ => ∃ w : ∀ μ : ι, lId (eStd K (k + m) μ.1), ∑ μ : ι, φ μ (w μ) = y)
        (fun μ y hy => by
         obtain ⟨w, rfl⟩ := hy
         exact ⟨fun j => if h : j = μ then h ▸ w else 0, by
          rw [sSu μ]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (mUn _) h⟩)
        ⟨0, by simp⟩
        (fun _ _ _ _ ⟨v1, h1⟩ ⟨v2, h2⟩ => ⟨v1 + v2, by
         simp only [Pi.add_apply, mA, sAD, h1, h2]⟩) hx⟩
  have hcomp : ∀ r : SA K k, stI K (k + m) (sIA K (lR k m) r) =
   sIA K (lR k (m + 1)) r := fun r => by
   induction r using induction_linear with
   | zero => simp
   | add a b ha hb => simp [mA, ha, hb]
   | single σ c =>
    change mapDomain (w5 (k + m))
     (mapDomain (x5 (lR k m)) (single σ c)) =
     mapDomain (x5 (lR k (m + 1))) (single σ c)
    simp only [mDS]
    congr 1; apply eqE; intro i
    by_cases hi : i.1 < k
    · let a : Fin k := ⟨i.1, hi⟩
      have h1 : i = (castLE (lR k m) a).castSucc := rfl
      rw [h1]
      rw [show w5 (k + m) (x5 (lR k m) σ)
       (castLE (lR k m) a).castSucc =
       (x5 (lR k m) σ (castLE (lR k m) a)).castSucc
       from s8 Fin.castSuccEmb _ _]
      rw [show x5 (lR k m) σ (castLE (lR k m) a) = castLE (lR k m) (σ a)
       from s8 (castLEEmb _) _ _]
      exact (s8 (castLEEmb (lR k (m + 1))) σ a).symm
    · have h1 : x5 (lR k (m + 1)) σ i = i := s9 _ _ _ (by
        rintro ⟨a, ha⟩; have hv : a.val = i.val := cA Fin.val ha; exact absurd (hv ▸ a.isLt) (by
         omega))
      rw [h1]
      by_cases hi2 : i.1 < k + m
      · let b : Fin (k + m) := ⟨i.1, hi2⟩
        have h2 : i = b.castSucc := rfl
        rw [h2, show w5 (k + m) _ b.castSucc = (x5 (lR k m) σ b).castSucc
         from s8 Fin.castSuccEmb _ _]
        congr 1; exact s9 _ _ _ (by
         rintro ⟨a, ha⟩; have hv : a.val = b.val := cA Fin.val ha; exact absurd (hv ▸ a.isLt) (by
          omega))
      · exact s9 _ _ _ (by
         rintro ⟨b, hb⟩; have hv : b.val = i.val := cA Fin.val hb; exact absurd (hv ▸ b.isLt) (by
          omega))
  letI : Module (SA K k) (lId (eStd K (k + m + 1) ν)) := compHom _ (sIA K (lR k (m + 1))).toRingHom
  letI : ∀ μ : ι, Module (SA K k) (lId (eStd K (k + m) μ.1)) :=
   fun μ => compHom _ (sIA K (lR k m)).toRingHom
  let dirEquivK : (∀ μ : ι, lId (eStd K (k + m) μ.1)) ≃ₗ[SA K k]
   lId (eStd K (k + m + 1) ν) :=
   { toFun := dirEquiv
     invFun := dirEquiv.symm
     left_inv := dirEquiv.left_inv
     right_inv := dirEquiv.right_inv
     map_add' := dirEquiv.map_add
     map_smul' := fun r v => by
      have := dirEquiv.map_smul (sIA K (lR k m) r) v
      change dirEquiv (fun μ => sIA K (lR k m) r • v μ) = sIA K (lR k (m + 1)) r • dirEquiv v
      rw [← hcomp r]; exact this }
  haveI : SMulCommClass (SA K k) K (lId (eStd K (k + m + 1) ν)) := ⟨fun a c x => sE (by
    change sIA K (lR k (m + 1)) a * (c • x.1) = c • (sIA K (lR k (m + 1)) a * x.1); rw [mSC])⟩
  haveI : IsScalarTower K (SA K k) (lId (eStd K (k + m + 1) ν)) := ⟨fun c a x => sE (by
    change sIA K (lR k (m + 1)) (c • a) * x.1 = c • (sIA K (lR k (m + 1)) a * x.1)
    rw [mX, sMA])⟩
  letI : ∀ μ : PO (k + m), Module (SA K k) (lId (eStd K (k + m) μ)) :=
   fun μ => compHom _ (sIA K (lR k m)).toRingHom
  haveI : ∀ μ : PO (k + m), SMulCommClass (SA K k) K (lId (eStd K (k + m) μ)) :=
   fun μ => ⟨fun a c x => sE (by
    change sIA K (lR k m) a * (c • x.1) = c • (sIA K (lR k m) a * x.1); rw [mSC])⟩
  haveI : IsScalarTower K (SA K k)
   (∀ μ : ι, lId (eStd K (k + m) μ.1)) :=
   ⟨fun c a v => funext fun μ => sE (by
    change sIA K (lR k m) (c • a) * (v μ).1 = c • (sIA K (lR k m) a * (v μ).1)
    rw [mX, sMA])⟩
  let homEquiv : (lId (eStd K k lam) →ₗ[SA K k]
   lId (eStd K (k + m + 1) ν)) ≃ₗ[K]
   (∀ μ : ι, lId (eStd K k lam) →ₗ[SA K k]
    lId (eStd K (k + m) μ.1)) :=
   { toFun := fun f μ =>
      { toFun := fun x => dirEquivK.symm (f x) μ
        map_add' := fun x y => by rw [mA, mA]; rfl
        map_smul' := fun r x => by rw [mX, mX]; rfl }
     invFun := fun g =>
      { toFun := fun x => dirEquivK (fun μ => g μ x)
        map_add' := fun x y => by
         simp_rw [mA]; exact dirEquivK.map_add (fun μ => g μ x) (fun μ => g μ y)
        map_smul' := fun r x => by simp_rw [mX]; exact dirEquivK.map_smul r (fun μ => g μ x) }
     left_inv := fun f => lmE fun x => by
      change dirEquivK (dirEquivK.symm (f x)) = f x; exact dirEquivK.apply_symm_apply _
     right_inv := fun g => funext fun μ => lmE fun x => by
      change (dirEquivK.symm (dirEquivK (fun j => g j x))) μ = g μ x
      rw [dirEquivK.symm_apply_apply]
     map_add' := fun f1 f2 => funext fun μ => lmE fun x => by
      change (dirEquivK.symm (f1 x + f2 x)) μ =
       (dirEquivK.symm (f1 x)) μ + (dirEquivK.symm (f2 x)) μ
      rw [mA]; rfl
     map_smul' := fun c f => funext fun μ => lmE fun x => by
      change (dirEquivK.symm (c • f x)) μ = c • (dirEquivK.symm (f x)) μ
      have hc : dirEquivK.symm (c • f x) = c • dirEquivK.symm (f x) := by
       rw [← aMS (SA K k) c (f x), dirEquivK.symm.map_smul, aMS]
      rw [hc]; rfl }
  have hfe := homEquiv.finrank_eq; rw [Module.finrank_pi_fintype] at hfe
  refine hfe.trans ?_
  have hsub_eq : ∑ i : ι, Module.finrank K (lId (eStd K k lam) →ₗ[SA K k]
   lId (eStd K (k + m) i.1)) =
   ∑ μ ∈ univ.filter (fun μ : PO (k + m) => μ.1 ≤ ν.1),
    Module.finrank K (lId (eStd K k lam) →ₗ[SA K k]
     lId (eStd K (k + m) μ)) :=
   sum_bij (fun i _ => i.1) (fun i _ => by simp [i.2])
    (fun _ _ _ _ h => sE h)
    (fun μ hμ => ⟨⟨μ, (fM hμ).2⟩, mUn _, rfl⟩)
    (fun _ _ => rfl)
  rw [hsub_eq, ← sum_subset (s₁ := univ.filter (fun μ : PO (k + m) =>
   lam.1 ≤ μ.1 ∧ μ.1 ≤ ν.1)) (fun μ hμ => by
    simp only [mem_filter, mUn, true_and] at hμ ⊢; exact hμ.2)]
  · exact sc fun μ hμ => ih μ (fM hμ).2.1
  · intro μ hμ hnot
    have h0 := y8 K k lam m μ
     (fun hl => hnot (fR ⟨mUn _, hl, (fM hμ).2⟩))
    haveI : Subsingleton (lId (eStd K k lam) →ₗ[SA K k]
     lId (eStd K (k + m) μ)) :=
     ⟨fun a b => (h0 a).trans (h0 b).symm⟩
    exact Module.finrank_zero_of_subsingleton
lemma z4 {K : Type*} [CommRing K] {ν lam : YD} (hsub : lam ≤ ν)
 (w : PA K lam.cells) :
 pS K (eRA K hsub w) = eRA K hsub (pS K w) := by
 induction w using induction_linear with
 | zero => simp
 | add a b ha hb => simp [mA, ha, hb]
 | single τ c =>
  rw [eRA, mapDomainAlgHom_apply, mapDomainAlgHom_apply, mDS, a4, a4, mDS, map_inv]
lemma z5 {K : Type*} [Field K] [CharZero K] {k m : ℕ}
 (lamP : PO k) (νP : PO (k + m))
 (hsub : lamP.1 ≤ νP.1)
 (ρ : EP (Fin (k + m)))
 (hconj : stH K (k + m) νP (eRA K hsub (bE K lamP.1.cells * aE K lamP.1.cells)) =
  single ρ (1 : K) * sIA K (lR k m) (v8 K k lamP) * single ρ⁻¹ (1 : K))
 (cL cN : K)
 (hbaL : sIA K (lR k m) (v8 K k lamP) = cL • sIA K (lR k m) (eStd K k lamP))
 (hbaN : stH K (k + m) νP (bE K νP.1.cells * aE K νP.1.cells) = cN • eStd K (k + m) νP)
 {x : PA K νP.1.cells}
 (hx : ∃ r : PA K νP.1.cells, x = (aE K νP.1.cells * bE K νP.1.cells) * r *
  eRA K hsub (aE K lamP.1.cells * bE K lamP.1.cells)) :
 ∃ s : SA K (k + m), single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K x) =
  sIA K (lR k m) (eStd K k lamP) * s * eStd K (k + m) νP := by
 obtain ⟨r, hr⟩ := hx
 have hst : pS K x = eRA K hsub (bE K lamP.1.cells * aE K lamP.1.cells) *
   pS K r * (bE K νP.1.cells * aE K νP.1.cells) := by
  rw [hr, a6, a6]
  have haL : pS K (eRA K hsub (aE K lamP.1.cells * bE K lamP.1.cells)) =
   eRA K hsub (bE K lamP.1.cells * aE K lamP.1.cells) := by
   rw [z4 hsub, a6, q7, q8, a8, a9]
  have haN : pS K (aE K νP.1.cells * bE K νP.1.cells) = bE K νP.1.cells * aE K νP.1.cells := by
   rw [a6, q7, q8, a8, a9]
  rw [haL, haN, mU]
 refine ⟨(cL * cN) • (single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K r)), ?_⟩
 rw [hst, mM, mM, hconj, hbaL, hbaN]
 have hs : single ρ⁻¹ (1 : K) * single ρ (1 : K) = (1 : SA K (k + m)) := by
  rw [sMs, inv_mul_cancel, oM]; rfl
 calc single ρ⁻¹ (1 : K) *
   ((single ρ (1 : K) * (cL • sIA K (lR k m) (eStd K k lamP)) * single ρ⁻¹ (1 : K)) *
    stH K (k + m) νP (pS K r) *
    (cN • eStd K (k + m) νP))
   = (cL * cN) • ((single ρ⁻¹ (1 : K) * single ρ (1 : K)) * sIA K (lR k m) (eStd K k lamP) *
    (single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K r)) *
    eStd K (k + m) νP) := by simp only [sMA, mSC, sSS, mU]; rw [mCm cN cL]
  _ = sIA K (lR k m) (eStd K k lamP) *
   ((cL * cN) • (single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K r))) *
   eStd K (k + m) νP := by
   rw [hs, oM]; simp only [mU, sMA, mSC]
theorem z6 (K : Type*) [Field K] [CharZero K]
 (ν lam : YD) (hsub : lam ≤ ν) :
 let sk := ν.cells \ lam.cells
 let aSk := aE K sk * bE K sk
 let aNu := aE K ν.cells * bE K ν.cells
 let aLam := eRA K hsub (aE K lam.cells * bE K lam.cells)
 ∃ (target : Submodule K (PA K ν.cells))
  (Φ : range (mulLeft K aSk) ≃ₗ[K] target),
  (∀ x, x ∈ target ↔ ∃ r : PA K ν.cells, x = aNu * r * aLam) ∧
  ∀ (w : range (mulLeft K aSk)) (s : PA K sk),
   (Φ ⟨w.1 * s, by obtain ⟨r, hr⟩ := w.2; exact ⟨r * s, by rw [← hr]; exact (mU aSk r s).symm⟩⟩).1 =
   (Φ w).1 * eLA K hsub s := by
 intro sk aSk aNu aLam
 let target : Submodule K (PA K ν.cells) :=
  { carrier := {x | ∃ r : PA K ν.cells, x = aNu * r * aLam}
    add_mem' := fun ⟨r1, h1⟩ ⟨r2, h2⟩ => ⟨r1 + r2, by rw [h1, h2, mAd, aMl]⟩
    zero_mem' := ⟨0, by simp⟩
    smul_mem' := fun c _ ⟨r, h⟩ => ⟨c • r, by rw [h, mSC, sMA]⟩ }
 let φ : range (mulLeft K aSk) →ₗ[K] target :=
  { toFun := fun w => ⟨aNu * aLam * eLA K hsub w.1, ⟨eLA K hsub w.1, by
      rw [mU, ← eLC, ← mU]⟩⟩
    map_add' := fun _ _ => sE (by simp [mA, mAd])
    map_smul' := fun c _ => sE (by simp [mX, mSC]) }
 have hinj : Function.Injective φ := by
  rw [iIm]; rintro ⟨w, ⟨r, rfl⟩⟩ hw; apply sE; exact sEs hsub r (cA Subtype.val hw)
 have hlow : Fintype.card (SkewSYT sk) ≤ Module.finrank K (range (mulLeft K aSk)) := by
  have hR : ∃ R : ℕ, ∀ x : sk, x.1.1 < R := ⟨ν.colLen 0, fun x => ν.mem_iff_lt_colLen.mp
    (ν.up_left_mem le_rfl (zero_le _) (sD x.2).1)⟩
  obtain ⟨R, hR⟩ := hR
  let T₀ : sk ≃ Fin sk.card := equivFinOfCardEq (by rw [card_coe])
  have hli := P4.f8 (K := K) (S := sk) T₀
  have hmem : ∀ T : SkewSYT sk, P1.aE K sk * P1.bE K sk * single (T₀.trans T.toEquiv.symm) (1 : K) ∈
   range (mulLeft K aSk) := fun T =>
   ⟨single (T₀.trans T.toEquiv.symm) (1 : K), by
    change aSk * single _ 1 = _
    simp only [aSk, r4, r5, mU]⟩
  have hli' : LinearIndependent K (fun T : SkewSYT sk =>
   (⟨_, hmem T⟩ : range (mulLeft K aSk))) :=
   LinearIndependent.of_comp (range (mulLeft K aSk)).subtype hli
  exact hli'.fintype_card_le_finrank
 have hup : Module.finrank K target ≤ Fintype.card (SkewSYT sk) := by
  let k := lam.card
  let m := sk.card
  have hkm : k + m = ν.card := by
   have h1 : sk.card = ν.cells.card - lam.cells.card := cD hsub
   have h2 : lam.cells.card ≤ ν.cells.card := card_le_card hsub
   change lam.cells.card + sk.card = ν.cells.card; omega
  let lamP : PO k := ⟨lam, rfl⟩
  let νP : PO (k + m) := ⟨ν, hkm.symm⟩
  letI : Module (SA K k) (lId (eStd K (k + m) νP)) := compHom _ (sIA K (lR k m)).toRingHom
  have hdim := z3 K k m lamP νP hsub
  rw [← hdim]
  obtain ⟨ρ, hρ⟩ := x6 (k := k) (m := m) (lam := lamP) (ν := νP) hsub
  obtain ⟨hlam_c, hlam_ne, _⟩ := r8 (K := K) lam
  obtain ⟨hν_c, hν_ne, _⟩ := r8 (K := K) ν
  set eLam := eStd K k lamP
  set eNu := eStd K (k + m) νP
  have heLam_eq : eLam = (Cc (r8 (K := K) lam))⁻¹ •
   v8 K k lamP := rfl
  have heNu_eq : eNu = (Cc (r8 (K := K) ν))⁻¹ •
   v8 K (k + m) νP := rfl
  have hcLam_ne : (Cc (r8 (K := K) lam))⁻¹ ≠ 0 := inv_ne_zero (Cs (r8 (K := K) lam)).1
  have hcNu_ne : (Cc (r8 (K := K) ν))⁻¹ ≠ 0 := inv_ne_zero (Cs (r8 (K := K) ν)).1
  have hconj : stH K (k + m) νP (eRA K hsub (bE K lam.cells * aE K lam.cells)) =
   single ρ (1 : K) * sIA K (lR k m) (v8 K k lamP) * single ρ⁻¹ (1 : K) := by
   have hmap : ∀ w : PA K lam.cells, stH K (k + m) νP (eRA K hsub w) =
    single ρ (1 : K) * sIA K (lR k m) (stH K k lamP w) * single ρ⁻¹ (1 : K) := fun w => by
    induction w using induction_linear with
    | zero => simp
    | add a b ha hb => simp [mA, mAd, aMl, ha, hb]
    | single τ c =>
     rw [t3, stH, stH, s7, s7]
     change single _ c = single ρ (1 : K) *
      mapDomain (x5 (lR k m)) (single _ c) * single ρ⁻¹ (1 : K)
     rw [mDS, sMs, sMs, oM, mO, hρ τ]
   exact hmap _
  let mNu : Module (SA K k) ↥(lId (eStd K (k + m) νP)) := compHom _ (sIA K (lR k m)).toRingHom
  haveI : SMulCommClass (SA K k) K ↥(lId (eStd K (k + m) νP)) :=
   @SMulCommClass.mk (SA K k) K ↥(lId (eStd K (k + m) νP))
    mNu.toSMul _ (fun a c x => sE (mSC c
     (sIA K (lR k m) a) x.1))
  let cL := Cc (r8 (K := K) lam)
  let cN := Cc (r8 (K := K) ν)
  have hbaL : sIA K (lR k m) (v8 K k lamP) = cL • sIA K (lR k m) eLam := by
   rw [heLam_eq, mX, sSS, mul_inv_cancel₀ (Cs (r8 (K := K) lam)).1, one_smul]
  have hbaN : stH K (k + m) νP (bE K ν.cells * aE K ν.cells) = cN • eNu := by
   change v8 K (k + m) νP = _; rw [heNu_eq, sSS, mul_inv_cancel₀ (Cs (r8 (K := K) ν)).1, one_smul]
  let toHom : target →ₗ[K]
   (lId eLam →ₗ[SA K k] lId eNu) :=
   { toFun := fun x =>
      let y := single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K x.1)
      have hy_mem : ∃ s : SA K (k + m), y = sIA K (lR k m) (eStd K k lamP) * s *
        eStd K (k + m) νP :=
       z5 lamP νP hsub ρ hconj cL cN hbaL hbaN x.2
      { toFun := fun u => ⟨sIA K (lR k m) u.1 * y, by
         obtain ⟨s, hs⟩ := hy_mem
         rw [hs]
         exact (o9 eNu _).mpr
          ⟨sIA K (lR k m) u.1 * sIA K (lR k m) eLam * s, by
            simp only [eLam, eNu, mU]⟩⟩
        map_add' := fun u v => sE (by
         change sIA K (lR k m) (u.1 + v.1) * y = _
         rw [mA, aMl]; rfl)
        map_smul' := fun r u => sE (by
         change sIA K (lR k m) (r * u.1) * y = sIA K (lR k m) r * (sIA K (lR k m) u.1 * y)
         rw [mM, mU]) }
     map_add' := fun x1 x2 => lmE fun u => sE (by
      change sIA K (lR k m) u.1 * (single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K (x1.1 + x2.1))) = _
      simp only [mA, mAd]; rfl)
     map_smul' := fun c x => lmE fun u => sE (by
      change sIA K (lR k m) u.1 * (single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K (c • x.1))) =
       c • (sIA K (lR k m) u.1 * (single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K x.1)))
      simp only [mX, mSC]) }
  have htoHom_inj : Function.Injective toHom := by
   rw [iIm]; intro x hx
   have he_mem : eLam ∈ lId eLam := subset_span (sMS _)
   have h0 := cA Subtype.val (cA (fun f => f ⟨eLam, he_mem⟩) hx)
   change sIA K (lR k m) eLam * (single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K x.1)) = 0 at h0
   obtain ⟨r, hr⟩ := x.2
   have hleft : sIA K (lR k m) eLam * (single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K x.1)) =
    single ρ⁻¹ (1 : K) * stH K (k + m) νP (pS K x.1) := by
    have hst : pS K x.1 = eRA K hsub (bE K lam.cells * aE K lam.cells) *
      (pS K r * (bE K ν.cells * aE K ν.cells)) := by
     rw [hr, a6, a6]
     have haL : pS K aLam = eRA K hsub (bE K lam.cells * aE K lam.cells) := by
      rw [z4 hsub, a6, q7, q8, a8, a9]
     have haN : pS K aNu = bE K ν.cells * aE K ν.cells := by rw [a6, q7, q8, a8, a9]
     rw [haL, haN]
    rw [hst, mM, hconj]
    have hbaL : sIA K (lR k m) (v8 K k lamP) = Cc (r8 (K := K) lam) •
      sIA K (lR k m) eLam := by
     rw [heLam_eq, mX, sSS, mul_inv_cancel₀ (Cs (r8 (K := K) lam)).1, one_smul]
    rw [hbaL]
    have hs : single ρ⁻¹ (1 : K) * single ρ (1 : K) = (1 : SA K (k + m)) := by
     rw [sMs, inv_mul_cancel, oM]; rfl
    calc sIA K (lR k m) eLam *
      (single ρ⁻¹ (1 : K) * ((single ρ (1 : K) * (Cc (r8 (K := K) lam) •
         sIA K (lR k m) eLam) *
        single ρ⁻¹ (1 : K)) *
        stH K (k + m) νP (pS K r * (bE K ν.cells * aE K ν.cells))))
      = Cc (r8 (K := K) lam) •
       (sIA K (lR k m) eLam * ((single ρ⁻¹ (1 : K) * single ρ (1 : K)) * (sIA K (lR k m) eLam *
          (single ρ⁻¹ (1 : K) * stH K (k + m) νP
           (pS K r * (bE K ν.cells * aE K ν.cells)))))) := by
          simp only [mU, sMA, mSC]
     _ = Cc (r8 (K := K) lam) •
      ((sIA K (lR k m) eLam * sIA K (lR k m) eLam) * (single ρ⁻¹ (1 : K) * stH K (k + m) νP
        (pS K r * (bE K ν.cells * aE K ν.cells)))) := by
      rw [hs, oM]; simp only [mU]
     _ = Cc (r8 (K := K) lam) •
      ((single ρ⁻¹ (1 : K) * single ρ (1 : K)) * (sIA K (lR k m) eLam *
        (single ρ⁻¹ (1 : K) * stH K (k + m) νP
         (pS K r * (bE K ν.cells * aE K ν.cells))))) := by
      rw [← mM, eId, hs, oM]
     _ = _ := by simp only [mU, sMA, mSC]
   rw [hleft] at h0
   have h1 : stH K (k + m) νP (pS K x.1) = 0 := by
    have := cA (single ρ (1 : K) * ·) h0
    rw [← mU, sMs, mul_inv_cancel, oM, mZe] at this; exact (oM _).symm.trans this
   have h2 : pS K x.1 = 0 := (stH K (k + m) νP).injective (by simpa using h1)
   have h3 : x.1 = 0 := by
    have := cA (pS K) h2
    simpa [a5] using this
   exact sE h3
  exact LinearMap.finrank_le_finrank_of_injective htoHom_inj
 have hbij : fB φ := by
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hfin_eq : Module.finrank K (range (mulLeft K aSk)) =
   Module.finrank K target := le_antisymm hle (le_trans hup hlow)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
 refine ⟨target, ofBijective φ hbij, fun _ => Iff.rfl, fun w s => ?_⟩
 change aNu * aLam * eLA K hsub (w.1 * s) = (aNu * aLam * eLA K hsub w.1) * eLA K hsub s
 rw [mM, ← mU]
end SkewSandwich
section OpMapProps
lemma z7 {K : Type*} [Field K] [CharZero K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (T : TS K n S) :
 let c : K := ((cF S).card : K)⁻¹
 c • rA K n S (bE K S) (rA K n S (bE K S) T) = rA K n S (bE K S) T := by
 intro c
 have hne : ((cF S).card : K) ≠ 0 :=
  cast_ne_zero.mpr (card_ne_zero.mpr ⟨1, mCF.mpr (ColPerm S).one_mem⟩)
 change c • ((rA K n S (bE K S)).comp (rA K n S (bE K S)) T) = _
 rw [rEp, ← o3, ← rEp, bElem_mul_bElem', rEp, o0, ← rEp, LinearMap.smul_apply, sSS,
  inv_mul_cancel₀ hne, one_smul]
lemma z8 {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (z : PA K S) (x y : TS K n S) :
 ∑ f : S → Fin n, x f * rA K n S z y f =
 ∑ f : S → Fin n, rA K n S (pS K z) x f * y f := by
 induction z using induction_linear with
 | zero => simp [rAz]
 | add z1 z2 h1 h2 =>
  rw [rAa, mA, rAa]; simp only [LinearMap.add_apply, Pi.add_apply, mAd, aMl, sAD, h1, h2]
 | single σ c =>
  rw [a4]; simp_rw [rAs]
  rw [← sum_comp (arrowCongr σ (refl (Fin n))) (fun f => x f * (c * y (f ∘ σ)))]
  refine sc fun f _ => ?_
  have h1 : (arrowCongr σ (refl (Fin n)) f) ∘ σ = f :=
   funext fun s => by simp [arrowCongr]
  change x (f ∘ ((σ⁻¹ : EP S) : S → S)) * (c * y ((f ∘ ((σ⁻¹ : EP S) : S → S)) ∘ σ)) =
   c * x (f ∘ ((σ⁻¹ : EP S) : S → S)) * y f
  rw [show (f ∘ ((σ⁻¹ : EP S) : S → S)) ∘ σ = f from h1]; ring
lemma z9 {K : Type*} [Field K] [CharZero K] (n : ℕ) (μ : YD)
 {y : TS K n μ.cells} (hy : y ∈ SM K n μ) :
 ((cF μ.cells).card : K)⁻¹ • rA K n μ.cells (bE K μ.cells) y = y := by
 obtain ⟨T, rfl⟩ := hy
 exact z7 n μ.cells (rA K n μ.cells (aE K μ.cells) T)
lemma oAE {K : Type*} [Field K] [CharZero K] (n : ℕ)
 (ν lam : YD) (hsub : lam ≤ ν)
 (x : SM K n ν) (y : SM K n lam)
 (f₁ : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n) :
 (opMap K n ν lam hsub (x ⊗ₜ[K] y)).1 f₁ = ∑ f₂ : lam.cells → Fin n,
   rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))
    (fun f₁' => x.1 (cI hsub f₁' f₂)) f₁ * y.1 f₂ := by
 classical
 have hx_ext : ∀ f₂ : lam.cells → Fin n,
  (fun f₁' => x.1 (cI hsub f₁' f₂)) ∈ ExtProd K n (ν.cells \ lam.cells) := by
  intro f₂
  have hx_fix := z9 n ν x.2
  refine ⟨((cF (ν.cells \ lam.cells)).card : K)⁻¹ •
   (fun f₁' => x.1 (cI hsub f₁' f₂)), ?_⟩
  funext f₁'
  have hτ_fix : ∀ τ ∈ ColPerm (ν.cells \ lam.cells), x.1 (cI hsub (f₁' ∘ τ) f₂) =
   ((psg τ : ℤ) : K) * x.1 (cI hsub f₁' f₂) := by
   intro τ hτ
   have hL_col : P3.eL hsub τ ∈ ColPerm ν.cells := fun z => by
    by_cases hz : z.1 ∈ lam.cells
    · change (P3.eL hsub τ ⟨z.1, hsub hz⟩).1.2 = z.1.2; rw [e4 hsub τ ⟨z.1, hz⟩]
    · have hx := sI ⟨z.2, hz⟩
      change (P3.eL hsub τ ⟨z.1, (sD hx).1⟩).1.2 = z.1.2
      rw [e5 hsub τ ⟨z.1, hx⟩]; exact hτ ⟨z.1, hx⟩
   have hact : rA K n ν.cells (single (P3.eL hsub τ) 1) x.1 = ((psg τ : ℤ) : K) • x.1 := by
    obtain ⟨T, hT⟩ := x.2
    have hsg : psg (P3.eL hsub τ) = psg τ := by
     change psg ((cSp ν lam hsub).permCongr (sumCongr τ 1)) = _
     rw [Perm.sign_permCongr, Perm.sign_sumCongr, map_one, mO]
    have hbL : single (P3.eL hsub τ) 1 * bE K ν.cells = ((psg τ : ℤ) : K) • bE K ν.cells := by
     rw [single_mul_bElem' hL_col, hsg]
    rw [← hT]
    change ((rA K n ν.cells (single (P3.eL hsub τ) 1)).comp
     (rA K n ν.cells (bE K ν.cells))) (rA K n ν.cells (aE K ν.cells) T) = _
    rw [rEp, rEp, ← o3, ← rEp, hbL, rEp, o0, ← rEp, LinearMap.smul_apply]; rfl
   have hcoord := cG hact (cI hsub f₁' f₂)
   rw [rEp, n8, one_smul] at hcoord
   have hcomp : cI hsub f₁' f₂ ∘ P3.eL hsub τ = cI hsub (f₁' ∘ τ) f₂ := by
    funext z; simp only [comp_apply]
    by_cases hz : z.1 ∈ lam.cells
    · rw [show z = ⟨z.1, hsub hz⟩ from rfl, e4 hsub τ ⟨z.1, hz⟩,
       t5 hsub f₁' f₂ ⟨z.1, hz⟩, t5 hsub (f₁' ∘ τ) f₂ ⟨z.1, hz⟩]
    · have hx := sI ⟨z.2, hz⟩
      rw [show z = ⟨z.1, (sD hx).1⟩ from rfl, e5 hsub τ ⟨z.1, hx⟩,
       t6 hsub f₁' f₂ (τ ⟨z.1, hx⟩), t6 hsub (f₁' ∘ τ) f₂ ⟨z.1, hx⟩]
      rfl
   change x.1 (cI hsub f₁' f₂ ∘ P3.eL hsub τ) = _ at hcoord; rwa [hcomp] at hcoord
  rw [mX, pSa, sEm]
  rw [show OMA.S_mo_421339.rightAct = rA from rfl, show OMA.S_mo_421339.bElem = bE from rfl, rEp,
   q8, P1.bE, ← rEp]
  have hsum : rA K n (ν.cells \ lam.cells)
   (∑ τ ∈ cF (ν.cells \ lam.cells), single τ ((psg τ : ℤ) : K))
   (fun f₁' => x.1 (cI hsub f₁' f₂)) f₁' =
   ∑ τ ∈ cF (ν.cells \ lam.cells), x.1 (cI hsub f₁' f₂) := by
   have hadd : ∀ s : Finset (EP (ν.cells \ lam.cells : Finset (ℕ × ℕ))),
    rA K n (ν.cells \ lam.cells)
     (∑ τ ∈ s, single τ ((psg τ : ℤ) : K))
     (fun f₁' => x.1 (cI hsub f₁' f₂)) f₁' =
    ∑ τ ∈ s, ((psg τ : ℤ) : K) * x.1 (cI hsub (f₁' ∘ τ) f₂) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
     have h0 : rA K n (ν.cells \ lam.cells) 0 = 0 := by change (0 : EP _ →₀ K).sum _ = 0; simp
     simp [h0]
    | insert τ s hns ih =>
     rw [sum_insert hns, rEp, n9, n8, ← rEp, LinearMap.add_apply, Pi.add_apply, ih,
      sum_insert hns]; rfl
   rw [hadd]
   refine sc fun τ hτ => ?_
   rw [hτ_fix τ (mCF.mp hτ), ← mU, P1.b1, oM]
  rw [hsum, sum_const, nsmul_eq_mul, ← mU]
  have hne : ((cF (ν.cells \ lam.cells)).card : K) ≠ 0 := cast_ne_zero.mpr (card_ne_zero.mpr
    ⟨1, mCF.mpr (ColPerm _).one_mem⟩)
  rw [inv_mul_cancel₀ hne, oM]
 have hpair : ∀ g₂ : lam.cells → Fin n, ∑ h : lam.cells → Fin n, (((cF lam.cells).card : K)⁻¹ •
    rA K n lam.cells (bE K lam.cells) (pSg g₂ (1 : K))) h * y.1 h =
  y.1 g₂ := by
  intro g₂
  calc ∑ h, (((cF lam.cells).card : K)⁻¹ •
    rA K n lam.cells (bE K lam.cells) (pSg g₂ (1 : K))) h * y.1 h
    = ((cF lam.cells).card : K)⁻¹ *
     ∑ h, rA K n lam.cells (bE K lam.cells) (pSg g₂ (1 : K)) h * y.1 h := by
        rw [mSm]; refine sc fun h _ => by simp [sEm, mU]
   _ = ((cF lam.cells).card : K)⁻¹ *
    ∑ h, pSg (M := fun _ => K) g₂ (1 : K) h * rA K n lam.cells (bE K lam.cells) y.1 h := by
    congr 1
    have := z8 n lam.cells (bE K lam.cells)
     (pSg (M := fun _ => K) g₂ (1 : K)) y.1
    rw [q8, a9, ← q8] at this; exact this.symm
   _ = (((cF lam.cells).card : K)⁻¹ •
    rA K n lam.cells (bE K lam.cells) y.1) g₂ := by
    rw [sSu g₂]
    · simp [Pi.single_eq_same, sEm]
    · intro h _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hm; exact absurd (mUn _) hm
   _ = y.1 g₂ := cG (z9 n lam y.2) g₂
 have hsk : ∀ z, (skewSymm K n ν lam z).1 =
  rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells)) z.1 := fun _ => rfl
 have hcard_eq : ∀ S : Finset (ℕ × ℕ),
  (open Classical in univ.filter (fun τ : EP S => τ ∈ ColPerm S)).card =
  (cF S).card := fun S =>
  cA card (ext fun τ => by simp [mCF, ColPerm, P1.ColPerm])
 unfold opMap colCoproduct inclSchurExt naturalPair
 simp only [LinearMap.comp_apply, coe_mk, AddHom.coe_mk, map_tmul,
  id_apply, sum_tmul, mSu, Submodule.coe_sum, Finset.sum_apply]
 rw [sum_comm (s := univ) (t := univ)]
 apply cA (Finset.sum univ); funext g₂
 have hlin : (∑ g₁, (x.1 (cI hsub g₁ g₂) • y.1 g₂) •
  (((cF (ν.cells \ lam.cells)).card : K)⁻¹ •
   rA K n (ν.cells \ lam.cells) (bE K (ν.cells \ lam.cells))
    (pSg g₁ 1))) =
  y.1 g₂ • (((cF (ν.cells \ lam.cells)).card : K)⁻¹ •
   rA K n (ν.cells \ lam.cells) (bE K (ν.cells \ lam.cells))
    (fun g₁ => x.1 (cI hsub g₁ g₂))) := by
  have hsum_single : (fun g₁ => x.1 (cI hsub g₁ g₂)) =
   ∑ g₁, x.1 (cI hsub g₁ g₂) • pSg g₁ (1 : K) := by
   ext g; simp [pSA]
  conv_rhs => rw [hsum_single]
  simp only [mSu, mX, smul_sum, sSS]
  refine sc fun g₁ _ => by congr 1; ring
 trans ∑ g₁, rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))
  ((x.1 (cI hsub g₁ g₂) • y.1 g₂) •
   (((cF (ν.cells \ lam.cells)).card : K)⁻¹ •
    rA K n (ν.cells \ lam.cells) (bE K (ν.cells \ lam.cells))
     (pSg g₁ 1))) f₁
 · refine sc fun g₁ _ => ?_
   rw [← smul_tmul', mX, mX, mX, mX, coe_smul_of_tower, pSa, sEm, hsk]
   simp only [LinearEquiv.coe_coe, assoc_tmul, map_tmul, id_apply, lift.tmul, coe_mk, AddHom.coe_mk,
    rid_tmul, coe_smul_of_tower, codRestrict_apply,
    LinearMap.smul_apply, hcard_eq, hpair, mX, pSa, sEm,
    sSS]
   have hpair' : ∑ h : lam.cells → Fin n, ((cF lam.cells).card : K)⁻¹ *
     rA K n lam.cells (bE K lam.cells) (pSg g₂ 1) h * y.1 h = y.1 g₂ := by
    simpa only [pSa, sEm] using hpair g₂
   rw [hpair']
   have hinc : ∀ (z : ExtProd K n ν.cells), z.1 = x.1 → z.1 (cI hsub g₁ g₂) *
     (y.1 g₂ * ((cF (ν.cells \ lam.cells)).card : K)⁻¹ *
      rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))
       (rA K n (ν.cells \ lam.cells) (bE K (ν.cells \ lam.cells))
        (pSg g₁ 1)) f₁) =
    x.1 (cI hsub g₁ g₂) * y.1 g₂ * ((cF (ν.cells \ lam.cells)).card : K)⁻¹ *
     rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))
      (rA K n (ν.cells \ lam.cells) (bE K (ν.cells \ lam.cells))
       (pSg g₁ 1)) f₁ := fun _ hz => by rw [hz]; ring
   exact hinc _ rfl
 rw [← Finset.sum_apply, ← mSu, hlin, mX, pSa, sEm, mCm (y.1 g₂)]; congr 1
 obtain ⟨T, hT⟩ := hx_ext g₂
 have := z7 n (ν.cells \ lam.cells) T
 rw [hT] at this; exact cG (cA (rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))) this) f₁
lemma pOE {K : Type*} [Field K] [CharZero K] (n : ℕ)
 (ν lam : YD) (hsub : lam ≤ ν)
 (η : TS K n (ν.cells \ lam.cells))
 (x : SM K n ν) (y : SM K n lam) :
 ∑ f₁, η f₁ * (opMap K n ν lam hsub (x ⊗ₜ[K] y)).1 f₁ =
 ∑ f : ν.cells → Fin n, (fun g => rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells)) η
   (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
   y.1 (g ∘ fun t => ⟨t.1, hsub t.2⟩)) f * x.1 f := by
 simp_rw [oAE n ν lam hsub x y, mSm]; rw [sum_comm]
 have hstep : ∀ f₂ : lam.cells → Fin n,
  ∑ f₁, η f₁ * (rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))
   (fun f₁' => x.1 (cI hsub f₁' f₂)) f₁ * y.1 f₂) =
  ∑ f₁, rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells)) η f₁ *
   y.1 f₂ * x.1 (cI hsub f₁ f₂) := fun f₂ => by
  have h1 := z8 n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))
   η (fun f₁' => x.1 (cI hsub f₁' f₂))
  rw [q7, a8, ← q7] at h1
  calc ∑ f₁, η f₁ * (rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells)) _ f₁ * y.1 f₂)
    = (∑ f₁, η f₁ * rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells)) _ f₁) * y.1 f₂ := by
        rw [sum_mul]; refine sc fun _ _ => by ring
   _ = (∑ f₁, rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells)) η f₁ * x.1 (cI hsub f₁ f₂))
    * y.1 f₂ := by
        rw [h1]
   _ = _ := by rw [sum_mul]; refine sc fun _ _ => by ring
 simp_rw [hstep]
 let eqv : ((ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n) × (lam.cells → Fin n) ≃
  (ν.cells → Fin n) :=
  (Equiv.sumArrowEquivProdArrow _ _ (Fin n)).symm.trans
   (arrowCongr (cSp ν lam hsub) (refl (Fin n)))
 conv_rhs => rw [← sum_comp eqv, sum_prod_type, sum_comm]
 refine sc fun f₂ _ => sc fun f₁ _ => ?_
 have heqv : eqv (f₁, f₂) = cI hsub f₁ f₂ := rfl
 have h1 : cI hsub f₁ f₂ ∘ (fun s => ⟨s.1, (sD s.2).1⟩) = f₁ :=
  funext fun s => t6 hsub f₁ f₂ s
 have h2 : cI hsub f₁ f₂ ∘ (fun t => ⟨t.1, hsub t.2⟩) = f₂ :=
  funext fun t => t5 hsub f₁ f₂ t
 rw [heqv, h1, h2]
lemma A0 {K : Type*} [CommRing K] (n : ℕ) (μ : YD)
 (g : GLG (Fin n) K) {x : TS K n μ.cells}
 (hx : x ∈ SM K n μ) : glAct K n μ.cells g x ∈ SM K n μ := by
 rw [r6] at hx ⊢
 obtain ⟨T, rfl⟩ := hx
 refine ⟨glAct K n μ.cells g T, ?_⟩
 have h := cG (cA coe (o6 n μ.cells g
  (bE K μ.cells * aE K μ.cells))) T
 exact h.symm
lemma A1 {K : Type*} [CommRing K] (n : ℕ) (μ : YD)
 (g : GLG (Fin n) K) {y : TS K n μ.cells}
 (hy : y ∈ SM K n μ) : gDA K n μ.cells g y ∈ SM K n μ := by
 rw [r6] at hy ⊢
 obtain ⟨T, rfl⟩ := hy
 refine ⟨gDA K n μ.cells g T, ?_⟩
 have h := cG (cA coe (P8.o7 n μ.cells g
  (bE K μ.cells * aE K μ.cells))) T
 exact h.symm
theorem opMap_gl_equivariant {K : Type*} [Field K] [CharZero K] (n : ℕ)
 (ν lam : YD) (hsub : lam ≤ ν)
 (g : GLG (Fin n) K)
 (u : SM K n ν ⊗[K] SM K n lam) :
 ∃ v : SM K n ν ⊗[K] SM K n lam, q6 K n ν lam v = q5 K n ν lam g (q6 K n ν lam u) ∧
  (opMap K n ν lam hsub v).1 = glAct K n (ν.cells \ lam.cells) g (opMap K n ν lam hsub u).1 := by
 let gν : SM K n ν →ₗ[K] SM K n ν := ((glAct K n ν.cells g).comp (SM K n ν).subtype).codRestrict _
   (fun x => A0 n ν g x.2)
 let gLam : SM K n lam →ₗ[K] SM K n lam :=
  ((gDA K n lam.cells g).comp (SM K n lam).subtype).codRestrict _
   (fun y => A1 n lam g y.2)
 refine ⟨TensorProduct.map gν gLam u, ?_, ?_⟩
 · induction u using TensorProduct.induction_on with
   | zero => simp
   | tmul x y => rfl
   | add u1 u2 h1 h2 => simp [mA, h1, h2]
 · induction u using TensorProduct.induction_on with
   | zero => simp
   | add u1 u2 h1 h2 =>
    simp only [mA, Submodule.coe_add, h1, h2]
   | tmul x y =>
    rw [map_tmul]; funext f₁; rw [oAE n ν lam hsub (gν x) (gLam y) f₁]
    have hfun : (opMap K n ν lam hsub (x ⊗ₜ[K] y)).1 = fun g₁ =>
     ∑ f₂, rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))
      (fun f₁' => x.1 (cI hsub f₁' f₂)) g₁ * y.1 f₂ :=
     funext fun g₁ => oAE n ν lam hsub x y g₁
    rw [hfun]
    have hcomm := fun f₂ => cG (cA coe
     (o6 n (ν.cells \ lam.cells) g
      (aE K (ν.cells \ lam.cells)))) (fun f₁' => x.1 (cI hsub f₁' f₂))
    have hsplit_gl : ∀ f₁' f₂, (gν x).1 (cI hsub f₁' f₂) = ∑ h₁, (∏ s, g.val (f₁' s) (h₁ s)) *
      ∑ h₂, (∏ t, g.val (f₂ t) (h₂ t)) * x.1 (cI hsub h₁ h₂) := by
     intro f₁' f₂
     change ∑ h : ν.cells → Fin n, (∏ z : ν.cells, g.val (cI hsub f₁' f₂ z) (h z)) * x.1 h = _
     let eqv : ((ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n) × (lam.cells → Fin n) ≃
      (ν.cells → Fin n) :=
      (Equiv.sumArrowEquivProdArrow _ _ (Fin n)).symm.trans
       (arrowCongr (cSp ν lam hsub) (refl (Fin n)))
     rw [← sum_comp eqv, sum_prod_type]
     refine sc fun h₁ _ => ?_
     rw [mSm]
     refine sc fun h₂ _ => ?_
     have hprod : ∏ z : ν.cells, g.val (cI hsub f₁' f₂ z) (cI hsub h₁ h₂ z) =
      (∏ s : (ν.cells \ lam.cells : Finset (ℕ × ℕ)), g.val (f₁' s) (h₁ s)) *
      (∏ t : lam.cells, g.val (f₂ t) (h₂ t)) := by
      rw [← prod_comp (cSp ν lam hsub), prod_sum_type]
      congr 1 <;> refine prod_congr rfl fun s _ => ?_ <;>
       simp only [cI, OMA.S_mo_421339.combineIdx, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        Sum.elim_inr]
     change (∏ z, g.val (cI hsub f₁' f₂ z) (cI hsub h₁ h₂ z)) * x.1 (cI hsub h₁ h₂) = _
     rw [hprod, mU]
    calc ∑ f₂, rA K n _ (aE K _) (fun f₁' => (gν x).1 (cI hsub f₁' f₂)) f₁ * (gLam y).1 f₂
      = ∑ f₂, rA K n _ (aE K _) (fun f₁' =>
       ∑ h₁, (∏ s, g.val (f₁' s) (h₁ s)) *
        ∑ h₂, (∏ t, g.val (f₂ t) (h₂ t)) * x.1 (cI hsub h₁ h₂)) f₁ * (gLam y).1 f₂ := by
          refine sc fun f₂ _ => ?_
          have hfun2 : (fun f₁' => (gν x).1 (cI hsub f₁' f₂)) =
           fun f₁' => ∑ h₁, (∏ s, g.val (f₁' s) (h₁ s)) *
            ∑ h₂, (∏ t, g.val (f₂ t) (h₂ t)) * x.1 (cI hsub h₁ h₂) :=
           funext fun f₁' => hsplit_gl f₁' f₂
          rw [hfun2]
     _ = ∑ f₂, ∑ h₂, (∏ t, g.val (f₂ t) (h₂ t)) * (gLam y).1 f₂ *
      rA K n _ (aE K _) (fun f₁' =>
       glAct K n _ g (fun h₁ => x.1 (cI hsub h₁ h₂)) f₁') f₁ := by
      refine sc fun f₂ _ => ?_
      have hfun : (fun f₁' => ∑ h₁, (∏ s, g.val (f₁' s) (h₁ s)) *
       ∑ h₂, (∏ t, g.val (f₂ t) (h₂ t)) * x.1 (cI hsub h₁ h₂)) =
       ∑ h₂, (∏ t, g.val (f₂ t) (h₂ t)) •
        glAct K n _ g (fun h₁ => x.1 (cI hsub h₁ h₂)) := by
       funext f₁'; simp only [Finset.sum_apply, pSa, sEm]
       change _ = ∑ h₂, (∏ t, g.val (f₂ t) (h₂ t)) *
        ∑ h₁, (∏ s, g.val (f₁' s) (h₁ s)) * x.1 (cI hsub h₁ h₂)
       simp_rw [mSm]; rw [sum_comm]
       refine sc fun h₁ _ =>
        sc fun h₂ _ => by ring
      rw [hfun, mSu, Finset.sum_apply, sum_mul]
      refine sc fun h₂ _ => by
       change rA K n _ (aE K _)
        ((∏ t, g.val (f₂ t) (h₂ t)) • glAct K n _ g (fun h₁ => x.1 (cI hsub h₁ h₂))) f₁ *
        (gLam y).1 f₂ = _
       rw [mX, pSa, sEm, show (∏ t, g.val (f₂ t) (h₂ t)) = glAct K n lam.cells g (pSg h₂ 1) f₂ by
         change _ = ∑ f₂', (∏ t, g.val (f₂ t) (f₂' t)) * pSg (M := fun _ => K) h₂ (1 : K) f₂'
         simp [pSA]]
       have hgl_eq : (gLam y).1 f₂ = gDA K n lam.cells g y.1 f₂ := rfl
       have hact_eq : (fun f₁' => glAct K n (ν.cells \ lam.cells) g
        (fun h₁ => x.1 (cI hsub h₁ h₂)) f₁') =
        glAct K n (ν.cells \ lam.cells) g (fun h₁ => x.1 (cI hsub h₁ h₂)) := rfl
       rw [hgl_eq, hact_eq]; ring
     _ = ∑ h₂, (∑ f₂, glAct K n lam.cells g (pSg h₂ 1) f₂ * gDA K n lam.cells g y.1 f₂) *
      rA K n _ (aE K _) (glAct K n _ g (fun h₁ => x.1 (cI hsub h₁ h₂))) f₁ := by
      rw [sum_comm]
      refine sc fun h₂ _ => ?_
      rw [sum_mul]
      refine sc fun f₂ _ => ?_
      rw [show (∏ t, g.val (f₂ t) (h₂ t)) * (gLam y).1 f₂ =
       (∑ f₂', (∏ t, g.val (f₂ t) (f₂' t)) * pSg (M := fun _ => K) h₂ (1 : K) f₂') *
       (gLam y).1 f₂ by congr 1; simp [pSA]]
      have h1 : (∑ f₂', (∏ t, g.val (f₂ t) (f₂' t)) * pSg (M := fun _ => K) h₂ (1 : K) f₂') =
       glAct K n lam.cells g (pSg h₂ 1) f₂ := rfl
      have h2 : (gLam y).1 f₂ = gDA K n lam.cells g y.1 f₂ := rfl
      have h3 : (fun f₁' => glAct K n (ν.cells \ lam.cells) g
       (fun h₁ => x.1 (cI hsub h₁ h₂)) f₁') =
       glAct K n (ν.cells \ lam.cells) g (fun h₁ => x.1 (cI hsub h₁ h₂)) := rfl
      rw [h1, h2, h3]
     _ = ∑ h₂, y.1 h₂ *
      glAct K n _ g (rA K n _ (aE K _) (fun h₁ => x.1 (cI hsub h₁ h₂))) f₁ := by
      refine sc fun h₂ _ => ?_
      have hnp : ∑ f₂, glAct K n lam.cells g (pSg h₂ 1) f₂ * gDA K n lam.cells g y.1 f₂ =
       ∑ f₂, pSg (M := fun _ => K) h₂ (1 : K) f₂ * y.1 f₂ :=
       o8 n lam.cells g (pSg h₂ 1) y.1
      rw [hnp]
      have hinv : ∑ f₂, pSg (M := fun _ => K) h₂ (1 : K) f₂ * y.1 f₂ = y.1 h₂ := by simp [pSA]
      have hcf : rA K n (ν.cells \ lam.cells) (aE K (ν.cells \ lam.cells))
       (glAct K n (ν.cells \ lam.cells) g (fun h₁ => x.1 (cI hsub h₁ h₂))) f₁ =
       glAct K n (ν.cells \ lam.cells) g (rA K n (ν.cells \ lam.cells)
        (aE K (ν.cells \ lam.cells)) (fun h₁ => x.1 (cI hsub h₁ h₂))) f₁ := by
       have hc := hcomm h₂
       simp only [LinearMap.comp_apply] at hc; exact cG hc.symm f₁
      rw [hinv, ← hcf]
     _ = glAct K n _ g (fun g₁ =>
      ∑ h₂, rA K n _ (aE K _) (fun h₁ => x.1 (cI hsub h₁ h₂)) g₁ * y.1 h₂) f₁ := by
      change _ = ∑ g₁, (∏ s, g.val (f₁ s) (g₁ s)) *
       ∑ h₂, rA K n _ (aE K _) (fun h₁ => x.1 (cI hsub h₁ h₂)) g₁ * y.1 h₂
      simp_rw [mSm]; rw [sum_comm]
      refine sc fun h₂ _ => ?_
      change y.1 h₂ * ∑ g₁, (∏ s, g.val (f₁ s) (g₁ s)) *
       rA K n _ (aE K _) (fun h₁ => x.1 (cI hsub h₁ h₂)) g₁ = _
      rw [mSm]
      refine sc fun g₁ _ => by ring
end OpMapProps
section FinalProof
lemma A2 (K : Type*) [Field K] (n : ℕ) (ν lam : YD) :
 Function.Injective (q6 K n ν lam) := by
 obtain ⟨C1, hC1⟩ := Submodule.exists_isCompl (SM K n ν)
 obtain ⟨C2, hC2⟩ := Submodule.exists_isCompl (SM K n lam)
 let r1 := (SM K n ν).projectionOnto C1 hC1
 let r2 := (SM K n lam).projectionOnto C2 hC2
 have hleft : Function.LeftInverse (TensorProduct.map r1 r2) (q6 K n ν lam) := fun u => by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [mA, ha, hb]
  | tmul x y =>
   simp only [q6, embedSrc, map_tmul, coe_subtype, r1, r2, Submodule.projectionOnto_apply_left]
 exact hleft.injective
def A3 {K : Type*} [CommRing K] {n : ℕ}
 (g : GLG (Fin n) K) : GLG (Fin n) K :=
 ⟨g.valᵀ, (g⁻¹).valᵀ,
  by rw [← Matrix.transpose_mul]; change (g⁻¹ * g).valᵀ = 1; rw [inv_mul_cancel]; exact
   Matrix.transpose_one,
  by rw [← Matrix.transpose_mul]; change (g * g⁻¹).valᵀ = 1; rw [mul_inv_cancel]; exact
   Matrix.transpose_one⟩
lemma A4 {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (h g : GLG (Fin n) K) (x : TS K n S) :
 glAct K n S (h * g) x = glAct K n S h (glAct K n S g x) := by
 funext f
 have hinv_e : ∀ (h g : GLG (Fin n) K),
  (h * g)⁻¹.val = (g⁻¹).val * (h⁻¹).val := fun h g => by rw [mul_inv_rev]; rfl
 change ∑ f₂ : S → Fin n, (∏ s, (h.val * g.val) (f s) (f₂ s)) * x f₂ =
  ∑ f₁ : S → Fin n, (∏ s, h.val (f s) (f₁ s)) * ∑ f₂ : S → Fin n, (∏ s, g.val (f₁ s) (f₂ s)) * x f₂
 simp_rw [mSm]; rw [sum_comm]
 refine sc fun f₂ _ => ?_
 calc (∏ s : S, ∑ i : Fin n, h.val (f s) i * g.val i (f₂ s)) * x f₂
   = (∑ f₁ : S → Fin n, ∏ s : S, (h.val (f s) (f₁ s) * g.val (f₁ s) (f₂ s))) * x f₂ := by
       rw [Fintype.prod_sum]
  _ = ∑ f₁ : S → Fin n, (∏ s, h.val (f s) (f₁ s)) * ((∏ s, g.val (f₁ s) (f₂ s)) * x f₂) := by
       rw [sum_mul]; refine sc fun f₁ _ => by rw [prod_mul_distrib]; ring
lemma A5 {K : Type*} [CommRing K] (n : ℕ) (S : Finset (ℕ × ℕ))
 (h g : GLG (Fin n) K) (y : TS K n S) :
 gDA K n S (h * g) y = gDA K n S h (gDA K n S g y) := by
 funext f
 have hinv : (h * g)⁻¹.val = (g⁻¹).val * (h⁻¹).val := by rw [mul_inv_rev]; rfl
 change ∑ f₂ : S → Fin n, (∏ s, (h * g)⁻¹.val (f₂ s) (f s)) * y f₂ =
  ∑ f₁ : S → Fin n, (∏ s, (h⁻¹).val (f₁ s) (f s)) * ∑ f₂ : S → Fin n, (∏ s, (g⁻¹).val (f₂ s) (f₁ s))
   * y f₂
 rw [hinv]; simp_rw [mSm]; rw [sum_comm]
 refine sc fun f₂ _ => ?_
 calc (∏ s : S, ∑ i : Fin n, (g⁻¹).val (f₂ s) i * (h⁻¹).val i (f s)) * y f₂
   = (∑ f₁ : S → Fin n, ∏ s : S, ((g⁻¹).val (f₂ s) (f₁ s) * (h⁻¹).val (f₁ s) (f s))) * y f₂ := by
       rw [Fintype.prod_sum]
  _ = ∑ f₁ : S → Fin n, (∏ s, (h⁻¹).val (f₁ s) (f s)) * ((∏ s, (g⁻¹).val (f₂ s) (f₁ s)) * y f₂) :=
   by
       rw [sum_mul]; refine sc fun f₁ _ => by rw [prod_mul_distrib]; ring
lemma A6 {K : Type*} [CommRing K] (n : ℕ) (ν lam : YD)
 (h g : GLG (Fin n) K)
 (w : TS K n ν.cells ⊗[K] TS K n lam.cells) :
 q5 K n ν lam (h * g) w = q5 K n ν lam h (q5 K n ν lam g w) := by
 induction w using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp [mA, ha, hb]
 | tmul x y =>
  simp only [q5, ambientAct, map_tmul, A4, A5]
lemma A7 {K : Type*} [CommRing K] {n : ℕ}
 (g : GLG (Fin n) K) (p : MvPolynomial (Fin n × Fin n) K) :
 ∃ q : MvPolynomial (Fin n × Fin n) K, ∀ h : GLG (Fin n) K,
   eval (fun ij : Fin n × Fin n => (h.val * g.val) ij.1 ij.2) p =
   eval (fun ij : Fin n × Fin n => h.val ij.1 ij.2) q := by
 refine ⟨eval₂ C
  (fun ij : Fin n × Fin n => ∑ k : Fin n, X (ij.1, k) * C (g.val k ij.2)) p,
  fun h => ?_⟩
 rw [eval_eval₂]
 have h1 : ∀ c : K, eval (fun ij : Fin n × Fin n => h.val ij.1 ij.2) (C c) = c := fun c => eval_C c
 change eval (fun ij : Fin n × Fin n => (h.val * g.val) ij.1 ij.2) p =
  eval₂ ((eval (fun ij : Fin n × Fin n => h.val ij.1 ij.2)).comp C)
   (fun ij : Fin n × Fin n => eval (fun ij : Fin n × Fin n => h.val ij.1 ij.2)
    (∑ k : Fin n, X (ij.1, k) * C (g.val k ij.2))) p
 have hC : (eval (fun ij : Fin n × Fin n => h.val ij.1 ij.2)).comp C = RingHom.id K :=
  RingHom.ext h1
 rw [hC, show (fun ij : Fin n × Fin n => eval (fun ij : Fin n × Fin n => h.val ij.1 ij.2)
  (∑ k : Fin n, X (ij.1, k) * C (g.val k ij.2))) =
  fun ij : Fin n × Fin n => (h.val * g.val) ij.1 ij.2 from funext fun ij => by
   simp [Matrix.mul_apply, mSu, mM]]
 rfl
lemma A8 {K : Type*} [CommRing K] (n : ℕ) (ν lam : YD)
 (g : GLG (Fin n) K)
 (u : pPt K n ν lam) :
 ∃ v : pPt K n ν lam, q6 K n ν lam v.1 = q5 K n ν lam g (q6 K n ν lam u.1) := by
 let gν : SM K n ν →ₗ[K] SM K n ν := ((glAct K n ν.cells g).comp (SM K n ν).subtype).codRestrict _
   (fun x => A0 n ν g x.2)
 let gLam : SM K n lam →ₗ[K] SM K n lam :=
  ((gDA K n lam.cells g).comp (SM K n lam).subtype).codRestrict _
   (fun y => A1 n lam g y.2)
 let v0 : SM K n ν ⊗[K] SM K n lam := TensorProduct.map gν gLam u.1
 have hv0 : q6 K n ν lam v0 = q5 K n ν lam g (q6 K n ν lam u.1) := by
  change q6 K n ν lam (TensorProduct.map gν gLam u.1) = _
  induction u.1 using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [mA, ha, hb]
  | tmul x y => rfl
 refine ⟨⟨v0, fun φ => ?_⟩, hv0⟩
 obtain ⟨p, hp⟩ := u.2 φ
 obtain ⟨q, hq⟩ := A7 g p
 refine ⟨q, fun h => ?_⟩
 have hmul := A6 n ν lam h g (q6 K n ν lam u.1)
 have hhg : (h * g).val = h.val * g.val := rfl
 rw [hv0, ← hmul, hp (h * g)]; change eval (fun ij => (h.val * g.val) ij.1 ij.2) p = _; exact hq h
def A9 {α : Type*} [Fintype α] (x y : α → ℚ) : ℚ := ∑ a : α, x a * y a
lemma B1 {α : Type*} [Fintype α] (x y : α → ℚ) : A9 x y = A9 y x := sc fun _ _ => mCm _ _
lemma B2 {α : Type*} [Fintype α] (x : α → ℚ) : 0 ≤ A9 x x := sum_nonneg fun _ _ => mul_self_nonneg _
lemma B3 {α : Type*} [Fintype α] {x : α → ℚ} (hx : x ≠ 0) : 0 < A9 x x := by
 have hex : ∃ a : α, x a ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
 obtain ⟨a, ha⟩ := hex
 exact sum_pos' (fun b _ => mul_self_nonneg (x b))
  ⟨a, mUn a, mul_self_pos.mpr ha⟩
lemma B4 {α : Type*} [Fintype α] {x : α → ℚ} : A9 x x = 0 ↔ x = 0 :=
 ⟨fun h => by_contra fun hne => ne_of_gt (B3 hne) h, by rintro rfl; simp [A9]⟩
lemma B5 {n : ℕ} {S : Finset (ℕ × ℕ)}
 (g : GLG (Fin n) ℚ) (x y : TS ℚ n S) :
 A9 (glAct ℚ n S g x) y = A9 x (glAct ℚ n S (A3 g) y) := by
 unfold A9
 change ∑ f, (∑ h, (∏ s, g.val (f s) (h s)) * x h) * y f =
  ∑ h, x h * ∑ f, (∏ s, g.val (f s) (h s)) * y f
 simp_rw [sum_mul, mSm]; rw [sum_comm]; exact sc fun _ _ => sc fun _ _ => by ring
lemma B6 {α : Type*} [Fintype α] (W : Submodule ℚ (α → ℚ)) :
 ∃ (r : ℕ) (e : Fin r → W) (d : Fin r → ℚ), (∀ i, 0 < d i) ∧
  (∀ i j, A9 (e i).1 (e j).1 = if i = j then d i else 0) ∧
  span ℚ (Set.range e) = ⊤ := by
 suffices h : ∀ k : ℕ, ∀ W : Submodule ℚ (α → ℚ), Module.finrank ℚ W = k →
  ∃ (r : ℕ) (e : Fin r → W) (d : Fin r → ℚ), (∀ i, 0 < d i) ∧
   (∀ i j, A9 (e i).1 (e j).1 = if i = j then d i else 0) ∧
   span ℚ (Set.range e) = ⊤ from h _ W rfl
 intro k; induction k with
 | zero =>
  intro W hk
  refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  rw [eq_top_iff]; intro w _
  haveI : Subsingleton W := Module.finrank_zero_iff.mp hk
  rw [Subsingleton.elim w 0]; exact zMm _
 | succ k ih =>
  intro W hk
  haveI : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hk]; exact Nat.succ_pos k)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hv_ne : v.1 ≠ 0 := fun h => hv (sE h)
  have hd0 : 0 < A9 v.1 v.1 := B3 hv_ne
  let W' : Submodule ℚ (α → ℚ) :=
   { carrier := {w | w ∈ W ∧ A9 v.1 w = 0}
     add_mem' := fun ⟨h1, o1⟩ ⟨h2, o2⟩ => ⟨W.add_mem h1 h2, by
      simp [A9, mAd, sAD] at o1 o2 ⊢; linarith⟩
     zero_mem' := ⟨W.zero_mem, by simp [A9]⟩
     smul_mem' := fun c w ⟨hw, ow⟩ => ⟨W.smul_mem c hw, by
      simp only [A9, pSa, sEm] at ow ⊢
      calc ∑ a, v.1 a * (c * w a) = c * ∑ a, v.1 a * w a := by
            rw [mSm]; refine sc fun _ _ => by ring
       _ = 0 := by rw [ow, mZe]⟩ }
  have hle : W' ≤ W := fun _ hw => hw.1
  have hlt : W' < W := lLE hle fun he =>
   ne_of_gt hd0 (by have : v.1 ∈ W' := he.symm ▸ v.2; exact this.2)
  have hfin' : Module.finrank ℚ W' = k := by
   have h1 : Module.finrank ℚ W' < Module.finrank ℚ W := Submodule.finrank_lt_finrank_of_lt hlt
   have hdecomp : ∀ w : W, ∃ (c : ℚ) (w' : W'), w.1 = c • v.1 + w'.1 := fun w => by
    let c := (A9 v.1 v.1)⁻¹ * A9 v.1 w.1
    refine ⟨c, ⟨w.1 - c • v.1, W.sub_mem w.2 (W.smul_mem c v.2), ?_⟩,
     by funext a; simp [Pi.sub_apply, pSa, sEm]⟩
    simp only [A9, Pi.sub_apply, pSa, sEm, mul_sub, sum_sub_distrib]
    have : ∑ a, v.1 a * (c * v.1 a) = c * ∑ a, v.1 a * v.1 a := by
     rw [mSm]; refine sc fun _ _ => by ring
    rw [this]; change A9 v.1 w.1 - (A9 v.1 v.1)⁻¹ * A9 v.1 w.1 * A9 v.1 v.1 = 0
    field_simp [ne_of_gt hd0]; ring
   let φ : W' →ₗ[ℚ] W := Submodule.inclusion hle
   let L : Submodule ℚ W := span ℚ {v}
   have hsup : range φ ⊔ L = ⊤ := by
    rw [eq_top_iff]; intro w _
    obtain ⟨c, w', hw'⟩ := hdecomp w
    rw [show w = φ w' + c • v from sE (by change w.1 = w'.1 + c • v.1; rw [hw', add_comm])]
    exact add_mem _ (mem_sup_left ⟨w', rfl⟩)
     (mem_sup_right (smul_mem _ _ (subset_span (sMS _))))
   have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (range φ) L
   have hinf : range φ ⊓ L = ⊥ := by
    rw [eq_bot_iff]; rintro w ⟨⟨w', rfl⟩, hwL⟩
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hwL
    have h0 : c * A9 v.1 v.1 = 0 := by
     have := w'.2.2; rw [show w'.1 = c • v.1 from cA Subtype.val hc.symm] at this
     simpa [A9, mSm, mul_left_comm, mU] using this
    have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hd0)
    have hwc : w'.1 = c • v.1 := cA Subtype.val hc.symm
    exact sE (by change w'.1 = 0; rw [hwc, hc0, zero_smul])
   have hdimL : Module.finrank ℚ L = 1 := finrank_span_singleton hv
   have hdimR : Module.finrank ℚ (range φ) = Module.finrank ℚ W' :=
    (ofInjective φ (Submodule.inclusion_injective hle)).finrank_eq.symm
   rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hdimL, hdimR, hk] at hdim_sum; omega
  obtain ⟨r, e, d, hd, horth, hsp⟩ := ih W' hfin'
  let e' : Fin (r + 1) → W := Fin.cons v (fun i => ⟨(e i).1, hle (e i).2⟩)
  let d' : Fin (r + 1) → ℚ := Fin.cons (A9 v.1 v.1) d
  refine ⟨r + 1, e', d', ?_, ?_, ?_⟩
  · intro i; refine Fin.cases hd0 hd i
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (by simp [e', d']) (fun j' => by
       simp only [e', Fin.cons_zero, Fin.cons_succ, iN (Fin.succ_ne_zero j').symm]
       exact (e j').2.2) j
    · refine Fin.cases (by
       simp only [e', Fin.cons_zero, Fin.cons_succ, iN (Fin.succ_ne_zero i')]
       rw [B1]; exact (e i').2.2) (fun j' => by
       simpa [e', d', Fin.succ_inj] using horth i' j') j
  · rw [eq_top_iff]; intro w _
    let c := (A9 v.1 v.1)⁻¹ * A9 v.1 w.1
    let w' : W' := ⟨w.1 - c • v.1, W.sub_mem w.2 (W.smul_mem c v.2), by
     simp only [A9, Pi.sub_apply, pSa, sEm, mul_sub, sum_sub_distrib]
     have : ∑ a, v.1 a * (c * v.1 a) = c * ∑ a, v.1 a * v.1 a := by
      rw [mSm]; refine sc fun _ _ => by ring
     rw [this]; change A9 v.1 w.1 - (A9 v.1 v.1)⁻¹ * A9 v.1 w.1 * A9 v.1 v.1 = 0
     field_simp [ne_of_gt hd0]; ring⟩
    have hw'_mem : (⟨w'.1, hle w'.2⟩ : W) ∈ span ℚ (Set.range e') := by
     have h1 : w' ∈ span ℚ (Set.range e) := hsp ▸ mem_top
     refine span_induction (fun x hx => ?_) (zMm _)
      (fun _ _ _ _ => add_mem _) (fun a _ _ => smul_mem _ a) h1
     obtain ⟨i, rfl⟩ := hx
     exact subset_span ⟨i.succ, rfl⟩
    have heq : w = c • e' 0 + ⟨w'.1, hle w'.2⟩ := sE (by
     change w.1 = c • v.1 + (w.1 - c • v.1); abel)
    rw [heq]; exact add_mem _ (smul_mem _ c (subset_span ⟨0, rfl⟩)) hw'_mem
lemma B7 {α : Type*} [Fintype α] {W : Submodule ℚ (α → ℚ)}
 {r : ℕ} {e : Fin r → W} {d : Fin r → ℚ}
 (hd : ∀ i, 0 < d i)
 (horth : ∀ i j, A9 (e i).1 (e j).1 = if i = j then d i else 0)
 (hsp : span ℚ (Set.range e) = ⊤) (w : W) :
 w.1 = ∑ i : Fin r, ((d i)⁻¹ * A9 (e i).1 w.1) • (e i).1 := by
 have hw : w ∈ span ℚ (Set.range e) := hsp ▸ mem_top
 refine span_induction (p := fun x _ =>
  x.1 = ∑ i : Fin r, ((d i)⁻¹ * A9 (e i).1 x.1) • (e i).1)
  (fun x hx => by
   obtain ⟨j, rfl⟩ := hx
   rw [sSu j]
   · rw [horth j j, iP rfl, inv_mul_cancel₀ (ne_of_gt (hd j)), one_smul]
   · intro i _ hne; rw [horth i j, iN hne, mZe, zero_smul]
   · intro hm; exact absurd (mUn _) hm)
  (by simp [A9])
  (fun a b _ _ ha hb => by
   have hd_add : ∀ i, A9 (e i).1 (a.1 + b.1) = A9 (e i).1 a.1 + A9 (e i).1 b.1 :=
    fun i => by simp [A9, mAd, sAD]
   change a.1 + b.1 = ∑ i, ((d i)⁻¹ * A9 (e i).1 (a.1 + b.1)) • (e i).1
   conv_lhs => rw [ha, hb]
   rw [← sAD]
   exact sc fun i _ => by rw [hd_add, mAd, add_smul])
  (fun c a _ ha => by
   have hd_smul : ∀ i, A9 (e i).1 (c • a.1) = c * A9 (e i).1 a.1 := fun i => by
    simp only [A9, pSa, sEm, mSm]; exact sc fun _ _ => by ring
   change c • a.1 = ∑ i, ((d i)⁻¹ * A9 (e i).1 (c • a.1)) • (e i).1
   conv_lhs => rw [ha]
   rw [smul_sum]
   exact sc fun i _ => by rw [hd_smul, sSS]; congr 1; ring)
  hw
lemma B8 (n : ℕ) (lam : YD)
 {r : ℕ} {e : Fin r → SM ℚ n lam} {d : Fin r → ℚ}
 (hd : ∀ i, 0 < d i)
 (horth : ∀ i j, A9 (e i).1 (e j).1 = if i = j then d i else 0)
 (hsp : span ℚ (Set.range e) = ⊤)
 (g : GLG (Fin n) ℚ)
 (f₁ f₂ : lam.cells → Fin n) :
 ∑ i : Fin r, (d i)⁻¹ * glAct ℚ n lam.cells g (e i).1 f₁ * gDA ℚ n lam.cells g (e i).1 f₂ =
 ∑ i : Fin r, (d i)⁻¹ * (e i).1 f₁ * (e i).1 f₂ := by
 let A : Matrix (Fin r) (Fin r) ℚ := fun j i => (d j)⁻¹ * A9 (e j).1 (glAct ℚ n lam.cells g (e i).1)
 let B : Matrix (Fin r) (Fin r) ℚ := fun k i => (d k)⁻¹ * A9 (e k).1 (gDA ℚ n lam.cells g (e i).1)
 have hact_A : ∀ i, glAct ℚ n lam.cells g (e i).1 = ∑ j, A j i • (e j).1 := fun i =>
  B7 hd horth hsp ⟨_, A0 n lam g (e i).2⟩
 have hact_B : ∀ i, gDA ℚ n lam.cells g (e i).1 = ∑ k, B k i • (e k).1 := fun i =>
  B7 hd horth hsp ⟨_, A1 n lam g (e i).2⟩
 let N : Matrix (Fin r) (Fin r) ℚ := fun j k => (d k)⁻¹ * d j * B j k
 have hMN : Aᵀ * N = 1 := by
  ext i k
  have hinv := o8 n lam.cells g (e i).1 (e k).1
  have hsum : A9 (glAct ℚ n lam.cells g (e i).1) (gDA ℚ n lam.cells g (e k).1) =
   ∑ j, d j * A j i * B j k := by
   rw [hact_A i, hact_B k]
   have h1 : ∀ j, A9 ((e j).1) (∑ l, B l k • (e l).1) = d j * B j k := fun j => by
    simp only [A9, Finset.sum_apply, pSa, sEm, mSm]; rw [sum_comm]
    have : ∑ l, B l k * A9 (e j).1 (e l).1 = d j * B j k := by
     rw [sSu j]
     · rw [horth j j, iP rfl]; ring
     · intro l _ hne; rw [horth j l, iN hne.symm, mZe]
     · intro hm; exact absurd (mUn _) hm
    rw [← this]
    exact sc fun l _ => by rw [A9, mSm]; exact sc fun _ _ => by ring
   simp only [A9, Finset.sum_apply, pSa, sEm, sum_mul]; rw [sum_comm]
   exact sc fun j _ => by
    have := h1 j; unfold A9 at this
    have hsum_eq : ∑ a, A j i * (e j).1 a * ∑ l, B l k * (e l).1 a =
     A j i * ∑ a, (e j).1 a * ∑ l, B l k * (e l).1 a := by
     rw [mSm]; exact sc fun _ _ => by ring
    rw [hsum_eq, show (∑ a, (e j).1 a * ∑ l, B l k * (e l).1 a) = d j * B j k by
     simpa [Finset.sum_apply, pSa, sEm] using this]; ring
  have hdot_eq : A9 (glAct ℚ n lam.cells g (e i).1) (gDA ℚ n lam.cells g (e k).1) =
   if i = k then d i else 0 := by rw [← horth i k]; exact hinv
  rw [hsum] at hdot_eq; change ∑ j, A j i * ((d k)⁻¹ * d j * B j k) = if i = k then 1 else 0
  have : ∑ j, A j i * ((d k)⁻¹ * d j * B j k) = (d k)⁻¹ * ∑ j, d j * A j i * B j k := by
   rw [mSm]; exact sc fun _ _ => by ring
  rw [this, hdot_eq]; split_ifs with h
  · subst h; exact inv_mul_cancel₀ (ne_of_gt (hd i))
  · exact mZe _
 have hNM : N * Aᵀ = 1 := by
  have hsurj : fS (toLin' Aᵀ) := fun y =>
   ⟨toLin' N y, by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hMN, Matrix.toLin'_one]; rfl⟩
  have hinj : Function.Injective (toLin' Aᵀ) :=
   (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
  ext a b
  have h := cG (hinj (show toLin' Aᵀ (toLin' N (toLin' Aᵀ (pSg b 1))) = toLin' Aᵀ (pSg b 1) by
   rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hMN,
    Matrix.toLin'_one]; rfl)) a
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
   pSA, mul_ite, mO, mZe, sum_ite_eq', mUn,
   ↓reduceIte] at h
  exact h
 have horth_AB : ∀ a b : Fin r, ∑ i : Fin r, (d i)⁻¹ * A b i * B a i =
  if a = b then (d a)⁻¹ else 0 := fun a b => by
  have h := cG (cG hNM a) b
  change ∑ i, (d i)⁻¹ * d a * B a i * A b i = if a = b then 1 else 0 at h
  have h' := cA ((d a)⁻¹ * ·) h
  have hl : (d a)⁻¹ * ∑ i, (d i)⁻¹ * d a * B a i * A b i = ∑ i, (d i)⁻¹ * A b i * B a i := by
   rw [mSm]; refine sc fun i _ => ?_
   have hda := ne_of_gt (hd a); field_simp [hda]
  rw [hl] at h'; rw [h']; split_ifs <;> simp
 calc ∑ i, (d i)⁻¹ * glAct ℚ n lam.cells g (e i).1 f₁ * gDA ℚ n lam.cells g (e i).1 f₂
   = ∑ i, (d i)⁻¹ * (∑ b, A b i * (e b).1 f₁) * (∑ a, B a i * (e a).1 f₂) := by
       refine sc fun i _ => by rw [hact_A i, hact_B i]; simp [Finset.sum_apply, sEm]
  _ = ∑ b, ∑ a, (∑ i, (d i)⁻¹ * A b i * B a i) * ((e b).1 f₁ * (e a).1 f₂) := by
       trans ∑ i, ∑ b, ∑ a, ((d i)⁻¹ * A b i * B a i) * ((e b).1 f₁ * (e a).1 f₂)
       · refine sc fun i _ => ?_
         simp_rw [mSm, sum_mul]; rw [sum_comm]; exact sc fun b _ => sc fun a _ => by ring
       · rw [sum_comm]
         refine sc fun b _ => ?_
         rw [sum_comm]; exact sc fun a _ => (sum_mul _ _ _).symm
  _ = ∑ a, (d a)⁻¹ * (e a).1 f₁ * (e a).1 f₂ := by
       rw [sum_comm]
       refine sc fun a _ => ?_
       rw [sSu a]
       · rw [horth_AB a a, iP rfl]; ring
       · intro b _ hne; rw [horth_AB a b, iN hne.symm, zM]
       · intro hm; exact absurd (mUn _) hm
lemma B9 {ι : Type*} [Fintype ι] {n : ℕ} {S : Finset (ℕ × ℕ)}
 (U : Submodule ℚ (ι → TS ℚ n S))
 (hinv : ∀ (g : GLG (Fin n) ℚ) (u : ι → TS ℚ n S), u ∈ U → (fun i => glAct ℚ n S g (u i)) ∈ U) :
 ∃ P : (ι → TS ℚ n S) →ₗ[ℚ] (ι → TS ℚ n S), (∀ u, P u ∈ U) ∧ (∀ u ∈ U, P u = u) ∧
  (∀ (g : GLG (Fin n) ℚ) (u : ι → TS ℚ n S),
   P (fun i => glAct ℚ n S g (u i)) = fun i => glAct ℚ n S g (P u i)) := by
 let ip (u v : ι → TS ℚ n S) : ℚ := ∑ i : ι, A9 (u i) (v i)
 have hip_pos : ∀ {u}, u ≠ 0 → 0 < ip u u := fun {u} hne => by
  have hex : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  exact sum_pos' (fun j _ => B2 _) ⟨i, mUn i, B3 hi⟩
 let Uperp : Submodule ℚ (ι → TS ℚ n S) :=
  { carrier := {w | ∀ u ∈ U, ip u w = 0}
    add_mem' := fun h1 h2 u hu => by
     simp [ip, A9, mAd, sAD] at h1 h2 ⊢
     have := h1 u hu; have := h2 u hu; linarith
    zero_mem' := fun _ _ => by simp [ip, A9]
    smul_mem' := fun c w hw u hu => by
     have : ip u (c • w) = c * ip u w := by
      simp only [ip, A9, pSa, sEm, mSm]; exact sc fun _ _ => sc fun _ _ => by ring
     rw [this, hw u hu, mZe] }
 have hperp_inv : ∀ (g : GLG (Fin n) ℚ) w,
  w ∈ Uperp → (fun i => glAct ℚ n S g (w i)) ∈ Uperp := fun g w hw u hu => by
  have htr : ip u (fun i => glAct ℚ n S g (w i)) = ip (fun i => glAct ℚ n S (A3 g) (u i)) w :=
   sc fun i _ => by rw [B1, B5, B1]
  rw [htr]; exact hw _ (hinv (A3 g) u hu)
 have hinf : U ⊓ Uperp = ⊥ := by
  rw [eq_bot_iff]; rintro u ⟨hu, hup⟩
  by_contra hne
  exact ne_of_gt (hip_pos hne) (hup u hu)
 let e : (ι → TS ℚ n S) ≃ (ι × (S → Fin n) → ℚ) :=
  { toFun := fun u p => u p.1 p.2
    invFun := fun f i s => f (i, s)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
 have hsup : U ⊔ Uperp = ⊤ := by
  let U' : Submodule ℚ (ι × (S → Fin n) → ℚ) :=
   { carrier := e '' (U : Set _)
     add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, U.add_mem ha hb, rfl⟩
     zero_mem' := ⟨0, U.zero_mem, rfl⟩
     smul_mem' := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨c • a, U.smul_mem c ha, rfl⟩ }
  obtain ⟨r, b, d, hd, horth, hsp⟩ := B6 U'
  rw [eq_top_iff]; intro w _
  let pw : ι → TS ℚ n S := ∑ j : Fin r, ((d j)⁻¹ * A9 (b j).1 (e w)) • e.symm (b j).1
  have hpw_mem : pw ∈ U := sum_mem _ fun j _ =>
   smul_mem _ _ (by obtain ⟨u, hu, heu⟩ := (b j).2; simpa [← heu] using hu)
  have hdiff_mem : w - pw ∈ Uperp := fun u hu => by
   have hu' : (⟨e u, ⟨u, hu, rfl⟩⟩ : U') ∈ span ℚ (Set.range b) := hsp ▸ mem_top
   have hdot_eq : ∀ x y, ip x y = A9 (e x) (e y) := fun x y => by simp [ip, A9, sum_prod_type, e]
   rw [hdot_eq]
   have hb_orth : ∀ j : Fin r, A9 (b j).1 (e (w - pw)) = 0 := fun j => by
    have : e (w - pw) = e w - ∑ k : Fin r, ((d k)⁻¹ * A9 (b k).1 (e w)) • (b k).1 := by
     ext ⟨i, s⟩; change w i s - pw i s = _; simp [pw, Finset.sum_apply, pSa, sEm, e]
    rw [this]
    have hlin : A9 (b j).1 (e w - ∑ k : Fin r, ((d k)⁻¹ * A9 (b k).1 (e w)) • (b k).1) =
     A9 (b j).1 (e w) - ∑ k : Fin r, ((d k)⁻¹ * A9 (b k).1 (e w)) * A9 (b j).1 (b k).1 := by
     simp only [A9, Pi.sub_apply, Finset.sum_apply, pSa, sEm, mul_sub, sum_sub_distrib, mSm]
     congr 1; rw [sum_comm]; exact sc fun _ _ => sc fun _ _ => by ring
    rw [hlin, sSu j]
    · rw [horth j j, iP rfl]; field_simp [ne_of_gt (hd j)]; ring
    · intro k _ hne; rw [horth j k, iN hne.symm, mZe]
    · intro hm; exact absurd (mUn _) hm
   refine span_induction (p := fun x _ => A9 x.1 (e (w - pw)) = 0)
    (fun x hx => by obtain ⟨j, rfl⟩ := hx; exact hb_orth j)
    (by simp [A9])
    (fun x y _ _ hx hy => by
     change A9 (x.1 + y.1) (e (w - pw)) = 0
     have : A9 (x.1 + y.1) (e (w - pw)) = A9 x.1 (e (w - pw)) + A9 y.1 (e (w - pw)) := by
      simp [A9, aMl, sAD]
     rw [this, hx, hy, add_zero])
    (fun c x _ hx => by
     change A9 (c • x.1) (e (w - pw)) = 0
     have : A9 (c • x.1) (e (w - pw)) = c * A9 x.1 (e (w - pw)) := by
      simp only [A9, pSa, sEm, mSm]; exact sc fun _ _ => by ring
     rw [this, hx, mZe]) hu'
  rw [show w = pw + (w - pw) by abel]
  exact add_mem _ (mem_sup_left hpw_mem) (mem_sup_right hdiff_mem)
 have huniq : ∀ x : ι → TS ℚ n S, ∃! u : ι → TS ℚ n S, u ∈ U ∧ x - u ∈ Uperp := fun x => by
  have hx : x ∈ U ⊔ Uperp := hsup ▸ mem_top
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨u, ⟨hu, by simpa using hw⟩, fun u' ⟨hu', hw'⟩ => ?_⟩
  have hm : u' - u ∈ U ⊓ Uperp := ⟨U.sub_mem hu' hu, by
   have : u' - u = (u + w - u) - (u + w - u') := by abel
   rw [this]; exact Uperp.sub_mem (by simpa using hw) hw'⟩
  exact sEZ.mp ((mem_bot _).mp (hinf ▸ hm))
 refine ⟨{
  toFun := fun x => Cc (huniq x)
  map_add' := fun x y => by
   have hx := (Cs (huniq x)).1
   have hy := (Cs (huniq y)).1
   exact ((Cs (huniq (x + y))).2 _
    ⟨U.add_mem hx.1 hy.1, by
     rw [show x + y - (Cc (huniq x) + Cc (huniq y)) =
      (x - Cc (huniq x)) + (y - Cc (huniq y)) by abel]
     exact Uperp.add_mem hx.2 hy.2⟩).symm
  map_smul' := fun c x => by
   have hx := (Cs (huniq x)).1
   exact ((Cs (huniq (c • x))).2 _
    ⟨U.smul_mem c hx.1, by
     rw [show c • x - c • Cc (huniq x) = c • (x - Cc (huniq x)) by rw [smul_sub]]
     exact Uperp.smul_mem c hx.2⟩).symm },
  fun x => (Cs (huniq x)).1.1,
  fun x hx => ((Cs (huniq x)).2 x ⟨hx, by simpa using Uperp.zero_mem⟩).symm,
  fun g x => by
   have hx := (Cs (huniq x)).1
   exact ((Cs (huniq (fun i => glAct ℚ n S g (x i)))).2 _
    ⟨hinv g _ hx.1, by
     have : (fun i => glAct ℚ n S g (x i)) -
      (fun i => glAct ℚ n S g (Cc (huniq x) i)) =
      fun i => glAct ℚ n S g ((x - Cc (huniq x)) i) := by
      funext i s; change glAct ℚ n S g (x i) s - glAct ℚ n S g _ s = _
      rw [← Pi.sub_apply, ← map_sub]; rfl
     rw [this]; exact hperp_inv g _ hx.2⟩).symm⟩
theorem C0 {K : Type*} [Field K] [CharZero K]
 (n : ℕ) (S : Finset (ℕ × ℕ))
 (φ : TS K n S →ₗ[K] TS K n S)
 (hφ : ∀ g : GLG (Fin n) K, φ.comp (glAct K n S g) = (glAct K n S g).comp φ) :
 ∃ z : PA K S, φ = rA K n S z := by
 classical
 let eS : S ≃ Fin S.card := equivFinOfCardEq (card_coe S)
 let algEq : PA K S ≃ₐ[K] SA K S.card := mapDomainAlgEquiv' K (pE eS)
 haveI : IsSemisimpleRing (SA K S.card) := w0 K S.card
 letI : Module (PA K S) (TS K n S) :=
  { smul := fun z v => rA K n S z v
    one_smul := fun v => by
     change rA K n S (single 1 1) v = v
     funext f; rw [rAs]; simp
    mul_smul := fun z1 z2 v => by
     change rA K n S (z1 * z2) v = rA K n S z1 (rA K n S z2 v)
     rw [rEp, o3]; rfl
    smul_zero := fun z => mZ _
    smul_add := fun z u v => mA _ u v
    add_smul := fun z1 z2 v => by
     change rA K n S (z1 + z2) v = _
     rw [rEp, n9]; rfl
    zero_smul := fun v => by
     have h0 : rA K n S 0 = 0 := by change (0 : EP S →₀ K).sum _ = 0; simp
     change rA K n S 0 v = 0; simp [h0] }
 haveI : IsSemisimpleRing (PA K S) := RingEquiv.isSemisimpleRing algEq.symm.toRingEquiv
 let B := oVS K (TS K n S)
 let N := (S → Fin n)
 let w : N → TS K n S := fun f => pSg f 1
 let U : Submodule (PA K S) (N → TS K n S) := span (PA K S) {w}
 obtain ⟨W, hUW⟩ := ComplementedLattice.exists_isCompl U
 let projU : (N → TS K n S) →ₗ[PA K S] (N → TS K n S) := U.subtype.comp (U.projectionOnto W hUW)
 have hproj_comm : ∀ i j : N,
  let πij : TS K n S →ₗ[K] TS K n S :=
   { toFun := fun v => projU (pSg j v) i
     map_add' := fun a b => by
      have : pSg j (a + b) = (pSg j a : N → TS K n S) + pSg j b := by
       funext k s; by_cases h : k = j <;> simp [h]
      rw [this, mA]; rfl
     map_smul' := fun c a => by
      have : pSg j (c • a) = (algebraMap K (PA K S) c) • (pSg j a : N → TS K n S) := by
       funext k s; by_cases h : k = j
       · subst h; simp only [Pi.single_eq_same, pSa]
         change c • a s = rA K n S (single 1 c) a s
         rw [rAs]; simp [sEm]
       · simp [Pi.single_eq_of_ne h]
      rw [this, projU.map_smul]
      change rA K n S (single 1 c) (projU (pSg j a) i) = c • projU (pSg j a) i
      funext s; rw [rAs]; simp [sEm] }
  πij ∈ span K (Set.range fun g : GLG (Fin n) K =>
   n0 K n S g.val) := fun i j => by
  dsimp only; rw [P6.n1]; intro σ T f
  have hsm : (fun (h : S → Fin n) => T (h ∘ σ)) = (single σ (1 : K) : PA K S) • T := by
   change _ = rA K n S (single σ 1) T
   funext h; rw [rAs]; simp
  rw [hsm]
  have hps : pSg j ((single σ (1 : K) : PA K S) • T) =
   (single σ (1 : K) : PA K S) • (pSg j T : N → TS K n S) := by
   funext k s; by_cases h : k = j <;> simp [h]
  dsimp only [coe_mk, AddHom.coe_mk]; rw [hps, projU.map_smul]
  change rA K n S (single σ 1) (projU (pSg j T) i) f = _
  rw [rAs]; simp
 have hφ_comm_span : ∀ F ∈ span K (Set.range fun g : GLG (Fin n) K =>
  n0 K n S g.val), φ.comp F = F.comp φ := fun F hF =>
  span_induction (fun _ ⟨g, hg⟩ => by rw [← hg]; exact hφ g)
   (by simp)
   (fun a b _ _ ha hb => by simp [comp_add, add_comp, ha, hb])
   (fun c a _ ha => by simp [comp_smul, smul_comp, ha]) hF
 have hφw_eq : (fun i : N => φ (w i)) = projU (fun i : N => φ (w i)) := by
  have hdecomp : ∀ v : N → TS K n S, v = ∑ j : N, pSg j (v j) := fun v => by
   funext k s; simp only [Finset.sum_apply, pSA]; rw [sSu k]
   · simp
   · intro j _ hj; rw [iN hj.symm]; rfl
   · intro hm; exact absurd (mUn _) hm
  have hw_fix : projU w = w := by
   have hw_mem : w ∈ U := subset_span (sMS _)
   exact cA Subtype.val (Submodule.projectionOnto_apply_left hUW ⟨w, hw_mem⟩)
  funext i
  calc φ (w i) = φ (projU w i) := by rw [hw_fix]
   _ = φ (∑ j : N, projU (pSg j (w j)) i) := by
        congr 1; conv_lhs => rw [hdecomp w]; simp [mSu, Finset.sum_apply]
   _ = ∑ j : N, φ (projU (pSg j (w j)) i) := mSu φ _ _
   _ = ∑ j : N, projU (pSg j (φ (w j))) i := sc fun j _ =>
        cA (fun F => F (w j)) (hφ_comm_span _ (hproj_comm i j))
   _ = projU (fun k => φ (w k)) i := by
        conv_rhs => rw [hdecomp (fun k => φ (w k))]; simp [mSu, Finset.sum_apply]
 have hmemU : (fun i : N => φ (w i)) ∈ U := by rw [hφw_eq]; exact (U.projectionOnto W hUW _).2
 obtain ⟨z, hz⟩ := mem_span_singleton.mp hmemU
 refine ⟨z, lmE fun T => ?_⟩
 have hT : T = ∑ f : N, T f • w f := by
  funext g; simp only [w, Finset.sum_apply, pSa, sEm, pSA]; rw [sSu g]
  · simp
  · intro f _ hf; rw [iN hf.symm, mZe]
  · intro hm; exact absurd (mUn _) hm
 rw [hT, mSu, mSu]
 exact sc fun f _ => by rw [mX, mX]; congr 1; exact (cG hz f).symm
lemma C3 {K : Type*} [CommRing K] (n : ℕ) (μ : YD)
 (hlen : μ.colLen 0 ≤ n) :
 let T0 : μ.cells → Fin n := fun c =>
  ⟨c.1.1, lLL (μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (zero_le _) c.2)) hlen⟩
 rA K n μ.cells (aE K μ.cells * bE K μ.cells) (pSg T0 1) T0 = ((rF μ.cells).card : K) := by
 intro T0; rw [q7, q8, P1.aE, P1.bE, sum_mul]; simp_rw [mSm, sMs, oM]
 have hsum : ∀ (s : Finset (EP μ.cells)) (g : EP μ.cells → PA K μ.cells),
  rA K n μ.cells (∑ x ∈ s, g x) (pSg T0 1) T0 =
  ∑ x ∈ s, rA K n μ.cells (g x) (pSg T0 1) T0 := fun s g => by
  induction s using Finset.induction_on with
  | empty => simp [rAz]
  | insert a s ha ih =>
   rw [sum_insert ha, rAa, LinearMap.add_apply, Pi.add_apply, ih, sum_insert ha]
 rw [hsum]
 calc ∑ σ ∈ rF μ.cells,
     rA K n μ.cells (∑ τ ∈ cF μ.cells,
    single (σ * τ) ((psg τ : ℤ) : K)) (pSg T0 1) T0
   = ∑ σ ∈ rF μ.cells, (1 : K) := by
       refine sc fun σ hσ => ?_
       rw [hsum, sSu (1 : EP μ.cells)]
       · rw [mO, rAs]
         have hTσ : T0 ∘ σ = T0 := by funext c; exact Fin.ext (mRF.mp hσ c)
         simp [hTσ, pSg]
       · intro τ hτ hne
         rw [rAs]
         have hneq : T0 ∘ (σ * τ) ≠ T0 := fun he => hne (by
          apply eqE; intro c
          have h1 : ((σ (τ c)).1).1 = c.1.1 := cA Fin.val (cG he c)
          have h2 : ((σ (τ c)).1).1 = (τ c).1.1 := mRF.mp hσ (τ c)
          have h3 : (τ c).1.2 = c.1.2 := mCF.mp hτ c
          exact sE (Prod.ext (h2.symm.trans h1) h3))
         have hne_val : T0 ∘ ⇑(σ * τ) ≠ T0 := hneq
         change ((psg τ : ℤ) : K) * pSg (M := fun _ => K) T0 (1 : K) (T0 ∘ ⇑(σ * τ)) = 0
         rw [pSg, Pi.single_eq_of_ne hne_val, mZe]
       · intro hm; exact absurd (mCF.mpr (ColPerm μ.cells).one_mem) hm
  _ = ((rF μ.cells).card : K) := by simp
lemma C4 {K : Type*} [CommRing K] (n : ℕ) (μ : YD)
 (hlen : μ.colLen 0 ≤ n) :
 let T0 : μ.cells → Fin n := fun c =>
  ⟨c.1.1, lLL (μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (zero_le _) c.2)) hlen⟩
 rA K n μ.cells (bE K μ.cells * aE K μ.cells) (pSg T0 1) T0 = ((rF μ.cells).card : K) := by
 intro T0
 have h1 := z8 n μ.cells (aE K μ.cells * bE K μ.cells) (pSg T0 1) (pSg T0 1)
 have hst : pS K (aE K μ.cells * bE K μ.cells) = bE K μ.cells * aE K μ.cells := by
  rw [a6, q7, q8, a8, a9]
 rw [hst] at h1
 have hl : ∑ f, pSg (M := fun _ => K) T0 (1 : K) f *
  rA K n μ.cells (aE K μ.cells * bE K μ.cells) (pSg T0 1) f =
  rA K n μ.cells (aE K μ.cells * bE K μ.cells) (pSg T0 1) T0 := by
  simp [pSA]
 have hr : ∑ f, rA K n μ.cells (bE K μ.cells * aE K μ.cells) (pSg T0 1) f *
  pSg (M := fun _ => K) T0 (1 : K) f =
  rA K n μ.cells (bE K μ.cells * aE K μ.cells) (pSg T0 1) T0 := by
  simp [pSA]
 rw [hl, hr] at h1; exact h1.symm.trans (C3 n μ hlen)
lemma C5 {K : Type*} [Field K] [CharZero K] (n : ℕ) (μ : YD)
 (hlen : μ.colLen 0 ≤ n) (w : PA K μ.cells)
 (hw_mem : (stH K μ.card ⟨μ, rfl⟩ w) ∈ tId (eStd K μ.card ⟨μ, rfl⟩))
 (h0 : rA K n μ.cells w = 0) : w = 0 := by
 let μP : PO μ.card := ⟨μ, rfl⟩
 let sh := stH K μ.card μP
 let J : Submodule (SA K μ.card) (SA K μ.card) :=
  { carrier := {x | x ∈ tId (eStd K μ.card μP) ∧ rA K n μ.cells (sh.symm x) = 0}
    add_mem' := fun ⟨m1, z1⟩ ⟨m2, z2⟩ => ⟨add_mem _ m1 m2, by
     rw [mA, rEp, n9, ← rEp, ← rEp, z1, z2, add_zero]⟩
    zero_mem' := ⟨zMm _, by
     change rA K n μ.cells (sh.symm 0) = 0; rw [mZ]
     change (0 : EP _ →₀ K).sum _ = 0; simp⟩
    smul_mem' := fun r x ⟨mx, zx⟩ => ⟨smul_mem _ r mx, by
     change rA K n μ.cells (sh.symm (r * x)) = 0
     rw [mM, rAm, zx, LinearMap.comp_zero]⟩ }
 have hJr : ∀ x ∈ J, ∀ b : SA K μ.card, x * b ∈ J := fun x ⟨mx, zx⟩ b =>
  ⟨p4 _ x b mx, by
   rw [mM, rAm, zx, LinearMap.zero_comp]⟩
 have hne_top : J ≠ tId (eStd K μ.card μP) := fun heq => by
  have he_mem : eStd K μ.card μP ∈ J := by
   rw [heq]
   have h3 : eStd K μ.card μP * eStd K μ.card μP * eStd K μ.card μP = eStd K μ.card μP := by
    rw [eId, eId]
   have hmem := p3
    (eStd K μ.card μP) (eStd K μ.card μP) (eStd K μ.card μP)
   rwa [h3] at hmem
  have hdiag := cG (cA coe he_mem.2)
  have hba : rA K n μ.cells (bE K μ.cells * aE K μ.cells) = 0 := by
   have hc := (Cs (r8 (K := K) μ)).1
   have h1 : sh.symm (eStd K μ.card μP) =
    (Cc (r8 (K := K) μ))⁻¹ • (bE K μ.cells * aE K μ.cells) := by
    rw [eStd, v8, mX, AlgEquiv.symm_apply_apply]
   have hhe := he_mem.2
   rw [h1, rEp, o0, ← rEp] at hhe; exact (smul_eq_zero.mp hhe).resolve_left (inv_ne_zero hc)
  let T0 : μ.cells → Fin n := fun c =>
   ⟨c.1.1, lLL (μ.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (zero_le _) c.2)) hlen⟩
  have h0' := cG (cA coe hba) (pSg T0 1)
  have hval := C4 (K := K) n μ hlen
  dsimp only at hval; rw [h0'] at hval
  have hne : ((rF μ.cells).card : K) ≠ 0 :=
   cast_ne_zero.mpr (card_ne_zero.mpr ⟨1, mRF.mpr (RowPerm μ.cells).one_mem⟩)
  exact hne (by simpa using hval.symm)
 have hbot : J = ⊥ := by
  by_contra hnb
  exact hne_top ((x4 K μ.card).2.2.2 μP J hJr (fun _ hx => hx.1) hnb)
 have hmemJ : sh w ∈ J := ⟨hw_mem, by simpa [sh] using h0⟩
 have hzero : sh w = 0 := (mem_bot _).mp (hbot ▸ hmemJ)
 exact sh.injective (by simpa using hzero)
lemma abM {K : Type*} [Field K] [CharZero K] (μ : YD) :
 stH K μ.card ⟨μ, rfl⟩ (aE K μ.cells * bE K μ.cells) ∈ tId (eStd K μ.card ⟨μ, rfl⟩) := by
 let μP : PO μ.card := ⟨μ, rfl⟩
 obtain ⟨h, hh_ne, hh_sq⟩ := r9 (K := K) μ
 have hrel : aE K μ.cells * (bE K μ.cells * aE K μ.cells) * bE K μ.cells =
  h • (aE K μ.cells * bE K μ.cells) := by
  calc aE K μ.cells * (bE K μ.cells * aE K μ.cells) * bE K μ.cells
    = (aE K μ.cells * bE K μ.cells) * (aE K μ.cells * bE K μ.cells) := by simp only [mU]
   _ = h • (aE K μ.cells * bE K μ.cells) := hh_sq
 have hmem := p3 (eStd K μ.card μP)
  (stH K μ.card μP (aE K μ.cells)) (stH K μ.card μP (bE K μ.cells))
 have hc := (Cs (r8 (K := K) μ)).1
 have hsm : stH K μ.card μP (aE K μ.cells) * eStd K μ.card μP * stH K μ.card μP (bE K μ.cells) =
  ((Cc (r8 (K := K) μ))⁻¹ * h) •
   stH K μ.card μP (aE K μ.cells * bE K μ.cells) := by
  unfold eStd v8; rw [mSC, sMA, ← mM, ← mM, hrel, mX, sSS]
 rw [hsm] at hmem
 have := smul_mem (tId (eStd K μ.card μP))
  (algebraMap K (SA K μ.card) ((Cc (r8 (K := K) μ))⁻¹ * h)⁻¹)
  hmem
 rw [aMS, sSS, inv_mul_cancel₀ (mul_ne_zero (inv_ne_zero hc) hh_ne), one_smul] at this; exact this
lemma opMap_surj_of_orth_bot (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (hM_bot : ∀ ξ, ξ ∈ SkM ℚ n ν lam →
  (∀ u : pPt ℚ n ν lam, A9 ξ (opMap ℚ n ν lam hsub u.1).1 = 0) → ξ = 0)
 (η : SkM ℚ n ν lam) :
 ∃ u : pPt ℚ n ν lam, opMap ℚ n ν lam hsub u.1 = η := by
 classical
 let R : Submodule ℚ (TS ℚ n (ν.cells \ lam.cells)) := Submodule.map (SkM ℚ n ν lam).subtype
   (range ((opMap ℚ n ν lam hsub).comp (pPt ℚ n ν lam).subtype))
 have hS_le : SkM ℚ n ν lam ≤ R := by
  intro ξ hξ
  by_contra hnot
  obtain ⟨r, b, d, hd, horth, hsp⟩ := B6 (R ⊓ SkM ℚ n ν lam)
  let proj := ∑ i : Fin r, ((d i)⁻¹ * A9 (b i).1 ξ) • (b i).1
  have hdiff_s : ξ - proj ∈ SkM ℚ n ν lam := sub_mem _ hξ
   (sum_mem _ fun i _ => smul_mem _ _ (b i).2.2)
  have hdiff_o : ∀ u : pPt ℚ n ν lam, A9 (ξ - proj) (opMap ℚ n ν lam hsub u.1).1 = 0 := fun u => by
    have hu_mem : (⟨(opMap ℚ n ν lam hsub u.1).1, ⟨opMap ℚ n ν lam hsub u.1, ⟨u, rfl⟩, rfl⟩,
     (opMap ℚ n ν lam hsub u.1).2⟩ :
     ↥(R ⊓ SkM ℚ n ν lam)) ∈ span ℚ (Set.range b) :=
     hsp ▸ mem_top
    rw [B1]
    have hb0 : ∀ i : Fin r, A9 (b i).1 (ξ - proj) = 0 := fun i => by
     have : A9 (b i).1 (ξ - proj) = A9 (b i).1 ξ -
      ∑ j : Fin r, ((d j)⁻¹ * A9 (b j).1 ξ) * A9 (b i).1 (b j).1 := by
      simp only [proj, A9, Pi.sub_apply, Finset.sum_apply, pSa, sEm, mul_sub, sum_sub_distrib, mSm]
      congr 1; rw [sum_comm]; exact sc fun _ _ => sc fun _ _ => by ring
     rw [this, sSu i]
     · rw [horth i i, iP rfl]; field_simp [ne_of_gt (hd i)]; ring
     · intro j _ hne; rw [horth i j, iN hne.symm, mZe]
     · intro hm; exact absurd (mUn _) hm
    refine span_induction (p := fun x _ => A9 x.1 (ξ - proj) = 0)
     (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact hb0 i)
     (by simp [A9])
     (fun x y _ _ hx hy => by
      have : A9 (x.1 + y.1) (ξ - proj) = A9 x.1 (ξ - proj) + A9 y.1 (ξ - proj) := by
       simp [A9, aMl, sAD]
      change A9 (x.1 + y.1) (ξ - proj) = 0
      rw [this, hx, hy, add_zero])
     (fun c x _ hx => by
      have : A9 (c • x.1) (ξ - proj) = c * A9 x.1 (ξ - proj) := by
       simp only [A9, pSa, sEm, mSm]; exact sc fun _ _ => by ring
      change A9 (c • x.1) (ξ - proj) = 0
      rw [this, hx, mZe]) hu_mem
  have h0 : ξ - proj = 0 := hM_bot (ξ - proj) hdiff_s hdiff_o
  exact hnot (sEZ.mp h0 ▸ sum_mem _ fun i _ => smul_mem _ _ (b i).2.1)
 obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hS_le η.2
 exact ⟨u, sE hu⟩
theorem opMap_surj_Q (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (hlen : ν.colLen 0 ≤ n) (η : SkM ℚ n ν lam) :
 ∃ u : pPt ℚ n ν lam, opMap ℚ n ν lam hsub u.1 = η := by
 classical
 let M : Submodule ℚ (TS ℚ n (ν.cells \ lam.cells)) :=
  { carrier := {ξ | ξ ∈ SkM ℚ n ν lam ∧ ∀ u : pPt ℚ n ν lam, A9 ξ (opMap ℚ n ν lam hsub u.1).1 = 0}
    add_mem' := fun {a b} ⟨h1, o1⟩ ⟨h2, o2⟩ => ⟨add_mem _ h1 h2, fun u => by
     have : A9 (a + b) (opMap ℚ n ν lam hsub u.1).1 =
      A9 a (opMap ℚ n ν lam hsub u.1).1 + A9 b (opMap ℚ n ν lam hsub u.1).1 := by
      simp [A9, aMl, sAD]
     rw [this, o1 u, o2 u, add_zero]⟩
    zero_mem' := ⟨zMm _, fun _ => by simp [A9]⟩
    smul_mem' := fun c ξ ⟨hξ, oξ⟩ => ⟨smul_mem _ c hξ, fun u => by
     have : A9 (c • ξ) (opMap ℚ n ν lam hsub u.1).1 = c * A9 ξ (opMap ℚ n ν lam hsub u.1).1 := by
      simp only [A9, pSa, sEm, mSm]; exact sc fun _ _ => by ring
     rw [this, oξ u, mZe]⟩ }
 have hM_eq_bot : M = ⊥ := by
  obtain ⟨r, e, d, hd, horth, hsp⟩ := B6 (SM ℚ n lam)
  have hM_gl : ∀ (g : GLG (Fin n) ℚ) ξ,
   ξ ∈ M → glAct ℚ n (ν.cells \ lam.cells) g ξ ∈ M := fun g ξ ⟨hξ, oξ⟩ => by
   refine ⟨?_, fun u => ?_⟩
   · rw [r7] at hξ ⊢; obtain ⟨T, rfl⟩ := hξ
     exact ⟨glAct ℚ n _ g T, (cG (cA coe
      (o6 n _ g _)) T).symm⟩
   · rw [B5]
     obtain ⟨v, hv⟩ := A8 n ν lam (A3 g) u
     obtain ⟨v', hv'1, hv'2⟩ := opMap_gl_equivariant n ν lam hsub (A3 g) u.1
     have hv_eq : v' = v.1 := A2 ℚ n ν lam (hv'1.trans hv.symm)
     rw [← hv'2, hv_eq]; exact oξ v
  have hMk : ∀ ξ ∈ M, ∀ i : Fin r, rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells)
    (fun f => rA ℚ n (ν.cells \ lam.cells) (aE ℚ (ν.cells \ lam.cells)) ξ
     (f ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
     (e i).1 (f ∘ fun t => ⟨t.1, hsub t.2⟩)) = 0 := by
   intro ξ hξ
   let mkT (ζ : TS ℚ n (ν.cells \ lam.cells)) (y : TS ℚ n lam.cells) :
    TS ℚ n ν.cells :=
    fun f => rA ℚ n (ν.cells \ lam.cells) (aE ℚ (ν.cells \ lam.cells)) ζ
     (f ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
     y (f ∘ fun t => ⟨t.1, hsub t.2⟩)
   let T (z : TS ℚ n (ν.cells \ lam.cells)) (y : TS ℚ n lam.cells) :
    TS ℚ n ν.cells :=
    rA ℚ n ν.cells ((bE ℚ ν.cells * aE ℚ ν.cells) * (aE ℚ ν.cells * bE ℚ ν.cells)) (mkT z y)
   have hmkS_mem : ∀ ζ i, T ζ (e i).1 ∈ SM ℚ n ν := fun ζ i => by
    rw [r6]
    refine ⟨rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells) (mkT ζ (e i).1), ?_⟩
    exact (cG (cA coe (rAm (K := ℚ) n ν.cells
     (bE ℚ ν.cells * aE ℚ ν.cells) (aE ℚ ν.cells * bE ℚ ν.cells)))
     (mkT ζ (e i).1)).symm
   let mkS (ζ : TS ℚ n (ν.cells \ lam.cells)) (i : Fin r) : SM ℚ n ν := ⟨T ζ (e i).1, hmkS_mem ζ i⟩
   let mkU (ζ : TS ℚ n (ν.cells \ lam.cells)) : SM ℚ n ν ⊗[ℚ] SM ℚ n lam :=
    ∑ i : Fin r, (d i)⁻¹ • (mkS ζ i ⊗ₜ[ℚ] e i)
   have hmkU_gl : ∀ (g : GLG (Fin n) ℚ) ζ, q5 ℚ n ν lam g (q6 ℚ n ν lam (mkU ζ)) =
    q6 ℚ n ν lam (mkU (glAct ℚ n (ν.cells \ lam.cells) g ζ)) := by
    intro g ζ
    have hT_gl : ∀ z y, glAct ℚ n ν.cells g (T z y) =
     T (glAct ℚ n (ν.cells \ lam.cells) g z) (glAct ℚ n lam.cells g y) := fun z y => by
     dsimp only [T, mkT]
     have h1 : glAct ℚ n ν.cells g (T z y) = rA ℚ n ν.cells ((bE ℚ ν.cells * aE ℚ ν.cells) *
       (aE ℚ ν.cells * bE ℚ ν.cells)) (glAct ℚ n ν.cells g (mkT z y)) :=
      cG (cA coe (o6 n ν.cells g
       ((bE ℚ ν.cells * aE ℚ ν.cells) * (aE ℚ ν.cells * bE ℚ ν.cells))))
       (mkT z y)
     have h2 := cG (cA coe (o6 n _ g
      (aE ℚ (ν.cells \ lam.cells)))) z
     rw [h1]; congr 1; funext f
     have hcomb : ∀ f₁ f₂, glAct ℚ n ν.cells g (mkT z y) (cI hsub f₁ f₂) =
      glAct ℚ n _ g (rA ℚ n _ (aE ℚ _) z) f₁ * glAct ℚ n lam.cells g y f₂ := fun f₁ f₂ => by
      let eqv : ((ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n) × (lam.cells → Fin n) ≃
       (ν.cells → Fin n) :=
       (Equiv.sumArrowEquivProdArrow _ _ (Fin n)).symm.trans
        (arrowCongr (cSp ν lam hsub) (refl (Fin n)))
      change ∑ h : ν.cells → Fin n, (∏ c, g.val (cI hsub f₁ f₂ c) (h c)) * _ =
       (∑ h₁ : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n, (∏ s, g.val (f₁ s) (h₁ s)) * _) *
       (∑ h₂ : lam.cells → Fin n, (∏ t, g.val (f₂ t) (h₂ t)) * _)
      rw [← sum_comp eqv, sum_prod_type, sum_mul]
      refine sc fun h₁ _ => ?_
      rw [mSm]; refine sc fun h₂ _ => ?_
      have hpr : ∏ c : ν.cells, g.val (cI hsub f₁ f₂ c) (cI hsub h₁ h₂ c) =
       (∏ s, g.val (f₁ s) (h₁ s)) * (∏ t, g.val (f₂ t) (h₂ t)) := by
       rw [← prod_comp (cSp ν lam hsub), prod_sum_type]
       congr 1 <;> refine prod_congr rfl fun s _ => ?_ <;>
        simp only [cI, OMA.S_mo_421339.combineIdx, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
         Sum.elim_inr]
      have hc1 : cI hsub h₁ h₂ ∘ (fun s => ⟨s.1, (sD s.2).1⟩) = h₁ :=
       funext fun s => t6 hsub h₁ h₂ s
      have hc2 : cI hsub h₁ h₂ ∘ (fun t => ⟨t.1, hsub t.2⟩) = h₂ :=
       funext fun t => t5 hsub h₁ h₂ t
      change (∏ c, g.val (cI hsub f₁ f₂ c) (cI hsub h₁ h₂ c)) * mkT z y (cI hsub h₁ h₂) = _
      dsimp only [mkT]
      rw [hpr, hc1, hc2]; ring
     have hf_eq : f = cI hsub (f ∘ fun s => ⟨s.1, (sD s.2).1⟩)
      (f ∘ fun t => ⟨t.1, hsub t.2⟩) := funext fun c => by
      by_cases hc : c.1 ∈ lam.cells
      · exact (t5 hsub (f ∘ fun s => ⟨s.1, (sD s.2).1⟩)
         (f ∘ fun t => ⟨t.1, hsub t.2⟩) ⟨c.1, hc⟩).symm
      · exact (t6 hsub (f ∘ fun s => ⟨s.1, (sD s.2).1⟩)
         (f ∘ fun t => ⟨t.1, hsub t.2⟩) ⟨c.1, sI ⟨c.2, hc⟩⟩).symm
     conv_lhs => rw [hf_eq]
     rw [hcomb]; exact cA (· * _) (cG h2 _)
    have hT_add : ∀ z y1 y2, T z (y1 + y2) = T z y1 + T z y2 := fun z y1 y2 => by
     dsimp only [T]; rw [← mA]; congr 1; ext f; simp [mkT, mAd]
    have hT_smul : ∀ z (c : ℚ) y, T z (c • y) = c • T z y := fun z c y => by
     dsimp only [T]; rw [← mX]; congr 1; ext f; simp [mkT, mul_left_comm, sEm]
    have hT_zero : ∀ z, T z 0 = 0 := fun z => by
     dsimp only [T]
     have hz : mkT z 0 = 0 := funext fun _ => by simp [mkT]
     rw [hz, mZ]
    have hT_sum : ∀ z {α : Type} (s : Finset α) (y : α → TS ℚ n lam.cells),
     T z (∑ a ∈ s, y a) = ∑ a ∈ s, T z (y a) := fun z {α} s y => by
     induction s using Finset.induction_on with
     | empty => exact hT_zero z
     | insert a s ha ih => rw [sum_insert ha, hT_add, ih, sum_insert ha]
    have hcas : ∀ z, ∑ i : Fin r, (d i)⁻¹ • (T z (glAct ℚ n lam.cells g (e i).1) ⊗ₜ[ℚ]
     gDA ℚ n lam.cells g (e i).1) =
     ∑ i : Fin r, (d i)⁻¹ • (T z (e i).1 ⊗ₜ[ℚ] (e i).1) := fun z => by
     have hexp : ∀ y : TS ℚ n lam.cells, y = ∑ f, y f • pSg f (1 : ℚ) :=
      fun y => by ext f; simp [pSA]
     have hrew : ∀ (u v : Fin r → TS ℚ n lam.cells), ∑ i : Fin r, (d i)⁻¹ • (T z (u i) ⊗ₜ[ℚ] v i) =
      ∑ f₁, ∑ f₂, (∑ i : Fin r, (d i)⁻¹ * u i f₁ * v i f₂) •
       (T z (pSg f₁ 1) ⊗ₜ[ℚ] pSg f₂ 1) := fun u v => by
      trans ∑ i, ∑ f₁, ∑ f₂, ((d i)⁻¹ * u i f₁ * v i f₂) •
       (T z (pSg f₁ 1) ⊗ₜ[ℚ] pSg f₂ 1)
      · refine sc fun i _ => ?_
        have hu := hexp (u i); have hv := hexp (v i)
        rw [show T z (u i) = ∑ f₁, u i f₁ • T z (pSg f₁ 1) by
         let g1 : (lam.cells → Fin n) → TS ℚ n lam.cells :=
          fun f₁ => u i f₁ • pSg (M := fun _ => ℚ) f₁ (1 : ℚ)
         have htmp := hT_sum z univ g1
         rw [← hu] at htmp; rw [htmp]
         exact sc fun _ _ => hT_smul _ _ _]
        conv_lhs => rw [hv]
        simp only [sum_tmul, tmul_sum, smul_tmul', tmul_smul, smul_sum, sSS]; rw [sum_comm]
        exact sc fun f₁ _ => sc fun f₂ _ => by congr 1; ring
      · rw [sum_comm]
        refine sc fun f₁ _ => ?_
        rw [sum_comm]; exact sc fun f₂ _ => by rw [sum_smul]
     rw [hrew, hrew]
     exact sc fun f₁ _ => sc fun f₂ _ => by congr 1; exact B8 n lam hd horth hsp g f₁ f₂
    simp only [mkU, mkS, mSu, mX, q6, q5, map_tmul, Submodule.coe_sum, coe_smul_of_tower]
    calc ∑ i : Fin r, (d i)⁻¹ • (glAct ℚ n ν.cells g (T ζ (e i).1) ⊗ₜ[ℚ]
      gDA ℚ n lam.cells g (e i).1)
      = ∑ i : Fin r, (d i)⁻¹ • (T (glAct ℚ n _ g ζ) (glAct ℚ n lam.cells g (e i).1) ⊗ₜ[ℚ]
       gDA ℚ n lam.cells g (e i).1) :=
       sc fun i _ => by rw [hT_gl]
     _ = ∑ i : Fin r, (d i)⁻¹ • (T (glAct ℚ n _ g ζ) (e i).1 ⊗ₜ[ℚ] (e i).1) :=
      hcas _
   have hmkS_zero : ∀ i, mkS 0 i = 0 := fun i => sE (by
    change T 0 (e i).1 = 0
    have hz : mkT 0 (e i).1 = 0 := funext fun _ => by simp [mkT, mZ]
    dsimp only [T]; rw [hz, mZ])
   have hmkS_add : ∀ z1 z2 i, mkS (z1 + z2) i = mkS z1 i + mkS z2 i := fun z1 z2 i =>
    sE (by
     change T (z1 + z2) (e i).1 = T z1 (e i).1 + T z2 (e i).1
     dsimp only [T]; rw [← mA]; congr 1; funext f; simp [mkT, mA, aMl])
   have hmkS_smul : ∀ (c : ℚ) z0 i, mkS (c • z0) i = c • mkS z0 i := fun c z0 i =>
    sE (by
     change T (c • z0) (e i).1 = c • T z0 (e i).1
     dsimp only [T]; rw [← mX]; congr 1; funext f; simp [mkT, mX, sEm, mU])
   have hmkU_poly : ∀ ζ, mkU ζ ∈ pPt ℚ n ν lam := fun ζ φ => by
    let p : MvPolynomial (Fin n × Fin n) ℚ := ∑ f₁ : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n,
     ∑ h₁ : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n,
      C (ζ h₁ * φ (q6 ℚ n ν lam (mkU (pSg f₁ 1)))) *
       ∏ s : (ν.cells \ lam.cells : Finset (ℕ × ℕ)), X (f₁ s, h₁ s)
    refine ⟨p, fun g => ?_⟩
    rw [hmkU_gl g ζ]
    have hlin : ∀ z, mkU z = ∑ f₁, z f₁ • mkU (pSg f₁ 1) := fun z => by
     have hadd : ∀ z1 z2, mkU (z1 + z2) = mkU z1 + mkU z2 := fun z1 z2 => by
      simp only [mkU, ← sAD, ← smul_add, ← add_tmul, hmkS_add]
     have hsmul : ∀ (c : ℚ) z0, mkU (c • z0) = c • mkU z0 := fun c z0 => by
      simp only [mkU, smul_sum]
      exact sc fun i _ => by
       have hst : (c • mkS z0 i) ⊗ₜ[ℚ] e i = c • (mkS z0 i ⊗ₜ[ℚ] e i) :=
        smul_tmul' c (mkS z0 i) (e i)
       rw [hmkS_smul, hst, smul_comm]
     have hsum : ∀ (s : Finset ((ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n))
      (gf : _ → TS ℚ n (ν.cells \ lam.cells)), mkU (∑ f₁ ∈ s, gf f₁) = ∑ f₁ ∈ s, mkU (gf f₁) :=
      fun s gf => by induction s using Finset.induction_on with
       | empty =>
        simp only [sum_empty, mkU, hmkS_zero, zero_tmul, smul_zero, sum_const_zero]
       | insert a s ha ih => rw [sum_insert ha, hadd, ih, sum_insert ha]
     rw [show z = ∑ f₁, z f₁ • pSg (M := fun _ => ℚ) f₁ (1 : ℚ) by ext f; simp [pSA], hsum]
     refine sc fun f₁ _ => ?_
     simp only [Finset.sum_apply, pSa, sEm, pSA, mul_ite, mO, mZe, sum_ite_eq, mUn, ↓reduceIte]
     exact hsmul (z f₁) (pSg (M := fun _ => ℚ) f₁ (1 : ℚ))
    rw [hlin (glAct ℚ n _ g ζ)]; simp only [mSu, mX, sEm, p, eval_C, mM, map_prod, eval_X]
    refine sc fun f₁ _ => ?_
    change (∑ h₁, (∏ s, g.val (f₁ s) (h₁ s)) * ζ h₁) * _ = _
    rw [sum_mul]; exact sc fun h₁ _ => by ring
   have hsum0 := hξ.2 ⟨mkU ξ, hmkU_poly ξ⟩
   have hss_i : ∀ i : Fin r, A9 ξ (opMap ℚ n ν lam hsub (mkS ξ i ⊗ₜ[ℚ] e i)).1 =
    A9 (rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells) (mkT ξ (e i).1))
     (rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells) (mkT ξ (e i).1)) := fun i => by
    rw [show A9 ξ _ = ∑ f₁, ξ f₁ * (opMap ℚ n ν lam hsub (mkS ξ i ⊗ₜ[ℚ] e i)).1 f₁ from rfl,
     pOE n ν lam hsub ξ (mkS ξ i) (e i)]
    have h := z8 n ν.cells (bE ℚ ν.cells * aE ℚ ν.cells)
     (mkT ξ (e i).1)
     (rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells) (mkT ξ (e i).1))
    have hst : pS ℚ (bE ℚ ν.cells * aE ℚ ν.cells) = aE ℚ ν.cells * bE ℚ ν.cells := by
     rw [a6, q7, q8, a8, a9]
    rw [hst] at h
    have hm := cG (cA coe (rAm (K := ℚ) n ν.cells
     (bE ℚ ν.cells * aE ℚ ν.cells) (aE ℚ ν.cells * bE ℚ ν.cells)))
     (mkT ξ (e i).1)
    change ∑ f, mkT ξ (e i).1 f * T ξ (e i).1 f = _
    dsimp only [T]; rw [hm]; exact h
   have hss : A9 ξ (opMap ℚ n ν lam hsub (mkU ξ)).1 = ∑ i : Fin r, (d i)⁻¹ * A9
     (rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells) (mkT ξ (e i).1))
     (rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells) (mkT ξ (e i).1)) := by
    simp only [mkU, mSu, mX, Submodule.coe_sum, coe_smul_of_tower]
    calc A9 ξ (∑ i, (d i)⁻¹ • (opMap ℚ n ν lam hsub (mkS ξ i ⊗ₜ[ℚ] e i)).1)
      = ∑ i, (d i)⁻¹ * A9 ξ (opMap ℚ n ν lam hsub (mkS ξ i ⊗ₜ[ℚ] e i)).1 := by
          simp only [A9, Finset.sum_apply, pSa, sEm, mSm]; rw [sum_comm]
          exact sc fun a _ => sc fun i _ => by ring
     _ = _ := sc fun i _ => by rw [hss_i i]
   rw [hss] at hsum0; intro i
   have hterm : (d i)⁻¹ * A9 _ _ = 0 := (sum_eq_zero_iff_of_nonneg fun j _ =>
     mul_nonneg (inv_nonneg.mpr (le_of_lt (hd j))) (B2 _)).mp hsum0 i (mUn i)
   exact B4.mp ((mul_eq_zero.mp hterm).resolve_left (inv_ne_zero (ne_of_gt (hd i))))
  let U : Submodule ℚ (Unit → TS ℚ n (ν.cells \ lam.cells)) :=
   { carrier := {w | rA ℚ n (ν.cells \ lam.cells)
      (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells)) (w ()) ∈ M}
     add_mem' := fun h1 h2 => by simpa [mA] using M.add_mem h1 h2
     zero_mem' := by simpa [mZ] using M.zero_mem
     smul_mem' := fun c w hw => by simpa [mX] using M.smul_mem c hw }
  obtain ⟨P, hPU, hPfix, hPgl⟩ := B9 U fun g w hw => by
   change rA ℚ n _ _ (glAct ℚ n _ g (w ())) ∈ M
   have := cG (cA coe (o6 n _ g
    (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells)))) (w ())
   rw [show rA ℚ n _ _ (glAct ℚ n _ g (w ())) = glAct ℚ n _ g (rA ℚ n _ _ (w ())) from this.symm]
   exact hM_gl g _ hw
  let P0 : TS ℚ n (ν.cells \ lam.cells) →ₗ[ℚ] TS ℚ n (ν.cells \ lam.cells) :=
   { toFun := fun w => P (fun _ => w) ()
     map_add' := fun a b => cG (P.map_add (fun _ => a) (fun _ => b)) ()
     map_smul' := fun c a => cG (P.map_smul c (fun _ => a)) () }
  obtain ⟨z, hz⟩ := C0 n (ν.cells \ lam.cells) P0 fun g =>
   lmE fun w => cG (hPgl g (fun _ => w)) ()
  have hkill : rA ℚ n ν.cells
   (aE ℚ ν.cells * bE ℚ ν.cells * eRA ℚ hsub (bE ℚ lam.cells * aE ℚ lam.cells) *
    eLA ℚ hsub (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells) * z)) = 0 := by
   have hcomb_eq := t4 (K := ℚ) n hsub
   refine lmE fun T => ?_
   have hT : T = ∑ f : ν.cells → Fin n, T f • pSg f (1 : ℚ) := by ext g; simp [pSA]
   rw [hT, mSu]
   refine sEz fun f _ => ?_
   rw [mX, smul_eq_zero]; right
   let fSk : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n := f ∘ fun s => ⟨s.1, (sD s.2).1⟩
   let fLam : lam.cells → Fin n := f ∘ fun t => ⟨t.1, hsub t.2⟩
   have hsing : pSg (M := fun _ => ℚ) f (1 : ℚ) = fun g : ν.cells → Fin n =>
     (pSg (M := fun _ => ℚ) fSk (1 : ℚ)) (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
     (pSg (M := fun _ => ℚ) fLam (1 : ℚ)) (g ∘ fun t => ⟨t.1, hsub t.2⟩) := by
    ext g; simp only [pSA]
    by_cases hg : g = f
    · subst hg; simp [fSk, fLam]
    · rw [iN hg]
      by_contra hne
      have h1 : g ∘ (fun s : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) => ⟨s.1, (sD s.2).1⟩) = fSk :=
       by
       by_contra hc; simp [hc] at hne
      have h2 : g ∘ (fun t : lam.cells => ⟨t.1, hsub t.2⟩) = fLam := by
       by_contra hc; simp [hc] at hne
      exact hg (funext fun c => by
       by_cases hc : c.1 ∈ lam.cells
       · exact cG h2 ⟨c.1, hc⟩
       · exact cG h1 ⟨c.1, sI ⟨c.2, hc⟩⟩)
   rw [hsing, mU (aE ℚ ν.cells * bE ℚ ν.cells), rAm, LinearMap.comp_apply]; rw [hcomb_eq]
   let w1 : TS ℚ n (ν.cells \ lam.cells) := pSg (f ∘ fun s => ⟨s.1, (sD s.2).1⟩) 1
   let w2 : TS ℚ n lam.cells := pSg (f ∘ fun t => ⟨t.1, hsub t.2⟩) 1
   have hξ_mem : rA ℚ n (ν.cells \ lam.cells)
    (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells) * z) w1 ∈ M := by
    have hP0_mem : P0 w1 ∈ {x | rA ℚ n _ (aE ℚ _ * bE ℚ _) x ∈ M} := hPU (fun _ => w1)
    rw [hz] at hP0_mem; change rA ℚ n _ (aE ℚ _ * bE ℚ _) (rA ℚ n _ z w1) ∈ M at hP0_mem
    rwa [rEp, o3, ← rEp]
   set ξ := rA ℚ n (ν.cells \ lam.cells)
    (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells) * z) w1
   have haξ : ((rF (ν.cells \ lam.cells)).card : ℚ)⁻¹ •
    rA ℚ n (ν.cells \ lam.cells) (aE ℚ (ν.cells \ lam.cells)) ξ = ξ := by
    have hne : ((rF (ν.cells \ lam.cells)).card : ℚ) ≠ 0 := cast_ne_zero.mpr (card_ne_zero.mpr
      ⟨1, mRF.mpr (RowPerm _).one_mem⟩)
    have hcomp := rAm (K := ℚ) n (ν.cells \ lam.cells)
     (aE ℚ (ν.cells \ lam.cells))
     (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells) * z)
    have h1 := cG (cA coe hcomp) w1
    simp only [LinearMap.comp_apply] at h1
    have he : aE ℚ (ν.cells \ lam.cells) *
     (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells) * z) =
     ((rF (ν.cells \ lam.cells)).card : ℚ) •
      (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells) * z) := by
     rw [← mU, ← mU, aElem_mul_aElem', sMA, sMA]
    dsimp only [ξ]; rw [← h1, he, rAx, LinearMap.smul_apply, sSS, inv_mul_cancel₀ hne, one_smul]
   have hy_mem : (⟨rA ℚ n lam.cells (bE ℚ lam.cells * aE ℚ lam.cells) w2,
    Eq.mpr (cA (· ∈ _) rfl) (by
     have hsr := r6 ℚ n lam
     exact hsr ▸ ⟨w2, rfl⟩)⟩ : SM ℚ n lam) ∈
    span ℚ (Set.range e) := hsp ▸ mem_top
   rw [← haξ]
   have hpull : rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells)
    (fun g : ν.cells → Fin n =>
     (((rF (ν.cells \ lam.cells)).card : ℚ)⁻¹ •
      rA ℚ n _ (aE ℚ _) ξ) (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
     rA ℚ n lam.cells (bE ℚ lam.cells * aE ℚ lam.cells) w2
      (g ∘ fun t => ⟨t.1, hsub t.2⟩)) =
    ((rF (ν.cells \ lam.cells)).card : ℚ)⁻¹ •
     rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells)
      (fun g : ν.cells → Fin n =>
       rA ℚ n _ (aE ℚ _) ξ (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
       rA ℚ n lam.cells (bE ℚ lam.cells * aE ℚ lam.cells) w2
        (g ∘ fun t => ⟨t.1, hsub t.2⟩)) := by
    conv_rhs => rw [← mX]
    exact cA (rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells))
     (funext fun g => by simp only [pSa, sEm, mU])
   rw [hpull, smul_eq_zero]; right
   refine span_induction (p := fun y _ =>
    rA ℚ n ν.cells (aE ℚ ν.cells * bE ℚ ν.cells)
     (fun g : ν.cells → Fin n =>
      rA ℚ n _ (aE ℚ _) ξ (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
      y.1 (g ∘ fun t => ⟨t.1, hsub t.2⟩)) = 0)
    (fun y hy => by obtain ⟨i, rfl⟩ := hy; exact hMk ξ hξ_mem i)
    (by rw [show (fun g : ν.cells → Fin n => _ * (0 : SM ℚ n lam).1 _) = 0 by ext; simp, mZ])
    (fun a b _ _ ha hb => by
     have hadd : (fun g : ν.cells → Fin n =>
      rA ℚ n _ (aE ℚ _) ξ (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
       (a + b).1 (g ∘ fun t => ⟨t.1, hsub t.2⟩)) =
      (fun g => rA ℚ n _ (aE ℚ _) ξ (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
       a.1 (g ∘ fun t => ⟨t.1, hsub t.2⟩)) +
      (fun g => rA ℚ n _ (aE ℚ _) ξ (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
       b.1 (g ∘ fun t => ⟨t.1, hsub t.2⟩)) :=
      funext fun g => mAd _ _ _
     rw [hadd, mA, ha, hb, add_zero])
    (fun c a _ ha => by
     have hsm : (fun g : ν.cells → Fin n =>
      rA ℚ n _ (aE ℚ _) ξ (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
       (c • a).1 (g ∘ fun t => ⟨t.1, hsub t.2⟩)) =
      c • (fun g => rA ℚ n _ (aE ℚ _) ξ (g ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
       a.1 (g ∘ fun t => ⟨t.1, hsub t.2⟩)) :=
      funext fun g => by change _ * (c * _) = c * (_ * _); ring
     rw [hsm, mX, ha, smul_zero]) hy_mem
  have h0_alg : aE ℚ ν.cells * bE ℚ ν.cells * eRA ℚ hsub (bE ℚ lam.cells * aE ℚ lam.cells) *
   eLA ℚ hsub (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells) * z) = 0 := by
   apply C5 n ν hlen _ ?_ hkill
   have hmem := p4 (eStd ℚ ν.card ⟨ν, rfl⟩) _
    (stH ℚ ν.card ⟨ν, rfl⟩ (eRA ℚ hsub (bE ℚ lam.cells * aE ℚ lam.cells) *
     eLA ℚ hsub (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells) * z)))
    (abM (K := ℚ) ν)
   rw [← mM, ← mU] at hmem; exact hmem
  have hsk0 : aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells) * z = 0 := sEi hsub z h0_alg
  rw [eq_bot_iff]; intro ξ hξ
  obtain ⟨w, hw⟩ := (r7 ℚ n ν lam ▸ hξ.1 :
   ξ ∈ range (rA ℚ n (ν.cells \ lam.cells) (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \
    lam.cells))))
  have hwU : (fun _ : Unit => w) ∈ U := by change rA ℚ n (ν.cells \ lam.cells) (aE ℚ (ν.cells \
   lam.cells) * bE ℚ (ν.cells \ lam.cells)) w ∈ M; rwa [hw]
  have hPw : P0 w = w := cG (hPfix _ hwU) ()
  rw [← hw, ← hPw, hz]; change (rA ℚ n _ (aE ℚ _ * bE ℚ _)).comp (rA ℚ n _ z) w = 0
  rw [rEp, rEp, ← o3, ← rEp, hsk0]
  have h0 : rA ℚ n (ν.cells \ lam.cells) 0 = 0 := by change (0 : EP _ →₀ ℚ).sum _ = 0; simp
  simp [h0]
 exact opMap_surj_of_orth_bot n ν lam hsub
  (fun ξ hξ ho => (mem_bot ℚ).mp (hM_eq_bot ▸ (show ξ ∈ M from ⟨hξ, ho⟩))) η
section DimBoundAndBaseChange
lemma C6 {α : Type*} [Fintype α] (c : ℚ) (x y : α → ℚ) :
 A9 x (c • y) = c * A9 x y := by
 simp only [A9, pSa, sEm, mSm]; exact sc fun _ _ => by ring
lemma C7 {α : Type*} [Fintype α] (x y1 y2 : α → ℚ) :
 A9 x (y1 + y2) = A9 x y1 + A9 x y2 := by
 simp [A9, mAd, sAD]
def C8 (n : ℕ) (ν lam : YD) (y : TS ℚ n lam.cells) :
 SM ℚ n ν ⊗[ℚ] SM ℚ n lam →ₗ[ℚ] TS ℚ n ν.cells :=
 lift
  { toFun := fun s =>
     { toFun := fun t => A9 t.1 y • rA ℚ n ν.cells (aE ℚ ν.cells) s.1
       map_add' := fun t1 t2 => by
        change A9 (t1.1 + t2.1) y • _ = _; rw [B1 (t1.1 + t2.1), C7, B1 y, B1 y, add_smul]
       map_smul' := fun c t => by
        change A9 (c • t.1) y • _ = c • (A9 t.1 y • _)
        rw [B1, C6, B1, sSS] }
    map_add' := fun s1 s2 => lmE fun t => by simp [mA, smul_add]
    map_smul' := fun c s => lmE fun t => by
     change A9 t.1 y • rA ℚ n ν.cells (aE ℚ ν.cells) (c • s.1) =
      c • (A9 t.1 y • rA ℚ n ν.cells (aE ℚ ν.cells) s.1)
     rw [mX, smul_comm] }
lemma C9 (n : ℕ) (ν lam : YD) (e : PA ℚ lam.cells)
 (w2 : TS ℚ n lam.cells) (u : SM ℚ n ν ⊗[ℚ] SM ℚ n lam) :
 C8 n ν lam (rA ℚ n lam.cells e w2) u =
 ∑ h2, w2 h2 • C8 n ν lam (rA ℚ n lam.cells e (pSg h2 1)) u := by
 have h2w : w2 = ∑ h2, w2 h2 • pSg (M := fun _ => ℚ) h2 (1 : ℚ) := funext fun c => by
  rw [Finset.sum_apply, sSu c]
  · simp [Pi.single_eq_same]
  · intro h _ hne; simp [Pi.single_eq_of_ne hne.symm]
  · intro hm; exact absurd (mUn _) hm
 induction u using TensorProduct.induction_on with
 | zero =>
  rw [mZ]; exact (sEz fun _ _ => by rw [mZ, smul_zero]).symm
 | add a b ha hb =>
  rw [mA, ha, hb, ← sAD]; exact sc fun _ _ => by rw [mA, smul_add]
 | tmul s t =>
  have hdot : A9 t.1 (rA ℚ n lam.cells e w2) =
   ∑ h2, w2 h2 * A9 t.1 (rA ℚ n lam.cells e (pSg h2 1)) := by
   conv_lhs => rw [h2w]
   simp only [mSu, mX, A9, Finset.sum_apply, pSa, sEm, mSm]; rw [sum_comm]
   exact sc fun _ _ => sc fun _ _ => by ring
  change A9 t.1 _ • rA ℚ n ν.cells (aE ℚ ν.cells) s.1 =
   ∑ h2, w2 h2 • (A9 t.1 _ • rA ℚ n ν.cells (aE ℚ ν.cells) s.1)
  rw [hdot, sum_smul]; exact sc fun _ _ => (sSS _ _ _).symm
lemma D0 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (e : PA ℚ lam.cells)
 (g : TS ℚ n (ν.cells \ lam.cells) →ₗ[ℚ] (SM ℚ n ν ⊗[ℚ] SM ℚ n lam))
 (w1 : TS ℚ n (ν.cells \ lam.cells)) (w2 : TS ℚ n lam.cells) :
 ∑ h1, ∑ h2, (w1 (cI hsub h1 h2 ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
  w2 (cI hsub h1 h2 ∘ fun t => ⟨t.1, hsub t.2⟩)) •
   C8 n ν lam (rA ℚ n lam.cells e (pSg h2 1)) (g (pSg h1 1)) =
 C8 n ν lam (rA ℚ n lam.cells e w2) (g w1) := by
 have h1w : w1 = ∑ h1, w1 h1 • pSg (M := fun _ => ℚ) h1 (1 : ℚ) := funext fun c => by
  rw [Finset.sum_apply, sSu c]
  · simp [Pi.single_eq_same]
  · intro h _ hne; simp [Pi.single_eq_of_ne hne.symm]
  · intro hm; exact absurd (mUn _) hm
 conv_rhs => rw [h1w, mSu, mSu]
 refine sc fun h1 _ => ?_
 rw [mX, mX, C9 n ν lam e w2, smul_sum]
 refine sc fun h2 _ => ?_
 rw [sSS]; congr 1; congr 1
 · exact cA w1 (funext fun s => t6 hsub h1 h2 s)
 · exact cA w2 (funext fun t => t5 hsub h1 h2 t)
lemma D1 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (g : GLG (Fin n) ℚ)
 (f1 : (ν.cells \ lam.cells : Finset (ℕ × ℕ)) → Fin n) (f2 : lam.cells → Fin n) :
 glAct ℚ n ν.cells g (pSg (cI hsub f1 f2) 1) =
 fun c => glAct ℚ n (ν.cells \ lam.cells) g (pSg f1 1)
  (c ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
  glAct ℚ n lam.cells g (pSg f2 1) (c ∘ fun t => ⟨t.1, hsub t.2⟩) := funext fun c => by
 change ∑ h, (∏ z, g.val (c z) (h z)) * pSg (M := fun _ => ℚ) (cI hsub f1 f2) (1 : ℚ) h =
  (∑ h1, _ * pSg (M := fun _ => ℚ) f1 (1 : ℚ) h1) * (∑ h2, _ * pSg (M := fun _ => ℚ) f2 (1 : ℚ) h2)
 rw [sSu (cI hsub f1 f2), sSu f1, sSu f2]
 · simp only [Pi.single_eq_same, mO]
   rw [← prod_comp (cSp ν lam hsub), prod_sum_type]; congr 1
   · exact prod_congr rfl fun s _ => by
      simp only [cI, OMA.S_mo_421339.combineIdx, OMA.S_mo_421339.cellSplit, comp_apply,
       Equiv.symm_apply_apply, Sum.elim_inl]
      rfl
   · exact prod_congr rfl fun t _ => by
      simp only [cI, OMA.S_mo_421339.combineIdx, OMA.S_mo_421339.cellSplit, comp_apply,
       Equiv.symm_apply_apply, Sum.elim_inr]
      rfl
 · intro _ _ h; rw [pSg, Pi.single_eq_of_ne h, mZe]
 · intro h; exact absurd (mUn _) h
 · intro _ _ h; rw [pSg, Pi.single_eq_of_ne h, mZe]
 · intro h; exact absurd (mUn _) h
 · intro _ _ h; rw [pSg, Pi.single_eq_of_ne h, mZe]
 · intro h; exact absurd (mUn _) h
lemma D2 (n : ℕ) (ν lam : YD)
 (g : GLG (Fin n) ℚ) (e : PA ℚ lam.cells)
 (u1 u2 : SM ℚ n ν ⊗[ℚ] SM ℚ n lam)
 (hfg : q6 ℚ n ν lam u1 = q5 ℚ n ν lam g (q6 ℚ n ν lam u2))
 (w2 : TS ℚ n lam.cells) :
 C8 n ν lam (rA ℚ n lam.cells e (glAct ℚ n lam.cells g w2)) u1 =
 glAct ℚ n ν.cells g (C8 n ν lam (rA ℚ n lam.cells e w2) u2) := by
 let gν : SM ℚ n ν →ₗ[ℚ] SM ℚ n ν := ((glAct ℚ n ν.cells g).comp (SM ℚ n ν).subtype).codRestrict _
   (fun s => A0 n ν g s.2)
 let gLam : SM ℚ n lam →ₗ[ℚ] SM ℚ n lam :=
  ((gDA ℚ n lam.cells g).comp (SM ℚ n lam).subtype).codRestrict _
   (fun t => A1 n lam g t.2)
 have hamb : ∀ v : SM ℚ n ν ⊗[ℚ] SM ℚ n lam, q5 ℚ n ν lam g (q6 ℚ n ν lam v) =
  q6 ℚ n ν lam (TensorProduct.map gν gLam v) := fun v => by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mA, mA, mA, mA, ha, hb]
  | tmul _ _ => rfl
 have hu1 : u1 = TensorProduct.map gν gLam u2 := A2 ℚ n ν lam (hfg.trans (hamb u2))
 have hcomm : rA ℚ n lam.cells e (glAct ℚ n lam.cells g w2) =
  glAct ℚ n lam.cells g (rA ℚ n lam.cells e w2) :=
  (cG (cA coe
   (o6 n lam.cells g e)) w2).symm
 rw [hu1, hcomm]
 generalize rA ℚ n lam.cells e w2 = y
 clear hfg hu1 hcomm hamb
 induction u2 using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => rw [mA, mA, mA, mA, ha, hb]
 | tmul s t =>
  simp only [map_tmul, C8, lift.tmul, coe_mk, AddHom.coe_mk, mX]; congr 1
  · rw [B1, B1 t.1 y]; exact o8 n lam.cells g y t.1
  · exact (cG (cA coe
     (o6 n ν.cells g (aE ℚ ν.cells))) s.1).symm
lemma pairNuQ_ψOf_gl (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (e : PA ℚ lam.cells)
 (F : TS ℚ n (ν.cells \ lam.cells) →ₗ[ℚ] (SM ℚ n ν ⊗[ℚ] SM ℚ n lam))
 (g : GLG (Fin n) ℚ)
 (hF : ∀ w, q6 ℚ n ν lam (F (glAct ℚ n (ν.cells \ lam.cells) g w)) =
  q5 ℚ n ν lam g (q6 ℚ n ν lam (F w)))
 (ψ : TS ℚ n ν.cells →ₗ[ℚ] TS ℚ n ν.cells)
 (hψ : ∀ w1 w2, ψ (fun c => w1 (c ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
  w2 (c ∘ fun t => ⟨t.1, hsub t.2⟩)) =
  C8 n ν lam (rA ℚ n lam.cells e w2) (F w1)) :
 ψ.comp (glAct ℚ n ν.cells g) = (glAct ℚ n ν.cells g).comp ψ :=
 lmE fun T => by
  have hbase : ∀ f1 f2, ψ (glAct ℚ n ν.cells g (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1)) =
   glAct ℚ n ν.cells g (ψ (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1)) :=
   fun f1 f2 => by
    have h1 := D1 n ν lam hsub g f1 f2
    have h2 := t7 (K := ℚ) hsub f1 f2
    rw [h1, hψ (glAct ℚ n (ν.cells \ lam.cells) g (pSg f1 1))
     (glAct ℚ n lam.cells g (pSg f2 1)),
     h2, hψ (pSg f1 1) (pSg f2 1)]
    exact D2 n ν lam g e
     (F (glAct ℚ n (ν.cells \ lam.cells) g (pSg f1 1)))
     (F (pSg f1 1)) (hF (pSg f1 1)) (pSg f2 1)
  conv_lhs => rw [t8 hsub T]; simp only [mSu, mX]
  conv_rhs => rw [t8 hsub T]; simp only [mSu, mX]
  exact sc fun f1 _ => sc fun f2 _ => by
   change _ • ψ (glAct ℚ n ν.cells g _) = _ • glAct ℚ n ν.cells g (ψ _); rw [hbase f1 f2]
lemma D3 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (hνc hlc : ℚ) (hν_ne : hνc ≠ 0) (hl_ne : hlc ≠ 0)
 (hν_sq : (aE ℚ ν.cells * bE ℚ ν.cells) * (aE ℚ ν.cells * bE ℚ ν.cells) =
  hνc • (aE ℚ ν.cells * bE ℚ ν.cells))
 (hl_sq : (aE ℚ lam.cells * bE ℚ lam.cells) * (aE ℚ lam.cells * bE ℚ lam.cells) =
  hlc • (aE ℚ lam.cells * bE ℚ lam.cells))
 (F : TS ℚ n (ν.cells \ lam.cells) →ₗ[ℚ] (SM ℚ n ν ⊗[ℚ] SM ℚ n lam))
 (ψ : TS ℚ n ν.cells →ₗ[ℚ] TS ℚ n ν.cells)
 (hψ : ∀ w1 w2, ψ (fun c => w1 (c ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
  w2 (c ∘ fun t => ⟨t.1, hsub t.2⟩)) =
  C8 n ν lam
   (rA ℚ n lam.cells (bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells)) w2)
   (F w1))
 (hψ_gl : ∀ g : GLG (Fin n) ℚ, ψ.comp (glAct ℚ n ν.cells g) = (glAct ℚ n ν.cells g).comp ψ) :
 let aNu := aE ℚ ν.cells * bE ℚ ν.cells
 let aLam := eRA ℚ hsub (aE ℚ lam.cells * bE ℚ lam.cells)
 ∃ za : PA ℚ ν.cells, (∃ r, za = aNu * r * aLam) ∧ rA ℚ n ν.cells za = ψ := by
 intro aNu aLam
 obtain ⟨z, hz⟩ := C0 n ν.cells ψ hψ_gl
 refine ⟨(hνc * hlc)⁻¹ • (aNu * z * aLam), ⟨(hνc * hlc)⁻¹ • z, by
  rw [mSC, sMA]⟩, lmE fun T => ?_⟩
 let eLamB := bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells)
 have hL : ∀ (y : TS ℚ n lam.cells) (u : SM ℚ n ν ⊗[ℚ] SM ℚ n lam),
  rA ℚ n ν.cells aNu (C8 n ν lam y u) = hνc • C8 n ν lam y u := fun y u => by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mA, mA, ha, hb, smul_add]
  | tmul s t =>
   simp only [C8, lift.tmul, coe_mk, AddHom.coe_mk, mX, smul_comm hνc]; congr 1
   have hsm : ∃ w, rA ℚ n ν.cells (bE ℚ ν.cells * aE ℚ ν.cells) w = s.1 :=
    (cA (fun M : Submodule ℚ (TS ℚ n ν.cells) => s.1 ∈ M)
     (r6 ℚ n ν)).mp s.2
   obtain ⟨w, hw⟩ := hsm; rw [← hw]
   change ((rA ℚ n _ aNu).comp ((rA ℚ n _ (aE ℚ ν.cells)).comp
    (rA ℚ n _ (bE ℚ ν.cells * aE ℚ ν.cells)))) w = _
   rw [← rAm, ← rAm, show aNu * (aE ℚ ν.cells * (bE ℚ ν.cells * aE ℚ ν.cells)) =
     hνc • (aE ℚ ν.cells * (bE ℚ ν.cells * aE ℚ ν.cells)) from by
     calc aNu * (aE ℚ ν.cells * (bE ℚ ν.cells * aE ℚ ν.cells))
       = (aNu * aNu) * aE ℚ ν.cells := by simp [aNu, mU]
      _ = (hνc • aNu) * aE ℚ ν.cells := by rw [hν_sq]
      _ = _ := by simp [aNu, sMA, mU],
    rAx, LinearMap.smul_apply, rAm]; rfl
 have hbase : ∀ f1 f2, rA ℚ n ν.cells (aNu * z * aLam)
   (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1) =
  (hνc * hlc) • ψ (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1) := fun f1 f2 => by
  have haR : rA ℚ n ν.cells aLam
   (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1) =
   fun c => pSg (M := fun _ => ℚ) f1 (1 : ℚ)
    (c ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
    rA ℚ n lam.cells (aE ℚ lam.cells * bE ℚ lam.cells)
     (pSg (M := fun _ => ℚ) f2 1) (c ∘ fun t => ⟨t.1, hsub t.2⟩) := by
   rw [t7 (K := ℚ) hsub f1 f2]
   have hre := t4 n hsub (1 : PA ℚ (ν.cells \ lam.cells))
    (aE ℚ lam.cells * bE ℚ lam.cells)
    (pSg (M := fun _ => ℚ) f1 1) (pSg (M := fun _ => ℚ) f2 1)
   simp only [map_one, mO] at hre
   have h1 : rA ℚ n (ν.cells \ lam.cells) (1 : PA ℚ (ν.cells \ lam.cells))
    (pSg (M := fun _ => ℚ) f1 1) = pSg (M := fun _ => ℚ) f1 1 := by
    funext c; change rA ℚ n (ν.cells \ lam.cells) (single 1 1) _ c = _
    rw [rAs]; simp
   rw [h1] at hre; exact hre
  have hψR : ψ (rA ℚ n ν.cells aLam
   (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1)) =
   hlc • ψ (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1) := by
   rw [haR, hψ (pSg f1 1) _, t7 (K := ℚ) hsub f1 f2, hψ (pSg f1 1) (pSg f2 1)]
   have hsq : rA ℚ n lam.cells eLamB
    (rA ℚ n lam.cells (aE ℚ lam.cells * bE ℚ lam.cells)
     (pSg (M := fun _ => ℚ) f2 1)) =
    hlc • rA ℚ n lam.cells eLamB (pSg (M := fun _ => ℚ) f2 1) := by
    change ((rA ℚ n _ eLamB).comp (rA ℚ n _ _)) _ = _
    rw [← rAm, show eLamB * (aE ℚ lam.cells * bE ℚ lam.cells) =
     hlc • eLamB by simp only [eLamB, mU, hl_sq, mSC],
     rAx, LinearMap.smul_apply]
   rw [hsq]
   generalize F (pSg f1 1) = u
   induction u using TensorProduct.induction_on with
   | zero => simp
   | add a b ha hb => rw [mA, mA, ha, hb, smul_add]
   | tmul s t =>
    simp only [C8, lift.tmul, coe_mk, AddHom.coe_mk, C6, sSS, eLamB]
  have hstep1 : rA ℚ n ν.cells (aNu * z * aLam)
   (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1) =
   rA ℚ n ν.cells aNu (rA ℚ n ν.cells (z * aLam)
    (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1)) := by
   rw [show aNu * z * aLam = aNu * (z * aLam) by simp [mU], rAm]; rfl
  have hstep2 : rA ℚ n ν.cells (z * aLam)
   (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1) =
   rA ℚ n ν.cells z (rA ℚ n ν.cells aLam
    (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1)) := by
   rw [rAm]; rfl
  rw [hstep1, hstep2, ← hz, hψR, mX, t7 (K := ℚ) hsub f1 f2, hψ (pSg f1 1) (pSg f2 1),
   hL, sSS, mCm hlc]
 conv_lhs => rw [t8 hsub T]
 conv_rhs => rw [t8 hsub T]
 simp only [mSu, mX, rAx, LinearMap.smul_apply, smul_sum]
 exact sc fun f1 _ => sc fun f2 _ => by
  rw [smul_comm, hbase f1 f2, sSS, sSS, show ((hνc * hlc)⁻¹ * T (cI hsub f1 f2)) * (hνc * hlc) =
    T (cI hsub f1 f2) by field_simp [hν_ne, hl_ne]]
def D4 (n : ℕ) (t : ℚˣ) : GLG (Fin n) ℚ :=
 ⟨t.val • 1, (t⁻¹).val • 1, by simp [Matrix.smul_mul, Matrix.mul_smul, sSS],
  by simp [Matrix.smul_mul, Matrix.mul_smul, sSS]⟩
lemma D5 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (u : pPt ℚ n ν lam)
 (φ : Dual ℚ (TS ℚ n ν.cells ⊗[ℚ] TS ℚ n lam.cells)) :
 ∃ p : MvPolynomial (Fin n × Fin n) ℚ, p.IsHomogeneous (ν.cells \ lam.cells).card ∧
  ∀ g : GLG (Fin n) ℚ, φ (q5 ℚ n ν lam g (q6 ℚ n ν lam u.1)) =
    eval (fun ij => g.val ij.1 ij.2) p := by
 set m := (ν.cells \ lam.cells).card
 obtain ⟨p, hp⟩ := u.2 φ
 refine ⟨homogeneousComponent m p, homogeneousComponent_isHomogeneous m p, fun g => ?_⟩
 let q : Polynomial ℚ := ∑ r ∈ range (p.totalDegree + 1),
   Polynomial.C (eval (fun ij => g.val ij.1 ij.2)
    (homogeneousComponent r p)) * Polynomial.X ^ r -
  Polynomial.C (eval (fun ij => g.val ij.1 ij.2) p) * Polynomial.X ^ m
 have hroot : ∀ t : ℚˣ, q.IsRoot t.val := fun t => by
  change Polynomial.eval t.val q = 0
  simp only [q, Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul,
   Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hgl_sc : ∀ S (x : TS ℚ n S), glAct ℚ n S (D4 n t) x = (t.val ^ S.card) • x :=
   fun S x => funext fun f => by
    change ∑ h, (∏ s : S, (t.val • (1 : Matrix (Fin n) (Fin n) ℚ)) (f s) (h s)) * x h = _
    rw [sSu f]
    · simp [one_apply, prod_const, card_coe]
    · intro h _ hne; obtain ⟨s, hs⟩ : ∃ s : S, f s ≠ h s := by
       by_contra ha; push Not at ha; exact hne (funext fun s => (ha s).symm)
      rw [prod_eq_zero (mUn s) (by simp [one_apply, hs]), zM]
    · intro hm; exact absurd (mUn _) hm
  have hgld_sc : ∀ S (y : TS ℚ n S), gDA ℚ n S (D4 n t) y = ((t⁻¹).val ^ S.card) • y :=
   fun S y => funext fun f => by
    change ∑ h, (∏ s : S, ((t⁻¹).val • (1 : Matrix (Fin n) (Fin n) ℚ)) (h s) (f s)) * y h = _
    rw [sSu f]
    · simp [one_apply, prod_const, card_coe]
    · intro h _ hne; obtain ⟨s, hs⟩ : ∃ s : S, h s ≠ f s := by
       by_contra ha; push Not at ha; exact hne (funext ha)
      rw [prod_eq_zero (mUn s) (by simp [one_apply, hs]), zM]
    · intro hm; exact absurd (mUn _) hm
  have hsm : ∀ w, q5 ℚ n ν lam (D4 n t) w = (t.val ^ m) • w := fun w => by
   induction w using TensorProduct.induction_on with
   | zero => simp
   | add a b ha hb => simp [mA, ha, hb]
   | tmul x y =>
    simp only [q5, ambientAct, map_tmul, hgl_sc, hgld_sc, smul_tmul', tmul_smul, sSS]
    congr 1; have hcard : lam.cells.card + m = ν.cells.card := by
     have := cD hsub; have := card_le_card hsub; omega
    rw [← hcard, pow_add]
    have : (t⁻¹).val ^ lam.cells.card * (t.val ^ lam.cells.card * t.val ^ m) =
     ((t⁻¹).val * t.val) ^ lam.cells.card * t.val ^ m := by rw [mul_pow]; ring
    rw [this]; simp
  have hLHS : ∑ r ∈ range (p.totalDegree + 1), eval (fun ij => g.val ij.1 ij.2)
    (homogeneousComponent r p) * t.val ^ r =
   eval (fun ij => (D4 n t * g).val ij.1 ij.2) p := by
   have hm : (fun ij : Fin n × Fin n => (D4 n t * g).val ij.1 ij.2) =
    t.val • (fun ij => g.val ij.1 ij.2) := by
    funext ⟨i, j⟩; simp [D4, Matrix.smul_mul, sEm]
   rw [hm]
   conv_rhs => rw [← sum_homogeneousComponent p, mSu]
   refine sc fun r _ => ?_
   have hhom := homogeneousComponent_isHomogeneous r p
   simp only [eval_eq']; rw [sum_mul]
   refine sc fun d hd => ?_
   have hdeg : (Finsupp.weight 1) d = r := hhom (mem_support_iff.mp hd)
   have hprod : d.prod (fun ij k => (t.val • fun ij => g.val ij.1 ij.2) ij ^ k) =
    t.val ^ r * d.prod (fun ij k => g.val ij.1 ij.2 ^ k) := by
    calc d.prod (fun ij k => (t.val * g.val ij.1 ij.2) ^ k)
      = d.prod (fun ij k => t.val ^ k * g.val ij.1 ij.2 ^ k) :=
       Finsupp.prod_congr fun ij _ => mul_pow _ _ _
     _ = d.prod (fun _ k => t.val ^ k) * d.prod (fun ij k => g.val ij.1 ij.2 ^ k) :=
      Finsupp.prod_mul
     _ = t.val ^ (d.sum fun _ k => k) * d.prod (fun ij k => g.val ij.1 ij.2 ^ k) := by
          congr 1; simp [Finsupp.prod, Finsupp.sum, prod_pow_eq_pow_sum]
     _ = t.val ^ r * d.prod (fun ij k => g.val ij.1 ij.2 ^ k) := by
          have hsum : (d.sum fun _ k => k) = (Finsupp.weight 1) d := by
           simp [Finsupp.weight_apply, Finsupp.sum]
          rw [hsum, hdeg]
   rw [← Finsupp.prod_fintype d (fun ij k => (t.val • fun ij => g.val ij.1 ij.2) ij ^ k) (fun _ =>
    pow_zero _), ← Finsupp.prod_fintype d (fun ij k => g.val ij.1 ij.2 ^ k) (fun _ => pow_zero _),
    hprod]; ring
  rw [hLHS, ← hp (D4 n t * g), A6, hsm, mX, sEm, hp g, mCm, sub_self]
 have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot _
  (Set.Infinite.mono (s := Set.range (fun t : ℚˣ => t.val))
   (by rintro _ ⟨t, rfl⟩; exact hroot t)
   (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k + 1 : ℕ) : ℚ))
    (fun a b h => Nat.succ.inj (Nat.cast_injective h))
    (fun k => ⟨Units.mk0 ((k + 1 : ℕ) : ℚ) (by positivity), rfl⟩)))
 have hcm := cA (fun f : Polynomial ℚ => f.coeff m) hq0
 simp only [q, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.finset_sum_coeff,
  Polynomial.coeff_C_mul_X_pow, sum_ite_eq'] at hcm
 rw [hp g, ← (by simpa [sEZ] using hcm : (if m ∈ fRg (p.totalDegree + 1) then
  eval (fun ij => g.val ij.1 ij.2) (homogeneousComponent m p)
  else 0) = eval (fun ij => g.val ij.1 ij.2) p)]
 split_ifs with hm
 · rfl
 · rw [homogeneousComponent_eq_zero m p (by
    simp only [mRg, not_lt] at hm; omega), mZ]
def D6 {n : ℕ} {S : Finset (ℕ × ℕ)} (f f' : S → Fin n) : Fin n × Fin n →₀ ℕ :=
 ∑ s : S, Finsupp.single (f s, f' s) 1
lemma D7 {n : ℕ} {S : Finset (ℕ × ℕ)} (f₁ f₁' f₂ f₂' : S → Fin n) :
 D6 f₁ f₁' = D6 f₂ f₂' ↔ ∃ σ : EP S, f₂ = f₁ ∘ σ ∧ f₂' = f₁' ∘ σ := by
 constructor
 · intro h
   have hp : ∀ ij, (univ.filter (fun s : S => (f₁ s, f₁' s) = ij)).card =
    (univ.filter (fun s : S => (f₂ s, f₂' s) = ij)).card := fun ij => by
    have := cA (fun a : Fin n × Fin n →₀ ℕ => a ij) h
    simpa [D6, finsetSum_apply, single_apply, sum_boole] using this
   let eij := fun ij => Classical.choice (card_eq.mp
    (by simpa [Fintype.card_subtype] using (hp ij).symm) :
    Nonempty ({s : S // (f₂ s, f₂' s) = ij} ≃ {s : S // (f₁ s, f₁' s) = ij}))
   exact ⟨(Equiv.sigmaFiberEquiv (fun s : S => (f₂ s, f₂' s))).symm.trans
    ((Equiv.sigmaCongrRight eij).trans (Equiv.sigmaFiberEquiv (fun s : S => (f₁ s, f₁' s)))),
    funext fun s => (Prod.mk.inj (eij (f₂ s, f₂' s) ⟨s, rfl⟩).2).1.symm,
    funext fun s => (Prod.mk.inj (eij (f₂ s, f₂' s) ⟨s, rfl⟩).2).2.symm⟩
 · rintro ⟨σ, rfl, rfl⟩; exact (sum_comp σ (fun s => Finsupp.single (f₁ s, f₁' s) 1)).symm
def D8 {n : ℕ} {S : Finset (ℕ × ℕ)}
 (p : MvPolynomial (Fin n × Fin n) ℚ) (f f' : S → Fin n) : ℚ :=
 (((univ : Finset ((S → Fin n) × (S → Fin n))).filter
  (fun q => D6 q.1 q.2 = D6 f f')).card : ℚ)⁻¹ * MvPolynomial.coeff (D6 f f') p
lemma D9 {n : ℕ} {S : Finset (ℕ × ℕ)} (p : MvPolynomial (Fin n × Fin n) ℚ)
 (σ : EP S) (f f' : S → Fin n) : D8 p (f ∘ σ) (f' ∘ σ) = D8 p f f' := by
 simp only [D8, (D7 f f' (f ∘ σ) (f' ∘ σ)).mpr ⟨σ, rfl, rfl⟩]
lemma E0 {n : ℕ} {S : Finset (ℕ × ℕ)} (α : Fin n × Fin n →₀ ℕ)
 (hdeg : α.sum (fun _ k => k) = S.card) : ∃ q : (S → Fin n) × (S → Fin n), D6 q.1 q.2 = α := by
 let L := α.support.toList.flatMap (fun ij => List.replicate (α ij) ij)
 have hlen : L.length = S.card := by
  rw [List.length_flatMap]; simp only [List.length_replicate]
  simpa [Finsupp.sum, sum_toList] using hdeg
 let e : S ≃ Fin L.length := equivFinOfCardEq (by rw [card_coe, hlen])
 refine ⟨(fun s => (L.get (e s)).1, fun s => (L.get (e s)).2), ?_⟩
 ext ij; simp only [D6, finsetSum_apply, single_apply, sum_boole]
 have hcnt : (univ.filter (fun s : S => L.get (e s) = ij)).card = L.count ij := by
  have : (univ.filter (fun s : S => L.get (e s) = ij)).card =
   (univ.filter (fun i : Fin L.length => L.get i = ij)).card :=
   card_bij (fun s _ => e s) (fun s hs => by simpa using hs)
    (fun _ _ _ _ h => e.injective h) (fun i hi => ⟨e.symm i, by simpa using hi, e.apply_symm_apply
     i⟩)
  rw [this, List.count_eq_countP, List.countP_eq_length_filter, card_filter, Fin.sum_univ_def]
  rw [show (List.finRange L.length).map (fun i => if L.get i = ij then 1 else 0) =
   L.map (fun x => if x = ij then 1 else 0) from List.ext_getElem (by simp) (by simp)]
  induction L with
  | nil => simp
  | cons a as ih => by_cases h : a = ij <;> simp [h, ih] <;> omega
 have hLc : L.count ij = α ij := by
  simp only [L, List.count_flatMap, List.count_replicate, comp_def]
  rw [show (α.support.toList.map (fun x => if (x == ij) = true then α x else 0)).sum =
   ∑ a ∈ α.support, if a = ij then α a else 0 by
   have hmap : α.support.toList.map (fun x => if (x == ij) = true then α x else 0) =
    α.support.toList.map (fun x => if x = ij then α x else 0) :=
    List.map_congr_left fun x _ => by simp
   rw [hmap]
   exact (sum_map_toList α.support (fun a => if a = ij then α a else 0))]
  by_cases h : ij ∈ α.support
  · rw [sSu ij]
    · simp
    · intro a _ hne; simp [hne]
    · intro hm; exact absurd h hm
  · rw [Finsupp.notMem_support_iff.mp h]; exact sEz fun a ha => iN (fun he : a = ij => h (he ▸ ha))
 exact_mod_cast hcnt.trans hLc
lemma E1 {n : ℕ} {S : Finset (ℕ × ℕ)} {p : MvPolynomial (Fin n × Fin n) ℚ}
 (hp : p.IsHomogeneous S.card) (g : Fin n × Fin n → ℚ) :
 ∑ f : S → Fin n, ∑ f' : S → Fin n, D8 p f f' * ∏ s : S, g (f s, f' s) =
 eval g p := by
 have hprod : ∀ q : (S → Fin n) × (S → Fin n),
  ∏ s : S, g (q.1 s, q.2 s) = (D6 q.1 q.2).prod (fun ij k => g ij ^ k) := fun q => by
  have hsubp : ∀ t : Finset S, ∏ s ∈ t, g (q.1 s, q.2 s) =
   (∑ s ∈ t, Finsupp.single (q.1 s, q.2 s) 1).prod (fun ij k => g ij ^ k) := by
   intro t
   induction t using Finset.induction_on with
   | empty => simp
   | insert a t ha ih =>
    rw [prod_insert ha, sum_insert ha, ih,
     Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    congr 1; simp [prod_single_index]
  exact hsubp univ
 rw [← sum_prod_type', eval_eq']
 rw [← sum_fiberwise_of_maps_to (s := univ)
  (t := univ.image (fun q : (S → Fin n) × (S → Fin n) => D6 q.1 q.2))
  (g := fun q => D6 q.1 q.2) (fun q _ => mem_image_of_mem _ (mUn _))]
 have hsup : p.support ⊆ univ.image (fun q : (S → Fin n) × (S → Fin n) => D6 q.1 q.2) :=
  fun α hα => (E0 α (by
   have := hp (mem_support_iff.mp hα)
   simpa [Finsupp.weight_apply, Finsupp.sum] using this)).elim
   fun q hq => mem_image.mpr ⟨q, mUn _, hq⟩
 rw [← sum_subset hsup (fun α _ hna => by
  have : MvPolynomial.coeff α p = 0 := MvPolynomial.notMem_support_iff.mp hna
  exact sEz fun q hq => by
   have hm := (fM hq).2; simp [D8, hm, this])]
 refine sc fun α hα => ?_
 obtain ⟨q0, _, rfl⟩ := mem_image.mp (hsup hα)
 have hpos : 0 < (univ.filter (fun q : (S → Fin n) × (S → Fin n) =>
  D6 q.1 q.2 = D6 q0.1 q0.2)).card :=
  card_pos.mpr ⟨q0, fR ⟨mUn _, rfl⟩⟩
 trans ∑ _q ∈ univ.filter (fun q : (S → Fin n) × (S → Fin n) =>
  D6 q.1 q.2 = D6 q0.1 q0.2),
  ((univ.filter (fun q : (S → Fin n) × (S → Fin n) =>
   D6 q.1 q.2 = D6 q0.1 q0.2)).card : ℚ)⁻¹ *
   (MvPolynomial.coeff (D6 q0.1 q0.2) p * (D6 q0.1 q0.2).prod (fun ij k => g ij ^ k))
 · refine sc fun q hq => ?_
   have hm := (fM hq).2; rw [hprod q, hm]; simp only [D8, hm]; ring
 · rw [sum_const, nsmul_eq_mul, ← mU, mul_inv_cancel₀ (cast_ne_zero.mpr (ne_of_gt hpos)), oM,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
lemma E2 {n : ℕ} {S : Finset (ℕ × ℕ)} {a : (S → Fin n) → (S → Fin n) → ℚ}
 (hsym : ∀ σ : EP S, ∀ f f', a (f ∘ σ) (f' ∘ σ) = a f f')
 (heval : ∀ g : GLG (Fin n) ℚ,
  ∑ f : S → Fin n, ∑ f' : S → Fin n, a f f' * ∏ s : S, g.val (f s) (f' s) = 0) :
 ∀ f f', a f f' = 0 := by
 let P : MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ f : S → Fin n, ∑ f' : S → Fin n, C (a f f') * ∏ s : S, X (f s, f' s)
 have hP0 : P = 0 := P6.m8 P fun g => by simpa [P, mSu, mM, map_prod, eval_C, eval_X] using heval g
 intro f0 f0'
 have hc := cA (MvPolynomial.coeff (D6 f0 f0')) hP0
 rw [MvPolynomial.coeff_zero] at hc
 have hprod : ∀ f f' : S → Fin n, (∏ s : S, (X (f s, f' s) : MvPolynomial (Fin n × Fin n) ℚ)) =
  monomial (D6 f f') 1 := fun f f' => by
  have : ∀ t : Finset S, (∏ s ∈ t, (X (f s, f' s) : MvPolynomial (Fin n × Fin n) ℚ)) =
   monomial (∑ s ∈ t, Finsupp.single (f s, f' s) 1) 1 := fun t => by
   induction t using Finset.induction_on with
   | empty => simp
   | insert b t hb ih => rw [prod_insert hb, sum_insert hb, ih, X, monomial_mul, mO]
  exact this univ
 have hsum : MvPolynomial.coeff (D6 f0 f0') P =
  ∑ q ∈ univ.filter (fun q : (S → Fin n) × (S → Fin n) =>
   D6 q.1 q.2 = D6 f0 f0'), a q.1 q.2 := by
  rw [sum_filter, sum_prod_type]
  simp only [P, MvPolynomial.coeff_sum, coeff_C_mul, hprod, coeff_monomial]
  exact sc fun _ _ => sc fun _ _ => by split_ifs <;> simp
 rw [hsum, sum_congr rfl (g := fun _ => a f0 f0') (fun q hq => by
  obtain ⟨σ, h1, h2⟩ := (D7 f0 f0' q.1 q.2).mp (fM hq).2.symm
  rw [h1, h2, hsym σ f0 f0']),
  sum_const, nsmul_eq_mul] at hc
 exact (mul_eq_zero.mp hc).resolve_left (cast_ne_zero.mpr (ne_of_gt
  (card_pos.mpr ⟨(f0, f0'), fR ⟨mUn _, rfl⟩⟩)))
lemma E3 {n : ℕ} {S : Finset (ℕ × ℕ)}
 (g : GLG (Fin n) ℚ)
 {p q : MvPolynomial (Fin n × Fin n) ℚ}
 (hp : p.IsHomogeneous S.card) (hq : q.IsHomogeneous S.card)
 (heq : ∀ h : GLG (Fin n) ℚ, eval (fun ij => h.val ij.1 ij.2) q =
  eval (fun ij => (h.val * g.val) ij.1 ij.2) p)
 (f0 : S → Fin n) :
 D8 q f0 = glAct ℚ n S g (D8 p f0) := funext fun b =>
 sEZ.mp (E2 (n := n) (S := S)
  (a := fun a b => D8 q a b - glAct ℚ n S g (D8 p a) b)
  (fun σ a b => by
   have h1 := cG (cG (cA coe
    (P8.o4 n S g σ)) (D8 p (a ∘ σ))) b
   simp only [LinearMap.comp_apply] at h1
   have harg : (P8.n6 ℚ n S σ) (D8 p (a ∘ σ)) = D8 p a :=
    funext fun h => D9 p σ a h
   rw [harg] at h1; rw [D9]
   exact cA (D8 q a b - ·) (show glAct ℚ n S g (D8 p (a ∘ σ)) (b ∘ σ) =
    glAct ℚ n S g (D8 p a) b from h1.symm))
  (fun h => by
   simp only [sub_mul, sum_sub_distrib]
   have hq' := E1 hq (fun ij => h.val ij.1 ij.2)
   have hp' := E1 hp (fun ij => (h.val * g.val) ij.1 ij.2)
   dsimp only at hq' hp'; rw [hq', heq h, ← hp']
   have hrhs : ∑ a, ∑ b, glAct ℚ n S g (D8 p a) b * ∏ s, h.val (a s) (b s) =
    ∑ a, ∑ f, D8 p a f * ∏ s, (h.val * g.val) (a s) (f s) :=
    sc fun a _ => by
     have hg_def : ∀ b : S → Fin n, glAct ℚ n S g (D8 p a) b =
      ∑ f : S → Fin n, (∏ s, g.val (b s) (f s)) * D8 p a f := fun _ => rfl
     simp_rw [hg_def, sum_mul]; rw [sum_comm]
     refine sc fun f _ => ?_
     calc ∑ b : S → Fin n, (∏ s, g.val (b s) (f s)) * D8 p a f * ∏ s, h.val (a s) (b s)
       = D8 p a f * ∑ b : S → Fin n, ∏ s, (h.val (a s) (b s) * g.val (b s) (f s)) := by
           rw [mSm]; exact sc fun b _ => by rw [prod_mul_distrib]; ring
      _ = _ := by congr 1; exact (Fintype.prod_sum (fun s i => h.val (a s) i * g.val i (f s))).symm
   rw [sEZ]; exact hrhs.symm) f0 b)
lemma E4 (n : ℕ) (ν lam : YD)
 (w : TS ℚ n ν.cells ⊗[ℚ] TS ℚ n lam.cells) :
 q5 ℚ n ν lam 1 w = w := by
 induction w using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp [mA, ha, hb]
 | tmul x y =>
  simp only [q5, ambientAct, map_tmul]; congr 1
  · funext f; change ∑ h, (∏ s, (1 : Matrix _ _ ℚ) (f s) (h s)) * x h = x f
    rw [sSu f]
    · simp [one_apply]
    · intro h _ hne; obtain ⟨s, hs⟩ : ∃ s, f s ≠ h s := by
       by_contra ha; push Not at ha; exact hne (funext fun s => (ha s).symm)
      rw [prod_eq_zero (mUn s) (by simp [one_apply, hs]), zM]
    · intro hm; exact absurd (mUn _) hm
  · funext f; change ∑ h, (∏ s, (1 : Matrix _ _ ℚ) (h s) (f s)) * y h = y f
    rw [sSu f]
    · simp [one_apply]
    · intro h _ hne; obtain ⟨s, hs⟩ : ∃ s, h s ≠ f s := by
       by_contra ha; push Not at ha; exact hne (funext ha)
      rw [prod_eq_zero (mUn s) (by simp [one_apply, hs]), zM]
    · intro hm; exact absurd (mUn _) hm
lemma E5 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (hlen : ν.colLen 0 ≤ n) (x y : PA ℚ ν.cells)
 (hx : ∃ r, x = (aE ℚ ν.cells * bE ℚ ν.cells) * r * eRA ℚ hsub (aE ℚ lam.cells * bE ℚ lam.cells))
 (hy : ∃ r, y = (aE ℚ ν.cells * bE ℚ ν.cells) * r * eRA ℚ hsub (aE ℚ lam.cells * bE ℚ lam.cells))
 (hact : rA ℚ n ν.cells x = rA ℚ n ν.cells y) : x = y := by
 apply sEZ.mp; apply C5 n ν hlen
 · obtain ⟨r1, hr1⟩ := hx; obtain ⟨r2, hr2⟩ := hy
   rw [show x - y = (aE ℚ ν.cells * bE ℚ ν.cells) * ((r1 - r2) *
    eRA ℚ hsub (aE ℚ lam.cells * bE ℚ lam.cells)) by
    rw [hr1, hr2]; simp [mul_sub, sub_mul, mU], mM]
   exact p4 (eStd ℚ ν.card ⟨ν, rfl⟩) _ _
    (abM (K := ℚ) ν)
 · rw [show x - y = x + (-1 : ℚ) • y by rw [sub_eq_add_neg, neg_one_smul], rAa, rAx, hact]
   exact lmE fun T => by simp [LinearMap.add_apply, LinearMap.smul_apply]
lemma pairNuQ_eq_zero_of_ψ_zero (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (ψ : TS ℚ n ν.cells →ₗ[ℚ] TS ℚ n ν.cells)
 (u : SM ℚ n ν ⊗[ℚ] SM ℚ n lam)
 (hψ0 : ψ = 0)
 (hcomb : ∀ w2, C8 n ν lam
  (rA ℚ n lam.cells (bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells)) w2) u = 0) :
 u = 0 := by
 have _ := hψ0
 obtain ⟨rL, eL, dL, hdL, horthL, hspL⟩ := B6 (SM ℚ n lam)
 let aMap : SM ℚ n ν →ₗ[ℚ] TS ℚ n ν.cells := (rA ℚ n ν.cells (aE ℚ ν.cells)).comp (SM ℚ n ν).subtype
 have hinj_a : Function.Injective aMap := by
  rw [iIm]; intro s hs
  have hsm : ∃ T, rA ℚ n ν.cells (bE ℚ ν.cells * aE ℚ ν.cells) T = s.1 :=
   (cA (fun M : Submodule ℚ (TS ℚ n ν.cells) => s.1 ∈ M)
    (r6 ℚ n ν)).mp s.2
  obtain ⟨T, hT⟩ := hsm
  obtain ⟨hb, hb_ne, hb_sq⟩ := r8 (K := ℚ) ν
  have h0 := cA (rA ℚ n ν.cells (bE ℚ ν.cells)) hs
  rw [mZ, show aMap s = rA ℚ n ν.cells (aE ℚ ν.cells) s.1 from rfl, ← hT] at h0
  change ((rA ℚ n ν.cells (bE ℚ ν.cells)).comp
   ((rA ℚ n ν.cells (aE ℚ ν.cells)).comp
    (rA ℚ n ν.cells (bE ℚ ν.cells * aE ℚ ν.cells)))) T = 0 at h0
  rw [← rAm, ← rAm, show bE ℚ ν.cells * (aE ℚ ν.cells * (bE ℚ ν.cells * aE ℚ ν.cells)) =
    (bE ℚ ν.cells * aE ℚ ν.cells) * (bE ℚ ν.cells * aE ℚ ν.cells) by
    simp [mU],
   hb_sq, rAx, LinearMap.smul_apply, hT] at h0
  exact sE ((smul_eq_zero.mp h0).resolve_left hb_ne)
 let coord (i : Fin rL) : SM ℚ n ν ⊗[ℚ] SM ℚ n lam →ₗ[ℚ] SM ℚ n ν := lift
   { toFun := fun s => {
      toFun := fun t => ((dL i)⁻¹ * A9 (eL i).1 t.1) • s
      map_add' := fun t1 t2 => by rw [Submodule.coe_add, C7, mAd, add_smul]
      map_smul' := fun k t => by
       change ((dL i)⁻¹ * A9 (eL i).1 (k • t.1)) • s = k • (((dL i)⁻¹ * A9 (eL i).1 t.1) • s)
       rw [C6, sSS]; congr 1; ring }
     map_add' := fun _ _ => lmE fun _ => by simp [smul_add]
     map_smul' := fun c s => lmE fun t => by
      change ((dL i)⁻¹ * A9 (eL i).1 t.1) • (c • s) = c • (((dL i)⁻¹ * A9 (eL i).1 t.1) • s)
      rw [smul_comm] }
 have hrec : ∀ v, v = ∑ i : Fin rL, coord i v ⊗ₜ[ℚ] eL i := fun v => by
  induction v using TensorProduct.induction_on with
  | zero => simp | add a b ha hb => simp [mA, add_tmul, sAD, ← ha, ← hb]
  | tmul s t =>
   simp only [coord, lift.tmul, coe_mk, AddHom.coe_mk, smul_tmul, ← tmul_sum]
   congr 1; exact sE (by
    simpa [Submodule.coe_sum, coe_smul_of_tower] using B7 hdL horthL hspL t)
 rw [hrec u]; refine sEz fun i _ => ?_
 have hci : coord i u = 0 := by
  apply hinj_a; rw [mZ]
  have hem : ∃ Ty, rA ℚ n lam.cells (bE ℚ lam.cells * aE ℚ lam.cells) Ty = (eL i).1 :=
   (cA (fun M : Submodule ℚ (TS ℚ n lam.cells) => (eL i).1 ∈ M)
    (r6 ℚ n lam)).mp (eL i).2
  obtain ⟨Ty, hTy⟩ := hem
  obtain ⟨hbL, hbL_ne, hbL_sq⟩ := r8 (K := ℚ) lam
  have hyeq : rA ℚ n lam.cells
   (bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells))
   (hbL⁻¹ • rA ℚ n lam.cells (aE ℚ lam.cells) Ty) = (eL i).1 := by
   rw [mX]; change hbL⁻¹ • ((rA ℚ n _ _).comp (rA ℚ n _ _)) Ty = _
   rw [← rAm, show bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells) *
    aE ℚ lam.cells = (bE ℚ lam.cells * aE ℚ lam.cells) *
    (bE ℚ lam.cells * aE ℚ lam.cells) by simp [mU],
    hbL_sq, rAx, LinearMap.smul_apply, sSS, inv_mul_cancel₀ hbL_ne,
    one_smul, hTy]
  have hp0 : C8 n ν lam (eL i).1 u = 0 := by rw [← hyeq]; exact hcomb _
  have heq : ∀ v : SM ℚ n ν ⊗[ℚ] SM ℚ n lam, rA ℚ n ν.cells (aE ℚ ν.cells) (coord i v).1 =
   (dL i)⁻¹ • C8 n ν lam (eL i).1 v := fun v => by
   induction v using TensorProduct.induction_on with
   | zero => simp | add a b ha hb => simp [mA, ha, hb, smul_add]
   | tmul s t =>
    simp only [coord, C8, lift.tmul, coe_mk, AddHom.coe_mk,
     coe_smul_of_tower, mX, sSS, B1 (eL i).1 t.1]
  change rA ℚ n ν.cells (aE ℚ ν.cells) (coord i u).1 = 0; rw [heq u, hp0, smul_zero]
 rw [hci, zero_tmul]
lemma E6 {n : ℕ} {S : Finset (ℕ × ℕ)}
 {p0 p1 p2 : MvPolynomial (Fin n × Fin n) ℚ}
 (h0 : p0.IsHomogeneous S.card) (h1 : p1.IsHomogeneous S.card) (h2 : p2.IsHomogeneous S.card)
 (heval : ∀ g : GLG (Fin n) ℚ, eval (fun ij => g.val ij.1 ij.2) p0 =
  eval (fun ij => g.val ij.1 ij.2) p1 +
  eval (fun ij => g.val ij.1 ij.2) p2) (f0 : S → Fin n) :
 D8 p0 f0 = D8 p1 f0 + D8 p2 f0 := funext fun f => sEZ.mp
 (E2 (n := n) (S := S)
  (a := fun a b => D8 p0 a b - (D8 p1 a b + D8 p2 a b))
  (fun _ _ _ => by simp only [D9])
  (fun g => by
   simp only [sub_mul, aMl, sum_sub_distrib, sAD]
   have e0 := E1 h0 (fun ij => g.val ij.1 ij.2)
   have e1 := E1 h1 (fun ij => g.val ij.1 ij.2)
   have e2 := E1 h2 (fun ij => g.val ij.1 ij.2)
   dsimp only at e0 e1 e2; rw [e0, e1, e2, heval g, sub_self]) f0 f)
lemma E7 {n : ℕ} {S : Finset (ℕ × ℕ)} (c : ℚ)
 {p0 p1 : MvPolynomial (Fin n × Fin n) ℚ}
 (h0 : p0.IsHomogeneous S.card) (h1 : p1.IsHomogeneous S.card)
 (heval : ∀ g : GLG (Fin n) ℚ, eval (fun ij => g.val ij.1 ij.2) p0 =
  c * eval (fun ij => g.val ij.1 ij.2) p1) (f0 : S → Fin n) :
 D8 p0 f0 = c • D8 p1 f0 := funext fun f => sEZ.mp
 (E2 (n := n) (S := S)
  (a := fun a b => D8 p0 a b - c * D8 p1 a b)
  (fun _ _ _ => by simp only [D9])
  (fun g => by
   have hp : ∑ a : S → Fin n, ∑ b : S → Fin n, c * D8 p1 a b * ∏ s, g.val (a s) (b s) =
    c * ∑ a : S → Fin n, ∑ b : S → Fin n, D8 p1 a b * ∏ s, g.val (a s) (b s) := by
    simp_rw [mSm]; exact sc fun _ _ =>
     sc fun _ _ => by ring
   simp only [sub_mul, sum_sub_distrib, hp]
   have e0 := E1 h0 (fun ij => g.val ij.1 ij.2)
   have e1 := E1 h1 (fun ij => g.val ij.1 ij.2)
   dsimp only at e0 e1; rw [e0, e1, heval g, sub_self]) f0 f)
lemma E8 {n : ℕ} {ν lam : YD}
 (u : pPt ℚ n ν lam)
 (hpolP : ∀ φ : Dual ℚ (TS ℚ n ν.cells ⊗[ℚ] TS ℚ n lam.cells), MvPolynomial (Fin n × Fin n) ℚ)
 (hspec : ∀ φ, (hpolP φ).IsHomogeneous (ν.cells \ lam.cells).card ∧ ∀ g : GLG (Fin n) ℚ,
   φ (q5 ℚ n ν lam g (q6 ℚ n ν lam u.1)) = eval (fun ij => g.val ij.1 ij.2) (hpolP φ))
 (B : Basis (oVI ℚ
  (Dual ℚ (TS ℚ n ν.cells ⊗[ℚ] TS ℚ n lam.cells))) ℚ
  (Dual ℚ (TS ℚ n ν.cells ⊗[ℚ] TS ℚ n lam.cells)))
 (hzero : ∀ i (f0 : ↥(ν.cells \ lam.cells) → Fin n), D8 (hpolP (B i)) f0 = 0) : u = 0 := by
 have hdual : ∀ φ : Dual ℚ _, φ (q6 ℚ n ν lam u.1) = 0 := fun φ =>
  span_induction (p := fun (ψ : Dual ℚ _) _ => ψ (q6 ℚ n ν lam u.1) = 0)
   (fun ψ hψ => by
    obtain ⟨i, rfl⟩ := Set.mem_range.mp hψ
    have he := (hspec (B i)).2 1
    rw [E4, ← E1 (hspec (B i)).1] at he
    rw [he]; exact sEz fun f0 _ => sEz fun f _ => by rw [hzero i f0, Pi.zero_apply, zM])
   rfl (fun _ _ _ _ ha hb => by rw [LinearMap.add_apply, ha, hb, add_zero])
   (fun c ψ _ ha => (cA (c • ·) ha).trans (smul_zero c))
   (by rw [B.span_eq]; exact mem_top)
 let B0 := oVS ℚ (TS ℚ n ν.cells ⊗[ℚ] TS ℚ n lam.cells)
 have h0 : q6 ℚ n ν lam u.1 = 0 :=
  B0.ext_elem fun j => by simpa [B0.coord_apply] using hdual (B0.coord j)
 exact sE (A2 ℚ n ν lam (by
  rw [h0]; exact (mZ (q6 ℚ n ν lam)).symm))
def E9 (n : ℕ) (ν lam : YD) :
 Submodule ℚ (TS ℚ n (ν.cells \ lam.cells) →ₗ[ℚ] pPt ℚ n ν lam) where
 carrier := {f | ∀ (g : GLG (Fin n) ℚ) T, q6 ℚ n ν lam (f (glAct ℚ n (ν.cells \ lam.cells) g T)).1 =
   q5 ℚ n ν lam g (q6 ℚ n ν lam (f T).1)}
 add_mem' h1 h2 g T := by simp [mA, h1 g T, h2 g T]
 zero_mem' _ _ := by simp
 smul_mem' _ _ hf g T := by simp [mX, hf g T]
def F0 {n : ℕ} {ν lam : YD}
 (s : PA ℚ (ν.cells \ lam.cells)) (f : E9 n ν lam) : E9 n ν lam :=
 let sk := ν.cells \ lam.cells
 ⟨f.1.comp (rA ℚ n sk (pS ℚ s)), fun g T => by
  change q6 ℚ n ν lam (f.1 (rA ℚ n sk _ (glAct ℚ n sk g T))).1 = _
  have hc := cG (cA coe
   (o6 n sk g (pS ℚ s))) T
  rw [show rA ℚ n sk _ (glAct ℚ n sk g T) = glAct ℚ n sk g (rA ℚ n sk _ T) from hc.symm]
  exact f.2 g _⟩
lemma F1 {n : ℕ} {ν lam : YD}
 (s : PA ℚ (ν.cells \ lam.cells)) (f : E9 n ν lam)
 (T : TS ℚ n (ν.cells \ lam.cells)) :
 ((F0 s f).1 T).1 =
 (f.1 (rA ℚ n (ν.cells \ lam.cells) (pS ℚ s) T)).1 := rfl
structure pairNuQ_MPW (n : ℕ) (ν lam : YD) where
 val : E9 n ν lam
lemma F2 {n : ℕ} {ν lam : YD} {a b : pairNuQ_MPW n ν lam}
 (h : a.val = b.val) : a = b := by cases a; cases b; congr
instance pairNuQ_MPW_acm (n : ℕ) (ν lam : YD) :
 AddCommMonoid (pairNuQ_MPW n ν lam) where
 add a b := ⟨a.val + b.val⟩
 zero := ⟨0⟩
 nsmul k a := ⟨k • a.val⟩
 add_assoc a b c := F2 (add_assoc a.val b.val c.val)
 zero_add a := F2 (zero_add a.val)
 add_zero a := F2 (add_zero a.val)
 nsmul_zero a := F2 (zero_nsmul a.val)
 nsmul_succ k a := F2 (succ_nsmul a.val k)
 add_comm a b := F2 (add_comm a.val b.val)
instance pairNuQ_modMPW (n : ℕ) (ν lam : YD) :
 Module (PA ℚ (ν.cells \ lam.cells)) (pairNuQ_MPW n ν lam) :=
 let sk := ν.cells \ lam.cells
 { smul := fun s f => ⟨F0 s f.val⟩
   one_smul := fun f => F2 (sE (lmE fun T => by
    change f.val.1 (rA ℚ n sk (pS ℚ (single 1 1)) T) = f.val.1 T
    congr 1; funext c; rw [a4, inv_one, rAs]; simp))
   mul_smul := fun s1 s2 f => F2 (sE (lmE fun T => by
    change f.val.1 (rA ℚ n sk (pS ℚ (s1 * s2)) T) = f.val.1 (rA ℚ n sk (pS ℚ s2)
      (rA ℚ n sk (pS ℚ s1) T))
    rw [a6, rAm]; rfl))
   smul_zero := fun _ => F2 (sE (lmE fun _ => rfl))
   smul_add := fun _ _ _ => F2 (sE (lmE fun _ => rfl))
   add_smul := fun s1 s2 f => F2 (sE (lmE fun T =>
    (cA (fun z => f.val.1 (rA ℚ n sk z T)) (mA (pS ℚ) s1 s2)).trans
     ((cA f.val.1 (cG (cA coe
      (rAa (K := ℚ) n sk (pS ℚ s1) (pS ℚ s2))) T)).trans
      (f.val.1.map_add _ _))))
   zero_smul := fun f => F2 (sE (lmE fun T => by
    change f.val.1 (rA ℚ n sk (pS ℚ 0) T) = 0
    rw [mZ (pS ℚ), rAz, LinearMap.zero_apply, mZ])) }
def F3 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (f : E9 n ν lam) : TS ℚ n ν.cells →ₗ[ℚ] TS ℚ n ν.cells :=
 { toFun := fun T => ∑ f1 : ↥(ν.cells \ lam.cells) → Fin n, ∑ f2 : lam.cells → Fin n,
    T (cI hsub f1 f2) • C8 n ν lam
     (rA ℚ n lam.cells (bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells))
      (pSg f2 1)) (f.1 (pSg f1 1)).1
   map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, sAD]
   map_smul' := fun _ _ => by simp only [pSa, sEm, sSS, smul_sum, RingHom.id_apply] }
lemma F4 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (f : E9 n ν lam)
 (w1 : TS ℚ n (ν.cells \ lam.cells)) (w2 : TS ℚ n lam.cells) :
 F3 n ν lam hsub f (fun c => w1 (c ∘ fun s => ⟨s.1, (sD s.2).1⟩) *
  w2 (c ∘ fun t => ⟨t.1, hsub t.2⟩)) =
 C8 n ν lam (rA ℚ n lam.cells
  (bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells)) w2) (f.1 w1).1 :=
 D0 n ν lam hsub
  (bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells))
  ((pPt ℚ n ν lam).subtype.comp f.1) w1 w2
lemma F5 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (f1 f2 : E9 n ν lam) :
 F3 n ν lam hsub f1 + F3 n ν lam hsub f2 =
 F3 n ν lam hsub (f1 + f2) := lmE fun T => by
 let e := bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells)
 change (∑ a : ↥(ν.cells \ lam.cells) → Fin n, ∑ b : lam.cells → Fin n,
  T (cI hsub a b) • C8 n ν lam (rA ℚ n lam.cells e (pSg b 1))
   (f1.1 (pSg a 1)).1) +
  (∑ a : ↥(ν.cells \ lam.cells) → Fin n, ∑ b : lam.cells → Fin n,
   T (cI hsub a b) • C8 n ν lam (rA ℚ n lam.cells e (pSg b 1))
    (f2.1 (pSg a 1)).1) =
  ∑ a : ↥(ν.cells \ lam.cells) → Fin n, ∑ b : lam.cells → Fin n,
   T (cI hsub a b) • C8 n ν lam (rA ℚ n lam.cells e (pSg b 1))
    ((f1 + f2).1 (pSg a 1)).1
 rw [← sAD]
 refine sc fun a _ => ?_
 rw [← sAD]
 refine sc fun b _ => ?_
 rw [← smul_add, ← mA]; rfl
lemma F6 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (s : PA ℚ (ν.cells \ lam.cells)) (f : E9 n ν lam) :
 (F3 n ν lam hsub f).comp
  (rA ℚ n ν.cells (eLA ℚ hsub (pS ℚ s))) =
 F3 n ν lam hsub (F0 s f) := by
 have hbase : ∀ (f1 : ↥(ν.cells \ lam.cells) → Fin n) (f2 : lam.cells → Fin n), F3 n ν lam hsub f
   (rA ℚ n ν.cells (eLA ℚ hsub (pS ℚ s))
    (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1)) =
  F3 n ν lam hsub (F0 s f)
   (pSg (M := fun _ => ℚ) (cI hsub f1 f2) 1) := fun f1 f2 => by
  rw [t7 (K := ℚ) hsub f1 f2]
  have hre := t4 n hsub (pS ℚ s) 1
   (pSg (M := fun _ => ℚ) f1 1) (pSg (M := fun _ => ℚ) f2 1)
  simp only [map_one, oM] at hre
  have h1 : rA ℚ n lam.cells (1 : PA ℚ lam.cells)
   (pSg (M := fun _ => ℚ) f2 1) = pSg (M := fun _ => ℚ) f2 1 := by
   funext c; change rA ℚ n lam.cells (single 1 1) _ c = _; rw [rAs]; simp
  rw [h1] at hre; rw [hre]
  exact (F4 n ν lam hsub f
   (rA ℚ n (ν.cells \ lam.cells) (pS ℚ s)
    (pSg (M := fun _ => ℚ) f1 1))
   (pSg (M := fun _ => ℚ) f2 1)).trans
   ((cA (C8 n ν lam (rA ℚ n lam.cells
    (bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells))
    (pSg (M := fun _ => ℚ) f2 1)))
    (F1 s f (pSg (M := fun _ => ℚ) f1 1)).symm).trans
    (F4 n ν lam hsub (F0 s f)
     (pSg (M := fun _ => ℚ) f1 1) (pSg (M := fun _ => ℚ) f2 1)).symm)
 refine lmE fun T => ?_
 rw [LinearMap.comp_apply]
 conv_lhs => rw [t8 hsub T]
 conv_rhs => rw [t8 hsub T]
 simp only [mSu, mX]
 exact sc fun f1 _ => sc fun f2 _ =>
  cA (T (cI hsub f1 f2) • ·) (hbase f1 f2)
lemma F7 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (f : E9 n ν lam) (hψ0 : F3 n ν lam hsub f = 0) : f = 0 := by
 apply sE; refine lmE fun w1 => sE (A2 ℚ n ν lam ?_)
 change q6 ℚ n ν lam (f.1 w1).1 = q6 ℚ n ν lam 0
 rw [pairNuQ_eq_zero_of_ψ_zero n ν lam hsub (F3 n ν lam hsub f) (f.1 w1).1
  hψ0 (fun w2 => by rw [← F4 n ν lam hsub, hψ0, LinearMap.zero_apply])]
lemma F8 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (f1 f2 : E9 n ν lam)
 (hψ_eq : F3 n ν lam hsub f1 = F3 n ν lam hsub f2) : f1 = f2 := by
 have hadd_inv : (f1 + (-1 : ℚ) • f2) + f2 = f1 := sE (lmE fun T => sE (by
   change ((f1.1 T).1 + (-1 : ℚ) • (f2.1 T).1) + (f2.1 T).1 = (f1.1 T).1
   rw [add_assoc, show (-1 : ℚ) • (f2.1 T).1 + (f2.1 T).1 =
    (-1 : ℚ) • (f2.1 T).1 + (1 : ℚ) • (f2.1 T).1 by rw [one_smul],
    ← add_smul, neg_add_cancel, zero_smul, add_zero]))
 have h0 : F3 n ν lam hsub (f1 + (-1 : ℚ) • f2) = 0 := by
  have ha := F5 n ν lam hsub (f1 + (-1 : ℚ) • f2) f2
  rw [hadd_inv, hψ_eq] at ha; exact add_right_cancel (ha.trans (zero_add _).symm)
 have hz : f1 + (-1 : ℚ) • f2 = 0 := F7 n ν lam hsub _ h0
 exact hadd_inv.symm.trans ((cA (· + f2) hz).trans (zero_add f2))
lemma F9 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (hlen : ν.colLen 0 ≤ n) :
 ∃ ιMap : pairNuQ_MPW n ν lam →ₗ[PA ℚ (ν.cells \ lam.cells)]
  PA ℚ (ν.cells \ lam.cells),
  (∀ f, ∃ r, ιMap f = r * pS ℚ
   (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells))) ∧
  Function.Injective ιMap := by
 let sk := ν.cells \ lam.cells
 let A := PA ℚ sk
 let aNu := aE ℚ ν.cells * bE ℚ ν.cells
 let aLam := eRA ℚ hsub (aE ℚ lam.cells * bE ℚ lam.cells)
 obtain ⟨hνc, hν_ne, hν_sq⟩ := r9 (K := ℚ) ν
 obtain ⟨hlc, hl_ne, hl_sq⟩ := r9 (K := ℚ) lam
 obtain ⟨target, Φ, htarget, hΦ_right⟩ := z6 ℚ ν lam hsub
 let ψOf := F3 n ν lam hsub
 have hψ_comb := F4 n ν lam hsub
 have hψ_gl : ∀ (f : E9 n ν lam) (g : GLG (Fin n) ℚ),
  (ψOf f).comp (glAct ℚ n ν.cells g) = (glAct ℚ n ν.cells g).comp (ψOf f) := fun f g =>
  pairNuQ_ψOf_gl n ν lam hsub
   (bE ℚ lam.cells * (aE ℚ lam.cells * bE ℚ lam.cells))
   ((pPt ℚ n ν lam).subtype.comp f.1) g (f.2 g) (ψOf f) (hψ_comb f)
 have hza_ex : ∀ f : E9 n ν lam, ∃ za : PA ℚ ν.cells,
  (∃ r, za = aNu * r * aLam) ∧ rA ℚ n ν.cells za = ψOf f := fun f =>
  D3 n ν lam hsub hνc hlc hν_ne hl_ne hν_sq hl_sq
   ((pPt ℚ n ν lam).subtype.comp f.1) (ψOf f) (hψ_comb f) (hψ_gl f)
 let zaOf (f : E9 n ν lam) := Cc (hza_ex f)
 have hza_spec : ∀ f, (∃ r, zaOf f = aNu * r * aLam) ∧ rA ℚ n ν.cells (zaOf f) = ψOf f :=
  fun f => Cs (hza_ex f)
 have hza_uniq : ∀ (f : E9 n ν lam) (x : PA ℚ ν.cells), (∃ r, x = aNu * r * aLam) →
  rA ℚ n ν.cells x = ψOf f → x = zaOf f := fun f x hx hact =>
  E5 n ν lam hsub hlen x (zaOf f) hx (hza_spec f).1 (hact.trans (hza_spec f).2.symm)
 let ιMap : pairNuQ_MPW n ν lam →ₗ[A] A :=
  { toFun := fun f => pS ℚ (Φ.symm ⟨zaOf f.val, (htarget _).mpr (hza_spec f.val).1⟩).1
    map_add' := fun f1 f2 => by
     have hza_mem : ∃ r, zaOf f1.val + zaOf f2.val = aNu * r * aLam := by
      obtain ⟨r1, h1⟩ := (hza_spec f1.val).1; obtain ⟨r2, h2⟩ := (hza_spec f2.val).1
      exact ⟨r1 + r2, by rw [h1, h2, mAd, aMl]⟩
     have hza_act : rA ℚ n ν.cells (zaOf f1.val + zaOf f2.val) = ψOf (f1.val + f2.val) :=
      (rAa (K := ℚ) n ν.cells (zaOf f1.val) (zaOf f2.val)).trans
       ((congrArg₂ (· + ·) (hza_spec f1.val).2 (hza_spec f2.val).2).trans
        (F5 n ν lam hsub f1.val f2.val))
     have hza : zaOf (f1.val + f2.val) = zaOf f1.val + zaOf f2.val :=
      (hza_uniq (f1.val + f2.val) (zaOf f1.val + zaOf f2.val) hza_mem hza_act).symm
     change pS ℚ (Φ.symm ⟨zaOf (f1.val + f2.val), _⟩).1 = _
     have : (⟨zaOf (f1.val + f2.val), (htarget _).mpr (hza_spec (f1.val + f2.val)).1⟩ : target) =
      ⟨zaOf f1.val, (htarget _).mpr (hza_spec f1.val).1⟩ +
       ⟨zaOf f2.val, (htarget _).mpr (hza_spec f2.val).1⟩ :=
      sE hza
     rw [this, mA, Submodule.coe_add, mA]
    map_smul' := fun s f => by
     have hza_mem : ∃ r, zaOf f.val * eLA ℚ hsub (pS ℚ s) = aNu * r * aLam := by
      obtain ⟨r, hr⟩ := (hza_spec f.val).1
      exact ⟨r * eLA ℚ hsub (pS ℚ s), by
       rw [hr, mU aNu, mU aNu, mU r, show aLam * eLA ℚ hsub (pS ℚ s) =
         eLA ℚ hsub (pS ℚ s) * aLam from
         (eLC hsub _ _).symm,
        ← mU r, ← mU aNu]⟩
     have hza_act : rA ℚ n ν.cells (zaOf f.val * eLA ℚ hsub (pS ℚ s)) = ψOf (F0 s f.val) := by
      rw [rAm (K := ℚ) n ν.cells (zaOf f.val)
       (eLA ℚ hsub (pS ℚ s)), (hza_spec f.val).2]
      exact F6 n ν lam hsub s f.val
     have hza : zaOf (F0 s f.val) = zaOf f.val * eLA ℚ hsub (pS ℚ s) :=
      (hza_uniq (F0 s f.val) _ hza_mem hza_act).symm
     let wf := Φ.symm ⟨zaOf f.val, (htarget _).mpr (hza_spec f.val).1⟩
     have hΦeq : Φ ⟨wf.1 * pS ℚ s, by
      obtain ⟨r, hr⟩ := wf.2
      exact ⟨r * pS ℚ s, by
       change (aE ℚ sk * bE ℚ sk) * (r * pS ℚ s) = _
       rw [← mU]; exact cA (· * pS ℚ s) hr⟩⟩ =
      ⟨zaOf (F0 s f.val), (htarget _).mpr (hza_spec (F0 s f.val)).1⟩ :=
      sE (by
       rw [hΦ_right, show (Φ wf).1 = zaOf f.val from cA Subtype.val (Φ.apply_symm_apply _)]
       exact hza.symm)
     have hw : (Φ.symm ⟨zaOf (F0 s f.val),
      (htarget _).mpr (hza_spec (F0 s f.val)).1⟩).1 = wf.1 * pS ℚ s :=
      cA Subtype.val (Φ.injective ((Φ.apply_symm_apply _).trans hΦeq.symm))
     change pS ℚ (Φ.symm ⟨zaOf (F0 s f.val), _⟩).1 = s * pS ℚ wf.1
     rw [hw, a6, a5] }
 refine ⟨ιMap, fun f => ?_, ?_⟩
 · obtain ⟨s, hs⟩ := (Φ.symm ⟨zaOf f.val, (htarget _).mpr (hza_spec f.val).1⟩).2
   exact ⟨pS ℚ s, by
    change pS ℚ _ = _; rw [← hs]; exact a6 _ _⟩
 · intro f1 f2 hf
   have hwf : (Φ.symm ⟨zaOf f1.val, (htarget _).mpr (hza_spec f1.val).1⟩).1 =
    (Φ.symm ⟨zaOf f2.val, (htarget _).mpr (hza_spec f2.val).1⟩).1 := by
    have := cA (pS ℚ) hf
    simpa [ιMap, a5] using this
   have hza : zaOf f1.val = zaOf f2.val := by
    have h1 := cA Subtype.val (Φ.apply_symm_apply ⟨zaOf f1.val, (htarget _).mpr (hza_spec
     f1.val).1⟩)
    have h2 := cA Subtype.val (Φ.apply_symm_apply ⟨zaOf f2.val, (htarget _).mpr (hza_spec
     f2.val).1⟩)
    exact h1.symm.trans ((cA (fun x => (Φ x).1) (sE hwf)).trans h2)
   have hψ_eq : F3 n ν lam hsub f1.val = F3 n ν lam hsub f2.val :=
    (hza_spec f1.val).2.symm.trans ((cA (rA ℚ n ν.cells) hza).trans (hza_spec f2.val).2)
   exact F2 (F8 n ν lam hsub f1.val f2.val hψ_eq)
lemma G0 (n : ℕ) (ν lam : YD)
 {ι : Type*} [DecidableEq ι]
 (embP : pPt ℚ n ν lam →ₗ[ℚ] (ι → TS ℚ n (ν.cells \ lam.cells)))
 (hembP_inj : Function.Injective embP)
 (P : (ι → TS ℚ n (ν.cells \ lam.cells)) →ₗ[ℚ]
  (ι → TS ℚ n (ν.cells \ lam.cells)))
 (hPW : ∀ w, P w ∈ range embP)
 (hPgl : ∀ g w, P (fun j => glAct ℚ n (ν.cells \ lam.cells) g (w j)) =
  fun j => glAct ℚ n (ν.cells \ lam.cells) g (P w j))
 (hgl_emb : ∀ g u v, q6 ℚ n ν lam v.1 = q5 ℚ n ν lam g (q6 ℚ n ν lam u.1) →
  embP v = fun j => glAct ℚ n (ν.cells \ lam.cells) g (embP u j))
 (i : ι) (g : GLG (Fin n) ℚ)
 (T : TS ℚ n (ν.cells \ lam.cells)) :
 let eWP := (ofInjective embP hembP_inj).symm
 q6 ℚ n ν lam (eWP ⟨P (pSg i (glAct ℚ n (ν.cells \ lam.cells) g T)),
  hPW (pSg i (glAct ℚ n (ν.cells \ lam.cells) g T))⟩).1 =
  q5 ℚ n ν lam g (q6 ℚ n ν lam (eWP ⟨P (pSg i T), hPW (pSg i T)⟩).1) := by
 intro eWP
 have hs : pSg i (glAct ℚ n (ν.cells \ lam.cells) g T) = (fun j => glAct ℚ n (ν.cells \ lam.cells) g
   ((pSg i T : ι → TS ℚ n _) j)) := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]
 let u0 : pPt ℚ n ν lam := eWP ⟨P (pSg i T), hPW (pSg i T)⟩
 obtain ⟨v, hv⟩ := A8 n ν lam g u0
 have heq : embP v = P (pSg i (glAct ℚ n (ν.cells \ lam.cells) g T)) := by
  rw [hs, hPgl g, hgl_emb g u0 v hv]
  have hu0 : embP u0 = P (pSg i T) :=
   cA Subtype.val (eWP.symm_apply_apply ⟨P (pSg i T), hPW (pSg i T)⟩)
  rw [hu0]
 have hv' : eWP ⟨P (pSg i (glAct ℚ n (ν.cells \ lam.cells) g T)),
  hPW (pSg i (glAct ℚ n (ν.cells \ lam.cells) g T))⟩ = v := by
  apply (ofInjective embP hembP_inj).injective
  refine sE ?_
  change embP _ = embP v; rw [heq]
  exact cA Subtype.val ((ofInjective embP hembP_inj).apply_symm_apply _)
 rw [hv']; exact hv
def G1 (n : ℕ) (ν lam : YD)
 {ι : Type*} [DecidableEq ι]
 (embP : pPt ℚ n ν lam →ₗ[ℚ] (ι → TS ℚ n (ν.cells \ lam.cells)))
 (hembP_inj : Function.Injective embP)
 (P : (ι → TS ℚ n (ν.cells \ lam.cells)) →ₗ[ℚ]
  (ι → TS ℚ n (ν.cells \ lam.cells)))
 (hPW : ∀ w, P w ∈ range embP)
 (hPgl : ∀ g w, P (fun j => glAct ℚ n (ν.cells \ lam.cells) g (w j)) =
  fun j => glAct ℚ n (ν.cells \ lam.cells) g (P w j))
 (hgl_emb : ∀ g u v, q6 ℚ n ν lam v.1 = q5 ℚ n ν lam g (q6 ℚ n ν lam u.1) →
  embP v = fun j => glAct ℚ n (ν.cells \ lam.cells) g (embP u j))
 (i : ι) : pairNuQ_MPW n ν lam :=
 let eWP := (ofInjective embP hembP_inj).symm
 ⟨⟨ {
  toFun := fun T => eWP ⟨P (pSg i T), hPW (pSg i T)⟩
  map_add' := fun a b => by
   have h : (⟨P (pSg i (a + b)), hPW (pSg i (a + b))⟩ : range embP) =
    ⟨P (pSg i a), hPW (pSg i a)⟩ + ⟨P (pSg i b), hPW (pSg i b)⟩ :=
    sE (by
     change P (pSg i (a + b)) = P (pSg i a) + P (pSg i b)
     rw [show pSg i (a + b) = (pSg i a : ι → TS ℚ n _) +
      pSg i b by ext j; by_cases h : j = i <;> simp [h], mA])
   rw [h, mA]
  map_smul' := fun c a => by
   have h : (⟨P (pSg i (c • a)), hPW (pSg i (c • a))⟩ : range embP) =
    c • ⟨P (pSg i a), hPW (pSg i a)⟩ :=
    sE (by
     change P (pSg i (c • a)) = c • P (pSg i a)
     rw [show pSg i (c • a) = c • (pSg i a : ι → TS ℚ n _) by
      ext j; by_cases h : j = i <;> simp [h], mX])
   rw [h, mX]; rfl },
  G0 n ν lam embP hembP_inj P hPW hPgl hgl_emb i⟩⟩
lemma G2 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (hlen : ν.colLen 0 ≤ n) :
 ∃ (ιMap : pairNuQ_MPW n ν lam →ₗ[PA ℚ (ν.cells \ lam.cells)]
  PA ℚ (ν.cells \ lam.cells))
  (π : PA ℚ (ν.cells \ lam.cells) →ₗ[PA ℚ (ν.cells \ lam.cells)]
   pairNuQ_MPW n ν lam),
  (∀ f, ∃ r, ιMap f = r * pS ℚ
   (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells))) ∧
  (∀ f, π (ιMap f) = f) := by
 let sk := ν.cells \ lam.cells
 let A := PA ℚ sk
 haveI : IsSemisimpleRing (SA ℚ sk.card) := w0 ℚ sk.card
 let algEq : A ≃ₐ[ℚ] SA ℚ sk.card := mapDomainAlgEquiv' ℚ (pE (equivFinOfCardEq (card_coe sk)))
 haveI : IsSemisimpleRing A := RingEquiv.isSemisimpleRing algEq.symm.toRingEquiv
 obtain ⟨ιMap, hι_mem, hι_inj⟩ := F9 n ν lam hsub hlen
 let imι : Submodule A A :=
  { carrier := Set.range ιMap
    add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [mA, ha, hb]⟩
    zero_mem' := ⟨0, mZ ιMap⟩
    smul_mem' := fun r _ ⟨a, ha⟩ => ⟨r • a, by rw [mX, ha]⟩ }
 obtain ⟨C, hC⟩ := ComplementedLattice.exists_isCompl imι
 let eι : pairNuQ_MPW n ν lam ≃ₗ[A] imι := ofBijective
  ( {
   toFun := fun f => ⟨ιMap f, f, rfl⟩
   map_add' := fun a b => sE (mA ιMap a b)
   map_smul' := fun r a => sE (mX ιMap r a) } : pairNuQ_MPW n ν lam →ₗ[A] imι)
  ⟨fun a b h => hι_inj (cA Subtype.val h), fun ⟨_, f, hf⟩ => ⟨f, sE hf⟩⟩
 let π : A →ₗ[A] pairNuQ_MPW n ν lam := eι.symm.toLinearMap.comp (Submodule.projectionOnto imι C hC)
 refine ⟨ιMap, π, hι_mem, fun f => ?_⟩
 change eι.symm (Submodule.projectionOnto imι C hC (ιMap f)) = f
 rw [show ιMap f = (⟨ιMap f, f, rfl⟩ : imι).1 from rfl,
  Submodule.projectionOnto_apply_left hC ⟨ιMap f, f, rfl⟩]
 exact eι.symm_apply_apply f
lemma G3 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 {ι : Type*} [Fintype ι] [DecidableEq ι]
 (embP : pPt ℚ n ν lam →ₗ[ℚ] (ι → TS ℚ n (ν.cells \ lam.cells)))
 (hembP_inj : Function.Injective embP)
 (P : (ι → TS ℚ n (ν.cells \ lam.cells)) →ₗ[ℚ]
  (ι → TS ℚ n (ν.cells \ lam.cells)))
 (hPW : ∀ w, P w ∈ range embP)
 (hPfix : ∀ w ∈ range embP, P w = w)
 (ιMap : pairNuQ_MPW n ν lam →ₗ[PA ℚ (ν.cells \ lam.cells)]
  PA ℚ (ν.cells \ lam.cells))
 (π : PA ℚ (ν.cells \ lam.cells) →ₗ[PA ℚ (ν.cells \ lam.cells)]
  pairNuQ_MPW n ν lam)
 (hι_mem : ∀ f, ∃ r, ιMap f = r * pS ℚ
  (aE ℚ (ν.cells \ lam.cells) * bE ℚ (ν.cells \ lam.cells)))
 (hπ_ι : ∀ f, π (ιMap f) = f)
 (pOf : ι → pairNuQ_MPW n ν lam)
 (hpOf : ∀ i T, (pOf i).val.1 T = (ofInjective embP hembP_inj).symm ⟨P (pSg i T), hPW (pSg i T)⟩) :
 Module.finrank ℚ (pPt ℚ n ν lam) ≤ Module.finrank ℚ (SkM ℚ n ν lam) := by
 let sk := ν.cells \ lam.cells
 let A := PA ℚ sk
 let W := range embP
 let eWP := (ofInjective embP hembP_inj).symm
 have hmem : ∀ u i, rA ℚ n sk (pS ℚ (ιMap (pOf i))) (embP u i) ∈ SkM ℚ n ν lam := fun u i => by
  obtain ⟨r, hr⟩ := hι_mem (pOf i)
  rw [r7]
  refine ⟨rA ℚ n sk (pS ℚ r) (embP u i), ?_⟩
  rw [hr, a6, a5]
  exact (cG (cA coe
   (rAm n sk (aE ℚ sk * bE ℚ sk) (pS ℚ r)))
   (embP u i)).symm
 let G : pPt ℚ n ν lam →ₗ[ℚ] SkM ℚ n ν lam :=
  { toFun := fun u => ⟨∑ i : ι, rA ℚ n sk (pS ℚ (ιMap (pOf i))) (embP u i),
     sum_mem (SkM ℚ n ν lam) fun i _ => hmem u i⟩
    map_add' := fun u1 u2 => sE (by simp [mA, sAD])
    map_smul' := fun c u => sE (by simp [mX, smul_sum]) }
 let L : SkM ℚ n ν lam →ₗ[ℚ] pPt ℚ n ν lam :=
  { toFun := fun ξ => (π 1).val.1 ξ.1
    map_add' := fun _ _ => mA _ _ _
    map_smul' := fun _ _ => mX _ _ _ }
 have hLG : ∀ u : pPt ℚ n ν lam, L (G u) = u := fun u => by
  change (π 1).val.1 (∑ i, rA ℚ n sk (pS ℚ (ιMap (pOf i))) (embP u i)) = u; rw [mSu]
  have hterm : ∀ i : ι, (π 1).val.1 (rA ℚ n sk (pS ℚ (ιMap (pOf i)))
   (embP u i)) = (pOf i).val.1 (embP u i) := fun i => by
   have hsm : (ιMap (pOf i) • π 1).val.1 (embP u i) =
    (π 1).val.1 (rA ℚ n sk (pS ℚ (ιMap (pOf i))) (embP u i)) :=
    sE (F1 (ιMap (pOf i)) (π 1).val (embP u i))
   rw [← hsm, ← π.map_smul, show ιMap (pOf i) • (1 : A) = ιMap (pOf i) from mO _, hπ_ι]
  simp_rw [hterm, hpOf]; apply (ofInjective embP hembP_inj).injective
  have hs : ∑ i : ι, eWP ⟨P (pSg i (embP u i)), hPW (pSg i (embP u i))⟩ =
   eWP ⟨P (embP u), hPW (embP u)⟩ := by
   have hd : embP u = ∑ i, pSg i (embP u i) := funext fun j => by
    rw [Finset.sum_apply, sSu j]
    · simp [pSg]
    · exact fun _ _ hb => by simp [pSg, hb.symm]
    · exact fun h => absurd (mUn j) h
   conv_rhs => rw [hd]
   have hsum : (⟨P (∑ i, pSg i (embP u i)), hPW (∑ i, pSg i (embP u i))⟩ : W) =
    ∑ i, ⟨P (pSg i (embP u i)), hPW (pSg i (embP u i))⟩ :=
    sE (by simp [mSu])
   rw [hsum, mSu]
  rw [hs, show (⟨P (embP u), hPW (embP u)⟩ : W) = ⟨embP u, u, rfl⟩ from
   sE (hPfix (embP u) ⟨u, rfl⟩)]
  exact eWP.symm_apply_apply ⟨embP u, u, rfl⟩
 exact LinearMap.finrank_le_finrank_of_injective (Function.LeftInverse.injective hLG)
lemma G4 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (hlen : ν.colLen 0 ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
 (embP : pPt ℚ n ν lam →ₗ[ℚ] (ι → TS ℚ n (ν.cells \ lam.cells)))
 (hembP_inj : Function.Injective embP)
 (hgl_emb : ∀ g u v, q6 ℚ n ν lam v.1 = q5 ℚ n ν lam g (q6 ℚ n ν lam u.1) →
  embP v = fun j => glAct ℚ n (ν.cells \ lam.cells) g (embP u j)) :
 Module.finrank ℚ (pPt ℚ n ν lam) ≤ Module.finrank ℚ (SkM ℚ n ν lam) := by
 obtain ⟨ιMap, π, hι_mem, hπ_ι⟩ := G2 n ν lam hsub hlen
 have hW_gl : ∀ g w, w ∈ range embP →
  (fun p => glAct ℚ n (ν.cells \ lam.cells) g (w p)) ∈ range embP := by
  rintro g _ ⟨u, rfl⟩; obtain ⟨v, hv⟩ := A8 n ν lam g u; exact ⟨v, hgl_emb g u v hv⟩
 obtain ⟨P, hPW, hPfix, hPgl⟩ := B9 (range embP) hW_gl
 exact G3 n ν lam hsub embP hembP_inj P hPW hPfix ιMap π hι_mem hπ_ι
  (G1 n ν lam embP hembP_inj P hPW hPgl hgl_emb) (fun _ _ => rfl)
theorem G5 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (hlen : ν.colLen 0 ≤ n) :
 Module.finrank ℚ (pPt ℚ n ν lam) ≤ Module.finrank ℚ (SkM ℚ n ν lam) := by
 let sk := ν.cells \ lam.cells
 let B := oVS ℚ
  (Dual ℚ (TS ℚ n ν.cells ⊗[ℚ] TS ℚ n lam.cells))
 let ι := ↥(oVI ℚ
  (Dual ℚ (TS ℚ n ν.cells ⊗[ℚ] TS ℚ n lam.cells))) × (sk → Fin n)
 letI : DecidableEq ι := Classical.decEq ι
 let hpolP (u : pPt ℚ n ν lam) (φ : Dual ℚ _) := Cc (D5 n ν lam hsub u φ)
 have hspec : ∀ u φ, (hpolP u φ).IsHomogeneous sk.card ∧ ∀ g : GLG (Fin n) ℚ,
   φ (q5 ℚ n ν lam g (q6 ℚ n ν lam u.1)) = eval (fun ij => g.val ij.1 ij.2) (hpolP u φ) :=
  fun u φ => Cs (D5 n ν lam hsub u φ)
 have hpol_gl : ∀ (g : GLG (Fin n) ℚ) u v φ f0,
  q6 ℚ n ν lam v.1 = q5 ℚ n ν lam g (q6 ℚ n ν lam u.1) →
  D8 (hpolP v φ) f0 = glAct ℚ n sk g (D8 (hpolP u φ) f0) := fun g u v φ f0 hgv =>
  E3 g (hspec u φ).1 (hspec v φ).1 (fun h => by
   rw [← (hspec v φ).2 h, hgv, ← A6, (hspec u φ).2 (h * g)]; rfl) f0
 let embP : pPt ℚ n ν lam →ₗ[ℚ] (ι → TS ℚ n sk) :=
  { toFun := fun u p => D8 (hpolP u (B p.1)) p.2
    map_add' := fun u1 u2 => funext fun p =>
     E6 (hspec (u1 + u2) (B p.1)).1 (hspec u1 (B p.1)).1 (hspec u2 (B p.1)).1
      (fun g => by
       rw [← (hspec (u1 + u2) (B p.1)).2 g, ← (hspec u1 (B p.1)).2 g, ← (hspec u2 (B p.1)).2 g]
       change B p.1 (q5 ℚ n ν lam g (q6 ℚ n ν lam (u1.1 + u2.1))) = _
       rw [mA, mA, mA]) p.2
    map_smul' := fun c u => funext fun p =>
     E7 c (hspec (c • u) (B p.1)).1 (hspec u (B p.1)).1
      (fun g => by
       rw [← (hspec (c • u) (B p.1)).2 g, ← (hspec u (B p.1)).2 g]
       change B p.1 (q5 ℚ n ν lam g (q6 ℚ n ν lam (c • u.1))) = _
       rw [mX, mX, mX, sEm]) p.2 }
 have hembP_inj : Function.Injective embP := by
  intro u1 u2 h
  have hm : u1.1 - u2.1 ∈ pPt ℚ n ν lam := by
   rw [sub_eq_add_neg, ← neg_one_smul ℚ u2.1]
   exact (pPt ℚ n ν lam).add_mem u1.2 ((pPt ℚ n ν lam).smul_mem (-1) u2.2)
  have h0 : embP ⟨u1.1 - u2.1, hm⟩ = 0 := by
   have : (⟨u1.1 - u2.1, hm⟩ : pPt ℚ n ν lam) + u2 = u1 := sE (sub_add_cancel _ _)
   have ha : embP ⟨u1.1 - u2.1, hm⟩ + embP u2 = embP u1 := by rw [← mA, this]
   rw [h] at ha; exact add_right_cancel (ha.trans (zero_add _).symm)
  have hz := E8 ⟨u1.1 - u2.1, hm⟩ (hpolP ⟨u1.1 - u2.1, hm⟩)
   (hspec ⟨u1.1 - u2.1, hm⟩) B (fun i f0 => cG h0 (i, f0))
  exact sE (sEZ.mp (cA Subtype.val hz))
 have hgl_emb : ∀ g u v, q6 ℚ n ν lam v.1 = q5 ℚ n ν lam g (q6 ℚ n ν lam u.1) →
  embP v = fun j => glAct ℚ n sk g (embP u j) := fun g u v hv =>
  funext fun p => hpol_gl g u v (B p.1) p.2 hv
 exact G4 n ν lam hsub hlen embP hembP_inj hgl_emb
lemma G6 {V W : Type*} [AddCommGroup V] [Module ℚ V]
 [Module.Finite ℚ V] [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
 (f : V →ₗ[ℚ] W) (hsurj : fS f)
 (heq : Module.finrank ℚ V = Module.finrank ℚ W) : Function.Injective f := by
 obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective f
  (range_eq_top.mpr hsurj)
 have hginj : Function.Injective g := fun a b h => by
  have ha : f (g a) = a := cA (fun φ => φ a) hg
  have hb : f (g b) = b := cA (fun φ => φ b) hg
  have := cA f h; rwa [ha, hb] at this
 have hgsurj : fS g :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g) heq.symm).mp hginj
 intro u1 u2 hu
 obtain ⟨y1, rfl⟩ := hgsurj u1; obtain ⟨y2, rfl⟩ := hgsurj u2
 have hy1 : f (g y1) = y1 := cA (fun φ => φ y1) hg
 have hy2 : f (g y2) = y2 := cA (fun φ => φ y2) hg
 rw [hy1, hy2] at hu; exact cA g hu
def G7 {V : Type*} (ac : AddCommMonoid V) (m : Module ℚ V) : AddCommGroup V :=
 letI := ac; letI := m
 { ac with
   neg := fun x => (-1 : ℚ) • x
   zsmul := fun z x => (z : ℚ) • x
   zsmul_zero' := fun x => by change ((0 : ℤ) : ℚ) • x = 0; rw [Int.cast_zero, zero_smul]
   zsmul_succ' := fun n x => by
    change (((n + 1 : ℕ) : ℤ) : ℚ) • x = (((n : ℕ) : ℤ) : ℚ) • x + x
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
   zsmul_neg' := fun n x => by
    change ((Int.negSucc n : ℤ) : ℚ) • x = (-1 : ℚ) • ((((n + 1 : ℕ) : ℤ) : ℚ) • x)
    rw [Int.cast_negSucc, Int.cast_natCast, sSS, neg_one_mul]
   neg_add_cancel := fun x => by
    rw [show (-1 : ℚ) • x + x = (-1 : ℚ) • x + (1 : ℚ) • x by rw [one_smul],
     ← add_smul, neg_add_cancel, zero_smul] }
theorem opMap_polyPart_equiv_Q (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν)
 (hlen : ν.colLen 0 ≤ n) :
 ∃ e : pPt ℚ n ν lam ≃ₗ[ℚ] SkM ℚ n ν lam, ∀ u, e u = opMap ℚ n ν lam hsub u.1 := by
 let f : pPt ℚ n ν lam →ₗ[ℚ] SkM ℚ n ν lam := (opMap ℚ n ν lam hsub).comp (pPt ℚ n ν lam).subtype
 haveI : Module.Finite ℚ (SM ℚ n ν) :=
  Module.Finite.of_injective (SM ℚ n ν).subtype (subtype_injective _)
 haveI : Module.Finite ℚ (SM ℚ n lam) :=
  Module.Finite.of_injective (SM ℚ n lam).subtype (subtype_injective _)
 haveI : Module.Finite ℚ (SM ℚ n ν ⊗[ℚ] SM ℚ n lam) :=
  Module.Finite.tensorProduct ℚ (SM ℚ n ν) (SM ℚ n lam)
 haveI : IsNoetherian ℚ (SM ℚ n ν ⊗[ℚ] SM ℚ n lam) := by
  convert isNoetherian_of_isNoetherianRing_of_finite ℚ (SM ℚ n ν ⊗[ℚ] SM ℚ n lam)
 have hfinP : Module.Finite ℚ (pPt ℚ n ν lam) :=
  Module.Finite.of_injective (pPt ℚ n ν lam).subtype (subtype_injective _)
 have hfinS : Module.Finite ℚ (SkM ℚ n ν lam) :=
  Module.Finite.of_injective (SkM ℚ n ν lam).subtype (subtype_injective _)
 have hsurj : fS f := opMap_surj_Q n ν lam hsub hlen
 have hle : Module.finrank ℚ (pPt ℚ n ν lam) ≤ Module.finrank ℚ (SkM ℚ n ν lam) :=
  G5 n ν lam hsub hlen
 have hge : Module.finrank ℚ (SkM ℚ n ν lam) ≤ Module.finrank ℚ (pPt ℚ n ν lam) :=
  LinearMap.finrank_le_finrank_of_surjective hsurj
 have heq : Module.finrank ℚ (pPt ℚ n ν lam) = Module.finrank ℚ (SkM ℚ n ν lam) :=
  le_antisymm hle hge
 have hinj : Function.Injective f := @G6 ↥(pPt ℚ n ν lam) ↥(SkM ℚ n ν lam)
   (G7 (pPt ℚ n ν lam).addCommMonoid (pPt ℚ n ν lam).module)
   (pPt ℚ n ν lam).module hfinP
   (G7 (SkM ℚ n ν lam).addCommMonoid (SkM ℚ n ν lam).module)
   (SkM ℚ n ν lam).module hfinS f hsurj heq
 exact ⟨ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩
def G8 {R : Type*} [CommRing R] {n : ℕ} {ν lam : YD}
 (f1 : ν.cells → Fin n) (f2 : lam.cells → Fin n) :
 Dual R (TS R n ν.cells ⊗[R] TS R n lam.cells) :=
 lift
  { toFun := fun x => {
     toFun := fun y => x f1 * y f2
     map_add' := fun _ _ => mAd _ _ _
     map_smul' := fun _ _ => by simp [sEm, mul_left_comm] }
    map_add' := fun _ _ => lmE fun _ => aMl _ _ _
    map_smul' := fun _ _ => lmE fun _ => by simp [sEm, mU] }
def Xm (R : Type*) [CommRing R] (n : ℕ) :
 Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
 fun i j => X (i, j)
def G9 {R : Type*} [CommRing R] {n : ℕ} {ν lam : YD}
 (f1 : ν.cells → Fin n) (f2 : lam.cells → Fin n) :
 TS R n ν.cells ⊗[R] TS R n lam.cells →ₗ[R]
  MvPolynomial (Fin n × Fin n) R :=
 lift
  { toFun := fun x =>
     { toFun := fun y =>
        (∑ h1, (∏ s : ν.cells, Xm R n (f1 s) (h1 s)) * C (x h1)) *
        (∑ h2, (∏ t : lam.cells, (Xm R n).adjugate (h2 t) (f2 t)) * C (y h2))
       map_add' := fun _ _ => by simp [mA, mAd, sAD]
       map_smul' := fun c y => by
        simp only [pSa, sEm, mM, RingHom.id_apply, Algebra.smul_def, algebraMap_eq]
        have hsum : ∑ h2, (∏ t : lam.cells, (Xm R n).adjugate (h2 t) (f2 t)) * (C c * C (y h2)) =
         C c * ∑ h2, (∏ t : lam.cells, (Xm R n).adjugate (h2 t) (f2 t)) *
         C (y h2) := by
         rw [mSm]; exact sc fun _ _ => by ring
        rw [hsum]; change _ * (C c * _) = C c * (_ * _); ring }
    map_add' := fun _ _ => lmE fun _ => by simp [mA, mAd, aMl, sAD]
    map_smul' := fun c x => lmE fun y => by
     simp only [coe_mk, AddHom.coe_mk, pSa, sEm, mM,
      RingHom.id_apply, Algebra.smul_def, algebraMap_eq, LinearMap.smul_apply]
     have hsum : ∑ h1, (∏ s : ν.cells, Xm R n (f1 s) (h1 s)) * (C c * C (x h1)) =
      C c * ∑ h1, (∏ s : ν.cells, Xm R n (f1 s) (h1 s)) *
      C (x h1) := by
      rw [mSm]; exact sc fun _ _ => by ring
     rw [hsum]; change (C c * _) * _ = C c * (_ * _); ring }
lemma H0 {R : Type*} [Field R] {n : ℕ} {ν lam : YD}
 (f1 : ν.cells → Fin n) (f2 : lam.cells → Fin n)
 (g0 : GLG (Fin n) R)
 (w : TS R n ν.cells ⊗[R] TS R n lam.cells) :
 eval (fun ij => g0.val ij.1 ij.2) (G9 f1 f2 w) =
 g0.val.det ^ lam.cells.card * G8 f1 f2 (q5 R n ν lam g0 w) := by
 have hadj : ∀ i j, eval (fun ij => g0.val ij.1 ij.2) ((Xm R n).adjugate i j) =
  g0.val.det * (g0⁻¹).val i j := fun i j => by
  have hinv : g0.val.adjugate = g0.val.det • (g0⁻¹).val := by
   calc g0.val.adjugate = (g0⁻¹).val * (g0.val * g0.val.adjugate) := by
         rw [← Matrix.mul_assoc, show (g0⁻¹).val * g0.val = 1 from
          cA Units.val (inv_mul_cancel g0), Matrix.one_mul]
    _ = g0.val.det • (g0⁻¹).val := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hmap : eval (fun ij => g0.val ij.1 ij.2) ((Xm R n).adjugate i j) = g0.val.adjugate i j := by
   simp only [Matrix.adjugate_apply, det_apply, mSu, mM, map_prod,
    Matrix.updateRow_apply, Xm, eval_X, eval_C,
    apply_ite (eval _)]
   exact sc fun σ _ => by
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mM, map_intCast, map_prod];
     congr 1
    exact prod_congr rfl fun k _ => by
     by_cases hk : σ k = j
     · simp only [hk, Matrix.updateRow_apply, ↓reduceIte, pSA]
       by_cases hki : k = i <;> simp [hki]
     · simp [hk, Matrix.updateRow_apply]
  rw [hmap, hinv]; rfl
 induction w using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp [mA, ha, hb, mAd]
 | tmul x y =>
  simp only [G9, G8, q5, map_tmul, lift.tmul, coe_mk, AddHom.coe_mk, mM, mSu, map_prod, eval_C,
   Xm, eval_X, hadj]
  have hprod : ∀ h2 : lam.cells → Fin n, (∏ t : lam.cells, g0.val.det * (g0⁻¹).val (h2 t) (f2 t)) =
   g0.val.det ^ lam.cells.card * ∏ t : lam.cells, (g0⁻¹).val (h2 t) (f2 t) := fun h2 => by
   rw [prod_mul_distrib, prod_const, card_univ, card_coe]
  simp_rw [hprod, mU, ← mSm]; rw [← mU, mCm _ (g0.val.det ^ lam.cells.card), mU]; rfl
def H1 {K : Type*} [Field K] [CharZero K] {n : ℕ}
 (S : Finset (ℕ × ℕ)) (x : TS ℚ n S) : TS K n S :=
 fun f => algebraMap ℚ K (x f)
def H2 {K : Type*} [Field K] [CharZero K] {n : ℕ}
 (r : ↥(oVI ℚ K))
 (S : Finset (ℕ × ℕ)) (x : TS K n S) : TS ℚ n S :=
 fun f => (oVS ℚ K).coord r (x f)
def H3 (K : Type*) [Field K] [CharZero K] (S : Finset (ℕ × ℕ)) :
 PA ℚ S →ₐ[ℚ] PA K S :=
 mapAlgHom (EP S) (Algebra.ofId ℚ K)
lemma H4 {K : Type*} [Field K] [CharZero K] {n : ℕ}
 (r : ↥(oVI ℚ K)) (S : Finset (ℕ × ℕ))
 (z : PA ℚ S) (x : TS K n S) :
 H2 r S (rA K n S (H3 K S z) x) = rA ℚ n S z (H2 r S x) := by
 induction z using induction_linear with
 | zero => funext; simp [mZ, rAz, H2]
 | add a b ha hb =>
  rw [mA, rAa, rAa, LinearMap.add_apply, LinearMap.add_apply]; funext f
  change (oVS ℚ K).coord r
   (rA K n S (H3 K S a) x f + rA K n S (H3 K S b) x f) =
   rA ℚ n S a (H2 r S x) f + rA ℚ n S b (H2 r S x) f
  rw [mA, ← cG ha f, ← cG hb f]; rfl
 | single σ c =>
  rw [show H3 K S (single σ c) = single σ (algebraMap ℚ K c) from mapAlgHom_single _ _ _]
  funext f; change (oVS ℚ K).coord r (rA K n S (single σ _) x f) = _
  rw [rAs, rAs, ← Algebra.smul_def, mX, sEm]; rfl
lemma H5 {K : Type*} [Field K] [CharZero K] {n : ℕ}
 (S : Finset (ℕ × ℕ)) (z : PA ℚ S) (x : TS ℚ n S) :
 H1 (K := K) S (rA ℚ n S z x) = rA K n S (H3 K S z) (H1 (K := K) S x) := by
 induction z using induction_linear with
 | zero => simp [mZ, rAz]; funext; simp [H1]
 | add a b ha hb =>
  rw [mA, rAa, rAa, LinearMap.add_apply, LinearMap.add_apply]; funext f
  change algebraMap ℚ K (rA ℚ n S a x f + rA ℚ n S b x f) = rA K n S (H3 K S a) (H1 S x) f +
   rA K n S (H3 K S b) (H1 S x) f
  rw [mA]; exact congrArg₂ (· + ·) (cG ha f) (cG hb f)
 | single σ c =>
  rw [show H3 K S (single σ c) = single σ (algebraMap ℚ K c) from mapAlgHom_single _ _ _]
  funext f; change algebraMap ℚ K (rA ℚ n S (single σ c) x f) = _
  rw [rAs, rAs, mM]; rfl
lemma H6 (K : Type*) [Field K] [CharZero K] (S : Finset (ℕ × ℕ)) :
 H3 K S (aE ℚ S) = aE K S := by
 rw [q7, q7, P1.aE, P1.aE, mSu]; exact sc fun σ _ => by simp [H3, mapAlgHom_single]
lemma H7 (K : Type*) [Field K] [CharZero K] (S : Finset (ℕ × ℕ)) :
 H3 K S (bE ℚ S) = bE K S := by
 rw [q8, q8, P1.bE, P1.bE, mSu]; exact sc fun τ _ => by simp [H3, mapAlgHom_single]
def H8 (K : Type*) [Field K] [CharZero K] (n : ℕ) (S : YD)
 (x : SM ℚ n S) : SM K n S :=
 ⟨H1 S.cells x.1, by
  have hx : x.1 ∈ range (rA ℚ n S.cells (bE ℚ S.cells * aE ℚ S.cells)) :=
   Eq.mp (cA (x.1 ∈ ·) (r6 ℚ n S)) x.2
  rw [r6 K n S]
  obtain ⟨T, hT⟩ := hx
  refine ⟨H1 S.cells T, ?_⟩
  have := H5 (K := K) S.cells (bE ℚ _ * aE ℚ _) T
  rw [mM, H6, H7, hT] at this; exact this.symm⟩
def H9 (K : Type*) [Field K] [CharZero K] (n : ℕ)
 (ν lam : YD) :
 SM ℚ n ν ⊗[ℚ] SM ℚ n lam →ₗ[ℚ] SM K n ν ⊗[K] SM K n lam :=
 lift
  { toFun := fun x =>
     { toFun := fun y => H8 K n ν x ⊗ₜ[K] H8 K n lam y
       map_add' := fun y1 y2 => by
        rw [show H8 K n lam (y1 + y2) = H8 K n lam y1 + H8 K n lam y2 from
         sE (funext fun _ => mA _ _ _), tmul_add]
       map_smul' := fun c y => by
        change H8 K n ν x ⊗ₜ[K] H8 K n lam (c • y) = c • (H8 K n ν x ⊗ₜ[K] H8 K n lam y)
        rw [show H8 K n lam (c • y) = algebraMap ℚ K c • H8 K n lam y from
         sE (funext fun _ => mM _ _ _), tmul_smul,
         aMS] }
    map_add' := fun x1 x2 => lmE fun y => by
     change H8 K n ν (x1 + x2) ⊗ₜ[K] H8 K n lam y = H8 K n ν x1 ⊗ₜ[K] H8 K n lam y +
      H8 K n ν x2 ⊗ₜ[K] H8 K n lam y
     rw [show H8 K n ν (x1 + x2) = H8 K n ν x1 + H8 K n ν x2 from
      sE (funext fun _ => mA _ _ _), add_tmul]
    map_smul' := fun c x => lmE fun y => by
     change H8 K n ν (c • x) ⊗ₜ[K] H8 K n lam y = c • (H8 K n ν x ⊗ₜ[K] H8 K n lam y)
     rw [show H8 K n ν (c • x) = algebraMap ℚ K c • H8 K n ν x from
      sE (funext fun _ => mM _ _ _), smul_tmul',
      aMS] }
lemma I0 {K : Type*} [Field K] [CharZero K] {n : ℕ}
 (S : Finset (ℕ × ℕ)) (w : TS K n S) :
 open Classical in
 let B := oVS ℚ K
 let s := univ.biUnion fun f1 => (B.repr (w f1)).support
 w = ∑ r ∈ s, B r • H1 S (H2 r S w) := by
 classical
 intro B s; funext f1
 have hsum1 : w f1 = ∑ r ∈ (B.repr (w f1)).support, B.repr (w f1) r • B r := by
  have h := (B.linearCombination_repr (w f1)).symm
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h; exact h
 have hsum2 : ∑ r ∈ (B.repr (w f1)).support, B.repr (w f1) r • B r =
  ∑ r ∈ s, B.repr (w f1) r • B r :=
  sum_subset (by
   dsimp only [s]
   exact subset_biUnion_of_mem (fun f2 => (B.repr (w f2)).support)
    (mUn f1)) (fun _ _ hr => by simp [Finsupp.notMem_support_iff.mp hr])
 calc w f1 = ∑ r ∈ s, B.repr (w f1) r • B r := hsum1.trans hsum2
  _ = ∑ r ∈ s, B r * algebraMap ℚ K (B.coord r (w f1)) :=
   sc fun r _ => by rw [Algebra.smul_def, mCm, B.coord_apply]
  _ = (∑ r ∈ s, B r • H1 S (H2 r S w)) f1 := by simp [Finset.sum_apply, pSa, sEm, H1, H2, B]
lemma I1 {K : Type*} [Field K] [CharZero K] (n : ℕ)
 (ν lam : YD) (w : SM K n ν ⊗[K] SM K n lam) :
 let B := oVS ℚ K
 ∃ (s : Finset ↥(oVI ℚ K))
  (uQ : ↥(oVI ℚ K) → SM ℚ n ν ⊗[ℚ] SM ℚ n lam),
  w = ∑ r ∈ s, B r • H9 K n ν lam (uQ r) := by
 classical
 intro B
 have hsch : ∀ {S : YD} (x : SM K n S), ∃ (s : Finset ↥(oVI ℚ K))
   (xQ : ↥(oVI ℚ K) → SM ℚ n S),
   x.1 = ∑ r ∈ s, B r • H1 S.cells (xQ r).1 := fun {S} x => by
  let s := univ.biUnion fun f1 => (B.repr (x.1 f1)).support
  refine ⟨s, fun r => ⟨H2 r S.cells x.1, by
   have hx2 : x.1 ∈ range (rA K n S.cells (bE K S.cells * aE K S.cells)) :=
    Eq.mp (cA (x.1 ∈ ·) (r6 K n S)) x.2
   rw [r6 ℚ n S]
   obtain ⟨T, hT⟩ := hx2
   refine ⟨H2 r S.cells T, ?_⟩
   have := H4 (K := K) r S.cells (bE ℚ _ * aE ℚ _) T
   rw [mM, H6, H7, hT] at this; exact this.symm⟩, I0 S.cells x.1⟩
 induction w using TensorProduct.induction_on with
 | zero => exact ⟨∅, fun _ => 0, sum_empty.symm⟩
 | add a b ha hb =>
  obtain ⟨sa, ua, hea⟩ := ha; obtain ⟨sb, ub, heb⟩ := hb
  let ua' := fun r => if r ∈ sa then ua r else 0
  let ub' := fun r => if r ∈ sb then ub r else 0
  refine ⟨sa ∪ sb, fun r => ua' r + ub' r, ?_⟩
  have hsubA : ∑ r ∈ sa, B r • H9 K n ν lam (ua r) = ∑ r ∈ sa ∪ sb, B r • H9 K n ν lam (ua' r) := by
   trans ∑ r ∈ sa, B r • H9 K n ν lam (ua' r)
   · exact sc fun r hr => by simp [ua', hr]
   · exact sum_subset subset_union_left fun r _ hr => by simp [ua', hr]
  have hsubB : ∑ r ∈ sb, B r • H9 K n ν lam (ub r) = ∑ r ∈ sa ∪ sb, B r • H9 K n ν lam (ub' r) := by
   trans ∑ r ∈ sb, B r • H9 K n ν lam (ub' r)
   · exact sc fun r hr => by simp [ub', hr]
   · exact sum_subset subset_union_right fun r _ hr => by simp [ub', hr]
  rw [hea, heb, hsubA, hsubB, ← sAD]; exact sc fun r _ => by rw [← smul_add, ← mA]
 | tmul x y =>
  obtain ⟨sx, xQ, hx⟩ := hsch x; obtain ⟨sy, yQ, hy⟩ := hsch y
  let s := sx.biUnion fun a => sy.biUnion fun b => (B.repr (B a * B b)).support
  refine ⟨s, fun r => ∑ a ∈ sx, ∑ b ∈ sy, (B.coord r (B a * B b)) • (xQ a ⊗ₜ[ℚ] yQ b), ?_⟩
  have hx' : x = ∑ a ∈ sx, B a • H8 K n ν (xQ a) := sE (by
   simpa [H8, Submodule.coe_sum, coe_smul_of_tower] using hx)
  have hy' : y = ∑ b ∈ sy, B b • H8 K n lam (yQ b) := sE (by
   simpa [H8, Submodule.coe_sum, coe_smul_of_tower] using hy)
  have htm : x ⊗ₜ[K] y = ∑ a ∈ sx, ∑ b ∈ sy, (B a * B b) • H9 K n ν lam (xQ a ⊗ₜ[ℚ] yQ b) := by
   conv_lhs => rw [hx', hy']
   rw [sum_tmul]
   refine sc fun a _ => ?_
   rw [tmul_sum]
   refine sc fun b _ => ?_
   rw [← smul_tmul', tmul_smul, sSS]; rfl
  rw [htm]
  have hrhs : ∑ r ∈ s, B r • H9 K n ν lam
   (∑ a ∈ sx, ∑ b ∈ sy, B.coord r (B a * B b) • (xQ a ⊗ₜ[ℚ] yQ b)) =
   ∑ a ∈ sx, ∑ b ∈ sy, ∑ r ∈ s, B r • (B.coord r (B a * B b) • H9 K n ν lam (xQ a ⊗ₜ[ℚ] yQ b)) := by
   simp_rw [mSu, mX, smul_sum]; rw [sum_comm]; exact sc fun _ _ => sum_comm
  rw [hrhs]
  refine sc fun a ha => sc fun b hb => ?_
  have hBa : B a * B b = ∑ r ∈ s, B.repr (B a * B b) r • B r := by
   have h1 : B a * B b = ∑ r ∈ (B.repr (B a * B b)).support, B.repr (B a * B b) r • B r := by
    have h := (B.linearCombination_repr (B a * B b)).symm
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h; exact h
   exact h1.trans (sum_subset (fun r hr =>
    mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨b, hb, hr⟩⟩)
    (fun _ _ hr => by simp [Finsupp.notMem_support_iff.mp hr]))
  calc (B a * B b) • H9 K n ν lam (xQ a ⊗ₜ[ℚ] yQ b)
    = (∑ r ∈ s, B.repr (B a * B b) r • B r) • H9 K n ν lam (xQ a ⊗ₜ[ℚ] yQ b) :=
     cA (· • H9 K n ν lam (xQ a ⊗ₜ[ℚ] yQ b)) hBa
   _ = ∑ r ∈ s, B r • (B.coord r (B a * B b) • H9 K n ν lam (xQ a ⊗ₜ[ℚ] yQ b)) := by
        rw [sum_smul]; exact sc fun r _ => by
         rw [Algebra.smul_def, mCm, mul_smul, B.coord_apply]
         congr 1; exact aMS K (B.repr (B a * B b) r) _
lemma I2 {K : Type*} [Field K] [CharZero K] {n : ℕ}
 {ν lam : YD} (f1 : ν.cells → Fin n) (f2 : lam.cells → Fin n)
 (v : SM ℚ n ν ⊗[ℚ] SM ℚ n lam) :
 MvPolynomial.map (algebraMap ℚ K) (G9 f1 f2 (q6 ℚ n ν lam v)) =
 G9 f1 f2 (q6 K n ν lam (H9 K n ν lam v)) := by
 have hadj : ∀ i j, MvPolynomial.map (algebraMap ℚ K) ((Xm ℚ n).adjugate i j) =
  (Xm K n).adjugate i j := fun i j => by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, det_apply, det_apply, mSu]
  refine sc fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mM, map_intCast, map_prod]; congr
   1
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : σ k = j
  · simp only [Matrix.updateRow_apply, hk, ↓reduceIte, pSA]
    by_cases hki : k = i <;> simp [hki]
  · simp only [Matrix.updateRow_apply, hk, ↓reduceIte, Xm, map_X]
 induction v using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp [mA, ha, hb]
 | tmul x y =>
  change MvPolynomial.map (algebraMap ℚ K)
   ((∑ h1 : ν.cells → Fin n, (∏ s, Xm ℚ n (f1 s) (h1 s)) * C (x.1 h1)) *
    (∑ h2 : lam.cells → Fin n, (∏ t, (Xm ℚ n).adjugate (h2 t) (f2 t)) * C (y.1 h2))) =
   ((∑ h1 : ν.cells → Fin n, (∏ s, Xm K n (f1 s) (h1 s)) * C (algebraMap ℚ K (x.1 h1))) *
    (∑ h2 : lam.cells → Fin n, (∏ t, (Xm K n).adjugate (h2 t) (f2 t)) * C (algebraMap ℚ K (y.1
     h2))))
  rw [mM, mSu, mSu]; congr 1
  · exact sc fun h1 _ => by
     rw [mM, map_prod, map_C]; congr 1; exact prod_congr rfl fun s _ => by simp [Xm]
  · exact sc fun h2 _ => by
     rw [mM, map_prod, map_C]; congr 1; exact prod_congr rfl fun t _ => hadj (h2 t) (f2 t)
lemma I3 {K : Type*} [Field K] [CharZero K]
 (n : ℕ) (ν lam : YD) (u : pPt ℚ n ν lam) :
 H9 K n ν lam u.1 ∈ pPt K n ν lam := fun φ => by
 have hcp : ∀ f1 f2, ∃ p : MvPolynomial (Fin n × Fin n) ℚ, ∀ g : GLG (Fin n) K,
   G8 (R := K) f1 f2 (q5 K n ν lam g (q6 K n ν lam (H9 K n ν lam u.1))) =
    eval (fun ij => g.val ij.1 ij.2) (MvPolynomial.map (algebraMap ℚ K) p) := by
  intro f1 f2; obtain ⟨p, hp⟩ := u.2 (G8 f1 f2); refine ⟨p, fun g => ?_⟩
  have hmap_num := I2 (K := K) f1 f2 u.1
  have hpoly : G9 f1 f2 (q6 ℚ n ν lam u.1) = (Xm ℚ n).det ^ lam.cells.card * p := P6.m9 fun g0 => by
    rw [H0 f1 f2 g0, hp g0, mM, map_pow]; congr 1; simp [det_apply, mSu, map_prod, Xm]
  have hdet_ne : g.val.det ≠ 0 := by
   have h1 : g.val * (g⁻¹).val = 1 := cA Units.val (mul_inv_cancel g)
   have h2 : g.val.det * (g⁻¹).val.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
   exact left_ne_zero_of_mul_eq_one h2
  apply mul_left_cancel₀ (pow_ne_zero _ hdet_ne)
  rw [← H0 f1 f2 g, ← hmap_num, hpoly, mM, map_pow, mM, map_pow]
  congr 1; rw [eval_map]
  change (eval₂Hom (algebraMap ℚ K) (fun ij => g.val ij.1 ij.2) (Xm ℚ n).det) ^ _ = _
  congr 1; rw [det_apply, det_apply, mSu]
  exact sc fun σ _ => by
   rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mM, map_intCast, map_prod]
   congr 1; exact prod_congr rfl fun k _ => by simp [Xm]
 have hdual : φ = ∑ f1, ∑ f2, φ (pSg f1 1 ⊗ₜ[K] pSg f2 1) • G8 f1 f2 := lmE fun w => by
   induction w using TensorProduct.induction_on with
   | zero => simp | add a b ha hb => simp [mA, ha, hb]
   | tmul x y =>
    conv_lhs => rw [show x = ∑ f1, x f1 • pSg f1 (1 : K) by ext; simp [pSA],
     show y = ∑ f2, y f2 • pSg f2 (1 : K) by ext; simp [pSA]]
    simp only [sum_tmul, tmul_sum, tmul_smul, mSu, mX, G8, lift.tmul,
     coe_mk, AddHom.coe_mk, sEm, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [sum_comm]
    refine sc fun f2 _ => ?_
    rw [mSm]
    refine sc fun f1 _ => ?_
    rw [← smul_tmul', mX, sEm]; ring
 rw [hdual]
 have hmem : ∀ (s : Finset ((ν.cells → Fin n) × (lam.cells → Fin n))),
  ∃ p : MvPolynomial (Fin n × Fin n) K, ∀ g, (∑ q ∈ s, φ (pSg q.1 1 ⊗ₜ[K] pSg q.2 1) • G8 q.1 q.2)
    (q5 K n ν lam g (q6 K n ν lam (H9 K n ν lam u.1))) =
   eval (fun ij => g.val ij.1 ij.2) p := fun s => by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => by simp⟩
  | insert q s hq ih =>
   obtain ⟨p1, h1⟩ := hcp q.1 q.2; obtain ⟨p2, h2⟩ := ih
   exact ⟨C (φ (pSg q.1 1 ⊗ₜ[K] pSg q.2 1)) * MvPolynomial.map (algebraMap ℚ K) p1 + p2, fun g => by
     simp [sum_insert hq, h1 g, h2 g, mA, mM]⟩
 obtain ⟨p, hp⟩ := hmem univ
 exact ⟨p, fun g => by simpa [sum_prod_type] using hp g⟩
theorem opMap_polyPart_equiv {K : Type*} [Field K] [CharZero K]
 (n : ℕ) (ν lam : YD) (hsub : lam ≤ ν) (hlen : ν.colLen 0 ≤ n) :
 ∃ e : pPt K n ν lam ≃ₗ[K] SkM K n ν lam, ∀ u, e u = opMap K n ν lam hsub u.1 := by
 classical
 let B := oVS ℚ K
 have hlift_op : ∀ u, (opMap K n ν lam hsub (H9 K n ν lam u)).1 =
  H1 _ (opMap ℚ n ν lam hsub u).1 := by
  intro u; induction u using TensorProduct.induction_on with
  | zero => funext; simp [H1]
  | add a b ha hb => rw [mA, mA, Submodule.coe_add, ha, hb]; funext; simp [H1, mA]
  | tmul x y =>
   funext f1
   change (opMap K n ν lam hsub (H8 K n ν x ⊗ₜ[K] H8 K n lam y)).1 f1 =
    algebraMap ℚ K ((opMap ℚ n ν lam hsub (x ⊗ₜ[ℚ] y)).1 f1)
   rw [oAE (K := K) n ν lam hsub (H8 K n ν x) (H8 K n lam y) f1, oAE (K := ℚ) n ν lam hsub x y f1]
   change ∑ f2, _ = algebraMap ℚ K (∑ f2, _)
   rw [mSu]; refine sc fun f2 _ => ?_
   rw [mM]; congr 1
   have := H5 (K := K) (ν.cells \ lam.cells) (aE ℚ _) (fun f1' => x.1 (cI hsub f1' f2))
   rw [H6] at this; exact (cG this f1).symm
 have hlift_poly : ∀ u : pPt ℚ n ν lam, H9 K n ν lam u.1 ∈ pPt K n ν lam := I3 n ν lam
 let f : pPt K n ν lam →ₗ[K] SkM K n ν lam := (opMap K n ν lam hsub).comp (pPt K n ν lam).subtype
 obtain ⟨eQ, heQ⟩ := opMap_polyPart_equiv_Q n ν lam hsub hlen
 have hsurj : fS f := fun η => by
  let s := univ.biUnion fun f1 => (B.repr (η.1 f1)).support
  have hs : η.1 = ∑ r ∈ s, B r • H1 _ (H2 r _ η.1) := I0 _ η.1
  have hηQ : ∀ r : ↥(oVI ℚ K), H2 r _ η.1 ∈ SkM ℚ n ν lam := fun r => by
   have hη2 : η.1 ∈ range (rA K n (ν.cells \ lam.cells)
    (aE K (ν.cells \ lam.cells) * bE K (ν.cells \ lam.cells))) :=
    Eq.mp (cA (η.1 ∈ ·) (r7 K n ν lam)) η.2
   rw [r7 ℚ n ν lam]
   obtain ⟨T, hT⟩ := hη2
   refine ⟨H2 r _ T, ?_⟩
   have := H4 (K := K) r (ν.cells \ lam.cells) (aE ℚ _ * bE ℚ _) T
   rw [mM, H6, H7, hT] at this; exact this.symm
  choose uQ huQ using fun r => eQ.surjective ⟨H2 r _ η.1, hηQ r⟩
  refine ⟨⟨∑ r ∈ s, B r • H9 K n ν lam (uQ r).1, sum_mem _ fun r _ =>
   smul_mem _ _ (hlift_poly (uQ r))⟩, sE ?_⟩
  change (opMap K n ν lam hsub (∑ r ∈ s, B r • H9 K n ν lam (uQ r).1)).1 = η.1
  rw [hs, mSu, Submodule.coe_sum]
  exact sc fun r _ => by rw [mX, coe_smul_of_tower, hlift_op, ← heQ (uQ r), huQ r]
 have hinj : Function.Injective f := by
  have hker : ∀ u : pPt K n ν lam, f u = 0 → u = 0 := fun u hu => by
   obtain ⟨s, uQ, hu_eq⟩ := I1 n ν lam u.1
   have hpolyQ : ∀ r ∈ s, uQ r ∈ pPt ℚ n ν lam := fun r hr φQ => by
    let φK : Dual K (TS K n ν.cells ⊗[K] TS K n lam.cells) :=
     ∑ f1, ∑ f2, algebraMap ℚ K (φQ (pSg f1 1 ⊗ₜ[ℚ] pSg f2 1)) • G8 f1 f2
    obtain ⟨p, hp⟩ := u.2 φK
    let pr : MvPolynomial (Fin n × Fin n) ℚ := ∑ α ∈ p.support, monomial α (B.coord r (p.coeff α))
    refine ⟨pr, fun g => ?_⟩
    let gK : GLG (Fin n) K := ⟨g.val.map (algebraMap ℚ K), (g⁻¹).val.map (algebraMap ℚ K), (by
       ext i j
       have h := cG (cG (show g.val * (g⁻¹).val = 1 from by
        change (g * g⁻¹).val = 1; rw [mul_inv_cancel]; rfl) i) j
       simpa [Matrix.mul_apply, one_apply, mSu, mM] using
        cA (algebraMap ℚ K) h),
      (by
       ext i j
       have h := cG (cG (show (g⁻¹).val * g.val = 1 from by
        change (g⁻¹ * g).val = 1; rw [inv_mul_cancel]; rfl) i) j
       simpa [Matrix.mul_apply, one_apply, mSu, mM] using
        cA (algebraMap ℚ K) h)⟩
    have hcoord := cA (B.coord r) (hp gK)
    have hφ_lift : ∀ v : SM ℚ n ν ⊗[ℚ] SM ℚ n lam,
     φK (q5 K n ν lam gK (q6 K n ν lam (H9 K n ν lam v))) =
     algebraMap ℚ K (φQ (q5 ℚ n ν lam g (q6 ℚ n ν lam v))) := fun v => by
     induction v using TensorProduct.induction_on with
     | zero => simp | add a b ha hb => simp [mA, ha, hb]
     | tmul x y =>
      have hφ_eq : φQ (glAct ℚ n ν.cells g x.1 ⊗ₜ[ℚ] gDA ℚ n lam.cells g y.1) =
       ∑ f1, ∑ f2, φQ (pSg f1 1 ⊗ₜ[ℚ] pSg f2 1) *
        (glAct ℚ n ν.cells g x.1 f1 * gDA ℚ n lam.cells g y.1 f2) := by
       have hgx : glAct ℚ n ν.cells g x.1 = ∑ f1, glAct ℚ n ν.cells g x.1 f1 • pSg f1 (1 : ℚ) := by
        ext; simp [pSA]
       have hgy : gDA ℚ n lam.cells g y.1 = ∑ f2, gDA ℚ n lam.cells g y.1 f2 • pSg f2 (1 : ℚ) := by
        ext; simp [pSA]
       conv_lhs => rw [hgx, hgy]
       simp only [sum_tmul, tmul_sum, tmul_smul, mSu, mX, sEm]; rw [sum_comm]
       refine sc fun f2 _ => ?_
       rw [mSm]
       refine sc fun f1 _ => ?_
       rw [← smul_tmul', mX, sEm]; ring
      change φK (glAct K n ν.cells gK (H1 ν.cells x.1) ⊗ₜ[K] gDA K n lam.cells gK (H1 lam.cells
       y.1)) = algebraMap ℚ K (φQ (glAct ℚ n ν.cells g x.1 ⊗ₜ[ℚ] gDA ℚ n lam.cells g y.1))
      rw [hφ_eq, mSu]
      simp only [φK, H9, q6, q5, map_tmul, lift.tmul, coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
       LinearMap.smul_apply, G8, sEm]
      refine sc fun f1 _ => by
       rw [mSu]; refine sc fun f2 _ => ?_
       rw [mM, mM]; congr 1; congr 1
       · change ∑ h1, (∏ s, algebraMap ℚ K (g.val (f1 s) (h1 s))) * algebraMap ℚ K (x.1 h1) =
          algebraMap ℚ K (∑ h1, (∏ s, g.val (f1 s) (h1 s)) * x.1 h1)
         simp [mSu, mM, map_prod]
       · change ∑ h2, (∏ t, algebraMap ℚ K ((g⁻¹).val (h2 t) (f2 t))) * algebraMap ℚ K (y.1 h2) =
          algebraMap ℚ K (∑ h2, (∏ t, (g⁻¹).val (h2 t) (f2 t)) * y.1 h2)
         simp [mSu, mM, map_prod]
    rw [hu_eq, mSu, mSu, mSu] at hcoord
    have hlhs : B.coord r (∑ r' ∈ s, B r' * φK (q5 K n ν lam gK (q6 K n ν lam (H9 K n ν lam (uQ
     r'))))) =
     φQ (q5 ℚ n ν lam g (q6 ℚ n ν lam (uQ r))) := by
     rw [mSu, sSu r]
     · rw [hφ_lift, mCm, ← Algebra.smul_def, mX, sEm, B.coord_apply,
        B.repr_self, Finsupp.single_eq_same, mO]
     · intro r' _ hne; rw [hφ_lift, mCm, ← Algebra.smul_def, mX, sEm,
        B.coord_apply, B.repr_self, Finsupp.single_eq_of_ne hne.symm, mZe]
     · intro hm; exact absurd hr hm
    have hlhs' : ∑ r' ∈ s, φK (q5 K n ν lam gK (q6 K n ν lam (B r' • H9 K n ν lam (uQ r')))) =
     ∑ r' ∈ s, B r' * φK (q5 K n ν lam gK (q6 K n ν lam (H9 K n ν lam (uQ r')))) :=
     sc fun _ _ => by simp [mX, sEm]
    rw [show (∑ r' ∈ s, φK (q5 K n ν lam gK (q6 K n ν lam (B r' • H9 K n ν lam (uQ r'))))) = _ from
     hlhs',
     hlhs] at hcoord
    have hrhs : B.coord r (eval (fun ij => gK.val ij.1 ij.2) p) =
     eval (fun ij => g.val ij.1 ij.2) pr := by
     simp only [pr, mSu]
     conv_lhs => rw [eval_eq', mSu]
     rw [show (∑ α ∈ p.support, eval (fun ij => g.val ij.1 ij.2)
      (monomial α (B.coord r (p.coeff α)))) =
      ∑ α ∈ p.support, B.coord r (p.coeff α) * α.prod (fun ij k => g.val ij.1 ij.2 ^ k) from
      sc fun _ _ => eval_monomial]
     exact sc fun α _ => by
      have hpr : (∏ i, gK.val i.1 i.2 ^ α i) =
       algebraMap ℚ K (α.prod (fun ij k => g.val ij.1 ij.2 ^ k)) := by
       rw [← Finsupp.prod_fintype α (fun ij k => gK.val ij.1 ij.2 ^ k) (fun _ => pow_zero _)]
       simp [Finsupp.prod, map_prod, map_pow, gK]
      rw [hpr, mCm, ← Algebra.smul_def, mX, sEm, mCm]
    exact hcoord.trans hrhs
   have hsum_op : ∑ r ∈ s, B r • H1 (K := K) (ν.cells \ lam.cells)
    (opMap ℚ n ν lam hsub (uQ r)).1 = 0 := by
    have h0 : (opMap K n ν lam hsub u.1).1 = 0 := cA Subtype.val hu
    have h1 : (∑ r ∈ s, B r • H1 (K := K) (ν.cells \ lam.cells)
     (opMap ℚ n ν lam hsub (uQ r)).1) = (opMap K n ν lam hsub u.1).1 := by
     rw [hu_eq, mSu, Submodule.coe_sum]; exact sc fun r _ => by rw [mX, coe_smul_of_tower, hlift_op]
    exact h1.trans h0
   have hQ0 : ∀ r ∈ s, opMap ℚ n ν lam hsub (uQ r) = 0 := fun r hr => sE (funext fun f1 => by
    have h0 := cA (B.coord r) (cG hsum_op f1)
    simp only [Finset.sum_apply, pSa, sEm, H1, mSu, mZ, Pi.zero_apply] at h0; rw [sSu r] at h0
    · rw [mCm, ← Algebra.smul_def, mX, sEm, B.coord_apply, B.repr_self,
       Finsupp.single_eq_same, mO] at h0; exact h0
    · intro r' _ hne; rw [mCm, ← Algebra.smul_def, mX, sEm, B.coord_apply,
       B.repr_self, Finsupp.single_eq_of_ne hne.symm, mZe]
    · intro hm; exact absurd hr hm)
   exact sE (by
    change u.1 = 0
    rw [hu_eq]; exact sEz fun r hr => by
     have h0 : (⟨uQ r, hpolyQ r hr⟩ : pPt ℚ n ν lam) = 0 :=
      eQ.injective (by rw [heQ, hQ0 r hr]; exact (eQ.map_zero).symm)
     rw [show uQ r = 0 from cA Subtype.val h0, mZ, smul_zero])
  intro u1 u2 h
  have hm : u1.1 - u2.1 ∈ pPt K n ν lam := by
   rw [sub_eq_add_neg, ← neg_one_smul K u2.1]
   exact (pPt K n ν lam).add_mem u1.2 ((pPt K n ν lam).smul_mem (-1) u2.2)
  have h0 : f ⟨u1.1 - u2.1, hm⟩ = 0 := by
   have : (⟨u1.1 - u2.1, hm⟩ : pPt K n ν lam) + u2 = u1 := sE (sub_add_cancel _ _)
   have ha : f ⟨u1.1 - u2.1, hm⟩ + f u2 = f u1 := by rw [← mA, this]
   rw [h] at ha; exact add_right_cancel (ha.trans (zero_add _).symm)
  exact sE (sEZ.mp (cA Subtype.val (hker ⟨u1.1 - u2.1, hm⟩ h0)))
 exact ⟨ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩
end DimBoundAndBaseChange
end FinalProof
end OMA.Sol
theorem OMA.solution : type_of% @OMA.S_mo_421339.main := by
 intro K _ _ n ν lam hsub hlen
 refine ⟨OMA.Sol.opMap_gl_equivariant n ν lam hsub, ?_⟩
 obtain ⟨e, he⟩ := OMA.Sol.opMap_polyPart_equiv (K := K) n ν lam hsub hlen
 refine ⟨e, he, fun g u => ?_⟩
 obtain ⟨v, hv⟩ := OMA.Sol.A8 n ν lam g u
 obtain ⟨v', hv1, hv2⟩ := OMA.Sol.opMap_gl_equivariant n ν lam hsub g u.1
 have hinj : Function.Injective (OMA.S_mo_421339.embedSrc K n ν lam) := OMA.Sol.A2 K n ν lam
 exact ⟨v, hv, by rw [he, he, ← hinj (hv1.trans hv.symm), hv2]⟩
