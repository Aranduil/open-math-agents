import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076e9a1458124c7240f5e12907f8e88ccb2b1e5c/proofs/FermatCatalanConjecture.fermat_catalan.lean
-- Credit: @jsbls. 本文件按证明依赖抽取并适配于固定指数的情形。
/-!
Fermat-Catalan conjecture. Adapted for Lean 4.33.1.
Adapted from OpenAI, openai/math 2c4c41bc28c6b9ea621a8ca587988cfff55c269c, Apache License 2.0.
The adaptation uses powered triples and proves the bounds with explicit arithmetic lemmas.
See LICENSE for Apache License 2.0. The source includes these upstream notices.

GaussianAbsolute.lean
Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.

Rank.lean
`det_submatrix_ne_zero_iff` adapts and generalizes code from
OAI/Computability/VPVNP/RankMinors.lean (OpenAI; Apache-2.0; see LICENSE).
`finrank_map_add_finrank_inf_ker` adapts code from
OAI/Computability/RationalHitting/LaurentReduction.lean (same license).

ZariskiCurve.lean
Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

PowerSpan.lean
Port of `OAI/LinearAlgebra/SpectralBooks/PowerSpan.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode, names and use of `Tensor.tpow`.

Batcher.lean
Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.

KroneckerRank.lean
Modified port of OAI/LinearAlgebra/SpectralBooks/KroneckerRank.lean
from openai/math, 231fff3d84657fd4e36282e32c099d048bbe6b68.
Apache 2.0; see LICENSE.

Factor the powers with exponents at most 13. Use OpenAI's finite list argument and logarithmic gain.
Adapted from openai/math 2c4c41bc, OAI/NumberTheory/ABC/Rational/{Deduction,ProbesDivisor,ProbesMain}.lean, under Apache 2.0.
The coefficient and matrix arguments adapt Residual/HassePower.lean and Rational/Saving.lean from the same source.
The digit encoding follows the ideas of Rational/ProbesCodes and Rational/ProbesArch.
The dimension estimates adapt Rational/ProbesDimensions using coordinate division.
The choice of a common list at many primes follows Rational/Selection.lean.
Witt vectors, counting, elimination and targets adapt OpenAI's ABC proof at the same revision.
The argument for simultaneous certificates adapts Rational, Residual and Split from that proof.
-/
noncomputable section
namespace FermatCatalanBlocks
open FermatCatalanConjecture
open MvPolynomial
variable {σ Row Col:Type*}
abbrev Monomials (σ:Type*) (n:ℕ) := {k:σ →₀ ℕ // k.degree ≤ n}
variable {x J:ℕ} {z:σ → ℤ}
def Saving (fee:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d:Fin 3 → ℕ,(∀ i,0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c,(d i:ℤ) ∣ M i r c) ∧
    ∀ r c, |(M 0 r c:ℝ)| ≤ Real.exp ((∑ i,Real.log (d i)) - fee)
def GoodProbe (fee height:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c:ℝ)| ≤ Real.exp (3*height)) ∧
    Saving fee M ∧ ∀ i ≠ 0, ∀ r c c',M 0 r c*M i r c' = 0
variable {k b:ℕ} {f:Slot → ℕ}
open Real
instance monomialsFintype (n:ℕ) [Finite σ] : Fintype (Monomials σ n) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).fintype
end FermatCatalanBlocks
namespace MvPolynomial
variable {σ R:Type*} [CommSemiring R]
lemma coeff_add_apply (m:σ →₀ ℕ) (p q:MvPolynomial σ R) :
    coeff m (p+q) = coeff m p+coeff m q :=
  coeff_add m p q
@[simp] lemma coeff_zero_apply (m:σ →₀ ℕ) : coeff m (0:MvPolynomial σ R) = 0 :=
  coeff_zero m
@[simp]
lemma coeff_monomial_apply [DecidableEq σ] (m n:σ →₀ ℕ) (a:R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
lemma coeff_map_apply {T:Type*} [CommSemiring T] (f:R →+* T)
    (p:MvPolynomial σ R) (m:σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
lemma coeff_sum_apply {I:Type*} (s:Finset I) (f:I → MvPolynomial σ R)
    (m:σ →₀ ℕ) : coeff m (∑ i ∈ s,f i) = ∑ i ∈ s,coeff m (f i) :=
  coeff_sum s f m
lemma coeff_C_apply [DecidableEq σ] (m:σ →₀ ℕ) (a:R) :
  coeff m (C a:MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
lemma coeff_C_mul_apply (m:σ →₀ ℕ) (a:R) (p:MvPolynomial σ R) :
    coeff m (C a*p) = a*coeff m p :=
  coeff_C_mul m a p
end MvPolynomial
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ τ R:Type*} [CommSemiring R]
def OnSupp (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support,P m
def Deg (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f
def Low (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f
def High (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f
def Homog (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f
def coeffL (m:σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap
open Classical in
def keep (P:(σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g:((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
end OAI.ABC.Witt
namespace OAI.ABC.Rational
variable {R:Type*} [Ring R]
def discrepancy (a:Fin 3 → R) (ℓ:Fin 3) : R :=
  if ℓ = 2 then (a 0+a 1) - a 2 else 0
end OAI.ABC.Rational
namespace OAI.ABC.Vanishing
open MvPolynomial
namespace Shear
variable {σ R:Type*} [CommSemiring R] (b:σ) (r:σ → ℕ)
def send:MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X b^r i*X i
@[simp] lemma send_X (i:σ) : send b r (X i:MvPolynomial σ R) = X b^r i*X i :=
  aeval_X _ _
end Shear
end OAI.ABC.Vanishing
namespace OAI.ABC.Witt
structure W (p s:ℕ) (R:Type*) where
  slot:Fin s → R
namespace W
variable {p s:ℕ} {R S:Type*}
lemma ext {x y:W p s R} (h : ∀ j,x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)
def mathEquiv:W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot,fun x => mk fun j => x.coeff j,fun _ => rfl,fun _ => rfl⟩
variable [Fact p.Prime] [CommRing R] [CommRing S]
def setup : { _c:CommRing (W p s R) //
    letI := _c
    (∀ x y:W p s R,mathEquiv (x+y) = mathEquiv x+mathEquiv y) ∧
    ∀ x y:W p s R,mathEquiv (x*y) = mathEquiv x*mathEquiv y } :=
  Classical.choice ⟨⟨mathEquiv.commRing,fun _ _ => rfl,fun _ _ => rfl⟩⟩
instance:CommRing (W p s R) := setup.val
def mathRingEquiv:W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2
def ofFull:WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)
@[simp] lemma slot_ofFull (x:WittVector p R) (j:Fin s) :
    (ofFull x).slot j = x.coeff j := rfl
lemma ofFull_surjective:Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)
def ofDesc (f:W p s R → S) (g:WittVector p R →+* S)
    (h : ∀ x,f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull,h,map_one]
  map_zero' := by rw [← map_zero ofFull,h,map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add,h,map_add,h,h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul,h,map_mul,h,h]
def map {F:Type*} [FunLike F R S] [RingHomClass F R S] (f:F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f:R →+* S)))
    (by intro x; apply W.ext; intro j; simp)
def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)
def teich:R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }
def trunc {t:ℕ} (h:t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)
def Starts (n:ℕ) (x:W p s R) : Prop :=
  ∀ j:Fin s,j.val < n → x.slot j = 0
@[simp] lemma slot_zero (j:Fin s) : (0:W p s R).slot j = 0 := by
  rw [← map_zero ofFull,slot_ofFull,WittVector.zero_coeff]
@[simp] lemma slot_map {F:Type*} [FunLike F R S] [RingHomClass F R S]
    (f:F) (x:W p s R) (j:Fin s) :
    (map f x).slot j = f (x.slot j) := rfl
lemma base_apply [NeZero s] (x:W p s R) : base x = x.slot 0 := rfl
@[simp] lemma slot_teich (r:R) (j:Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp
@[simp] lemma slot_trunc {t:ℕ} (h:t ≤ s) (x:W p s R) (j:Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl
end W
end OAI.ABC.Witt
section
variable {σ:Type*}
namespace MvPolynomial
variable {R S:Type*} [CommSemiring R] [CommSemiring S]
variable (k n:σ →₀ ℕ) (p q:MvPolynomial σ R)
section Translate
def translate (a:σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i)+X i
variable (a b:σ → R)
@[simp] lemma translate_X (i:σ) : translate a (X i) = C (a i)+X i :=
  bind₁_X_right ..
@[simp] lemma translate_C (c:R) : translate a (C c) = C c := bind₁_C_right ..
@[simp] lemma translate_zero :
    translate (0:σ → R) = AlgHom.id R _ := by ext; simp
end Translate
end MvPolynomial
end
namespace OAI.Transcendence.PolyAction
abbrev Mon := FermatCatalanBlocks.Monomials
lemma Mon.val_injective {σ:Type*} {d:ℕ} :
    Function.Injective (fun x:Mon σ d => x.val) := Subtype.val_injective
end OAI.Transcendence.PolyAction
namespace OAI.ABC.Witt
section
open Finsupp
variable {σ τ M:Type*}
section
variable [AddCommMonoid M]
lemma weight_mapDomain (v:τ → M) (φ:σ → τ) (m:σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply,sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]
variable [Preorder M] [IsOrderedAddMonoid M] {w v:σ → M}
lemma weight_nonneg (hw : ∀ i,0 ≤ w i) (m:σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _
lemma weight_mono (h : ∀ i,w i ≤ v i) (m:σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _
lemma weight_monotone (hw : ∀ i,0 ≤ w i) :
    Monotone (fun m:σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k,rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)
lemma nsmul_le_weight (hw : ∀ i,0 ≤ w i) (m:σ →₀ ℕ) (i:σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)
end
lemma weight_neg [AddCommGroup M] (w:σ → M) (m:σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply,Pi.neg_apply,smul_neg,sum_neg]
lemma weight_natCast [Semiring M] (w:σ → ℕ) (m:σ →₀ ℕ) :
    weight (fun i => (w i:M)) m = (weight w m:M) := by
  simp [weight_apply,sum,nsmul_eq_mul]
lemma weight_smul [Semiring M] (c:M) (w:σ → M) (m:σ →₀ ℕ) :
    weight (c • w) m = c*weight w m := by
  simp only [weight_apply,sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_smul_comm]
lemma weight_one [Semiring M] (m:σ →₀ ℕ) :
    weight (1:σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply,sum,degree_apply]
end
open MvPolynomial
variable {σ R S K ι:Type*}
lemma finite_weight_le [Finite σ] {w:σ → ℝ} (hw : ∀ i,0 < w i) (d:ℝ) :
    Finite {m:σ →₀ ℕ // Finsupp.weight w m ≤ d} := by
  let φ (m : {m:σ →₀ ℕ // Finsupp.weight w m ≤ d}) (i:σ) : Fin (⌊d/w i⌋₊ + 1) :=
    ⟨m.val i,Nat.lt_succ_of_le (Nat.le_floor <| (le_div_iff₀ (hw i)).mpr <| by
      rw [← nsmul_eq_mul]
      exact (nsmul_le_weight (fun j => (hw j).le) _ i).trans m.property)⟩
  refine Finite.of_injective φ fun m n h => Subtype.ext ?_
  ext i
  exact congrArg Fin.val (congrFun h i)
variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q:(σ →₀ ℕ) → Prop} {f g:MvPolynomial σ R}
lemma coeff_keep (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ R) (m:σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  classical
  change Finsupp.filter P (AddMonoidAlgebra.coeff f) m = _
  by_cases hm:P m <;> simp [hm,MvPolynomial.coeff]
@[simp] lemma mem_support_keep {m:σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff,coeff_keep,and_comm]
@[simp] lemma OnSupp.zero:OnSupp P (0:MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem
lemma OnSupp.add (hf:OnSupp P f) (hg:OnSupp P g) : OnSupp P (f+g) :=
  (restrictSupport R {m | P m}).add_mem hf hg
lemma OnSupp.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s,p i) :=
  (restrictSupport R {m | P m}).sum_mem h
lemma OnSupp.neg {f:MvPolynomial σ K} (hf:OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf
lemma OnSupp.sub {f g:MvPolynomial σ K} (hf:OnSupp P f) (hg:OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg
lemma OnSupp.smul {M:Type*} [SMulZeroClass M R] (hf:OnSupp P f) (r:M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (support_smul h)
lemma OnSupp.C_mul (hf:OnSupp P f) (r:R) : OnSupp P (C r*f) :=
  by rw [C_mul']; exact hf.smul r
lemma OnSupp.monomial {m:σ →₀ ℕ} {r:R} (h:P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h
lemma OnSupp.mul {U:(σ →₀ ℕ) → Prop} (hf:OnSupp P f) (hg:OnSupp Q g)
    (h : ∀ m n,P m → Q n → U (m+n)) :
    OnSupp U (f*g) := by
  classical
  intro i hi
  obtain ⟨m,hm,n,hn,rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)
lemma OnSupp.coeff_eq_zero {m:σ →₀ ℕ} (hf:OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => h (hf _ hm))
end OAI.ABC.Witt
namespace OAI.ABC.Witt.W
variable {p s:ℕ} {R:Type*} [CommRing R]
def single (i:ℕ) (r:R) : W p s R :=
  mk fun j => if j.val = i then r else 0
@[simp] lemma slot_single (i:ℕ) (r:R) (j:Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl
section
variable [Fact p.Prime]
section
open WittVector MvPolynomial
private lemma teich_pow_isPoly (k:ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp
private lemma frob_teich (r:R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply,ghostComponent_frobenius,ghostComponent_teichmuller,
      pow_one,pow_succ' p n,pow_mul]) R (teichmuller p r)
  simpa using this
private lemma iterate_frob_teich (r:R) (n:ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,frob_teich,pow_succ,pow_mul]
private lemma single_eq_full (i:ℕ) (r:R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  apply W.ext; intro j
  rw [slot_single,slot_ofFull]
  generalize j.val = n
  by_cases h:n < i
  · rw [if_neg (ne_of_lt h),iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [if_neg (by omega),teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]
end
private lemma ofFull_full (x:W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  apply W.ext; intro j; rw [slot_ofFull,TruncatedWittVector.coeff_out]; rfl
lemma slot_add_of_disjoint (x y:W p s R)
    (h : ∀ j,x.slot j = 0 ∨ y.slot j = 0) (i:Fin s) :
    (x+y).slot i = x.slot i+y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl
private lemma slot_sum_single (t:Finset (Fin s)) (f:Fin s → R) (i:Fin s) :
    (∑ j ∈ t,single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj,slot_add_of_disjoint]
    · by_cases h:i = j
      · subst i; simp [ih,hj]
      · simp [ih,h,(mt Fin.ext h)]
    intro k
    rw [slot_single,ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (if_neg hj)
    · exact Or.inl rfl
lemma sum_single (x:W p s R) :
    (∑ j:Fin s,single j.val (x.slot j)) = x := by
  apply W.ext; intro j; simp [slot_sum_single]
lemma teich_mul_single (r:R) (i:ℕ) (t:R) :
    teich (p := p) (s := s) r*single i t = single i (r^(p^i)*t) := by
  change ofFull (WittVector.teichmuller p r)*_ = _
  rw [mul_comm,single_eq_full,single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left,iterate_frob_teich, ← map_mul,
    mul_comm t]
lemma slot_teich_mul (r:R) (x:W p s R) (j:Fin s) :
    (teich r*x).slot j = r^(p^j.val)*x.slot j := by
  conv_lhs => rw [← sum_single x,Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single,if_pos (Finset.mem_univ _)]
lemma single_mul_single [CharP R p] (i j:ℕ) (r t:R) :
    single (p := p) (s := s) i r*single j t =
      single (i+j) (r^(p^j)*t^(p^i)) := by
  rw [single_eq_full,single_eq_full,single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul,iterate_frob_teich,iterate_frob_teich, ← map_mul]
variable {m n:ℕ} {x y:W p s R}
def ideal (n:ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))
lemma mem_ideal:x ∈ ideal n ↔ Starts n x := by
  rw [ideal,RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val,lt_min hj j.isLt⟩) h
    rw [slot_trunc,slot_zero] at this
    exact this
  · intro h
    apply W.ext; intro j
    rw [slot_trunc,slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))
lemma starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have:j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h
end
section
variable {m n:ℕ} {x y:W p s R}
namespace Starts
lemma mono (hx:Starts n x) (h:m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)
end Starts
end
section
variable [Fact p.Prime]
variable {m n:ℕ} {x y:W p s R}
namespace Starts
lemma eq_zero (hx:Starts n x) (h:s ≤ n) : x = 0 := by
  apply W.ext; intro j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)
lemma add (hx:Starts n x) (hy:Starts n y) : Starts n (x+y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
open WittVector in
private lemma iff_v:Starts n x ↔
    ∃ z,x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨⟨fun k => (mathEquiv x).out.coeff (k+n)⟩, ?_⟩
    apply W.ext; rintro ⟨j,hj⟩
    rw [slot_ofFull]
    by_cases hj':j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk,iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull,iterate_verschiebung_coeff_eq_zero _ hi]
lemma mul [CharP R p] (hx:Starts m x) (hy:Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul,WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩
open WittVector in
private lemma slot_add (i:Fin s) (hx:Starts i.val x) (hy:Starts i.val y) :
    (x+y).slot i = x.slot i+y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z:WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add,slot_ofFull,slot_ofFull,slot_ofFull,h,h,h,
    add_coeff_zero]
end Starts
lemma slot_add_of_starts (x:W p s R) (i:Fin s) (hy:Starts i.val y) :
    (x+y).slot i = x.slot i+y.slot i := by
  let a:W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b:W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb:Starts i.val b := by intro j hj; simp [b,hj]
  have he {c:W p s R} (hc:Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h:j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx:a+b = x := by
    apply W.ext; intro j
    rw [he hb]
    by_cases h:j.val < i.val <;> simp [a,b,h]
  rw [← hx,add_assoc,he (hb.add hy),he hb,hb.slot_add i hy,add_assoc]
@[simp] lemma base_teich [NeZero s] (r:R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]
section
variable [CharP R p]
lemma slot_p_mul (x:W p s R) (i:Fin s) :
    ((p:W p s R)*x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1,by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [if_pos (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i
lemma p_dvd_iff [NeZero s] [PerfectRing R p] (x:W p s R) :
    (p:W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply,slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h:i.val+1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  apply W.ext; rintro ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [if_neg (lt_irrefl _)]; exact hx
  | succ i =>
    rw [if_pos (Nat.zero_lt_succ _)]
    simp [hi]
end
end
end OAI.ABC.Witt.W
namespace OAI.ABC.Witt
open MvPolynomial
abbrev WP (σ:Type*) (s:ℕ) (R:Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R
variable {p s:ℕ} {σ τ R A:Type*} [CommRing R] [CommRing A]
def wt (p:ℕ) (i:σ × Fin s) : ℝ := (p:ℝ)^i.2.val
def scaledWt (p:ℕ) (v:σ → ℝ) (i:σ × Fin s) : ℝ :=
  v i.1*wt p i
def waeval [Algebra R A] (x:σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2
def wx (i:σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i,j)
def WDeg (w:τ → ℝ) (d:ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Deg w (d*(p:ℝ)^j.val) (x.slot j)
def WLow (w:τ → ℝ) (d:ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Low w (d*(p:ℝ)^j.val) (x.slot j)
def WHomog (w:τ → ℝ) (d:ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Homog w (d*(p:ℝ)^j.val) (x.slot j)
variable [Fact p.Prime]
def shift (z:σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i)+wx i
def Jet (z:σ → W p s R) (d:ℝ) (f g:WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))
variable (p) in
def coadd:WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i)+W.map (rename Sum.inl) (wx i)
variable (p) in
def invDeriv (m:σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap
def expandW:MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx
end OAI.ABC.Witt
section
variable {σ τ:Type*}
namespace MvPolynomial
variable {R S:Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a:σ →₀ ℕ) (b:τ →₀ ℕ)
  (p:MvPolynomial (σ ⊕ τ) R) (q:MvPolynomial σ (MvPolynomial τ R))
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a,b)
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b,a)
lemma eval₂Hom_sumAlgEquiv (f:R →+* S) (x:σ → S) (y:τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add,map_add,map_add,h,g]
  | mul_X _ i h =>
    rw [map_mul,map_mul,map_mul,h]
    cases i <;> simp
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff,mem_support_iff]
  rw [coeff_coeff_sumAlgEquiv]
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add,h,g]
  | mul_X _ i h => cases i <;> simp [h]
end
end MvPolynomial
end
namespace OAI.Transcendence.PolyAction
variable {σ:Type*} {d:ℕ}
variable {R S:Type*}
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
def coeffVec (d:ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp
  map_smul' a p := by funext m; simp
lemma coeffVec_apply (m:Mon σ d) (p:MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl
lemma coeffVec_ext {p q:MvPolynomial σ R} (hp:p.totalDegree ≤ d) (hq:q.totalDegree ≤ d)
    (h:coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm:m.degree ≤ d
  · exact congrFun h ⟨m,hm⟩
  · have H (r:MvPolynomial σ R) (hr:r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
variable [Finite σ]
def fromCoeffs:(Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m,monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
lemma fromCoeffs_apply (c:Mon σ d → R) :
    fromCoeffs c = ∑ m,monomial m.val (c m) :=
  rfl
lemma totalDegree_fromCoeffs (c:Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.property
@[simp] lemma coeffVec_fromCoeffs (c:Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply,fromCoeffs_apply,coeff_sum_apply,Mon.val_injective.eq_iff]
@[simp] lemma fromCoeffs_coeffVec {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
end OAI.Transcendence.PolyAction
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι:Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e:ℝ} {w v:σ → ℝ} {m:σ →₀ ℕ} {f g:MvPolynomial σ R}
@[simp] lemma Deg.zero:Deg w d (0:MvPolynomial σ R) := OnSupp.zero
lemma Deg.add (hf:Deg w d f) (hg:Deg w d g) : Deg w d (f+g) :=
  OnSupp.add hf hg
lemma Deg.neg {f:MvPolynomial σ K} (hf:Deg w d f) : Deg w d (-f) :=
  OnSupp.neg hf
lemma Deg.sub {f g:MvPolynomial σ K} (hf:Deg w d f) (hg:Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg
lemma Deg.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,Deg w d (p i)) :
    Deg w d (∑ i ∈ s,p i) := OnSupp.sum h
lemma Deg.C_mul (hf:Deg w d f) (r:R) : Deg w d (C r*f) := OnSupp.C_mul hf r
lemma Deg.monomial {r:R} (h:Finsupp.weight w m ≤ d) :
    Deg w d (monomial m r) := OnSupp.monomial h
lemma Deg.C {r:R} (h:0 ≤ d) : Deg w d (C r) :=
  Deg.monomial (by rw [map_zero]; exact h)
lemma Deg.one (h:0 ≤ d) : Deg w d (1:MvPolynomial σ R) := Deg.C h
lemma Deg.X {i:σ} (h:w i ≤ d) : Deg w d (X i:MvPolynomial σ R) :=
  Deg.monomial (by rw [Finsupp.weight_single,one_smul]; exact h)
lemma Deg.coeff_eq_zero (hf:Deg w d f) (h:d < Finsupp.weight w m) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
lemma Deg.mul (hf:Deg w d f) (hg:Deg w e g) : Deg w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
lemma Deg.scaled (hf:Deg w d f) {c:ℝ} (hc:0 ≤ c) :
    Deg (c • w) (c*d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
lemma Deg.pow (hf:Deg w d f) (n:ℕ) : Deg w (n*d) (f^n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact Deg.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf
lemma Deg.prod {s:Finset ι} {p:ι → MvPolynomial σ R} {d:ι → ℝ}
    (h : ∀ i ∈ s,Deg w (d i) (p i)) : Deg w (∑ i ∈ s,d i) (∏ i ∈ s,p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using Deg.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
lemma Deg.mono (hf:Deg w d f) (h:d ≤ e) : Deg w e f :=
  fun m hm => (hf m hm).trans h
@[simp] lemma Low.zero:Low w d (0:MvPolynomial σ R) := OnSupp.zero
lemma Low.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,Low w d (p i)) :
    Low w d (∑ i ∈ s,p i) := OnSupp.sum h
lemma Low.monomial {r:R} (h:d ≤ Finsupp.weight w m) :
    Low w d (monomial m r) := OnSupp.monomial h
lemma Low.C {r:R} (h:d ≤ 0) : Low w d (C r) :=
  Low.monomial (by rw [map_zero]; exact h)
lemma Low.one (h:d ≤ 0) : Low w d (1:MvPolynomial σ R) := Low.C h
lemma Low.X {i:σ} (h:d ≤ w i) : Low w d (X i:MvPolynomial σ R) :=
  Low.monomial (by rw [Finsupp.weight_single,one_smul]; exact h)
lemma Low.coeff_eq_zero (hf:Low w d f) (h:Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
lemma Low.constantCoeff_eq_zero (hf:Low w d f) (h:0 < d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
lemma Low.mul (hf:Low w d f) (hg:Low w e g) : Low w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
lemma Low.pow (hf:Low w d f) (n:ℕ) : Low w (n*d) (f^n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact Low.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf
lemma Low.prod {s:Finset ι} {p:ι → MvPolynomial σ R} {d:ι → ℝ}
    (h : ∀ i ∈ s,Low w (d i) (p i)) : Low w (∑ i ∈ s,d i) (∏ i ∈ s,p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using Low.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
lemma Low.mono (hf:Low w d f) (h:e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)
@[simp] lemma High.zero:High w d (0:MvPolynomial σ R) := OnSupp.zero
lemma High.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,High w d (p i)) :
    High w d (∑ i ∈ s,p i) := OnSupp.sum h
lemma High.monomial {r:R} (h:d < Finsupp.weight w m) :
    High w d (monomial m r) := OnSupp.monomial h
lemma High.coeff_eq_zero (hf:High w d f) (h:Finsupp.weight w m ≤ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_lt.mpr h)
@[simp] lemma Homog.zero:Homog w d (0:MvPolynomial σ R) := OnSupp.zero
lemma Homog.add (hf:Homog w d f) (hg:Homog w d g) : Homog w d (f+g) :=
  OnSupp.add hf hg
lemma Homog.smul {M:Type*} [SMulZeroClass M R] (hf:Homog w d f) (c:M) :
    Homog w d (c • f) := OnSupp.smul hf c
lemma Homog.monomial {r:R} (h:Finsupp.weight w m = d) :
    Homog w d (monomial m r) := OnSupp.monomial h
lemma Homog.C {r:R} (h:0 = d) : Homog w d (C r) :=
  Homog.monomial (by rw [map_zero]; exact h)
lemma Homog.X {i:σ} (h:w i = d) : Homog w d (X i:MvPolynomial σ R) :=
  Homog.monomial (by rw [Finsupp.weight_single,one_smul]; exact h)
lemma Homog.coeff_eq_zero (hf:Homog w d f) (h:Finsupp.weight w m ≠ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf h
lemma Homog.constantCoeff_eq_zero (hf:Homog w d f) (h:0 ≠ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
lemma Homog.deg (hf:Homog w d f) : Deg w d f :=
  fun m hm => (hf m hm).le
lemma Homog.low (hf:Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge
lemma Homog.of (hg:Deg w d f) (hl:Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)
lemma Low.high (hf:Low w d f) (h:e < d) : High w e f :=
  fun m hm => h.trans_le (hf m hm)
lemma High.eq_zero (hf:High w d f) (hd:Deg w d f) : f = 0 := by
  by_contra h
  obtain ⟨m,hm⟩ := support_nonempty.mpr h
  exact (hf m hm).not_ge (hd m hm)
lemma Low.any (hw : ∀ i,0 ≤ w i) : Low w 0 f :=
  fun m _ => weight_nonneg hw m
lemma High.mul_low (hf:High w d f) (hg:Low w e g) : High w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add_of_lt_of_le hm hn
lemma High.mul_right (hf:High w d f) (hw : ∀ i,0 ≤ w i) : High w d (f*g) := by
  rw [← add_zero d]
  exact hf.mul_low (Low.any hw)
lemma High.mul_left (hg:High w d g) (hw : ∀ i,0 ≤ w i) : High w d (f*g) := by
  rw [mul_comm]
  exact hg.mul_right hw
lemma Low.mul_right (hf:Low w d f) (hw : ∀ i,0 ≤ w i) : Low w d (f*g) := by
  rw [← add_zero d]
  exact hf.mul (Low.any hw)
end OAI.ABC.Witt
namespace OAI.ABC
open OAI.ABC.Witt MvPolynomial
def HasCert {σ I Alt Row Col K:Type*} [Field K] {p s:ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z:I → σ → W p s K)
    (probe:I → Alt → Matrix Row Col K)
    (first:Alt) (target:I) (degree radius:ℝ) : Prop :=
  ∃ G:Matrix Col Row (WP σ s K),
    (∀ c r,Deg (wt p) degree (G c r)) ∧
    (∀ i ℓ c c',Jet (z i) radius
      ((G*(probe i first).map (C (σ := σ × Fin s))) c c')
      ((G*(probe i ℓ).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ c c',Jet (z target) radius
      ((G*(probe target first).map (C (σ := σ × Fin s))) c c')
      ((1:Matrix Col Col (WP σ s K)) c c'))
end OAI.ABC
namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} {R:Type*} [CommRing R]
variable [Fact p.Prime]
def pull (c:Matrix (Fin 2) (Fin 2) (W p s R)) :
    WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval <| (c.map (W.map C)).mulVec wx
variable (p)
def powX (e:ℕ) : WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval (p := p) ![wx 0^e,wx 1]
end OAI.ABC.Count
namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R A B:Type*}
variable [CommRing R] [CommRing A] [CommRing B]
@[simp] lemma slot_wx (i:σ) (j:Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i,j) := rfl
@[simp] lemma waeval_wx (f:WP σ s R) :
    waeval (p := p) wx f = f := aeval_X_left_apply f
section
variable [Algebra R A]
@[simp] lemma waeval_X (x:σ → W p s A) (i:σ × Fin s) :
    waeval (R := R) x (X i) = (x i.1).slot i.2 :=
  aeval_X ..
@[simp] lemma waeval_C (x:σ → W p s A) (a:R) :
    waeval x (C a) = algebraMap R A a :=
  aeval_C ..
lemma waeval_monomial (x:σ → W p s A) (m:σ × Fin s →₀ ℕ) (a:R) :
    waeval x (monomial m a) =
      algebraMap R A a*m.prod fun i k => (x i.1).slot i.2^k :=
  aeval_monomial ..
lemma waeval_congr {x y:σ → W p s A} (h : ∀ i,x i = y i) (f:WP σ s R) :
    waeval x f = waeval y f := by rw [funext h]
end
variable [Fact p.Prime]
@[simp] lemma waeval_zero [Algebra R A] (f:WP σ s R) :
    waeval (0:σ → W p s A) f = algebraMap R A (constantCoeff f) := by
  simp [waeval]
namespace W
@[simp] lemma base_map [NeZero s] {F:Type*} [FunLike F R A] [RingHomClass F R A]
    (f:F) (x:W p s R) :
    base (map f x) = f (base x) := rfl
@[simp] lemma map_teich {F:Type*} [FunLike F R A] [RingHomClass F R A]
    (f:F) (x:R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  apply W.ext; intro j; simp only [slot_map,slot_teich]; split
  · rfl
  · exact map_zero _
@[simp] lemma algHom_map_C [Algebra R A] (g:MvPolynomial τ R →ₐ[R] A)
    (x:W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  apply W.ext; intro j
  simp only [slot_map]
  exact g.commutes _
end W
@[simp] lemma map_waeval_wx [Algebra R A] (x:σ → W p s A) (i:σ) :
    W.map (waeval (R := R) x) (wx i) = x i := by apply W.ext; intro j; simp
lemma algHom_waeval [Algebra R A] [Algebra R B] (g:A →ₐ[R] B)
    (x:σ → W p s A) (f:WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) f :=
  comp_aeval_apply ..
lemma ringHom_waeval [Algebra R A] {S:Type*} [CommRing S] [Algebra S B]
    (g:A →+* B) (g₀:R →+* S)
    (hg : ∀ r,g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x:σ → W p s A) (f:WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval,aeval_eq_eval₂Hom,map_eval₂Hom,W.slot_map,eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]
lemma map_waeval (g:R →+* A) (x:σ → W p s (MvPolynomial τ R)) (f:WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f
variable (p) in
lemma algHom_eq_waeval [Algebra R A] (g:WP σ s R →ₐ[R] A) (f:WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval,waeval_wx]
@[simp] lemma shift_C (z:σ → W p s R) (a:R) :
    shift z (C a) = C a := waeval_C ..
lemma shift_X (z:σ → W p s R) (i:σ × Fin s) :
    shift z (X i) = (W.map C (z i.1)+wx i.1).slot i.2 := waeval_X ..
@[simp] lemma map_shift_wx (z:σ → W p s R) (i:σ) :
    W.map (shift z) (wx i) = W.map C (z i)+wx i := map_waeval_wx ..
@[simp] lemma shift_zero (f:WP σ s R) : shift (p := p) 0 f = f := by
  simp [shift]
lemma algHom_shift [Algebra R A] (g:WP σ s R →ₐ[R] A)
    (z:σ → W p s R) (f:WP σ s R) :
    g (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i)+W.map g (wx i)) f := by
  simp [shift,algHom_waeval]
lemma waeval_shift [Algebra R A] (x:σ → W p s A)
    (z:σ → W p s R) (f:WP σ s R) :
    waeval x (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i)+x i) f := by
  simp [algHom_shift]
lemma waeval_shift_self (x z:σ → W p s R) (f:WP σ s R) :
    waeval x (shift z f) = waeval (z+x) f :=
  waeval_shift x z f
lemma shift_shift (y z:σ → W p s R) (f:WP σ s R) :
    shift y (shift z f) = shift (z+y) f := by
  rw [algHom_shift]
  conv_rhs => rw [shift]
  simp only [map_shift_wx,Pi.add_apply,map_add,add_assoc,algebraMap_eq]
@[simp] lemma shift_neg_shift (z:σ → W p s R) (f:WP σ s R) :
    shift (-z) (shift z f) = f := by rw [shift_shift,add_neg_cancel,shift_zero]
@[simp] lemma shift_shift_neg (z:σ → W p s R) (f:WP σ s R) :
    shift z (shift (-z) f) = f := by rw [shift_shift,neg_add_cancel,shift_zero]
@[simp] lemma constantCoeff_shift (z:σ → W p s R) (f:WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  simpa using waeval_shift_self 0 z f
@[simp] lemma expandW_C (a:W p s R) :
    expandW (σ := σ) (C a) = W.map C a := eval₂Hom_C ..
@[simp] lemma expandW_X (i:σ) :
    expandW (p := p) (s := s) (R := R) (X i) = wx i := eval₂Hom_X' ..
@[simp] lemma base_wx [NeZero s] (i:σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i,0) := rfl
end OAI.ABC.Witt
section
variable {σ τ υ R S:Type*}
namespace OAI.ABC.Witt
open Finsupp in
lemma weight_sumElim {M:Type*} [AddCommMonoid M]
    (w:σ → M) (v:τ → M) (m:σ →₀ ℕ) (n:τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m+weight v n := by
  rw [weight_apply,sum_sumElim]
  rfl
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m:σ →₀ ℕ) (n:τ →₀ ℕ) (f g:MvPolynomial (σ ⊕ τ) R)
lemma mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f
variable {m n f g}
variable {w:σ → ℝ} {v:τ → ℝ} {d:ℝ}
lemma Deg.coeffL (hf:Deg (Sum.elim w v) d f) (m:σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
lemma Low.coeffL (hf:Low (Sum.elim w v) d f) (m:σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
lemma Homog.coeffL (hf:Homog (Sum.elim w v) d f) (m:σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
end OAI.ABC.Witt
end
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι:Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e:ℝ} {w:σ → ℝ} {m:σ →₀ ℕ} {f g:MvPolynomial σ R}
variable {v:τ → ℝ}
variable {c:R →+* MvPolynomial τ S} {x:σ → MvPolynomial τ S} {j:σ → τ}
section
variable {F:Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ:F}
private lemma Deg.finsuppPow (m:σ →₀ ℕ)
    (hx : ∀ i,Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i^n)) := by
  rw [Finsupp.prod,map_prod]
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,map_pow]
  exact Deg.prod fun i _ => (hx i).pow _
lemma Deg.subst_of_coeff
    (hc : ∀ m ∈ f.support,Deg v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  rw [as_sum f,map_sum]
  refine Deg.sum fun m hm => ?_
  rw [monomial_eq,map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Deg.finsuppPow m hx)
lemma Deg.subst (hf:Deg w d f)
    (hc : ∀ r,Deg v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  refine Deg.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonneg.mpr (hf m hm))
private lemma Low.finsuppPow (m:σ →₀ ℕ)
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    Low v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i^n)) := by
  rw [Finsupp.prod,map_prod]
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,map_pow]
  exact Low.prod fun i _ => (hx i).pow _
lemma Low.subst_of_coeff
    (hc : ∀ m ∈ f.support,Low v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  rw [as_sum f,map_sum]
  refine Low.sum fun m hm => ?_
  rw [monomial_eq,map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Low.finsuppPow m hx)
lemma Low.subst (hf:Low w d f)
    (hc : ∀ r,Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))
lemma High.subst_of_coeff
    (hc : ∀ m ∈ f.support,High v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  rw [as_sum f,map_sum]
  refine High.sum fun m hm => ?_
  rw [monomial_eq,map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul_low (Low.finsuppPow m hx)
lemma High.subst (hf:High w d f)
    (hc : ∀ r,Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  refine High.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).high (sub_neg.mpr (hf m hm))
lemma Homog.subst_of_coeff
    (hc : ∀ m ∈ f.support,Homog v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) :=
  Homog.of (Deg.subst_of_coeff (fun m hm => (hc m hm).deg) (fun i => (hx i).deg))
    (Low.subst_of_coeff (fun m hm => (hc m hm).low) (fun i => (hx i).low))
lemma Homog.subst (hf:Homog w d f)
    (hc : ∀ r,Homog v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) := by
  refine Homog.subst_of_coeff (fun m hm => ?_) hx
  rw [hf m hm,sub_self]
  exact hc _
end
lemma Deg.aeval [Algebra R S] (hf:Deg w d f) (hx : ∀ i,Deg v (w i) (x i)) :
    Deg v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Deg.C le_rfl
  · simpa only [aeval_X]
lemma Low.aeval [Algebra R S] (hf:Low w d f) (hx : ∀ i,Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
lemma High.aeval [Algebra R S] (hf:High w d f) (hx : ∀ i,Low v (w i) (x i)) :
    High v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
lemma Homog.aeval [Algebra R S] (hf:Homog w d f) (hx : ∀ i,Homog v (w i) (x i)) :
    Homog v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Homog.C rfl
  · simpa only [aeval_X]
end OAI.ABC.Witt
namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} [Fact p.Prime] {R A:Type*} [CommRing R] [CommRing A]
lemma waeval_pull [Algebra R A] (x:Fin 2 → W p s A) (c:Matrix (Fin 2) (Fin 2) (W p s R))
    (f:WP (Fin 2) s R) :
    waeval x (pull c f) = waeval ((c.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull,algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,
    W.algHom_map_C,map_waeval_wx]
@[simp] lemma powX_one (f:WP (Fin 2) s R) : powX p 1 f = f := by
  rw [powX,pow_one]
  have hx (x:Fin 2 → W p s (WP (Fin 2) s R)) : ![x 0,x 1] = x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  rw [hx,waeval_wx]
end OAI.ABC.Count
namespace OAI.ABC.Witt.Jet
open MvPolynomial
variable {p s:ℕ} [Fact p.Prime] {σ R:Type*} [CommRing R]
variable {z:σ → W p s R} {d e:ℝ} {f g u v:WP σ s R}
lemma high (h:Jet z d f g) : High (wt p) d (shift z (f - g)) := h
@[simp] lemma refl (f:WP σ s R) : Jet z d f f := by
  simp [Jet]
lemma mul_left (h:Jet z d f g) (u:WP σ s R) :
    Jet z d (u*f) (u*g) := by
  rw [Jet, ← mul_sub,map_mul]
  exact h.high.mul_left fun i => pow_nonneg (Nat.cast_nonneg _) _
lemma mul_right (h:Jet z d f g) (u:WP σ s R) :
    Jet z d (f*u) (g*u) := by
  rw [mul_comm f,mul_comm g]
  exact h.mul_left u
end OAI.ABC.Witt.Jet
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ R A:Type*} [CommRing R] [CommRing A]
variable {p s:ℕ} [Fact p.Prime]
section
variable (p)
def invSupport (f:WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support
variable {p} in
@[simp] lemma mem_invSupport_iff {m:σ × Fin s →₀ ℕ} {f:WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff
lemma invDeriv_apply (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl
lemma coeff_invDeriv (m n:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _
lemma swap_coadd (f:WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  rw [coadd,algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add,add_comm]
  congr 1 <;> apply W.ext <;> intro j <;> simp
lemma coeff_invDeriv_comm (m n:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply,invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv,swap_coadd]
lemma map_coadd (g:R →+* A) (f:WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  rw [coadd,coadd,map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> apply W.ext <;> intro j <;> simp
lemma map_invDeriv (g:R →+* A) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  rw [coeff_map_apply,coeff_invDeriv,coeff_invDeriv, ← map_coadd,coeff_map_apply]
lemma invDeriv_C [DecidableEq σ] (m:σ × Fin s →₀ ℕ) (r:R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply,coadd,coeff_C]
end
section Evaluation
variable [Algebra R A]
lemma aeval_coadd (x y:σ → W p s A) (f:WP σ s R) :
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x+y) f := by
  rw [coadd,algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add,Pi.add_apply]
  congr 1 <;> apply W.ext <;> intro j <;> simp
lemma waeval_add (x y:σ → W p s A) (f:WP σ s R) :
    waeval (x+y) f =
      ∑ m ∈ invSupport p f,waeval x (invDeriv p m f)*waeval y (monomial m (1:R)) := by
  rw [← aeval_coadd,aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial,map_one,one_mul]
  exact eval₂_eq ..
lemma waeval_add_of_subset (x y:σ → W p s A) (f:WP σ s R)
    {t:Finset (σ × Fin s →₀ ℕ)} (h:invSupport p f ⊆ t) :
    waeval (x+y) f =
      ∑ m ∈ t,waeval x (invDeriv p m f)*waeval y (monomial m (1:R)) := by
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff,not_not] at hm
  rw [hm,map_zero,zero_mul]
lemma waeval_invDeriv_self (x:σ → W p s R) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  classical
  have h (g:WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift,show (fun i => W.map C (x i)+wx i) = (fun i => W.map C (x i))+wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _),coeff_sum_apply]
  simp [h]
lemma waeval_invDeriv (x:σ → W p s A) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i)+wx i) f) := by
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv,waeval,aeval_map_algebraMap,shift,
    waeval,aeval_map_algebraMap] at h
lemma algHom_invDeriv (p:ℕ) [Fact p.Prime] (g:WP σ s R →ₐ[R] A)
    (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i))+wx i) f) := by
  rw [algHom_eq_waeval p,waeval_invDeriv]
end Evaluation
variable (p)
@[simp] lemma constantCoeff_invDeriv (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  simpa using waeval_invDeriv_self (p := p) 0 m f
@[simp] lemma invDeriv_zero (f:WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)
variable {p} in
lemma shift_invDeriv (z:σ → W p s R) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)),waeval_invDeriv,waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx,map_add,add_assoc]
  rfl
lemma invDeriv_comm (m n:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h:waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self,waeval_invDeriv_self,shift_invDeriv,shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv,waeval,aeval_map_algebraMap,slot_wx,Prod.mk.eta,
    aeval_X_left_apply] using h
end OAI.ABC.Witt
namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R ι:Type*} [CommRing R]
variable {w:τ → ℝ} {d e:ℝ}
variable {x y:W p s (MvPolynomial τ R)}
section
open AddMonoidAlgebra
private lemma single_rees (f:MvPolynomial τ R) :
    (∀ a,Deg w a ((single d f).coeff a)) ↔ Deg w d f := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact Deg.zero
private def rees (w:τ → ℝ) :
    Subring (AddMonoidAlgebra (MvPolynomial τ R) ℝ) where
  carrier := {F | ∀ a,Deg w a (F.coeff a)}
  zero_mem' := fun _ => Deg.zero
  one_mem' := (single_rees (d := 0) 1).mpr (Deg.one le_rfl)
  add_mem' hx hy a := (hx a).add (hy a)
  neg_mem' hx a := (hx a).neg
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine Deg.sum fun b _ => ?_
    simpa using (hx b).mul (hy (-b+a))
variable [Fact p.Prime]
private lemma mem_witt_subring {A:Type*} [CommRing A] (S:Subring A) (z:W p s A) :
    z ∈ (W.map S.subtype).range ↔ ∀ j,z.slot j ∈ S := by
  constructor
  · rintro ⟨x,rfl⟩ j; exact (x.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨z.slot j,h j⟩,rfl⟩
private lemma wdeg_iff_rees:WDeg w d x ↔
    W.teich (single d (1:MvPolynomial τ R))*W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) (rees (R := R) w).subtype).range := by
  rw [mem_witt_subring]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul,single_pow,one_pow,W.slot_map]
  change _ ↔ single _ 1*single 0 _ ∈ _
  rw [single_mul_single,add_zero,one_mul,nsmul_eq_mul,Nat.cast_pow,mul_comm _ d]
  exact (single_rees _).symm
lemma WDeg.add (hx:WDeg w d x) (hy:WDeg w d y) :
    WDeg w d (x+y) := by
  simp only [wdeg_iff_rees] at *
  rw [map_add,mul_add]
  exact add_mem hx hy
lemma WDeg.neg (hx:WDeg w d x) : WDeg w d (-x) := by
  simp only [wdeg_iff_rees] at *
  rw [map_neg,mul_neg _ (W.map (singleZeroRingHom (M := ℝ)) x)]
  exact neg_mem hx
lemma WDeg.mul (hx:WDeg w d x) (hy:WDeg w e y) :
    WDeg w (d+e) (x*y) := by
  simp only [wdeg_iff_rees] at *
  have h:single (d+e) (1:MvPolynomial τ R) = single d 1*single e 1 := by
    rw [single_mul_single,one_mul]
  rw [map_mul,h,map_mul,mul_mul_mul_comm]
  exact mul_mem hx hy
end
lemma wlow_iff_wdeg_neg:WLow w d x ↔ WDeg (-w) (-d) x := by
  simp only [WLow,Low,WDeg,Deg,OnSupp,weight_neg,neg_mul,neg_le_neg_iff]
lemma WHomog.deg (hx:WHomog w d x) : WDeg w d x := fun j => (hx j).deg
lemma WHomog.low (hx:WHomog w d x) : WLow w d x := fun j => (hx j).low
lemma WHomog.of (hx:WDeg w d x) (hl:WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)
lemma WDeg.mono (hx:WDeg w d x) (h:d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
lemma WLow.any (hw : ∀ i,0 ≤ w i) : WLow w 0 x := by
  intro j
  rw [zero_mul]
  exact Low.any hw
section
variable [Fact p.Prime]
lemma WLow.add (hx:WLow w d x) (hy:WLow w d y) : WLow w d (x+y) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.add hy
lemma WLow.mul (hx:WLow w d x) (hy:WLow w e y) : WLow w (d+e) (x*y) := by
  simp only [wlow_iff_wdeg_neg] at *
  rw [neg_add]
  exact hx.mul hy
lemma WHomog.add (hx:WHomog w d x) (hy:WHomog w d y) : WHomog w d (x+y) :=
  .of (hx.deg.add hy.deg) (hx.low.add hy.low)
lemma WHomog.mul (hx:WHomog w d x) (hy:WHomog w e y) : WHomog w (d+e) (x*y) :=
  .of (hx.deg.mul hy.deg) (hx.low.mul hy.low)
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
@[simp] lemma WDeg.zero:WDeg w d (0:W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Deg.zero
lemma WDeg.map_C {x:W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul,W.slot_map]; exact Deg.C le_rfl
lemma WDeg.one:WDeg w 0 (1:W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WDeg.map_C
@[simp] lemma WLow.zero:WLow w d (0:W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Low.zero
@[simp] lemma WHomog.zero:WHomog w d (0:W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Homog.zero
lemma WHomog.sum (h : ∀ i ∈ t,WHomog w d (z i)) : WHomog w d (∑ i ∈ t,z i) :=
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h
lemma WHomog.map_C {x:W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul,W.slot_map]; exact Homog.C rfl
lemma WDeg.teich {f:MvPolynomial τ R} (hf:Deg w d f) :
    WDeg w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Deg.zero
end
section
variable [Fact p.Prime]
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
lemma WLow.teich {f:MvPolynomial τ R} (hf:Low w d f) :
    WLow w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Low.zero
end
end OAI.ABC.Witt
namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R S:Type*} [CommRing R] [CommRing S]
variable {v:σ → ℝ} {w:τ → ℝ} {d:ℝ}
lemma wt_nonneg (p:ℕ) (i:σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _
lemma one_le_wt (p:ℕ) [Fact p.Prime] (i:σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)
section
variable [Algebra R S]
variable {i:σ} {f:WP σ s R} {v':σ × Fin s → ℝ}
variable {x:σ → W p s (MvPolynomial τ S)}
lemma WDeg.wx_scaled :
    WDeg (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
protected lemma WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl
protected lemma Deg.waeval (hf:Deg v' d f)
    (hx : ∀ i j,Deg w (v' (i,j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
lemma Deg.waeval_scaled (hf:Deg (scaledWt p v) d f)
    (hx : ∀ i,WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
lemma Deg.waeval_wt (hf:Deg (wt p) d f)
    (hx : ∀ i,WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt,one_mul] using hx i j
protected lemma Low.waeval (hf:Low v' d f)
    (hx : ∀ i j,Low w (v' (i,j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
lemma Low.waeval_scaled (hf:Low (scaledWt p v) d f)
    (hx : ∀ i,WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx
lemma WHomog.wx_scaled :
    WHomog (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Homog.X rfl
protected lemma WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl
protected lemma Homog.waeval (hf:Homog v' d f)
    (hx : ∀ i j,Homog w (v' (i,j)) ((x i).slot j)) :
    Homog w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
lemma Homog.waeval_scaled (hf:Homog (scaledWt p v) d f)
    (hx : ∀ i,WHomog w (v i) (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval hx
lemma Homog.waeval_wt (hf:Homog (wt p) d f)
    (hx : ∀ i,WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt,one_mul] using hx i j
end
variable [Fact p.Prime] {f:WP σ s R}
protected lemma Deg.shift (hf:Deg (wt p) d f) (z:σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) :=
  hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx
lemma Deg.shift_scaled (hf:Deg (scaledWt p v) d f)
    (hv : ∀ i,0 ≤ v i) (z:σ → W p s R) :
    Deg (scaledWt p v) d (Witt.shift z f) :=
  hf.waeval_scaled fun _ => (WDeg.map_C.mono (hv _)).add WDeg.wx_scaled
end OAI.ABC.Witt
namespace OAI.ABC.Witt
open MvPolynomial
section
variable {σ R:Type*} [CommRing R] {p s:ℕ}
variable {f g:WP σ s R} {d:ℝ}
private lemma scaledWt_one_translate:scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]
end
section
variable {σ R:Type*} [CommRing R] {p s:ℕ} [Fact p.Prime]
variable {f g:WP σ s R} {d:ℝ}
section
variable {v:σ → ℝ}
private lemma coadd_aux (i:σ) :
    WHomog (Sum.elim (scaledWt p v) (scaledWt p v)) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  apply WHomog.add <;> intro j <;> rw [W.slot_map,slot_wx,rename_X] <;> exact Homog.X rfl
lemma Deg.coadd_scaled (hf:Deg (scaledWt p v) d f) :
    Deg (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).deg
lemma Low.coadd_scaled (hf:Low (scaledWt p v) d f) :
    Low (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
lemma Homog.coadd_scaled (hf:Homog (scaledWt p v) d f) :
    Homog (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => coadd_aux i
lemma Deg.invDeriv_scaled (hf:Deg (scaledWt p v) d f) (m:σ × Fin s →₀ ℕ) :
    Deg (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
lemma Low.invDeriv_scaled (hf:Low (scaledWt p v) d f) (m:σ × Fin s →₀ ℕ) :
    Low (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
lemma Homog.invDeriv_scaled (hf:Homog (scaledWt p v) d f) (m:σ × Fin s →₀ ℕ) :
    Homog (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
end
protected lemma Deg.invDeriv (hf:Deg (wt p) d f) (m:σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_translate] at hf ⊢
  exact hf.invDeriv_scaled m
protected lemma Low.invDeriv (hf:Low (wt p) d f) (m:σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_translate] at hf ⊢
  exact hf.invDeriv_scaled m
end
end OAI.ABC.Witt
namespace OAI.ABC
structure Scale where
  S:ℝ
  hS:10^10 ≤ S
  n:ℕ
  hn:1 ≤ n
namespace Scale
variable (σ:Scale)
def Cstar:ℝ := σ.S^2
def rho:ℝ := 1/σ.S^3
def zeta:ℝ := 1/σ.S
def B:ℝ := σ.S^200
def mstar:ℕ := ⌈Real.exp (100*σ.n*σ.B)⌉₊
def separation:ℝ := 1+64*σ.mstar/σ.zeta
def N:ℕ := ⌈Real.exp (1000*σ.n*σ.B)⌉₊
def gamma:ℝ := 1/σ.S^3
def a:ℝ := 1/σ.S^7
def beta:ℝ := 1/σ.S^10
def lam:ℝ := 1/σ.S^5
def kappa:ℝ := σ.S^11
def cmask:ℝ := σ.S^20
end Scale
end OAI.ABC
namespace OAI.ABC
structure Seed (σ:Scale) where
  s:ℕ
  s_lo:10^6 ≤ s
  s_hi:s ≤ σ.S
  Axis:Type
  [axisFin:Fintype Axis]
  [axisDec:DecidableEq Axis]
  [axisNe:Nonempty Axis]
  Q:ℕ
  two_le_Q:2 ≤ Q
  power_two : ∃ l:ℕ,Q = 2^l
  card_le_Q:Fintype.card Axis ≤ Q
  n_mult:Q^2 ∣ σ.n
  k:ℝ
  k_lo:Real.exp (σ.S^225) ≤ k
  z:Fin σ.N → Axis → ℤ
  H:Fin σ.N → ℝ
  H_ge_sq : ∀ i,k^2 ≤ H i
  H_ge_log : ∀ i,k*Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j,i < j → σ.separation*H i ≤ H j
  small : ∀ i x, |(z i x:ℝ)| ≤ Real.exp (2*H i/k)
end OAI.ABC
namespace FermatCatalanBlocks
open OAI.ABC OAI.ABC.Rational Filter Real
structure Parameters where
  s:ℕ
  k:ℕ
  hs:10^10 ≤ s
  spread:168000 ≤ log s
  cube:s^3 ≤ k
  high:exp ((s:ℝ)^225) ≤ k
  binary : ∃ d:ℕ,k = 2^d
namespace Parameters
variable (a:Parameters)
lemma lower:109200 ≤ a.k := by
  have s := a.hs
  exact (le_trans (by decide:109200 ≤ 4200^3)
    (Nat.pow_le_pow_left (by omega:4200 ≤ a.s) 3)).trans a.cube
def scale:Scale where
  S := a.s
  hS := by exact_mod_cast a.hs
  n := a.k^6
  hn := Nat.one_le_pow _ _ (by have := a.lower; omega)
lemma separation:1 < a.scale.separation := by
  have s := a.hs
  have hs:0 < a.scale.S := Nat.cast_pos.mpr (by omega)
  have hm:0 < a.scale.mstar := Nat.ceil_pos.mpr (exp_pos _)
  rw [Scale.separation,Scale.zeta]
  exact lt_add_of_pos_right _ (by positivity)
end Parameters
end FermatCatalanBlocks
namespace FermatCatalanBlocks.Focus.Frame
open Real
variable {X Y I:Type} {ν p:ℕ} [Fact p.Prime] [Fintype X]
def across (A:I → Matrix Y X (ZMod p)) : Matrix (I × Y) X (ZMod p) :=
  Matrix.of fun z => A z.1 z.2
def Split (a b:ℝ) (D:I → Fin ν → Matrix Y X (ZMod p)) : Prop :=
  ∀ j, ∃ C T:I → Matrix Y X (ZMod p),
    (∀ i,D i j = C i+T i) ∧ ((across C).rank:ℝ) ≤ exp a*Fintype.card X ∧
      ∀ i,((T i).rank:ℝ) ≤ exp b*Fintype.card X
end FermatCatalanBlocks.Focus.Frame
namespace FermatCatalanBlocks.Column
open MvPolynomial OAI.ABC OAI.ABC.Witt
section
variable {p s:ℕ} [Fact p.Prime] {ι:Type}
abbrev Vec (p s:ℕ) (ι:Type) := W p s (MvPolynomial ι (ZMod p))
def Small (w:ι → ℝ) (n:ℕ) (x:Vec p s ι) :=
  ∀ j:Fin s,j.val < n → Low w ((p:ℝ)^j.val) (x.slot j)
section
variable {σ R:Type*} [CommSemiring R]
/-
The proof of `optionEquivRight_monomial` adapts `optionEquivLeft_monomial`
from Mathlib.Algebra.MvPolynomial.Equiv to the right-hand equivalence.
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl,Johan Commelin,Mario Carneiro,Elias Judin
-/
lemma optionEquivRight_monomial (m:Option σ →₀ ℕ) (a:R) :
    optionEquivRight R σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply,aeval_monomial,Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none,Option.elim_some,MvPolynomial.algebraMap_apply,Polynomial.algebraMap_eq,
      map_mul,map_pow,mul_assoc]
  · simp
  · intros; rw [pow_add]
lemma optionEquivRight_coeff_coeff (f:MvPolynomial (Option σ) R)
    (m:σ →₀ ℕ) (n:ℕ) :
    ((optionEquivRight R σ f).coeff m).coeff n = f.coeff (Finsupp.optionElim n m) := by
  classical
  rw [← optionEquivLeft_coeff_coeff]
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [optionEquivRight_monomial,optionEquivLeft_monomial]
    by_cases h:j.some = m <;> by_cases h':j none = n <;>
      simp [coeff_monomial,Polynomial.coeff_monomial,h,h']
  | add f g hf hg =>
    simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hf,hg]
lemma optionEquivRight_eval_coeff (f:MvPolynomial (Option σ) R)
    (m:σ →₀ ℕ) (x:R) :
    ((optionEquivRight R σ f).coeff m).eval x =
      (aeval (fun i => Option.elim i (C x) X) f).coeff m := by
  have e:(mapAlgHom (Polynomial.aeval x)).comp (optionEquivRight R σ).toAlgHom =
      aeval (fun i => Option.elim i (C x) X) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply]
  rw [← e,AlgHom.comp_apply,mapAlgHom_apply,coeff_map]
  simp
lemma optionEquivRight_taylor_coeff (f:MvPolynomial (Option σ) R)
    (m:σ →₀ ℕ) (x:R) :
    Polynomial.taylor x ((optionEquivRight R σ f).coeff m) =
      (optionEquivRight R σ
        (aeval (fun i => Option.elim i (C x+X none) (fun j => X (some j))) f)).coeff m := by
  have e:(mapAlgHom (Polynomial.taylorAlgHom x)).comp (optionEquivRight R σ).toAlgHom =
      (optionEquivRight R σ).toAlgHom.comp
        (aeval (fun i => Option.elim i (C x+X none) (fun j => X (some j)))) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply,add_comm]
  apply_fun fun g => (g f).coeff m at e
  rw [AlgHom.comp_apply,mapAlgHom_apply,coeff_map] at e
  exact e
lemma weight_option (w:σ → ℝ) (m:σ →₀ ℕ) (n:ℕ) :
    Finsupp.weight (fun i => Option.elim i 1 w) (Finsupp.optionElim n m) =
      n+Finsupp.weight w m := by
  rw [Finsupp.weight_apply,Finsupp.sum_option_index,Finsupp.weight_apply]
  · simp
  · simp
  · intros; exact add_smul _ _ _
variable {w:σ → ℝ} {f:MvPolynomial (Option σ) R}
lemma option_degree_le {d:ℝ} (hf:Deg (fun i => Option.elim i 1 w) d f)
    {m:σ →₀ ℕ} {k:ℕ} (h:d ≤ k+Finsupp.weight w m) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [optionEquivRight_coeff_coeff]
  apply hf.coeff_eq_zero
  rw [weight_option]
  refine h.trans_lt ?_
  gcongr
lemma option_degree_coarse {d:ℕ} (hw : ∀ i,0 ≤ w i)
    (hf:Deg (fun i => Option.elim i 1 w) (d:ℝ) f) (m:σ →₀ ℕ) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ d :=
  option_degree_le hf (le_add_of_nonneg_right (Witt.weight_nonneg hw m))
lemma option_leading {d:ℝ} (hf:Deg (fun i => Option.elim i 1 w) d f)
    {m:σ →₀ ℕ} (hm:d ≤ Finsupp.weight w m) (x y:R) :
    (aeval (fun i => Option.elim i (C x) X) f).coeff m =
      (aeval (fun i => Option.elim i (C y) X) f).coeff m := by
  have h := option_degree_le hf (k := 0) (m := m) (by simpa)
  rw [← optionEquivRight_eval_coeff, ← optionEquivRight_eval_coeff,
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),
    Polynomial.eval_C,Polynomial.eval_C]
lemma option_tri [DecidableEq σ]
    {y:σ → MvPolynomial σ R} (z:σ → MvPolynomial (Option σ) R)
    (hz : ∀ i,Deg (fun j => Option.elim j 1 w) (w i) (z i))
    (h0 : ∀ i,aeval (fun j => Option.elim j (0:MvPolynomial σ R) X) (z i) = X i)
    (h1 : ∀ i,aeval (fun j => Option.elim j 1 X) (z i) = y i)
    (n m:σ →₀ ℕ) (h:Finsupp.weight w n ≤ Finsupp.weight w m) :
    (aeval y (monomial n (1:R))).coeff m = if n = m then 1 else 0 := by
  have hf:Deg w (Finsupp.weight w n) (monomial n (1:R)) := Deg.monomial le_rfl
  have he := option_leading (hf.aeval hz) h 1 0
  simpa only [map_one,map_zero, ← AlgHom.comp_apply,comp_aeval,h1,h0,
    aeval_X_left_apply,coeff_monomial] using he
end
variable {w:ι → ℝ} {n:ℕ} {x y:Vec p s ι}
lemma Small.split (h:Small w n x) :
    ∃ u v,x = u+v ∧ WLow w 1 u ∧ W.Starts n v := by
  let u:Vec p s ι := ⟨fun j => if j.val < n then x.slot j else 0⟩
  let v:Vec p s ι := ⟨fun j => if j.val < n then 0 else x.slot j⟩
  refine ⟨u,v,?_,?_,fun j hj => by simp [v,hj]⟩
  · apply W.ext
    intro j
    have dis (i) : u.slot i = 0 ∨ v.slot i = 0 := by
      by_cases hi:i.val < n <;> simp [u,v,hi]
    rw [W.slot_add_of_disjoint u v dis]
    by_cases hj:j.val < n <;> simp [u,v,hj]
  · intro j
    rw [one_mul]
    by_cases hj:j.val < n
    · simpa [u,hj] using h j hj
    · simp [u,hj]
lemma low_plus (hx:WLow w 1 x) (hy:W.Starts n y) : Small w n (x+y) := by
  intro j hj
  rw [W.slot_add_of_starts x j (hy.mono hj.le),hy j hj,add_zero]
  simpa only [one_mul] using hx j
lemma Small.add (hx:Small w n x) (hy:Small w n y) : Small w n (x+y) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := hx.split
  obtain ⟨c,d,rfl,hc,hd⟩ := hy.split
  rw [add_add_add_comm]
  exact low_plus (ha.add hc) (hb.add hd)
lemma Small.step [NeZero s] (hy:Small w n y) (hw : ∀ i,0 ≤ w i)
    (hx:Low w 1 (W.base x)) : Small w (n+1) (x*y) := by
  let t:Vec p s ι := W.teich (W.base x)
  have h:W.Starts 1 (x-t) := W.starts_one_iff.mpr (by simp [t,W.base_teich])
  have ht:WLow w 1 (t*y) := by
    simpa only [add_zero] using (WLow.teich hx).mul (WLow.any (x := y) hw)
  obtain ⟨a,b,e,ha,hb⟩ := hy.split
  have hu:WLow w 1 ((x-t)*a) := by
    simpa only [zero_add] using (WLow.any (x := x-t) hw).mul ha
  have eq:x*y = t*y+(x-t)*a+(x-t)*b := by
    rw [add_assoc,← mul_add,← e,← add_mul,add_sub_cancel]
  rw [eq]
  apply low_plus (ht.add hu)
  rw [add_comm n]
  exact h.mul hb
abbrev Word (s:ℕ) := List (Fin s × ℤ)
abbrev Coord (s:ℕ) := Fin s × Fin s
variable {R S:Type} [CommRing R] [CommRing S]
def prior (i:Fin s) (u:Fin s → R) :=
  if h:i.val = 0 then 1 else u ⟨i.val-1,by omega⟩
def move (i:Fin s) (a:R) (u:Fin s → R) : Fin s → R :=
  fun j => if i = j then u j+a*prior i u else u j
@[simp] lemma prior_move (i:Fin s) (a:R) (u:Fin s → R) :
    prior i (move i a u) = prior i u := by
  unfold prior
  split
  · rfl
  · simp [move,Fin.ext_iff,show i.val ≠ i.val - 1 by omega]
lemma twice (i:Fin s) (a b:R) (u:Fin s → R) :
    move i a (move i b u) = move i (a+b) u := by
  funext j
  by_cases h:i = j
  · subst j
    change (if i = i then move i b u i+a*prior i (move i b u) else _) = _
    rw [prior_move]
    simp [move,add_mul,add_comm,add_left_comm]
  · simp [move,h]
@[simp] lemma move_zero (i:Fin s) (u:Fin s → R) : move i 0 u = u := by
  funext j
  simp [move]
def act (g:Word s) (a:R) (u:Fin s → R) :=
  g.foldr (fun t v => move t.1 (a*t.2) v) u
@[simp] lemma act_zero (g:Word s) (u:Fin s → R) : act g 0 u = u := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    change move t.1 (0*(t.2:R)) (act g 0 u) = u
    rw [zero_mul,move_zero,ih]
def undo (g:Word s) (u:Fin s → R) :=
  g.foldl (fun v t => move t.1 (-t.2:R) v) u
lemma undo_act (g:Word s) (u:Fin s → R) : undo g (act g 1 u) = u := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    change undo g (move t.1 (-t.2:R) (move t.1 (1*(t.2:R)) (act g 1 u))) = _
    rw [twice,one_mul,neg_add_cancel,move_zero,ih]
lemma map_move (f:R →+* S) (i:Fin s) (a:R) (u:Fin s → R) :
    f ∘ move i a u = move i (f a) (f ∘ u) := by
  have hp:f (prior i u) = prior i (f ∘ u) := by
    unfold prior
    split <;> simp
  funext j
  simp [move,apply_ite f,hp]
lemma map_act (f:R →+* S) (g:Word s) (a:R) (u:Fin s → R) :
    f ∘ act g a u = act g (f a) (f ∘ u) := by
  induction g with
  | nil => rfl
  | cons t g ih =>
    change f ∘ move t.1 (a*t.2) (act g a u) = move t.1 (f a*t.2) (act g (f a) (f ∘ u))
    rw [map_move,map_mul,map_intCast,ih]
lemma map_undo (f:R →+* S) (g:Word s) (u:Fin s → R) :
    f ∘ undo g u = undo g (f ∘ u) := by
  induction g generalizing u with
  | nil => rfl
  | cons t g ih =>
    change f ∘ undo g (move t.1 (-t.2:R) u) = undo g (move t.1 (-t.2:S) (f ∘ u))
    rw [ih,map_move,map_neg,map_intCast]
def Height (w:ι → ℝ) (u:Fin s → Vec p s ι) :=
  ∀ i,WDeg w (i.val+1) (u i)
def Order (w:ι → ℝ) (u:Fin s → Vec p s ι) :=
  ∀ i,Small w (i.val+1) (u i)
variable {u:Fin s → Vec p s ι}
lemma Height.move (hu:Height w u) (i:Fin s) (h:WDeg w 1 x) :
    Height w (Column.move i x u) := by
  have prev:WDeg w i.val (prior i u) := by
    unfold prior
    split
    · exact WDeg.one.mono (by positivity)
    · have co:((i.val-1:ℕ):ℝ)+1 = i.val := by exact_mod_cast Nat.sub_add_cancel (by omega:1 ≤ i.val)
      simpa only [co] using hu ⟨i.val-1,by omega⟩
  intro j
  unfold Column.move
  split
  next e =>
    subst j
    exact (hu i).add ((h.mul prev).mono (by linarith))
  · exact hu j
lemma Order.move [NeZero s] (hu:Order w u) (i:Fin s) (hw : ∀ j,0 ≤ w j)
    (h:Low w 1 (W.base x)) : Order w (Column.move i x u) := by
  have prev:Small w i.val (prior i u) := by
    unfold prior
    split
    · intro j hj; omega
    · simpa only [Nat.sub_add_cancel (by omega:1 ≤ i.val)] using hu ⟨i.val-1,by omega⟩
  intro j
  unfold Column.move
  split
  next e => subst j; exact (hu i).add (prev.step hw h)
  · exact hu j
lemma int_deg (t:ℤ) : WDeg w 0 (t:Vec p s ι) := by
  rw [← map_intCast (W.map (p := p) (s := s) (C (σ := ι) (R := ZMod p)))]
  exact WDeg.map_C
lemma Height.act (hu:Height w u) (g:Word s) (h:WDeg w 1 x) :
    Height w (Column.act g x u) := by
  induction g with
  | nil => exact hu
  | cons t g ih =>
    exact ih.move t.1 ((h.mul (int_deg t.2)).mono (by norm_num))
lemma Height.undo (hu:Height w u) (g:Word s) : Height w (Column.undo g u) := by
  induction g generalizing u with
  | nil => exact hu
  | cons t g ih =>
    exact ih (hu.move t.1 ((int_deg t.2).neg.mono zero_le_one))
def degree (p:ℕ) (a:Coord s) : ℝ := (a.1.val+1)*(p:ℝ)^a.2.val
def weight (p:ℕ) (a:Coord s) : ℝ := if a.2.val ≤ a.1.val then (p:ℝ)^a.2.val else 0
def vector (f:Coord s → MvPolynomial ι (ZMod p)) (i:Fin s) : Vec p s ι :=
  ⟨fun j => f (i,j)⟩
def entries (u:Fin s → Vec p s ι) (a:Coord s) := (u a.1).slot a.2
lemma height_vector {f:Coord s → MvPolynomial ι (ZMod p)}
    (h : ∀ j,Deg w (degree p j) (f j)) : Height w (vector f) :=
  fun i j => h (i,j)
lemma order_vector {f:Coord s → MvPolynomial ι (ZMod p)}
    (h : ∀ j,Low w (weight p j) (f j)) : Order w (vector f) := by
  intro i j hj
  have e := h (i,j)
  simp only [weight,if_pos (Nat.le_of_lt_succ hj)] at e
  exact e
end
section
variable {p s:ℕ} {ι:Type}
variable {w:ι → ℝ} {n:ℕ} {x y:Vec p s ι}
variable {R S:Type} [CommRing R] [CommRing S]
variable {u:Fin s → Vec p s ι}
lemma Order.entries (h:Order w u) (hw : ∀ j,0 ≤ w j) (a:Coord s) :
    Low w (weight p a) (Column.entries u a) := by
  unfold weight
  split
  next le => exact h a.1 a.2 (Nat.lt_succ_of_le le)
  · exact Low.any hw
end
section
variable {p s:ℕ} [Fact p.Prime] {ι:Type}
variable {w:ι → ℝ} {n:ℕ} {x y:Vec p s ι}
variable {R S:Type} [CommRing R] [CommRing S]
variable {u:Fin s → Vec p s ι}
variable (p)
def point (g:Word s) : Coord s → MvPolynomial (Coord s) (ZMod p) :=
  entries (act g 1 (vector X))
abbrev Extended (s:ℕ) := Option (Coord s)
def extra (w:Coord s → ℝ) (a:Extended s) := a.elim 1 w
def path (g:Word s) (i:Fin s) : Coord s → MvPolynomial (Extended s) (ZMod p) :=
  entries (act g 1 (move i (W.teich (X none)) (vector (fun a => X (some a)))))
def changeAt (i:Fin s) (x:ℤ) : Coord s → MvPolynomial (Extended s) (ZMod p) :=
  entries (move i (W.teich (C (x:ZMod p)+X none) - (x:Vec p s (Extended s)))
    (vector (fun a => X (some a))))
def atNode (s:ℕ) (x:ℤ) : Extended s → MvPolynomial (Extended s) (ZMod p) :=
  fun j => j.elim (C (x:ZMod p)+X none) (fun a => X (some a))
lemma point_deg (g:Word s) (a:Coord s) :
    Deg (degree p) (degree p a) (point p g a) :=
  ((height_vector (w := degree p) (f := X) (fun _ => Deg.X le_rfl)).act g
    (WDeg.one.mono zero_le_one)) a.1 a.2
lemma path_deg (g:Word s) (i:Fin s) (a:Coord s) :
    Deg (extra (degree p)) (degree p a) (path p g i a) :=
  (((height_vector (w := extra (degree p)) (f := fun a => X (some a))
      (fun _ => Deg.X le_rfl)).move i (WDeg.teich (Deg.X le_rfl))).act g
      (WDeg.one.mono zero_le_one)) a.1 a.2
lemma change_low [NeZero s] (i:Fin s) (x:ℤ) (a:Coord s) :
    Low (extra (weight p)) (weight p a) (changeAt p i x a) := by
  have hw : ∀ j:Extended s,0 ≤ extra (weight p) j := by
    rintro (_|j)
    · exact zero_le_one
    · change 0 ≤ weight p j
      unfold weight
      split <;> positivity
  unfold changeAt
  refine Order.entries (Order.move ?_ i hw ?_) hw a
  rotate_left
  · rw [map_sub,W.base_teich,map_intCast,add_comm]
    rw [map_intCast,add_sub_cancel_right]
    exact Low.X le_rfl
  · exact order_vector (fun _ => Low.X le_rfl)
variable {p} {κ:Type}
lemma at_entries (f:ι → MvPolynomial κ (ZMod p)) (u:Fin s → Vec p s ι)
    (a:Coord s) : aeval f (entries u a) = entries (W.map (p := p) (s := s) (aeval (R := ZMod p) f) ∘ u) a := rfl
lemma at_vector (f:ι → MvPolynomial κ (ZMod p)) (v:Coord s → ι) :
    W.map (p := p) (s := s) (aeval (R := ZMod p) f) ∘ vector (fun a => X (v a)) = vector (fun a => f (v a)) := by
  funext i
  apply W.ext
  intro j
  simp [vector]
lemma at_generic (f:Coord s → MvPolynomial κ (ZMod p)) :
    W.map (p := p) (s := s) (aeval (R := ZMod p) f) ∘ vector X = vector f :=
  at_vector f id
lemma unroll (g:Word s) (i:Fin s) (x:ℤ) (u:Fin s → R) :
    act (g ++ [(i,x)]) 1 u = act g 1 (move i (x:R) u) := by
  simp [act]
lemma line (g:Word s) (i:Fin s) (x:ℤ) (a:Coord s) :
    aeval (atNode p s x) (path p g i a) =
      aeval (changeAt p i x) (point p (g ++ [(i,x)]) a) := by
  have drop:W.map (p := p) (s := s) (aeval (R := ZMod p) (atNode p s x)) ∘ vector (fun a:Coord s => X (some a)) =
      vector (fun a => X (some a)) := at_vector _ some
  rw [path,point,unroll,at_entries,at_entries,map_act,map_one,map_move,drop,
    map_act,map_one,map_move,at_generic,W.map_teich,aeval_X,map_intCast]
  change entries (act g 1 (move i (W.teich (C (x:ZMod p)+X none)) (vector (fun j => X (some j))))) a =
    entries (act g 1 (move i (x:Vec p s (Extended s))
      (move i (W.teich (C (x:ZMod p)+X none) - (x:Vec p s (Extended s))) (vector (fun j => X (some j)))))) a
  rw [twice,add_sub_cancel]
lemma anchor (g:Word s) (i:Fin s) (a:Coord s) :
    aeval (fun j => Option.elim j (0:MvPolynomial (Coord s) (ZMod p)) X)
      (path p g i a) = point p g a := by
  rw [path,at_entries,map_act,map_one,map_move,W.map_teich,aeval_X,
    Option.elim_none,map_zero,move_zero,at_vector]
  rfl
def deformation (p:ℕ) [Fact p.Prime] (g:Word s) :
    Coord s → MvPolynomial (Extended s) (ZMod p) :=
  entries (act g (W.teich (X none)) (vector (fun i => X (some i))))
lemma tri (g:Word s) (n m:Coord s →₀ ℕ) (h:Finsupp.weight (degree p) n ≤
    Finsupp.weight (degree p) m) :
    (aeval (point p g) (monomial n (1:ZMod p))).coeff m = if n=m then 1 else 0 := by
  refine option_tri (deformation p g) ?_ ?_ ?_ n m h
  · intro a
    exact ((height_vector (w := extra (degree p)) (f := fun j => X (some j))
      (fun _ => Deg.X le_rfl)).act g (WDeg.teich (Deg.X le_rfl))) a.1 a.2
  · intro a
    rw [deformation,at_entries,map_act,W.map_teich,aeval_X,Option.elim_none,
      map_zero,act_zero,at_vector]
    rfl
  · intro a
    rw [deformation,at_entries,map_act,W.map_teich,aeval_X,Option.elim_none,
      map_one,at_vector]
    rfl
section
open Matrix
section
variable {V B C:Type} [Fintype V] [Fintype B] [Fintype C] [DecidableEq V]
  [DecidableEq B] [DecidableEq C]
def select (e:B ↪ V) : Matrix B V (ZMod p) := (1:Matrix V V _).submatrix e id
def normalize (M:Matrix V V (ZMod p)) (e:C ↪ V) :=
  M.submatrix id e*(M.submatrix e e)⁻¹
end
section
variable {V B C:Type} [Fintype B] [Fintype C] [DecidableEq V]
 [DecidableEq B] [DecidableEq C]
lemma det_one (M:Matrix V V (ZMod p)) (e:C ↪ V) (w:V → ℝ)
    (h : ∀ i j,w i ≤ w j → M i j = if i = j then 1 else 0) :
    (M.submatrix e e).det = 1 := by
  let b (i:C) := -w (e i)
  have tr:(M.submatrix e e).BlockTriangular b := by
    intro i j hij
    have lt:w (e i) < w (e j) := neg_lt_neg_iff.mp hij
    exact (h _ _ lt.le).trans (if_neg (ne_of_apply_ne w lt.ne))
  rw [tr.det]
  apply Finset.prod_eq_one
  intro a _
  have hb:(M.submatrix e e).toSquareBlock b a = 1 := by
    ext i j
    have eq:w (e i.val) = w (e j.val) := neg_injective (i.property.trans j.property.symm)
    change M (e i.val) (e j.val) = _
    simp only [h _ _ eq.le,Matrix.one_apply,e.injective.eq_iff,Subtype.val_inj]
  rw [hb,Matrix.det_one]
end
section
variable {V B C:Type} [Fintype V] [Fintype C] [DecidableEq V]
 [DecidableEq B] [DecidableEq C]
lemma project (M:Matrix V V (ZMod p)) (e:C ↪ V) (k:B ↪ C)
    (unit:(M.submatrix e e).det = 1) :
    select (p := p) (k.trans e)*(normalize M e).submatrix id k = 1 := by
  have he:select (p := p) e*M.submatrix id e = M.submatrix e e := by
    ext i j
    simp [select,Matrix.mul_apply,Matrix.one_apply,ite_mul]
  have h:select (p := p) e*normalize M e = 1 := by
    rw [normalize,← Matrix.mul_assoc,he,Matrix.mul_nonsing_inv _ (by rw [unit]; exact isUnit_one)]
  have sub:select (p := p) (k.trans e) = (select (p := p) e).submatrix k (id:V → V) := rfl
  rw [sub,← Matrix.submatrix_mul _ _ k id k Function.bijective_id,h,Matrix.submatrix_one_embedding]
end
end
section
open Polynomial
variable {V:Type} {e h:ℕ}
def shrink (p e:ℕ) [Fact p.Prime] :
    Polynomial (ZMod p) →ₗ[ZMod p] Polynomial (ZMod p) where
  toFun := Polynomial.contract (p^e)
  map_add' := contract_add (pow_ne_zero e (Fact.out:p.Prime).ne_zero)
  map_smul' c f := by
    ext n
    simp only [RingHom.id_apply,Polynomial.coeff_smul,coeff_contract (pow_ne_zero e (Fact.out:p.Prime).ne_zero)]
lemma shrink_deg {f:Polynomial (ZMod p)} {d:ℕ} (h:f.natDegree ≤ d*p^e) :
    (shrink p e f).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact (coeff_contract (pow_ne_zero e (Fact.out:p.Prime).ne_zero) f i).trans
    (Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt (Nat.mul_lt_mul_of_pos_right hi (pow_pos (Fact.out:p.Prime).pos e))))
lemma shrink_zero (f:Polynomial (ZMod p)) : (shrink p e f).eval 0 = f.eval 0 := by
  rw [← taylor_coeff_zero,← taylor_coeff_zero,taylor_zero,taylor_zero]
  simpa only [Nat.zero_mul] using! coeff_contract (pow_ne_zero e (Fact.out:p.Prime).ne_zero) f 0
lemma shrink_order (x:ZMod p) (f:Polynomial (ZMod p))
    (hf : ∀ i < (h+1)*p^e,(taylor x f).coeff i = 0) :
    (taylor x (shrink p e f)).coeff h = 0 := by
  obtain ⟨g,hg⟩ := Polynomial.X_pow_dvd_iff.mpr hf
  have pow:(Polynomial.X - Polynomial.C x)^(p^e) =
      expand (ZMod p) (p^e) (Polynomial.X - Polynomial.C x) := by
    rw [sub_pow_char_pow,← map_pow,map_sub,Polynomial.expand_X,Polynomial.expand_C]
    have:x^(p^e) = x := by
      clear hf hg
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    rw [this]
  have eq := congrArg (taylor (-x)) hg
  rw [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,taylor_X,
    map_neg,← sub_eq_add_neg,Nat.mul_comm,pow_mul,pow,← map_pow,mul_comm] at eq
  apply Polynomial.X_pow_dvd_iff.mp _ h (Nat.lt_succ_self _)
  rw [eq]
  change _ ∣ taylor x (Polynomial.contract (p^e) _)
  rw [contract_mul_expand (pow_ne_zero e (Fact.out:p.Prime).ne_zero),taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,
    add_sub_cancel_right]
  exact dvd_mul_left _ _
lemma shrink_mem (x:ZMod p) (f:V → Polynomial (ZMod p)) (B:Submodule (ZMod p) (V → ZMod p))
    (hf : ∀ i < (h+1)*p^e,(fun v => (taylor x (f v)).coeff i) ∈ B) :
    (fun v => (taylor x (shrink p e (f v))).coeff h) ∈ B := by
  let L (i:Fin ((h+1)*p^e)) := (Polynomial.lcoeff (ZMod p) i).comp (taylor x)
  let K := (Polynomial.lcoeff (ZMod p) h).comp ((taylor x).comp (shrink p e))
  have hk:K ∈ Submodule.span (ZMod p) (Set.range L) := by
    apply mem_span_of_iInf_ker_le_ker
    intro g hg
    exact shrink_order x g (fun i hi => (Submodule.mem_iInf _).mp hg ⟨i,hi⟩)
  refine Submodule.span_induction (p := fun u _ => (fun v => u (f v)) ∈ B) ?_ ?_ ?_ ?_ hk
  · rintro _ ⟨i,rfl⟩
    exact hf i i.isLt
  · exact B.zero_mem
  · exact fun _ _ _ _ hu hv => B.add_mem hu hv
  · exact fun c _ _ hu => B.smul_mem c hu
end
abbrev Room (p s d:ℕ) :=
  {m:Coord s →₀ ℕ // Finsupp.weight (degree p) m ≤ (d:ℝ)}
lemma positive (a:Coord s) : 0 < degree p a :=
  mul_pos (by positivity) (pow_pos (Nat.cast_pos.mpr (Fact.out:p.Prime).pos) _)
instance {d:ℕ} : Fintype (Room p s d) :=
  let := finite_weight_le (positive (p := p) (s := s)) (d:ℝ)
  Fintype.ofFinite _
variable {d:ℕ} {a:ℝ}
abbrev Window (p s d:ℕ) (a:ℝ) :=
  {m:Room p s d // Finsupp.weight (weight p) m.val ≤ a}
def extract (v:Room p s d) := monomial v.val (1:ZMod p)
def cell (g:Word s) (v:Room p s d) := aeval (point p g) (extract v)
def table (p d:ℕ) [Fact p.Prime] (g:Word s) : Matrix (Room p s d) (Room p s d) (ZMod p) :=
  Matrix.of fun i j => (cell g i).coeff j.val
def inc (p s d:ℕ) (a:ℝ) : Window p s d a ↪ Room p s d :=
  ⟨Subtype.val,Subtype.val_injective⟩
open scoped Classical
def frame (p d:ℕ) [Fact p.Prime] (a:ℝ) (g:Word s) :=
  normalize (table p d g) (inc p s d a)
def space (p d:ℕ) [Fact p.Prime] (a:ℝ) (g:Word s) :=
  Submodule.span (ZMod p) (Set.range fun m:Window p s d a =>
    fun v:Room p s d => (cell g v).coeff m.val.val)
lemma project_frame {B:Type} [DecidableEq B] (g:Word s)
    (k:B ↪ Window p s d a) :
    select (p := p) (k.trans (inc p s d a))*(frame p d a g).submatrix id k = 1 := by
  apply project
  apply det_one _ _ (fun v => Finsupp.weight (degree p) v.val)
  intro i j hi
  simpa only [table,Matrix.of_apply,cell,extract,Subtype.val_inj] using tri g i.val j.val hi
lemma dim (p d:ℕ) [Fact p.Prime] (a:ℝ) (g:Word s) :
    Module.finrank (ZMod p) (space p d a g) ≤ Fintype.card (Window p s d a) :=
  finrank_range_le_card _
lemma cell_deg (g:Word s) (v:Room p s d) :
    Deg (degree p) d (cell g v) :=
  (Deg.monomial v.property).aeval (point_deg p g)
lemma coeff_mem (g:Word s) (m:Coord s →₀ ℕ) (h:Finsupp.weight (weight p) m ≤ a) :
    (fun v:Room p s d => (cell g v).coeff m) ∈ space p d a g := by
  by_cases hm:Finsupp.weight (degree p) m ≤ (d:ℝ)
  · exact Submodule.subset_span ⟨⟨⟨m,hm⟩,h⟩,rfl⟩
  · have hz:(fun v:Room p s d => (cell g v).coeff m) = 0 := by
      funext v
      exact (cell_deg g v).coeff_eq_zero (lt_of_not_ge hm)
    rw [hz]
    exact Submodule.zero_mem _
lemma on_change [NeZero s] (g:Word s) (i:Fin s) (x:ℤ)
    (m:Extended s →₀ ℕ) (h:Finsupp.weight (extra (weight p)) m ≤ a) :
    (fun v:Room p s d => (aeval (changeAt p i x) (cell g v)).coeff m) ∈ space p d a g := by
  let ψ := (lcoeff (ZMod p) m).comp (aeval (R := ZMod p) (changeAt p i x)).toLinearMap
  let S := Finset.univ.biUnion fun v:Room p s d => (cell g v).support
  have split (v:Room p s d) :
      cell g v = ∑ n ∈ S,(cell g v).coeff n • monomial n (1:ZMod p) := by
    simp only [← map_smul,smul_eq_mul,mul_one]
    refine (as_sum _).trans (Finset.sum_subset ?_ ?_)
    · exact fun _ h' => Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,h'⟩
    · intro n _ hn
      rw [notMem_support_iff.mp hn,map_zero]
  have e:(fun v:Room p s d => ψ (cell g v)) =
      ∑ n ∈ S,ψ (monomial n 1) • (fun v => (cell g v).coeff n) := by
    funext v
    exact (congrArg ψ (split v)).trans (by simp [Finset.sum_apply,mul_comm])
  change (fun v:Room p s d => ψ (cell g v)) ∈ _
  rw [e]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases hz:ψ (monomial n 1) = 0
  · rw [hz,zero_smul]
    exact Submodule.zero_mem _
  have hl:Low (weight p) (Finsupp.weight (weight p) n) (monomial n (1:ZMod p)) :=
    Low.monomial le_rfl
  exact Submodule.smul_mem _ _ (coeff_mem g n (((hl.aeval (change_low p i x)) m
      (mem_support_iff.mpr hz)).trans h))
variable {k e:ℕ}
def Fits (p d k:ℕ) [Fact p.Prime] (b:ℝ) (g:Word s) (i:Fin s) (n:ℕ)
    (z:Room p s d → ZMod p) : Prop :=
  ∃ f:Room p s d → Polynomial (ZMod p),(∀ v,(f v).natDegree ≤ k) ∧
    (∀ v,(f v).eval 0 = z v) ∧
    ∀ (x:ℤ) (h:ℕ),h < n → (fun v => (Polynomial.taylor (x:ZMod p) (f v)).coeff h)
      ∈ space p d b (g ++ [(i,x)])
lemma generator [NeZero s] (g:Word s) (i:Fin s) (m:Window p s (k*p^e) a)
    (n:ℕ) :
    Fits p (k*p^e) k (a+n*(p:ℝ)^e) g i n (fun v => (cell g v).coeff m.val.val) := by
  let f (v:Room p s (k*p^e)) := (optionEquivRight _ _
    (aeval (path p g i) (extract v))).coeff m.val.val
  refine ⟨fun v => shrink p e (f v),?_,?_,?_⟩
  · intro v
    apply shrink_deg
    have h:Deg (degree p) (↑(k*p^e:ℕ)) (extract v) := Deg.monomial v.property
    exact option_degree_coarse (fun j => (positive _).le) (h.aeval (path_deg p g i)) _
  · intro v
    rw [shrink_zero]
    unfold f
    rw [optionEquivRight_eval_coeff,map_zero,← AlgHom.comp_apply,comp_aeval]
    simp only [anchor,cell]
  · intro x h hh
    apply shrink_mem (f := f)
    intro j hj
    have eq (u:WP (Fin s) s (ZMod p)) :
        aeval (atNode p s x) (aeval (path p g i) u) =
        aeval (changeAt p i x) (aeval (point p (g ++ [(i,x)])) u) := by
      simp only [← AlgHom.comp_apply,comp_aeval,line]
    simp only [f,optionEquivRight_taylor_coeff,optionEquivRight_coeff_coeff]
    change (fun v => (aeval (atNode p s x) (aeval (path p g i) (extract v))).coeff _) ∈ _
    simp_rw [eq]
    apply on_change
    unfold extra
    rw [weight_option,add_comm a]
    refine add_le_add ?_ m.property
    exact_mod_cast hj.le.trans (Nat.mul_le_mul_right _ hh)
lemma normalized [NeZero s] (g:Word s) (i:Fin s) (t:Window p s (k*p^e) a) (n:ℕ) :
    Fits p (k*p^e) k (a+n*(p:ℝ)^e) g i n (fun v => frame p (k*p^e) a g v t) := by
  let E := inc p s (k*p^e) a
  let A := ((table p (k*p^e) g).submatrix E E)⁻¹
  choose f deg anchor nodes using fun m:Window p s (k*p^e) a => generator g i m n
  refine ⟨fun v => ∑ m,A m t • f m v,fun v => ?_,fun v => ?_,fun x h hh => ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
      (Polynomial.natDegree_smul_le _ _).trans (deg m v)
  · simp only [Polynomial.eval_finsetSum,Polynomial.eval_smul,anchor,smul_eq_mul]
    change _ = ∑ m,table p (k*p^e) g v (E m)*A m t
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  · have mem := (space p (k*p^e) (a+n*(p:ℝ)^e) (g ++ [(i,x)])).sum_mem
      (t := Finset.univ) (fun m _ => Submodule.smul_mem _ (A m t) (nodes m x h hh))
    convert mem using 1
    funext v
    simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,Polynomial.finsetSum_coeff,
      Polynomial.coeff_smul]
lemma included (g:Word s) (m:Window p s d a) {b:ℝ} (le:a ≤ b) :
    (fun v => frame p d a g v m) ∈ space p d b g := by
  let E := inc p s d a
  let A := ((table p d g).submatrix E E)⁻¹
  have mem := (space p d b g).sum_mem (t := Finset.univ) (fun j:Window p s d a =>
    fun _ => Submodule.smul_mem _ (A j m) (coeff_mem g _ (j.property.trans le)))
  convert mem using 1
  funext v
  change (∑ j,table p d g v (E j)*A j m) = _
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
def highRow (s:ℕ) [NeZero s] : Fin s := ⟨s-1,by have := NeZero.ne s; omega⟩
section
variable [NeZero s]
def central (x:ℤ) (u:Fin s → R) : Fin s → R :=
  fun j => if j = highRow s then (x:R)+u j else u j
def read (p:ℕ) [Fact p.Prime] (s:ℕ) [NeZero s] (g:Word s) : Vec p s (Coord s) :=
  undo g (vector X) (highRow s)
lemma center (g:Word s) (x:ℤ) :
    let u := vector (p := p) (fun i:Coord s => X i)
    let f := entries (act g 1 (central x u))
    W.map (aeval (R := ZMod p) f) (read p s g) = (x:Vec p s (Coord s))+u (highRow s) := by
  intro u f
  rw [read,← Function.comp_apply (f := W.map _),map_undo,at_generic]
  change undo g (act g 1 (central x u)) (highRow s) = _
  rw [undo_act]
  simp [central]
lemma read_deg (g:Word s) : WDeg (degree p) s (read p s g) := by
  have e:(↑(highRow s).val:ℝ)+1 = s := by
    exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne s))
  exact ((height_vector (p := p) (s := s) (f := X) (fun _ => Deg.X le_rfl)).undo g
    (highRow s)).mono e.le
end
lemma append (g h:Word s) (u:Fin s → R) :
    act (g ++ h) 1 u = act g 1 (act h 1 u) := by
  simp only [act,List.foldr_append]
section
variable [NeZero s]
def addRow (i:Fin s) (x:ℤ) (u:Fin s → R) : Fin s → R :=
  fun j => if j = i then (x:R)+u j else u j
end
lemma translation (i:Fin s) (x:ℤ) :
    ∃ g:Word s, ∀ {K:Type} [CommRing K] (u:Fin s → K),act g 1 u = addRow i x u := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
   induction i using Fin.induction generalizing x with
   | zero =>
    refine ⟨[(0,x)],?_⟩
    intro K inst u
    funext j
    by_cases h:j = 0 <;> simp [act,move,prior,addRow,h,eq_comm,add_comm]
   | succ i ih =>
    obtain ⟨a,ha⟩ := ih x
    obtain ⟨b,hb⟩ := ih (-x)
    refine ⟨[(i.succ,1)] ++ (a ++ ([(i.succ,-1)] ++ b)),?_⟩
    intro K inst u
    rw [append,append,append,hb,ha]
    have prev (v:Fin _ → K) : prior i.succ v = v i.castSucc := by
      simp [prior]
      rfl
    funext j
    have ne:i.succ ≠ i.castSucc := by simp [Fin.ext_iff]
    by_cases h:j = i.succ
    · subst j
      simp only [act,List.foldr_cons,List.foldr_nil,move,if_true,prev,addRow,
        if_neg ne,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul]
      ring
    · by_cases e:j = i.castSucc <;> simp [act,move,addRow,h,Ne.symm h,e,ne,ne.symm]
section
variable [NeZero s]
lemma center_word (x:ℤ) :
    ∃ g:Word s, ∀ {K:Type} [CommRing K] (u:Fin s → K),act g 1 u = central x u :=
  translation (highRow s) x
end
end
end FermatCatalanBlocks.Column
namespace FermatCatalanBlocks.Column
open Finset Real OAI.ABC.Witt
open scoped Classical
section
variable {p s d:ℕ} [Fact p.Prime]
abbrev Core (p s d:ℕ) (r:ℝ) :=
  {x:Room p s d // Finsupp.weight (degree p) x.val ≤ r}
def coreRadius (s d:ℕ) : ℝ := d/(8*(s:ℝ)^9)
lemma weight_le (a:Coord s) : weight p a ≤ degree p a := by
  have h := (positive (p := p) a).le
  unfold weight
  split
  · exact le_mul_of_one_le_left (by positivity) (by simp)
  · exact h
def embed {a r:ℝ} (h:r ≤ a) : Core p s d r ↪ Window p s d a :=
  ⟨fun x => ⟨x.val,((weight_mono weight_le x.val.val).trans x.property).trans h⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun y:Window p s d a => y.val) eq)⟩
lemma volume (p s d:ℕ) [Fact p.Prime] (k:ℕ) (hk:0 < k) {r:ℝ}
    (hr:(d:ℝ) ≤ k*r) :
    Fintype.card (Room p s d) ≤ k^(s*s)*Fintype.card (Core p s d r) := by
  let q (v:Room p s d) := Finsupp.equivFunOnFinite.symm (fun a => v.val a/k)
  have low (v) : Finsupp.weight (degree p) (q v) ≤ r := by
    have e:k • q v ≤ v.val := by
      intro a
      rw [Finsupp.smul_apply,smul_eq_mul]
      exact Nat.mul_div_le _ _
    have le := ((weight_monotone (fun a => (positive (p := p) a).le) e).trans v.property).trans hr
    change Finsupp.weight (degree p) (k • q v) ≤ (k:ℝ)*r at le
    rw [map_nsmul,nsmul_eq_mul] at le
    exact le_of_mul_le_mul_left le (by positivity:(0:ℝ) < k)
  have small (v) : Finsupp.weight (degree p) (q v) ≤ d := by
    refine le_trans (weight_monotone (fun a => (positive (p := p) a).le) ?_) v.property
    exact fun a => Nat.div_le_self (v.val a) k
  let code (v:Room p s d) : (Coord s → Fin k) × Core p s d r :=
    (fun a => ⟨v.val a % k,Nat.mod_lt _ hk⟩,⟨⟨q v,small v⟩,low v⟩)
  have inj:Function.Injective code := by
    intro x y eq
    apply Subtype.ext
    ext a
    have r1:x.val a % k = y.val a % k := congrArg (fun v => (v.1 a).val) eq
    have r2:x.val a/k = y.val a/k := congrArg (fun v => v.2.val.val a) eq
    simpa only [Nat.mod_add_div] using congrArg₂ (· + ·) r1 (congrArg (k * ·) r2)
  simpa [Coord,Fintype.card_prod] using Fintype.card_le_of_injective code inj
lemma small_ratio (p s d:ℕ) [Fact p.Prime] (hs:10^10 ≤ (s:ℝ)) :
    (Fintype.card (Room p s d) : ℝ) ≤
      exp ((s:ℝ)^3)*Fintype.card (Core p s d (coreRadius s d)) := by
  have sp:(0:ℝ) < s := by linarith
  have hn:0 < s := by exact_mod_cast sp
  have bd := volume p s d (8*s^9) (by positivity) (r := coreRadius s d)
    (by unfold coreRadius; push_cast; rw [mul_div_cancel₀ _ (by positivity)])
  refine (Nat.cast_le.mpr bd).trans ?_
  push_cast
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.le_exp_of_log_le
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  have hlog := Real.log_le_self (show 0 ≤ (s:ℝ)/100 by positivity)
  rw [log_div sp.ne' (by norm_num)] at hlog
  have le:log 8+9*log s ≤ (s:ℝ) := by
    linarith only [hs,hlog,log_le_self (show (0:ℝ) ≤ 8 by norm_num),
      log_le_self (show (0:ℝ) ≤ 100 by norm_num)]
  exact (mul_le_mul_of_nonneg_left le (by positivity:0 ≤ (s:ℝ)*s)).trans_eq (by ring)
variable {Y:Type} [Fintype Y]
def mass (f:Y → ℝ) (r:ℝ) : ℝ :=
  ((univ.filter (fun i => f i ≤ r)).card:ℝ)
lemma pick (f:Y → ℝ) {a c:ℝ} (hl:0 < c)
    (size:(Fintype.card Y:ℝ) ≤ exp (c*a)*mass f a) (hm:0 < mass f a) :
    ∃ t:ℝ,a ≤ t ∧ t ≤ 2*a ∧
      ∀ h:ℝ,0 ≤ h → mass f (t+h) ≤ exp (c*h)*mass f t := by
  let A := insert a ((univ.image f).filter (a ≤ ·))
  let value (x:ℝ) := mass f x*exp (-c*x)
  have mem:a ∈ A := mem_insert_self ..
  obtain ⟨t,ht,best⟩ := exists_max_image A value ⟨a,mem⟩
  have lo:a ≤ t := by
    rcases mem_insert.mp ht with rfl|h
    · exact le_rfl
    · exact (mem_filter.mp h).2
  have price (x:ℝ) (h:a ≤ x) : mass f x ≤ exp (c*(x-t))*mass f t := by
    let S := A.filter (· ≤ x)
    obtain ⟨r,hr,top⟩ := exists_max_image S id ⟨a,mem_filter.mpr ⟨mem,h⟩⟩
    obtain ⟨ra,rx⟩ := mem_filter.mp hr
    have le:mass f x ≤ mass f r := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      have ix := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases le_total (f i) a with hi|hi
      · exact hi.trans (top a (mem_filter.mpr ⟨mem,h⟩))
      · exact top (f i) (mem_filter.mpr ⟨mem_insert_of_mem
          (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hi⟩),ix⟩)
    have aux:mass f r ≤ exp (c*(r-t))*mass f t := by
      apply le_of_mul_le_mul_right _ (exp_pos (-c*r))
      rw [mul_right_comm,← exp_add,show c*(r-t) + -c*r = -c*t by ring,mul_comm (exp (-c*t))]
      exact best r ra
    exact le.trans (aux.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (by gcongr)) (Nat.cast_nonneg _)))
  refine ⟨t,lo,?_,?_⟩
  have ht':mass f t ≤ Fintype.card Y := Nat.cast_le.mpr (card_le_univ _)
  have z := (price a le_rfl).trans (mul_le_mul_of_nonneg_left (ht'.trans size) (exp_pos _).le)
  rw [← mul_assoc,← exp_add] at z
  have key:1 ≤ exp (c*(a-t)+c*a) := le_of_mul_le_mul_right (by rwa [one_mul]) hm
  rw [one_le_exp_iff] at key
  · nlinarith
  · intro h hh
    simpa only [add_sub_cancel_left] using price (t+h) (lo.trans (le_add_of_nonneg_right hh))
lemma grow (p s d:ℕ) [Fact p.Prime] (hs:10^10 ≤ (s:ℝ)) (hd:0 < d) :
    let r := coreRadius s d
    ∃ a:ℝ,r ≤ a ∧ a ≤ 2*r ∧ ∀ h:ℝ,0 ≤ h → (s:ℝ)^3/r*h ≤ 1 →
      (Fintype.card (Window p s d (a+h)) : ℝ) ≤
        (1+2*((s:ℝ)^3/r*h))*Fintype.card (Window p s d a) := by
  intro r
  have sp:(0:ℝ) < s := by linarith
  have rp:0 < r := by unfold r coreRadius; positivity
  let f := fun x:Room p s d => Finsupp.weight (weight p) x.val
  have eq (x) : mass f x = (Fintype.card (Window p s d x) : ℝ) := by
    unfold Window
    rw [Fintype.card_subtype]
    rfl
  have hm:0 < mass f r := by
    rw [eq]
    have:Nonempty (Window p s d r) := ⟨⟨⟨0,by simp⟩,by simpa using rp.le⟩⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have size:(Fintype.card (Room p s d) : ℝ) ≤ exp (((s:ℝ)^3/r)*r)*mass f r := by
    rw [div_mul_cancel₀ _ rp.ne',eq]
    refine (small_ratio p s d hs).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    exact Nat.cast_le.mpr (Fintype.card_le_of_embedding (embed le_rfl))
  obtain ⟨a,lo,hi,bound⟩ := pick f (by positivity:0 < (s:ℝ)^3/r) size hm
  refine ⟨a,lo,hi,fun h hh he => ?_⟩
  rw [← eq,← eq]
  apply (bound h hh).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have pos:0 ≤ (s:ℝ)^3/r*h := by positivity
  apply (exp_le_two_add_div_two_sub pos (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith
lemma room_for_product (hs:1 ≤ (s:ℝ)) (b:Core p s d (coreRadius s d))
    {f:MvPolynomial (Coord s) (ZMod p)} (h:Deg (degree p) (d/2) f) :
    Deg (degree p) d (extract b.val*f) := by
  have hb:Deg (degree p) (coreRadius s d) (extract b.val) := Deg.monomial b.property
  apply (hb.mul h).mono
  have le:coreRadius s d ≤ d/2 := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
    linarith only [one_le_pow₀ hs (n := 9)]
  linarith
lemma restrict_rank {X J:Type} [Fintype X] {a loss:ℝ}
    (hs:10^10 ≤ (s:ℝ)) (ha:coreRadius s d ≤ a)
    (A:Matrix J (X × Window p s d a) (ZMod p))
    (h:(A.rank:ℝ) ≤ exp loss*Fintype.card (X × Window p s d a)) :
    ((A.submatrix id (Prod.map id (embed (p := p) (s := s) (d := d) ha))).rank:ℝ) ≤
      exp (loss+(s:ℝ)^3)*Fintype.card (X × Core p s d (coreRadius s d)) := by
  refine (Nat.cast_le.mpr (A.rank_submatrix_le ..)).trans (h.trans ?_)
  have le := (Nat.cast_le.mpr (Fintype.card_le_of_embedding (inc p s d a))).trans
    (small_ratio p s d hs)
  simp only [Fintype.card_prod,Nat.cast_mul,exp_add]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))
    (exp_pos _).le).trans_eq (by ring)
end
end FermatCatalanBlocks.Column
namespace FermatCatalanBlocks.Column
open Real Matrix
open scoped Classical
lemma allowance {x:ℝ} (hx:10^10 ≤ x) :
    -100*x^196/(64*x)+x^3 ≤ -x^195 ∧ 2-x^214/(64*x)+x^3 ≤ -x^211 := by
  have hp:1 ≤ x := by linarith
  have pos:0 < x := by linarith
  have a:x^3 ≤ x^194 := pow_le_pow_right₀ hp (by decide)
  have b:x^3 ≤ x^211 := pow_le_pow_right₀ hp (by decide)
  have c:1 ≤ x^211 := one_le_pow₀ hp
  have u : -100*x^196/(64*x) = -100/64*x^195 := by field_simp
  have v:x^214/(64*x) = x^213/64 := by field_simp
  rw [u,v]
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_right hx (pow_nonneg pos.le 194),pow_nonneg pos.le 194]
  · have hx2:256 ≤ x^2 := by nlinarith
    linarith only [b,c,mul_le_mul_of_nonneg_right hx2 (pow_nonneg pos.le 211)]
end FermatCatalanBlocks.Column
namespace FermatCatalanBlocks.Column
namespace Hermite
open Polynomial
section
variable {R:Type*} [CommRing R] {m ν:ℕ}
def discrepancy {ι V B:Type} (x y:ι → Matrix V B R) (A:Matrix ι ι R) :
    Matrix (ι × V) (ι × B) R :=
  .of fun (i,v) (j,b) => A i j*(x j v b - y i v b)
end
end Hermite
end FermatCatalanBlocks.Column
namespace FermatCatalanBlocks.Column.Hermite
open Matrix Focus.Frame
open scoped Kronecker Classical
variable {p s d ν:ℕ} [Fact p.Prime] {I X V B:Type}
  [Fintype X] [Fintype V] [Fintype B]
lemma compose [DecidableEq V] [DecidableEq B] (x y z:X → Matrix V B (ZMod p)) (R S:Matrix X X (ZMod p)) :
    discrepancy x z (S*R) =
      (S ⊗ₖ (1:Matrix V V (ZMod p)))*discrepancy x y R +
      discrepancy y z S*(R ⊗ₖ (1:Matrix B B (ZMod p))) := by
  ext ⟨i,v⟩ ⟨j,b⟩
  simp only [discrepancy,of_apply,mul_apply,Matrix.add_apply,Fintype.sum_prod_type,
    Finset.sum_mul,kroneckerMap_apply,one_apply,mul_ite,ite_mul,zero_mul,
    mul_zero,mul_one,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring
lemma split_core [Fintype I] {a b c:ℝ} (hs:10^10 ≤ (s:ℝ)) (hc:coreRadius s d ≤ c)
    (x y:Fin ν → X → Matrix V (Window p s d c) (ZMod p))
    (z:I → Fin ν → X → Matrix V (Window p s d c) (ZMod p))
    (R:Fin ν → Matrix X X ℤ) (S:I → Fin ν → Matrix X X ℤ)
    (u : ∀ j,((discrepancy (x j) (y j) ((R j).map (Int.castRingHom (ZMod p)))).rank:ℝ) ≤
      Real.exp a*Fintype.card (X × Window p s d c))
    (v : ∀ i j,((discrepancy (y j) (z i j) ((S i j).map (Int.castRingHom (ZMod p)))).rank:ℝ) ≤
      Real.exp b*Fintype.card (X × Window p s d c)) :
    Split (a+(s:ℝ)^3) (b+(s:ℝ)^3) (fun i j =>
      (discrepancy (x j) (z i j) ((S i j*R j).map (Int.castRingHom (ZMod p)))).submatrix id
        (Prod.map id (embed (p := p) (s := s) (d := d) hc))) := by
  intro j
  let C (i:I) := (S i j).map (Int.castRingHom (ZMod p)) ⊗ₖ (1:Matrix V V (ZMod p))
  let A := discrepancy (x j) (y j) ((R j).map (Int.castRingHom (ZMod p)))
  let T (i:I) := discrepancy (y j) (z i j) ((S i j).map (Int.castRingHom (ZMod p))) *
    ((R j).map (Int.castRingHom (ZMod p)) ⊗ₖ (1:Matrix (Window p s d c) (Window p s d c) (ZMod p)))
  let f := Prod.map (id:X → X) (embed (p := p) (s := s) (d := d) hc)
  refine ⟨fun i => (C i*A).submatrix id f,fun i => (T i).submatrix id f,?_,?_,?_⟩
  · intro i
    dsimp only
    rw [Matrix.map_mul,compose _ (y j)]
    rfl
  · exact restrict_rank hs hc (across C*A)
      ((Nat.cast_le.mpr (rank_mul_le_right ..)).trans (u j))
  · exact fun i => restrict_rank hs hc (T i)
      ((Nat.cast_le.mpr (rank_mul_le_left ..)).trans (v i j))
end FermatCatalanBlocks.Column.Hermite
namespace FermatCatalanBlocks.Column
open MvPolynomial OAI.ABC OAI.ABC.Witt
open scoped Classical
section
variable {p s d:ℕ} [Fact p.Prime] {a:ℝ}
lemma annihilate (g:Word s) (f:MvPolynomial (Coord s) (ZMod p))
    (hd:Deg (degree p) d f) (hi:High (weight p) a (aeval (point p g) f))
    (v:Room p s d → ZMod p) (hv:v ∈ space p d a g) :
    (fun m => f.coeff m.val) ⬝ᵥ v = 0 := by
  have eq:f = ∑ i:Room p s d,f.coeff i.val • extract i := by
    ext m
    by_cases h:Finsupp.weight (degree p) m ≤ (d:ℝ)
    · rw [coeff_sum,Finset.sum_eq_single_of_mem (⟨m,h⟩ : Room p s d) (Finset.mem_univ _)]
      · simp [extract]
      · intro j _ hne
        have h':j.val ≠ m := fun e => hne (Subtype.ext e)
        simp [extract,coeff_monomial,h']
    · have hz:f.coeff m = 0 := hd.coeff_eq_zero (lt_of_not_ge h)
      rw [hz,coeff_sum]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have h':j.val ≠ m := fun e => h (e ▸ j.property)
      simp [extract,coeff_monomial,h']
  refine Submodule.span_induction (p := fun v _ =>
    (fun m:Room p s d => f.coeff m.val) ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j,rfl⟩
    have z := hi.coeff_eq_zero j.property
    rw [eq] at z
    simpa only [map_sum,map_smul,coeff_sum,coeff_smul,smul_eq_mul,dotProduct,cell] using z
  · exact dotProduct_zero _
  · intro x y _ _ hx hy
    rw [dotProduct_add,hx,hy,add_zero]
  · intro c x _ hx
    rw [dotProduct_smul,hx,smul_zero]
variable [NeZero s]
def scalar (g:Word s) (b:Core p s d (coreRadius s d)) (v:Room p s d) :
    WP Unit s (ZMod p) →ₗ[ZMod p] ZMod p :=
  (lcoeff (ZMod p) v.val).comp ((LinearMap.mulLeft (ZMod p) (extract b.val)).comp
    (waeval (R := ZMod p) (fun _:Unit => read p s g)).toLinearMap)
def IsCentral (x:ℤ) (h:Word s) : Prop :=
  ∀ {K:Type} [CommRing K] (u:Fin s → K),act h 1 u = central x u
lemma scalar_jet (x:ℤ) (h:Word s) (centrality:IsCentral x h) :
    ∀ {p d:ℕ} [Fact p.Prime] {a D r:ℝ},a ≤ r → (s:ℝ)*D ≤ d/2 →
      ∀ (g:Word s) (b:Core p s d (coreRadius s d)) (v:Room p s d → ZMod p),
      v ∈ space p d a (g ++ h) → ∀ f l:WP Unit s (ZMod p),
      Deg (wt p) D f → Deg (wt p) D l → Jet (fun _ => (x:W p s (ZMod p))) r f l →
      (fun i => scalar g b i f) ⬝ᵥ v = (fun i => scalar g b i l) ⬝ᵥ v := by
  intro p d _ a D r hr hd g b v hv f l hf hl jet
  have hh:W.map (aeval (R := ZMod p) (point p (g ++ h))) (read p s g) =
      (x:Vec p s (Coord s))+vector X (highRow s) := by
    rw [point,append,centrality]
    exact center g x
  let u := fun _:Unit => read p s g
  let y := fun _:Unit => (vector (p := p) X (highRow s))
  let z := fun _:Unit => (x:W p s (ZMod p))
  have eq:aeval (point p (g ++ h)) (waeval u (f-l)) = waeval y (Witt.shift z (f-l)) := by
    rw [algHom_waeval,waeval_shift]
    simp only [z,u,hh,map_intCast,y]
  have hi:High (weight p) r (waeval y (Witt.shift z (f-l))) := by
    unfold Jet at jet
    apply jet.aeval
    rintro ⟨i,j⟩
    apply Low.X
    have hj:j.val ≤ (highRow s).val := by unfold highRow; simp; omega
    simp [wt,weight,hj]
  have deg:Deg (degree p) (d/2) (waeval u (f-l)) := by
    apply Deg.mono _ hd
    apply ((hf.sub hl).scaled (Nat.cast_nonneg (α := ℝ) s)).aeval
    exact fun i => read_deg g i.2
  rw [← sub_eq_zero,← sub_dotProduct]
  have sub:(fun i => scalar g b i f) - (fun i => scalar g b i l) =
      fun i => (extract b.val*waeval u (f-l)).coeff i.val := by
    funext i
    rw [Pi.sub_apply,← map_sub]
    rfl
  rw [sub]
  refine annihilate _ _ (room_for_product (by exact_mod_cast NeZero.pos s) b deg) ?_ _ hv
  rw [map_mul,eq]
  apply High.mul_left _ (fun i => by unfold weight; split <;> positivity)
  exact fun i h => hr.trans_lt (hi i h)
end
end FermatCatalanBlocks.Column
namespace FermatCatalanBlocks.Column.Joint
open MvPolynomial OAI.ABC OAI.ABC.Witt
open scoped Classical
section
variable {ι:Type} [Fintype ι] {K:Type} [CommRing K] {s:ℕ}
section
open Finsupp
variable {ι σ M N:Type*}
section
variable [Finite ι] [AddCommMonoid M]
def joinAddEquiv:(ι → σ →₀ M) ≃+ ((ι × σ) →₀ M) :=
  addEquivFunOnFinite.symm.trans curryAddEquiv.symm
@[simp] lemma curry_joinAddEquiv (f:ι → σ →₀ M) (i:ι) :
    (joinAddEquiv f).curry i = f i := by
  ext; rfl
@[simp] lemma joinAddEquiv_curry (f:(ι × σ) →₀ M) :
    joinAddEquiv f.curry = f := by
  ext; rfl
end
variable [Fintype ι]
lemma sum_mapDomain_mk [AddCommMonoid M] (f:ι → σ →₀ M) :
    ∑ i,mapDomain (Prod.mk i) (f i) = joinAddEquiv f := by
  ext ⟨i,j⟩
  rw [finsetSum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mapDomain_apply (Prod.mk_right_injective i) _ _
  · rintro k _ h
    apply mapDomain_of_notMem_range
    rintro ⟨_,he⟩
    exact h (congrArg Prod.fst he)
lemma weight_eq_sum_curry [Semiring M] [AddCommMonoid N] [Module M N]
    (w:ι × σ → N) (f:(ι × σ) →₀ M) :
    Finsupp.weight w f = ∑ i,Finsupp.weight (fun x => w (i,x)) (f.curry i) := by
  have h := f.sum_curry_index (fun i x c => c • w (i,x))
  rw [sum_fintype _ _ (by simp)] at h
  simpa only [Prod.mk.eta,weight_apply] using h.symm
end
section
open MvPolynomial
variable {ι σ R:Type*} [CommSemiring R]
variable [Fintype ι]
lemma prod_rename_monomial (d:ι → σ →₀ ℕ) (a:ι → R) :
    ∏ i,rename (Prod.mk i) (monomial (d i) (a i)) =
      monomial (joinAddEquiv d) (∏ i,a i) := by
  simp only [rename_monomial, ← monomial_sum_prod,sum_mapDomain_mk]
end
def gather (L:ι → WP Unit s K →ₗ[K] K) : WP ι s K →ₗ[K] K :=
  (basisMonomials _ K).constr K fun m =>
    ∏ i,L i (rename (Prod.mk ()) (monomial (m.curry i) 1))
lemma gather_monomial (L:ι → WP Unit s K →ₗ[K] K) (m:ι × Fin s →₀ ℕ) (c:K) :
    gather L (monomial m c) =
      c * ∏ i,L i (rename (Prod.mk ()) (monomial (m.curry i) 1)) := by
  have h:monomial m c = c • basisMonomials _ K m := by
    rw [coe_basisMonomials,← map_smul,smul_eq_mul,mul_one]
  rw [h,map_smul,gather,Module.Basis.constr_basis,smul_eq_mul]
lemma gather_prod (L:ι → WP Unit s K →ₗ[K] K) (f:ι → MvPolynomial (Fin s) K) :
    gather L (∏ i,rename (Prod.mk i) (f i)) =
      ∏ i,L i (rename (Prod.mk ()) (f i)) := by
  have e (i) : f i = ∑ m ∈ (f i).support,(f i).coeff m • monomial m (1:K) := by
    simp only [← map_smul,smul_eq_mul,mul_one]
    exact (f i).as_sum
  conv_rhs =>
    arg 2; ext i; rw [e i]
  have h (i:ι) : rename (Prod.mk i) (f i) =
      ∑ m ∈ (f i).support,rename (Prod.mk i) (monomial m ((f i).coeff m)) := by
    conv_lhs => rw [(f i).as_sum,map_sum]
  simp only [h,map_sum,map_smul,smul_eq_mul,Finset.prod_univ_sum,prod_rename_monomial,
    gather_monomial,curry_joinAddEquiv,Finset.prod_mul_distrib]
lemma gather_columns (L:ι → WP Unit s K →ₗ[K] K) (f:ι → WP Unit s K) :
    gather L (∏ i,rename (fun a:Unit × Fin s => (i,a.2)) (f i)) =
      ∏ i,L i (f i) := by
  have h := gather_prod L (fun i => rename Prod.snd (f i))
  have e:(Prod.mk () ∘ (Prod.snd:Unit × Fin s → Fin s)) = id := by ext x; rfl
  simpa only [rename_rename,e,rename_id,AlgHom.id_apply,Function.comp_def] using h
section
variable {p:ℕ} [Fact p.Prime]
def single (m:Fin s →₀ ℕ) : WP Unit s K :=
  rename (Prod.mk ()) (monomial m 1)
lemma undo_factor (L:ι → WP Unit s K →ₗ[K] K) (z:ι → W p s K)
    (m:ι × Fin s →₀ ℕ) :
    gather L (Witt.shift (-z) (monomial m 1)) =
      ∏ i,L i (Witt.shift (fun _:Unit => -z i) (single (m.curry i))) := by
  have hw (i:ι) : W.map (rename (fun a:Unit × Fin s => (i,a.2)))
      (wx (p:=p) (R:=K) ()) = wx i :=
    W.ext fun k => by simp only [W.slot_map,slot_wx,rename_X]
  rw [← gather_columns]
  congr 1
  have e := prod_rename_monomial m.curry (fun _ => (1:K))
  rw [joinAddEquiv_curry,Finset.prod_const_one] at e
  conv_lhs => rw [← e,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [single,monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_mul,map_one,map_prod,map_pow,rename_X,algHom_shift,waeval_X,hw,MvPolynomial.algebraMap_eq]
  simp only [shift_X,Pi.neg_apply]
variable {n:ℕ}
def partWeight (p:ℕ) (i:Fin n) : Fin n × Fin s → ℝ :=
  scaledWt p (fun j => if j = i then 1 else 0)
def mass (p:ℕ) (m:Fin s →₀ ℕ) := Finsupp.weight (fun j => (p:ℝ)^j.val) m
end
section
variable {p:ℕ}
variable {n:ℕ}
lemma part_mass (m:Fin n × Fin s →₀ ℕ) (i:Fin n) :
    Finsupp.weight (partWeight p i) m = mass p (m.curry i) := by
  rw [weight_eq_sum_curry,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [partWeight,scaledWt,wt,mass]
  · intro j _ h
    simp [partWeight,scaledWt,h,Finsupp.weight_apply]
lemma over_budget {a D r:ℝ} (ha:0 ≤ a) (S:Finset (Fin n))
    (budget:n*a+S.card*D ≤ r) (m:Fin n × Fin s →₀ ℕ)
    (big:r < Finsupp.weight (wt p) m) (each : ∀ i,mass p (m.curry i) ≤ D) :
    ∃ i ∉ S,a < mass p (m.curry i) := by
  by_contra! small
  apply big.not_ge
  rw [weight_eq_sum_curry]
  refine le_trans ?_ budget
  calc
    ∑ i,mass p (m.curry i) ≤ ∑ i,(a+if i ∈ S then D else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (each i).trans (le_add_of_nonneg_left ha)
      · rw [add_zero]; exact small i ‹_›
    _ = _ := by simp [Finset.sum_add_distrib]
end
section
variable {p:ℕ} [Fact p.Prime]
variable {n:ℕ}
lemma gather_zero (z:Fin n → W p s K) (L:Fin n → WP Unit s K →ₗ[K] K)
    {a D r:ℝ} (ha:0 ≤ a) (S:Finset (Fin n)) (budget:n*a+S.card*D ≤ r)
    (kill : ∀ i ∉ S, ∀ u:WP Unit s K,Deg (wt p) D u →
      Jet (fun _ => z i) a u 0 → L i u = 0)
    (f:WP (Fin n) s K) (deg : ∀ i,Deg (partWeight p i) D f)
    (jet:Jet z r f 0) : gather L f = 0 := by
  let g := Witt.shift z f
  have he:f = ∑ m ∈ g.support,g.coeff m • Witt.shift (-z) (monomial m 1) := by
    have h:g = ∑ m ∈ g.support,g.coeff m • monomial m (1:K) := by
      simp only [← map_smul,smul_eq_mul,mul_one]
      exact g.as_sum
    calc
      f = Witt.shift (-z) g := (shift_neg_shift z f).symm
      _ = _ := by conv_lhs => rw [h,map_sum]; simp only [map_smul]
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have each (i) : mass p (m.curry i) ≤ D := by
    rw [← part_mass]
    exact ((deg i).shift_scaled (fun j => by by_cases h:j = i <;> simp [h]) z) m hm
  rw [Jet,sub_zero] at jet
  obtain ⟨i,hi,large⟩ := over_budget ha S budget m (jet m hm) each
  rw [map_smul,undo_factor]
  suffices L i (Witt.shift (fun _:Unit => -z i) (single (m.curry i))) = 0 by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) this,smul_zero]
  apply kill i hi
  · apply Deg.shift
    rw [single,rename_monomial]
    apply Deg.monomial
    rw [weight_mapDomain]
    exact each i
  · rw [Jet,sub_zero]
    change High _ _ (Witt.shift (fun _:Unit => z i)
      (Witt.shift (-(fun _:Unit => z i)) _))
    rw [shift_shift_neg,single,rename_monomial]
    apply High.monomial
    rw [weight_mapDomain]
    exact large
lemma gather_sum {V:Type} [Fintype V] (P:ι → V → K)
    (L:ι → V → WP Unit s K →ₗ[K] K) :
    ∑ v:ι → V,(∏ i,P i (v i)) • gather (fun i => L i (v i)) =
      gather (fun i => ∑ v,P i v • L i v) := by
  apply (basisMonomials _ K).ext
  intro m
  simp only [coe_basisMonomials,LinearMap.sum_apply,LinearMap.smul_apply,
    gather_monomial,one_mul,smul_eq_mul,Fintype.prod_sum,Finset.prod_mul_distrib]
lemma gather_one (L:ι → WP Unit s K →ₗ[K] K) :
    gather L 1 = ∏ i,L i 1 := by
  simpa using gather_columns L (fun _ => 1)
variable [NeZero s] {d:ℕ}
abbrev SmallCore (p s d:ℕ) := Core p s d (coreRadius s d)
def packet (g:Fin n → Word s) (b:Fin n → SmallCore p s d)
    (P:Fin n → Room p s d → ZMod p) :=
  gather fun i => ∑ v,P i v • scalar (g i) (b i) v
lemma packet_zero (x:Fin n → ℤ) (h:Fin n → Word s)
    (centrality : ∀ i,IsCentral (x i) (h i)) :
    ∀ {p d:ℕ} [Fact p.Prime] {a D r:ℝ},0 ≤ a → (s:ℝ)*D ≤ d/2 →
      ∀ (g:Fin n → Word s) (b:Fin n → SmallCore p s d)
        (P:Fin n → Room p s d → ZMod p) (S:Finset (Fin n)),
      n*a+S.card*D ≤ r →
      (∀ i ∉ S,P i ∈ space p d a (g i ++ h i)) →
      ∀ f:WP (Fin n) s (ZMod p),(∀ i,Deg (partWeight p i) D f) →
      Jet (fun i => (x i:W p s (ZMod p))) r f 0 → packet g b P f = 0 := by
  intro p d _ a D r ha hd g b P S budget good f deg jet
  refine gather_zero _ _ ha S budget ?_ f deg jet
  intro i hi u hu hj
  have z := scalar_jet (x i) (h i) (centrality i) le_rfl hd (g i) (b i)
    (P i) (good i hi) u 0 hu Deg.zero hj
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,dotProduct,map_zero,
    mul_zero,Finset.sum_const_zero,mul_comm] using z
end
end
end FermatCatalanBlocks.Column.Joint
namespace FermatCatalanBlocks.Column.Joint
open MvPolynomial OAI.ABC OAI.ABC.Witt
open scoped Classical
lemma scale_bounds {s n q t e p m:ℕ} (hs:10^10 ≤ (s:ℝ))
    (lo:1/(s:ℝ)^3*n*q ≤ (t:ℝ)) (hi:(t:ℝ) ≤ 2*(1/(s:ℝ)^3)*n*q)
    (lim:(m:ℝ) ≤ 1/(s:ℝ)^10*n) {a:ℝ}
    (ha:a ≤ 2*coreRadius s (4*s^2*q*p^e)) :
    (s:ℝ)^2*(t*(p:ℝ)^e) ≤ (n:ℝ)*q*(p:ℝ)^e/10000 ∧
    (s:ℝ)*(2*s*q*(p:ℝ)^e) ≤ ((4*s^2*q*p^e:ℕ):ℝ)/2 ∧
    n*a+m*(2*s*q*(p:ℝ)^e) ≤ 1/(s:ℝ)^3*(t*(p:ℝ)^e) := by
  have sp:0 < (s:ℝ) := by linarith
  have u:(s:ℝ)^2*(2*(1/(s:ℝ)^3)) ≤ 1/10000 := by field_simp; linarith
  have v:1/(s:ℝ)^7+1/(s:ℝ)^10*(2*s) ≤ 1/(s:ℝ)^3*(1/(s:ℝ)^3) := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (s:ℝ)^2 by positivity) (show 0 ≤ (s:ℝ)-3 by linarith)]
  have A:a ≤ 1/(s:ℝ)^7*q*(p:ℝ)^e := by
    refine ha.trans_eq ?_
    unfold coreRadius
    push_cast
    field_simp
    ring
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ (s:ℝ)^2*((2*(1/(s:ℝ)^3)*n*q)*(p:ℝ)^e) := by gcongr
      _ = (s:ℝ)^2*(2*(1/(s:ℝ)^3))*(n*q*(p:ℝ)^e) := by ring
      _ ≤ 1/10000*(n*q*(p:ℝ)^e) := by gcongr
      _ = _ := by ring
  · push_cast
    exact le_of_eq (by ring)
  · calc
      _ ≤ n*(1/(s:ℝ)^7*q*(p:ℝ)^e)+1/(s:ℝ)^10*n*(2*s*q*(p:ℝ)^e) := by gcongr
      _ = (1/(s:ℝ)^7+1/(s:ℝ)^10*(2*s))*(n*q*(p:ℝ)^e) := by ring
      _ ≤ (1/(s:ℝ)^3*(1/(s:ℝ)^3))*(n*q*(p:ℝ)^e) := by gcongr
      _ = 1/(s:ℝ)^3*((1/(s:ℝ)^3*n*q)*(p:ℝ)^e) := by ring
      _ ≤ _ := by gcongr
end FermatCatalanBlocks.Column.Joint
namespace OAI.ABC.Polar
open Fintype
structure Moments {I J:Type*} [Fintype I] [Fintype J] (A:I → J → ℤ) : Prop where
  second (v:J → ℝ) :
    ∑ i,(∑ j,(A i j:ℝ)*v j)^2 = card I * ∑ j,v j^2
  fourth (v:J → ℝ) :
    ∑ i,(∑ j,(A i j:ℝ)*v j)^4 ≤ 3*(card I:ℝ)*(∑ j,v j^2)^2
def SignsStatement:Prop :=
  ∀ Q:ℕ,2 ≤ Q → (∃ b:ℕ,Q = 2^b) → ∀ (J:Type) [Fintype J] (n:ℕ),
    card J ≤ Q → Q^2 ∣ n →
    ∃ A:Fin n → J → ℤ,(∀ i j, |A i j| = 1) ∧ Moments A
end OAI.ABC.Polar
namespace OAI.ABC.Polar
open OAI.ABC.Witt Filter
structure Polarization {I J:Type} [Fintype J] [DecidableEq I]
    (A:I → J → ℤ) (p s:ℕ) [Fact p.Prime] (D d:ℝ) where
  T:WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p)
  one:T 1 = 1
  deg (f) (i:I) : Deg (fun x => if x.1 = i then wt p x else 0) d (T f)
  jet {f g z r} : Deg (wt p) D f → Deg (wt p) D g → Jet z r f g →
    Jet (fun i => ∑ j,(A i j:W p s (ZMod p))*z j) r (T f) (T g)
def PolarStatement:Prop :=
  ∀ {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A:I → J → ℤ} {s q:ℕ},
    Moments A → 0 < s → 2 ≤ q →
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((Fintype.card I:ℝ)*q*(p:ℝ)^(s - 1)/10000)
        ((s:ℝ)*q*(p:ℝ)^(s - 1)))
end OAI.ABC.Polar
namespace OAI.ABC.Polar
open Fintype
variable {I J T:Type*} [Fintype I] [Fintype J] [Fintype T] {A:I → J → ℤ}
lemma Moments.reindex (h:Moments A) (e:T ≃ I) : Moments (fun t ↦ A (e t)) where
  second v := by
    rw [card_congr e, ← h.second]
    exact e.sum_comp (fun i ↦ (∑ j,(A i j:ℝ)*v j)^2)
  fourth v := by
    rw [card_congr e]
    exact (e.sum_comp (fun i ↦ (∑ j,(A i j:ℝ)*v j)^4)).le.trans (h.fourth v)
lemma Moments.replicate (h:Moments A) : Moments (fun i:T × I ↦ A i.2) where
  second v := by
    rw [sum_prod_type]
    simp only [h.second,Finset.sum_const,Finset.card_univ,card_prod,nsmul_eq_mul,
      Nat.cast_mul]
    ring
  fourth v := by
    rw [sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,card_prod,nsmul_eq_mul,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (h.fourth v) (Nat.cast_nonneg (card T))).trans_eq ?_
    ring
end OAI.ABC.Polar
namespace OAI.ABC.Polar
namespace Signs
open Fintype
section Criterion
variable {I J:Type*} [Fintype I]
lemma criterion (a:I → J → ℝ) (ha : ∀ i j,a i j^2 = 1)
    (hz : ∀ r j k l,r ≠ j → r ≠ k → r ≠ l →
      ∑ i,a i r*a i j*a i k*a i l = 0)
    (v:J → ℝ) (s:Finset J) :
    ∑ i,(∑ j ∈ s,a i j*v j)^2 = card I * ∑ j ∈ s,v j^2 ∧
    ∑ i,(∑ j ∈ s,a i j*v j)^4 ≤ 3*(card I:ℝ)*(∑ j ∈ s,v j^2)^2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert r s hr ih =>
    let x i := ∑ j ∈ s,a i j*v j
    have nr {j} (hj:j ∈ s) : r ≠ j := fun h ↦ hr (h.symm ▸ hj)
    have step (b:I → ℝ) (hb : ∀ j ∈ s, ∑ i,b i*a i j = 0) :
        ∑ i,b i*x i = 0 := by
      simp only [x,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul,hb j hj,zero_mul]
    have sum_zero : ∑ i,a i r*x i = 0 := by
      refine step _ (fun j hj ↦ ?_)
      rw [← hz r j j j (nr hj) (nr hj) (nr hj)]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [mul_assoc (a i r*_), ← pow_two,ha,mul_one]
    have cube_zero : ∑ i,a i r*x i^3 = 0 := by
      simp only [pow_succ,pow_zero,one_mul, ← mul_assoc]
      refine step _ (fun j hj ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ j)]
      refine step _ (fun k hk ↦ ?_)
      simp_rw [mul_right_comm _ (x _) (a _ k)]
      exact step _ (fun l hl ↦ hz r j k l (nr hj) (nr hk) (nr hl))
    simp only [Finset.sum_insert hr]
    obtain ⟨h2,h4⟩ := ih
    change (∑ i,x i^2) = _ at h2
    change (∑ i,x i^4) ≤ _ at h4
    change (∑ i,(a i r*v r+x i)^2) = _ ∧
      (∑ i,(a i r*v r+x i)^4) ≤ _
    constructor
    · have id (i:I) : (a i r*v r+x i)^2 =
          v r^2+2*v r*(a i r*x i)+x i^2 := by
        linear_combination (v r^2)*ha i r
      simp only [id,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,sum_zero,h2]
      ring
    · have id (i:I) : (a i r*v r+x i)^4 =
          v r^4 +
          4*v r^3*(a i r*x i) +
          6*v r^2*x i^2 +
          4*v r*(a i r*x i^3) +
          x i^4 := by
        linear_combination ((a i r^2+1)*v r^4+4*a i r*v r^3*x i +
          6*v r^2*x i^2)*ha i r
      simp only [id,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,sum_zero,cube_zero,h2]
      have hp:0 ≤ 2*(card I:ℝ)*v r^4 := by positivity
      linear_combination h4+hp
end Criterion
section BCH
variable {F:Type*} [Field F] [CharP F 2]
lemma sidon (a b c d:F) (hb:a ≠ b) (hc:a ≠ c) (hd:a ≠ d)
    (hs:a+b+c+d = 0) :
    a^3+b^3+c^3+d^3 ≠ 0 := by
  have h:a^3+b^3+c^3+d^3 = (a+b)*(a+c)*(a+d) := by
    rw [← CharTwo.add_eq_zero.mp hs]
    clear hb hc hd hs
    grind only
  rw [h]
  exact mul_ne_zero (mul_ne_zero (CharTwo.add_eq_zero.not.mpr hb)
    (CharTwo.add_eq_zero.not.mpr hc)) (CharTwo.add_eq_zero.not.mpr hd)
lemma exists_char [Finite F] : ∃ χ:AddChar F ℤ,χ.IsPrimitive := by
  let:Algebra (ZMod 2) F := ZMod.algebra _ _
  let ψ := AddChar.zmodChar 2 (show (-1:ℤ)^2 = 1 by norm_num)
  let f := Algebra.trace (ZMod 2) F
  refine ⟨ψ.compAddMonoidHom f.toAddMonoidHom,
    AddChar.IsPrimitive.of_ne_one (AddChar.ne_one_iff.mpr ?_)⟩
  obtain ⟨x,hx⟩ := Algebra.trace_surjective (ZMod 2) F 1
  refine ⟨x, ?_⟩
  change ψ ((Algebra.trace (ZMod 2) F) x) ≠ 1
  rw [hx]
  rw [AddChar.zmodChar_apply]
  decide
lemma bch [Fintype F] {J:Type*} [Fintype J] (x:J ↪ F) :
    ∃ A:F × F → J → ℤ,(∀ i j, |A i j| = 1) ∧ Moments A := by
  classical
  obtain ⟨χ,hχ⟩ := exists_char (F := F)
  let A (i:F × F) (j:J) := χ (i.1*x j+i.2*x j^3)
  have hsq (i:F × F) (j:J) : A i j^2 = 1 := by
    rw [pow_two]
    unfold A
    rw [← AddChar.map_add_eq_mul,CharTwo.add_self_eq_zero,AddChar.map_zero_eq_one]
  refine ⟨A,fun i j ↦ ?_, ?_⟩
  · rcases sq_eq_one_iff.mp (hsq i j) with h | h <;> simp [h]
  have hcrit := criterion (fun i j ↦ (A i j:ℝ))
    (fun i j ↦ by exact_mod_cast hsq i j)
  suffices hz : ∀ r j k l,r ≠ j → r ≠ k → r ≠ l →
      ∑ i,(A i r:ℝ)*A i j*A i k*A i l = 0 from
    ⟨fun v ↦ (hcrit hz v Finset.univ).1,fun v ↦ (hcrit hz v Finset.univ).2⟩
  intro r j k l hj hk hl
  norm_cast
  let a := x r+x j+x k+x l
  let b := x r^3+x j^3+x k^3+x l^3
  have hprod (i:F × F) : A i r*A i j*A i k*A i l = χ (i.1*a)*χ (i.2*b) := by
    simp only [A, ← AddChar.map_add_eq_mul]
    congr 1
    dsimp [a,b]
    ring
  simp_rw [hprod]
  rw [sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [AddChar.sum_mulShift a hχ,AddChar.sum_mulShift b hχ]
  by_cases ha:a = 0
  · have hb:b ≠ 0 := sidon _ _ _ _ (x.injective.ne hj)
      (x.injective.ne hk) (x.injective.ne hl) ha
    simp [hb]
  · simp [ha]
end BCH
end Signs
open Fintype
lemma signs:SignsStatement := by
  rintro Q hQ ⟨b,rfl⟩ J _ n hJ ⟨t,ht⟩
  let F := GaloisField 2 b
  let:Fintype F := Fintype.ofFinite _
  have hF:card F = 2^b := card_eq_nat_card.trans
    (GaloisField.card 2 b (by rintro rfl; simp at hQ))
  obtain ⟨x⟩ : Nonempty (J ↪ F) :=
    Function.Embedding.nonempty_of_card_le (hJ.trans_eq hF.symm)
  obtain ⟨A,ha,hm⟩ := Signs.bch x
  let e:Fin n ≃ Fin t × F × F := Fintype.equivOfCardEq (by
    simp only [card_prod,Fintype.card_fin,ht,hF]
    ring)
  exact ⟨fun i ↦ A (e i).2,fun _ _ ↦ ha _ _,hm.replicate.reindex e⟩
end OAI.ABC.Polar
namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial
variable {I J:Type*} [Fintype J] {K:Type*} [CommRing K] {p s:ℕ} [Fact p.Prime]
def encode (A:I → J → ℤ) : (J → K) →+ (I → K) where
  toFun x i := ∑ j,(A i j:K)*x j
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp [mul_add,Finset.sum_add_distrib]
variable (A:I → J → ℤ)
lemma encode_apply (x:J → K) (i:I) : encode A x i = ∑ j,(A i j:K)*x j := rfl
lemma map_encode {L:Type*} [CommRing L] (g:K →+* L) (x:J → K) (i:I) :
    g (encode A x i) = encode A (fun j => g (x j)) i := by simp [encode_apply]
variable (p) in
def pull:WP I s K →ₐ[K] WP J s K :=
  waeval (encode A (wx (p := p)))
lemma waeval_pull {L:Type*} [CommRing L] [Algebra K L]
    (x:J → W p s L) (f:WP I s K) :
    waeval x (pull p A f) = waeval (encode A x) f := by
  rw [pull,algHom_waeval]
  exact waeval_congr (fun _ => by simp [map_encode]) f
variable (p)
lemma constantCoeff_pull (f:WP I s K) : constantCoeff (pull p A f) = constantCoeff f := by
  simpa using waeval_pull A (0:J → W p s K) f
lemma invDeriv_pull (m:J × Fin s →₀ ℕ) (f:WP I s K) :
    invDeriv p m (pull p A f) =
      pull p A (∑ n ∈ invSupport p f,monomial n ((pull p A (invDeriv p n f)).coeff m)) := by
  let x:J → W p s (WP J s (WP J s K)) := wx
  let y:J → W p s (WP J s (WP J s K)) := fun i => W.map C (wx i)
  have ex (g:WP J s K) : waeval x g = map C g := by
    rw [waeval, ← aeval_map_algebraMap (WP J s K)]
    exact waeval_wx (p := p) _
  have ey (g:WP J s K) : waeval y g = C g :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom K _ _) g).symm
  have e0:invDeriv p m (pull p A f) = (waeval (y+x) (pull p A f)).coeff m := by
    rw [← waeval_wx (p := p) (invDeriv p m _),waeval_invDeriv]
    rfl
  rw [e0,add_comm y x,waeval_pull,map_add,waeval_add,coeff_sum_apply,map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← waeval_pull, ← waeval_pull,ex,ey,mul_comm,coeff_C_mul_apply,coeff_map_apply]
  rw [mul_comm,C_mul', ← map_smul,smul_monomial,smul_eq_mul,mul_one]
lemma homog_encode (i:I) :
    WHomog (wt p) 1 (encode A (wx (p := p) (s := s) (R := K)) i) := by
  rw [encode_apply]
  refine WHomog.sum fun j _ => ?_
  simpa using WHomog.mul
    (WHomog.map_C (x := (A i j:W p s K))) (WHomog.wx (i := j))
variable {p}
lemma pull_homog {d:ℝ} {f:WP I s K}
    (hf:Homog (wt p) d f) : Homog (wt p) d (pull p A f) :=
  hf.waeval_wt (homog_encode p A)
lemma pull_deg {d:ℝ} {f:WP I s K}
    (hf:Deg (wt p) d f) : Deg (wt p) d (pull p A f) :=
  hf.waeval_wt (fun i => (homog_encode p A i).deg)
end OAI.ABC.Polar
namespace OAI.ABC.Polar
open MvPolynomial
variable {K V σ:Type*} [Field K] [AddCommGroup V] [Module K V]
def PerfectOn (b:V →ₗ[K] V →ₗ[K] K) (S:Submodule K V) : Prop :=
  (b.compl₁₂ S.subtype S.subtype).IsPerfPair
namespace PerfectOn
variable {b:V →ₗ[K] V →ₗ[K] K} {S:Submodule K V}
lemma flip (h:PerfectOn b S) : PerfectOn b.flip S :=
  LinearMap.IsPerfPair.flip h
lemma of_right [FiniteDimensional K S]
    (h : ∀ x ∈ S,(∀ y ∈ S,b y x = 0) → x = 0) : PerfectOn b S := by
  let f := (b.compl₁₂ S.subtype S.subtype).flip
  suffices f.IsPerfPair from this.flip
  have hi:Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => Subtype.ext ?_
    exact h x x.property fun y hy => LinearMap.congr_fun hx ⟨y,hy⟩
  exact LinearMap.IsPerfPair.of_bijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hi⟩
lemma ext_right (h:PerfectOn b S) {x x':V} (hx:x ∈ S) (hx':x' ∈ S)
    (e : ∀ y ∈ S,b y x = b y x') : x = x' := by
  let f := b.compl₁₂ S.subtype S.subtype
  let:f.IsPerfPair := h
  have he:(⟨x,hx⟩ : S) = ⟨x',hx'⟩ :=
    (LinearMap.IsPerfPair.bijective_right f).injective (LinearMap.ext fun y => e y y.property)
  exact congrArg Subtype.val he
def response (h:PerfectOn b S) : Module.Dual K V →ₗ[K] V :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI:f.IsPerfPair := h
  S.subtype.comp (f.flip.toPerfPair.symm.toLinearMap.comp S.dualRestrict)
lemma mem_response (h:PerfectOn b S) (l:Module.Dual K V) :
    h.response l ∈ S := (show ∀ x:S,(x:V) ∈ S from Subtype.property) _
lemma apply_response (h:PerfectOn b S) (l:Module.Dual K V) {y:V} (hy:y ∈ S) :
    b y (h.response l) = l y :=
  let f := b.compl₁₂ S.subtype S.subtype
  letI:f.IsPerfPair := h
  f.apply_toPerfPair_flip (S.dualRestrict l) ⟨y,hy⟩
end PerfectOn
lemma detect_monomial (f:MvPolynomial σ K →ₗ[K] V) {x:MvPolynomial σ K} (h:f x ≠ 0) :
    ∃ m ∈ x.support,f (monomial m 1) ≠ 0 := by
  contrapose! h
  rw [x.as_sum,map_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  simpa only [← map_smul,smul_zero,smul_monomial,smul_eq_mul,mul_one] using
    congrArg ((x.coeff m) • ·) (h m hm)
variable {b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
variable {M:Type*} [AddCommMonoid M]
def GradedPair (b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K)
    (w:σ → M) : Prop :=
  ∀ ⦃m n:σ →₀ ℕ⦄,b (monomial m 1) (monomial n 1) ≠ 0 →
    Finsupp.weight w m = Finsupp.weight w n
namespace GradedPair
variable {w:σ → M}
lemma flip (h:GradedPair b w) : GradedPair b.flip w := fun _ _ h' => (h h').symm
lemma detect_overlap (h:GradedPair b w) {x y:MvPolynomial σ K} (hxy:b x y ≠ 0) :
    ∃ m ∈ x.support, ∃ n ∈ y.support,Finsupp.weight w m = Finsupp.weight w n := by
  obtain ⟨m,hm,h'⟩ := detect_monomial (b.flip y) hxy
  obtain ⟨n,hn,h''⟩ := detect_monomial (b (monomial m 1)) h'
  exact ⟨m,hm,n,hn,h h''⟩
lemma detect_support (h:GradedPair b w) {S:Set (σ →₀ ℕ)}
    (hp:PerfectOn b (restrictSupport K S))
    {x:MvPolynomial σ K} (hx:x ∈ restrictSupport K S) {m:σ →₀ ℕ}
    (hm:m ∈ x.support) :
    ∃ n ∈ S,Finsupp.weight w n = Finsupp.weight w m ∧ b (monomial n 1) x ≠ 0 := by
  classical
  let x' := weightedHomogeneousComponent w (Finsupp.weight w m) x
  have hx':x' ∈ restrictSupport K S := by
    rw [mem_restrictSupport_iff,support_weightedHomogeneousComponent]
    exact Set.Subset.trans (Finset.coe_subset.mpr (Finset.filter_subset ..)) hx
  have hex : ∃ y ∈ restrictSupport K S,b y x' ≠ 0 := by
    by_contra! hc
    have e:x' = 0 := hp.ext_right hx' (Submodule.zero_mem _) fun y hy =>
      (hc y hy).trans (map_zero _).symm
    exact mem_support_iff.mp hm (by
      simpa [x',coeff_weightedHomogeneousComponent] using
        congrArg (MvPolynomial.coeff m) e)
  obtain ⟨y,hy,h'⟩ := hex
  obtain ⟨n,hn,hn'⟩ := detect_monomial (b.flip x') h'
  change b (monomial n 1) x' ≠ 0 at hn'
  obtain ⟨a,ha,hna⟩ := detect_monomial _ hn'
  rw [support_weightedHomogeneousComponent] at ha
  have e := (h hna).trans (Finset.mem_filter.mp ha).2
  refine ⟨n,hy hn,e,fun hc => ?_⟩
  obtain ⟨a',ha',hna'⟩ := detect_monomial (b (monomial n 1)) (x := x' - x)
    (by rw [map_sub,hc,sub_zero]; exact hn')
  exact mem_support_iff.mp ha' (by simp [x',coeff_weightedHomogeneousComponent, ← h hna',e])
end GradedPair
end OAI.ABC.Polar
namespace OAI.ABC.Homogeneous
open MvPolynomial
variable {R S M σ τ:Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M]
variable {w:σ → M} {v:τ → M} {m:M} {f:MvPolynomial σ R}
lemma induction_on_C_add_X
    {motive:(m:M) → (p:MvPolynomial σ R) → IsWeightedHomogeneous w p m → Prop}
    (hf:IsWeightedHomogeneous w f m)
    (zero : ∀ n,motive n 0 (isWeightedHomogeneous_zero R w n))
    (C : ∀ a:R,motive 0 (C a) (isWeightedHomogeneous_C w a))
    (add : ∀ n p q hp hq,motive n p hp → motive n q hq → motive n (p+q) (hp.add hq))
    (mul_X : ∀ n p i hp,motive n p hp →
      motive (n+w i) (p*X i) (hp.mul (isWeightedHomogeneous_X R w i))) :
    motive m f hf := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact zero _
  | add p q hp hq ihp ihq => exact add _ _ _ _ _ ihp ihq
  | monomial d r hr =>
    have hm := isWeightedHomogeneous_monomial w d r hr
    obtain ⟨n,hn,ih⟩ : ∃ n hn,motive n (monomial d r) hn := by
      refine induction_on_monomial (motive := fun p => ∃ n hn,motive n p hn) ?_ ?_ d r
      · exact fun a => ⟨_,_,C a⟩
      · rintro p i ⟨n,hp,H⟩
        exact ⟨_,_,mul_X n p i hp H⟩
    change motive _ _ hm
    generalize monomial d r = p at *
    by_cases hp:p = 0
    · subst p; exact zero _
    obtain rfl := IsWeightedHomogeneous.inj_right hp hm hn
    exact ih
lemma smul (hf:IsWeightedHomogeneous w f m) (r:R) :
    IsWeightedHomogeneous w (r • f) m :=
  (weightedHomogeneousSubmodule R w m).smul_mem _ hf
lemma aeval [Algebra R S] (hf:IsWeightedHomogeneous w f m)
    {g:σ → MvPolynomial τ S}
    (hg : ∀ i,IsWeightedHomogeneous v (g i) (w i)) :
    IsWeightedHomogeneous v (aeval g f) m := by
  induction hf using induction_on_C_add_X with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | C => rw [aeval_C,MvPolynomial.algebraMap_apply]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X _ _ i _ hp => rw [map_mul,aeval_X]; exact hp.mul (hg i)
lemma rename (hf:IsWeightedHomogeneous w f m) {g:σ → τ}
    (hg : ∀ i,v (g i) = w i) :
    IsWeightedHomogeneous v (rename g f) m := by
  rw [rename_eq_aeval]
  exact Homogeneous.aeval hf (g := fun i => X (g i)) (fun i =>
    (hg i) ▸ isWeightedHomogeneous_X R v (g i))
lemma reweight {N:Type*} [AddCommMonoid N] (hf:IsWeightedHomogeneous w f m)
    (φ:M →+ N) {w':σ → N} (hw : ∀ i,w' i = φ (w i)) :
    IsWeightedHomogeneous w' f (φ m) := by
  induction hf using induction_on_C_add_X with
  | zero => exact isWeightedHomogeneous_zero ..
  | C => rw [map_zero]; exact isWeightedHomogeneous_C ..
  | add _ _ _ _ _ hp hq => exact hp.add hq
  | mul_X _ _ i _ hp =>
    rw [map_add, ← hw i]
    exact hp.mul (isWeightedHomogeneous_X ..)
lemma sub {T:Type*} [CommRing T] {p q:MvPolynomial σ T}
    (hp:IsWeightedHomogeneous w p m) (hq:IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (p - q) m :=
  (weightedHomogeneousSubmodule T w m).sub_mem hp hq
end OAI.ABC.Homogeneous
namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial
abbrev Action (σ K:Type*) [Field K] :=
  MvPolynomial σ K →ₐ[K] Module.End K (MvPolynomial σ K)
namespace Action
variable {σ K:Type*} [Field K]
open scoped IsMulCommutative in
lemma exists_of_commute (op:σ → Module.End K (MvPolynomial σ K))
    (h : ∀ i j,Commute (op i) (op j)) : ∃ a:Action σ K, ∀ i,a (X i) = op i := by
  let S := Algebra.adjoin K (Set.range op)
  have:IsMulCommutative S := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact h i j)
  let f:σ → S := fun i => ⟨op i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  refine ⟨S.val.comp (aeval f),fun i => ?_⟩
  rw [AlgHom.comp_apply,aeval_X]
  rfl
variable (a:Action σ K)
lemma C_apply (r:K) (x:MvPolynomial σ K) : a (C r) x = r • x := by
  rw [← algebraMap_eq,a.commutes]; rfl
def pair:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K :=
  a.toLinearMap.compr₂ (lcoeff K 0)
lemma pair_apply (u x:MvPolynomial σ K) : a.pair u x = constantCoeff (a u x) := by rfl
lemma pair_mul (u v x:MvPolynomial σ K) : a.pair (u*v) x = a.pair u (a v x) := by
  rw [pair_apply,map_mul]; rfl
lemma pair_one (x:MvPolynomial σ K) : a.pair 1 x = constantCoeff x := by
  rw [pair_apply,map_one]; rfl
def Lowers (w:σ → ℝ) : Prop :=
  ∀ (i:σ) {g:MvPolynomial σ K} {d:ℝ},Homog w d g → Homog w (d - w i) (a (X i) g)
namespace Lowers
variable {a} {w:σ → ℝ}
lemma homog (ha:a.Lowers w) {u g:MvPolynomial σ K} {e d:ℝ}
    (hu:Homog w e u) (hg:Homog w d g) : Homog w (d - e) (a u g) := by
  have hu':IsWeightedHomogeneous w u e := fun _ h => hu _ (mem_support_iff.mpr h)
  clear hu
  induction hu' using Homogeneous.induction_on_C_add_X generalizing g d with
  | zero => simp
  | C => rw [C_apply,sub_zero]; exact hg.smul _
  | add _ _ _ _ _ hp hq =>
    rw [map_add,LinearMap.add_apply]
    exact (hp hg).add (hq hg)
  | mul_X _ _ i _ ih =>
    rw [mul_comm,map_mul, ← sub_sub]
    exact ha i (ih hg)
lemma graded (ha:a.Lowers w) : GradedPair a.pair w := by
  intro m n h
  apply (sub_eq_zero.mp ?_).symm
  by_contra hn
  exact h (by
    rw [pair_apply]
    exact (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).constantCoeff_eq_zero (Ne.symm hn))
lemma deg (ha:a.Lowers w) {u g:MvPolynomial σ K} {e d:ℝ}
    (hu:Low w e u) (hg:Deg w d g) : Deg w (d - e) (a u g) := by
  rw [u.as_sum,map_sum,LinearMap.sum_apply]
  refine Deg.sum fun m hm => ?_
  rw [g.as_sum,map_sum]
  exact Deg.sum fun n hn =>
    (ha.homog (Homog.monomial rfl) (Homog.monomial rfl)).deg.mono
      (sub_le_sub (hg n hn) (hu m hm))
end Lowers
end Action
lemma weight_induction {P:ℝ → Prop} (d:ℝ)
    (neg : ∀ e,e < 0 → P e)
    (step : ∀ e,0 ≤ e → (∀ t,t ≤ e - 1 → P t) → P e) : P d := by
  obtain ⟨n,hn⟩ := exists_nat_gt d
  induction n generalizing d with
  | zero => exact neg d (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge d 0 with h | h
    · exact neg d h
    rw [Nat.cast_succ, ← sub_lt_iff_lt_add] at hn
    exact step d h fun t ht => ih t (ht.trans_lt hn)
variable {σ K:Type*} [Field K]
abbrev through (K:Type*) [Field K] (w:σ → ℝ) (d:ℝ) :=
  restrictSupport K {m | Finsupp.weight w m ≤ d}
lemma Action.Lowers.perfect [Finite σ] {a:Action σ K} {w:σ → ℝ}
    (ha:a.Lowers w) (hw : ∀ i,1 ≤ w i) {d:ℝ}
    (kernel : ∀ g,Deg w d g → constantCoeff g = 0 → (∀ i,a (X i) g = 0) → g = 0) :
    PerfectOn a.pair (through K w d) := by
  have hw' (i:σ) := lt_of_lt_of_le zero_lt_one (hw i)
  have:Finite ↥({m | Finsupp.weight w m ≤ d} : Set _) := finite_weight_le hw' d
  have:FiniteDimensional K (through K w d) := Module.Finite.of_basis (basisRestrictSupport ..)
  suffices ∀ e ≤ d, ∀ g,Deg w e g → (∀ u,Deg w e u → a.pair u g = 0) → g = 0 from
    PerfectOn.of_right (this d le_rfl)
  intro e
  induction e using weight_induction with
  | neg e he =>
    exact fun _ _ hg _ => ((Low.any fun i => (hw' i).le).high he).eq_zero hg
  | step e he ih =>
    intro hed g hg h
    apply kernel _ (hg.mono hed)
    · rw [← a.pair_one]
      exact h _ (Deg.one he)
    intro i
    refine ih (e - w i) (sub_le_sub_left (hw i) _)
      ((sub_le_self _ (hw' i).le).trans hed) _ (ha.deg (Low.X le_rfl) hg) ?_
    intro u hu
    rw [← a.pair_mul]
    exact h _ (by simpa using hu.mul (Deg.X (le_refl (w i))))
lemma intertwine {V W:Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (a:MvPolynomial σ K →ₐ[K] Module.End K V) (b:MvPolynomial σ K →ₐ[K] Module.End K W)
    (f:V →ₗ[K] W) (hf : ∀ i v,f (a (X i) v) = b (X i) (f v)) (u) (v) :
    f (a u v) = b u (f v) := by
  induction u using MvPolynomial.induction_on generalizing v with
  | C r =>
    rw [← algebraMap_eq,a.commutes,b.commutes]
    exact map_smul f r v
  | add _ _ hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | mul_X _ i ih =>
    rw [map_mul,map_mul,Module.End.mul_apply,ih,hf]
    rfl
lemma Action.commutes_with (a:Action σ K) (f:Module.End K (MvPolynomial σ K))
    (h : ∀ i x,f (a (X i) x) = a (X i) (f x)) (u x:MvPolynomial σ K) :
    f (a u x) = a u (f x) :=
  intertwine a a f h u x
lemma GradedPair.apply_response_all {w:σ → ℝ} {d:ℝ}
    {b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    (h:GradedPair b w)
    (hp:PerfectOn b (through K w d)) (l:Module.Dual K (MvPolynomial σ K))
    (hvanish : ∀ m,d < Finsupp.weight w m → l (monomial m 1) = 0)
    (y:MvPolynomial σ K) : b y (hp.response l) = l y := by
  by_contra hc
  obtain ⟨m,_,hm⟩ := detect_monomial (b.flip (hp.response l) - l) (x := y) (sub_ne_zero.mpr hc)
  have hm':b (monomial m 1) (hp.response l) ≠ l (monomial m 1) := sub_ne_zero.mp hm
  rcases le_or_gt (Finsupp.weight w m) d with e | e
  · exact hm' (hp.apply_response _ (Deg.monomial e))
  rw [hvanish m e] at hm'
  obtain ⟨n,hn,h'⟩ := detect_monomial _ hm'
  rw [h h'] at e
  exact e.not_ge (hp.mem_response l hn)
lemma PerfectOn.ext_monomial {b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w:σ → ℝ} {d:ℝ} (hp:PerfectOn b (through K w d))
    {g f:MvPolynomial σ K} (hg:Deg w d g) (hf:Deg w d f)
    (h : ∀ m,Finsupp.weight w m ≤ d → b (monomial m 1) g = b (monomial m 1) f) :
    g = f := by
  refine hp.ext_right hg hf fun y hy => ?_
  by_contra hc
  obtain ⟨m,hm,e⟩ := detect_monomial (b.flip g - b.flip f) (x := y) (sub_ne_zero.mpr hc)
  exact sub_ne_zero.mp e (h m (hy hm))
lemma GradedPair.zero_of_deg_lt {b:MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] K}
    {w:σ → ℝ} {d e:ℝ} (hb:GradedPair b w)
    {u f:MvPolynomial σ K} (hu:Homog w e u) (hf:Deg w d f) (h:d < e) : b u f = 0 := by
  by_contra hc
  obtain ⟨m,hm,n,hn,e'⟩ := hb.detect_overlap hc
  exact h.not_ge (((hu m hm).symm.trans e').le.trans (hf n hn))
lemma Action.Lowers.deg' {a:Action σ K} {w:σ → ℝ} (ha:a.Lowers w) (hw : ∀ i,0 ≤ w i)
    (u) {d:ℝ} {g} (hg:Deg w d g) : Deg w d (a u g) := by
  simpa using ha.deg (u := u) (Low.any hw) hg
end OAI.ABC.Polar
namespace OAI.RingTheory
open Polynomial
variable {p:ℕ} {R S:Type*} [CommRing R] [CommRing S] {f g:R[X]} {h:S[X]}
def IsAdditivePolynomial (p:ℕ) (f:R[X]) : Prop :=
  ∀ i,f.coeff i ≠ 0 → ∃ n:ℕ,i = p^n
section
variable [Fact p.Prime]
variable [CharP R p] [IsDomain R] [Infinite R]
lemma IsAdditivePolynomial.of_eval_add
    (h : ∀ x y:R,f.eval (x+y) = f.eval x+f.eval y) :
    IsAdditivePolynomial p f := by
  have ht (x:R) : taylor x f = f+C (f.eval x) := by
    apply Polynomial.funext
    intro y
    rw [taylor_apply,eval_comp,Polynomial.eval_add,eval_X,eval_C,
      Polynomial.eval_add,eval_C,h]
  have hd (i:ℕ) (hi:i ≠ 0) : hasseDeriv i f = C (f.coeff i) := by
    apply Polynomial.funext
    intro x
    rw [← taylor_coeff,ht,eval_C,coeff_add,coeff_C,if_neg hi,add_zero]
  intro n hn
  have hpos:n ≠ 0 := by
    rintro rfl
    exact hn ((coeff_zero_eq_eval_zero _).trans (by simpa using (h 0 0).symm))
  refine ⟨_,Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat
    (Nat.pos_of_ne_zero hpos) ?_⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hcoeff := hasseDeriv_coeff i f (n - i)
  rw [hd i (by omega),coeff_C,if_neg (by omega),
      Nat.sub_add_cancel (by omega)] at hcoeff
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R p _).mp
    ((mul_eq_zero.mp hcoeff.symm).resolve_right hn))
end
end OAI.RingTheory
namespace OAI.ABC.Polar
open MvPolynomial OAI.RingTheory
variable {K σ:Type*} [Field K] [Infinite K] [Finite σ]
lemma single_of_eval_add (p:ℕ) [Fact p.Prime] [CharP K p]
    {base:Set σ} {f:MvPolynomial σ K}
    (h : ∀ x y z:σ → K,(∀ i ∈ base,z i = x i+y i) → eval z f = eval x f+eval y f)
    {m:σ →₀ ℕ} (hm:m ∈ f.support) :
    ∃ i ∈ base, ∃ e:ℕ,m = Finsupp.single i (p^e) := by
  classical
  let := Fintype.ofFinite σ
  let F:(σ → K) →+ K := .mk' (fun x => eval x f) fun x y => h _ _ _ (fun _ _ => rfl)
  let g (i:σ) : Polynomial K := aeval (Pi.single i Polynomial.X) f
  have axis i t:Polynomial.aeval t (g i) = F (Pi.single i t) := by
    unfold g; rw [← AlgHom.comp_apply,comp_aeval,aeval_eq_eval]
    refine congrArg (fun x => eval x f) (_root_.funext fun j => ?_)
    by_cases hj:j = i <;> simp [hj]
  have add (i) : IsAdditivePolynomial p (g i) := by
    refine .of_eval_add fun x y => ?_
    change Polynomial.aeval (x+y) (g i) = Polynomial.aeval x (g i)+Polynomial.aeval y (g i)
    rw [axis,axis,axis,Pi.single_add,map_add]
  have repr:f = ∑ i ∈ base.toFinset,Polynomial.aeval (X i) (g i) := by
    apply MvPolynomial.funext
    intro x
    simp_rw [map_sum, ← aeval_eq_eval x, ← Polynomial.aeval_algHom_apply,aeval_X,axis]
    rw [← map_sum, ← add_zero (F _), ← map_zero F]
    exact h _ _ _ fun i hi => by simp [Pi.single_apply,hi]
  rw [repr,mem_support_iff,coeff_sum] at hm
  obtain ⟨i,hi,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Polynomial.aeval_eq_sum_range,coeff_sum] at hm
  obtain ⟨n,_,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul,smul_eq_mul,coeff_X_pow] at hm
  obtain ⟨e,rfl⟩ := add i n (left_ne_zero_of_mul hm)
  exact ⟨i,Set.mem_toFinset.mp hi,e,by symm; simpa using right_ne_zero_of_mul hm⟩
end OAI.ABC.Polar
namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K]
variable (p) in
def tests (i:I × Fin s) : I × Fin s →₀ ℕ :=
  Finsupp.single (i.1,0) (p^i.2.val)
lemma tests_ne_zero (i:I × Fin s) : tests p i ≠ 0 := by
  simp [tests,(Fact.out (p := p.Prime)).ne_zero]
private lemma additive_monomials [Finite I] [CharP K p] (f:WP I s K)
    (h : ∀ x y:I → W p s (AlgebraicClosure K),
      waeval (x+y) f = waeval x f+waeval y f)
    {m:I × Fin s →₀ ℕ} (hm:m ∈ f.support) :
    ∃ i:I, ∃ e:ℕ,m = Finsupp.single (i,0) (p^e) := by
  let L := AlgebraicClosure K
  let F:(I → W p s L) →+ L := AddMonoidHom.mk' (fun x => waeval x f) h
  have hF (x y:I → W p s L) (hx : ∀ i,W.base (x i) = W.base (y i)) : F x = F y := by
    have hex (i) : (p:W p s L) ∣ (x - y) i :=
      (W.p_dvd_iff _).mpr (by simp [hx])
    choose z hz using hex
    have:x - y = p • z := funext fun i => by rw [hz,Pi.smul_apply,nsmul_eq_mul]
    rw [← sub_eq_zero, ← map_sub,this,map_nsmul,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
  let g := map (algebraMap K L) f
  let pack (x:I × Fin s → L) (i:I) : W p s L := W.mk fun j => x (i,j)
  have he x:eval x g = F (pack x) := by unfold g; rw [eval_map]; rfl
  have h' (x y z:I × Fin s → L) (hz : ∀ i ∈ {i | i.2 = 0},z i = x i+y i) :
      eval z g = eval x g+eval y g := by
    rw [he,he,he, ← map_add]
    exact hF _ _ fun i => by rw [Pi.add_apply,map_add]; exact hz (i,0) rfl
  have hm':m ∈ g.support := by
    rw [mem_support_iff,coeff_map]
    exact (map_ne_zero _).mpr (mem_support_iff.mp hm)
  obtain ⟨⟨i,j⟩,hj,e,he⟩ := single_of_eval_add p h' hm'
  exact ⟨i,e,(show j = 0 from hj) ▸ he⟩
end
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] {K:Type} [Field K]
private lemma additive_of_invDeriv_constant (f:WP I s K)
    (h : ∀ m ≠ 0,invDeriv p m f = C (f.coeff m))
    {L:Type} [Field L] [Algebra K L] (x y:I → W p s L) :
    let g := f - C (constantCoeff f)
    waeval (x+y) g = waeval x g+waeval y g := by
  suffices waeval (x+y) f - waeval (x+0) f =
      waeval (0+y) f - waeval (0+0:I → W p s L) f by
    rw [add_zero,zero_add,zero_add,waeval_zero] at this
    simp only [map_sub,waeval_C]
    rw [sub_eq_iff_eq_add.mp this,add_comm]
    abel
  simp only [waeval_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm:m = 0
  · subst m
    simp
  · rw [h m hm,waeval_C,waeval_C]
end
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K]
private lemma exists_wlower :
    ∃ a:Action (I × Fin s) K, ∀ i,a (X i) = invDeriv p (tests p i) := by
  refine Action.exists_of_commute _ fun i j => LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply,Module.End.mul_apply,invDeriv_comm]
variable (p) in
def wlower:Action (I × Fin s) K := (exists_wlower (p := p)).choose
variable (p) in
lemma wlower_X (i:I × Fin s) :
    wlower (K := K) p (X i) = invDeriv p (tests p i) :=
  (exists_wlower (p := p)).choose_spec i
lemma shift_wlower (z:I → W p s K) (u f:WP I s K) :
    shift z (wlower p u f) = wlower p u (shift z f) := by
  apply Action.commutes_with _ (shift z).toLinearMap _ u f
  intro i g; rw [wlower_X]; exact shift_invDeriv ..
variable (p) in
lemma invDeriv_wlower (m:I × Fin s →₀ ℕ) (u f:WP I s K) :
    invDeriv p m (wlower p u f) = wlower p u (invDeriv p m f) := by
  apply Action.commutes_with
  intro i g; rw [wlower_X]; exact invDeriv_comm ..
variable (p) in
lemma coeff_wlower (m:I × Fin s →₀ ℕ) (u f:WP I s K) :
    (wlower p u f).coeff m = (wlower p).pair u (invDeriv p m f) := by
  rw [← constantCoeff_invDeriv p,invDeriv_wlower,Action.pair_apply]
end
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] {K:Type} [Field K]
variable (p)
lemma slot_weight_ge_one {m:I × Fin s →₀ ℕ} (hm:m ≠ 0) :
    1 ≤ Finsupp.weight (wt p) m := by
  refine le_trans (b := Finsupp.weight (1:I × Fin s → ℝ) m) ?_
    (Witt.weight_mono (one_le_wt p) m)
  rw [Witt.weight_one]
  have:1 ≤ m.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hm)
  exact_mod_cast this
end
section
variable {I:Type} {p s:ℕ} [NeZero s] {K:Type} [Field K]
variable (p)
lemma wt_tests (i:I × Fin s) : Finsupp.weight (wt p) (tests p i) = wt p i := by
  simp [tests,wt,Finsupp.weight_single]
end
section
variable {I:Type} {p s:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K]
variable (p)
lemma wlower_scaled (v:I → ℝ) :
    (wlower (s := s) (K := K) p).Lowers (scaledWt p v) := by
  intro i g d hg
  rw [wlower_X]
  simpa [tests,Finsupp.weight_single,scaledWt,wt,mul_comm] using
    Homog.invDeriv_scaled hg (tests p i)
lemma wlower_lowers :
    (wlower (I := I) (s := s) (K := K) p).Lowers (wt p) := by
  have e:scaledWt p (1:I → ℝ) (s := s) = wt p := funext fun i => one_mul _
  rw [← e]
  exact wlower_scaled p 1
variable [CharP K p]
lemma wlower_kernel [Finite I] {d:ℝ} (hd:d < (p:ℝ)^s)
    (g:WP I s K) (hg:Deg (wt p) d g)
    (h : ∀ i,wlower p (X i) g = 0) : g = C (constantCoeff g) := by
  classical
  induction d using weight_induction generalizing g with
  | neg e he =>
    rw [((Low.any (wt_nonneg p)).high he).eq_zero hg]
    simp
  | step e _ ih =>
    have hi (m:I × Fin s →₀ ℕ) (hm:m ≠ 0) : invDeriv p m g = C (g.coeff m) := by
      rw [← constantCoeff_invDeriv p]
      refine ih (e - Finsupp.weight (wt p) m) (sub_le_sub_left (slot_weight_ge_one p hm) e)
        ((sub_le_self e (Witt.weight_nonneg (wt_nonneg p) m)).trans_lt hd) _
        (Deg.invDeriv hg m) (fun i => ?_)
      rw [← invDeriv_wlower,h i,map_zero]
    ext m
    by_cases hm:m = 0
    · simp [hm, ← constantCoeff_eq]
    rw [coeff_C,if_neg (Ne.symm hm)]
    by_contra h0
    have hm':m ∈ (g - C (constantCoeff g)).support := by
      simpa [mem_support_iff,coeff_C,Ne.symm hm] using h0
    obtain ⟨i,n,rfl⟩ := additive_monomials (p := p) _ (additive_of_invDeriv_constant g hi) hm'
    have hn:n < s := (pow_lt_pow_iff_right₀ (show 1 < (p:ℝ) from by
      exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).mp (by
        simpa [wt,Finsupp.weight_single] using (hg _ (mem_support_iff.mpr h0)).trans_lt hd)
    apply h0
    change g.coeff (tests p (i,⟨n,hn⟩)) = _
    rw [← constantCoeff_invDeriv p, ← wlower_X,h,map_zero]
lemma wlower_perfect [Finite I] {d:ℝ} (hd:d < (p:ℝ)^s) :
    PerfectOn (wlower (I := I) (s := s) (K := K) p).pair (through K (wt p) d) :=
  (wlower_lowers p).perfect (one_le_wt p) fun g hg h0 h => by
    rw [wlower_kernel p hd g hg h,h0,map_zero]
end
end OAI.ABC.Polar
namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial
variable {I J:Type} {p s:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K]
variable (p)
def additive (i:I × Fin s) : WP I s K :=
  X (i.1,0)^(p^i.2.val)
lemma tests_injective:Function.Injective (tests (I := I) (s := s) p) := by
  intro i j h
  have hw:wt p i = wt p j := by rw [← wt_tests, ← wt_tests,h]
  have e:i.2.val = j.2.val := (pow_right_strictMono₀ (show 1 < (p:ℝ) from by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt)).injective hw
  refine Prod.ext (by_contradiction fun he => ?_) (Fin.ext e)
  have := DFunLike.congr_fun h (i.1,0)
  simp [tests,ne_comm.mp he,(Fact.out (p := p.Prime)).ne_zero] at this
lemma coeff_tests_additive (i j:I × Fin s) [Decidable (i = j)] :
    (additive (K := K) p i).coeff (tests p j) = if i = j then 1 else 0 := by
  classical
  rw [additive,coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl
lemma pair_unit (u:WP I s K) : (wlower p).pair u 1 = constantCoeff u := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r => rw [Action.pair_apply,Action.C_apply, ← C_mul',mul_one]
  | add _ _ h₁ h₂ => simp only [map_add,LinearMap.add_apply,h₁,h₂]
  | mul_X u i _ =>
    have:wlower p (X i) (1:WP I s K) = 0 := by
      rw [wlower_X, ← C_1,invDeriv_C,if_neg (Ne.symm (tests_ne_zero i))]
    rw [Action.pair_mul,this]
    simp
variable [CharP K p]
lemma wlower_X_additive (i j:I × Fin s) [Decidable (i = j)] :
    wlower p (X j) (additive (K := K) p i) = if i = j then 1 else 0 := by
  classical
  rw [wlower_X, ← waeval_wx (p := p) (invDeriv p _ _),waeval_invDeriv,additive]
  rw [map_pow,waeval_X, ← W.base_apply,map_add,W.base_map,base_wx,base_wx,
      add_pow_char_pow, ← C_pow,coeff_add_apply,coeff_C_apply,
      if_neg (Ne.symm (tests_ne_zero j)),zero_add,
      coeff_X_pow]
  exact if_congr ((tests_injective p).eq_iff) rfl rfl
lemma pair_additive (u:WP I s K) (i:I × Fin s) :
    (wlower p).pair u (additive p i) = u.coeff (Finsupp.single i 1) := by
  classical
  induction u using MvPolynomial.induction_on with
  | C r =>
    rw [Action.pair_apply,Action.C_apply, ← C_mul']
    simp [additive,(Fact.out (p := p.Prime)).ne_zero]
    simp [eq_comm]
  | add _ _ h₁ h₂ => simp only [map_add,LinearMap.add_apply,coeff_add_apply,h₁,h₂]
  | mul_X u j _ =>
    rw [Action.pair_mul,wlower_X_additive,coeff_mul_X']
    by_cases h:i = j
    · subst j; simp [pair_unit, ← constantCoeff_eq]
    · simp [h,Ne.symm h]
section
variable [Fintype J]
lemma pull_additive (A:I → J → ℤ) (i:I × Fin s) :
    pull p A (additive (K := K) p i) =
      ∑ j,C (A i.1 j:K)*additive p (j,i.2) := by
  rw [additive,pull,map_pow,waeval_X, ← W.base_apply,map_encode,encode_apply,sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow,base_wx,map_intCast, ← iterateFrobenius_def,map_intCast]
  rfl
end
section
variable [Fintype I] [Fintype J]
variable (A:I → J → ℤ)
def image (j:J × Fin s) : WP I s K :=
  have h:wt p j < (p:ℝ)^s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  (wlower_perfect p h).flip.response ((lcoeff K (tests p j)).comp (pull p A).toLinearMap)
lemma pair_image (j:J × Fin s) (f:WP I s K) :
    (wlower p).pair (image p A j) f = (pull p A f).coeff (tests p j) := by
  refine (wlower_lowers p).graded.flip.apply_response_all _ _ (fun m hm => ?_) f
  change (pull p A _).coeff _ = 0
  exact (pull_homog A (Homog.monomial rfl)).coeff_eq_zero (by rw [wt_tests]; exact hm.ne)
lemma image_homog (j:J × Fin s) :
    Homog (wt p) (wt p j) (image (K := K) p A j) := by
  have h:wt p j < (p:ℝ)^s := pow_lt_pow_right₀ (by
    exact_mod_cast (Fact.out (p := p.Prime)).one_lt) j.2.isLt
  intro m hm
  obtain ⟨n, -,e,hn⟩ :=
    (wlower_lowers p).graded.flip.detect_support (wlower_perfect p h).flip
      ((wlower_perfect p h).flip.mem_response _) hm
  change (wlower p).pair (image (K := K) p A j) (monomial n 1) ≠ 0 at hn
  rw [pair_image] at hn
  rw [← e, ← wt_tests]
  exact (pull_homog A (Homog.monomial rfl) _ (mem_support_iff.mpr hn)).symm
lemma image_coeff (i:I) (j:J) (h:Fin s) :
    (image p A (j,h)).coeff (Finsupp.single (i,h) 1) = (A i j:K) := by
  classical
  rw [← pair_additive p,pair_image,pull_additive,coeff_sum_apply]
  simp only [coeff_C_mul_apply,coeff_tests_additive]
  simp
lemma chain_image (j:J × Fin s) (f:WP I s K) :
    pull p A (wlower p (image p A j) f) = wlower p (X j) (pull p A f) := by
  classical
  rw [wlower_X,invDeriv_pull]
  apply congrArg
  ext m
  rw [coeff_wlower,pair_image,coeff_sum_apply]
  simp only [coeff_monomial_apply,Finset.sum_ite_eq',mem_invSupport_iff]
  split <;> rename_i hm
  · rfl
  simp [not_not.mp hm]
lemma chain_poly (u:WP J s K) (f:WP I s K) :
    pull p A (wlower p (aeval (image p A) u) f) = wlower p u (pull p A f) := by
  refine intertwine ((wlower p).comp (aeval (image p A))) (wlower p)
    (pull p A).toLinearMap ?_ u f
  intro i g
  rw [AlgHom.comp_apply,aeval_X]
  exact chain_image ..
lemma pair_pull (u:WP J s K) (f:WP I s K) :
    (wlower p).pair u (pull p A f) = (wlower p).pair (aeval (image p A) u) f := by
  rw [Action.pair_apply, ← chain_poly,constantCoeff_pull,Action.pair_apply]
end
end OAI.ABC.Polar
section
open MvPolynomial
namespace OAI.ABC.Polar
structure Retraction {I J K:Type*} [CommSemiring K]
    (wI:I → ℕ) (wJ:J → ℕ) (E:J → MvPolynomial I K) (D:ℕ) (cap:I → ℕ) where
  L:MvPolynomial I K →ₗ[K] MvPolynomial J K
  one:L 1 = 1
  homog {g:MvPolynomial I K} {d:ℕ} (hg:IsWeightedHomogeneous wI g d) :
    IsWeightedHomogeneous wJ (L g) d
  intertwines (j:J) {g:MvPolynomial I K} {d:ℕ} (hg:IsWeightedHomogeneous wI g d)
      (hD:wJ j+d ≤ D) :
    L (E j*g) = X j*L g
  kill (i:I) (g:MvPolynomial I K) : L (X i^cap i*g) = 0
def linForm {I J K:Type*} [Fintype I] [CommSemiring K]
    (A:I → J → K) (j:J) : MvPolynomial I K :=
  ∑ i,A i j • X i
abbrev LineRetraction {I J K:Type*} [Fintype I] [CommSemiring K]
    (A:I → J → K) (d q:ℕ) :=
  Retraction (fun _ => 1) (fun _ => 1) (linForm A) d (fun _ => q)
def genWeight {I:Type*} {s:ℕ} (p:ℕ) (x:I × Fin s) : ℕ := p^x.2.val
def genCap {I:Type*} {s:ℕ} (p q:ℕ) (x:I × Fin s) : ℕ :=
  q*p^(s - 1 - x.2.val)
abbrev TriRetraction {I J:Type*} {p s:ℕ}
    (E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p)) (D q:ℕ) :=
  Retraction (genWeight p) (genWeight p) E D (genCap p q)
def TriRetractionStatement:Prop :=
  ∀ {I J:Type} [Fintype I] [Fintype J] [DecidableEq J]
    {p s d q D:ℕ} [Fact p.Prime]
    {A:I → J → ZMod p} {b:J → I → ZMod p}
    {E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p)},
  (∀ j l, ∑ i,b j i*A i l = if j = l then 1 else 0) →
  (∀ x,IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x)) →
  (∀ i j h,(E (j,h)).coeff (Finsupp.single (i,h) 1) = A i j) →
  LineRetraction A d q →
  D/(p^(s - 1)) ≤ d →
  Nonempty (TriRetraction E D q)
end OAI.ABC.Polar
end
section
open MvPolynomial
namespace OAI.ABC.Polar
variable {I J:Type*}
namespace Retraction
variable {K:Type*} [CommSemiring K]
  {wI:I → ℕ} {wJ:J → ℕ} {E:J → MvPolynomial I K}
  {D:ℕ} {cap:I → ℕ} (r:Retraction wI wJ E D cap)
lemma aeval_mul (hE : ∀ j,IsWeightedHomogeneous wI (E j) (wJ j))
    {f:MvPolynomial J K} {g:MvPolynomial I K} {m n:ℕ}
    (hf:IsWeightedHomogeneous wJ f m) (hg:IsWeightedHomogeneous wI g n)
    (hD:m+n ≤ D) :
    r.L (aeval E f*g) = f*r.L g := by
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => simp
  | C => rw [aeval_C,algebraMap_eq,C_mul',C_mul',map_smul]
  | add _ _ _ _ _ hp hq => rw [map_add,add_mul,add_mul,map_add,hp hD,hq hD]
  | mul_X _ _ i hp ih =>
    rw [mul_comm _ (X i),map_mul (aeval E),aeval_X,mul_assoc,
      r.intertwines i ((Homogeneous.aeval hp hE).mul hg) (by omega),ih (by omega),mul_assoc]
lemma kill_support {g:MvPolynomial I K}
    (hg : ∀ d ∈ g.support, ∃ i,cap i ≤ d i) :
    r.L g = 0 := by
  rw [g.as_sum,map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨i,hi⟩ := hg d hd
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi),monomial_add_single,
    mul_comm,r.kill]
end Retraction
lemma TriRetraction.kill_channel {p s D q:ℕ}
    {E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p)}
    (r:TriRetraction E D q) (i:I)
    {g:MvPolynomial (I × Fin s) (ZMod p)}
    (hg : ∀ d ∈ g.support,s*q*p^(s - 1) < ∑ h:Fin s,d (i,h)*p^h.val) :
    r.L g = 0 := by
  apply r.kill_support
  intro d hd
  by_contra! h
  apply (hg d hd).not_ge
  calc
    _ ≤ ∑ _:Fin s,q*p^(s - 1) := Finset.sum_le_sum fun a _ => by
        calc
          _ ≤ genCap p q (i,a)*p^a.val := Nat.mul_le_mul_right _ (h _).le
          _ = q*p^(s - 1) := by
            unfold genCap
            rw [mul_assoc, ← pow_add]
            exact congrArg (fun k => q*p^k) (Nat.sub_add_cancel (by omega))
    _ = _ := by simp [mul_assoc]
end OAI.ABC.Polar
end
namespace OAI.ABC.Polar
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} {I J:Type}
lemma weight_wt (m:I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m:ℝ) := by
  have:wt (σ := I) (s := s) p = fun i => (genWeight p i:ℝ) := by
    ext; simp [wt,genWeight]
  rw [this,Witt.weight_natCast]
lemma homog_wt_iff {K:Type*} [Field K] {g:WP I s K} {n:ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog,OnSupp,weight_wt,mem_support_iff,IsWeightedHomogeneous]
variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]
lemma image_isWeightedHomogeneous (A:I → J → ℤ) (j:J × Fin s) :
    IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A j) (genWeight p j) := by
  apply homog_wt_iff.mp; simpa [genWeight,wt] using image_homog p A j
variable {A:I → J → ℤ} {D q:ℕ}
    (r:TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD:(D:ℝ) < (p:ℝ)^s)
def transfer:WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p) :=
  (wlower_perfect p hD).response.comp
    (r.L.dualMap.comp (wlower p).pair.flip)
lemma transfer_deg (g:WP J s (ZMod p)) : Deg (wt p) D (transfer r hD g) :=
  (wlower_perfect p hD).mem_response _
lemma pair_transfer (g:WP J s (ZMod p)) {u:WP I s (ZMod p)} (hu:Deg (wt p) D u) :
    (wlower p).pair u (transfer r hD g) = (wlower p).pair (r.L u) g :=
  (wlower_perfect p hD).apply_response _ hu
lemma ret_monomial_homog (m:I × Fin s →₀ ℕ) :
    Homog (wt p) (Finsupp.weight (wt p) m) (r.L (monomial m 1)) := by
  rw [weight_wt,homog_wt_iff]
  exact r.homog (isWeightedHomogeneous_monomial _ _ _ rfl)
lemma support_transfer (g:WP J s (ZMod p)) {m}
    (hm:m ∈ (transfer r hD g).support) :
    ∃ n ∈ g.support,Finsupp.weight (wt p) n = Finsupp.weight (wt p) m := by
  obtain ⟨m',hm',e,hn⟩ :=
    (wlower_lowers p).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  obtain ⟨k,hk,n,hn',e'⟩ := (wlower_lowers p).graded.detect_overlap hn
  exact ⟨n,hn',by rw [← e',ret_monomial_homog r m' _ hk,e]⟩
lemma transfer_one:transfer r hD 1 = 1 := by
  classical
  ext m
  by_cases hm:m = 0
  · subst m
    rw [← constantCoeff_eq, ← (wlower p).pair_one,
      pair_transfer r hD _ (Deg.one (Nat.cast_nonneg D)),r.one,Action.pair_one]
    simp
  rw [coeff_one,if_neg (Ne.symm hm)]
  by_contra h
  obtain ⟨n,hn,e⟩ := support_transfer r hD 1 (mem_support_iff.mpr h)
  simp only [support_one,Finset.mem_singleton] at hn
  exact (slot_weight_ge_one p hm).not_gt (by rw [← e,hn,map_zero]; exact zero_lt_one)
lemma transfer_axis [DecidableEq I] (g:WP J s (ZMod p)) (i:I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      ((s:ℝ)*q*(p:ℝ)^(s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j:I) : ℝ := if j = i then 1 else 0
  obtain ⟨m',hm',e,hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec:Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h:Fin s,m' (i,h)*p^h.val) : ℝ) := by
    rw [Finsupp.weight_apply,Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt,v,wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x:I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt,v], ← e,ec]
  suffices (∑ h:Fin s,m' (i,h)*p^h.val) ≤ s*q*p^(s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [r.kill_channel i]
    · simp
    · simpa using h)
lemma pull_wlower_transfer {g:WP J s (ZMod p)} (hg:Deg (wt p) D g)
    {m:ℕ} {u:WP I s (ZMod p)} (hu:IsWeightedHomogeneous (genWeight p) u m) :
    pull p A (wlower p u (transfer r hD g)) = wlower p (r.L u) g := by
  refine (wlower_perfect p hD).ext_monomial
    (pull_deg A ((wlower_lowers p).deg' (wt_nonneg p) _ (transfer_deg r hD g)))
    ((wlower_lowers p).deg' (wt_nonneg p) _ hg) ?_
  intro d _
  rw [pair_pull, ← Action.pair_mul, ← Action.pair_mul]
  let n := Finsupp.weight (genWeight p) d
  have hv:IsWeightedHomogeneous (genWeight p) (monomial d (1:ZMod p)) n :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h₁ := homog_wt_iff.mpr ((Homogeneous.aeval hv (image_isWeightedHomogeneous A)).mul hu)
  rcases le_or_gt (n+m) D with h | h
  · rw [pair_transfer r hD _ (h₁.deg.mono (by exact_mod_cast h)),
        r.aeval_mul (image_isWeightedHomogeneous A) hv hu h]
  · have h₂ := homog_wt_iff.mpr (hv.mul (r.homog hu))
    rw [(wlower_lowers p).graded.zero_of_deg_lt h₁ (transfer_deg r hD g) (by exact_mod_cast h),
        (wlower_lowers p).graded.zero_of_deg_lt h₂ hg (by exact_mod_cast h)]
lemma shift_transfer {g:WP J s (ZMod p)} (hg:Deg (wt p) D g)
    (z:J → W p s (ZMod p)) :
    shift (encode A z) (transfer r hD g) = transfer r hD (shift z g) := by
  refine (wlower_perfect p hD).ext_monomial (Deg.shift (transfer_deg r hD g) _)
    (transfer_deg r hD _) ?_
  intro m hm
  rw [pair_transfer r hD _ (Deg.monomial hm),Action.pair_apply,Action.pair_apply,
    ← shift_wlower, ← shift_wlower,constantCoeff_shift,constantCoeff_shift,
    ← waeval_pull,pull_wlower_transfer r hD hg (isWeightedHomogeneous_monomial _ _ _ rfl)]
lemma jet_transfer {f g:WP J s (ZMod p)} (hf:Deg (wt p) D f) (hg:Deg (wt p) D g)
    {z:J → W p s (ZMod p)} {b:ℝ}
    (h:Jet z b f g) :
    Jet (encode A z) b (transfer r hD f) (transfer r hD g) := by
  rw [Jet, ← map_sub,shift_transfer r hD (hf.sub hg)]
  intro m hm
  obtain ⟨n,hn,e⟩ := support_transfer r hD _ hm
  exact (h _ hn).trans_eq e
end OAI.ABC.Polar
section
open MvPolynomial
namespace OAI.ABC.Polar.OpExtension
variable {I Ω K:Type*} [CommSemiring K]
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight tmul_mul_tmul)
variable (ι:I → Ω) (L:MvPolynomial I K →ₗ[K] MvPolynomial Ω K)
private def separate:(MvPolynomial Ω K) →ₐ[K] (MvPolynomial I K) ⊗[K] (MvPolynomial Ω K) :=
  aeval (Function.extend ι (fun i => includeLeft («S» := K) (X i)) (fun j => includeRight (X j)))
private lemma separate_rename (hι:Function.Injective ι) (g:(MvPolynomial I K)) :
    separate (K := K) ι (rename ι g) = g ⊗ₜ[K] (1:(MvPolynomial Ω K)) := by
  have:(separate (K := K) ι).comp (rename ι) = includeLeft := by
    ext i:1
    rw [AlgHom.comp_apply,rename_X,separate,aeval_X,hι.extend_apply]
  exact DFunLike.congr_fun this g
private lemma separate_outside {h:(MvPolynomial Ω K)} (hh:h ∈ supported K (Set.range ι)ᶜ) :
    separate (K := K) ι h = (1:(MvPolynomial I K)) ⊗ₜ[K] h := by
  let e := rename («R» := K) (Subtype.val : ↥((Set.range ι)ᶜ) → Ω)
  have:(separate ι).comp e = includeRight.comp e := by
    ext j:1
    dsimp [e]
    rw [rename_X,separate,aeval_X,Function.extend_apply' _ _ _ j.property]
    rfl
  rw [supported_eq_range_rename] at hh
  obtain ⟨g,rfl⟩ := hh
  exact DFunLike.congr_fun this g
def extend (ι:I → Ω) (L:(MvPolynomial I K) →ₗ[K] (MvPolynomial Ω K)) : (MvPolynomial Ω K) →ₗ[K] (MvPolynomial Ω K) :=
  TensorProduct.lift ((LinearMap.mul K (MvPolynomial Ω K)).comp L) ∘ₗ (separate ι).toLinearMap
lemma extend_rename_mul (hι:Function.Injective ι) (g:(MvPolynomial I K))
    {h:(MvPolynomial Ω K)} (hh:h ∈ supported K (Set.range ι)ᶜ) :
    extend ι L (rename ι g*h) = L g*h := by
  rw [extend,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (separate ι),separate_rename ι hι,separate_outside ι hh,
    tmul_mul_tmul,mul_one,one_mul,TensorProduct.lift.tmul]
  rfl
lemma extend_one (hι:Function.Injective ι) (hL:L 1 = 1) :
    extend ι L 1 = 1 := by
  simpa only [map_one,hL,mul_one] using extend_rename_mul ι L hι 1 (one_mem _)
lemma extend_mul_outside {h:(MvPolynomial Ω K)} (hh:h ∈ supported K (Set.range ι)ᶜ) (f:(MvPolynomial Ω K)) :
    extend ι L (h*f) = h*extend ι L f := by
  simp only [extend,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (separate ι),separate_outside ι hh]
  induction separate (K := K) ι f with
  | zero => simp
  | add _ _ ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | tmul g q =>
    rw [tmul_mul_tmul,one_mul,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
    exact mul_left_comm (L g) h q
lemma extend_kill (hι:Function.Injective ι) {x:(MvPolynomial I K)}
    (hL : ∀ g,L (x*g) = 0) (f:(MvPolynomial Ω K)) :
    extend ι L (rename ι x*f) = 0 := by
  simp only [extend,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    map_mul (separate ι),separate_rename ι hι]
  induction separate (K := K) ι f with
  | zero => simp
  | add _ _ ha hb => rw [mul_add,map_add,ha,hb,add_zero]
  | tmul g q =>
    rw [tmul_mul_tmul,TensorProduct.lift.tmul]
    change L (x*g)*_ = _
    rw [hL,zero_mul]
variable {w:Ω → ℕ} {wi:I → ℕ} {s:ℕ}
private lemma separate_induction (hscale : ∀ i,w (ι i) = s*wi i)
    (P:(MvPolynomial Ω K) → ℕ → Prop)
    (zero : ∀ n,P 0 n)
    (add : ∀ f g n,P f n → P g n → P (f+g) n)
    (mul : ∀ (g:(MvPolynomial I K)) a (h:(MvPolynomial Ω K)) b,IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (rename ι g*h) (s*a+b))
    {f:(MvPolynomial Ω K)} {n:ℕ} (hf:IsWeightedHomogeneous w f n) :
    P f n := by
  suffices ∀ (g:(MvPolynomial I K)) a (h:(MvPolynomial Ω K)) b,IsWeightedHomogeneous wi g a →
      IsWeightedHomogeneous w h b → h ∈ supported K (Set.range ι)ᶜ →
      P (f*(rename ι g*h)) (n+(s*a+b)) from by
    simpa using this 1 0 1 0 (isWeightedHomogeneous_one K wi)
      (isWeightedHomogeneous_one K w) (one_mem _)
  induction hf using Homogeneous.induction_on_C_add_X with
  | zero => intros; rw [zero_mul]; exact zero _
  | add _ _ _ _ _ hp hq =>
    intro g a h b hg hh hs
    rw [add_mul]
    exact add _ _ _ (hp _ _ _ _ hg hh hs) (hq _ _ _ _ hg hh hs)
  | C k =>
    intro g a h b hg hh hs
    simpa only [map_mul,rename_C,mul_assoc,zero_add] using
      mul _ _ _ _ (hg.C_mul k) hh hs
  | mul_X _ _ x _ hp =>
    intro g a h b hg hh hs
    rw [mul_assoc,add_assoc]
    by_cases hx:x ∈ Set.range ι
    · obtain ⟨i,rfl⟩ := hx
      rw [hscale, ← add_assoc (s*_), ← mul_add, ← rename_X (f := ι) i,
        ← mul_assoc (rename ι (X i)), ← map_mul]
      exact hp _ _ _ _ ((isWeightedHomogeneous_X ..).mul hg) hh hs
    · have hm:X x ∈ supported K (Set.range ι)ᶜ :=
        Algebra.subset_adjoin ⟨_,hx,rfl⟩
      rw [mul_left_comm (X x),add_left_comm (w x)]
      exact hp _ _ _ _ hg ((isWeightedHomogeneous_X ..).mul hh) (mul_mem hm hs)
lemma extend_homog (hι:Function.Injective ι)
    (hscale : ∀ i,w (ι i) = s*wi i)
    (hL : ∀ {g a},IsWeightedHomogeneous wi g a → IsWeightedHomogeneous w (L g) (s*a))
    {f:(MvPolynomial Ω K)} {n:ℕ} (hf:IsWeightedHomogeneous w f n) :
    IsWeightedHomogeneous w (extend ι L f) n := by
  refine separate_induction ι hscale
    (fun f n => IsWeightedHomogeneous w (extend ι L f) n) ?_ ?_ ?_ hf
  · intro; rw [map_zero]; exact isWeightedHomogeneous_zero ..
  · intro _ _ _ hp hq; rw [map_add]; exact hp.add hq
  · intro _ _ _ _ hg hh hs
    rw [extend_rename_mul ι L hι _ hs]
    exact (hL hg).mul hh
lemma extend_intertwines (hι:Function.Injective ι)
    (hscale : ∀ i,w (ι i) = s*wi i)
    {x:(MvPolynomial I K)} {y:(MvPolynomial Ω K)} {f:(MvPolynomial Ω K)} {n:ℕ} (hf:IsWeightedHomogeneous w f n)
    (hL : ∀ {g a},IsWeightedHomogeneous wi g a → s*a ≤ n → L (x*g) = y*L g) :
    extend ι L (rename ι x*f) = y*extend ι L f := by
  refine separate_induction ι hscale
    (fun f m => m ≤ n → extend ι L (rename ι x*f) = y*extend ι L f)
    ?_ ?_ ?_ hf le_rfl
  · simp
  · intro _ _ _ hp hq hm
    rw [mul_add,map_add,hp hm,hq hm,map_add,mul_add]
  · intro _ _ _ _ hg _ hs hm
    rw [← mul_assoc, ← map_mul,extend_rename_mul ι L hι _ hs,
      extend_rename_mul ι L hι _ hs,hL hg (by omega),mul_assoc]
end OAI.ABC.Polar.OpExtension
end
section
open MvPolynomial
namespace OAI.ABC.Polar.Digit
variable {I J K:Type*} [CommSemiring K]
private def lo (t:ℕ) (d:I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· % t) (Nat.zero_mod t)
private def hi (t:ℕ) (d:I →₀ ℕ) : I →₀ ℕ :=
  d.mapRange (· / t) (Nat.zero_div t)
private lemma split {t:ℕ} (ht:0 < t) (d:I →₀ ℕ) :
    ∃ l h,(∀ i,l i < t) ∧ d = l+t • h :=
  ⟨lo t d,hi t d,fun _ => Nat.mod_lt _ ht,by
    ext i; simp [lo,hi,Nat.mod_add_div]⟩
variable (t:ℕ) (u:I → MvPolynomial J K)
  (L:MvPolynomial I K →ₗ[K] MvPolynomial J K)
def splice:MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K fun d =>
    aeval u (monomial (lo t d) (1:K))*expand t (L (monomial (hi t d) 1))
variable {t}
private lemma splice_monomial_one (ht:0 < t) {l:I →₀ ℕ} (hl : ∀ i,l i < t) (h:I →₀ ℕ) :
    splice t u L (monomial (l+t • h) 1) =
      aeval u (monomial l (1:K))*expand t (L (monomial h 1)) := by
  have hlo:lo t (l+t • h) = l := by
    ext; simp [lo,Nat.mod_eq_of_lt (hl _)]
  have hhi:hi t (l+t • h) = h := by
    ext; simp [hi,Nat.add_mul_div_left _ _ ht,Nat.div_eq_of_lt (hl _)]
  rw [show monomial (l+t • h) (1:K) = basisMonomials I K (l+t • h)
    by rw [coe_basisMonomials]]
  rw [splice,Module.Basis.constr_basis,hlo,hhi]
private lemma splice_monomial (ht:0 < t) {l:I →₀ ℕ} (hl : ∀ i,l i < t)
    (h:I →₀ ℕ) (c:K) :
    splice t u L (monomial (l+t • h) c) =
      aeval u (monomial l (1:K))*expand t (L (monomial h c)) := by
  have hscale (d:I →₀ ℕ) : monomial d c = c • monomial d (1:K) := by
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [hscale,map_smul,splice_monomial_one u L ht hl,
    hscale h,map_smul,map_smul,mul_smul_comm]
lemma splice_mul_expand (ht:0 < t) {l:I →₀ ℕ} (hl : ∀ i,l i < t)
    (g:MvPolynomial I K) :
    splice t u L (monomial l 1*expand t g) =
      aeval u (monomial l (1:K))*expand t (L g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial h c =>
    rw [expand_monomial,monomial_mul,one_mul,splice_monomial u L ht hl]
  | add _ _ ha hb => simp only [map_add,mul_add,ha,hb]
lemma splice_one (ht:0 < t) (hL:L 1 = 1) :
    splice t u L 1 = 1 := by
  have h0:monomial (0:I →₀ ℕ) (1:K) = 1 := rfl
  simpa only [h0,hL,map_one,one_mul] using
    splice_mul_expand u L ht (l := 0) (fun _ => ht) 1
private lemma monomial_split (l h:I →₀ ℕ) (c:K) :
    monomial (l+t • h) c = monomial l 1*expand t (monomial h c) := by
  rw [expand_monomial,monomial_mul,one_mul]
lemma splice_kill (ht:0 < t) {f:MvPolynomial I K}
    (hL : ∀ g,L (f*g) = 0) (g:MvPolynomial I K) :
    splice t u L (expand t f*g) = 0 := by
  induction g using MvPolynomial.induction_on' with
  | add _ _ ha hb => rw [mul_add,map_add,ha,hb,add_zero]
  | monomial d c =>
    obtain ⟨l,h,hl,rfl⟩ := split ht d
    rw [monomial_split,mul_left_comm, ← map_mul (expand t),
      splice_mul_expand u L ht hl,hL,map_zero,mul_zero]
variable {wI:I → ℕ} {wJ:J → ℕ}
private lemma expand_homog {g:MvPolynomial I K} {a:ℕ}
    (hg:IsWeightedHomogeneous wI g a) :
    IsWeightedHomogeneous wI (expand t g) (t*a) := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    rw [expand_monomial]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul,hd,smul_eq_mul])
lemma splice_homog (ht:0 < t) (hu : ∀ i,IsWeightedHomogeneous wJ (u i) (wI i))
    (hL : ∀ {f a},IsWeightedHomogeneous wI f a → IsWeightedHomogeneous wJ (L f) a)
    {g:MvPolynomial I K} {b:ℕ} (hg:IsWeightedHomogeneous wI g b) :
    IsWeightedHomogeneous wJ (splice t u L g) b := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    obtain ⟨l,h,hl,rfl⟩ := split ht d
    rw [splice_monomial u L ht hl, ← hd,map_add,map_nsmul,smul_eq_mul]
    exact (Homogeneous.aeval (isWeightedHomogeneous_monomial _ _ _ rfl) hu).mul
      (expand_homog (hL (isWeightedHomogeneous_monomial _ _ _ rfl)))
private lemma low_carry {l:I →₀ ℕ} (hl : ∀ i,l i < t) (i:I) :
    (∀ k,(l+Finsupp.single i 1:I →₀ ℕ) k < t) ∨
      ∃ l':I →₀ ℕ,(∀ k,l' k < t) ∧
        l+Finsupp.single i 1 = l'+Finsupp.single i t := by
  classical
  by_cases h:l i+1 < t
  · left
    intro k
    by_cases hk:k = i
    · simpa [hk] using h
    · simpa [Finsupp.single_eq_of_ne hk] using hl k
  · right
    have h':l i+1 = t := by have := hl i; omega
    refine ⟨l.erase i, ?_, ?_⟩
    · intro k; rw [Finsupp.erase_apply]; split <;> have := hl k <;> omega
    · ext k
      by_cases hk:k = i
      · simp [hk,h']
      · simp [Finsupp.single_eq_of_ne hk,hk]
lemma splice_X_mul (ht:0 < t) {i:I} {j:J} (hu:u i = X j) {D:ℕ}
    (hL : ∀ {f a},IsWeightedHomogeneous wI f a → wI i+a ≤ D →
      L (X i*f) = X j*L f)
    {g:MvPolynomial I K} {b:ℕ} (hg:IsWeightedHomogeneous wI g b)
    (hb:(wI i+b)/t ≤ D) :
    splice t u L (X i*g) = X j*splice t u L g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add,map_add,hp,hq,map_add,mul_add]
  | monomial d r hd =>
    obtain ⟨l,h,hl,rfl⟩ := split ht d
    have hX:X i*monomial l (1:K) = monomial (l+Finsupp.single i 1) 1 := by
      rw [monomial_add_single,pow_one,mul_comm]
    rw [monomial_split,splice_mul_expand u L ht hl, ← mul_assoc, ← mul_assoc,
      ← hu, ← aeval_X (R := K) u i, ← map_mul (aeval u),hX]
    rcases low_carry hl i with hlow | ⟨l',hl',he⟩
    · exact splice_mul_expand u L ht hlow _
    · have hw:wI i+Finsupp.weight wI h ≤ D := by
        apply le_trans _ hb
        rw [Nat.le_div_iff_mul_le ht,mul_comm,mul_add, ← hd,map_add,map_nsmul,
          smul_eq_mul, ← add_assoc]
        have hw := congrArg (Finsupp.weight wI) he
        simp only [map_add,Finsupp.weight_single,smul_eq_mul] at hw
        omega
      rw [he,monomial_add_single, ← expand_X,mul_assoc, ← map_mul (expand t),
        splice_mul_expand u L ht hl',
        hL (isWeightedHomogeneous_monomial _ _ _ rfl) hw,
        map_mul (expand t),expand_X,expand_X,
        map_mul (aeval u),map_pow,aeval_X,hu,mul_assoc]
end OAI.ABC.Polar.Digit
end
section
open MvPolynomial
namespace OAI.ABC.Polar
variable {I J K:Type*} [Fintype I] [CommRing K]
lemma linForm_homog (A:I → J → K) (j:J) (w:ℕ) :
    IsWeightedHomogeneous (fun _ => w) (linForm A j) w :=
  IsWeightedHomogeneous.sum _ _ _ (fun _ _ => Homogeneous.smul (isWeightedHomogeneous_X ..) _)
namespace Split
open Sum
variable (A:I → J → K)
def π:MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (linForm A))
lemma π_inr (j:J) : π A (X (inr j)) = linForm A j := by simp [π]
lemma π_inl (g:MvPolynomial I K) : π A (rename inl g) = g := by
  have:(π A).comp (rename inl) = .id _ _ := by ext; simp [π]
  exact DFunLike.congr_fun this g
lemma π_homog {w n:ℕ} {g:MvPolynomial (I ⊕ J) K}
    (hg:IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (π A g) n := by
  apply Homogeneous.aeval hg
  rintro (i | j)
  · exact isWeightedHomogeneous_X ..
  · exact linForm_homog ..
def error (j:J) : MvPolynomial (I ⊕ J) K :=
  X (inr j) - rename inl (linForm A j)
lemma π_error (j:J) : π A (error A j) = 0 := by rw [error,map_sub,π_inr,π_inl,sub_self]
variable [Fintype J] (b:J → I → K)
def ψ:MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (fun i => X (inl i) + ∑ j,b j i • error A j)
lemma ψ_homog {w n:ℕ} {g:MvPolynomial I K}
    (hg:IsWeightedHomogeneous (fun _ => w) g n) :
    IsWeightedHomogeneous (fun _ => w) (ψ A b g) n := by
  apply Homogeneous.aeval hg
  intro i
  refine (isWeightedHomogeneous_X ..).add (IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_)
  exact Homogeneous.smul (Homogeneous.sub (isWeightedHomogeneous_X ..)
    (Homogeneous.rename (linForm_homog A j w) (fun _ => rfl))) _
lemma ψ_X (i:I) : ψ A b (X i) = X (inl i) + ∑ j,b j i • error A j :=
  aeval_X _ _
lemma π_ψ (g:MvPolynomial I K) : π A (ψ A b g) = g := by
  have:(π A).comp (ψ A b) = .id _ _ := by
    ext i:1
    rw [AlgHom.comp_apply,ψ_X,map_add,map_sum]
    simp only [map_smul,π_error,smul_zero,Finset.sum_const_zero,add_zero]
    simp [π]
  exact DFunLike.congr_fun this g
lemma ψ_form [DecidableEq J]
    (hb : ∀ j k, ∑ i,b j i*A i k = if j = k then 1 else 0) (j:J) :
    ψ A b (linForm A j) = X (inr j) := by
  have hb' (k:J) : ∑ i,A i j*b k i = if k = j then 1 else 0 := by
    rw [← hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [linForm,map_sum]
  simp only [map_smul,ψ_X,smul_add,Finset.smul_sum,smul_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul,hb',ite_smul,error,linForm]
end Split
open _root_.OAI.ABC.Polar.Split Sum
variable {p:ℕ} [Fact p.Prime]
private lemma expand_eq (k:ℕ) (f:MvPolynomial J (ZMod p)) :
    f^(p^k) = expand (p^k) f := by
  have h:iterateFrobenius (ZMod p) p k = RingHom.id _ := by exact Subsingleton.elim _ _
  rw [← map_iterateFrobenius_expand,h,map_id]
lemma LineRetraction.dilate [Fintype J] [DecidableEq J]
    {A:I → J → ZMod p} {d q:ℕ} (r:LineRetraction A d q)
    {b:J → I → ZMod p}
    (hb : ∀ j l, ∑ i,b j i*A i l = if j = l then 1 else 0)
    (k:ℕ) {D:ℕ} (hD:D/(p^k) ≤ d) :
    Nonempty (LineRetraction A D (q*p^k)) := by
  have ht:0 < p^k := pow_pos (Fact.out (p := p.Prime)).pos _
  let L := r.L ∘ₗ (π A).toLinearMap
  let u:I ⊕ J → MvPolynomial J (ZMod p) := Sum.elim (fun _ => 0) X
  refine ⟨⟨Digit.splice (p^k) u L ∘ₗ (ψ A b).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change Digit.splice _ _ _ (ψ A b 1) = 1
    rw [map_one]
    apply Digit.splice_one u L ht
    change r.L (π A 1) = 1
    rw [map_one,r.one]
  · intro g n hg
    apply Digit.splice_homog u L ht _ _ (ψ_homog A b hg)
    · rintro (i | j)
      · exact isWeightedHomogeneous_zero ..
      · exact isWeightedHomogeneous_X ..
    · exact fun {_ _} hf => r.homog (π_homog A hf)
  · intro j g n hg hn
    change Digit.splice _ _ _ (ψ A b (linForm A j*g)) = _
    rw [map_mul (ψ A b),ψ_form A b hb]
    refine Digit.splice_X_mul u L ht rfl ?_ (ψ_homog A b hg)
      ((Nat.div_le_div_right hn).trans hD)
    intro f a hf ha
    change r.L (π A (X (inr j)*f)) = _
    rw [map_mul (π A),π_inr]
    exact r.intertwines j (π_homog A hf) ha
  · intro i g
    change Digit.splice _ _ _ (ψ A b (X i^(q*p^k)*g)) = 0
    rw [map_mul (ψ A b),pow_mul,map_pow (ψ A b),expand_eq]
    apply Digit.splice_kill u L ht
    intro h
    change r.L (π A (ψ A b (X i^q)*h)) = 0
    rw [map_mul (π A),π_ψ]
    exact r.kill i _
end OAI.ABC.Polar
end
section
open MvPolynomial
namespace OAI.ABC.Polar
variable {I J Ω K:Type*} [CommRing K]
lemma supported_of_high_vars {w:Ω → ℕ} (hw : ∀ x,0 < w x) {v:Set Ω}
    {g:MvPolynomial Ω K} {n:ℕ} (hg:IsWeightedHomogeneous w g n)
    (hv : ∀ x ∈ v,n ≤ w x)
    (hc : ∀ x ∈ v,n = w x → g.coeff (Finsupp.single x 1) = 0) :
    g ∈ supported K vᶜ := by
  rw [mem_supported]
  intro x hx hxv
  obtain ⟨d,hd,hdx⟩ := (mem_vars_iff_mem_support x).mp hx
  obtain ⟨a,rfl⟩ : ∃ a,d = Finsupp.single x 1+a :=
    exists_add_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hdx)))
  rw [mem_support_iff] at hd
  have h := hg hd
  rw [map_add,Finsupp.weight_single,one_smul] at h
  have h0:Finsupp.weight w a = 0 := by have := hv x hxv; omega
  have ha:a = 0 := by
    have hw' := nonTorsionWeight_of (fun x => (hw x).ne')
    exact Finsupp.ext ((weightedDegree_eq_zero_iff hw').mp h0)
  rw [ha,add_zero] at hd
  exact hd (hc x hxv (by omega))
variable [Fintype I]
private lemma coeff_insert {ι:I → Ω} (hι:Function.Injective ι)
    (A:I → J → K) (i:I) (j:J) :
    (rename ι (linForm A j)).coeff (Finsupp.single (ι i) 1) = A i j := by
  classical
  simp [linForm,coeff_sum,coeff_smul,coeff_X,Finsupp.single_left_inj,hι.eq_iff]
structure SlotOp (ι:I → Ω) (w:Ω → ℕ) (s:ℕ)
    (A:I → J → K) (E:J → MvPolynomial Ω K) (D c:ℕ) where
  F:MvPolynomial Ω K →ₗ[K] MvPolynomial Ω K
  one:F 1 = 1
  homog {g:MvPolynomial Ω K} {n:ℕ} (hg:IsWeightedHomogeneous w g n) :
    IsWeightedHomogeneous w (F g) n
  intertwines (j:J) {g:MvPolynomial Ω K} {n:ℕ} (hg:IsWeightedHomogeneous w g n)
      (hD:s+n ≤ D) :
    F (E j*g) = rename ι (linForm A j)*F g
  kill (i:I) (g:MvPolynomial Ω K) : F (X (ι i)^c*g) = 0
  outside {h:MvPolynomial Ω K} (hh:h ∈ supported K (Set.range ι)ᶜ)
      (g:MvPolynomial Ω K) :
    F (h*g) = h*F g
open OpExtension
lemma slotOp_nonempty {ι:I → Ω} (hι:Function.Injective ι)
    {w:Ω → ℕ} (hw : ∀ x,0 < w x) {s:ℕ} (hs:0 < s)
    (hwι : ∀ i,w (ι i) = s)
    {A:I → J → K} {E:J → MvPolynomial Ω K}
    (hE : ∀ j,IsWeightedHomogeneous w (E j) s)
    (hA : ∀ i j,(E j).coeff (Finsupp.single (ι i) 1) = A i j)
    {D c:ℕ} (r:LineRetraction A (D/s) c) :
    Nonempty (SlotOp ι w s A E D c) := by
  let M (j) := rename ι (linForm A j)
  have hM (j) : IsWeightedHomogeneous w (M j) s :=
    Homogeneous.rename (linForm_homog A j s) hwι
  let e (j) := E j - M j
  have he (j) : IsWeightedHomogeneous w (e j) s := Homogeneous.sub (hE j) (hM j)
  have hout (j) : e j ∈ supported K (Set.range ι)ᶜ := by
    apply supported_of_high_vars hw (he j)
    · rintro _ ⟨i,rfl⟩; exact (hwι i).ge
    · rintro _ ⟨i,rfl⟩ _
      exact (coeff_sub _ _ _ _).trans (sub_eq_zero.mpr ((hA i j).trans
        (coeff_insert hι A i j).symm))
  let y (j) := M j - e j
  have hy (j) : IsWeightedHomogeneous w (y j) s := Homogeneous.sub (hM j) (he j)
  let L := (aeval y).toLinearMap ∘ₗ r.L
  have hscale (i) : w (ι i) = s*(fun _:I => 1) i := by simp [hwι]
  refine ⟨⟨extend ι L, ?_, ?_, ?_, ?_,fun hh g => extend_mul_outside ι L hh g⟩⟩
  · apply extend_one ι L hι
    change aeval y (r.L 1) = _
    rw [r.one,map_one]
  · intro g n hg
    apply extend_homog ι L hι (wi := fun _ => 1) hscale _ hg
    intro f a hf
    have hre:IsWeightedHomogeneous (fun _ => s) (r.L f) (s*a) :=
      Homogeneous.reweight (r.homog hf) (AddMonoidHom.mulLeft s) (fun _ => (mul_one s).symm)
    exact Homogeneous.aeval hre hy
  · intro j g n hg hD
    have hlin:extend ι L (M j*g) = y j*extend ι L g := by
      apply extend_intertwines ι L hι (wi := fun _ => 1) hscale hg
      intro f a hf ha
      have hd:1+a ≤ D/s := (Nat.le_div_iff_mul_le hs).mpr (by
        rw [mul_comm,mul_add,mul_one]; omega)
      change aeval y (r.L _) = _
      rw [r.intertwines j hf hd,map_mul,aeval_X]
      rfl
    have heq:E j = M j+e j := (add_sub_cancel ..).symm
    have hye:y j+e j = M j := sub_add_cancel ..
    rw [heq,add_mul,map_add,hlin,extend_mul_outside ι L (hout j),
      ← add_mul,hye]
  · intro i g
    rw [← rename_X, ← map_pow]
    apply extend_kill ι L hι
    intro f
    change aeval y (r.L _) = _
    rw [r.kill,map_zero]
end OAI.ABC.Polar
end
section
open MvPolynomial
namespace OAI.ABC.Polar
namespace Triangular
section
variable {I J:Type} [Fintype I] {p s:ℕ}
def slot (h:Fin s) (i:I) : I × Fin s := (i,h)
variable (A:I → J → ZMod p)
def linear (x:J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  rename (slot x.2) (linForm A x.1)
variable (E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p))
def system (m:ℕ) (x:J × Fin s) : (MvPolynomial (I × Fin s) (ZMod p)) :=
  if x.2.val < m then E x else linear A x
structure PartialRetraction (D q m:ℕ) where
  L:(MvPolynomial (I × Fin s) (ZMod p)) →ₗ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p))
  one:L 1 = 1
  homog {g:(MvPolynomial (I × Fin s) (ZMod p))} {n:ℕ} (hg:IsWeightedHomogeneous (genWeight p) g n) :
    IsWeightedHomogeneous (genWeight p) (L g) n
  intertwines (x:J × Fin s) {g:(MvPolynomial (I × Fin s) (ZMod p))} {n:ℕ}
      (hg:IsWeightedHomogeneous (genWeight p) g n)
      (hD:genWeight p x+n ≤ D) :
    L (system A E m x*g) = X x*L g
  kill (x:I × Fin s) (hx:x.2.val < m) (g:(MvPolynomial (I × Fin s) (ZMod p))) :
    L (X x^genCap p q x*g) = 0
lemma start [Fintype J] [DecidableEq J]
    {b:J → I → ZMod p}
    (hb : ∀ j k, ∑ i,b j i*A i k = if j = k then 1 else 0)
    (D q:ℕ) :
    Nonempty (PartialRetraction A E D q 0) := by
  let y (x:I × Fin s) : (MvPolynomial (J × Fin s) (ZMod p)) := ∑ j,b j x.1 • X (j,x.2)
  let φ:(MvPolynomial (I × Fin s) (ZMod p)) →ₐ[ZMod p] (MvPolynomial (J × Fin s) (ZMod p)) := aeval y
  have hφ (x:J × Fin s) : φ (linear A x) = X x := by
    rcases x with ⟨k,h⟩
    have hb' (j:J) : ∑ i,A i k*b j i = if j = k then 1 else 0 := by
      rw [← hb]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [linear,linForm,φ,map_sum,map_smul,rename_X,aeval_X,y,slot,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul,hb',ite_smul]
  refine ⟨⟨φ.toLinearMap,φ.map_one, ?_, ?_, ?_⟩⟩
  · intro g n hg
    apply Homogeneous.aeval hg
    intro i
    exact IsWeightedHomogeneous.sum _ _ _ fun _ _ =>
      Homogeneous.smul (isWeightedHomogeneous_X ..) _
  · intro x g n _ _
    change φ (_*g) = X x*φ g
    rw [system,if_neg (Nat.not_lt_zero _),map_mul,hφ]
  · intro x hx
    exact absurd hx (Nat.not_lt_zero _)
end
section
variable {I J:Type} {p s:ℕ}
variable (A:I → J → ZMod p)
variable (E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p))
section
variable [Fact p.Prime]
lemma outside_X (h:Fin s) (x:I × Fin s) (hx:x.2 ≠ h) :
    X x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  rw [X_mem_supported]
  rintro ⟨i,rfl⟩
  exact hx rfl
end
end
section
variable {I J:Type} [Fintype I] {p s:ℕ}
variable (A:I → J → ZMod p)
variable (E:J × Fin s → MvPolynomial (I × Fin s) (ZMod p))
section
variable [Fact p.Prime]
lemma outside_system
    (hE : ∀ x,IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h:Fin s) (x:J × Fin s) (hx:x.2 ≠ h) :
    system A E h.val x ∈ supported (ZMod p) (Set.range (slot h))ᶜ := by
  unfold system
  split
  · rename_i hlt
    have hw (i:I) : genWeight p x < genWeight p (slot h i) :=
      Nat.pow_lt_pow_right (Fact.out (p := p.Prime)).one_lt hlt
    apply supported_of_high_vars _ (hE x)
    · rintro _ ⟨i,rfl⟩; exact (hw i).le
    · rintro _ ⟨i,rfl⟩ heq; exact absurd heq (hw i).ne
    · intro; exact pow_pos (Fact.out (p := p.Prime)).pos _
  · simp only [linear,linForm,map_sum,map_smul,rename_X]
    exact sum_mem fun i _ => (supported _ _).smul_mem (outside_X h (slot x.2 i) hx) _
lemma step {D q:ℕ}
    (hE : ∀ x,IsWeightedHomogeneous (genWeight p) (E x) (genWeight p x))
    (h:Fin s) (r:PartialRetraction A E D q h.val)
    (op:SlotOp (slot h) (genWeight p) (p^h.val)
      A (fun j => E (j,h)) D (q*p^(s - 1 - h.val))) :
    Nonempty (PartialRetraction A E D q (h.val+1)) := by
  refine ⟨⟨r.L ∘ₗ op.F, ?_, ?_, ?_, ?_⟩⟩
  · rw [LinearMap.comp_apply,op.one,r.one]
  · exact fun hg => r.homog (op.homog hg)
  · intro x g n hg hD
    suffices op.F (system A E (h.val+1) x*g) = system A E h.val x*op.F g from by
      rw [LinearMap.comp_apply,LinearMap.comp_apply,this,
        r.intertwines x (op.homog hg) hD]
    by_cases hx:x.2 = h
    · rcases x with ⟨j,h'⟩
      change h' = h at hx
      subst h'
      rw [system,if_pos (Nat.lt_succ_self _),system,if_neg (Nat.lt_irrefl _)]
      exact op.intertwines j hg hD
    · have hiff:x.2.val < h.val+1 ↔ x.2.val < h.val := by omega
      have heq:system A E (h.val+1) x = system A E h.val x := by
        simp only [system,hiff]
      rw [heq]
      exact op.outside (outside_system A E hE h x hx) g
  · intro x hx g
    rw [LinearMap.comp_apply]
    by_cases hxe:x.2 = h
    · rcases x with ⟨i,h'⟩
      change h' = h at hxe
      subst h'
      change r.L (op.F (X (slot h i)^(q*_)*g)) = 0
      rw [op.kill i g,map_zero]
    · rw [op.outside (pow_mem (outside_X h x hxe) _)]
      exact r.kill x (by omega) _
end
lemma finish {D q:ℕ} (r:PartialRetraction A E D q s) :
    Nonempty (TriRetraction E D q) := by
  refine ⟨⟨r.L,r.one,r.homog, ?_,fun x => r.kill x x.2.isLt⟩⟩
  intro x g n hg hD
  simpa only [system,if_pos x.2.isLt] using r.intertwines x hg hD
end
end Triangular
lemma triRetraction_theorem:TriRetractionStatement := by
  intro I J _ _ _ p s d q D _ A b E hb hE hA r hD
  have build (m:ℕ) (hm:m ≤ s) :
      Nonempty (Triangular.PartialRetraction A E D q m) := by
    induction m with
    | zero => exact Triangular.start A E hb D q
    | succ m ih =>
      obtain ⟨r'⟩ := ih (by omega)
      let h:Fin s := ⟨m,hm⟩
      have hd:D/p^h.val/p^(s - 1 - h.val) ≤ d := by
        rw [Nat.div_div_eq_div_mul, ← pow_add,Nat.add_sub_of_le
          (show h.val ≤ s - 1 by omega)]
        exact hD
      obtain ⟨rh⟩ := r.dilate hb _ hd
      have hι:Function.Injective (Triangular.slot (I := I) h) :=
        fun _ _ he => congrArg Prod.fst he
      have hp := (Fact.out (p := p.Prime)).pos
      have hw : ∀ x:I × Fin s,0 < genWeight p x := fun _ => pow_pos hp _
      obtain ⟨op⟩ := slotOp_nonempty hι hw (pow_pos hp h.val) (fun _ => rfl)
        (fun j => hE (j,h)) (fun i j => hA i j h) rh
      exact Triangular.step A E hE h r' op
  obtain ⟨r'⟩ := build s le_rfl
  exact Triangular.finish A E r'
end OAI.ABC.Polar
end
namespace OAI.ABC.Polar
open Fintype Filter
def LineRetractionStatement:Prop :=
  ∀ {I J:Type} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq J]
    {A:I → J → ℤ},Moments A →
    ∀ {q:ℕ},2 ≤ q →
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      (∃ b:J → I → ZMod p, ∀ j l,
        ∑ i,b j i*(A i l:ZMod p) = if j = l then 1 else 0) ∧
      Nonempty (LineRetraction (fun i j ↦ (A i j:ZMod p)) (card I*q/10000) q)
end OAI.ABC.Polar
namespace OAI.ABC.Polar.Cube
variable {I J M:Type*}
def Pure [Zero M] (d:ℕ) (v:Finset I → M) : Prop :=
  ∀ s,s.card ≠ d → v s = 0
variable [DecidableEq I] [AddCommGroup M]
def lower (i:I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then 0 else v (insert i s)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp
def raise (i:I) : (Finset I → M) →+ (Finset I → M) where
  toFun v s := if i ∈ s then v (s.erase i) else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp
lemma lower_apply (i:I) (v:Finset I → M) (s) :
    lower i v s = if i ∈ s then 0 else v (insert i s) :=
  rfl
lemma raise_apply (i:I) (v:Finset I → M) (s) :
    raise i v s = if i ∈ s then v (s.erase i) else 0 :=
  rfl
lemma lower_comm (i k:I) (v:Finset I → M) :
    lower i (lower k v) = lower k (lower i v) := by
  by_cases he:i = k
  · subst k; rfl
  ext s
  by_cases hi:i ∈ s <;> by_cases hk:k ∈ s <;>
    simp [lower_apply,hi,hk,he,Ne.symm he,Finset.insert_comm]
lemma lower_raise_comm {i k:I} (h:i ≠ k) (v:Finset I → M) :
    lower i (raise k v) = raise k (lower i v) := by
  ext s
  by_cases hi:i ∈ s <;> by_cases hk:k ∈ s <;>
    simp [lower_apply,raise_apply,hi,hk,h,h.symm,Finset.mem_erase,
      Finset.erase_insert_of_ne h]
lemma commutator (i:I) (v:Finset I → M) (s:Finset I) :
    lower i (raise i v) s - raise i (lower i v) s =
    (if i ∈ s then (-1:ℤ) else 1) • v s := by
  by_cases hi:i ∈ s
  · simp [lower_apply,raise_apply,hi,Finset.insert_erase hi]
  · simp [lower_apply,raise_apply,hi,Finset.erase_insert hi]
variable [Fintype I]
def down (A:I → J → ℤ) (j:J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i,A i j • lower i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,Finset.sum_add_distrib]
def up (A:I → J → ℤ) (j:J) : (Finset I → M) →+ (Finset I → M) where
  toFun v := ∑ i,A i j • raise i v
  map_zero' := by simp
  map_add' := by intros; simp [smul_add,Finset.sum_add_distrib]
variable (A:I → J → ℤ)
lemma down_apply (j:J) (v:Finset I → M) :
    down A j v = ∑ i,A i j • lower i v := rfl
lemma up_apply (j:J) (v:Finset I → M) :
    up A j v = ∑ i,A i j • raise i v := rfl
lemma down_apply_apply (j:J) (v:Finset I → M) (s:Finset I) :
    down A j v s = ∑ i,A i j • (if i ∈ s then 0 else v (insert i s)) := by
  simp [down_apply,Finset.sum_apply,lower_apply]
lemma up_apply_apply (j:J) (v:Finset I → M) (s:Finset I) :
    up A j v s = ∑ i,A i j • (if i ∈ s then v (s.erase i) else 0) := by
  simp [up_apply,Finset.sum_apply,raise_apply]
lemma map_down {N H:Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f:H) (j:J) (v:Finset I → M) (s:Finset I) :
    f (down A j v s) = down A j (fun t ↦ f (v t)) s := by
  simp [down_apply_apply,apply_ite f]
lemma map_up {N H:Type*} [AddCommGroup N] [FunLike H M N] [AddMonoidHomClass H M N]
    (f:H) (j:J) (v:Finset I → M) (s:Finset I) :
    f (up A j v s) = up A j (fun t ↦ f (v t)) s := by
  simp [up_apply_apply]
lemma down_congr (j:J) (s:Finset I) {v w:Finset I → M}
    (h : ∀ t,t.card = s.card+1 → v t = w t) :
    down A j v s = down A j w s := by
  rw [down_apply_apply,down_apply_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split
  · rfl
  · rename_i hi
    rw [h _ (Finset.card_insert_of_notMem hi)]
lemma down_zero (j:J) (s:Finset I) {v:Finset I → M}
    (h : ∀ t,t.card = s.card+1 → v t = 0) :
    down A j v s = 0 := by
  rw [down_congr A j s (w := 0) h,map_zero,Pi.zero_apply]
lemma pure_down {d:ℕ} (j:J) {v:Finset I → M} (h:Pure (d+1) v) :
    Pure d (down A j v) :=
  fun s hs ↦ down_zero A j s fun t ht ↦ h t (by omega)
lemma pure_up {d:ℕ} (j:J) {v:Finset I → M} (h:Pure d v) :
    Pure (d+1) (up A j v) := by
  intro s hs
  rw [up_apply_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i hi
    have hcard := Finset.card_erase_add_one hi
    rw [h _ (by omega),smul_zero]
  · exact smul_zero _
lemma down_comm (j l:J) (v:Finset I → M) :
    down A j (down A l v) = down A l (down A j v) := by
  simp only [down_apply,map_sum,map_zsmul,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lower_comm,smul_comm]
lemma down_raise (j:J) (i:I) (v:Finset I → M) (s:Finset I) :
    down A j (raise i v) s - raise i (down A j v) s =
      A i j • (if i ∈ s then (-1:ℤ) else 1) • v s := by
  simp only [down_apply,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← smul_sub,commutator]
  · intro k _ hk
    rw [lower_raise_comm hk,sub_self]
lemma down_up (j l:J) (v:Finset I → M) (s:Finset I) :
    down A j (up A l v) s - up A l (down A j v) s =
      ∑ i,A i l • A i j • (if i ∈ s then (-1:ℤ) else 1) • v s := by
  simp only [up_apply,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub,down_raise]
end OAI.ABC.Polar.Cube
namespace OAI.ABC.Polar.Cube
open Fintype
variable {I J:Type*} [Fintype I] [DecidableEq I]
private lemma raise_adjoint (i:I) (v w:Finset I → ℝ) :
    v ⬝ᵥ raise i w = lower i v ⬝ᵥ w := by
  simp only [dotProduct,raise_apply,lower_apply,ite_mul,mul_ite,mul_zero,zero_mul]
  rw [Finset.sum_ite,Finset.sum_ite,Finset.sum_const_zero,Finset.sum_const_zero,
    add_zero,zero_add]
  refine Finset.sum_bij' (fun s _ ↦ s.erase i) (fun s _ ↦ insert i s)
    (by simp) (by simp) ?_ ?_ ?_
  · exact fun _ hs ↦ Finset.insert_erase (Finset.mem_filter.mp hs).2
  · exact fun _ hs ↦ Finset.erase_insert (Finset.mem_filter.mp hs).2
  · intro s hs
    rw [Finset.insert_erase (Finset.mem_filter.mp hs).2]
variable (A:I → J → ℤ)
private lemma up_adjoint (j:J) (v w:Finset I → ℝ) :
    v ⬝ᵥ up A j w = down A j v ⬝ᵥ w := by
  simp only [up_apply,down_apply,dotProduct_sum,sum_dotProduct,dotProduct_smul,
    smul_dotProduct,raise_adjoint]
variable [Fintype J]
private noncomputable def Q (s:Finset I) (v:J → ℝ) : ℝ :=
  ∑ i,(if i ∈ s then (-1:ℤ) else 1) • (∑ j,(A i j:ℝ)*v j)^2
private lemma Q_zero (s:Finset I) : Q A s 0 = 0 := by simp [Q]
private lemma sum_Q (y:J → Finset I → ℝ) :
    ∑ s,Q A s (fun j ↦ y j s) =
      ∑ j, ∑ l,y j ⬝ᵥ (down A j (up A l (y l)) - up A l (down A j (y l))) := by
  unfold dotProduct
  simp only [Pi.sub_apply,down_up]
  simp_rw [Finset.mul_sum]
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  conv => rhs; arg 2; ext; rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  unfold Q
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [pow_two,Finset.sum_mul_sum,Finset.smul_sum,zsmul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl
private lemma laplacian (y:J → Finset I → ℝ)
    (hc : ∀ j l,down A j (y l) = down A l (y j)) :
    ∑ j,y j ⬝ᵥ down A j (∑ l,up A l (y l)) =
      (∑ s,Q A s (fun j ↦ y j s)) +
      ∑ j, ∑ l,down A l (y j) ⬝ᵥ down A l (y j) := by
  rw [sum_Q]
  simp only [map_sum,dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [dotProduct_sub,up_adjoint,hc j l,sub_add_cancel]
private lemma Q_pos [Nonempty I] (h:Moments A) (s:Finset I)
    (hs:100*s.card ≤ card I) (v:J → ℝ) (hv:v ≠ 0) :
    0 < Q A s v := by
  let b := ∑ j,v j^2
  let x i := ∑ j,(A i j:ℝ)*v j
  have hb:0 < b := by
    obtain ⟨j,hj⟩ : ∃ j,v j ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j,Finset.mem_univ j,sq_pos_of_ne_zero hj⟩
  have hsum :
      (10*b * ∑ i,x i^2) - (∑ i,x i^4) -
        (∑ i,if i ∈ s then 100*b^2 else (0:ℝ)) ≤
      10*b*Q A s v := by
    change _ ≤ 10*b * ∑ i,(if i ∈ s then (-1:ℤ) else 1) • x i^2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    conv => rhs; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split
    · rw [neg_smul,one_smul]
      linear_combination sq_nonneg (10*b - x i^2)
    · rw [one_smul]
      linear_combination sq_nonneg (x i^2)
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,show (∑ i,x i^2) = card I*b from h.second v] at hsum
  have hcard:100*(s.card:ℝ) ≤ card I := by exact_mod_cast hs
  have h4:(∑ i,x i^4) ≤ 3*(card I:ℝ)*b^2 := h.fourth v
  apply pos_of_mul_pos_right _ (show 0 ≤ 10*b by positivity)
  have hp:0 < 6*(card I:ℝ)*b^2 := by positivity
  linear_combination hsum+h4+b^2*hcard+hp
lemma harmonic [Nonempty I] (h:Moments A) {d:ℕ} (hd:100*d ≤ card I)
    (y:J → Finset I → ℝ) (hy : ∀ j,Pure d (y j))
    (hc : ∀ j l,down A j (y l) = down A l (y j))
    (hz : ∀ j,down A j (∑ l,up A l (y l)) = 0) : y = 0 := by
  let z (s:Finset I) : J → ℝ := fun j ↦ y j s
  have pos (s) (hs:z s ≠ 0) : 0 < Q A s (z s) := by
    have hs':s.card = d := by
      by_contra hne
      exact hs (funext fun j ↦ hy j s hne)
    exact Q_pos A h s (hs'.symm ▸ hd) (z s) hs
  have nn (s) : 0 ≤ Q A s (z s) := by
    by_cases hs:z s = 0
    · rw [hs,Q_zero]
    · exact (pos s hs).le
  funext j s
  by_contra hne
  have hpos:0 < ∑ t,Q A t (z t) := Finset.sum_pos' (fun t _ ↦ nn t)
    ⟨s,Finset.mem_univ s,pos s (fun h0 ↦ hne (congrFun h0 j))⟩
  suffices 0 < ∑ j,y j ⬝ᵥ down A j (∑ l,up A l (y l)) by
    simp [hz] at this
  rw [laplacian A y hc]
  exact add_pos_of_pos_of_nonneg hpos (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
end OAI.ABC.Polar.Cube
namespace OAI.ABC.Polar.Cube
variable {I J M:Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
variable (A:I → J → ℤ)
private def closed [Module ℚ M] (d:ℕ) : Submodule ℚ (J → Finset I → M) where
  carrier := {y | (∀ j,Pure d (y j)) ∧ (∀ j l,down A j (y l) = down A l (y j))}
  zero_mem' := ⟨fun _ _ _ ↦ rfl,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hx j s hs,hy j s hs]
    · intro j l
      simp [hx' j l,hy' j l]
  smul_mem' := by
    rintro q y ⟨hy,hy'⟩
    refine ⟨?_, ?_⟩
    · intro j s hs
      simp [hy j s hs]
    · intro j l
      simp [map_rat_smul,hy' j l]
variable [Fintype J]
private def divergence:(J → Finset I → M) →+ (Finset I → M) where
  toFun y := ∑ l,up A l (y l)
  map_zero' := by simp
  map_add' := by intros; simp [Finset.sum_add_distrib]
private lemma pure_divergence {d:ℕ} {y:J → Finset I → M} (hy : ∀ j,Pure d (y j)) :
    Pure (d+1) (divergence A y) := by
  intro s hs
  change (∑ l,up A l (y l)) s = 0
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l _ ↦ pure_up A l (hy l) s hs
private lemma map_divergence {N:Type*} [AddCommGroup N] (f:M →+ N)
    (y:J → Finset I → M) (s:Finset I) :
    f (divergence A y s) = divergence A (fun l t ↦ f (y l t)) s := by
  simp [divergence,Finset.sum_apply,map_up]
private def lap:(J → Finset I → M) →+ (J → Finset I → M) where
  toFun y j := down A j (divergence A y)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp
variable [Module ℚ M]
private lemma closed_lap {d:ℕ} (y:J → Finset I → M) (hy:y ∈ closed A d) :
    lap A y ∈ closed A d :=
  ⟨fun j ↦ pure_down A j (pure_divergence A hy.1),fun j l ↦ down_comm A j l _⟩
variable [Nonempty I]
private lemma injective_lap (h:Moments A) {d:ℕ} (hd:100*d ≤ Fintype.card I)
    (y:J → Finset I → M) (hy:y ∈ closed A d) (hz:lap A y = 0) : y = 0 := by
  funext j s
  change y j s = 0
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  let f:M →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  let x l t := f (y l t)
  have hx:x = 0 := by
    apply harmonic A h hd
    · intro l t ht
      exact show f (y l t) = 0 from (congrArg f (hy.1 l t ht)).trans (map_zero _)
    · intro i l
      funext t
      dsimp only [x]
      rw [← map_down, ← map_down,hy.2]
    · intro i
      funext t
      change down A i (divergence A x) t = 0
      have hdiv:divergence A x = fun u ↦ f (divergence A y u) :=
        funext fun _ ↦ (map_divergence A f y _).symm
      rw [hdiv, ← map_down]
      change f (lap A y i t) = 0
      rw [hz]
      exact map_zero _
  exact (Rat.castHom ℝ).injective (by rw [map_zero]; exact congrFun (congrFun hx j) s)
lemma potential [FiniteDimensional ℚ M] (h:Moments A)
    {d:ℕ} (hd:100*d ≤ Fintype.card I)
    (y:J → Finset I → M) (hp : ∀ j,Pure d (y j))
    (hc : ∀ j l,down A j (y l) = down A l (y j)) :
    ∃ v,Pure (d+1) v ∧ ∀ j,down A j v = y j := by
  let S := closed (M := M) A d
  let T:S →ₗ[ℚ] S := (lap A).toRatLinearMap.restrict (closed_lap A)
  have hinj:Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (injective_lap A h hd x.val x.property (congrArg Subtype.val hx))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hinj ⟨y,hp,hc⟩
  exact ⟨divergence A x.val,pure_divergence A x.property.1,
    fun j ↦ congrFun (congrArg Subtype.val hx) j⟩
end OAI.ABC.Polar.Cube
namespace OAI.ABC.Polar.Cube
open MvPolynomial
variable {I J:Type*} [Fintype I] [DecidableEq I]
structure Solves {K:Type*} [CommRing K] (A:I → J → ℤ) (D:ℕ)
    (w:Finset I → MvPolynomial J K) : Prop where
  homog (s:Finset I) : (w s).IsHomogeneous s.card
  equation (j:J) (s:Finset I) (hs:s.card < D) : down A j w s = X j*w s
variable [Nonempty I] [Fintype J] {A:I → J → ℤ}
private lemma nextLayer (h:Moments A) {d:ℕ} (hd:100*d ≤ Fintype.card I)
    {w:Finset I → MvPolynomial J ℚ} (hw:Solves A d w) :
    ∃ v:Finset I → MvPolynomial J ℚ,
      (∀ s,(v s).IsHomogeneous (d+1)) ∧
      (∀ j s,s.card = d → down A j v s = X j*w s) := by
  let H := homogeneousSubmodule J ℚ (d+1)
  have:FiniteDimensional ℚ H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  let u j (s:Finset I) := if s.card = d then X j*w s else 0
  have hu j s:(u j s).IsHomogeneous (d+1) := by
    dsimp only [u]
    split
    · rename_i hs
      rw [add_comm, ← hs]
      exact (isHomogeneous_X ℚ j).mul (hw.homog s)
    · exact isHomogeneous_zero ..
  let y (j:J) (s:Finset I) : H := ⟨u j s,hu j s⟩
  have hyp (j:J) : Pure d (y j) := fun _ hs ↦ Subtype.ext (if_neg hs)
  have hy (j l:J) (s:Finset I) (hs:s.card+1 = d) :
      H.subtype (down A j (y l) s) = X l*(X j*w s) := by
    rw [map_down, ← hw.equation j s (by omega)]
    change down A j (u l) s = AddMonoidHom.mulLeft (X l) (down A j w s)
    rw [map_down]
    exact down_congr A j s fun _ ht ↦ if_pos (ht.trans hs)
  have hyc (j l:J) : down A j (y l) = down A l (y j) := by
    funext s
    by_cases hs:s.card+1 = d
    · apply H.subtype_injective
      rw [hy j l s hs,hy l j s hs,mul_left_comm]
    · rw [down_zero A j s (fun _ ht ↦ hyp l _ (ht.symm ▸ hs)),
          down_zero A l s (fun _ ht ↦ hyp j _ (ht.symm ▸ hs))]
  obtain ⟨v,_,hv⟩ := potential A h hd y hyp hyc
  refine ⟨fun s ↦ H.subtype (v s),fun s ↦ (v s).property, ?_⟩
  intro j s hs
  rw [← map_down,hv]
  exact if_pos hs
lemma recurrence_rat (h:Moments A) (D:ℕ) (hD:100*D ≤ Fintype.card I) :
    ∃ w:Finset I → MvPolynomial J ℚ,Solves A D w ∧ w ∅ = 1 := by
  induction D with
  | zero =>
    refine ⟨fun s ↦ if s.card = 0 then 1 else 0,⟨?_,by simp⟩,if_pos rfl⟩
    intro s
    split
    · rename_i hs
      rw [hs]
      exact isHomogeneous_one ..
    · exact isHomogeneous_zero ..
  | succ d ih =>
    have hd:100*d ≤ Fintype.card I := by omega
    obtain ⟨w,hw,hw0⟩ := ih hd
    obtain ⟨v,hvh,hv⟩ := nextLayer h hd hw
    let r (s:Finset I) := if s.card = d+1 then v s else w s
    refine ⟨r,⟨?_, ?_⟩,by simp [r,hw0]⟩
    · intro s
      dsimp only [r]
      split
      · rename_i hs
        rw [hs]
        exact hvh s
      · exact hw.homog s
    · intro j s hs
      rw [show r s = w s from if_neg (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | hs
      · rw [← hw.equation j s hs]
        exact down_congr A j s fun _ ht ↦ if_neg (by omega)
      · rw [← hv j s hs]
        exact down_congr A j s fun _ ht ↦ if_pos (by omega)
end OAI.ABC.Polar.Cube
namespace OAI.ABC.Polar.Cube
open MvPolynomial
variable {I J:Type*} [Fintype I] [DecidableEq I] {A:I → J → ℤ} {D:ℕ}
section
variable {K L:Type*} [CommRing K] [CommRing L] {w:Finset I → MvPolynomial J K}
private lemma Solves.scale (hw:Solves A D w) (a:K) :
    Solves A D (fun s ↦ C a*w s) where
  homog s := (hw.homog s).C_mul _
  equation j s hs := by
    have h := map_down A (AddMonoidHom.mulLeft (C a)) j w s
    rw [hw.equation j s hs] at h
    exact h.symm.trans (mul_left_comm _ _ _)
private lemma Solves.reduce (hw:Solves A D w) (f:K →+* L) :
    Solves A D (fun s ↦ map f (w s)) where
  homog s := (hw.homog s).map f
  equation j s hs := by
    rw [← map_down,hw.equation j s hs,_root_.map_mul,map_X]
private lemma Solves.reflect {f:K →+* L} (hf:Function.Injective f)
    (hw:Solves A D (fun s ↦ map f (w s))) :
    Solves A D w where
  homog s := IsHomogeneous.of_map hf (hw.homog s)
  equation j s hs := by
    apply map_injective f hf
    rw [map_down,hw.equation j s hs,_root_.map_mul,map_X]
end
private lemma clear {T:Type*} [Finite T] (w:T → MvPolynomial J ℚ) :
    ∃ d:ℤ,d ≠ 0 ∧ ∃ v:T → MvPolynomial J ℤ,
      (fun s ↦ map (algebraMap ℤ ℚ) (v s)) = (fun s ↦ C (d:ℚ)*w s) := by
  let := MvPolynomial.algebraMvPolynomial (σ := J) (R := ℤ) (S := ℚ)
  obtain ⟨⟨_,d,hd,rfl⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C (σ := J))) w
  refine ⟨d,nonZeroDivisors.ne_zero hd, ?_⟩
  have hh (s) : ∃ b,map (algebraMap ℤ ℚ) b = C (d:ℚ)*w s := by
    obtain ⟨b,hb⟩ := h s
    change algebraMap _ _ b = C d • w s at hb
    rw [Algebra.smul_def,MvPolynomial.algebraMap_def,map_C] at hb
    exact ⟨b,hb⟩
  choose v hv using hh
  exact ⟨v,funext hv⟩
open Filter
lemma recurrence_mod [Nonempty I] [Fintype J] (h:Moments A)
    (D:ℕ) (hD:100*D ≤ Fintype.card I) :
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      ∃ w:Finset I → MvPolynomial J (ZMod p),Solves A D w ∧ w ∅ = 1 := by
  obtain ⟨w,hw,hw0⟩ := recurrence_rat h D hD
  obtain ⟨d,hd,v,heq⟩ := clear w
  have hinj:Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  have hv:Solves A D v := by
    apply Solves.reflect hinj
    rw [heq]
    exact hw.scale d
  have hv0:v ∅ = C d := by
    apply map_injective _ hinj
    rw [map_C]
    exact (congrFun heq ∅).trans (by rw [hw0,mul_one]; rfl)
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp
  intro _
  have hdp:(d:ZMod p) ≠ 0 := by
    intro hz
    have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz)
    rw [Int.natAbs_natCast] at hdiv
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdiv).not_gt hp
  refine ⟨_,(hv.reduce (algebraMap ℤ (ZMod p))).scale (d:ZMod p)⁻¹, ?_⟩
  rw [hv0,map_C, ← _root_.map_mul]
  change C ((d:ZMod p)⁻¹*(d:ZMod p)) = _
  simp [hdp]
end OAI.ABC.Polar.Cube
namespace OAI.ABC.Polar.Cube
open MvPolynomial
section
variable {I J K:Type*} [Fintype I] [CommRing K]
private def val (w:Finset I → MvPolynomial J K) (m:I →₀ ℕ) : MvPolynomial J K :=
  if ∀ i,m i ≤ 1 then w m.support else 0
private def extend (w:Finset I → MvPolynomial J K) :
    MvPolynomial I K →ₗ[K] MvPolynomial J K :=
  (basisMonomials I K).constr K (val w)
section Basis
variable (w:Finset I → MvPolynomial J K)
private lemma extend_monomial (m:I →₀ ℕ) (a:K) :
    extend w (monomial m a) = a • val w m := by
  have he:monomial m a = a • basisMonomials I K m := by
    rw [coe_basisMonomials,smul_monomial,smul_eq_mul,mul_one]
  rw [he,map_smul,extend,Module.Basis.constr_basis]
private lemma extend_one:extend w 1 = w ∅ := by
  rw [show (1:MvPolynomial I K) = monomial 0 1 from rfl,extend_monomial]
  simp [val]
private lemma extend_kill (i:I) (g:MvPolynomial I K) :
    extend w (X i^2*g) = 0 := by
  induction g using induction_on' with
  | add p q hp hq => rw [mul_add,map_add,hp,hq,add_zero]
  | monomial m a =>
    have h : ¬ ∀ j,(m+Finsupp.single i 2:I →₀ ℕ) j ≤ 1 := by
      intro h
      specialize h i
      simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h
      omega
    rw [mul_comm, ← monomial_add_single,extend_monomial,val,if_neg h,smul_zero]
variable [DecidableEq I]
private lemma val_succ (i:I) (m:I →₀ ℕ) :
    val w (m+Finsupp.single i 1) = if ∀ k,m k ≤ 1 then
      (if i ∈ m.support then 0 else w (insert i m.support)) else 0 := by
  have h:(∀ k,(m+Finsupp.single i 1:I →₀ ℕ) k ≤ 1) ↔ (∀ k,m k ≤ 1) ∧ i ∉ m.support := by
    simp only [Finsupp.add_apply,Finsupp.mem_support_iff,not_not]
    constructor
    · intro h
      refine ⟨fun k ↦ le_trans (Nat.le_add_right ..) (h k), ?_⟩
      simpa using h i
    · rintro ⟨h,hi⟩ k
      by_cases hik:i = k
      · subst k; simp [hi]
      · simpa [Finsupp.single_apply,hik] using h k
  simp only [val,h,ite_and]
  rw [Finsupp.support_add_eq_union,Finsupp.support_single _ one_ne_zero]
  simp
end Basis
end
section
variable {I J K:Type*} [CommRing K]
private lemma card_eq {m:I →₀ ℕ} (hm : ∀ i,m i ≤ 1) :
    m.support.card = Finsupp.weight (fun _ ↦ (1:ℕ)) m := by
  rw [Finsupp.weight_apply,Finsupp.sum,Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have h:m i = 1 := le_antisymm (hm i)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  rw [h,one_smul]
end
section
variable {I J K:Type*} [Fintype I] [CommRing K]
variable [DecidableEq I] {A:I → J → ℤ} {D:ℕ} {w:Finset I → MvPolynomial J K}
private lemma extend_homog (hw:Solves A D w) {g:MvPolynomial I K} {d:ℕ}
    (hg:IsWeightedHomogeneous (fun _ ↦ 1) g d) :
    IsWeightedHomogeneous (fun _ ↦ 1) (extend w g) d := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero ..
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial m a hm =>
    rw [extend_monomial]
    apply Homogeneous.smul
    unfold val
    split
    · rename_i hs
      rw [← hm, ← card_eq hs]
      exact hw.homog _
    · exact isWeightedHomogeneous_zero ..
private lemma val_equation (hw:Solves A D w) (j:J) (m:I →₀ ℕ)
    (hm:Finsupp.weight (fun _ ↦ (1:ℕ)) m < D) :
    ∑ i,A i j • val w (m+Finsupp.single i 1) = X j*val w m := by
  simp only [val_succ]
  conv => rhs; unfold val
  by_cases hs : ∀ i,m i ≤ 1
  · simp only [if_pos hs]
    rw [← down_apply_apply,hw.equation j _ (by rwa [card_eq hs])]
  · simp only [if_neg hs,smul_zero,mul_zero,Finset.sum_const_zero]
private lemma extend_intertwines (hw:Solves A D w)
    (j:J) {g:MvPolynomial I K} {d:ℕ}
    (hg:IsWeightedHomogeneous (fun _ ↦ 1) g d)
    (hd:1+d ≤ D) :
    extend w (linForm (fun i j ↦ (A i j:K)) j*g) = X j*extend w g := by
  induction hg using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [mul_add,map_add,hp,hq,map_add,mul_add]
  | monomial m a hm =>
    rw [linForm,Finset.sum_mul,map_sum]
    rw [extend_monomial,mul_smul_comm, ← val_equation hw j m (by omega),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mul_assoc,map_smul,Int.cast_smul_eq_zsmul,smul_comm a,
      mul_comm, ← pow_one (X i:MvPolynomial I K), ← monomial_add_single,
      extend_monomial]
lemma square (hw:Solves A D w) (hw0:w ∅ = 1) :
    Nonempty (LineRetraction (fun i j ↦ (A i j:K)) D 2) :=
  ⟨{ L := extend w
     one := (extend_one w).trans hw0
     homog := extend_homog hw
     intertwines := extend_intertwines hw
     kill := extend_kill w }⟩
end
end OAI.ABC.Polar.Cube
namespace OAI.ABC.Polar
private lemma sum_pow_mem {T R:Type*} [CommSemiring R] (I:Ideal R)
    (x:T → R) (hx : ∀ t,x t^2 ∈ I) (s:Finset T) :
    (∑ t ∈ s,x t)^(s.card+1) ∈ I := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht,Finset.card_insert_of_notMem ht]
    exact I.add_pow_mem_of_pow_mem_of_le (hx t) ih (by omega)
private def annihilator {R S:Type*} [CommSemiring R] [AddCommMonoid S]
    (L:R →+ S) : Ideal R where
  carrier := {x | ∀ y,L (x*y) = 0}
  zero_mem' y := by rw [zero_mul,map_zero]
  add_mem' := by
    intro x x' hx hx' y
    rw [add_mul,map_add,hx,hx',add_zero]
  smul_mem' := by
    intro r x hx y
    rw [smul_eq_mul,mul_comm r,mul_assoc,hx]
open MvPolynomial
variable {T I J K:Type*} [Fintype T] [Fintype I] [CommSemiring K]
lemma foldRetraction (A:I → J → K) {D q:ℕ}
    (r:LineRetraction (fun i:T × I ↦ A i.2) D 2)
    (hq:q = Fintype.card T+1) :
    Nonempty (LineRetraction A D q) := by
  let Y (i:I) : MvPolynomial (T × I) K := ∑ t,X (t,i)
  have hY (i) : IsWeightedHomogeneous (fun _ ↦ (1:ℕ)) (Y i) 1 :=
    IsWeightedHomogeneous.sum _ _ _ fun t _ ↦
      isWeightedHomogeneous_X K (fun _ ↦ 1) (t,i)
  refine ⟨⟨r.L.comp (aeval Y).toLinearMap, ?_, ?_, ?_, ?_⟩⟩
  · change r.L (aeval Y 1) = _
    rw [_root_.map_one,r.one]
  · intro g d hg
    exact r.homog (Homogeneous.aeval hg hY)
  · intro j g d hg hd
    have he:aeval Y (linForm A j) = linForm (fun i:T × I ↦ A i.2) j := by
      simp only [linForm,map_sum,map_smul,aeval_X,Y,Finset.smul_sum]
      rw [Fintype.sum_prod_type_right]
    change r.L (aeval Y (linForm A j*g)) = _
    rw [map_mul (aeval Y),he]
    exact r.intertwines j (Homogeneous.aeval hg hY) hd
  · intro i g
    change r.L (aeval Y (X i^q*g)) = 0
    rw [map_mul (aeval Y),map_pow,aeval_X,hq]
    let B := annihilator r.L.toAddMonoidHom
    have hmem := sum_pow_mem B (fun t ↦ X (t,i)) (fun t ↦ r.kill (t,i)) Finset.univ
    exact hmem _
end OAI.ABC.Polar
namespace OAI.ABC.Polar
open Fintype Filter
section Inverse
variable {I J:Type*} [Fintype I] [Fintype J] {A:I → J → ℤ}
private lemma polar_aux {f:I → ℝ} {g:I → ℝ} {v w:J → ℝ} {c:ℝ}
    (hfg : ∑ i,(f i+g i)^2 = c * ∑ j,(v j+w j)^2)
    (hf : ∑ i,f i^2 = c * ∑ j,v j^2)
    (hg : ∑ i,g i^2 = c * ∑ j,w j^2) :
    ∑ i,f i*g i = c * ∑ j,v j*w j := by
  simp only [add_sq,mul_assoc,Finset.sum_add_distrib, ← Finset.mul_sum] at hfg
  linear_combination hfg/2 - hf/2 - hg/2
private lemma mixed (h:Moments A) (v w:J → ℝ) :
    ∑ i,(∑ j,(A i j:ℝ)*v j)*(∑ j,(A i j:ℝ)*w j) =
    (card I:ℝ) * ∑ j,v j*w j := by
  refine polar_aux ?_ (h.second v) (h.second w)
  simpa only [mul_add,Finset.sum_add_distrib] using h.second (fun j ↦ v j+w j)
variable [DecidableEq J]
private lemma orthogonal (h:Moments A) (j l:J) :
    ∑ i,A i j*A i l = (card I:ℤ)*if j = l then 1 else 0 := by
  apply (Int.cast_injective (α := ℝ))
  simpa [eq_comm (a := l) (b := j)] using
    mixed h (fun k ↦ if k = j then 1 else 0) (fun k ↦ if k = l then 1 else 0)
private lemma inverse [Nonempty I] (h:Moments A) (p:ℕ) [Fact p.Prime] (hp:card I < p) :
    ∃ b:J → I → ZMod p, ∀ j l,
      ∑ i,b j i*(A i l:ZMod p) = if j = l then 1 else 0 := by
  have hi:(card I:ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp
      (fun hd ↦ hp.not_ge (Nat.le_of_dvd Fintype.card_pos hd))
  refine ⟨fun j i ↦ (card I:ZMod p)⁻¹*A i j,fun j l ↦ ?_⟩
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ hi]
  simpa using congrArg (fun n:ℤ ↦ (n:ZMod p)) (orthogonal h j l)
end Inverse
lemma lineRetraction:LineRetractionStatement := by
  intro I J _ _ _ _ A h q hq
  classical
  let D := card I*q/10000
  let T := Fin (q - 1)
  have:Nonempty T := ⟨⟨0,by omega⟩⟩
  have ht:q = card T+1 := by
    rw [show card T = q - 1 from Fintype.card_fin _]
    omega
  have hD:100*D ≤ card (T × I) := by
    rw [card_prod]
    have hq':q ≤ card T*2 := by omega
    have hb:card I*q ≤ card T*card I*2 :=
      calc
        _ ≤ card I*(card T*2) := Nat.mul_le_mul_left _ hq'
        _ = _ := by ac_rfl
    unfold D
    omega
  filter_upwards [Cube.recurrence_mod h.replicate D hD,
    eventually_gt_atTop (card I)] with p hp hi
  intro _
  refine ⟨inverse h p hi, ?_⟩
  obtain ⟨w,hw,hw0⟩ := hp
  obtain ⟨r⟩ := Cube.square hw hw0
  exact foldRetraction _ r ht
end OAI.ABC.Polar
namespace OAI.ABC.Polar
open OAI.ABC.Witt Filter Fintype
lemma polar:PolarStatement := by
  intro I J _ _ _ _ A s q hA hs hq
  classical
  filter_upwards [lineRetraction hA hq,eventually_gt_atTop (card I*q)] with p hp hb
  intro hp'
  let:NeZero s := ⟨hs.ne'⟩
  obtain ⟨⟨b,hb'⟩,⟨r⟩⟩ := hp
  let D := card I*q*p^(s - 1)/10000
  have hpow:0 < p^(s - 1) := pow_pos hp'.out.pos _
  have hdiv:D/p^(s - 1) ≤ card I*q/10000 := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_div_mul_right _ _ hpow]
  obtain ⟨r'⟩ := triRetraction_theorem hb' (image_isWeightedHomogeneous A)
    (image_coeff p A) r hdiv
  have hD:(D:ℝ) < (p:ℝ)^s := by
    have h:D < p^s :=
      calc D ≤ card I*q*p^(s - 1) := Nat.div_le_self _ _
           _ < p*p^(s - 1) := Nat.mul_lt_mul_of_pos_right hb hpow
           _ = p^s := by rw [← pow_succ',Nat.sub_add_cancel hs]
    exact_mod_cast h
  have hdeg (f:WP J s (ZMod p))
      (h:Deg (wt p) ((card I:ℝ)*q*(p:ℝ)^(s - 1)/10000) f) :
      Deg (wt p) D f := by
    intro m hm
    have := (le_div_iff₀ (by norm_num:(0:ℝ) < 10000)).mp (h m hm)
    rw [weight_wt] at this ⊢
    rw [Nat.cast_le,Nat.le_div_iff_mul_le (by decide:0 < 10000)]
    exact_mod_cast this
  exact ⟨{
    T := transfer r' hD
    one := transfer_one r' hD
    deg := transfer_axis r' hD
    jet := fun hf hg h => jet_transfer r' hD (hdeg _ hf) (hdeg _ hg) h
  }⟩
end OAI.ABC.Polar
namespace FermatCatalanBlocks.Column.Joint
open OAI.ABC OAI.ABC.Witt OAI.ABC.Polar Filter
open scoped Classical
section
variable {p s d n L M Q B q t:ℕ} [Fact p.Prime] [NeZero s]
  {α δ H I σ:Type} [Fintype σ]
abbrev MapAt (A:Fin n → σ → ℤ) (p s q:ℕ) [Fact p.Prime] :=
  Polarization A p s ((n:ℝ)*q*(p:ℝ)^(s-1)/10000) ((s:ℝ)*q*(p:ℝ)^(s-1))
def mixAxes (A:Fin n → σ → ℤ) (z:I → σ → ℤ) (i:I) (j:Fin n) :=
  ∑ x,A j x*z i x
end
end FermatCatalanBlocks.Column.Joint
section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.Transcendence.Arith
section
variable (K:Type*) [Field K] [NumberField K]
abbrev FinPlace := HeightOneSpectrum (𝓞 K)
inductive Place where
| inf (v:InfinitePlace K)
| fin (v:FinPlace K)
variable {K}
section
variable {L:Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v:FinPlace K)
def resPrime:Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ),Nat.absNorm_under_prime _⟩
lemma intCast_mem (n:ℤ) : (n:𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val:ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n:ℕ) : (n:𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast,v.intCast_mem,Int.natCast_dvd_natCast]
lemma prime_mem_iff (n:ℕ) (hn:n.Prime) :
    (n:𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem,Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int:v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val:ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
abbrev place:Place K := .fin v
def e:ℕ := v.asIdeal.ramificationIdx ℤ
def f:ℕ := v.asIdeal.inertiaDeg ℤ
def deg:ℕ := v.e*v.f
lemma e_pos:0 < v.e := by
  let:AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos:0 < v.f := by
  let:AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos:0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
def mathlib:FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq:Ideal.absNorm v.asIdeal = v.resPrime.val^v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x^(v.deg:ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
def abv:AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x^(v.deg:ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r:ℝ => r^(v.deg:ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h,inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean:IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg (x:K) : v.abv x^v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
end FinPlace
end
end
section
variable (K:Type*) [Field K] [NumberField K]
variable {K}
section
variable {L:Type*} [Field L] [NumberField L]
namespace Place
variable (v:Place K)
def abv:AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
def deg:ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
def base:Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
def IsInf:Prop := v.base = none
def weight:ℝ := v.deg/(Module.finrank ℚ K:ℝ)
section
variable (w:InfinitePlace K) (z:FinPlace K)
@[simp] lemma abv_inf:(inf w).abv = w.val := rfl
@[simp] lemma abv_fin:(fin z).abv = z.abv := rfl
end
end Place
end
end
section
variable (K:Type*) [Field K]
variable {K}
section
variable {L:Type*} [Field L] [NumberField L]
variable {p:ℕ}
namespace Place
variable (v:Place K)
section
variable (w:InfinitePlace K) (z:FinPlace K)
@[simp] lemma deg_inf:(inf w).deg = w.mult := rfl
@[simp] lemma deg_fin:(fin z).deg = z.deg := rfl
end
end Place
end
end
section
variable (K:Type*) [Field K] [NumberField K]
variable {K}
section
variable {L:Type*} [Field L] [NumberField L]
variable {p:ℕ}
namespace Place
variable (v:Place K)
section
variable (w:InfinitePlace K) (z:FinPlace K)
@[simp] lemma base_inf:(inf w).base = none := rfl
@[simp] lemma base_fin:(fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf:(inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
end
end Place
end
end
section
variable (K:Type*) [Field K]
variable {K}
section
variable {L:Type*} [Field L] [NumberField L]
variable {p:ℕ}
namespace Place
variable (v:Place K)
section
variable (w:InfinitePlace K) (z:FinPlace K)
@[simp] lemma _root_.OAI.Transcendence.Arith.FinPlace.place_eq:z.place = fin z := rfl
end
end Place
end
end
section
variable (K:Type*) [Field K] [NumberField K]
variable {K}
section
variable {L:Type*} [Field L] [NumberField L]
variable {p:ℕ}
namespace Place
variable (v:Place K)
lemma deg_pos:0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos:0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have:0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
end Place
lemma FinPlace.abv_lt_one_iff (v:FinPlace K) (x:𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne',v.abv_pow_deg,mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
end
end
end OAI.Transcendence.Arith
end
namespace OAI.Transcendence.Tensor
structure Layout (S X:Type) where
  rel:S → X → X → Prop
  equivalence (s:S) : Equivalence (rel s)
  separate : ∀ {x y},(∀ s,rel s x y) → x = y
  glue : ∀ (_:X) (f:S → X), ∃ x, ∀ s,rel s x (f s)
variable {S S' X Y Z I K:Type}
namespace Layout
@[simp]
lemma refl (L:Layout S X) (s:S) (x:X) : L.rel s x x :=
  (L.equivalence s).refl x
lemma symm (L:Layout S X) {s:S} {x y:X} (h:L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h
lemma trans (L:Layout S X) {s:S} {x y z:X}
    (h:L.rel s x y) (k:L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k
def atom (s:S) (X:Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl,fun h e => (h e).symm,fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_,fun _ e => congrArg f e.symm⟩
def prod (L:Layout S X) (M:Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1,M.refl s a.2⟩,
      fun h => ⟨L.symm h.1,M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1,M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y),fun s => ⟨hx s,hy s⟩⟩
def map (L:Layout S X) (f:S → S') : Layout S' X where
  rel t x y := ∀ s,f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y,fun t s e => e ▸ hy s⟩
variable (L:Layout S X) (M:Layout S Y)
def supp:Set S := {s | ∃ x y, ¬ L.rel s x y}
lemma rel_of_notMem {s:S} (h:s ∉ L.supp) (x y:X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩
def At (s:S) (f:X → K) : Prop :=
  ∀ x y,L.rel s x y → f x = f y
def Pure [CommMonoid K] (T:X → K) : Prop :=
  ∃ (s:Finset S) (c:K) (f:S → X → K),
    (∀ i,L.At i (f i)) ∧ ∀ x,T x = c * ∏ i ∈ s,f i x
end Layout
def tmul [Mul K] (T:X → K) (U:Y → K) : X × Y → K :=
  fun p => T p.1*U p.2
def tpi [Fintype I] {A:I → Type} [CommMonoid K]
    (T : ∀ i,A i → K) : (∀ i,A i) → K :=
  fun x => ∏ i,T i (x i)
@[simp] lemma tmul_apply [Mul K] (T:X → K) (U:Y → K) (p:X × Y) :
    tmul T U p = T p.1*U p.2 := rfl
@[simp] lemma tpi_apply [Fintype I] {A:I → Type} [CommMonoid K]
    (T : ∀ i,A i → K) (x : ∀ i,A i) :
    tpi T x = ∏ i,T i (x i) := rfl
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor
abbrev Plane := EuclideanSpace ℝ (Fin 2)
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical
def width (S:Finset Plane) : ℝ :=
  if h:S.Nonempty then Real.sqrt (2*Real.pi) *
    (∫ g,S.sup' h (fun x => ⟪g,x⟫) ∂stdGaussian Plane)
  else 0
end OAI.Transcendence.Tensor.Flat
namespace OAI.ERH
open OAI.Transcendence.Tensor
open scoped Classical
def logBot (x:ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x
def expBot (x:WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x
def scaleBot (a:ℝ) (x:WithBot ℝ) : WithBot ℝ := x.map (a * ·)
def soft {I:Type*} [Fintype I] (w:ℝ) (c:I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i,expBot (scaleBot w⁻¹ (c i))))
def IsBlock {S X K:Type} [Zero K] {I:Type*} (s:Finset S)
    (L:Layout S X) (T:I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y,L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j
structure FlexPrice (S:Type) {K:Type} [Field K] (v:AbsoluteValue K ℝ) where
  val {X:Type} [Finite X] (L:Layout S X) (T:X → K) : WithBot ℝ
  ultra:IsNonarchimedean v
  val_eq_bot {X:Type} [Finite X] {L:Layout S X} {T:X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y:Type} [Finite X] [Finite Y]
      (L:Layout S X) (M:Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T+val M U
  val_smul {X:Type} [Finite X] (L:Layout S X) (c:K) (T) :
    val L (c • T) = logBot (v c)+val L T
  mono_kernel {X Y:Type} [Fintype X] [Finite Y]
      {L:Layout S X} {M:Layout S Y} {T U}
      {f:X × Y → K} (hf:(L.prod M).Pure f) (hi : ∀ i,v (f i) ≤ 1)
      (h : ∀ y,U y = ∑ x,T x*f (x,y)) :
    val M U ≤ val L T
structure Price {S K:Type} [Field K] (W:Finset S → ℝ) (v:AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s:Finset S) (hs:s.Nonempty) : 0 ≤ W s
  width_singleton (a:S) : W {a} = 0
  direct {X I:Type} [Finite X] [Fintype I] {s:Finset S} {L:Layout S X}
      {T:I → X → K} (hs:s.Nonempty) (hL:L.supp ⊆ s) (hT:IsBlock s L T) :
    val L (∑ i,T i) = soft (W s) (fun i => val L (T i))
def FlexPrice.real {S K X:Type} [Field K] {v:AbsoluteValue K ℝ}
    (P:FlexPrice S v) [Finite X] (L:Layout S X) (T:X → K) : ℝ :=
  (P.val L T).unbotD 0
def trivAV (K:Type) [Field K] : AbsoluteValue K ℝ := .trivial
structure ColdPrice (K:Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X:Type} [Finite X] (L:Layout Plane X) (T) {a:ℝ} (ha:0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)
end OAI.ERH
namespace OAI.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {K:Type*} [Field K] [NumberField K]
def abv (v:Place K) : AbsoluteValue K ℝ := v.abv
def IsArch (v:Place K) : Prop := v.IsInf
def mean (f:Place K → ℝ) : ℝ := ∑ᶠ v,v.weight*f v
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
abbrev Light (f:Place K → ℝ) : Prop := Function.HasFiniteSupport f
def arch (v:Place K) (c:ℝ) : ℝ := if IsArch v then c else 0
end OAI.Transcendence.Arith.Gauge
namespace OAI.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
universe u v
variable {K:Type u} [Field K] [NumberField K]
lemma mean_place (f:Place K → ℝ) :
    mean f = ∑ᶠ w,w.weight*f w := rfl
end OAI.Transcendence.Arith.Gauge
namespace OAI.ABC
open NumberField
open OAI.Transcendence.Arith
structure LooseProbeData (K:Type) [Field K] [NumberField K] (σ:Scale)
    (Label:Type := Fin σ.N) where
  Row:Type
  Col:Type
  Alt:Type
  [rowFin:Fintype Row]
  [colFin:Fintype Col]
  [altFin:Fintype Alt]
  [rowDec:DecidableEq Row]
  [colDec:DecidableEq Col]
  [altDec:DecidableEq Alt]
  [rowNe:Nonempty Row]
  [colNe:Nonempty Col]
  [altNe:Nonempty Alt]
  first:Alt
  another : ∃ l:Alt,l ≠ first
  halt:Fintype.card Alt ≤ σ.S
  h:Label → ℝ
  h_pos : ∀ i,0 < h i
  probe:Label → Alt → Matrix Row Col (𝓞 K)
  upper : ∀ i l (v:Place K) r c,
    v.abv (probe i l r c:K) ≤ Real.exp (Gauge.arch v (3*h i))
  disjoint : ∀ i l,l ≠ first → ∀ r c,probe i first r c ≠ 0 →
    ∀ c',probe i l r c' = 0
  aspect:Real.log (Fintype.card Row) ≤ σ.n+Real.log (Fintype.card Col)
instance inst_LooseProbeData_rowFin:type_of% @LooseProbeData.rowFin := @LooseProbeData.rowFin
instance inst_LooseProbeData_colFin:type_of% @LooseProbeData.colFin := @LooseProbeData.colFin
instance inst_LooseProbeData_altFin:type_of% @LooseProbeData.altFin := @LooseProbeData.altFin
instance inst_LooseProbeData_colDec:type_of% @LooseProbeData.colDec := @LooseProbeData.colDec
instance inst_LooseProbeData_rowNe:type_of% @LooseProbeData.rowNe := @LooseProbeData.rowNe
instance inst_LooseProbeData_colNe:type_of% @LooseProbeData.colNe := @LooseProbeData.colNe
variable {K:Type} [Field K] [NumberField K] {σ:Scale} {L L':Type}
def LooseProbeData.Saves (d:LooseProbeData K σ L) (i:L) : Prop :=
  ∃ f:Place K → ℝ,Gauge.Light f ∧
    Gauge.mean f ≤ -σ.zeta*d.h i ∧
    ∀ v, ∃ l, ∀ r c,v.abv (d.probe i l r c:K) ≤ Real.exp (f v)
structure ProbeData (K:Type) [Field K] [NumberField K] (σ:Scale) extends
    LooseProbeData K σ where
  h_sep : ∀ i j,i < j → σ.separation*h i ≤ h j
  saving : ∀ i,toLooseProbeData.Saves i
end OAI.ABC
namespace OAI.Transcendence.MatrixApprox
variable {m n K:Type*}
def LowRank [Fintype n] [Field K] (r:ℝ) (A:Matrix m n K) : Prop :=
  (A.rank:ℝ) ≤ r
variable {ι:Type*} [Fintype ι] {μ ν:ι → Type*} [CommMonoid K]
def piKronecker (A : ∀ i,Matrix (μ i) (ν i) K) : Matrix (∀ i,μ i) (∀ i,ν i) K :=
  Matrix.of fun x y => ∏ i,A i (x i) (y i)
lemma piKronecker_apply (A : ∀ i,Matrix (μ i) (ν i) K)
    (x : ∀ i,μ i) (y : ∀ i,ν i) :
    piKronecker A x y = ∏ i,A i (x i) (y i) := rfl
end OAI.Transcendence.MatrixApprox
namespace OAI.ABC.Decoder
open OAI.Transcendence.MatrixApprox
open scoped Kronecker
variable {k:Type*} [CommRing k]
  {n:ℕ} {L A R D B V M:Type*}
  [Fintype R] [DecidableEq D] [Fintype V]
def HasDecode (β:ℝ) (S:L → A → Matrix R D k) (first:A)
    (proj:Matrix B V k) (F:L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (target:L) (mask:Fin n → M),
    ∃ dec:Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i:L) (P:Fin n → Matrix V B k) (J:Finset (Fin n)),
        (J.card:ℝ) ≤ β*n →
        (∀ j ∉ J,P j = F i j (mask j)) →
        (∀ a,dec*(piKronecker P ⊗ₖ (S i first - S i a)) = 0) ∧
        (i = target → dec*(piKronecker P ⊗ₖ S i first)
          = piKronecker (fun j => proj*P j) ⊗ₖ (1:Matrix D D k))
end OAI.ABC.Decoder
namespace OAI.ABC.Transport
variable {ι κ τ G V B K:Type}
def discrepancy [Ring K] (x y:ι → Matrix V B K) (R:Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i,v) (j,b) => R i j*(x j v b - y i v b)
def red (p:ℕ) (R:Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))
def RowCost [Fintype κ] (R:Matrix ι κ ℤ) (h:ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j:ℝ)| ≤ Real.exp h
def Match [Fintype ι] (x y:ι → G) (ℓ:ℝ) : Prop :=
  ∃ e:Equiv.Perm ι,(Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ*Fintype.card ι
def EvenFibers (f:κ → ι) : Prop :=
  ∀ a b,Nat.card {j // f j = a} = Nat.card {j // f j = b}
end OAI.ABC.Transport
namespace OAI.ABC.Cost
open OAI.Transcendence.MatrixApprox (LowRank)
variable {I X Y F:Type} {n:ℕ}
def vcat (A:I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x
def HasSplit [Field F] [Fintype X]
    (lam κ B:ℝ) (Δ:I → Fin n → Matrix Y X F) : Prop :=
  ∀ j, ∃ E E':I → Matrix Y X F,
    (∀ i,Δ i j = E i+E' i) ∧
    LowRank (Real.exp (-lam*B)*Fintype.card X) (vcat E) ∧
    ∀ i,LowRank (Real.exp (-κ*B)*Fintype.card X) (E' i)
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open NumberField Filter
open Fintype (card)
open Real (exp log)
structure Data (K:Type) [Field K] [NumberField K]
    (σ:Scale) (Label:Type := Fin σ.N) extends LooseProbeData K σ Label where
  D:Type
  Minus:Type
  Plus:Type
  [finD:Fintype D]
  [decD:DecidableEq D]
  [inhD:Nonempty D]
  [finMinus:Fintype Minus]
  [decMinus:DecidableEq Minus]
  [inhMinus:Nonempty Minus]
  [finPlus:Fintype Plus]
  [decPlus:DecidableEq Plus]
  [inhPlus:Nonempty Plus]
  minus:D → Minus
  plus:D → Plus
  even_minus:Transport.EvenFibers minus
  even_plus:Transport.EvenFibers plus
  size_minus:log (card Minus) ≤ σ.B
  size_plus:log (card Plus) ≤ σ.cmask*σ.B
  R:Label → Fin σ.n → Matrix D D ℤ
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) : |(R i j y x:ℝ)| ≤ exp (σ.zeta*h i/(4*σ.n))
namespace Data
instance inst_finD:type_of% @finD := @finD
instance inst_inhD:type_of% @inhD := @inhD
instance inst_finMinus:type_of% @finMinus := @finMinus
instance inst_decMinus:type_of% @decMinus := @decMinus
instance inst_finPlus:type_of% @finPlus := @finPlus
instance inst_decPlus:type_of% @decPlus := @decPlus
variable {K:Type} [Field K] [NumberField K] {σ:Scale}
structure Residue (d:Data K σ) (p:ℕ) [Fact p.Prime] where
  red:𝓞 K →+* ZMod p
  V:Type
  B:Type
  [finV:Fintype V]
  [finB:Fintype B]
  [decV:DecidableEq V]
  [decB:DecidableEq B]
  [inhV:Nonempty V]
  [inhB:Nonempty B]
  aspect:log (card V) ≤ σ.S^5+log (card B)
  π:Matrix B V (ZMod p)
  Fminus:d.Minus → Matrix V B (ZMod p)
  Fplus:Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π*Fminus a = 1
  proj_plus (i j b) : π*Fplus i j b = 1
  split:HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      (Transport.red p (d.R i j)))
  decode:Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus
instance inst_Residue_finV:type_of% @Residue.finV := @Residue.finV
variable (d:Data K σ)
def Decodable:Prop :=
  ∃ e:ℕ, ∃ᶠ p:ℕ in atTop, ∃ (_:Fact p.Prime) (r:d.Residue p),card r.V ≤ p^e
def Tall (h₀:ℝ) : Prop :=
  ∀ i,h₀*(1+log (card d.Row)+log (card d.Col)+log (card d.D)) ≤ d.h i
end Data
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor
structure Scene where
  g:ℝ
  t:ℝ
  gone:1 ≤ g
  th:t ∈ Set.Icc (-1) 1
namespace Scene
def pt (x y:ℝ) : Plane := !₂[x,y]
variable (s:Scene)
def A (_s:Scene) : Plane := pt (-1) 0
def L:Plane := pt 0 s.t
def M:Plane := pt 1 s.t
def T:Plane := pt (1+s.g) 0
def sites:Finset Plane := {s.A,s.L,s.M,s.T}
@[simp] lemma A_mem:s.A ∈ s.sites := by simp [sites]
@[simp] lemma L_mem:s.L ∈ s.sites := by simp [sites]
@[simp] lemma M_mem:s.M ∈ s.sites := by simp [sites]
@[simp] lemma T_mem:s.T ∈ s.sites := by simp [sites]
def ofScale (S:ℝ) (hS:1 ≤ S) : Scene :=
  have hs:1 ≤ S^40 := one_le_pow₀ hS
  ⟨S^20,1/S^40,one_le_pow₀ hS,
    (show 0 ≤ 1/S^40 from by positivity).trans' (by norm_num),
    (div_le_one (zero_lt_one.trans_le hs)).mpr hs⟩
end Scene
end OAI.ABC.Cost
namespace OAI.Transcendence.Tensor.Layout
variable {S S' S'' X Y Z I K:Type}
variable {A:I → Type}
variable (L:Layout S X) (M:Layout S Y) (N:Layout S Z) (D : ∀ i,Layout S (A i))
def setoid (s:S) : Setoid X := ⟨_,L.equivalence s⟩
abbrev Leg (s:S) := Quotient (L.setoid s)
def coord (s:S) (x:X) : L.Leg s := Quotient.mk _ x
@[simp]
lemma coord_eq_iff (s:S) (x y:X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩
lemma coord_out (s:S) (x:L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _
instance [Nonempty X] (s:S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩
def legEquiv [Nonempty X] : X ≃ ∀ s,L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    constructor
    · intro x y e
      exact L.separate fun s => (L.coord_eq_iff s x y).mp (congrFun e s)
    · intro f
      obtain ⟨x,hx⟩ := L.glue (Classical.arbitrary X) fun s => (f s).out
      exact ⟨x,funext fun s =>
        ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)
@[simp] lemma legEquiv_apply [Nonempty X] (x:X) (s:S) :
    L.legEquiv x s = L.coord s x := rfl
def legEquivOn [Nonempty X] (B:Set S) (hB:L.supp ⊆ B) :
    X ≃ ∀ s:B,L.Leg s :=
  Equiv.ofBijective (fun x s => L.coord s x) (by
    classical
    constructor
    · intro x y e
      apply L.separate
      intro s
      by_cases hs:s ∈ L.supp
      · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
      · exact L.rel_of_notMem hs x y
    · intro f
      let g (s:S) : L.Leg s := if hs:s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
      obtain ⟨x,e⟩ := L.legEquiv.surjective g
      exact ⟨x,funext fun s => by simpa [g,s.property] using congrFun e s.val⟩)
@[simp] lemma legEquivOn_apply [Nonempty X] (B:Set S) (hB:L.supp ⊆ B)
    (x:X) (s:B) :
    L.legEquivOn B hB x s = L.coord s x := rfl
end OAI.Transcendence.Tensor.Layout
namespace OAI.ABC
def Scale.scene (σ:Scale) : Cost.Scene :=
  .ofScale σ.S (le_trans (by norm_num:(1:ℝ) ≤ 10^10) σ.hS)
namespace Cost.Data
open NumberField OAI.Transcendence.Tensor
open Fintype (card)
open Real (log)
variable {K:Type} [Field K] [NumberField K] {σ:Scale} (d:Data K σ)
abbrev MinusN := Fin σ.n → d.Minus
abbrev PlusN := Fin σ.n → d.Plus
abbrev DN := Fin σ.n → d.D
abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col
abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN
abbrev X := d.Base × d.Row
def baseLayout:Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))
def layout:Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)
abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)
def stack (z:d.Blocks) : d.X → 𝓞 K :=
  fun ((a,x,(i,l,y,c),b),r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j,(d.R i j (y j) (x j) : 𝓞 K))*z i l r c
    else 0
def old (j:ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0
def U (j:ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)
lemma stack_apply (z:d.Blocks) (a x i l y c b r) :
    d.stack z ((a,x,(i,l,y,c),b),r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j,(d.R i j (y j) (x j) : 𝓞 K))*z i l r c
      else 0 := rfl
end Cost.Data
end OAI.ABC
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH
open Real (log)
def intercept (σ:Scale) : ℝ :=
  σ.n*σ.B+log σ.N+log σ.S+σ.n*(σ.cmask*σ.B)
def threshold (σ:Scale) : ℝ :=
  (16+8*(log σ.mstar+σ.mstar*(intercept σ+2*σ.n)))/σ.zeta
end OAI.ABC.Cost
namespace OAI.Transcendence.MatrixApprox
open Matrix Function
variable {ι:Type*} [Fintype ι] {μ ν κ:ι → Type*} {R S:Type*}
section
variable [CommMonoidWithZero R]
@[simp] lemma piKronecker_one [∀ i,DecidableEq (μ i)] :
    piKronecker (fun i => (1:Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply,Matrix.one_apply,Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]
end
end OAI.Transcendence.MatrixApprox
namespace OAI.ABC.Scale
variable (σ:Scale)
lemma S_pos:0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
lemma S_gt_one:1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
lemma n_pos:0 < σ.n := σ.hn
lemma rho_pos:0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)
lemma zeta_pos:0 < σ.zeta := one_div_pos.mpr σ.S_pos
lemma mstar_pos:0 < σ.mstar := Nat.ceil_pos.mpr (Real.exp_pos _)
instance:NeZero σ.n := ⟨σ.n_pos.ne'⟩
lemma gamma_pos:0 < σ.gamma := σ.rho_pos
lemma a_pos:0 < σ.a := one_div_pos.mpr (pow_pos σ.S_pos _)
end OAI.ABC.Scale
namespace OAI.ABC.Scale
open Real (exp log)
private lemma ceil_exp_le {x:ℝ} (hx:0 ≤ x) :
    (⌈exp x⌉₊ : ℝ) ≤ 2*exp x :=
  Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp hx))
end OAI.ABC.Scale
namespace OAI.ABC
namespace Scale
lemma mul_power_le (σ:Scale) {c:ℝ} {a b:ℕ} (hc:c ≤ 10^10) (hab:a < b) :
    c*σ.S^a ≤ σ.S^b := by
  calc
    _ ≤ σ.S*σ.S^a := mul_le_mul_of_nonneg_right (hc.trans σ.hS)
      (pow_nonneg σ.S_pos.le _)
    _ = σ.S^(a+1) := by rw [pow_succ']
    _ ≤ σ.S^b := pow_le_pow_right₀ σ.S_gt_one.le hab
end Scale
end OAI.ABC
section
open NumberField
open scoped Classical
namespace OAI.Transcendence.Arith
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p:ℕ}
namespace FinPlace
variable (v:FinPlace K)
def step:ℝ := (v.resPrime.val:ℝ)^(v.e:ℝ)⁻¹
lemma one_lt_step:1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos:0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e:v.step^v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg:v.step^v.deg = v.asIdeal.absNorm := by
  rw [deg,pow_mul,step_pow_e,absNorm_eq,Nat.cast_pow]
lemma one_lt_step_nn:(1:ℝ≥0) < ⟨v.step,v.step_pos.le⟩ := v.one_lt_step
def valToReal:ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z:ℝ≥0)
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _
lemma valToReal_strictMono:StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b:ℝ≥0} (hb:b ≠ 0) (n:ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b:ℝ)^n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp),NNReal.coe_zpow]
  simp [WithZero.exp]
@[simp] lemma valToReal_zero:v.valToReal 0 = 0 := rfl
@[simp] lemma valToReal_exp (n:ℤ) : v.valToReal (exp n) = v.step^n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x:K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg,mathlib,FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz:z = 0
  · simp [hz,zero_pow v.deg_pos.ne']
  rw [← exp_log hz,toNNReal_exp,valToReal_exp, ← zpow_natCast, ← zpow_mul,mul_comm,
    zpow_mul,zpow_natCast,step_pow_deg,NNReal.coe_natCast]
lemma abv_le_iff (x y:K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val,abv_eq_val,v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x:K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1
lemma abv_le_one (x:𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x:𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff,not_lt,(v.abv_le_one x).ge_iff_eq]
end FinPlace
namespace Place
variable (v:Place K)
lemma finite_isInf : {v:Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_iff_fin {P:Place K → Prop} :
    (∀ᶠ v in cofinite,P v) ↔ ∀ᶠ w in cofinite,P (fin w) := by
  rw [eventually_cofinite,eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj),fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_,hv,rfl⟩
lemma eventually_one {x:K} (hx:x ≠ 0) :
    ∀ᶠ v:Place K in cofinite,v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w:FinPlace K in cofinite,w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w:FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin,w.abv_pow_deg,one_pow]
lemma hasFiniteMulSupport {x:K} (hx:x ≠ 0) :
    Function.HasFiniteMulSupport (fun v:Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
lemma eventually_log (x:K) :
    ∀ᶠ v:Place K in cofinite,Real.log (v.abv x) = 0 := by
  by_cases hx:x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv,Real.log_one]
lemma hasFiniteSupport_log (x:K) :
    Function.HasFiniteSupport (fun v:Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
end OAI.Transcendence.Arith
end
section
open NumberField
open scoped Classical BigOperators
namespace OAI.Transcendence.Arith
section
variable {K L:Type*} [Field K] [Field L] [NumberField L]
namespace Place
lemma inf_injective:Function.Injective (inf (K := K)) := fun _ _ => inf.inj
lemma fin_injective:Function.Injective (fin (K := K)) := fun _ _ => fin.inj
end Place
end
section
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
lemma finprod_split {M:Type*} [CommMonoid M] {f:Place K → M}
    (hf:Function.HasFiniteMulSupport f) :
    ∏ᶠ v,f v = (∏ w:InfinitePlace K,f (inf w)) * ∏ᶠ w:FinPlace K,f (fin w) := by
  have he:Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd:Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he,finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _),finprod_mem_range inf_injective,finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finsum_split {M:Type*} [AddCommMonoid M] {f:Place K → M}
    (hf:Function.HasFiniteSupport f) :
    ∑ᶠ v,f v = (∑ w:InfinitePlace K,f (inf w)) + ∑ᶠ w:FinPlace K,f (fin w) := by
  have he:Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd:Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finsum_mem_univ f, ← he,finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _),finsum_mem_range inf_injective,finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x:K} (hx:x ≠ 0) :
    ∏ᶠ v:Place K,v.abv x^v.deg = 1 := by
  have h:Function.HasFiniteMulSupport (fun v:Place K => v.abv x^v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e:v.abv x = 1) => hv (by change v.abv x^_ = _; rw [e,one_pow])
  have hf:(∏ᶠ v:FinPlace K,v.mathlib x) = ∏ᶠ v:FinitePlace K,v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin,deg_fin,FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x:K) :
    ∑ᶠ v:Place K,v.weight*Real.log (v.abv x) = 0 := by
  by_cases hx:x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one,Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v:Place K,Real.log (v.abv x^v.deg)) *
        (Module.finrank ℚ K:ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight,Real.log_pow]
          ring
    _ = 0 := by rw [h,zero_mul]
end Place
open Function
namespace Place
lemma infinite_weight_sum (K:Type*) [Field K] [NumberField K] :
    (∑ w:InfinitePlace K,(inf w).weight) = 1 := by
  have hn:(Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  simp only [weight,deg_inf, ← Finset.sum_div, ← Nat.cast_sum,InfinitePlace.sum_mult_eq,div_self hn]
lemma weight_none (K:Type*) [Field K] [NumberField K] :
    (∑ᶠ v:Place K,if v.base = none then v.weight else 0) = 1 := by
  have hf:Function.HasFiniteSupport (fun w:Place K => if w.base = none then w.weight else 0) := by
    apply (Set.finite_range (inf (K := K))).subset
    rintro (w|v) h
    · exact ⟨w,rfl⟩
    · exact (h (if_neg (not_isInf_fin v))).elim
  rw [finsum_split hf]
  simpa using infinite_weight_sum K
end Place
end
end OAI.Transcendence.Arith
end
namespace OAI.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
section
variable {K:Type*} [Field K] [NumberField K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
lemma arch_eq {v:Place K} (h:IsArch v) (c:ℝ) : arch v c = c := if_pos h
lemma arch_eq_zero {v:Place K} (h : ¬IsArch v) (c:ℝ) : arch v c = 0 := if_neg h
@[simp] lemma arch_zero (v:Place K) : arch v 0 = 0 := by simp [arch]
end
section
variable {K:Type*} [Field K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
open Filter
lemma light_iff_eventually {f:Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite,f v = 0 := Iff.rfl
lemma Light.hasFiniteSupport {f:Place K → ℝ} (hf:Light f) :
    Function.HasFiniteSupport f := hf
end
end
section
variable {K:Type*} [Field K] [NumberField K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
open Filter
lemma light_arch (c:ℝ) : Light fun v:Place K => arch v c := Place.finite_isInf.subset fun _ hv =>
  of_not_not fun h => hv (arch_eq_zero h c)
lemma light_log (x:K) : Light fun v:Place K => log (abv v x) := Place.hasFiniteSupport_log x
end
end
section
variable {K:Type*} [Field K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
open Filter
lemma Light.mono {f g:Place K → ℝ} (hg:Light g)
  (h : ∀ v, |f v| ≤ |g v|) : Light f := light_iff_eventually.mpr
  ((light_iff_eventually.mp hg).mono fun v hv =>
    abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv,abs_zero])))
lemma Light.add {f g:Place K → ℝ} (hf:Light f) (hg:Light g) :
  Light fun v => f v+g v := hf.hasFiniteSupport.add hg.hasFiniteSupport
end
end
section
variable {K:Type*} [Field K] [NumberField K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
open Filter
lemma mean_arch (c:ℝ) : mean (fun v:Place K => arch v c) = c := by
  rw [mean_place]
  refine Eq.trans ?_ ((congrArg (· * c) (Place.weight_none K)).trans (one_mul _))
  rw [finsum_mul]
  apply finsum_congr
  intro v
  by_cases h:v.base = none
  · rw [if_pos h,arch_eq h]
  · rw [if_neg h,arch_eq_zero h,mul_zero,zero_mul]
lemma product_formula (x:K) : mean (fun v:Place K => log (abv v x)) = 0 := Place.product_formula x
lemma mean_add {f g:Place K → ℝ} (hf:Light f) (hg:Light g) :
  mean (fun v => f v+g v) = mean f+mean g := by
  simp only [mean_place,mul_add]
  exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
lemma mean_mul (c:ℝ) {f:Place K → ℝ} (_hf:Light f) :
  mean (fun v => c*f v) = c*mean f := by
  rw [mean_place,mean_place,mul_finsum]
  exact finsum_congr fun _ => mul_left_comm ..
end
section
variable {f g:Place K → ℝ}
lemma light_zero:Light (fun _:Place K => 0) := by
  simpa using (light_arch (K := K) 0)
end
end
section
variable {K:Type*} [Field K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
variable {f g:Place K → ℝ}
lemma Light.neg (hf:Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)
lemma Light.sub (hf:Light f) (hg:Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
end
end
section
variable {K:Type*} [Field K] [NumberField K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
variable {f g:Place K → ℝ}
lemma mean_zero:mean (fun _:Place K => 0) = 0 := by simpa using (mean_arch (K := K) 0)
lemma mean_neg (hf:Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf
lemma mean_sub (hf:Light f) (hg:Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg,mean_neg hg]
end
structure HasMean (f:Place K → ℝ) (m:ℝ) : Prop where
  light:Light f
  eq:mean f = m
section
variable {f g:Place K → ℝ} {a b:ℝ}
lemma hasMean_arch (c:ℝ) : HasMean (fun v:Place K => arch v c) c :=
  ⟨light_arch c,mean_arch c⟩
lemma hasMean_log (x:K) : HasMean (fun v:Place K => log (abv v x)) 0 :=
  ⟨light_log _,product_formula _⟩
lemma hasMean_zero:HasMean (fun _:Place K => 0) 0 := ⟨light_zero,mean_zero⟩
lemma HasMean.add (hf:HasMean f a) (hg:HasMean g b) :
    HasMean (fun v => f v+g v) (a+b) :=
  ⟨hf.light.add hg.light,by rw [mean_add hf.light hg.light,hf.eq,hg.eq]⟩
lemma HasMean.sub (hf:HasMean f a) (hg:HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light,by rw [mean_sub hf.light hg.light,hf.eq,hg.eq]⟩
lemma hasMean_sum {s:Finset ι} {f:ι → Place K → ℝ} {m:ι → ℝ}
    (h : ∀ i ∈ s,HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s,f i v) (∑ i ∈ s,m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (K := K))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))
end
end
end OAI.Transcendence.Arith.Gauge
namespace OAI.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {K:Type*} [Field K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
open Filter
section
variable [NumberField K]
@[simp] lemma isArch_place (w:Place K) : IsArch w ↔ w.IsInf := Iff.rfl
end
end OAI.Transcendence.Arith.Gauge
namespace OAI.LinearAlgebra
structure Unitriangular (n:ℕ) (R:Type*) [CommRing R] where
  toMatrix:Matrix (Fin n) (Fin n) R
  diag_one : ∀ i,toMatrix i i = 1
  below_diag_zero : ∀ {i j},j < i → toMatrix i j = 0
namespace Unitriangular
variable {R S T:Type*} [CommRing R] [CommRing S] [CommRing T] {m n k:ℕ}
instance:CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩
@[simp] lemma diag_eq (A:Unitriangular n R) (i) : A i i = 1 := A.diag_one i
lemma toMatrix_injective:Function.Injective (toMatrix:Unitriangular n R → _) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl
  rfl
lemma ext {x y:Unitriangular n R} (h : ∀ i j,x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)
lemma ext_lt {x y:Unitriangular n R} (h : ∀ i j,i < j → x i j = y i j) : x = y := by
  refine Unitriangular.ext fun i j => ?_
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h',diag_one,diag_one]
  · rw [x.below_diag_zero h',y.below_diag_zero h']
abbrev UpperIndex (n:ℕ) := {ij:Fin n × Fin n // ij.1 < ij.2}
def ofUpper (f:UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h:i < j then f ⟨(i,j),h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt,h.ne']
lemma ofUpper_apply (f:UpperIndex n → R) {i j} (h:i < j) : ofUpper f i j = f ⟨(i,j),h⟩ :=
  dif_pos h
instance:One (Unitriangular n R) where
  one := ⟨1,fun _ => Matrix.one_apply_eq _,fun h => Matrix.one_apply_ne h.ne'⟩
lemma one_apply_ne {i j} (h:i ≠ j) : (1:Unitriangular n R) i j = 0 :=
  Matrix.one_apply_ne h
lemma toMatrix_one:(1:Unitriangular n R).toMatrix = 1 := rfl
instance:Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix*y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one,diag_one,one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h,zero_mul]
        · rw [y.below_diag_zero h,mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h',zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'),mul_zero] }
lemma toMatrix_mul (x y:Unitriangular n R) : (x*y).toMatrix = x.toMatrix*y.toMatrix := rfl
lemma mul_apply (x y:Unitriangular n R) (i j) :
    (x*y) i j = ∑ k,x i k*y k j := rfl
instance:Monoid (Unitriangular n R) where
  mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
  one_mul x := toMatrix_injective (one_mul x.toMatrix)
  mul_one x := toMatrix_injective (mul_one x.toMatrix)
instance:Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩
instance:Subsingleton (Unitriangular 1 R) :=
  ⟨fun _ _ => ext_lt fun _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩
def actVec (x:Unitriangular n R) := x.toMatrix.mulVecLin
@[simp] lemma actVec_one (v) : (1:Unitriangular n R).actVec v = v := by
  simp [actVec,toMatrix_one]
@[simp] lemma actVec_mul (x y:Unitriangular n R) (v) :
    (x*y).actVec v = x.actVec (y.actVec v) := by
  simp only [actVec,toMatrix_mul,Matrix.mulVecLin_mul,LinearMap.comp_apply]
def leadingBlock (h:m ≤ n) : Unitriangular n R →* Unitriangular m R where
  toFun x := {
    toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
    diag_one _ := x.diag_one _
    below_diag_zero h := x.below_diag_zero h }
  map_one' := ext_lt fun i j hij => by
    change (1:Unitriangular n R) (i.castLE h) (j.castLE h) = _
    rw [one_apply_ne hij.ne,one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    change (x*y) (i.castLE h) (j.castLE h) = _
    rw [mul_apply]
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
    intro k hk
    rw [Fin.range_castLE] at hk
    have:j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
    rw [y.below_diag_zero this,mul_zero]
section Column
def lastCol (x:Unitriangular (n+1) R) : Fin n → R :=
  fun i => x i.castSucc (Fin.last n)
lemma lastCol_apply (x:Unitriangular (n+1) R) (i) :
    x.lastCol i = x i.castSucc (Fin.last n) := rfl
@[simp] lemma lastCol_one:(1:Unitriangular (n+1) R).lastCol = 0 :=
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne
lemma lastCol_mul (x y:Unitriangular (n+1) R) :
    (x*y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol+x.lastCol := by
  funext i
  rw [lastCol_apply,mul_apply,Fin.sum_univ_castSucc,diag_one,mul_one]
  rfl
lemma ext_lastCol {x y:Unitriangular (n+1) R}
    (h:leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc:x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z:Unitriangular n R => z i j) h
def snoc (x:Unitriangular n R) (v:Fin n → R) : Unitriangular (n+1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x i) j) i
  diag_one i := by induction i using Fin.lastCases <;> simp
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [x.below_diag_zero (show j < i from hij)]
@[simp] lemma snoc_cast (x:Unitriangular n R) (v) (i j:Fin n) :
    x.snoc v i.castSucc j.castSucc = x i j := by simp [snoc]
@[simp] lemma snoc_last (x:Unitriangular n R) (v) (i:Fin n) :
    x.snoc v i.castSucc (Fin.last n) = v i := by simp [snoc]
@[simp] lemma leadingBlock_snoc (x:Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  ext fun _ _ => snoc_cast ..
@[simp] lemma lastCol_snoc (x:Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..
end Column
lemma exists_inv (x:Unitriangular n R) : ∃ y,y*x = 1 := by
  induction n with
  | zero => exact ⟨1,Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
    exact ⟨y.snoc (-y.actVec x.lastCol),by apply ext_lastCol <;> simp [lastCol_mul,hy]⟩
instance:Group (Unitriangular n R) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec
section Map
def map (f:R →+* S) : Unitriangular n R →* Unitriangular n S where
  toFun x := {
    toMatrix := x.toMatrix.map f
    diag_one i := by rw [Matrix.map_apply,diag_one,map_one]
    below_diag_zero h := by rw [Matrix.map_apply,x.below_diag_zero h,map_zero] }
  map_one' := ext_lt fun _ _ hij => by
    dsimp only
    rw [Matrix.map_apply,one_apply_ne hij.ne,one_apply_ne hij.ne,map_zero]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    simp only [Matrix.map_apply,mul_apply,map_sum,map_mul]
end Map
section Scale
def scale (a:R) : Unitriangular n R →* Unitriangular n R where
  toFun x := {
    toMatrix := Matrix.of fun i j => a^(j.val - i.val)*x i j
    diag_one i := by simp
    below_diag_zero h := by rw [Matrix.of_apply,x.below_diag_zero h,mul_zero] }
  map_one' := ext_lt fun i j h => by
    change _*(1:Unitriangular n R) i j = _
    rw [one_apply_ne h.ne,mul_zero]
  map_mul' x y := ext_lt fun i j hij => by
    rw [mul_apply]
    simp only [Matrix.of_apply,mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_or_ge k i with h|h
    · simp only [x.below_diag_zero h,zero_mul,mul_zero]
    rcases lt_or_ge j k with h'|h'
    · simp only [y.below_diag_zero h',mul_zero]
    rw [show j.val - i.val = (k.val - i.val)+(j.val - k.val) by omega,pow_add,
      mul_mul_mul_comm]
end Scale
end Unitriangular
end OAI.LinearAlgebra
namespace OAI.ABC.Decoder
open OAI.LinearAlgebra
variable {s:ℕ} {R:Type*} [CommRing R]
abbrev G (s:ℕ) (R:Type*) [CommRing R] := Unitriangular (s+1) R
structure Root (s:ℕ) where
  i:Fin (s+1)
  j:Fin (s+1)
  lt:i < j
  deriving DecidableEq
lemma Root.ext {x₁ x₂:Root s} (h0:x₁.i = x₂.i) (h1:x₁.j = x₂.j) : x₁ = x₂ := by
  cases x₁; cases x₂; cases h0; cases h1; rfl
lemma Root.ext_iff {x y:Root s} : x = y ↔ x.i = y.i ∧ x.j = y.j :=
  ⟨by rintro rfl; exact ⟨rfl,rfl⟩,fun h => Root.ext h.1 h.2⟩
instance:Fintype (Root s) := Fintype.ofInjective
  (fun r => (r.i,r.j)) (fun _ _ h => Root.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
def Root.simple (i:Fin s) : Root s :=
  ⟨i.castSucc,i.succ,Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩
def Root.top (s:ℕ) [NeZero s] : Root s :=
  ⟨0,Fin.last _,Fin.mk_lt_mk.mpr (NeZero.pos _)⟩
def Root.step (r:Root s) : ℕ := r.j.val - r.i.val
def entry (g:G s R) (r:Root s) : R :=
  g r.i r.j
def G.ofEntry (f:Root s → R) : G s R :=
  Unitriangular.ofUpper fun ij => f ⟨ij.val.1,ij.val.2,ij.property⟩
def Root.elem (r:Root s) (x:R) : G s R where
  toMatrix := Matrix.transvection r.i r.j x
  diag_one i := by
    have h : ¬ (r.i = i ∧ r.j = i) := fun h => r.lt.ne (h.1.trans h.2.symm)
    rw [Matrix.transvection,Matrix.add_apply,Matrix.one_apply_eq,
      Matrix.single_apply,if_neg h,add_zero]
  below_diag_zero {i j} l := by
    have h : ¬ (r.i = i ∧ r.j = j) := by
      rintro ⟨rfl,rfl⟩
      exact r.lt.not_gt l
    rw [Matrix.transvection,Matrix.add_apply,Matrix.one_apply_ne l.ne',
      Matrix.single_apply,if_neg h,add_zero]
def simple (i:Fin s) (x:R) : G s R := (Root.simple i).elem x
def central (s:ℕ) [NeZero s] (x:R) : G s R := (Root.top s).elem x
end OAI.ABC.Decoder
namespace OAI.ABC.Transport
open Decoder Real
def boxWidth (L:ℝ) {s:ℕ} (r:Root s) : ℕ :=
  ⌈exp (r.step*L)⌉₊
structure Box (s:ℕ) (L:ℝ) where
  coord:(r:Root s) → Fin (boxWidth L r)
namespace Box
variable {s:ℕ} {L:ℝ}
def equivCoord:Box s L ≃ ((r:Root s) → Fin (boxWidth L r)) :=
  ⟨coord,Box.mk,fun _ => rfl,fun _ => rfl⟩
instance:Fintype (Box s L) :=
  Fintype.ofEquiv _ equivCoord.symm
instance:Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0,Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩
def val (g:Box s L) : G s ℤ :=
  G.ofEntry fun r => (g.coord r).val
end Box
def wordLength (s:ℕ) : ℕ := (s+1)^2*8^s
structure BoxTheorems:Prop where
  wordLength_le {s:ℕ} (hs:1000 ≤ s) :
    (wordLength s:ℝ) ≤ exp ((s:ℝ)^2)
  log_card {s:ℕ} {L:ℝ} (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L) :
    Real.log (Fintype.card (Box s L)) ≤ 4*(s:ℝ)^3*L
  match_central {s:ℕ} [NeZero s] {L:ℝ}
      (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L) (y:ℤ) (hy : |(y:ℝ)| ≤ exp (L/2)) :
    Match (fun g:Box s L => g.val) (fun g => central s y*g.val)
      (exp (-L/(16*s)))
  match_mul {s:ℕ} {L L':ℝ}
      (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L)
      (hL':L' = (1+1/(8*(s:ℝ)))*L) (g:Box s L) :
    Match (fun u:Box s L' => g.val*u.val) (fun u => u.val)
      (exp (-L/(16*s)))
  exists_word {s:ℕ} {L L':ℝ}
      (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L)
      (hL':L' = (1+1/(8*(s:ℝ)))*L) (u:Box s L') :
    ∃ F:ℕ → G s ℤ,F 0 = 1 ∧ F (wordLength s) = u.val ∧
      (∀ k, ∃ (i:Fin s) (t:ℤ), |(t:ℝ)| ≤ exp (2*L) ∧
        F (k+1) = F k*simple i t) ∧
      ∀ k (i:Fin s) (j:ℤ), |(j:ℝ)| ≤ exp (L/4) →
        Match (fun g:Box s L => g.val*F k)
          (fun g => g.val*F k*simple i j)
          (exp (-L/(16*s)))
end OAI.ABC.Transport
namespace OAI.ABC.Transport
variable {ι α β:Type} [Fintype ι]
namespace Match
open Function
variable {x y:ι → α} {a:ℝ}
lemma symm (h:Match x y a) : Match y x a := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm, ?_⟩
  let E : {i // y i ≠ x (e.symm i)} ≃ {i // x i ≠ y (e i)} :=
    e.symm.subtypeEquiv fun _ => by rw [e.apply_symm_apply]; exact ne_comm
  simpa only [Nat.card_congr E] using he
lemma map (h:Match x y a) (f:α → β) :
    Match (fun i => f (x i)) (fun i => f (y i)) a := by
  obtain ⟨e,he⟩ := h
  refine ⟨e,le_trans (Nat.cast_le.mpr ?_) he⟩
  exact Nat.card_le_card_of_injective _
    (Subtype.impEmbedding _ _ (fun _ => mt (congrArg f))).injective
lemma of_partial (hx:Injective x) (bad:ι → Prop)
    (hbad:(Nat.card {i // bad i} : ℝ) ≤ a*Fintype.card ι)
    (h : ∀ i, ¬ bad i → ∃ j,y j = x i) : Match x y a := by
  choose f hf using fun i : {i // ¬ bad i} => h i.val i.property
  have inj:Injective f := by
    intro i j he
    apply Subtype.ext
    apply hx
    rw [← hf i, ← hf j,he]
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective inj
  refine ⟨e,le_trans (Nat.cast_le.mpr ?_) hbad⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro i hne
  by_contra hb
  let j : {i // ¬ bad i} := ⟨i,hb⟩
  apply hne
  change x j.val = y (e j.val)
  rw [he,hf]
end Match
end OAI.ABC.Transport
namespace OAI.ABC.Transport.BoxAux
open Real
lemma one_plus_exp_le {x:ℝ} (hx:0 ≤ x) : 1+exp x ≤ exp (1+x) :=
  calc
    _ ≤ (1+1)*exp x := by linarith only [one_le_exp hx]
    _ ≤ _ := by rw [exp_add]; gcongr; exact add_one_le_exp 1
lemma ceil_exp_le {x:ℝ} (hx:0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (1+x) :=
  calc
    _ ≤ 1+exp x := by rw [add_comm]; exact (Nat.ceil_lt_add_one (exp_pos x).le).le
    _ ≤ _ := one_plus_exp_le hx
lemma budget_length {s:ℕ} (hs:(1000:ℝ) ≤ s) :
    ((s:ℝ)+1)^2*8^s ≤ exp ((s:ℝ)^2) := by
  calc
    _ ≤ (exp s)^2*(exp 7)^s := by
      gcongr
      · exact add_one_le_exp s
      · simpa only [show (7:ℝ)+1 = 8 from by norm_num] using add_one_le_exp 7
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      gcongr
      push_cast
      nlinarith
lemma budget_card {s L:ℝ} (hs:1000 ≤ s) (hL:1 ≤ L) :
    (s+1)^2*(1+s*L) ≤ 4*s^3*L := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hL
  rw [← sub_nonneg]
  ring_nf
  positivity
structure Scales (s:ℕ) (L d:ℝ) : Prop where
  s_ge:(1000:ℝ) ≤ s
  L_eq:L = 8*s*d
  d_ge:100*(s:ℝ)^2 ≤ d
namespace Scales
variable {s:ℕ} {L d:ℝ}
lemma of_ge (hs:1000 ≤ s) (hL:(s:ℝ)^4 ≤ L) :
    Scales s L (L/(8*s)) := by
  have h:(1000:ℝ) ≤ s := by exact_mod_cast hs
  have hs':(0:ℝ) < s := by linarith only [h]
  refine ⟨h,by field_simp, ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 800*(s:ℝ)^3 := by ring
    _ ≤ s*(s:ℝ)^3 := by gcongr; linarith only [h]
    _ = (s:ℝ)^4 := by ring
    _ ≤ L := hL
variable (h:Scales s L d)
lemma d_ge' (h:Scales s L d) : 100*(s:ℝ) ≤ d :=
  le_trans (by nlinarith only [h.s_ge]) h.d_ge
lemma d_nonneg (h:Scales s L d) : 0 ≤ d :=
  le_trans (by positivity) h.d_ge'
lemma large_gap (h:Scales s L d) : 8000*d ≤ L := by
  rw [h.L_eq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.s_ge]) h.d_nonneg
lemma L_one (h:Scales s L d) : 1 ≤ L := by
  linarith only [h.large_gap,h.d_ge',h.s_ge]
lemma L_nonneg (h:Scales s L d) : 0 ≤ L := zero_le_one.trans h.L_one
lemma gap_size (h:Scales s L d) : 1+(L+d) ≤ 2*L := by
  linarith only [h.large_gap,h.d_ge',h.s_ge]
lemma conj_budget (h:Scales s L d) :
    (s:ℝ)+((s:ℝ)+L/4+(-L+L/4))+L/4 ≤ -d := by
  linarith only [h.large_gap,h.d_ge',h.s_ge]
lemma boundary_budget (h:Scales s L d) (w:ℝ) :
    (⌈exp (d/2)⌉₊ : ℝ)*((s:ℝ)+1)^2*2 *
      exp ((s:ℝ) - d+w) ≤ exp w := by
  calc
    _ ≤ exp (1+d/2)*exp s^2*exp 1*exp ((s:ℝ) - d+w) := by
      gcongr
      · exact ceil_exp_le (by linarith only [h.d_nonneg])
      · exact add_one_le_exp s
      · linarith only [add_one_le_exp 1]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
      gcongr
      push_cast
      linarith only [h.d_ge',h.s_ge]
lemma prefix_budget (h:Scales s L d) {n:ℕ} (hn:(n:ℝ) ≤ exp ((s:ℝ)^2)) :
    (1+n*(((s:ℝ)+1)*exp (1+d)))^(s+1) ≤ exp (L/4) := by
  calc
    _ ≤ (1+exp ((s:ℝ)^2)*(exp s*exp (1+d)))^(s+1) := by
      gcongr
      exact add_one_le_exp s
    _ ≤ exp (1+((s:ℝ)^2+((s:ℝ)+(1+d))))^(s+1) := by
      rw [← exp_add, ← exp_add]
      gcongr
      have := h.d_nonneg
      apply one_plus_exp_le
      positivity
    _ ≤ _ := by
      rw [← exp_nat_mul]
      gcongr
      rw [h.L_eq]
      push_cast
      obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le h.d_ge
      obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le h.s_ge
      rw [← he, ← sub_nonneg]
      ring_nf
      positivity
end Scales
end OAI.ABC.Transport.BoxAux
namespace Matrix
variable {m n α β R S:Type*}
def BlockStrictTriangular [Zero R] [Preorder α] (M:Matrix m m R) (b:m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0
def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M:Matrix m m R) (b:m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1:Matrix m m R) i j
section Depth
variable [Preorder α]
open scoped Classical in
def blockDepth [Fintype m] (b:m → α) (i:m) : ℕ :=
  Finset.card {j | b j < b i}
lemma blockDepth_lt_card [Fintype m] (b:m → α) (i:m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _,fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
lemma blockDepth_lt [Fintype m] {b:m → α} {i j:m} (h:b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_,fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2
end Depth
section Strict
variable {b:m → α} {M N:Matrix m m R} {i j:m}
namespace BlockStrictTriangular
section
variable [Preorder α] [Zero R]
lemma lt (h:M.BlockStrictTriangular b) (hij:M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)
end
end BlockStrictTriangular
end Strict
section Unit
variable [DecidableEq m] [Preorder α] {b:m → α} {M N:Matrix m m R} {i j:m}
lemma blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular,BlockStrictTriangular,sub_apply,sub_eq_zero]
namespace BlockUnitriangular
lemma sub_one [AddGroup R] [One R] (h:M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h
end BlockUnitriangular
end Unit
end Matrix
namespace Matrix
variable {R α ι:Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]
lemma entry_norm_prod_le (l:List (Matrix ι ι R)) {B:ℝ} (hB:0 ≤ B)
    {grade:ι → α} (ht : ∀ A ∈ l,BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j:ι) :
    ‖l.prod i j‖ ≤ (1+l.length*(Fintype.card ι*B))^Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι*B
  have hC:0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1+l.length*C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp; positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil,one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1+l.length*C
    have hx:1 ≤ x := by simp [x]; positivity
    rw [List.prod_cons,show A*l.prod = l.prod+(A - 1)*l.prod by
      rw [Matrix.sub_mul,Matrix.one_mul,add_sub_cancel],
      Matrix.add_apply,List.length_cons,Nat.cast_succ,add_mul,one_mul, ← add_assoc]
    have hh : ‖((A - 1)*l.prod) i j‖ ≤ C*x^(D i) := by
      have hw (k:ι) : ‖(A - 1) i k*l.prod k j‖ ≤ B*x^(D i) := by
        by_cases he:(A - 1) i k = 0
        · rw [he,zero_mul,norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd:D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply,one_apply_ne (ne_of_apply_ne _ hlt.ne),sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C,mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ',pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)
end Matrix
namespace OAI.ABC.Transport.BoxAux
open Matrix (BlockUnitriangular entry_norm_prod_le)
open Decoder OAI.LinearAlgebra Real
abbrev RM (s:ℕ) := Matrix (Fin (s+1)) (Fin (s+1)) ℝ
variable {s:ℕ}
def dilUT (L:ℝ) : G s ℤ →* G s ℝ :=
  (Unitriangular.scale (exp (-L))).comp (Unitriangular.map (Int.castRingHom ℝ))
def dil (L:ℝ) : G s ℤ →* RM s where
  toFun g := (dilUT L g).toMatrix
  map_one' := by rw [map_one,Unitriangular.toMatrix_one]
  map_mul' _ _ := by rw [map_mul,Unitriangular.toMatrix_mul]
lemma dil_root (g:G s ℤ) (r:Root s) (L:ℝ) :
    dil L g r.i r.j = exp (-(r.step*L))*((Decoder.entry g r:ℤ) : ℝ) := by
  rw [← mul_neg,exp_nat_mul]
  rfl
private lemma dil_tri (g:G s ℤ) (L:ℝ) :
    BlockUnitriangular (dil L g) id := by
  intro i j h
  have h':j ≤ i := le_of_not_gt h
  rcases h'.eq_or_lt with rfl | hlt
  · rw [Matrix.one_apply_eq]
    exact (dilUT L g).diag_one _
  · rw [Matrix.one_apply_ne hlt.ne']
    exact (dilUT L g).below_diag_zero hlt
def Bound (A:RM s) (E:ℝ) : Prop :=
  ∀ i j, |A i j| ≤ exp E
variable {A B:RM s} {E F:ℝ}
lemma Bound.mono (h:Bound A E) (hef:E ≤ F) : Bound A F :=
  fun i j => (h i j).trans (exp_le_exp.mpr hef)
lemma Bound.mul (h:Bound A E) (h':Bound B F) :
    Bound (A*B) (s+E+F) := by
  intro i j
  calc
    _ ≤ ∑ k, |A i k*B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k:Fin (s+1),exp E*exp F :=
      Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (h _ _) (h' _ _) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
        Nat.cast_add,Nat.cast_one,add_assoc,exp_add,exp_add]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)
variable {g:G s ℤ} {L:ℝ}
lemma bound_dil_sub
    (h : ∀ r:Root s, |((Decoder.entry g r:ℤ) : ℝ)| ≤ exp (E+r.step*L)) :
    Bound (dil L g - 1) E := by
  intro i j
  rw [Matrix.sub_apply]
  by_cases hij:i < j
  · rw [Matrix.one_apply_ne hij.ne,sub_zero]
    let r:Root s := ⟨i,j,hij⟩
    change |dil L g r.i r.j| ≤ _
    rw [dil_root,abs_mul,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (h r) (exp_pos _).le).trans ?_
    rw [← exp_add,neg_add_eq_sub,add_sub_cancel_right]
  · rw [dil_tri g L hij,sub_self,abs_zero]
    exact (exp_pos _).le
lemma Bound.of_sub (h:Bound (dil L g - 1) E) (hE:0 ≤ E) :
    Bound (dil L g) E := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · have hd:dil L g i i = 1 := (dilUT L g).diag_one _
    rw [hd,abs_one]
    exact one_le_exp hE
  · simpa only [Matrix.sub_apply,Matrix.one_apply_ne hij,sub_zero] using h i j
lemma Bound.root_sub {g':G s ℤ}
    (h:Bound (dil L g - dil L g') E) (r:Root s) :
    |((Decoder.entry g r - Decoder.entry g' r:ℤ) : ℝ)| ≤ exp (E+r.step*L) := by
  rw [Int.cast_sub]
  apply le_of_mul_le_mul_left _ (exp_pos (-(r.step*L)))
  rw [← exp_add,neg_add_eq_sub,add_sub_cancel_right]
  specialize h r.i r.j
  rwa [Matrix.sub_apply,dil_root,dil_root, ← mul_sub,abs_mul,abs_of_pos (exp_pos _)] at h
lemma bound_conj {d:ℝ} (sc:Scales s L d) {z:G s ℤ}
    (hz:Bound (dil L z - 1) (-L+L/4))
    (hg:Bound (dil L g) (L/4)) (hi:Bound (dil L g⁻¹) (L/4)) :
    Bound (dil L (g*z*g⁻¹) - 1) (-d) := by
  have h := ((hg.mul hz).mul hi).mono sc.conj_budget
  rwa [mul_sub,mul_one,sub_mul, ← map_mul, ← map_mul, ← map_mul,
    mul_inv_cancel,map_one] at h
lemma bound_prod {d:ℝ} (sc:Scales s L d)
    (l:List (G s ℤ))
    (hlen:(l.length:ℝ) ≤ exp ((s:ℝ)^2))
    (hh : ∀ x ∈ l,Bound (dil L x) (1+d)) :
    Bound (dil L l.prod) (L/4) := by
  let l' := l.map (dil L)
  have tri : ∀ A ∈ l',BlockUnitriangular A id := by
    intro A hA
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hA
    exact dil_tri x L
  have small : ∀ A ∈ l', ∀ i j, ‖A i j‖ ≤ exp (1+d) := by
    intro A hA
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hA
    exact hh x hx
  rw [map_list_prod]
  intro i j
  refine (entry_norm_prod_le l' (exp_pos _).le tri small i j).trans ?_
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  apply sc.prefix_budget
  simpa only [l',List.length_map] using hlen
open scoped Pointwise
lemma bound_pow {d:ℝ} (sc:Scales s L d)
    {S:Set (G s ℤ)} (hh : ∀ x ∈ S,Bound (dil L x) (1+d))
    {n:ℕ} (hn:(n:ℝ) ≤ exp ((s:ℝ)^2))
    (hg:g ∈ S^n) : Bound (dil L g) (L/4) := by
  obtain ⟨f,rfl⟩ := Set.mem_pow.mp hg
  apply bound_prod sc _ (by simpa using hn)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact hh _ (f i).property
end OAI.ABC.Transport.BoxAux
namespace OAI.ABC.Decoder
namespace Root
variable {s:ℕ}
@[simp] lemma simple_i (i:Fin s) : (simple i).i = i.castSucc := rfl
@[simp] lemma simple_j (i:Fin s) : (simple i).j = i.succ := rfl
@[simp] lemma step_simple (i:Fin s) : (simple i).step = 1 := by
  simp [step]
@[simp] lemma top_i [NeZero s] : (top s).i = 0 := rfl
@[simp] lemma top_j [NeZero s] : (top s).j = Fin.last s := rfl
@[simp] lemma step_top [NeZero s] : (top s).step = s := by
  simp [step]
lemma step_pos (r:Root s) : 0 < r.step := Nat.sub_pos_of_lt r.lt
lemma step_le (r:Root s) : r.step ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ r.j.isLt)
lemma card_le (s:ℕ) : Fintype.card (Root s) ≤ s^2 := by
  let f (r:Root s) : Fin s × Fin s :=
    (⟨r.i,by have := r.lt; omega⟩,⟨r.j.val - 1,by have := r.lt; omega⟩)
  have hf:Function.Injective f := by
    intro r t h
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at h
    exact Root.ext (Fin.ext h.1) (Fin.ext (by have := r.lt; have := t.lt; omega))
  simpa [pow_two] using Fintype.card_le_of_injective _ hf
abbrev Mid (r:Root s) := {k // r.i < k ∧ k < r.j}
def left (r:Root s) (k:r.Mid) : Root s := ⟨r.i,k,k.property.1⟩
def right (r:Root s) (k:r.Mid) : Root s := ⟨k,r.j,k.property.2⟩
@[simp] lemma left_i (r:Root s) (k:r.Mid) : (r.left k).i = r.i := rfl
@[simp] lemma left_j (r:Root s) (k:r.Mid) : (r.left k).j = k.val := rfl
@[simp] lemma right_i (r:Root s) (k:r.Mid) : (r.right k).i = k.val := rfl
@[simp] lemma right_j (r:Root s) (k:r.Mid) : (r.right k).j = r.j := rfl
lemma step_add (r:Root s) (k:r.Mid) :
    (r.left k).step+(r.right k).step = r.step := by
  simp only [step,left_i,left_j,right_i,right_j]
  have := k.property
  omega
lemma step_left_lt (r:Root s) (k:r.Mid) : (r.left k).step < r.step := by
  have := r.step_add k
  have := (r.right k).step_pos
  omega
lemma step_right_lt (r:Root s) (k:r.Mid) : (r.right k).step < r.step := by
  have := r.step_add k
  have := (r.left k).step_pos
  omega
end Root
end OAI.ABC.Decoder
namespace OAI.ABC.Decoder
open OAI.LinearAlgebra
variable {s:ℕ} {R S:Type*} [CommRing R] [CommRing S]
lemma entry_ext {g h:G s R} (hgh : ∀ r,entry g r = entry h r) : g = h :=
  Unitriangular.ext_lt fun i j hij => hgh ⟨i,j,hij⟩
@[simp] lemma entry_ofEntry (f:Root s → R) (r:Root s) :
    entry (G.ofEntry f) r = f r :=
  Unitriangular.ofUpper_apply _ r.lt
@[simp] lemma ofEntry_entry (g:G s R) : G.ofEntry (entry g) = g :=
  entry_ext fun _ => entry_ofEntry ..
@[simp] lemma entry_map (f:R →+* S) (g:G s R) (r:Root s) :
    entry (Unitriangular.map f g) r = f (entry g r) := rfl
@[simp] lemma entry_one (r:Root s) : entry (1:G s R) r = 0 :=
  Unitriangular.one_apply_ne r.lt.ne
lemma entry_mul (g h:G s R) (r:Root s) :
    entry (g*h) r = entry g r+entry h r +
      ∑ k,entry g (r.left k)*entry h (r.right k) := by
  let f (k:Fin (s+1)) := g r.i k*h k r.j
  change ∑ k,f k = g r.i r.j+h r.i r.j + ∑ k:r.Mid,f k.val
  have heq (k) : f k =
      (if r.j = k then g r.i r.j else 0)+(if r.i = k then h r.i r.j else 0) +
      (if r.i < k ∧ k < r.j then f k else 0) := by
    by_cases hkj:r.j = k
    · subst k
      simp [f,r.lt.ne]
    by_cases hik:r.i = k
    · subst k
      simp [f,r.lt.ne']
    rw [if_neg hkj,if_neg hik,add_zero,zero_add]
    split
    · rfl
    · rcases lt_or_gt_of_ne hik with hi|hi
      · have hj:r.j < k := by omega
        simp only [f,h.below_diag_zero hj,mul_zero]
      · simp only [f,g.below_diag_zero hi,zero_mul]
  rw [Fintype.sum_congr _ _ heq,Finset.sum_add_distrib,Finset.sum_add_distrib]
  simp
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _
namespace Root
lemma mat_elem (r:Root s) (x:R) :
    (r.elem x).toMatrix = Matrix.transvection r.i r.j x := rfl
lemma entry_elem (r:Root s) (x:R) (t:Root s) :
    entry (r.elem x) t = if r = t then x else 0 := by
  rw [entry,mat_elem,Matrix.transvection,Matrix.add_apply,
    Matrix.one_apply_ne t.lt.ne,zero_add,Matrix.single_apply]
  simp only [Root.ext_iff]
@[simp] lemma elem_zero (r:Root s) : r.elem (0:R) = 1 := by
  apply Unitriangular.toMatrix_injective
  rw [mat_elem,Unitriangular.toMatrix_one,Matrix.transvection_zero]
lemma elem_add (r:Root s) (x y:R) : r.elem (x+y) = r.elem x*r.elem y :=
  Unitriangular.toMatrix_injective (Matrix.transvection_mul_transvection_same _ _ r.lt.ne x y).symm
@[simp] lemma elem_neg (r:Root s) (x:R) : r.elem (-x) = (r.elem x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← elem_add,neg_add_cancel,elem_zero]
@[simp] lemma map_elem (f:R →+* S) (r:Root s) (x:R) :
    Unitriangular.map f (r.elem x) = r.elem (f x) :=
  entry_ext fun t => by simp [entry_elem,apply_ite f]
end Root
@[simp] lemma simple_zero (i:Fin s) : simple i (0:R) = 1 := Root.elem_zero ..
lemma simple_add (i:Fin s) (x y:R) :
    simple i (x+y) = simple i x*simple i y :=
  Root.elem_add ..
@[simp] lemma simple_neg (i:Fin s) (x:R) : simple i (-x) = (simple i x)⁻¹ :=
  Root.elem_neg ..
variable (s) [NeZero s]
lemma entry_central (x:R) (r:Root s) :
    entry (central s x) r = if Root.top s = r then x else 0 :=
  Root.entry_elem ..
lemma entry_central_mul (x:R) (g:G s R) (r:Root s) :
    entry (central s x*g) r = (if Root.top s = r then x else 0)+entry g r := by
  rw [entry_mul,entry_central,add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h:Root.top s ≠ r.left k := by
    have hlt:(r.left k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_left_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central,if_neg h,zero_mul]
lemma entry_mul_central (g:G s R) (x:R) (r:Root s) :
    entry (g*central s x) r = entry g r+if Root.top s = r then x else 0 := by
  rw [entry_mul,entry_central,add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h:Root.top s ≠ r.right k := by
    have hlt:(r.right k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_right_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central,if_neg h,mul_zero]
lemma central_comm (x:R) (g:G s R) :
    central s x*g = g*central s x :=
  entry_ext fun r => by rw [entry_central_mul,entry_mul_central,add_comm]
end OAI.ABC.Decoder
namespace OAI.Transcendence
open Function
def Rare {X:Type*} (A:ℕ) (p:X → Prop) : Prop :=
  A*Nat.card (Subtype p) ≤ Nat.card X
namespace Rare
variable {X Y:Type*} {A B:ℕ} {p q:X → Prop}
lemma mono [Finite X] (h:Rare A p) (hq : ∀ x,q x → p x) : Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s := q) (t := p) (Set.toFinite _) (fun _ => hq _))).trans h
protected lemma equiv (h:Rare A p) (e:Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e',Nat.card_congr e]
  exact h
lemma fst (h:Rare A p) (Y:Type*) : Rare A (fun z:X × Y => p z.1) := by
  let e : {z:X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1,z.2⟩,z.1.2),fun z => ⟨(z.1.1,z.2),z.1.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Rare,Nat.card_congr e,Nat.card_prod,Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h
lemma eval {Z:Y → Type*} {y:Y} {r:Z y → Prop} (h:Rare A r) :
    Rare A (fun f:(y':Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)
protected lemma «exists» [Finite X] [Fintype Y] {r:Y → X → Prop}
    (h : ∀ y,Rare (A*Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y,r y x) := by
  let f:(Σ y,Subtype (r y)) → {x // ∃ y,r y x} := fun z => ⟨z.2.1,z.1,z.2.2⟩
  have hf:Surjective f := by rintro ⟨x,y,hy⟩; exact ⟨⟨y,x,hy⟩,rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc,mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)
protected lemma or [Finite X] (hp:Rare (A*2) p) (hq:Rare (A*2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b:Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)
lemma fin_lt {n t:ℕ} (h:A*t ≤ n) : Rare A (fun x:Fin n => x.val < t) := by
  let f : {x:Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1,x.2⟩
  have hf:Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa
lemma fin_boundary {n t:ℕ} (h:A*2*t ≤ n) :
    Rare A (fun x:Fin n => x.val < t ∨ n ≤ x.val+t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val+t at hx
    change n - (x.val+1) < t
    omega)
end Rare
end OAI.Transcendence
namespace OAI.ABC.Transport.Box
open Real Decoder BoxAux
variable {s:ℕ} {L d B:ℝ}
lemma root_card_aux (s:ℕ) :
    Fintype.card (Root s) ≤ (s+1)^2 :=
  (Root.card_le s).trans (by gcongr; omega)
private lemma width_le (hB:0 ≤ B) (r:Root s) :
    (boxWidth B r:ℝ) ≤ exp (1+s*B) :=
  (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hB)).trans (by
    gcongr
    exact r.step_le)
lemma card_bound (sc:Scales s L d) :
    Real.log (Fintype.card (Box s L)) ≤ 4*(s:ℝ)^3*L := by
  have hc:0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp hc).mpr
  rw [Fintype.card_congr equivCoord,Fintype.card_pi,Nat.cast_prod]
  simp only [Fintype.card_fin]
  have hL := sc.L_nonneg
  calc
    _ ≤ ∏ _r:Root s,exp (1+s*L) :=
      Finset.prod_le_prod (by intros; positivity) (fun r _ => width_le hL r)
    _ ≤ _ := by
      rw [Finset.prod_const,Finset.card_univ, ← exp_nat_mul,exp_le_exp]
      exact le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast root_card_aux s) (by positivity))
        (budget_card sc.s_ge sc.L_one)
lemma entry_val (g:Box s B) (r:Root s) :
    Decoder.entry g.val r = (g.coord r).val := by
  rw [val,entry_ofEntry]
private lemma val_injective:Function.Injective (val:Box s B → _) := by
  intro x y h
  apply equivCoord.injective
  change x.coord = y.coord
  funext r
  apply Fin.ext
  have he := congrArg (fun g:G s ℤ => Decoder.entry g r) h
  simpa [entry_val] using he
lemma coord_lt (g:Box s B) (r:Root s) :
    ((g.coord r).val:ℝ) < exp (r.step*B) :=
  Nat.lt_ceil.mp (g.coord r).isLt
private lemma val_exists (g:G s ℤ)
    (h : ∀ r,0 ≤ Decoder.entry g r ∧ Decoder.entry g r < boxWidth B r) :
    ∃ x:Box s B,x.val = g := by
  let x:Box s B := ⟨fun r => ⟨(Decoder.entry g r).toNat,by have := h r; omega⟩⟩
  refine ⟨x,entry_ext ?_⟩
  intro r
  rw [entry_val]
  exact Int.toNat_of_nonneg (h r).1
lemma bound_box_sub (x:Box s L) (h:L ≤ B) :
    Bound (dil B x.val - 1) (L - B) := by
  apply bound_dil_sub
  intro r
  rw [entry_val,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (coord_lt x r).le.trans
  have hr:(1:ℝ) ≤ r.step := by exact_mod_cast r.step_pos
  apply exp_le_exp.mpr
  nlinarith only [hr,h]
private lemma bound_box (x:Box s B) :
    Bound (dil B x.val) 0 := by
  have h := bound_box_sub x le_rfl
  rw [sub_self] at h
  exact h.of_sub le_rfl
private def margin (B d:ℝ) (r:Root s) : ℕ :=
  ⌊exp (s - d+r.step*B)⌋₊
private def boundary (d:ℝ) (x:Box s B) : Prop :=
  ∃ r,(x.coord r).val < margin B d r ∨
    boxWidth B r ≤ (x.coord r).val+margin B d r
open OAI.Transcendence in
private lemma rare_boundary (sc:Scales s L d) :
    Rare ⌈exp (d/2)⌉₊ (fun x:Box s B => boundary d x) := by
  let A := ⌈exp (d/2)⌉₊
  have h (r:Root s) :
      A*Fintype.card (Root s)*2*margin B d r ≤ boxWidth B r := by
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ A*((s:ℝ)+1)^2*2*exp (s - d+r.step*B) := by
        gcongr
        · exact_mod_cast root_card_aux s
        · exact Nat.floor_le (exp_pos _).le
      _ ≤ _ := le_trans (sc.boundary_budget _) (Nat.le_ceil _)
  have hall:Rare A (fun f:(r:Root s) → Fin (boxWidth B r) =>
      ∃ r,(f r).val < margin B d r ∨ boxWidth B r ≤ (f r).val+margin B d r) :=
    Rare.exists fun r => Rare.eval (Z := fun r => Fin (boxWidth B r)) (y := r)
      (Rare.fin_boundary (h r))
  exact hall.equiv equivCoord
private lemma boundary_card (sc:Scales s L d) :
    (Nat.card {x:Box s B // boundary d x} : ℝ) ≤
      exp (-(d/2))*Fintype.card (Box s B) := by
  apply le_of_mul_le_mul_left _ (exp_pos (d/2))
  rw [← mul_assoc, ← exp_add,add_neg_cancel,exp_zero,one_mul,
    ← Nat.card_eq_fintype_card]
  exact le_trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    (by rw [← Nat.cast_mul,Nat.cast_le]; exact rare_boundary sc)
private lemma match_of_displacement (sc:Scales s L d)
    {f:Box s B → G s ℤ}
    (hi:Function.Injective f)
    (hf : ∀ x,Bound (dil B (f x) - dil B x.val) (s - d)) :
    Match f val (exp (-(d/2))) := by
  apply Match.of_partial hi _ (boundary_card sc)
  intro x hx
  apply val_exists
  intro r
  have near:(Decoder.entry (f x) r - Decoder.entry x.val r).natAbs ≤ margin B d r := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact (hf x).root_sub r
  rw [entry_val] at near
  unfold boundary at hx
  push Not at hx
  specialize hx r
  omega
lemma match_left (sc:Scales s L d) {z:G s ℤ}
    (hz:Bound (dil B z - 1) (-d)) :
    Match (fun x:Box s B => z*x.val) val (exp (-(d/2))) := by
  apply match_of_displacement sc
  · exact (mul_right_injective z).comp val_injective
  intro x
  rw [map_mul, ← sub_one_mul,sub_eq_add_neg (s:ℝ)]
  simpa only [add_zero] using hz.mul (bound_box x)
lemma match_right (sc:Scales s L d) {z:G s ℤ}
    (hz:Bound (dil B z - 1) (-d)) :
    Match (fun x:Box s B => x.val*z) val (exp (-(d/2))) := by
  apply match_of_displacement sc
  · exact (mul_left_injective z).comp val_injective
  intro x
  rw [map_mul, ← mul_sub_one,sub_eq_add_neg (s:ℝ)]
  simpa only [add_zero] using (bound_box x).mul hz
end OAI.ABC.Transport.Box
namespace OAI.ABC.Transport.BoxAux
open scoped Pointwise
open Decoder OAI.LinearAlgebra
variable {s:ℕ}
section
variable {R:Type*} [CommRing R]
lemma elem_commutator (r:Root s) (k:r.Mid) (x y:R) :
    (r.left k).elem x*(r.right k).elem y *
      ((r.left k).elem x)⁻¹*((r.right k).elem y)⁻¹ =
    r.elem (x*y) := by
  rw [mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Unitriangular.toMatrix_injective
  simp only [Unitriangular.toMatrix_mul,Root.mat_elem,Matrix.transvection,
    Root.left_i,Root.left_j,
    Root.right_i,Root.right_j,mul_add,mul_one,add_mul,one_mul,
    Matrix.single_mul_single_same,ne_eq,k.property.2.ne',not_false_eq_true,
    Matrix.single_mul_single_of_ne,add_zero,r.lt.ne']
  ac_rfl
lemma mem_pow_card_root (S:Set (G s R)) (g:G s R)
    (h : ∀ r:Root s,r.elem (Decoder.entry g r) ∈ S) :
    g ∈ S^Fintype.card (Root s) := by
  let part (t:Finset (Root s)) : G s R :=
    G.ofEntry fun r => if r ∈ t then Decoder.entry g r else 0
  suffices hall : ∀ t,part t ∈ S^t.card by
    simpa [part] using hall Finset.univ
  intro t
  induction t using Finset.induction_on_max_value Root.i with
  | empty =>
    simp only [Finset.card_empty,pow_zero,Set.mem_one]
    apply entry_ext
    intro r
    simp [part]
  | insert r t hr hmax ih =>
    rw [Finset.card_insert_of_notMem hr,pow_succ']
    refine ⟨_,h r,_,ih,entry_ext ?_⟩
    intro q
    rw [entry_mul,Finset.sum_eq_zero,add_zero]
    · by_cases he:r = q
      · subst q; simp [part,Root.entry_elem,hr]
      · simp [part,Root.entry_elem,he,Ne.symm he]
    · intro k _
      rw [Root.entry_elem]
      split
      · subst r
        have hn:q.right k ∉ t := fun ht => k.property.1.not_ge (hmax _ ht)
        simp [part,hn]
      · exact zero_mul _
end
private lemma simple_of_step_one (r:Root s) (h:r.step = 1) :
    ∃ i,r = Root.simple i := by
  unfold Root.step at h
  refine ⟨⟨r.i.val,by omega⟩,Root.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  change _ = r.i.val+1
  omega
private lemma split_right (r:Root s) (h:1 < r.step) :
    ∃ k:r.Mid,(r.right k).step = 1 := by
  unfold Root.step at h
  refine ⟨⟨⟨r.j.val - 1,by omega⟩, ?_, ?_⟩, ?_⟩
  · change r.i.val < r.j.val - 1
    omega
  · change r.j.val - 1 < r.j.val
    omega
  · change r.j.val - (r.j.val - 1) = 1
    omega
def letters (s M:ℕ) : Set (G s ℤ) :=
  {z | ∃ (i:Fin s) (t:ℤ),t.natAbs ≤ M ∧ z = simple i t}
lemma one_letters (s M:ℕ) [NeZero s] : 1 ∈ letters s M :=
  ⟨0,0,Nat.zero_le _,(simple_zero _).symm⟩
lemma inv_letters_pow {M n:ℕ} {z:G s ℤ} (h:z ∈ letters s M^n) :
    z⁻¹ ∈ letters s M^n := by
  have hs:(letters s M)⁻¹ ⊆ letters s M := by
    rintro x ⟨i,t,ht,hz⟩
    exact ⟨i, -t,by simpa using ht,by rw [simple_neg, ← hz,inv_inv]⟩
  refine Set.pow_subset_pow_left hs ?_
  simpa only [inv_pow,Set.inv_mem_inv] using h
private lemma comm_cost (r:Root s) (k:r.Mid) {M m:ℕ} {x y:ℤ}
    (hx:(r.left k).elem x ∈ letters s M^m)
    (hy:(r.right k).elem y ∈ letters s M^m) :
    r.elem (x*y) ∈ letters s M^(4*m) := by
  rw [← elem_commutator r k,show 4*m = m+m+m+m by omega,
    pow_add,pow_add,pow_add]
  exact Set.mul_mem_mul
    (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv_letters_pow hx)) (inv_letters_pow hy)
lemma elem_cost [NeZero s] {M:ℕ} (hM:0 < M)
    (w:ℕ) (r:Root s) (hw:r.step ≤ w) (n:ℕ) (hn:n ≤ M^r.step) :
    r.elem (n:ℤ) ∈ letters s M^(8^w:ℕ) := by
  induction w generalizing r n with
  | zero => have := r.step_pos; omega
  | succ w ih =>
    rcases (Nat.succ_le_of_lt r.step_pos).eq_or_lt with he | he
    · obtain ⟨i,rfl⟩ := simple_of_step_one r he.symm
      apply Set.subset_pow (one_letters ..) (pow_ne_zero _ (by decide))
      exact ⟨i,n,by simpa using hn,rfl⟩
    obtain ⟨k,hright⟩ := split_right r he
    have hpair (x y:ℕ) (hx:x ≤ M^(r.left k).step) (hy:y ≤ M) :
        r.elem ((x*y:ℕ) : ℤ) ∈ letters s M^(4*8^w:ℕ) := by
      rw [Nat.cast_mul]
      exact comm_cost r k
        (ih _ (by have := r.step_left_lt k; omega) _ hx)
        (ih _ (by omega) _ (by simpa only [hright,pow_one] using hy))
    have hq:n/M ≤ M^(r.left k).step := Nat.div_le_of_le_mul (by
      rw [← pow_succ', ← hright,r.step_add]
      exact hn)
    rw [show n = n/M*M+1*(n % M) by rw [one_mul,Nat.div_add_mod'],
      Nat.cast_add,Root.elem_add,
      show (8:ℕ)^(w+1) = 4*8^w+4*8^w by rw [pow_succ]; omega,
      pow_add]
    exact Set.mul_mem_mul (hpair _ _ hq le_rfl)
      (hpair 1 _ (Nat.one_le_pow _ _ hM) (Nat.mod_lt _ hM).le)
lemma prefixes {α:Type*} [Monoid α] (S:Set α) (hone:1 ∈ S)
    {x:α} {n:ℕ} (h:x ∈ S^n) :
    ∃ F:ℕ → α,F 0 = 1 ∧ F n = x ∧
      (∀ k,F k ∈ S^n) ∧ ∀ k, ∃ z ∈ S,F (k+1) = F k*z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,Set.mem_one] at h
    refine ⟨fun _ => 1,rfl,h.symm,fun _ => Set.one_mem_pow hone,fun _ => ?_⟩
    exact ⟨1,hone,(one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨F,h0,hn,he,hs⟩ := ih hb
    let F':ℕ → α
      | 0 => 1
      | k+1 => a*F k
    refine ⟨F',rfl,congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a,ha,by simp [F',h0]⟩
      obtain ⟨z,hz,hF⟩ := hs k
      exact ⟨z,hz,by simp [F',hF,mul_assoc]⟩
end OAI.ABC.Transport.BoxAux
namespace OAI.ABC.Transport
open scoped Pointwise
open Real Decoder BoxAux
variable {s:ℕ} {L d:ℝ}
private lemma length_bound (hs:(1000:ℝ) ≤ s) :
    (wordLength s:ℝ) ≤ exp ((s:ℝ)^2) := by
  simpa [wordLength] using budget_length hs
private lemma mask_cost [NeZero s] (u:Box s L) :
    u.val ∈ letters s ⌈exp L⌉₊ ^ wordLength s := by
  have hm:0 < ⌈exp L⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  unfold wordLength
  rw [mul_comm,pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow (one_letters ..)) (Box.root_card_aux s)
  apply mem_pow_card_root
  intro r
  rw [Box.entry_val]
  apply elem_cost hm s r r.step_le
  rw [← Nat.cast_le (α := ℝ),Nat.cast_pow]
  apply (u.coord_lt r).le.trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _
private lemma bound_elem (hL:0 ≤ L) {t:ℤ} {E:ℝ}
    (h : |(t:ℝ)| ≤ exp (E+L)) (r:Root s) :
    Bound (dil L (r.elem t) - 1) E := by
  apply bound_dil_sub
  intro q
  rw [Root.entry_elem]
  split
  · apply h.trans
    have:(1:ℝ) ≤ q.step := by exact_mod_cast q.step_pos
    gcongr
    exact le_mul_of_one_le_left hL this
  · simp only [Int.cast_zero,abs_zero]
    positivity
private lemma size_letter (sc:Scales s L d) {t:ℤ}
    (h:t.natAbs ≤ ⌈exp (L+d)⌉₊) :
    |(t:ℝ)| ≤ exp (1+(L+d)) :=
  le_trans (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr h)
    (ceil_exp_le (add_nonneg sc.L_nonneg sc.d_nonneg))
private lemma bound_prefix (sc:Scales s L d) {g:G s ℤ}
    (h:g ∈ letters s ⌈exp (L+d)⌉₊ ^ wordLength s) :
    Bound (dil L g) (L/4) := by
  apply bound_pow sc _ (length_bound sc.s_ge) h
  rintro _ ⟨i,t,ht,rfl⟩
  apply Bound.of_sub _ (add_nonneg zero_le_one sc.d_nonneg)
  apply bound_elem sc.L_nonneg
  rw [add_assoc,add_comm d]
  exact size_letter sc ht
private lemma node_match (sc:Scales s L d) {g:G s ℤ}
    (h:g ∈ letters s ⌈exp (L+d)⌉₊ ^ wordLength s)
    (i:Fin s) (j:ℤ) (hj : |(j:ℝ)| ≤ exp (L/4)) :
    Match (fun x:Box s L => x.val*g) (fun x => x.val*g*simple i j)
      (exp (-(d/2))) := by
  have hb:Bound (dil L (g*simple i j*g⁻¹) - 1) (-d) := by
    apply bound_conj sc _ (bound_prefix sc h)
      (bound_prefix sc (inv_letters_pow h))
    apply bound_elem sc.L_nonneg
    rwa [show -L+L/4+L = L/4 by ring]
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using
    ((Box.match_right sc hb).symm.map (· * g))
private lemma leak_eq : -L/(16*s) = -(L/(8*s)/2) := by
  ring
private lemma step_eq :
    (1+1/(8*(s:ℝ)))*L = L+L/(8*s) := by ring
lemma boxTheorems:BoxTheorems where
  wordLength_le hs := length_bound (by exact_mod_cast hs)
  log_card hs hL := Box.card_bound (Scales.of_ge hs hL)
  match_central hs hL y hy := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Match.symm
    apply Box.match_left sc
    apply bound_elem sc.L_nonneg
    exact hy.trans (exp_le_exp.mpr (by linarith only [sc.large_gap,sc.d_nonneg]))
  match_mul {s L L'} hs hL hL' g := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Box.match_left sc
    rw [hL',step_eq]
    simpa only [sub_add_eq_sub_sub,sub_self,zero_sub] using
      g.bound_box_sub (le_add_of_nonneg_right sc.d_nonneg)
  exists_word {s L L'} hs hL hL' u := by
    have:NeZero s := ⟨by omega⟩
    have sc := Scales.of_ge hs hL
    rw [step_eq] at hL'
    subst L'
    obtain ⟨F,h0,hend,hmem,hstep⟩ :=
      prefixes _ (one_letters ..) (mask_cost u)
    refine ⟨F,h0,hend, ?_, ?_⟩
    · intro k
      obtain ⟨_,⟨i,t,ht,rfl⟩,he⟩ := hstep k
      exact ⟨i,t,(size_letter sc ht).trans (exp_le_exp.mpr sc.gap_size),he⟩
    · intro k i j hj
      rw [leak_eq]
      exact node_match sc (hmem k) i j hj
end OAI.ABC.Transport
namespace OAI.ABC.Decoder
structure Packet (G:Type) (p:ℕ) [Fact p.Prime] where
  V:Type
  B:Type
  [finV:Fintype V]
  [finB:Fintype B]
  [inhV:Nonempty V]
  [inhB:Nonempty B]
  [decV:DecidableEq V]
  [decB:DecidableEq B]
  π:Matrix B V (ZMod p)
  F:G → Matrix V B (ZMod p)
  left_inv (g:G) : π*F g = 1
instance inst_Packet_finV:type_of% @Packet.finV := @Packet.finV
instance inst_Packet_finB:type_of% @Packet.finB := @Packet.finB
instance inst_Packet_inhV:type_of% @Packet.inhV := @Packet.inhV
instance inst_Packet_inhB:type_of% @Packet.inhB := @Packet.inhB
instance inst_Packet_decV:type_of% @Packet.decV := @Packet.decV
instance inst_Packet_decB:type_of% @Packet.decB := @Packet.decB
abbrev PacketSys (G:Type) := ∀ (p:ℕ) [Fact p.Prime],Packet G p
end OAI.ABC.Decoder
namespace OAI.ABC.Decoder
open Polynomial
structure Packet.Strong {s p:ℕ} [Fact p.Prime] (P:Packet (G s ℤ) p)
    (a:ℝ) (q:ℕ) : Prop where
  dim:(Fintype.card P.V:ℝ) ≤ (8*(s:ℝ)^2/a)^(s^3:ℕ)*Fintype.card P.B
  pop:Fintype.card P.V ≤ (4*s^2*q*p^s+1)^(s^3)
  line : ∀ (σ:ℝ),0 < σ → σ ≤ a/(2*(s:ℝ)^3) → (s:ℝ)^3 ≤ σ*q →
    ∃ B:G s ℤ → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g,LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g,(Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1+4*(s:ℝ)^3*σ/a)*Fintype.card P.B) ∧
      ∀ (g:G s ℤ) (i:Fin s) (t:ℤ) (b:P.B),
        ∃ w:P.V → Polynomial (ZMod p),
          (∀ v,(w v).natDegree ≤ 4*s^2*q) ∧
          (∀ v,(w v).eval (t:ZMod p) = P.F (g*simple i t) v b) ∧
          ∀ (x:ℤ) (h:ℕ),(h:ℝ)+1 ≤ σ*q →
            (fun v => (taylor (x:ZMod p) (w v)).coeff h) ∈ B (g*simple i x)
def PacketSys.Strong {s:ℕ} (P:PacketSys (G s ℤ))
    (a:ℝ) (q:ℕ) : Prop :=
  ∀ (p:ℕ) [Fact p.Prime],(P p).Strong a q
end OAI.ABC.Decoder
namespace OAI.ABC.Transport
open Decoder OAI.Transcendence.MatrixApprox Filter
variable {G ι κ:Type} [Mul G] [Fintype ι] [Fintype κ]
def Leaks {p:ℕ} [Fact p.Prime] (P:Packet G p) (x y:ι → G)
    (R:Matrix ι ι ℤ) (ℓ:ℝ) : Prop :=
  LowRank (ℓ*Fintype.card ι*Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))
structure Good (P:PacketSys G) (x y:ι → G)
    (R:Matrix ι ι ℤ) (h ℓ:ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row:RowCost R h
  leaks : ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] (g:G),Leaks (P p) (g*x ·) (g*y ·) R ℓ
def Trip (P:PacketSys G) (x y:ι → G) (h ℓ:ℝ) : Prop :=
  ∃ R,Good P x y R h ℓ
structure Ride (P:PacketSys G) (x y:ι → G) (h ℓ:ℝ) : Prop where
  forward:Trip P x y h ℓ
  backward:Trip P y x h ℓ
structure Shuttle (P:PacketSys G) (x:ι → G) (y:κ → G) (h ℓ:ℝ) (D:ℕ) : Prop where
  pos:0 < D
  left:Fintype.card ι ∣ D
  right:Fintype.card κ ∣ D
  ride {τ:Type} [Fintype τ] {f:τ → ι} {g:τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride P (x ∘ f) (y ∘ g) h ℓ
end OAI.ABC.Transport
namespace OAI.ABC.Transport.Expansion
open Decoder Filter
def Spec:Prop :=
  ∀ {s:ℕ} {a R L:ℝ},10^6 ≤ s → 0 < a → a ≤ 1/4 →
    (s:ℝ) ≤ R → 1/a ≤ R → R^8 ≤ L →
    ∀ (j:ℕ) {L':ℝ},L' = (1+1/(8*(s:ℝ)))^j*L →
      ∃ e:ℕ, ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G s ℤ),P.Strong a q →
        ∃ D:ℕ,D ≤ q^e ∧
          Shuttle P (fun g:Box s L => g.val) (fun g:Box s L' => g.val)
            ((q:ℝ)*L'*Real.exp L) (Real.exp (-L/(64*(s:ℝ)))) D
end OAI.ABC.Transport.Expansion
namespace OAI.ABC.Transport.Hermite
open Decoder Filter
def Spec:Prop :=
  ∀ {s:ℕ} {a σ:ℝ},2 ≤ s → 0 < a → a ≤ 1/4 →
    0 < σ → σ ≤ a/(2*(s:ℝ)^3) →
    ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G s ℤ),P.Strong a q →
      ∃ m ν:ℕ,0 < m ∧ 0 < ν ∧
        (m:ℝ) ≤ 12*(s:ℝ)^2/σ^2 ∧ (ν:ℝ) ≤ σ*q ∧
        ∀ (i:Fin s) (g:G s ℤ) (t:ℤ),
          Ride P (fun j:Fin m × Fin ν => g*simple i (j.1.val:ℤ))
            (fun j => g*simple i (t+j.1.val))
            (10*m*ν*Real.log (2+m + |(t:ℝ)|))
            (10*(s:ℝ)^3*σ/a)
end OAI.ABC.Transport.Hermite
namespace OAI.ABC.Transport.Expansion
open Real (exp log)
def level (s L:ℝ) (i:ℕ) : ℝ := (1+1/(8*s))^i*L
def strip (s X:ℝ) : ℝ := exp (-X/(16*s))
def fee (s a X σ:ℝ) : ℝ :=
  strip s X+10*s^3*σ/a+strip s X
def charge (X m ν:ℝ) : ℝ :=
  10*m*ν*log (2+m+exp (2*X))
structure Funded (s a X σ h ℓ:ℝ) : Prop where
  scale:s^4 ≤ X
  pos:0 < σ
  small:σ ≤ a/(2*s^3)
  tiny:σ ≤ 1
  offsets:12*s^2/σ^2 ≤ exp (X/4)
  height {N q m ν:ℝ} (hN:0 ≤ N) (hcap:N ≤ exp (s^2)) (hq:0 ≤ q)
      (hm:0 ≤ m) (hν:0 ≤ ν) (hnodes:m ≤ 12*s^2/σ^2)
      (hsamples:ν ≤ σ*q) : N*charge X m ν ≤ q*h
  leakage {N:ℝ} (hN:0 ≤ N) (hcap:N ≤ exp (s^2)) :
    N*fee s a X σ+strip s X ≤ ℓ
def PathBudgets (s a L:ℝ) (j:ℕ) (σ h ℓ:ℕ → ℝ) : Prop :=
  (∀ i < j,Funded s a (level s L i) (σ i) (h i) (ℓ i)) ∧
  (∑ i ∈ Finset.range j,h i) ≤ level s L j*exp L ∧
  (∑ i ∈ Finset.range j,ℓ i) ≤ exp (-L/(64*s))
def Scheduled (s a L:ℝ) (j:ℕ) : Prop :=
  ∃ σ h ℓ:ℕ → ℝ,PathBudgets s a L j σ h ℓ
def ScheduledWithLowerBound (s a L:ℝ) (j:ℕ) : Prop :=
  ∃ σ h ℓ:ℕ → ℝ,
    (∀ i < j,strip s L*Real.sqrt (level s L i/level s L j) ≤ σ i) ∧
    PathBudgets s a L j σ h ℓ
end OAI.ABC.Transport.Expansion
namespace OAI.ABC.Transport
open Matrix
open scoped Kronecker
variable {ι κ τ V B K:Type}
section Discrepancy
variable [CommRing K]
lemma discrepancy_apply (x y:ι → Matrix V B K) (R:Matrix ι ι K)
    (i:ι × V) (j:ι × B) :
    discrepancy x y R i j =
      R i.1 j.1*(x j.1 i.2 j.2 - y i.1 i.2 j.2) := rfl
lemma discrepancy_mul [Fintype ι] [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B]
    (x y z:ι → Matrix V B K) (R S:Matrix ι ι K) :
    discrepancy x z (S*R) =
      (S ⊗ₖ (1:Matrix V V K))*discrepancy x y R +
      discrepancy y z S*(R ⊗ₖ (1:Matrix B B K)) := by
  ext ⟨i,v⟩ ⟨j,b⟩
  simp only [discrepancy_apply,mul_apply,Matrix.add_apply,Fintype.sum_prod_type,
    Finset.sum_mul,kroneckerMap_apply,one_apply,mul_ite,ite_mul,zero_mul,
    mul_zero,mul_one,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring
lemma discrepancy_blockDiagonal [DecidableEq κ]
    (x y:ι × κ → Matrix V B K) (R:κ → Matrix ι ι K) :
    discrepancy x y (blockDiagonal R) =
      (blockDiagonal fun k =>
        discrepancy (fun i => x (i,k)) (fun i => y (i,k)) (R k)).submatrix
          (fun u => ((u.1.1,u.2),u.1.2)) (fun u => ((u.1.1,u.2),u.1.2)) := by
  ext ⟨⟨i,k⟩,v⟩ ⟨⟨j,l⟩,b⟩
  simp only [submatrix_apply,blockDiagonal_apply,discrepancy_apply]
  by_cases h:k = l
  · subst l
    simp only [ite_true]
  · rw [if_neg h,if_neg h,zero_mul]
end Discrepancy
section Reduction
variable (p:ℕ)
lemma red_one [DecidableEq ι] : red p (1:Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)
lemma red_mul [Fintype κ] (R:Matrix ι κ ℤ) (S:Matrix κ τ ℤ) :
    red p (R*S) = red p R*red p S :=
  Matrix.map_mul
lemma red_blockDiagonal [DecidableEq κ] (R:κ → Matrix ι τ ℤ) :
    red p (blockDiagonal R) = blockDiagonal (fun k => red p (R k)) :=
  blockDiagonal_map _ _ (_root_.map_zero _)
end Reduction
namespace RowCost
variable [Fintype κ] {R:Matrix ι κ ℤ} {h k:ℝ}
lemma mono (hR:RowCost R h) (hh:h ≤ k) : RowCost R k :=
  fun i => (hR i).trans (Real.exp_le_exp.mpr hh)
lemma entry_le (hR:RowCost R h) (i:ι) (j:κ) :
    |(R i j:ℝ)| ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => abs_nonneg (R i x:ℝ)) (Finset.mem_univ j)).trans (hR i)
lemma one [DecidableEq κ] : RowCost (1:Matrix κ κ ℤ) 0 := by
  intro i
  simp [one_apply,apply_ite]
lemma submatrix {σ:Type} [Fintype σ] (hR:RowCost R h)
    (f:τ → ι) (g:σ ≃ κ) : RowCost (R.submatrix f g) h := by
  intro t
  exact le_trans (g.sum_comp (fun j => |(R (f t) j:ℝ)|)).le (hR (f t))
lemma blockDiagonal [Fintype τ] [DecidableEq τ] {Q:τ → Matrix ι κ ℤ}
    (hQ : ∀ t,RowCost (Q t) h) : RowCost (blockDiagonal Q) h := by
  rintro ⟨i,t⟩
  simpa [Fintype.sum_prod_type,blockDiagonal_apply,apply_ite] using hQ t i
lemma mul [Fintype τ] {S:Matrix κ τ ℤ}
    (hR:RowCost R h) (hS:RowCost S k) : RowCost (R*S) (h+k) := by
  intro i
  calc
    _ ≤ ∑ t, ∑ j, |(R i j:ℝ)| * |(S j t:ℝ)| := by
      simp only [mul_apply,Int.cast_sum,Int.cast_mul, ← abs_mul]
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(R i j:ℝ)| * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR i) (Real.exp_pos _).le
end RowCost
end OAI.ABC.Transport
namespace OAI.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K:Type*} {r s a b:ℝ} {A A' B B':Matrix m n K}
section rank
variable [Field K] [Fintype n]
lemma rank_add_le (A B:Matrix m n K) : (A+B).rank ≤ A.rank+B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
lemma mono (h:LowRank r A) (hrs:r ≤ s) : LowRank s A := le_trans h hrs
lemma zero:LowRank 0 (0:Matrix m n K) := by simp [LowRank]
lemma eq_zero (h:LowRank 0 A) : A = 0 := by
  classical
  have he:A.rank = 0 := by simpa [LowRank] using h
  have hf:A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
lemma width (A:Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
lemma height [Fintype m] (A:Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
lemma add (h:LowRank r A) (h':LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
lemma mul_right [Fintype p] (h:LowRank r A) (B:Matrix n p K) : LowRank r (A*B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
lemma mul_left [Fintype m] (h:LowRank r A) (B:Matrix p m K) : LowRank r (B*A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
lemma mul [Fintype p] (A:Matrix m p K) (B:Matrix p n K) :
    LowRank (Fintype.card p) (A*B) :=
  (width A).mul_right B
lemma submatrix [Fintype q] (h:LowRank r A) (f:p → m) (g:q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
lemma finset_sum {T:Finset ι} {A:ι → Matrix m n K} {r:ι → ℝ}
    (h : ∀ i ∈ T,LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T,r i) (∑ i ∈ T,A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma of_cols (P:n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V:Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val*V = A from this ▸ mul _ V
  ext i k
  change ∑ j : {j // P j},A i j.val*V j k = A i k
  simp only [V,of_apply]
  by_cases hk:P k
  · rw [Finset.sum_eq_single (⟨k,hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)),mul_zero]
    · simp
  · rw [h i k hk,Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he:j.val = k => hk (he ▸ j.2)),mul_zero]
end LowRank
end rank
end OAI.Transcendence.MatrixApprox
namespace Matrix
variable {K L:Type*} [Field K] [Field L]
section
variable {m n p q:Type*} [Fintype m] [Fintype n] [Fintype q]
open Set in
lemma det_submatrix_ne_zero_iff [DecidableEq q] (M:Matrix m n K)
    (hq:M.rank = Fintype.card q) (rows:q → m) (cols:q → n) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows,hcols⟩
    have hspan:Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row,hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    have hrank:(M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span,Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S:Submodule K (q → K) => Module.finrank K S) hs
    have hfull:(M.submatrix rows cols).rank = Fintype.card q := by
      rw [hrank,Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h:LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M:Matrix m n K) (h:Fintype.card q ≤ M.rank) :
    ∃ f:q ↪ m,LinearIndependent K (M.row ∘ f) := by
  classical
  obtain ⟨ι,s,hs,hs',hi⟩ := exists_linearIndependent' K M.row
  let := Fintype.ofInjective s hs
  replace h:Fintype.card q ≤ Fintype.card ι := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hi,Set.finrank,hs',
      ← M.rank_eq_finrank_span_row]
    exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨e.trans ⟨s,hs⟩,hi.comp _ e.injective⟩
lemma exists_independent_cols (M:Matrix m n K) (h:Fintype.card q ≤ M.rank) :
    ∃ f:q ↪ n,LinearIndependent K (M.col ∘ f) :=
  M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M:Matrix m n K)
    (h:Fintype.card q ≤ M.rank) :
    ∃ (f:q ↪ m) (g:q ↪ n),(M.submatrix f g).det ≠ 0 := by
  obtain ⟨f,hf⟩ := M.exists_independent_rows h
  let N := M.submatrix f id
  have hN:N.rank = Fintype.card q := N.rank_eq_finrank_span_row.trans
    (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
  obtain ⟨g,hg⟩ := N.exists_independent_cols hN.ge
  exact ⟨f,g,(N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf,hg⟩⟩
end
section
variable {m n p q:Type*} [Fintype n] [Fintype q]
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M:Matrix m n K}
    {f:q → m} {g:q → n} (h:(M.submatrix f g).det ≠ 0) :
    Fintype.card q ≤ M.rank := by
  rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
  exact M.rank_submatrix_le _ _
end
section
variable {m n p q:Type*} [Fintype m] [Fintype n] [Fintype q]
lemma le_rank_iff_minor (M:Matrix m n K) (r:ℕ) :
    r ≤ M.rank ↔ ∃ (f:Fin r → m) (g:Fin r → n),(M.submatrix f g).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f,g,h⟩ := M.exists_submatrix_det_ne_zero
      (show Fintype.card (Fin r) ≤ M.rank by simpa using h)
    exact ⟨_,_,h⟩
  · rintro ⟨f,g,h⟩
    simpa only [Fintype.card_fin] using le_rank_of_submatrix_det_ne_zero h
end
end Matrix
namespace OAI.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K:Type*} {A:Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
def basisMap (f:n → m) : Matrix m n K := (1:Matrix m m K).submatrix id f
lemma basisMap_apply [DecidableEq m] (f:n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap,submatrix_apply,one_apply,id_eq]
  congr
end
section
variable [Semiring K]
lemma mul_basisMap [Fintype n] (A:Matrix m n K) (f:p → n) :
    A*basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply,basisMap_apply]
lemma basisMap_transpose_mul [Fintype m] (f:p → m) (A:Matrix m n K) :
    (basisMap K f)ᵀ*A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply,basisMap_apply]
lemma submatrix_eq [Fintype m] [Fintype n] (A:Matrix m n K) (f:p → m) (g:q → n) :
    A.submatrix f g = (basisMap K f)ᵀ*A*basisMap K g := by
  rw [mul_basisMap,basisMap_transpose_mul]; rfl
variable {f:m → p}
lemma basisMap_left_inv [Fintype p] [DecidableEq m] (hf:Function.Injective f) :
    (basisMap K f)ᵀ*basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply,id_eq,basisMap_apply,one_apply,hf.eq_iff]
variable [Fintype m]
lemma extend_mul_extend [Fintype p] (hf:Function.Injective f)
    (X:Matrix n m K) (Y:Matrix m q K) :
    X*(basisMap K f)ᵀ*(basisMap K f*Y) = X*Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,basisMap_left_inv hf,Matrix.one_mul]
end
end basisMap
lemma range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A:Matrix m n K) (B:Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X:Matrix p n K,B*X = A := by
  constructor
  · intro h
    rw [range_mulVecLin,Submodule.span_le,Set.range_subset_iff] at h
    change ∀ i, ∃ x,B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ,Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X,rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
lemma exists_factor_cols (g:p → n) (h:A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y:Matrix p n K,A.submatrix id g*Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_,mul_basisMap A g⟩
section
variable [DecidableEq p]
lemma skeleton (hr:A.rank ≤ Fintype.card p) {f:p → m} {g:p → n}
    (h:(A.submatrix f g).det ≠ 0) :
    A.submatrix id g*(A.submatrix f g)⁻¹*A.submatrix f id = A := by
  obtain ⟨Y,hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e:A.submatrix f id = A.submatrix f g*Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e,Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mul,hY]
variable [Fintype m]
lemma le_rank_iff_op (A:Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L:Matrix p m K, ∃ R:Matrix n p K,L*A*R = 1 := by
  constructor
  · intro h
    obtain ⟨f,g,hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹*(basisMap K f)ᵀ,basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A,Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L,R,e⟩
    simpa only [e,rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
section
variable [Fintype m]
lemma op_to_rank (A:Matrix m n K) :
    ∃ L:Matrix (Fin A.rank) m K, ∃ R:Matrix n (Fin A.rank) K,L*A*R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
lemma factor_rank (A:Matrix m n K) :
    ∃ X:Matrix m (Fin A.rank) K, ∃ Y:Matrix (Fin A.rank) n K,X*Y = A := by
  obtain ⟨f,g,h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_,_,skeleton (Fintype.card_fin _).ge h⟩
lemma rank_le_iff_factor (A:Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X:Matrix m p K, ∃ Y:Matrix p n K,X*Y = A := by
  constructor
  · intro h
    obtain ⟨X,Y,e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_,_,(extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X,Y,rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
end
end rank
section block
variable {ι:Type*} [DecidableEq ι]
variable {μ ν:ι → Type*} {M N : ∀ i,Matrix (μ i) (ν i) K}
variable {P Q:ι → Matrix m n K} {r:ι → ℝ} {a:ℝ}
variable [Fintype ι] [∀ i,Fintype (μ i)] [∀ i,Fintype (ν i)] [Fintype m] [Fintype n]
lemma rank_blockDiagonal' [Field K] (M : ∀ i,Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i,(M i).rank := by
  calc
    _ = Fintype.card (Σ i,Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma,Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_,_,(blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L,blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)
lemma rank_blockDiagonal [Field K] (P:ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i,(P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
lemma LowRank.blockDiagonal [Field K] (h : ∀ i,LowRank (r i) (P i)) :
    LowRank (∑ i,r i) (blockDiagonal P) := by
  rw [LowRank,rank_blockDiagonal,Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
end block
end OAI.Transcendence.MatrixApprox
namespace OAI.ABC.Transport
open Decoder Matrix OAI.Transcendence.MatrixApprox Filter
variable {G ι κ:Type} [Fintype ι] [Fintype κ]
namespace Good
section
variable [Mul G] {P:PacketSys G} {x y z:ι → G}
  {R S:Matrix ι ι ℤ} {h h' ℓ ℓ':ℝ}
lemma mk' [i:DecidableEq ι]
    (hd:R.det ≠ 0) (hr:RowCost R h)
    (hl : ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] (g:G),
      Leaks (P p) (g*x ·) (g*y ·) R ℓ) :
    Good P x y R h ℓ := by
  refine ⟨?_,hr,hl⟩
  intro i'
  obtain rfl:i' = i := Subsingleton.elim _ _
  exact hd
lemma mono (t:Good P x y R h ℓ) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Good P x y R h' ℓ' := by
  refine ⟨t.det_ne,t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ g
  apply LowRank.mono (hp g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
lemma trans (t:Good P x y R h ℓ) (u:Good P y z S h' ℓ') :
    Good P x z (S*R) (h+h') (ℓ+ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks,u.leaks] with p ht hu
  intro _ g
  unfold Leaks
  rw [red_mul,discrepancy_mul _ ((P p).F ∘ (g*y ·)),add_mul,add_mul]
  exact (LowRank.mul_left (ht g) _).add (LowRank.mul_right (hu g) _)
lemma reindex (t:Good P x y R h ℓ) (e f:κ ≃ ι) :
    Good P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · rw [← abs_ne_zero,abs_det_submatrix_equiv_equiv,abs_ne_zero]
    exact t.det_ne
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ g
  unfold Leaks
  rw [Fintype.card_congr e]
  have eq :
      discrepancy ((P p).F ∘ (g*(x ∘ e) ·)) ((P p).F ∘ (g*(y ∘ f) ·))
          (red p (R.submatrix f e)) =
        (discrepancy ((P p).F ∘ (g*x ·)) ((P p).F ∘ (g*y ·)) (red p R)).submatrix
          (fun i => (f i.1,i.2)) (fun j => (e j.1,j.2)) := by
    ext
    rfl
  rw [eq]
  exact LowRank.submatrix (ht g) _ _
lemma blockDiagonal [DecidableEq κ] {A:κ → Matrix ι ι ℤ}
    {x y:ι × κ → G}
    (t : ∀ k,Good P (fun i => x (i,k)) (fun i => y (i,k)) (A k) h ℓ) :
    Good P x y (blockDiagonal A) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ g
  unfold Leaks
  rw [red_blockDiagonal,discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod,Nat.cast_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)
lemma one [DecidableEq ι] (P:PacketSys G)
    (hxy:(Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ*Fintype.card ι) :
    Good P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ g
  unfold Leaks
  rw [red_one]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i,v⟩ ⟨j,b⟩ h
    have hj:x j = y j := not_not.mp h
    by_cases hij:i = j
    · subst j
      simp only [discrepancy_apply,Function.comp_apply,hj,sub_self,mul_zero]
    · simp only [discrepancy_apply,one_apply_ne hij,zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)),Fintype.card_prod,Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
end
lemma leftTranslate [Semigroup G] {P:PacketSys G} {x y:ι → G}
    {R:Matrix ι ι ℤ} {h ℓ:ℝ} (t:Good P x y R h ℓ) (g:G) :
    Good P (g*x ·) (g*y ·) R h ℓ := by
  refine ⟨t.det_ne,t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ a
  simpa only [mul_assoc] using ht (a*g)
lemma eventually_leaks [Monoid G] {P:PacketSys G} {x y:ι → G}
    {R:Matrix ι ι ℤ} {h ℓ:ℝ} (t:Good P x y R h ℓ) :
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],Leaks (P p) x y R ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _
  simpa only [one_mul] using ht 1
end Good
end OAI.ABC.Transport
namespace OAI.ABC.Transport
open Decoder
variable {G ι κ:Type} [Fintype ι] [Fintype κ] {x y z:ι → G} {h h' ℓ ℓ':ℝ}
section
variable [Mul G] {P:PacketSys G}
namespace Trip
lemma mono (t:Trip P x y h ℓ) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Trip P x y h' ℓ' := by
  obtain ⟨_,t⟩ := t
  exact ⟨_,t.mono hh hl⟩
lemma trans (t:Trip P x y h ℓ) (u:Trip P y z h' ℓ') :
    Trip P x z (h+h') (ℓ+ℓ') := by
  obtain ⟨_,t⟩ := t
  obtain ⟨_,u⟩ := u
  exact ⟨_,t.trans u⟩
lemma reindex (t:Trip P x y h ℓ) (e f:κ ≃ ι) :
    Trip P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_,t⟩ := t
  exact ⟨_,t.reindex e f⟩
lemma of_match (P:PacketSys G) (hm:Match x y ℓ) :
    Trip P x y 0 ℓ := by
  classical
  obtain ⟨e,he⟩ := hm
  have t:Trip P x (y ∘ e) 0 ℓ := ⟨_,Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm
lemma batch {x y:ι × κ → G}
    (t : ∀ i,Trip P (fun k => x (i,k)) (fun k => y (i,k)) h ℓ) :
    Trip P x y h ℓ := by
  classical
  choose R ht using t
  have u:Trip P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_,Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)
end Trip
namespace Ride
lemma mono (t:Ride P x y h ℓ) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Ride P x y h' ℓ' :=
  ⟨t.forward.mono hh hl,t.backward.mono hh hl⟩
lemma symm (t:Ride P x y h ℓ) : Ride P y x h ℓ :=
  ⟨t.backward,t.forward⟩
lemma trans (t:Ride P x y h ℓ) (u:Ride P y z h' ℓ') :
    Ride P x z (h+h') (ℓ+ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h,add_comm ℓ]
  exact u.backward.trans t.backward
lemma reindex₂ (t:Ride P x y h ℓ) (e f:κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f,t.backward.reindex f e⟩
lemma of_match (P:PacketSys G) (hm:Match x y ℓ) :
    Ride P x y 0 ℓ :=
  ⟨Trip.of_match P hm,Trip.of_match P hm.symm⟩
lemma refl (P:PacketSys G) (x:ι → G) : Ride P x x 0 0 := by
  apply of_match
  exact ⟨.refl _,by simp⟩
lemma batch {x y:ι × κ → G}
    (t : ∀ i,Ride P (fun k => x (i,k)) (fun k => y (i,k)) h ℓ) :
    Ride P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward,Trip.batch fun i => (t i).backward⟩
end Ride
end
section Translation
variable [Semigroup G] {P:PacketSys G}
lemma Trip.leftTranslate (t:Trip P x y h ℓ) (g:G) :
    Trip P (g*x ·) (g*y ·) h ℓ := by
  obtain ⟨_,t⟩ := t
  exact ⟨_,t.leftTranslate g⟩
lemma Ride.leftTranslate (t:Ride P x y h ℓ) (g:G) :
    Ride P (g*x ·) (g*y ·) h ℓ :=
  ⟨t.forward.leftTranslate g,t.backward.leftTranslate g⟩
end Translation
end OAI.ABC.Transport
namespace OAI.ABC.Transport
open Fintype
namespace EvenFibers
variable {ι κ τ:Type}
lemma of_prod {f:κ → ι} (e:κ ≃ ι × τ) (hef : ∀ j,(e j).1 = f j) :
    EvenFibers f := by
  have h (i:ι) : Nat.card {j // f j = i} = Nat.card τ := by
    let e' : {j // f j = i} ≃ {x:ι × τ // x.1 = i} :=
      e.subtypeEquiv (by intro j; simp only [hef])
    exact Nat.card_congr <| e'.trans <|
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = i)).trans <|
        Equiv.uniqueProd _ _
  exact fun a b => (h a).trans (h b).symm
lemma equiv (e:κ ≃ ι) : EvenFibers (e:κ → ι) :=
  of_prod (e.trans (Equiv.prodUnique ι Unit).symm) fun _ => rfl
lemma id:EvenFibers (id:ι → ι) := equiv (Equiv.refl _)
lemma fst:EvenFibers (Prod.fst:ι × κ → ι) :=
  of_prod (Equiv.refl _) fun _ => rfl
lemma snd:EvenFibers (Prod.snd:ι × κ → κ) :=
  of_prod (Equiv.prodComm _ _) fun _ => rfl
variable [Fintype ι] [Fintype κ] {f:κ → ι}
lemma card_mul (hf:EvenFibers f) (i:ι) :
    card ι*Nat.card {j // f j = i} = card κ := by
  classical
  rw [← card_congr (Equiv.sigmaFiberEquiv f),card_sigma]
  have h (a:ι) : card {j // f j = a} = Nat.card {j // f j = i} := by
    rw [← Nat.card_eq_fintype_card]
    exact hf a i
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul]
lemma card_fiber (hf:EvenFibers f) (i:ι) :
    Nat.card {j // f j = i} = card κ/card ι := by
  have:Nonempty ι := ⟨i⟩
  exact Nat.eq_div_of_mul_eq_right card_ne_zero (hf.card_mul i)
lemma exists_prod (hf:EvenFibers f) :
    ∃ e:κ ≃ ι × Fin (card κ/card ι), ∀ j,(e j).1 = f j := by
  classical
  let e (i:ι) : {j // f j = i} ≃ Fin (card κ/card ι) :=
    equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,hf.card_fiber])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e),fun _ => rfl⟩
lemma dvd (hf:EvenFibers f) : card ι ∣ card κ := by
  obtain ⟨e, -⟩ := hf.exists_prod
  rw [card_congr e,card_prod]
  exact dvd_mul_right _ _
lemma exists_of_dvd (h:card ι ∣ card κ) :
    ∃ f:κ → ι,EvenFibers f := by
  obtain ⟨d,hd⟩ := h
  let e:κ ≃ ι × Fin d := equivOfCardEq (by simpa only [card_prod,card_fin] using hd)
  exact ⟨fun j => (e j).1,of_prod e fun _ => rfl⟩
lemma comp [Fintype τ] {g:τ → κ} (hf:EvenFibers f) (hg:EvenFibers g) :
    EvenFibers (f ∘ g) := by
  obtain ⟨e,he⟩ := hf.exists_prod
  obtain ⟨d,hd⟩ := hg.exists_prod
  apply of_prod (d.trans ((e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  intro t
  change (e (d t).1).1 = f (g t)
  rw [he,hd]
lemma exists_perm {g:κ → ι} (hf:EvenFibers f) (hg:EvenFibers g) :
    ∃ e:Equiv.Perm κ, ∀ j,f j = g (e j) := by
  obtain ⟨e,he⟩ := hf.exists_prod
  obtain ⟨d,hd⟩ := hg.exists_prod
  refine ⟨e.trans d.symm,fun j => ?_⟩
  rw [← he, ← hd,Equiv.trans_apply,Equiv.apply_symm_apply]
end EvenFibers
end OAI.ABC.Transport
namespace OAI.ABC.Transport
open Decoder
structure Routing (G H:Type) [Mul G] [AddCommMonoid H] [Preorder H] where
  ride {ι:Type} [Fintype ι] (x y:ι → G) (h:H) (ℓ:ℝ) : Prop
  mono {ι:Type} [Fintype ι] {x y:ι → G} {h h':H} {ℓ ℓ':ℝ} :
    ride x y h ℓ → h ≤ h' → ℓ ≤ ℓ' → ride x y h' ℓ'
  symm {ι:Type} [Fintype ι] {x y:ι → G} {h:H} {ℓ:ℝ} :
    ride x y h ℓ → ride y x h ℓ
  trans {ι:Type} [Fintype ι] {x y z:ι → G} {h h':H} {ℓ ℓ':ℝ} :
    ride x y h ℓ → ride y z h' ℓ' → ride x z (h+h') (ℓ+ℓ')
  reindex {ι κ:Type} [Fintype ι] [Fintype κ] {x y:ι → G} {h:H} {ℓ:ℝ} :
    ride x y h ℓ → ∀ e f:κ ≃ ι,ride (x ∘ e) (y ∘ f) h ℓ
  of_match {ι:Type} [Fintype ι] {x y:ι → G} {ℓ:ℝ} :
    Match x y ℓ → ride x y 0 ℓ
  batch {ι κ:Type} [Fintype ι] [Fintype κ] {x y:ι × κ → G} {h:H} {ℓ:ℝ} :
    (∀ i,ride (fun k => x (i,k)) (fun k => y (i,k)) h ℓ) → ride x y h ℓ
  leftTranslate {ι:Type} [Fintype ι] {x y:ι → G} {h:H} {ℓ:ℝ} :
    (∀ a b c:G,a*b*c = a*(b*c)) → ride x y h ℓ →
      ∀ g:G,ride (g*x ·) (g*y ·) h ℓ
def Routing.plain {G:Type} [Mul G] (P:PacketSys G) : Routing G ℝ where
  ride := Ride P
  mono := Ride.mono
  symm := Ride.symm
  trans := Ride.trans
  reindex := Ride.reindex₂
  of_match := Ride.of_match P
  batch := Ride.batch
  leftTranslate assoc := by
    let:Semigroup G := { mul := (· * ·),mul_assoc := assoc }
    exact Ride.leftTranslate
section General
variable {G H ι κ τ:Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h':H} {ℓ ℓ':ℝ} {D E:ℕ}
structure Routing.Shuttle (R:Routing G H) (x:ι → G) (y:κ → G) (h:H) (ℓ:ℝ) (D:ℕ) :
    Prop where
  pos:0 < D
  left:Fintype.card ι ∣ D
  right:Fintype.card κ ∣ D
  ride {τ:Type} [Fintype τ] {f:τ → ι} {g:τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      R.ride (x ∘ f) (y ∘ g) h ℓ
variable {R:Routing G H}
lemma Routing.refl (R:Routing G H) (x:ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _,by simp⟩
lemma Routing.pullback (R:Routing G H) {x y:ι → G} (t:R.ride x y h ℓ)
    {f:κ → ι} (hf:EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e,he⟩ := hf.exists_prod
  let d := Fintype.card κ/Fintype.card ι
  have u:R.ride (fun i:Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have:f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))
namespace Routing.Shuttle
variable {x:ι → G} {y:κ → G}
lemma of_ride [Nonempty τ] {f:τ → ι} {g:τ → κ}
    (hf:EvenFibers f) (hg:EvenFibers g) (t:R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos,hf.dvd,hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a,ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e,he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d,hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he,funext hd]
  exact R.reindex (R.pullback t ha) e d
lemma symm (t:Routing.Shuttle R x y h ℓ D) : Routing.Shuttle R y x h ℓ D :=
  ⟨t.pos,t.right,t.left,fun hd hf hg => R.symm (t.ride hd hg hf)⟩
lemma mono (t:Routing.Shuttle R x y h ℓ D) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos,t.left,t.right,fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩
lemma enlarge (t:Routing.Shuttle R x y h ℓ D) (hE:0 < E) (hd:D ∣ E) :
    Routing.Shuttle R x y h ℓ E :=
  ⟨hE,t.left.trans hd,t.right.trans hd,fun he => t.ride (hd.trans he)⟩
lemma trans_same {z:τ → G} (t:Routing.Shuttle R x y h ℓ D)
    (u:Routing.Shuttle R y z h' ℓ' D) :
    Routing.Shuttle R x z (h+h') (ℓ+ℓ') D := by
  refine ⟨t.pos,t.left,u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a,ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact R.trans (t.ride hd hf ha) (u.ride hd ha hg)
lemma trans {z:τ → G} (t:Routing.Shuttle R x y h ℓ D)
    (u:Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h+h') (ℓ+ℓ') (D*E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))
end Routing.Shuttle
end General
lemma Routing.Shuttle.leftTranslate {G H ι κ:Type} [Semigroup G]
    [AddCommMonoid H] [Preorder H] [Fintype ι] [Fintype κ]
    {R:Routing G H} {x:ι → G} {y:κ → G} {h:H} {ℓ:ℝ} {D:ℕ}
    (t:Routing.Shuttle R x y h ℓ D) (a:G) :
    Routing.Shuttle R (a*x ·) (a*y ·) h ℓ D :=
  ⟨t.pos,t.left,t.right,fun hd hf hg => R.leftTranslate mul_assoc (t.ride hd hf hg) a⟩
variable {G ι κ τ:Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ':ℝ} {D E:ℕ}
section
variable [Mul G] {P:PacketSys G}
lemma Shuttle.toRouting {x:ι → G} {y:κ → G} (t:Shuttle P x y h ℓ D) :
    Routing.Shuttle (Routing.plain P) x y h ℓ D :=
  ⟨t.pos,t.left,t.right,t.ride⟩
lemma Routing.Shuttle.toShuttle {x:ι → G} {y:κ → G}
    (t:Routing.Shuttle (Routing.plain P) x y h ℓ D) :
    Transport.Shuttle P x y h ℓ D :=
  ⟨t.pos,t.left,t.right,t.ride⟩
namespace Shuttle
variable {x:ι → G} {y:κ → G}
lemma of_ride [Nonempty τ] {f:τ → ι} {g:τ → κ}
    (hf:EvenFibers f) (hg:EvenFibers g) (t:Ride P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle P x y h ℓ (Fintype.card τ) :=
  (Routing.Shuttle.of_ride (R := Routing.plain P) hf hg t).toShuttle
lemma of_ride_self [Nonempty ι] {w:ι → G} (t:Ride P x w h ℓ) :
    Shuttle P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
lemma of_match [Nonempty ι] (P:PacketSys G) {w:ι → G}
    (hm:Match x w ℓ) :
    Shuttle P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)
lemma refl [Nonempty ι] (P:PacketSys G) (x:ι → G) :
    Shuttle P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)
lemma symm (t:Shuttle P x y h ℓ D) : Shuttle P y x h ℓ D :=
  t.toRouting.symm.toShuttle
lemma mono (t:Shuttle P x y h ℓ D) (hh:h ≤ h') (hl:ℓ ≤ ℓ') :
    Shuttle P x y h' ℓ' D :=
  (t.toRouting.mono hh hl).toShuttle
lemma enlarge (t:Shuttle P x y h ℓ D) (hE:0 < E) (hd:D ∣ E) :
    Shuttle P x y h ℓ E :=
  (t.toRouting.enlarge hE hd).toShuttle
lemma trans_same {z:τ → G} (t:Shuttle P x y h ℓ D)
    (u:Shuttle P y z h' ℓ' D) :
    Shuttle P x z (h+h') (ℓ+ℓ') D :=
  (t.toRouting.trans_same u.toRouting).toShuttle
lemma trans {z:τ → G} (t:Shuttle P x y h ℓ D)
    (u:Shuttle P y z h' ℓ' E) :
    Shuttle P x z (h+h') (ℓ+ℓ') (D*E) :=
  (t.toRouting.trans u.toRouting).toShuttle
end Shuttle
end
lemma Shuttle.leftTranslate [Semigroup G] {P:PacketSys G} {x:ι → G} {y:κ → G}
    (t:Shuttle P x y h ℓ D) (a:G) :
    Shuttle P (a*x ·) (a*y ·) h ℓ D :=
  (t.toRouting.leftTranslate a).toShuttle
end OAI.ABC.Transport
namespace OAI.ABC.Transport.Expansion
open Real (exp log sqrt)
lemma level_succ (s L:ℝ) (i:ℕ) :
    level s L (i+1) = (1+1/(8*s))*level s L i := by
  unfold level
  rw [pow_succ',mul_assoc]
private def overhead (s L:ℝ) : ℝ := exp (L/(128*s))
private structure Large (s R L:ℝ) : Prop where
  s_min:10^6 ≤ s
  bound:s ≤ R
  initial:R^8 ≤ L
namespace Large
variable {s R L:ℝ} (H:Large s R L)
private lemma s_one (H:Large s R L) : 1 ≤ s := (by norm_num:(1:ℝ) ≤ 10^6).trans H.s_min
private lemma s_pos (H:Large s R L) : 0 < s := zero_lt_one.trans_le H.s_one
private lemma R_one (H:Large s R L) : 1 ≤ R := H.s_one.trans H.bound
private lemma R_pos (H:Large s R L) : 0 < R := H.s_pos.trans_le H.bound
private lemma log_overhead_large (H:Large s R L) :
    1000*R^4 ≤ L/(128*s) := by
  have hs := H.s_pos
  have hR := H.R_pos
  have h:128000 ≤ R^3 := calc
    _ ≤ 10^6 := by norm_num
    _ ≤ R := H.s_min.trans H.bound
    _ ≤ R^3 := le_self_pow₀ H.R_one (by decide)
  rw [le_div_iff₀ (by positivity)]
  calc
    1000*R^4*(128*s) = 128000*R^4*s := by ring
    _ ≤ R^3*R^4*R := by gcongr; exact H.bound
    _ = R^8 := by ring
    _ ≤ L := H.initial
private lemma base_bound (H:Large s R L) {k:ℕ} (hk:k ≤ 4) :
    1000*s^k ≤ L/(128*s) := by
  refine le_trans ?_ H.log_overhead_large
  gcongr
  exact (pow_le_pow_right₀ H.s_one hk).trans (pow_le_pow_left₀ H.s_pos.le H.bound _)
private lemma overhead_large (H:Large s R L) :
    1000*R^4 ≤ overhead s L :=
  H.log_overhead_large.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
private lemma overhead_bound (H:Large s R L) {k:ℕ} (hk:k ≤ 4) :
    1000*s^k ≤ overhead s L :=
  (H.base_bound hk).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
private lemma overhead_one (H:Large s R L) : 1 ≤ overhead s L := by
  have := H.overhead_bound (show 0 ≤ 4 by decide)
  norm_num at this
  exact (by norm_num:(1:ℝ) ≤ 1000).trans this
private lemma word_bound (H:Large s R L) : exp (s^2) ≤ overhead s L := by
  rw [overhead,Real.exp_le_exp]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num:(1:ℝ) ≤ 1000)).trans
    (H.base_bound (by decide))
private lemma L_min (H:Large s R L) : 2 ≤ L := calc
  (2:ℝ) ≤ s := (by norm_num:(2:ℝ) ≤ 10^6).trans H.s_min
  _ ≤ R := H.bound
  _ ≤ R^8 := le_self_pow₀ H.R_one (by decide)
  _ ≤ L := H.initial
private lemma L_pos (H:Large s R L) : 0 < L := zero_lt_two.trans_le H.L_min
private lemma strip_suppresses (H:Large s R L) :
    strip s L*overhead s L ≤ 1 := by
  rw [strip,overhead, ← Real.exp_add,Real.exp_le_one_iff]
  have hs := H.s_pos
  field_simp
  linarith [H.L_pos]
private lemma leak_budget (H:Large s R L) :
    overhead s L^3*strip s L ≤ exp (-L/(64*s)) := by
  rw [strip,overhead, ← Real.exp_nat_mul, ← Real.exp_add,Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  linarith [H.L_pos]
private lemma charge_budget (H:Large s R L) :
    overhead s L^3/strip s L ≤ exp L := by
  rw [strip,overhead, ← Real.exp_nat_mul, ← Real.exp_sub,Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  nlinarith [H.L_pos,H.s_one]
private lemma sigma_small (H:Large s R L) {a σ:ℝ} (apos:0 < a) (ha:1/a ≤ R)
    (hσ:σ ≤ 2*strip s L) : σ ≤ a/(2*s^3) := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have hd:0 < strip s L := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), ← div_le_one apos]
  calc
    σ*(2*s^3)/a = σ*(2*s^3)*(1/a) := by ring
    _ ≤ 2*strip s L*(2*s^3)*(1/a) := by gcongr
    _ ≤ 2*strip s L*(2*R^3)*R := by gcongr
    _ = strip s L*(4*R^4) := by ring
    _ ≤ strip s L*(1000*R^4) := by gcongr; norm_num
    _ ≤ strip s L*overhead s L :=
        mul_le_mul_of_nonneg_left H.overhead_large hd.le
    _ ≤ 1 := H.strip_suppresses
private lemma offsets (H:Large s R L) {X σ:ℝ} (hX:L ≤ X) (hσ:strip s X ≤ σ) :
    12*s^2/σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd:0 < strip s X := Real.exp_pos _
  calc
    12*s^2/σ^2 ≤ 1000*s^2/strip s X^2 := by gcongr; norm_num
    _ ≤ overhead s L/strip s X^2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead,strip, ← Real.exp_nat_mul, ← Real.exp_sub,Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [H.s_one,H.L_pos.trans_le hX]
private lemma leakage (H:Large s R L) {a X σ N:ℝ} (apos:0 < a) (ha:1/a ≤ R)
    (hσ:strip s X ≤ σ) (hcap:N ≤ exp (s^2)) :
    N*fee s a X σ+strip s X ≤ overhead s L^2*σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos:0 < strip s X := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos:0 < fee s a X σ := by unfold fee; positivity
  have opos:0 < overhead s L := Real.exp_pos _
  have he:3+10*R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L*fee s a X σ+overhead s L*strip s X :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left dpos.le H.overhead_one)
    _ = overhead s L*(3*strip s X+10*s^3*σ*(1/a)) := by
        unfold fee
        ring
    _ ≤ overhead s L*(3*σ+10*R^3*σ*R) := by gcongr
    _ = overhead s L*(3+10*R^4)*σ := by ring
    _ ≤ overhead s L*overhead s L*σ := by gcongr
    _ = overhead s L^2*σ := by rw [sq]
private lemma charge_le (H:Large s R L) {X σ q m ν:ℝ}
    (hX:L ≤ X) (hσ:strip s X ≤ σ) (hq:0 ≤ q) (hm:0 ≤ m) (hν:0 ≤ ν)
    (hnodes:m ≤ 12*s^2/σ^2) (hsamples:ν ≤ σ*q) :
    charge X m ν ≤ overhead s L*q*(X/σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm':m ≤ exp (2*X) := by
    refine (hnodes.trans (H.offsets hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog:log (2+m+exp (2*X)) ≤ 3*X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3*exp (2*X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X*exp (2*X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3*X) := by rw [← Real.exp_add]; ring_nf
  have spos:0 < σ := (show 0 < strip s X from Real.exp_pos _).trans_le hσ
  have bound:360*s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num:(360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10*m*ν*(3*X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10*(12*s^2/σ^2)*(σ*q)*(3*X) := by gcongr
    _ = 360*s^2*q*(X/σ) := by field_simp; ring
    _ ≤ overhead s L*q*(X/σ) := by gcongr
private lemma funded (H:Large s R L) {a X Y w:ℝ}
    (apos:0 < a) (ha:1/a ≤ R)
    (hX:L ≤ X) (hY:X ≤ Y) (hw:w = sqrt (X/Y)) :
    Funded s a X (strip s X+strip s L*w)
      (overhead s L^2*(Y/strip s L)*w)
      (overhead s L^2*(strip s X+strip s L*w)) := by
  let σ := strip s X+strip s L*w
  have xs := H.L_pos.trans_le hX
  have ys := xs.trans_le hY
  have ds:0 < strip s L := Real.exp_pos _
  have dx:0 < strip s X := Real.exp_pos _
  have wp:0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have wu:w ≤ 1 := by rw [hw,Real.sqrt_le_one]; exact (div_le_one ys).mpr hY
  have hs := H.s_pos
  have hσ:strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have σu:σ ≤ 2*strip s L := by
    rw [two_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right ds.le wu)
    unfold strip
    gcongr
  refine ⟨?_,sp,H.sigma_small apos ha σu, ?_,H.offsets hX hσ, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans (H.initial.trans hX))
  · have ov:2 ≤ overhead s L := by
      have := H.overhead_bound (show 0 ≤ 4 by decide)
      norm_num at this
      linarith
    refine σu.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ov ds.le).trans H.strip_suppresses
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    have rat:X/σ ≤ Y/strip s L*w := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ sp ds]
      have ws:w^2 = X/Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq:Y*w^2 = X := by rw [ws]; field_simp
      calc
        X*strip s L = Y*w*(strip s L*w) := by linear_combination -strip s L*eq
        _ ≤ Y*w*σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op:0 < overhead s L := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N*(overhead s L*q*(X/σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le hX hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s L*(overhead s L*q*(Y/strip s L*w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage apos ha hσ hcap
private lemma level_mono (H:Large s R L) : Monotone (level s L) := by
  have hs := H.s_pos
  intro i j hij
  unfold level
  apply mul_le_mul_of_nonneg_right _ H.L_pos.le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hij
private lemma le_level (H:Large s R L) (i:ℕ) : L ≤ level s L i := by
  have := H.level_mono (Nat.zero_le i)
  simpa only [level,pow_zero,one_mul] using this
private lemma strip_step (H:Large s R L) (i:ℕ) :
    2*strip s (level s L (i+1)) ≤ strip s (level s L i) := by
  have hs := H.s_pos
  have h:128*s^2 ≤ level s L i := by
    refine (le_trans ?_ (H.base_bound (show 2 ≤ 4 by decide))).trans ?_
    · gcongr; norm_num
    · exact (div_le_self H.L_pos.le
        (one_le_mul_of_one_le_of_one_le (by norm_num) H.s_one)).trans (H.le_level i)
  rw [level_succ]
  calc
    _ ≤ exp 1*strip s ((1+1/(8*s))*level s L i) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [strip,strip, ← Real.exp_add,Real.exp_le_exp]
      field_simp
      linarith
private lemma sum_strip (H:Large s R L) (j:ℕ) :
    (∑ i ∈ Finset.range j,strip s (level s L i)) ≤ 2*strip s L := by
  let f (i:ℕ) := 2*strip s (level s L i)
  calc
    _ ≤ ∑ i ∈ Finset.range j,(f i - f (i+1)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      linarith [H.strip_step i]
    _ = f 0 - f j := Finset.sum_range_sub' f j
    _ ≤ _ := by
      unfold f
      rw [show level s L 0 = L from by simp [level]]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)
private lemma sqrt_step (H:Large s R L) (Y:ℝ) (i:ℕ) :
    sqrt (level s L i/Y) ≤
      32*s*sqrt (level s L (i+1)/Y) - 32*s*sqrt (level s L i/Y) := by
  have hs := H.s_pos
  have a:1+1/(32*s) ≤ sqrt (1+1/(8*s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith [H.s_one]
  have b:1 ≤ 32*s*sqrt (1+1/(8*s)) - 32*s := by
    rw [← le_sub_iff_add_le'] at a
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  rw [level_succ,mul_div_assoc,Real.sqrt_mul (by positivity)]
  rw [← mul_assoc, ← sub_mul]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) b
private lemma sum_sqrt (H:Large s R L) (j:ℕ) :
    (∑ i ∈ Finset.range j,sqrt (level s L i/level s L j)) ≤ 32*s := by
  have hs := H.s_pos
  let f (i:ℕ) := 32*s*sqrt (level s L i/level s L j)
  calc
    _ ≤ ∑ i ∈ Finset.range j,(f (i+1) - f i) :=
      Finset.sum_le_sum (fun i _ => H.sqrt_step _ i)
    _ = f j - f 0 := Finset.sum_range_sub f j
    _ ≤ 32*s := by
      unfold f
      rw [div_self (H.L_pos.trans_le (H.le_level j)).ne',Real.sqrt_one,mul_one]
      exact sub_le_self _ (by positivity)
private lemma schedule (H:Large s R L) {a:ℝ} (apos:0 < a) (ha:1/a ≤ R) (j:ℕ) :
    ScheduledWithLowerBound s a L j := by
  let Y := level s L j
  let w (i:ℕ) := sqrt (level s L i/Y)
  let σ (i:ℕ) := strip s (level s L i)+strip s L*w i
  have yp:0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp:0 < strip s L := Real.exp_pos _
  have wo:(∑ i ∈ Finset.range j,w i)+2 ≤ overhead s L := by
    refine le_trans ?_ (H.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw:(∑ i ∈ Finset.range j,w i) ≤ 32*s := H.sum_sqrt j
    linarith [H.s_one]
  refine ⟨σ,fun i => overhead s L^2*(Y/strip s L)*w i,
    fun i => overhead s L^2*σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact H.funded apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s L^2*(Y/strip s L)*overhead s L := by
        gcongr; linarith
      _ = Y*(overhead s L^3/strip s L) := by ring
      _ ≤ Y*exp L := mul_le_mul_of_nonneg_left H.charge_budget yp.le
  · rw [← Finset.mul_sum]
    have hσ:(∑ i ∈ Finset.range j,σ i) ≤ overhead s L*strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2*strip s L+strip s L * ∑ i ∈ Finset.range j,w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j,w i)+2)*strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    refine le_trans ?_ H.leak_budget
    rw [pow_succ _ 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)
end Large
lemma scheduled_with_lower_bound {s a R L:ℝ} (hs:10^6 ≤ s) (apos:0 < a)
    (hsR:s ≤ R) (ha:1/a ≤ R) (hL:R^8 ≤ L) (j:ℕ) :
    ScheduledWithLowerBound s a L j :=
  Large.schedule ⟨hs,hsR,hL⟩ apos ha j
lemma scheduled {s a R L:ℝ} (hs:10^6 ≤ s) (apos:0 < a)
    (hsR:s ≤ R) (ha:1/a ≤ R) (hL:R^8 ≤ L) (j:ℕ) :
    Scheduled s a L j := by
  obtain ⟨σ,h,ℓ,_,budgets⟩ := scheduled_with_lower_bound hs apos hsR ha hL j
  exact ⟨σ,h,ℓ,budgets⟩
end OAI.ABC.Transport.Expansion
namespace OAI.ABC.Transport.Expansion
open Decoder Filter
open Real (exp log)
section Word
variable {C:Type} [AddCommMonoid C] [Preorder C]
private lemma batch_right {H:Type} [Group H] {R:Routing H C}
    {A B:Type} [Fintype A] [Fintype B]
    {x y:A × B → H} {h:C} {ℓ:ℝ}
    (hb : ∀ b,R.ride (fun a => x (a,b)) (fun a => y (a,b)) h ℓ) :
    R.ride x y h ℓ := by
  have r:R.ride (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    R.batch hb
  exact R.reindex r (Equiv.prodComm A B) (Equiv.prodComm A B)
variable (boxes:BoxTheorems)
variable {s:ℕ} {R:Routing (G s ℤ) C}
variable {J:Type} [Fintype J]
structure Lines (R:Routing (G s ℤ) C) (node:J → ℤ) (X:ℝ)
    (h:C) (ℓ:ℝ) : Prop where
  small (j:J) : |(node j:ℝ)| ≤ exp (X/4)
  ride (i:Fin s) (x:G s ℤ) (t:ℤ) (ht : |(t:ℝ)| ≤ exp (2*X)) :
    R.ride (fun j => x*simple i (node j))
      (fun j => x*simple i t*simple i (node j)) h ℓ
variable {node:J → ℤ} {X:ℝ} {h:C} {ℓ:ℝ}
private lemma letter
    (lines:Lines R node X h ℓ)
    (i:Fin s) (t:ℤ) (ht : |(t:ℝ)| ≤ exp (2*X))
    (x y:Box s X → G s ℤ)
    (hxy : ∀ g,y g = x g*simple i t)
    (hx : ∀ j,Match x (fun g => x g*simple i (node j)) (strip s X))
    (hy : ∀ j,Match y (fun g => y g*simple i (node j)) (strip s X)) :
    R.ride (fun gj:Box s X × J => x gj.1) (fun gj => y gj.1)
      h (strip s X+ℓ+strip s X) := by
  let withOffset (z:Box s X → G s ℤ) (gj:Box s X × J) :=
    z gj.1*simple i (node gj.2)
  have into:R.ride (fun gj => x gj.1) (withOffset x) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hx j))
  have along:R.ride (withOffset x) (withOffset y) h ℓ := by
    apply R.batch
    intro g
    change R.ride (fun j => x g*simple i (node j)) (fun j => y g*simple i (node j)) h ℓ
    rw [hxy]
    exact lines.ride i (x g) t ht
  have out:R.ride (withOffset y) (fun gj => y gj.1) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hy j).symm)
  simpa only [zero_add,add_zero] using R.trans (R.trans into along) out
variable {Y:ℝ}
private lemma word (boxes:BoxTheorems) {s:ℕ} {R:Routing (G s ℤ) C} {J:Type} [Fintype J] {node:J → ℤ} {X:ℝ} {h:C} {ℓ:ℝ} {Y:ℝ} (hs:1000 ≤ s) (hX:(s:ℝ)^4 ≤ X)
    (hY:Y = (1+1/(8*(s:ℝ)))*X) (lines:Lines R node X h ℓ)
    (u:Box s Y) :
    R.ride (fun gj:Box s X × J => gj.1.val)
      (fun gj => gj.1.val*u.val)
      (wordLength s • h)
      (wordLength s*(strip s X+ℓ+strip s X)) := by
  obtain ⟨F,h0,hend,steps,stable⟩ := boxes.exists_word hs hX hY u
  rw [← hend]
  generalize wordLength s = k
  induction k with
  | zero =>
    simp only [h0,mul_one,Nat.cast_zero,zero_mul,zero_smul]
    exact R.refl _
  | succ k ih =>
    obtain ⟨i,t,ht,step⟩ := steps k
    simp only [Nat.cast_succ,add_mul,one_mul,succ_nsmul]
    refine R.trans ih ?_
    exact letter lines i t ht
      (fun g => g.val*F k) (fun g => g.val*F (k+1))
      (fun g => by rw [step,mul_assoc])
      (fun j => stable k i _ (lines.small j))
      (fun j => stable (k+1) i _ (lines.small j))
lemma word_shuttle (boxes:BoxTheorems) {s:ℕ} {R:Routing (G s ℤ) C} {J:Type} [Fintype J] {node:J → ℤ} {X:ℝ} {h:C} {ℓ:ℝ} {Y:ℝ} [Nonempty J] (hs:1000 ≤ s) (hX:(s:ℝ)^4 ≤ X)
    (hY:Y = (1+1/(8*(s:ℝ)))*X) (lines:Lines R node X h ℓ) :
    Routing.Shuttle R (fun g:Box s X => g.val) (fun u:Box s Y => u.val)
      (wordLength s • h)
      (wordLength s*(strip s X+ℓ+strip s X)+strip s X)
      (Fintype.card (Box s Y × Box s X × J)) := by
  let start (ugj:Box s Y × Box s X × J) := ugj.2.1.val
  let mid (ugj:Box s Y × Box s X × J) := ugj.2.1.val*ugj.1.val
  let stop (ugj:Box s Y × Box s X × J) := ugj.1.val
  have follow:R.ride start mid
      (wordLength s • h) (wordLength s*(strip s X+ℓ+strip s X)) :=
    R.batch (word boxes hs hX hY lines)
  have matchEnd:R.ride mid stop 0 (strip s X) :=
    batch_right (fun gj => R.of_match (boxes.match_mul hs hX hY gj.1))
  apply Routing.Shuttle.of_ride
    (f := Prod.fst ∘ Prod.snd) (g := Prod.fst)
    (EvenFibers.comp EvenFibers.fst EvenFibers.snd) EvenFibers.fst
  simpa only [add_zero] using! R.trans follow matchEnd
end Word
section Path
variable (boxes:BoxTheorems) (lines:Hermite.Spec)
variable {s:ℕ} (hs:1000 ≤ s) {a:ℝ} (apos:0 < a) (amax:a ≤ 1/4)
private lemma step (boxes:BoxTheorems) (lines:Hermite.Spec) {s:ℕ} (hs:1000 ≤ s) {a:ℝ} (apos:0 < a) (amax:a ≤ 1/4) {X Y σ h ℓ:ℝ}
    (hY:Y = (1+1/(8*(s:ℝ)))*X)
    (budget:Funded s a X σ h ℓ) :
    ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G s ℤ),P.Strong a q →
      ∃ D:ℕ,D ≤ q^2 ∧
        Shuttle P (fun g:Box s X => g.val) (fun u:Box s Y => u.val)
          (q*h) ℓ D := by
  have room : ∀ᶠ q:ℕ in atTop,
      (Fintype.card (Box s Y) : ℝ)*(Fintype.card (Box s X)*exp (X/4)) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [lines (by omega:2 ≤ s) apos amax budget.pos budget.small,room]
    with q hermite hq
  intro P hP
  obtain ⟨m,ν,mp,νp,nodes,samples,moves⟩ := hermite P hP
  have:Nonempty (Fin m) := ⟨⟨0,mp⟩⟩
  have:Nonempty (Fin ν) := ⟨⟨0,νp⟩⟩
  have mb := nodes.trans budget.offsets
  have hlines:Lines (Routing.plain P) (fun j:Fin m × Fin ν => (j.1.val:ℤ))
      X (charge X m ν) (10*(s:ℝ)^3*σ/a) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (Nat.cast_le.mpr j.1.isLt.le) mb
    · intro i x t ht
      have r := moves i x t
      simp only [simple_add, ← mul_assoc] at r
      refine Ride.mono r ?_ le_rfl
      unfold charge
      gcongr
  have ride := word_shuttle boxes hs budget.scale hY hlines
  refine ⟨_, ?_,Shuttle.mono ride.toShuttle ?_ ?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin]
    have νb:(ν:ℝ) ≤ q :=
      samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ Fintype.card (Box s Y)*(Fintype.card (Box s X)*(exp (X/4)*q)) := by
        gcongr
      _ ≤ (q:ℝ)^2 := by
        rw [← mul_assoc (Fintype.card (Box s X) : ℝ), ← mul_assoc,sq]
        gcongr
  · rw [nsmul_eq_mul]
    exact budget.height (by positivity) (boxes.wordLength_le hs)
      (by positivity) (by positivity) (by positivity) nodes samples
  · exact budget.leakage (by positivity) (boxes.wordLength_le hs)
private lemma path (boxes:BoxTheorems) (lines:Hermite.Spec) {s:ℕ} (hs:1000 ≤ s) {a:ℝ} (apos:0 < a) (amax:a ≤ 1/4) {L:ℝ} {σ h ℓ:ℕ → ℝ} (j:ℕ)
    (budget : ∀ i < j,Funded s a (level s L i) (σ i) (h i) (ℓ i)) :
    ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G s ℤ),P.Strong a q →
      ∃ D:ℕ,D ≤ q^(1+2*j) ∧
        Shuttle P (fun g:Box s L => g.val) (fun u:Box s (level s L j) => u.val)
          (q * ∑ i ∈ Finset.range j,h i) (∑ i ∈ Finset.range j,ℓ i) D := by
  induction j with
  | zero =>
    rw [show level (s:ℝ) L 0 = L from by simp [level]]
    simp only [Nat.add_zero,pow_one,Finset.range_zero,Finset.sum_empty,mul_zero]
    filter_upwards [eventually_ge_atTop (Fintype.card (Box s L))] with q hq
    exact fun P _ => ⟨_,hq,Shuttle.refl _ _⟩
  | succ j ih =>
    have last := step boxes lines hs apos amax (level_succ (s:ℝ) L j)
      (budget j (Nat.lt_succ_self _))
    filter_upwards [ih (fun i hi => budget i (Nat.lt_succ_of_lt hi)),last] with q pre post
    intro P hP
    obtain ⟨_,size₁,ride₁⟩ := pre P hP
    obtain ⟨_,size₂,ride₂⟩ := post P hP
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add (q:ℝ)]
    refine ⟨_, ?_,Shuttle.trans ride₁ ride₂⟩
    rw [Nat.mul_succ, ← add_assoc,pow_add]
    exact Nat.mul_le_mul size₁ size₂
end Path
lemma of_geometry_hermite (boxes:BoxTheorems) (lines:Hermite.Spec) :
    Spec := by
  intro s a R L hs apos amax hsR ha hL j L' hL'
  change L' = level s L j at hL'
  subst L'
  have hs':(10:ℝ)^6 ≤ s := by exact_mod_cast hs
  obtain ⟨σ,h,ℓ,pointwise,height,leak⟩ := scheduled hs' apos hsR ha hL j
  refine ⟨1+2*j, ?_⟩
  filter_upwards [path boxes lines (by omega) apos amax j pointwise] with q path_q
  intro P hP
  obtain ⟨_,size,ride⟩ := path_q P hP
  refine ⟨_,size,Shuttle.mono ride ?_ leak⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left height (by positivity)
end OAI.ABC.Transport.Expansion
namespace OAI.Transcendence.Hermite
open Polynomial
variable {K ι:Type*} [Field K] [Fintype ι]
lemma sum_multiplicity_le (p:K[X]) {x:ι → K} (hx:Function.Injective x) :
    ∑ i,p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset,p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _
end OAI.Transcendence.Hermite
namespace OAI.ABC.Transport.Hermite
open Polynomial
abbrev Slot (m ν:ℕ) := Fin m × Fin ν
variable {R:Type*} [CommRing R] {m ν:ℕ}
def sample (x:R) : R[X] →ₗ[R] (Slot m ν → R) :=
  LinearMap.pi fun j => (lcoeff R j.2.val).comp (taylor (x+j.1.val))
def fundamental (R:Type*) [CommRing R] (j:Slot m ν) : R[X] :=
  (X - C (j.1.val:R))^j.2.val *
    ∏ k ∈ Finset.univ.erase j.1,(X - C (k.val:R))^ν
def matrix (x:R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample x (fundamental R j) i
lemma sample_apply (x:R) (f:R[X]) (j:Slot m ν) :
    sample x f j = (taylor (x+j.1.val) f).coeff j.2.val := rfl
variable {K:Type*} [Field K]
lemma zero_of_sample_zero
    (hinj:Function.Injective (fun j:Fin m => (j.val:K)))
    (x:K) (f:K[X]) (hd:f.degree < (↑(m*ν) : WithBot ℕ))
    (hf:sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn,Nat.cast_lt] at hd
  have hinj':Function.Injective (fun j:Fin m => x+(j.val:K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m*ν = ∑ _j:Fin m,ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j,⟨_,hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))
lemma matrix_map {S:Type*} [CommRing S] (x:R) (φ:R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix,Matrix.map_apply,Matrix.of_apply,sample_apply, ← coeff_map,
    map_taylor,fundamental,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_prod,map_X,_root_.map_add,map_natCast φ,map_C]
lemma slot_bound (j:Slot m ν) : j.2.val+(m - 1)*ν < m*ν := by
  have hm:0 < m := j.1.pos
  calc
    _ < ν+(m - 1)*ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul,show 1+(m - 1) = m by omega]
lemma fundamental_degree (j:Slot m ν) :
    (fundamental R j).degree < ↑(m*ν) := by
  have hx (i h:ℕ) : ((X - C (i:R))^h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i:R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by simp)))
lemma fundamental_off (i j:Slot m ν) (h:i.1 ≠ j.1) :
    sample (0:R) (fundamental R j) i = 0 := by
  have hi:i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g,hg⟩ : (X - C (i.1.val:R))^ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply,zero_add,hg,taylor_mul,taylor_pow,map_sub,taylor_X,
    taylor_C,add_sub_cancel_right,coeff_X_pow_mul',if_neg i.2.isLt.not_ge]
lemma independent_triangle {ι M:Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v:ι → M} (w:ι → ℕ) (d:ι → M →ₗ[K] K)
    (diag : ∀ i,d i (v i) ≠ 0) (off : ∀ i j,i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj',zero_mul]
      · rw [off i j (Ne.symm hj) hj',mul_zero]
def sampleLT (x:R) : degreeLT R (m*ν) →ₗ[R] (Slot m ν → R) :=
  (sample x).comp (degreeLT R (m*ν)).subtype
lemma ker_sampleLT (hinj:Function.Injective (fun j:Fin m => (j.val:K))) (x:K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)
lemma det_ne_zero (hinj:Function.Injective (fun j:Fin m => (j.val:K))) (x:K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v:Slot m ν → degreeLT K (m*ν) :=
    fun j => ⟨fundamental K j,mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit,Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0:K) (fundamental K j) j ≠ 0
    rw [sample_apply,zero_add,fundamental,taylor_mul,taylor_pow,map_sub,taylor_X,
      taylor_C,add_sub_cancel_right,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
      taylor_coeff_zero,eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0:K) (fundamental K j) i = 0
    by_cases hi:i.1 = j.1
    · rw [sample_apply,zero_add,hi,fundamental,taylor_mul,taylor_pow,map_sub,
        taylor_X,taylor_C,add_sub_cancel_right,coeff_X_pow_mul',if_neg]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi
lemma det_ne_zero_int (t:ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ:ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det,h,map_zero]
end OAI.ABC.Transport.Hermite
namespace OAI.ABC.Transport.Hermite
open Polynomial
variable {m ν:ℕ}
private def Bound (x:ℝ) (p:ℝ[X]) (B:ℝ) : Prop :=
  ∀ k:ℕ, |(taylor x p).coeff k| ≤ B
private lemma factor {x A B k:ℝ} {p:ℝ[X]} (hp:Bound x p B)
    (h:1 + |x - k| ≤ A) :
    Bound x ((X - C k)*p) (A*B) := by
  have hB:0 ≤ B := (abs_nonneg _).trans (hp 0)
  intro d
  rw [taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc, ← map_sub,
    add_mul,coeff_add,coeff_C_mul]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul,one_mul,abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
  cases d with
  | zero => simpa using hB
  | succ d => simpa only [coeff_X_mul] using hp d
private lemma factor_pow {x A k:ℝ} {p:ℝ[X]} {b:ℕ} (hp:Bound x p (A^b))
    (h:1 + |x - k| ≤ A) (r:ℕ) :
    Bound x ((X - C k)^r*p) (A^(r+b)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add,pow_succ']
    exact factor ih h
private lemma fundamental_bound {x A:ℝ} (h : ∀ i:Fin m,1 + |x - i.val| ≤ A)
    (j:Slot m ν) :
    Bound x (fundamental ℝ j) (A^(m*ν)) := by
  have prod (s:Finset (Fin m)) :
      Bound x (∏ i ∈ s,(X - C (i.val:ℝ))^ν) (A^(s.card*ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,Finset.card_empty,zero_mul,pow_zero]
      intro d
      rw [taylor_one,coeff_C]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm]
      exact factor_pow ih (h i) ν
  intro d
  refine (factor_pow (prod _) (h j.1) j.2.val d).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h j.1))
    (slot_bound j).le
lemma matrix_height (t:ℤ) (i:Slot m ν) :
    ∑ j:Slot m ν, |((matrix t i j:ℤ) : ℝ)| ≤
      Real.exp (10*m*ν*Real.log (2+m + |(t:ℝ)|)) := by
  let A := 2+(m:ℝ) + |(t:ℝ)|
  have hA:2 ≤ A :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have h (k:Fin m) : 1 + |(t:ℝ)+i.1.val - k.val| ≤ A := by
    have bd (j:Fin m) : (j.val:ℝ) < m := Nat.cast_lt.mpr j.isLt
    dsimp [A]
    rw [← le_sub_iff_add_le',abs_le]
    constructor
    · linarith only [bd k,Nat.cast_nonneg (α := ℝ) i.1.val,neg_le_abs (t:ℝ)]
    · linarith only [bd i.1,Nat.cast_nonneg (α := ℝ) k.val,le_abs_self (t:ℝ)]
  have unit (j:Slot m ν) : |((matrix t i j:ℤ) : ℝ)| ≤ A^(m*ν) := by
    change |(matrix t).map (Int.castRingHom ℝ) i j| ≤ _
    rw [matrix_map]
    exact fundamental_bound h j _
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m*ν) ≤ A^(m*ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hA _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m*ν)).le
  simp only [Finset.sum_const,Finset.card_univ,Slot,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul]
  have hpos:0 < A := lt_of_lt_of_le (by norm_num) hA
  refine (mul_le_mul_of_nonneg_right size (pow_nonneg hpos.le _)).trans ?_
  rw [← pow_add,show (10:ℝ)*m*ν = ↑(10*(m*ν)) by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log hpos]
  exact pow_le_pow_right₀ ((by norm_num:(1:ℝ) ≤ 2).trans hA) (by omega)
end OAI.ABC.Transport.Hermite
namespace OAI.ABC.Transport.Hermite
open Polynomial
open Module (finrank)
structure Line (K V B:Type) [Field K] [Fintype V]
    [Fintype B] [DecidableEq B] (ν D:ℕ) (η:ℝ) where
  F:ℤ → Matrix V B K
  π:Matrix B V K
  left_inv (z) : π*F z = 1
  plus:ℤ → Submodule K (V → K)
  sub (z) : LinearMap.range (F z).mulVecLin ≤ plus z
  size (z) : (finrank K (plus z) : ℝ) ≤ (1+η)*Fintype.card B
  w:B → V → K[X]
  degree (b v) : (w b v).natDegree ≤ D
  constantCoeff (b v) : (w b v).coeff 0 = F 0 v b
  samples (b) (z:ℤ) (h:ℕ) : h < ν →
    (fun v => (taylor (z:K) (w b v)).coeff h) ∈ plus z
namespace Line
section
variable {K V B:Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D:ℕ} {η:ℝ} (L:Line K V B ν D η)
private lemma col_mem (z:ℤ) (b:B) : (L.F z).col b ∈ L.plus z :=
  L.sub z ⟨_,(L.F z).mulVec_single_one b⟩
private lemma project_col (z:ℤ) (b:B) :
    L.π.mulVecLin ((L.F z).col b) = Pi.single b 1 := by
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,L.left_inv,
    Matrix.one_mulVec]
variable (m:ℕ)
private def stack (t:ℤ) :
    (V → degreeLT K (m*ν)) →ₗ[K] (Slot m ν → V → K) :=
  LinearMap.pi fun i => LinearMap.pi fun v =>
    (LinearMap.proj i).comp ((sampleLT (t:K)).comp (LinearMap.proj v))
end
section
variable {K V B:Type} [Field K] [Fintype B] [DecidableEq B]
 {ν D:ℕ} {η:ℝ}
variable (m:ℕ)
private lemma stack_apply (t:ℤ) (f:V → degreeLT K (m*ν)) (i:Slot m ν) (v:V) :
    stack m t f i v = sample (t:K) (f v) i := rfl
private lemma stack_ker (t:ℤ) (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    (stack (ν := ν) (K := K) (V := V) m t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext v
  exact LinearMap.ker_eq_bot'.mp (ker_sampleLT hinj (t:K)) (f v)
    (funext fun i => congrFun (congrFun hf i) v)
end
section
variable {K V B:Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
 {ν D:ℕ} {η:ℝ} (L:Line K V B ν D η)
variable (m:ℕ)
private def plusSpace (t:ℤ) : Submodule K (Slot m ν → V → K) :=
  Submodule.pi Set.univ fun i => L.plus (t+i.1.val)
private def transported (t:ℤ) : Submodule K (Slot m ν → V → K) :=
  ((L.plusSpace m 0).comap (stack m 0)).map (stack m t)
private lemma plusSpace_size (t:ℤ) :
    (finrank K (L.plusSpace m t) : ℝ) ≤ ↑(m*ν)*((1+η)*Fintype.card B) := by
  let f:(L.plusSpace m t) →ₗ[K] ((i:Slot m ν) → L.plus (t+i.1.val)) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp (L.plusSpace m t).subtype).codRestrict _ fun x =>
        Submodule.mem_pi.mp x.2 i (Set.mem_univ _)
  have hi:Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hi)).trans ?_
  rw [Module.finrank_pi_fintype,Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => L.size _)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp [Slot]
private lemma transported_size (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    finrank K (L.transported m t) ≤ finrank K (L.plusSpace m 0) := by
  have := Module.Finite.equiv (degreeLTEquiv K (m*ν)).symm
  refine (Submodule.finrank_map_le ..).trans (LinearMap.finrank_le_finrank_of_injective
    (f := (stack m 0).restrict (fun _ h => h)) ?_)
  intro _ _ h
  exact Subtype.ext (LinearMap.ker_eq_bot.mp (stack_ker m 0 hinj) (congrArg Subtype.val h))
private def family (j:Fin (m*ν - D) × B) (v:V) : degreeLT K (m*ν) :=
  ⟨X^j.1.val*L.w j.2 v,mem_degreeLT.mpr <|
    degree_le_natDegree.trans_lt <| Nat.cast_lt.mpr <| natDegree_mul_le.trans_lt <| by
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (L.degree _ _) _).trans_lt (by have := j.1.isLt; omega)⟩
private lemma family_mem (t:ℤ) (j:Fin (m*ν - D) × B) :
    stack m t (L.family m j) ∈ L.plusSpace m t := by
  refine Submodule.mem_pi.mpr fun i _ => ?_
  let z:ℤ := t+i.1.val
  have eq:stack m t (L.family m j) i =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal i.2.val,(taylor (z:K) (X^j.1.val)).coeff d.1 •
        (fun v => (taylor (z:K) (L.w j.2 v)).coeff d.2) := by
    funext v
    simp only [stack_apply,sample_apply,family,taylor_mul,coeff_mul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,z,Int.cast_add,Int.cast_natCast]
  rw [eq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (L.samples _ _ _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans_eq this) i.2.isLt
private lemma family_independent:LinearIndependent K (L.family m) := by
  let c (h:ℕ) : (V → degreeLT K (m*ν)) →ₗ[K] (V → K) :=
    ((lcoeff K h).comp (degreeLT K _).subtype).compLeft V
  have lead (j:Fin (m*ν - D) × B) : c j.1.val (L.family m j) = (L.F 0).col j.2 := by
    funext v
    change (X^_*L.w _ v).coeff _ = _
    rw [coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,L.constantCoeff]
    rfl
  refine independent_triangle (fun j => j.1.val)
    (fun j => LinearMap.proj j.2 ∘ₗ L.π.mulVecLin ∘ₗ c j.1.val) ?_ ?_
  · intro j
    change L.π.mulVecLin (c _ _) _ ≠ 0
    rw [lead,L.project_col,Pi.single_eq_same]
    exact one_ne_zero
  · intro i j hij h
    change L.π.mulVecLin (c _ _) _ = 0
    rcases h.eq_or_lt with h | h
    · rw [h,lead,L.project_col,Pi.single_eq_of_ne]
      exact fun e => hij (Prod.ext (Fin.ext h) e)
    · have hz:c i.1.val (L.family m j) = 0 := by
        funext v
        exact (coeff_X_pow_mul' _ _ _).trans (if_neg h.not_ge)
      rw [hz,map_zero,Pi.zero_apply]
private lemma intersection_lower (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    (m*ν - D)*Fintype.card B ≤ finrank K ↥(L.transported m t ⊓ L.plusSpace m t) := by
  have h := (L.family_independent m).map' (stack m t) (stack_ker m t hinj)
  have eq := finrank_span_eq_card h
  rw [Fintype.card_prod,Fintype.card_fin] at eq
  rw [← eq]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨_,L.family_mem m 0 j,rfl⟩,L.family_mem m t j⟩
private def joint (t:ℤ) : Submodule K (Slot m ν → V → K) :=
  L.transported m t ⊔ L.plusSpace m t
private def project:(Slot m ν → V → K) →ₗ[K] (Slot m ν → B → K) :=
  L.π.mulVecLin.compLeft _
private lemma project_joint (t:ℤ) : (L.joint m t).map (L.project m) = ⊤ := by
  apply top_unique
  intro y _
  refine ⟨(fun i => (L.F (t+i.1.val)).mulVec (y i)),
    Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => L.sub _ ⟨_,rfl⟩), ?_⟩
  funext i
  change L.π.mulVec ((L.F _).mulVec (y i)) = y i
  rw [Matrix.mulVec_mulVec,L.left_inv,Matrix.one_mulVec]
private lemma in_transported (t:ℤ) (j:Slot m ν) (b:B) :
    (fun i => matrix (t:K) i j • (L.F j.1.val).col b) ∈ L.transported m t := by
  let f:V → degreeLT K (m*ν) := fun v =>
    ⟨(L.F j.1.val) v b • fundamental K j,
      (degreeLT K _).smul_mem _ (mem_degreeLT.mpr (fundamental_degree _))⟩
  have entry (u:ℤ) (i:Slot m ν) :
      stack m u f i = matrix (u:K) i j • (L.F j.1.val).col b := by
    funext v
    rw [stack_apply]
    change sample _ (L.F _ v b • fundamental K j) i = _
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_comm _ _
  refine ⟨f,Submodule.mem_comap.mpr (Submodule.mem_pi.mpr ?_),funext (entry t)⟩
  intro i _
  rw [entry,Int.cast_zero,zero_add]
  by_cases hi:i.1 = j.1
  · rw [hi]
    exact Submodule.smul_mem _ _ (L.col_mem _ _)
  · have hz:matrix (0:K) i j = 0 := fundamental_off i j hi
    rw [hz,zero_smul]
    exact Submodule.zero_mem _
private def delta (t:ℤ) : Matrix (Slot m ν × V) (Slot m ν × B) K :=
  discrepancy (fun j => L.F j.1.val) (fun i => L.F (t+i.1.val)) (matrix (t:K))
private lemma col_delta (t:ℤ) (j:Slot m ν) (b:B) :
    LinearEquiv.curry K K _ _ ((L.delta m t).col (j,b)) ∈
      L.joint m t ⊓ (L.project m).ker := by
  have eq:LinearEquiv.curry K K _ _ ((L.delta m t).col (j,b)) =
      (fun i => matrix (t:K) i j • (L.F j.1.val).col b) -
      (fun i => matrix (t:K) i j • (L.F (t+i.1.val)).col b) := by
    funext i v
    exact mul_sub _ _ _
  rw [eq]
  constructor
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (L.in_transported m t j b))
      (Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ =>
        Submodule.smul_mem _ _ (L.col_mem _ _)))
  · apply LinearMap.mem_ker.mpr
    funext i
    change L.π.mulVecLin (_ • _ - _ • _) = 0
    rw [map_sub,map_smul,map_smul,L.project_col,L.project_col,sub_self]
private lemma rank_joint (t:ℤ) :
    (m*ν)*Fintype.card B+(L.delta m t).rank ≤ finrank K (L.joint m t) := by
  let e := LinearEquiv.curry K K (Slot m ν) V
  have h:(L.delta m t).rank ≤ finrank K ↥(L.joint m t ⊓ (L.project m).ker) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← e.finrank_map_eq]
    refine Submodule.finrank_mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j,b⟩,rfl⟩
    exact L.col_delta m t j b
  have eq := ((L.project m).domRestrict (L.joint m t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,L.project_joint,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,
    finrank_top,Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi,Finset.sum_const,Finset.card_univ,Slot,
    Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at eq
  exact eq ▸ Nat.add_le_add_left h _
private lemma rank_count (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    m*ν*Fintype.card B+(L.delta m t).rank+m*ν*Fintype.card B ≤
      finrank K (L.plusSpace m 0)+finrank K (L.plusSpace m t)+D*Fintype.card B := by
  have h := L.intersection_lower m t hinj
  rw [Nat.sub_mul] at h
  have h' := L.rank_joint m t
  unfold joint at h'
  have h'' := L.transported_size m t hinj
  have eq := (L.transported m t).finrank_sup_add_finrank_inf_eq (L.plusSpace m t)
  omega
private lemma rank_estimate (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    ((L.delta m t).rank:ℝ) ≤ (2*η*(m*ν)+D)*Fintype.card B := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (L.rank_count m t hinj)
  have h₁ := L.plusSpace_size m 0
  have h₂ := L.plusSpace_size m t
  push_cast at h h₁ h₂
  linarith only [h,h₁,h₂]
lemma rank_bound (t:ℤ)
    (hinj:Function.Injective (fun j:Fin m => (j.val:K))) :
    ((discrepancy (fun j:Slot m ν => L.F j.1.val) (fun i => L.F (t+i.1.val))
      (matrix (t:K))).rank:ℝ) ≤ (2*η*(m*ν)+D)*Fintype.card B :=
  L.rank_estimate m t hinj
end
end Line
end OAI.ABC.Transport.Hermite
namespace OAI.ABC.Transport.Hermite
open Decoder Filter
variable {s m ν q:ℕ} {a σ:ℝ}
structure Fits (s:ℕ) (a σ:ℝ) (q m ν:ℕ) : Prop where
  σpos:0 < σ
  small:σ ≤ a/(2*(s:ℝ)^3)
  large:(s:ℝ)^3 ≤ σ*q
  many:(ν:ℝ) ≤ σ*q
  loss:4*(s:ℝ)^2*q ≤ (2*(s:ℝ)^3*σ/a)*(m*ν)
lemma choose_parameters (hs:2 ≤ s) (ha:0 < a) (ha':a ≤ 1/4)
    (hσ:0 < σ) (hσ':σ ≤ a/(2*(s:ℝ)^3)) (hq':(s:ℝ)^3 ≤ σ*q) :
    ∃ m ν:ℕ,0 < m ∧ 0 < ν ∧
      (m:ℝ) ≤ 12*(s:ℝ)^2/σ^2 ∧ Fits s a σ q m ν := by
  have hs2:(2:ℝ) ≤ s := by exact_mod_cast hs
  have hs1:(1:ℝ) ≤ s := (by norm_num:(1:ℝ) ≤ 2).trans hs2
  have ha1:a ≤ 1 := ha'.trans (by norm_num)
  have hσ1:σ ≤ 1 := hσ'.trans ((div_le_self ha.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1))).trans ha1)
  have hq := hs2.trans ((le_self_pow₀ hs1 (by decide)).trans hq')
  let m := ⌈2/σ^2⌉₊
  let ν := ⌊σ*q⌋₊
  have hm:2/σ^2 ≤ (m:ℝ) := Nat.le_ceil _
  have hν:σ*q/2 ≤ (ν:ℝ) := by
    have hl:σ*q < (ν:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hq,hl]
  refine ⟨m,ν,Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm),
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hq]) hν),
    ?_,hσ,hσ',hq',Nat.floor_le (by positivity), ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [div_add_one (by positivity:σ^2 ≠ 0)]
    exact div_le_div_of_nonneg_right
      (by linarith only [pow_le_one₀ hσ.le hσ1 (n := 2),one_le_pow₀ hs1 (n := 2)])
      (by positivity)
  · calc
      4*(s:ℝ)^2*q = 2*2*(s:ℝ)^2*q := by norm_num
      _ ≤ 2*s*(s:ℝ)^2*q := by gcongr
      _ = (2*(s:ℝ)^3*σ/1)*(2/σ^2*(σ*q/2)) := by
        field_simp
      _ ≤ (2*(s:ℝ)^3*σ/a)*(m*ν) := by gcongr
private lemma leakage {p:ℕ} [Fact p.Prime] (fit:Fits s a σ q m ν)
    (P:Packet (G s ℤ) p) (str:P.Strong a q) (large:m ≤ p)
    (i:Fin s) (g:G s ℤ) (t:ℤ) :
    Leaks P (fun j:Slot m ν => g*simple i (j.1.val:ℤ))
      (fun j => g*simple i (t+j.1.val)) (matrix t)
      (10*(s:ℝ)^3*σ/a) := by
  obtain ⟨B,hsub,hsize,hw⟩ := str.line σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g i 0
  let L:Line (ZMod p) P.V P.B ν (4*s^2*q) (4*(s:ℝ)^3*σ/a) :=
    { F := fun z => P.F (g*simple i z)
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := fun z => B (g*simple i z)
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero] using we b v
      samples := fun b z h lh => ws b z h
        ((show (h:ℝ)+1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj:Function.Injective (fun j:Fin m => (j.val:ZMod p)) := by
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le large),
        ZMod.val_natCast_of_lt (k.isLt.trans_le large)] at hv
    exact Fin.ext hv
  unfold Leaks OAI.Transcendence.MatrixApprox.LowRank red
  rw [matrix_map]
  refine (L.rank_bound m t hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m*ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))
lemma Fits.good (fit:Fits s a σ q m ν) (P:PacketSys (G s ℤ))
    (str:P.Strong a q) (i:Fin s) (g:G s ℤ) (t:ℤ) :
    Good P (fun j:Slot m ν => g*simple i (j.1.val:ℤ))
      (fun j => g*simple i (t+j.1.val)) (matrix t)
      (10*m*ν*Real.log (2+m + |(t:ℝ)|)) (10*(s:ℝ)^3*σ/a) := by
  refine ⟨?_,matrix_height t, ?_⟩
  · let d₀:DecidableEq (Slot m ν) := inferInstance
    intro d
    have hd:d = d₀ := Subsingleton.elim _ _
    subst d
    exact det_ne_zero_int t
  · filter_upwards [eventually_ge_atTop m] with p hp
    intro _ k
    simpa only [mul_assoc] using leakage fit (P p) (str p) hp i (k*g) t
lemma established:Spec := by
  intro s a σ hs ha ha' hσ hσ'
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop ((s:ℝ)^3))] with q hq
  intro P str
  obtain ⟨m,ν,hm,hν,hcard,fit⟩ := choose_parameters hs ha ha' hσ hσ' hq
  refine ⟨m,ν,hm,hν,hcard,fit.many,fun i g t => ⟨⟨_,fit.good P str i g t⟩,
    ⟨matrix (-t), ?_⟩⟩⟩
  simpa only [mul_assoc, ← simple_add,add_neg_cancel_left,Int.cast_neg,abs_neg]
    using fit.good P str i (g*simple i t) (-t)
end OAI.ABC.Transport.Hermite
namespace OAI.ABC.Transport.Expansion
lemma proved:Spec :=
  of_geometry_hermite boxTheorems Hermite.established
end OAI.ABC.Transport.Expansion
namespace FermatCatalanBlocks.Column
open OAI.ABC.Decoder Polynomial
open scoped Classical
section
variable {s p q d:ℕ} [Fact p.Prime] [NeZero s]
def wide (p d:ℕ) [Fact p.Prime] (w:G s ℤ → Word s) (a:ℝ) (ha:0 ≤ a) :
    Packet (G s ℤ) p where
  V := Room p s d
  B := Window p s d a
  inhV := ⟨⟨0,by simp⟩⟩
  inhB := ⟨⟨⟨0,by simp⟩,by simpa using ha⟩⟩
  π := select (p := p) (inc p s d a)
  F g := frame p d a (w g)
  left_inv g := project_frame (w g) (Function.Embedding.refl _)
def Grows (p s d:ℕ) [Fact p.Prime] (a:ℝ) : Prop :=
  let r := coreRadius s d
  ∀ h:ℝ,0 ≤ h → (s:ℝ)^3/r*h ≤ 1 →
    (Fintype.card (Window p s d (a+h)) : ℝ) ≤
      (1+2*((s:ℝ)^3/r*h))*Fintype.card (Window p s d a)
lemma wide_strong (w:G s ℤ → Word s)
    (step : ∀ (g:G s ℤ) (i:Fin s) (x:ℤ),
      point p (w (g*simple i x)) = point p (w g ++ [(i.rev,x)]))
    (hq:0 < q) (dimEq:d = 4*s^2*q*p^(s-1)) (a:ℝ) (ha:0 ≤ a)
    (growth:Grows p s d a)
    (size:(Fintype.card (Room p s d) : ℝ) ≤
      (8*(s:ℝ)^2/(1/(s:ℝ)^7))^(s^3:ℕ)*Fintype.card (Window p s d a))
    (pop:Fintype.card (Room p s d) ≤ (4*s^2*q*p^s+1)^(s^3)) :
    (wide p d w a ha).Strong (1/(s:ℝ)^7) q := by
  subst d
  let k := 4*s^2*q
  let e := s-1
  let d := k*p^e
  have hp:0 < (p:ℝ) := by exact_mod_cast (Fact.out:p.Prime).pos
  have hs:0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  refine ⟨size,pop,?_⟩
  intro σ pos sm _
  let n := ⌊σ*q⌋₊
  let t := (n:ℝ)*(p:ℝ)^e
  have hn:(n:ℝ) ≤ σ*q := Nat.floor_le (by positivity)
  have scale:(s:ℝ)^3/coreRadius s d*t ≤ 2*(s:ℝ)^10*σ := by
    calc
      _ = 2*(s:ℝ)^10*((n:ℝ)/q) := by
        unfold coreRadius d k t
        push_cast
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr hn) (by positivity)
  have small:2*(s:ℝ)^10*σ ≤ 1 := by
    field_simp at sm
    linarith only [sm]
  have vol := growth t (by unfold t; positivity) (scale.trans small)
  refine ⟨fun g => space p d (a+t) (w g),?_,?_,?_⟩
  · intro g
    change LinearMap.range (frame p d a (w g)).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    exact included (w g) m (le_add_of_nonneg_right (by unfold t; positivity))
  · intro g
    refine (Nat.cast_le.mpr (dim p d (a+t) (w g))).trans (vol.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply add_le_add_right
    refine (mul_le_mul_of_nonneg_left scale (by norm_num:(0:ℝ) ≤ 2)).trans_eq ?_
    field_simp
    ring
  · intro g i z b
    obtain ⟨f,deg,anchor,nodes⟩ := normalized (p := p) (k := k) (e := e)
      (a := a) (w (g*simple i z)) i.rev b n
    refine ⟨fun v => taylor (-(z:ZMod p)) (f v),?_,?_,?_⟩
    · intro v
      rw [natDegree_taylor]
      exact deg v
    · intro v
      rw [taylor_eval,add_neg_cancel]
      exact anchor v
    · intro x h lt
      have hl:h < n := Nat.le_floor (by simpa using lt)
      have e1:point p (w (g*simple i z) ++ [(i.rev,x-z)]) = point p (w (g*simple i x)) := by
        rw [← step,mul_assoc, ← simple_add,add_sub_cancel]
      have e2:space p d (a+t) (w (g*simple i z) ++ [(i.rev,x-z)]) =
          space p d (a+t) (w (g*simple i x)) := by simp only [space,cell,e1]
      change (fun v:Room p s d => (taylor (x:ZMod p) (taylor (-(z:ZMod p)) (f v))).coeff h) ∈ space p d (a+t) (w (g*simple i x))
      rw [← e2]
      simpa only [taylor_taylor,Int.cast_add,Int.cast_neg,sub_eq_add_neg] using nodes (x-z) h hl
end
end FermatCatalanBlocks.Column
namespace FermatCatalanBlocks.Column
open OAI.LinearAlgebra OAI.ABC
open OAI.ABC.Decoder hiding central
open OAI.ABC.Transport.BoxAux
open scoped Pointwise
section
variable {s:ℕ} {R:Type} [CommRing R]
def index (i:Fin s) := i.rev
private def augment (u:Fin s → R) (j:Fin (s+1)) :=
  Fin.cons (α := fun _ => R) 1 u j.rev
private lemma augment_cast (u:Fin s → R) (i:Fin s) :
    augment u i.castSucc = u (index i) := by
  rw [augment,Fin.rev_castSucc,Fin.cons_succ,index]
private lemma augment_last (u:Fin s → R) : augment u (Fin.last s) = 1 := by
  rw [augment,Fin.rev_last,Fin.cons_zero]
private lemma augment_succ (u:Fin s → R) (i:Fin s) :
    augment u i.succ = prior (index i) u := by
  rw [augment,Fin.rev_succ,prior]
  unfold index
  split
  next h => rw [show i.rev.castSucc = 0 from Fin.ext h,Fin.cons_zero]
  next h =>
    let j:Fin s := ⟨i.rev.val - 1,by omega⟩
    have he:i.rev.castSucc = j.succ := by
      apply Fin.ext
      change i.rev.val = i.rev.val - 1+1
      omega
    rw [he,Fin.cons_succ]
private lemma augment_injective:Function.Injective (augment (s := s) (R := R)) := by
  intro u v h
  funext i
  simpa only [augment_cast,index,Fin.rev_rev] using congrFun h i.rev.castSucc
private lemma root_act (r:Root s) (x:ℤ) (v:Fin (s+1) → R) (j:Fin (s+1)) :
    (Unitriangular.map (Int.castRingHom R) (r.elem x)).actVec v j =
      v j+if j = r.i then (x:R)*v r.j else 0 := by
  rw [Root.map_elem,Unitriangular.actVec,Matrix.mulVecLin_apply,Root.mat_elem,
    Matrix.transvection,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec]
  simp [Function.update_apply]
private lemma simple_act (i:Fin s) (x:ℤ) (u:Fin s → R) :
    (Unitriangular.map (Int.castRingHom R) (simple i x)).actVec (augment u) =
      augment (act [(index i,x)] 1 u) := by
  funext j
  rw [simple,root_act,Root.simple_i,Root.simple_j,augment_succ]
  induction j using Fin.lastCases with
  | last => simp [augment_last,(Fin.castSucc_lt_last i).ne']
  | cast j =>
    rw [augment_cast,augment_cast]
    by_cases h:j = i
    · subst j
      simp [act,move]
    · have hn:index i ≠ index j := Fin.rev_injective.ne (Ne.symm h)
      simp [act,move,Fin.castSucc_inj,h,hn]
private lemma central_act [NeZero s] (x:ℤ) (u:Fin s → R) :
    (Unitriangular.map (Int.castRingHom R) (Decoder.central s x)).actVec (augment u) =
      augment (central x u) := by
  funext j
  rw [Decoder.central,root_act,Root.top_i,Root.top_j,augment_last,mul_one]
  induction j using Fin.lastCases with
  | last =>
    have h:Fin.last s ≠ 0 := (Root.top s).lt.ne'
    simp [augment_last,h]
  | cast j =>
    have h:index j = highRow s ↔ j.castSucc = 0 := by
      change j.rev = (0:Fin s).rev ↔ _
      rw [Fin.rev_inj,Fin.castSucc_eq_zero_iff]
    simp only [augment_cast,central,h]
    split <;> simp [add_comm]
private def Represented (g:G s ℤ) : Prop :=
  ∃ w:Word s, ∀ {K:Type} [CommRing K] (u:Fin s → K),
    (Unitriangular.map (Int.castRingHom K) g).actVec (augment u) = augment (act w 1 u)
private lemma represented_pow {T:Set (G s ℤ)} (hT : ∀ a ∈ T,Represented a)
    {n:ℕ} {g:G s ℤ} (h:g ∈ T^n) : Represented g := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero,Set.mem_one] at h
    subst g
    refine ⟨[], ?_⟩
    intro K _ u
    rw [map_one,Unitriangular.actVec_one,act,List.foldr_nil]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨v,hv⟩ := ih ha
    obtain ⟨w,hw⟩ := hT b hb
    refine ⟨v ++ w, ?_⟩
    intro K _ u
    rw [map_mul,Unitriangular.actVec_mul,hw,hv,append]
private lemma represented (g:G s ℤ) : Represented g := by
  refine represented_pow (T := {a | Represented a}) (fun _ h => h) (mem_pow_card_root _ g ?_)
  intro r
  let x := Decoder.entry g r
  have:NeZero s := ⟨(r.step_pos.trans_le r.step_le).ne'⟩
  have h := elem_cost (Nat.succ_pos x.natAbs) s r r.step_le x.natAbs
    ((Nat.le_succ _).trans (Nat.le_self_pow r.step_pos.ne' _))
  have hx:r.elem x ∈ letters s (x.natAbs+1)^(8^s:ℕ) := by
    rw [Int.natCast_natAbs] at h
    rcases le_total 0 x with h0 | h0
    · simpa only [abs_of_nonneg h0] using h
    · simpa only [abs_of_nonpos h0,Root.elem_neg,inv_inv] using inv_letters_pow h
  refine represented_pow ?_ hx
  rintro _ ⟨i,t,_,rfl⟩
  exact ⟨[(index i,t)],fun u => simple_act i t u⟩
def word (g:G s ℤ) : Word s := Classical.choose (represented g)
private lemma word_spec (g:G s ℤ) (u:Fin s → R) :
    (Unitriangular.map (Int.castRingHom R) g).actVec (augment u) =
      augment (act (word g) 1 u) :=
  Classical.choose_spec (represented g) u
lemma act_word_simple (g:G s ℤ) (i:Fin s) (x:ℤ) (u:Fin s → R) :
    act (word (g*simple i x)) 1 u = act (word g ++ [(index i,x)]) 1 u := by
  apply augment_injective
  rw [← word_spec,map_mul,Unitriangular.actVec_mul,simple_act,word_spec,append]
lemma act_word_central [NeZero s] (g:G s ℤ) (x:ℤ) (u:Fin s → R) :
    act (word (g*Decoder.central s x)) 1 u = act (word g) 1 (central x u) := by
  apply augment_injective
  rw [← word_spec,map_mul,Unitriangular.actVec_mul,central_act,word_spec]
end
end FermatCatalanBlocks.Column
namespace FermatCatalanBlocks.Column.Joint
open MvPolynomial OAI.ABC OAI.ABC.Witt
open OAI.Transcendence.MatrixApprox
open scoped Kronecker Classical
section
variable {p s d n q t:ℕ} [Fact p.Prime] [NeZero s]
  {σ I Alt Row Col Mask:Type}
def packetMatrix (g:Fin n → Word s)
    (T:WP σ s (ZMod p) →ₗ[ZMod p] WP (Fin n) s (ZMod p))
    (G:Matrix Col Row (WP σ s (ZMod p))) :
    Matrix ((Fin n → SmallCore p s d) × Col) ((Fin n → Room p s d) × Row) (ZMod p) :=
  .of fun b v => gather (fun j => scalar (g j) (b.1 j) (v.1 j)) (T (G b.2 v.2))
lemma packetMatrix_mul [Fintype Row] (g:Fin n → Word s)
    (T:WP σ s (ZMod p) →ₗ[ZMod p] WP (Fin n) s (ZMod p))
    (G:Matrix Col Row (WP σ s (ZMod p)))
    (P:Fin n → Matrix (Room p s d) (SmallCore p s d) (ZMod p))
    (S:Matrix Row Col (ZMod p)) (b b':Fin n → SmallCore p s d) (c c':Col) :
    (packetMatrix (d := d) g T G*(piKronecker P ⊗ₖ S)) (b,c) (b',c') =
      packet g b (fun j => (P j).col (b' j))
        (T ((G*S.map (C (σ := σ × Fin s))) c c')) := by
  rw [packet,← gather_sum,Matrix.mul_apply,Fintype.sum_prod_type,LinearMap.sum_apply]
  refine Finset.sum_congr (by ext; simp) fun v _ => ?_
  rw [LinearMap.smul_apply,smul_eq_mul,Matrix.mul_apply,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.map_apply,mul_comm (G c r),← MvPolynomial.smul_eq_C_mul,map_smul,map_smul,smul_eq_mul]
  simp only [packetMatrix,Matrix.of_apply,Matrix.kronecker_apply,piKronecker_apply,Matrix.col,Matrix.transpose_apply]
  ring
lemma packet_projection (π:Matrix (SmallCore p s d) (Room p s d) (ZMod p))
    (proj : ∀ b v,π b v = if b.val = v then 1 else 0)
    (g:Fin n → Word s) (b b':Fin n → SmallCore p s d)
    (P:Fin n → Matrix (Room p s d) (SmallCore p s d) (ZMod p)) :
    packet g b (fun j => (P j).col (b' j)) 1 =
      ∏ j,(π*P j) (b j) (b' j) := by
  rw [packet,gather_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [LinearMap.sum_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro v _
  rw [LinearMap.smul_apply,smul_eq_mul,mul_comm,proj]
  change (extract (b i).val *
    waeval (R := ZMod p) (fun _:Unit => read p s (g i)) 1).coeff v.val*_ = _
  rw [map_one,mul_one]
  simp [extract,coeff_monomial,Subtype.val_inj,Matrix.col]
lemma axis_decode [Fintype σ] [Fintype Row] [DecidableEq Col]
    (A:Fin n → σ → ℤ) (z:I → σ → ℤ) (T:MapAt A p s q)
    (S:I → Alt → Matrix Row Col (ZMod p)) (first:Alt)
    (cert : ∀ target,HasCert (fun i x => (z i x:W p s (ZMod p))) S first target
      ((s:ℝ)^2*(t*(p:ℝ)^(s-1))) (1/(s:ℝ)^3*(t*(p:ℝ)^(s-1))))
    (hs:10^10 ≤ (s:ℝ)) (lo:1/(s:ℝ)^3*n*q ≤ (t:ℝ))
    (hi:(t:ℝ) ≤ 2*(1/(s:ℝ)^3)*n*q) (dim:d = 4*s^2*q*p^(s-1))
    {a:ℝ} (ha:0 ≤ a) (width:a ≤ 2*coreRadius s d)
    (π:Matrix (SmallCore p s d) (Room p s d) (ZMod p))
    (proj : ∀ b v,π b v = if b.val = v then 1 else 0)
    (F:I → Fin n → Mask → Matrix (Room p s d) (SmallCore p s d) (ZMod p))
    (g:Mask → Word s) (h:I → Fin n → Word s)
    (centered : ∀ i j,IsCentral (mixAxes A z i j) (h i j))
    (good : ∀ i j e b,(F i j e).col b ∈ space p d a (g e ++ h i j)) :
    Decoder.HasDecode (1/(s:ℝ)^10) S first π F := by
  subst d
  intro target mask
  obtain ⟨G,dg,old,hit⟩ := cert target
  refine ⟨packetMatrix (g ∘ mask) T.T G,?_⟩
  intro i P J hJ hP
  obtain ⟨hd,room,budget⟩ := scale_bounds hs lo hi hJ width
  have deg (ℓ:Alt) (c c':Col) :
      Deg (wt p) ((s:ℝ)^2*(t*(p:ℝ)^(s-1)))
        ((G*(S i ℓ).map (C (σ := σ × Fin s))) c c') := by
    rw [Matrix.mul_apply]
    apply Deg.sum
    intro r _
    rw [mul_comm (G c r)]
    exact (dg c r).C_mul _
  have compare (b b':Fin n → SmallCore p s (4*s^2*q*p^(s-1)))
      (f u:WP σ s (ZMod p))
      (hf:Deg (wt p) ((s:ℝ)^2*(t*(p:ℝ)^(s-1))) f)
      (hu:Deg (wt p) ((s:ℝ)^2*(t*(p:ℝ)^(s-1))) u)
      (jet:Jet (fun x => (z i x:W p s (ZMod p))) (1/(s:ℝ)^3*(t*(p:ℝ)^(s-1))) f u) :
      packet (g ∘ mask) b (fun j => (P j).col (b' j)) (T.T f) =
      packet (g ∘ mask) b (fun j => (P j).col (b' j)) (T.T u) := by
    rw [← sub_eq_zero,← map_sub,← map_sub]
    refine packet_zero _ _ (centered i) ha room _ _ _ J budget ?_ _ ?_ ?_
    · intro j hj
      rw [hP j hj]
      exact good i j (mask j) (b' j)
    · intro j
      have eq:(partWeight p j:Fin n × Fin s → ℝ) =
          fun x => if x.1 = j then wt p x else 0 := by
        funext x
        simp [partWeight,scaledWt,ite_mul]
      rw [eq]
      refine (T.deg _ j).mono ?_
      have:(s:ℝ) ≤ 2*s := by linarith
      gcongr
    · have he := T.jet (hf.mono hd) (hu.mono hd) jet
      simpa only [mixAxes,Int.cast_sum,Int.cast_mul,Jet,sub_zero,map_sub] using he
  constructor
  · intro ℓ
    have eq:piKronecker P ⊗ₖ (S i first - S i ℓ) =
        (piKronecker P ⊗ₖ S i first) - (piKronecker P ⊗ₖ S i ℓ) := by
      ext ⟨v,r⟩ ⟨b,c⟩
      simp only [Matrix.kronecker_apply,Matrix.sub_apply,mul_sub]
    rw [eq,Matrix.mul_sub,sub_eq_zero]
    ext ⟨b,c⟩ ⟨b',c'⟩
    rw [packetMatrix_mul (g ∘ mask) T.T G P (S i first) b b' c c',
      packetMatrix_mul (g ∘ mask) T.T G P (S i ℓ) b b' c c']
    exact compare b b' _ _ (deg first c c') (deg ℓ c c') (old i ℓ c c')
  · intro eq
    subst i
    ext ⟨b,c⟩ ⟨b',c'⟩
    have one:Deg (wt p) ((s:ℝ)^2*(t*(p:ℝ)^(s-1)))
        ((1:Matrix Col Col (WP σ s (ZMod p))) c c') := by
      rw [Matrix.one_apply]
      split
      · exact Deg.one (by positivity)
      · exact Deg.zero
    rw [packetMatrix_mul (g ∘ mask) T.T G P (S target first) b b' c c',
      compare b b' _ _ (deg first c c') one (hit c c')]
    by_cases he:c = c' <;>
      simp [he,piKronecker_apply,Matrix.one_apply,T.one,packet_projection π proj]
end
end FermatCatalanBlocks.Column.Joint
namespace FermatCatalanBlocks.Column
open Filter Real OAI.ABC.Witt
open scoped Classical
private lemma coord_count (s:ℕ) : s*s ≤ s^3 := by
  cases s with
  | zero => simp
  | succ s =>
    rw [← sq]
    exact Nat.pow_le_pow_right (Nat.succ_pos s) (by decide)
lemma room_pop (p s q:ℕ) [Fact p.Prime] :
    Fintype.card (Room p s (4*s^2*q*p^(s-1))) ≤ (4*s^2*q*p^s+1)^(s^3) := by
  let d := 4*s^2*q*p^(s-1)
  have hp:1 ≤ p := (Fact.out:p.Prime).pos
  have hw (i:Coord s) : 1 ≤ degree p i := by
    unfold degree
    exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by exact_mod_cast hp))
  have bound (v:Room p s d) (i:Coord s) : v.val i ≤ d := by
    refine (Finsupp.le_degree i v.val).trans ?_
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← weight_one]
    exact (weight_mono (w := 1) hw v.val).trans v.property
  let code (v:Room p s d) (i:Coord s) : Fin (d+1) :=
    ⟨v.val i,Nat.lt_succ_of_le (bound v i)⟩
  have inj:Function.Injective code := by
    intro u v h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  have card:Fintype.card (Room p s d) ≤ (d+1)^(s*s) := by
    simpa only [Coord,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective code inj
  have hd:d ≤ 4*s^2*q*p^s :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.sub_le _ _))
  exact card.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ hd) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (coord_count s)))
lemma room_size (s q:ℕ) :
    ∃ e:ℕ, ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      Fintype.card (Room p s (4*s^2*q*p^(s-1))) ≤ p^e := by
  refine ⟨(s+1)*s^3, ?_⟩
  filter_upwards [eventually_ge_atTop (4*s^2*q+1)] with p hp
  intro inst
  refine (room_pop p s q).trans ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ' p s]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hp)
  rw [add_mul,one_mul]
  exact Nat.add_le_add_left (one_le_pow₀ inst.out.pos) _
lemma window_dim (p s d:ℕ) [Fact p.Prime] (hs:10^10 ≤ (s:ℝ))
    {a:ℝ} (ha:coreRadius s d ≤ a) :
    (Fintype.card (Room p s d) : ℝ) ≤
      (8*(s:ℝ)^2/(1/(s:ℝ)^7))^(s^3)*Fintype.card (Window p s d a) := by
  have sp:0 < (s:ℝ) := by linarith
  have sn:0 < s := by exact_mod_cast sp
  have v := volume p s d (8*s^9) (by positivity) (r := coreRadius s d)
    (by unfold coreRadius; push_cast; rw [mul_div_cancel₀ _ (by positivity)])
  have bound:Fintype.card (Room p s d) ≤
      (8*s^9)^(s^3)*Fintype.card (Window p s d a) :=
    v.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (coord_count s))
      (Fintype.card_le_of_embedding (embed ha)))
  rw [show 8*(s:ℝ)^2/(1/(s:ℝ)^7) = 8*(s:ℝ)^9 by rw [one_div,div_inv_eq_mul]; ring]
  exact_mod_cast bound
lemma core_aspect (p s d:ℕ) [Fact p.Prime] (hs:10^10 ≤ (s:ℝ)) :
    log (Fintype.card (Room p s d)) ≤
      (s:ℝ)^5+log (Fintype.card (Core p s d (coreRadius s d))) := by
  have hr:0 ≤ coreRadius s d := by unfold coreRadius; positivity
  have room:0 < (Fintype.card (Room p s d) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0,by simp⟩⟩)
  have core:0 < (Fintype.card (Core p s d (coreRadius s d)) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨⟨0,by simp⟩,by simpa using hr⟩⟩)
  have bound := log_le_log room (small_ratio p s d hs)
  rw [log_mul (exp_pos _).ne' core.ne',log_exp] at bound
  exact bound.trans (add_le_add (pow_le_pow_right₀ (by linarith) (by decide)) le_rfl)
end FermatCatalanBlocks.Column
instance inst_OAI_NumberTheory_ABC_Seed_axisFin:type_of% @OAI.ABC.Seed.axisFin := @OAI.ABC.Seed.axisFin
instance inst_OAI_NumberTheory_ABC_Seed_axisDec:type_of% @OAI.ABC.Seed.axisDec := @OAI.ABC.Seed.axisDec
instance inst_OAI_NumberTheory_ABC_Seed_axisNe:type_of% @OAI.ABC.Seed.axisNe := @OAI.ABC.Seed.axisNe
namespace OAI.ABC.Assembly
variable {σ:Scale}
structure Plan (seed:Seed σ) where
  A:Fin σ.n → seed.Axis → ℤ
  signs : ∀ j x, |A j x| = 1
  moments:Polar.Moments A
  start:ℝ
  hub:ℝ
  far:Fin σ.N → ℝ
  start_eq:start = 100*σ.S^196
  hub_grid : ∃ t:ℕ,hub = (1+1/(8*(seed.s:ℝ)))^t*start
  hub_lo:σ.S^214 ≤ hub
  hub_hi:hub ≤ 2*σ.S^214
  far_grid (i) : ∃ t:ℕ,far i = (1+1/(8*(seed.s:ℝ)))^t*hub
  far_lo (i) : 10*(seed.H i/seed.k) ≤ far i
  far_hi (i) : far i ≤ 20*(seed.H i/seed.k)
def Plan.y {seed:Seed σ} (r:Plan seed) (i:Fin σ.N) (j:Fin σ.n) : ℤ :=
  ∑ x,r.A j x*seed.z i x
structure Fits (σ:Scale) (T q:ℕ) : Prop where
  two_le_q:2 ≤ q
  q_le:q ≤ T^2
  lo:σ.gamma*σ.n*q ≤ T
  hi:(T:ℝ) ≤ 2*σ.gamma*σ.n*q
end OAI.ABC.Assembly
namespace OAI.ABC
open Real Filter
variable {σ:Scale}
namespace Seed
variable (seed:Seed σ)
lemma two_le_s:2 ≤ seed.s := le_trans (by norm_num) seed.s_lo
lemma s_pos:0 < seed.s := lt_of_lt_of_le (by decide) seed.two_le_s
instance:NeZero seed.s := ⟨seed.s_pos.ne'⟩
lemma pow_le_k:σ.S^225 ≤ seed.k :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans seed.k_lo)
lemma one_le_k:1 ≤ seed.k := (one_le_pow₀ σ.S_gt_one.le).trans seed.pow_le_k
lemma k_pos:0 < seed.k := zero_lt_one.trans_le seed.one_le_k
lemma k_le_div (i) : seed.k ≤ seed.H i/seed.k := by
  rw [le_div_iff₀ seed.k_pos, ← pow_two]
  exact seed.H_ge_sq i
lemma one_le_H (i) : 1 ≤ seed.H i := (one_le_pow₀ seed.one_le_k).trans (seed.H_ge_sq i)
lemma H_pos (i) : 0 < seed.H i := zero_lt_one.trans_le (seed.one_le_H i)
end Seed
namespace Assembly
lemma exists_grid_scale {u x s:ℝ} (hs:1 ≤ s) (hu:0 < u) (hx:u ≤ x) :
    ∃ v,(∃ t:ℕ,v = (1+1/(8*s))^t*u) ∧ x ≤ v ∧ v ≤ 2*x := by
  let r := 1+1/(8*s)
  have hs':0 < 8*s := by positivity
  have hr:1 < r := lt_add_of_pos_right _ (by positivity)
  have hr':r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t,h,h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_,⟨t+1,rfl⟩,((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r^_*_ ≤ _
  rw [pow_succ',mul_assoc]
  have hr0:0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)
lemma plan_exists (signs:Polar.SignsStatement) (seed:Seed σ) : Nonempty (Plan seed) := by
  obtain ⟨A,hs,hm⟩ :=
    signs seed.Q seed.two_le_Q seed.power_two seed.Axis σ.n seed.card_le_Q seed.n_mult
  have hs':(1:ℝ) ≤ seed.s := by exact_mod_cast seed.s_pos
  have S := σ.S_pos
  obtain ⟨hub,grid_hub,lo,hi⟩ := exists_grid_scale (u := 100*σ.S^196) (x := σ.S^214)
    hs' (by positivity) (σ.mul_power_le (by norm_num) (by decide))
  have lower (i) : hub ≤ 10*(seed.H i/seed.k) := by
    calc
      _ ≤ 2*σ.S^214 := hi
      _ ≤ 10*(seed.H i/seed.k) := by
        gcongr
        · norm_num
        · exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide:214 ≤ 225)).trans
            (seed.pow_le_k.trans (seed.k_le_div i))
  choose far grid_far lo' hi' using
    fun i => exists_grid_scale hs' (lt_of_lt_of_le (by positivity) lo) (lower i)
  refine ⟨⟨A,hs,hm,_,hub,far,rfl,grid_hub,lo,hi,grid_far,lo',fun i => ?_⟩⟩
  calc
    _ ≤ _ := hi' i
    _ = _ := by ring
private lemma rounded (c:ℝ) (hc:0 < c) (L:ℕ) :
    ∀ᶠ T:ℕ in atTop,
      ∃ q:ℕ,L ≤ q ∧ q ≤ T^2 ∧ c*q ≤ T ∧ (T:ℝ) ≤ 2*c*q := by
  have hu:Tendsto (fun T:ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hv:Tendsto (fun T:ℕ => (T:ℝ)/(2*c)) atTop atTop :=
    hu.atTop_div_const (by positivity)
  filter_upwards [hv.eventually (eventually_ge_atTop (L:ℝ)),
    hv.eventually (eventually_ge_atTop 1),
    hu.eventually (eventually_ge_atTop (1/c))] with T hL h1 hc'
  set x := (T:ℝ)/(2*c)
  have h:(⌈x⌉₊ : ℝ) ≤ (T:ℝ)/c := by
    calc
      _ ≤ x+1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ x+x := by gcongr
      _ = _ := by dsimp [x]; field_simp; ring
  refine ⟨⌈x⌉₊, ?_, ?_,by rwa [mul_comm, ← le_div_iff₀ hc], ?_⟩
  · exact_mod_cast hL.trans (Nat.le_ceil x)
  · have hh:(T:ℝ)/c ≤ T^2 := by
      rw [div_eq_mul_one_div,pow_two]
      exact mul_le_mul_of_nonneg_left hc' (by positivity)
    exact_mod_cast h.trans hh
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil x)
lemma eventually_fit (σ:Scale) {p:ℕ → Prop} (h : ∀ᶠ q in atTop,p q) :
    ∀ᶠ T in atTop, ∃ q,Fits σ T q ∧ p q := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and h)
  filter_upwards [rounded (σ.gamma*σ.n) (mul_pos σ.gamma_pos (Nat.cast_pos.mpr σ.n_pos))
    L] with T hT
  obtain ⟨q,hq,hle,hlo,hhi⟩ := hT
  rw [← mul_assoc 2 σ.gamma] at hhi
  exact ⟨q,⟨(hL q hq).1,hle,hlo,hhi⟩,(hL q hq).2⟩
end Assembly
end OAI.ABC
namespace OAI.ABC
open Real
variable {σ:Scale}
namespace Scale
lemma a_le (σ:Scale) : σ.a ≤ 1/4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (le_trans (by norm_num) σ.hS).trans
    (le_self_pow₀ σ.S_gt_one.le (by decide))
lemma inv_a (σ:Scale) : 1/σ.a = σ.S^7 := by
  simp [a]
end Scale
namespace Assembly.Plan
variable {seed:Seed σ} (r:Plan seed)
lemma start_le_hub:r.start ≤ r.hub := by
  rw [r.start_eq]
  exact (σ.mul_power_le (by norm_num) (by decide)).trans r.hub_lo
lemma start_pos:0 < r.start := by
  rw [r.start_eq]
  exact mul_pos (by norm_num) (pow_pos σ.S_pos _)
lemma hub_pos:0 < r.hub := r.start_pos.trans_le r.start_le_hub
lemma hub_le_far (i) : r.hub ≤ r.far i := by
  obtain ⟨t,h⟩ := r.far_grid i
  rw [h]
  apply le_mul_of_one_le_left r.hub_pos.le
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
lemma far_pos (i) : 0 < r.far i := r.hub_pos.trans_le (r.hub_le_far i)
lemma threshold:(σ.S^7)^8 ≤ r.start := by
  rw [r.start_eq, ← pow_mul]
  exact (pow_le_pow_right₀ σ.S_gt_one.le (by decide:7*8 ≤ 196)).trans
    (le_mul_of_one_le_left (pow_nonneg σ.S_pos.le _) (by norm_num))
lemma threshold':(seed.s:ℝ)^4 ≤ r.start := by
  apply le_trans _ r.threshold
  rw [← pow_mul]
  exact (pow_le_pow_left₀ (by positivity) seed.s_hi 4).trans
    (pow_le_pow_right₀ σ.S_gt_one.le (by decide))
lemma budget_start:4*(seed.s:ℝ)^3*r.start ≤ σ.B := by
  have h := σ.S_pos
  rw [r.start_eq]
  calc
    _ ≤ 4*σ.S^3*(100*σ.S^196) := by gcongr; exact seed.s_hi
    _ = 400*σ.S^199 := by ring
    _ ≤ σ.S^200 := σ.mul_power_le (by norm_num) (by decide)
lemma budget_hub:4*(seed.s:ℝ)^3*r.hub ≤ σ.cmask*σ.B := by
  have h := σ.S_pos
  have h' := r.hub_pos
  calc
    _ ≤ 4*σ.S^3*(2*σ.S^214) := by
      gcongr
      · exact seed.s_hi
      · exact r.hub_hi
    _ = 8*σ.S^217 := by ring
    _ ≤ σ.S^220 := σ.mul_power_le (by norm_num) (by decide)
    _ = σ.S^20*σ.S^200 := by ring
lemma y_small (i j) : |(r.y i j:ℝ)| ≤ exp (r.far i/2) := by
  have cardinal:(Fintype.card seed.Axis:ℝ) ≤ exp (seed.H i/seed.k) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr Fintype.card_pos),le_div_iff₀ seed.k_pos,mul_comm]
    exact seed.H_ge_log i
  unfold y
  push_cast
  calc
    _ ≤ ∑ x, |(r.A j x:ℝ)*seed.z i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x:seed.Axis,exp (2*seed.H i/seed.k) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, ← Int.cast_abs,r.signs,Int.cast_one,one_mul]
      exact seed.small i x
    _ = (Fintype.card seed.Axis:ℝ)*exp (2*seed.H i/seed.k) := by simp
    _ ≤ exp (seed.H i/seed.k)*exp (2*seed.H i/seed.k) :=
      mul_le_mul_of_nonneg_right cardinal (exp_pos _).le
    _ ≤ exp (r.far i/2) := by
      rw [← exp_add,exp_le_exp,mul_div_assoc]
      linarith [r.far_lo i,r.far_pos i]
lemma leak_start :
    exp (-r.start/(64*seed.s)) ≤ exp (-σ.lam*σ.B - (seed.s:ℝ)^3) := by
  have hs:0 < (seed.s:ℝ) := Nat.cast_pos.mpr seed.s_pos
  rw [exp_le_exp,le_sub_iff_add_le,r.start_eq,neg_div,neg_mul]
  have hS := σ.S_pos
  have h:σ.lam*σ.B = σ.S^195 := by unfold Scale.lam Scale.B; field_simp
  rw [h]
  refine le_trans ?_ (FermatCatalanBlocks.Column.allowance σ.hS).1
  rw [neg_mul,neg_div]
  gcongr <;> exact seed.s_hi
lemma leak_after (i) :
    exp (-r.hub/(64*seed.s))+exp (-r.far i/(16*seed.s)) +
      exp (-r.hub/(64*seed.s)) ≤ exp (-σ.kappa*σ.B - (seed.s:ℝ)^3) := by
  have hs:0 < (seed.s:ℝ) := Nat.cast_pos.mpr seed.s_pos
  have hhub := r.hub_pos
  have hfar := r.far_pos i
  calc
    _ ≤ 3*exp (-r.hub/(64*seed.s)) := by
      have h:exp (-r.far i/(16*seed.s)) ≤ exp (-r.hub/(64*seed.s)) := by
        rw [neg_div,neg_div,exp_le_exp,neg_le_neg_iff]
        gcongr
        · exact r.hub_le_far i
        · norm_num
      linarith
    _ ≤ exp 2*exp (-r.hub/(64*seed.s)) := by
      gcongr
      exact le_trans (by norm_num) (add_one_le_exp 2)
    _ ≤ exp (-σ.kappa*σ.B - (seed.s:ℝ)^3) := by
      rw [← exp_add,exp_le_exp,le_sub_iff_add_le,neg_div,neg_mul,← sub_eq_add_neg]
      have h:σ.kappa*σ.B = σ.S^211 := by unfold Scale.kappa Scale.B; rw [← pow_add]
      rw [h]
      refine le_trans ?_ (FermatCatalanBlocks.Column.allowance σ.hS).2
      gcongr <;> first | exact seed.s_hi | exact r.hub_lo
private lemma travel_price :
    60*exp r.hub/seed.k ≤ σ.zeta*σ.gamma/4 := by
  have hS := σ.S_pos
  have h:(240*σ.S^4)*exp r.hub ≤ seed.k := by
    calc
      _ ≤ exp (σ.S^214)*exp (2*σ.S^214) := by
        gcongr
        · calc
            _ ≤ σ.S^214 := σ.mul_power_le (by norm_num) (by decide)
            _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
        · exact r.hub_hi
      _ = exp (3*σ.S^214) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (σ.S^225) := exp_le_exp.mpr (σ.mul_power_le (by norm_num) (by decide))
      _ ≤ _ := seed.k_lo
  rw [div_le_iff₀ seed.k_pos]
  calc
    _ = σ.zeta*σ.gamma/4*((240*σ.S^4)*exp r.hub) := by
      unfold Scale.zeta Scale.gamma
      field_simp; ring
    _ ≤ _ := by
      have := σ.zeta_pos
      have := σ.gamma_pos
      gcongr
lemma height {T q:ℕ} (f:Fits σ T q) (i) :
    let a := (q:ℝ)*r.hub*exp r.start
    let b := (q:ℝ)*r.far i*exp r.hub
    (b+0+b)+a ≤ σ.zeta*(T*seed.H i)/(4*σ.n) := by
  intro a b
  have hq:0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have hH := seed.H_pos i
  have hn:0 < (σ.n:ℝ) := Nat.cast_pos.mpr σ.n_pos
  calc
    _ ≤ 3*b := by
      have h:a ≤ b := by
        have := r.far_pos i
        unfold a b
        gcongr
        · exact r.hub_le_far i
        · exact r.start_le_hub
      linarith
    _ ≤ 3*(q*(20*(seed.H i/seed.k))*exp r.hub) := by
      unfold b
      gcongr
      exact r.far_hi i
    _ = 60*exp r.hub/seed.k*(q*seed.H i) := by ring
    _ ≤ σ.zeta*σ.gamma/4*(q*seed.H i) :=
      mul_le_mul_of_nonneg_right r.travel_price (by positivity)
    _ = σ.zeta*((σ.gamma*σ.n*q)*seed.H i)/(4*σ.n) := by field_simp
    _ ≤ _ := by
      have := σ.zeta_pos
      gcongr
      exact f.lo
end Assembly.Plan
end OAI.ABC
namespace OAI.ABC.Assembly
open Decoder Transport Real
variable {σ:Scale} {seed:Seed σ}
structure Network (r:Plan seed) (q:ℕ) (P:PacketSys (G seed.s ℤ)) where
  D:Type
  [fin:Fintype D]
  [dec:DecidableEq D]
  [nonempty:Nonempty D]
  minus:D → Box seed.s r.start
  plus:D → Box seed.s r.hub
  minus_even:EvenFibers minus
  plus_even:EvenFibers plus
  via:Matrix D D ℤ
  leg:Fin σ.N → Fin σ.n → Matrix D D ℤ
  via_good:Good P (fun x => (minus x).val) (fun x => (plus x).val) via
    (q*r.hub*exp r.start) (exp (-σ.lam*σ.B - (seed.s:ℝ)^3))
  leg_good : ∀ i j,
    let c := q*r.far i*exp r.hub
    Good P (fun x => (plus x).val) (fun x => (plus x).val*central seed.s (r.y i j))
      (leg i j) (c+0+c) (exp (-σ.kappa*σ.B - (seed.s:ℝ)^3))
instance inst_Network_fin:type_of% @Network.fin := @Network.fin
instance inst_Network_dec:type_of% @Network.dec := @Network.dec
instance inst_Network_nonempty:type_of% @Network.nonempty := @Network.nonempty
open Filter
def NetworksExist:Prop :=
  ∀ {σ:Scale} {seed:Seed σ} (r:Plan seed),
    ∃ e:ℕ, ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ n:Network r q P,Fintype.card n.D ≤ q^e
end OAI.ABC.Assembly
namespace OAI.ABC.Assembly
open Decoder Transport Real Filter
variable {σ:Scale} {seed:Seed σ}
private abbrev Between (P:PacketSys (G seed.s ℤ)) (q:ℕ) (L L':ℝ) (D:ℕ) : Prop :=
  Shuttle P (fun g:Box seed.s L => g.val) (fun g:Box seed.s L' => g.val)
    (q*L'*exp L) (exp (-L/(64*seed.s))) D
private lemma simultaneous (expansion:Expansion.Spec)
    {ι:Type} [Fintype ι] (L L':ι → ℝ) (lo : ∀ i,(σ.S^7)^8 ≤ L i)
    (grid : ∀ i, ∃ t:ℕ,L' i = (1+1/(8*seed.s))^t*L i) :
    ∃ e:ℕ, ∀ᶠ q:ℕ in atTop, ∀ P:PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ D ≤ q^e, ∀ i,Between P q (L i) (L' i) D := by
  have hs:(seed.s:ℝ) ≤ σ.S^7 :=
    seed.s_hi.trans (le_self_pow₀ σ.S_gt_one.le (by decide))
  choose t ht using grid
  choose e he using fun i => expansion seed.s_lo σ.a_pos σ.a_le
    hs σ.inv_a.le (lo i) (t i) (ht i)
  refine ⟨∑ i,e i, ?_⟩
  filter_upwards [eventually_all.mpr he] with q hq P hp
  choose d le sh using fun i => hq i P hp
  refine ⟨∏ i,d i, ?_, ?_⟩
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => le i
  · intro i
    exact (sh i).enlarge (Finset.prod_pos fun j _ => (sh j).pos)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
section
variable (box:BoxTheorems) (r:Plan seed) {P:PacketSys (G seed.s ℤ)} {q D:ℕ}
private lemma legShuttle (box:BoxTheorems) (r:Plan seed) {P:PacketSys (G seed.s ℤ)} {q D:ℕ} (i:Fin σ.N) (j:Fin σ.n)
    (outward:Between P q r.hub (r.far i) D) :
    let c := q*r.far i*exp r.hub
    Shuttle P (fun g:Box seed.s r.hub => g.val)
      (fun g:Box seed.s r.hub => g.val*central seed.s (r.y i j))
      (c+0+c) (exp (-σ.kappa*σ.B - (seed.s:ℝ)^3)) D := by
  have hs:1000 ≤ seed.s := le_trans (by decide) seed.s_lo
  have hf := (r.threshold'.trans r.start_le_hub).trans (r.hub_le_far i)
  have hm := box.match_central hs hf (r.y i j) (r.y_small i j)
  have there := (Shuttle.of_match P hm).enlarge outward.pos outward.right
  have back := outward.symm.leftTranslate (central seed.s (r.y i j))
  intro c
  simp_rw [← central_comm]
  exact ((outward.trans_same there).trans_same back).mono le_rfl (r.leak_after i)
private lemma realize (box:BoxTheorems) (r:Plan seed) {P:PacketSys (G seed.s ℤ)} {q D:ℕ} (first:Between P q r.start r.hub D)
    (far : ∀ i,Between P q r.hub (r.far i) D) :
    ∃ n:Network r q P,Fintype.card n.D = D := by
  have:NeZero D := ⟨first.pos.ne'⟩
  have hd:D ∣ Fintype.card (Fin D) := by simp
  obtain ⟨minus,hm⟩ := EvenFibers.exists_of_dvd (first.left.trans hd)
  obtain ⟨plus,hp⟩ := EvenFibers.exists_of_dvd (first.right.trans hd)
  obtain ⟨via,hv⟩ := ((first.mono le_rfl r.leak_start).ride hd hm hp).forward
  choose leg hl using fun i j =>
    ((legShuttle box r i j (far i)).ride hd hp hp).forward
  exact ⟨{
      D := Fin D
      minus := minus
      plus := plus
      minus_even := hm
      plus_even := hp
      via := via
      leg := leg
      via_good := hv
      leg_good := hl },Fintype.card_fin D⟩
end
lemma networksExist (box:BoxTheorems) (expansion:Expansion.Spec) :
    NetworksExist := by
  intro σ seed r
  let L (i:Option (Fin σ.N)) := i.elim r.start fun _ => r.hub
  let L' (i:Option (Fin σ.N)) := i.elim r.hub r.far
  obtain ⟨e,he⟩ := simultaneous (seed := seed) expansion L L'
    (by
      rintro (_ | i)
      · exact r.threshold
      · exact r.threshold.trans r.start_le_hub)
    (by
      rintro (_ | i)
      · exact r.hub_grid
      · exact r.far_grid i)
  refine ⟨e, ?_⟩
  filter_upwards [he] with q hq P hp
  obtain ⟨D,le,sh⟩ := hq P hp
  obtain ⟨n,hn⟩ := realize box r (sh none) (fun i => sh (some i))
  exact ⟨n,hn.le.trans le⟩
end OAI.ABC.Assembly
namespace OAI.ABC
open NumberField Filter
def Seed.Certified {σ:Scale} (seed:Seed σ) {K:Type} [Field K] [NumberField K]
    (T:ℕ) (d:ProbeData K σ) {p:ℕ} [Fact p.Prime]
    (red:𝓞 K →+* ZMod p) : Prop :=
  ∀ target:Fin σ.N,
    HasCert
      (fun i x => (seed.z i x:Witt.W p seed.s (ZMod p)))
      (fun i l => (d.probe i l).map red)
      d.first target
      (σ.Cstar*T*(p:ℝ)^(seed.s - 1))
      (σ.rho*T*(p:ℝ)^(seed.s - 1))
def Seed.GivesProbes {σ:Scale} (seed:Seed σ) (K:Type) [Field K] [NumberField K] :
    Prop :=
  ∃ growth:ℕ, ∃ᶠ T:ℕ in atTop,
    ∃ d:ProbeData K σ,
      (∀ i,d.h i = T*seed.H i) ∧
      Fintype.card d.Row ≤ T^growth ∧
      Fintype.card d.Col ≤ T^growth ∧
      ∃ᶠ p:ℕ in atTop,
        ∃ (_:Fact p.Prime) (red:𝓞 K →+* ZMod p),
          seed.Certified T d red
def EqualFinite:Prop :=
  ∀ (σ:Scale) (seed:Seed σ),(seed.s:ℝ) = σ.S → ¬ seed.GivesProbes ℚ
end OAI.ABC
namespace OAI.ABC.Rational
variable {Row Col:Type*}
def Saving (s:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d:Fin 3 → ℕ,(∀ i,0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c,(d i:ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c:ℝ)| ≤ Real.exp ((∑ i,Real.log (d i:ℝ)) - s))
def GoodProbe (saving height:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c:ℝ)| ≤ Real.exp (3*height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c',M 0 r c*M i r c' = 0)
end OAI.ABC.Rational
namespace OAI.ABC.Rational
open Filter OAI.ABC.Witt
def EqualInteger:Prop :=
  ∀ (σ:Scale) (seed:Seed σ),(seed.s:ℝ) = σ.S → ¬ ∃ growth:ℕ,
    ∃ᶠ T:ℕ in atTop,
      ∃ (Row Col:Type) (_:Fintype Row) (_:Fintype Col)
        (_:DecidableEq Col) (_:Nonempty Row) (_:Nonempty Col)
        (M:Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T^growth ∧
        Fintype.card Col ≤ T^growth ∧
        Real.log (Fintype.card Row) ≤ σ.n+Real.log (Fintype.card Col) ∧
        (∀ i,GoodProbe (σ.zeta*(T*seed.H i)) (T*seed.H i) (M i)) ∧
        ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x:W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar*(T*(p:ℝ)^(seed.s - 1)))
            (σ.rho*(T*(p:ℝ)^(seed.s - 1)))
end OAI.ABC.Rational
namespace OAI.ABC.Rational
open Real NumberField OAI.Transcendence.Arith
open OAI.Transcendence.Arith.Gauge
variable {K:Type} [Field K] [NumberField K]
private lemma choose_divisor {d:Fin 3 → ℕ}
    (hc:Pairwise fun i j => (d i).Coprime (d j)) (v:FinPlace K) :
    ∃ i, ∀ j ≠ i,v.abv (d j) = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ j ≠ i, ¬ v.resPrime.val ∣ d j := by
    by_cases h : ∃ i,v.resPrime.val ∣ d i
    · obtain ⟨i,hi⟩ := h
      refine ⟨i,fun j hji hj => ?_⟩
      exact Nat.not_coprime_of_dvd_of_dvd v.resPrime.property.one_lt hj hi (hc hji)
    · exact ⟨0,fun j _ hj => h ⟨j,hj⟩⟩
  refine ⟨i,fun j hji => ?_⟩
  have hn:(d j:𝓞 K) ∉ v.asIdeal := mt (v.natCast_mem _).mp (hi j hji)
  simpa only [map_natCast] using (v.abv_eq_one_iff _).mpr hn
private lemma inf_abv_int (v:InfinitePlace K) (n:ℤ) :
    (Place.inf v).abv n = |(n:ℝ)| :=
  (v.map_intCast n).trans (Int.norm_eq_abs n)
private lemma fin_abv_le_one (v:FinPlace K) (n:ℤ) : v.abv n ≤ 1 := by
  simpa only [map_intCast] using v.abv_le_one (n:𝓞 K)
section
variable {Row Col:Type} {M:Fin 3 → Matrix Row Col ℤ} {s h:ℝ}
lemma Saving.place (hs:Saving s M) :
    ∃ f:Place K → ℝ,HasMean f (-s) ∧
      ∀ v, ∃ i, ∀ r c,v.abv (M i r c) ≤ exp (f v) := by
  obtain ⟨d, -,hc,hdiv,hbound⟩ := hs
  have hm:HasMean (fun v:Place K => ∑ i,log (v.abv (d i))) 0 := by
    simpa only [Finset.sum_const_zero] using
      hasMean_sum (s := Finset.univ)
        (f := fun i (v:Place K) => log (v.abv (d i)))
        (m := fun _ => 0) (fun i _ => hasMean_log _)
  refine ⟨fun v => (∑ i,log (v.abv (d i))) - arch v s, ?_, ?_⟩
  · simpa only [zero_sub] using hm.sub (hasMean_arch s)
  intro v
  cases v with
  | inf w =>
    refine ⟨0,fun r c => ?_⟩
    have he (i) : (Place.inf w).abv (d i) = d i := w.map_natCast _
    simpa only [he,arch_eq (v := Place.inf w) rfl,inf_abv_int] using hbound r c
  | fin w =>
    obtain ⟨i,hi⟩ := choose_divisor hc w
    refine ⟨i,fun r c => ?_⟩
    dsimp only
    rw [Place.abv_fin,arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w),sub_zero,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · obtain ⟨k,hk⟩ := hdiv i r c
      refine le_trans ?_ (le_exp_log _)
      rw [hk,Int.cast_mul,Int.cast_natCast,map_mul]
      exact mul_le_of_le_one_right (w.abv.nonneg _) (fin_abv_le_one w k)
    · intro j _ hji
      rw [hi j hji,log_one]
lemma place_upper {b:ℝ} {n:ℤ} (h : |(n:ℝ)| ≤ exp b) (v:Place K) :
    v.abv n ≤ exp (arch v b) := by
  cases v with
  | inf w =>
    rw [inf_abv_int,arch_eq (v := Place.inf w) rfl]
    exact h
  | fin w =>
    rw [arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w),exp_zero]
    exact fin_abv_le_one w _
private lemma GoodProbe.upper (hs:GoodProbe s h M) (v:Place K) (i r c) :
    v.abv (M i r c) ≤ exp (arch v (3*h)) :=
  place_upper (hs.1 i r c) v
end
private noncomputable def mkData (K:Type) [Field K] [NumberField K]
    {σ:Scale} (seed:Seed σ) {T:ℕ} (hT:0 < T)
    {Row Col:Type} [Fintype Row] [Fintype Col] [DecidableEq Col]
    [Nonempty Row] [Nonempty Col]
    (M:Fin σ.N → Fin 3 → Matrix Row Col ℤ)
    (aspect:log (Fintype.card Row) ≤ σ.n+log (Fintype.card Col))
    (hM : ∀ i,GoodProbe (σ.zeta*(T*seed.H i)) (T*seed.H i) (M i)) :
    ProbeData K σ where
  Row := Row
  Col := Col
  Alt := Fin 3
  rowDec := Classical.typeDecidableEq Row
  first := 0
  another := ⟨1,by decide⟩
  halt := le_trans (by norm_num) σ.hS
  h i := T*seed.H i
  h_pos i :=
    have hk:0 < seed.k := (exp_pos _).trans_le seed.k_lo
    mul_pos (Nat.cast_pos.mpr hT) ((pow_pos hk _).trans_le (seed.H_ge_sq i))
  h_sep i j hij := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (seed.H_sep i j hij) (Nat.cast_nonneg _)
  probe i l := (M i l).map Int.cast
  upper i l v r c := by simpa only [Matrix.map_apply,map_intCast] using (hM i).upper v l r c
  saving i := by
    obtain ⟨f,hf,h⟩ := (hM i).2.1.place (K := K)
    refine ⟨f,hf.light, ?_, ?_⟩
    · rw [hf.eq,neg_mul]
    · simpa only [Matrix.map_apply,map_intCast] using h
  disjoint i l hl r c h c' := by
    apply (mul_eq_zero.mp ?_).resolve_left h
    rw [Matrix.map_apply,Matrix.map_apply, ← Int.cast_mul,
      (hM i).2.2 l hl r c c',Int.cast_zero]
  aspect := aspect
end OAI.ABC.Rational
namespace OAI.ABC.Assembly
open Decoder Transport Cost Filter Real
open OAI.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker
namespace Network
variable {σ:Scale} {seed:Seed σ} {r:Plan seed} {q:ℕ}
    {P:PacketSys (G seed.s ℤ)} (net:Network r q P)
def R (i:Fin σ.N) (j:Fin σ.n) : Matrix net.D net.D ℤ :=
  net.leg i j*net.via
lemma det_ne (i j) : (net.R i j).det ≠ 0 := by
  rw [R,Matrix.det_mul]
  exact mul_ne_zero (net.leg_good i j).det_ne net.via_good.det_ne
lemma small {T:ℕ} (f:Fits σ T q) (i j y x) :
    |(net.R i j y x:ℝ)| ≤ exp (σ.zeta*(T*seed.H i)/(4*σ.n)) :=
  (((net.leg_good i j).row.mul net.via_good.row).mono (r.height f i)).entry_le y x
end Network
end OAI.ABC.Assembly
namespace OAI.ABC.Assembly
open Filter Real NumberField Decoder Transport
variable {σ:Scale} {K:Type} [Field K] [NumberField K]
section Height
open Asymptotics
private lemma eventual_bound (h₀:ℝ) (u v:ℕ) :
    ∀ᶠ T:ℕ in atTop,
      |h₀| * (1+u*log T+u*log T+v*log T) ≤ T := by
  have a := isLittleO_log_id_atTop.const_mul_left (u:ℝ)
  have b := isLittleO_log_id_atTop.const_mul_left (v:ℝ)
  have c := isLittleO_const_id_atTop (1:ℝ)
  have h := ((((c.add a).add a).add b).const_mul_left |h₀|).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with T hT
  exact le_trans (le_abs_self _) (by simpa using hT)
private lemma log_bound {m T e:ℕ} (hm:0 < m) (h:m ≤ T^e) :
    log m ≤ e*log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)
lemma tall (h₀:ℝ) (u v:ℕ) :
    ∀ᶠ T:ℕ in atTop, ∀ d:Cost.Data K σ,
      Fintype.card d.Row ≤ T^u → Fintype.card d.Col ≤ T^u →
      Fintype.card d.D ≤ T^v → (∀ i,T ≤ d.h i) →
      d.Tall h₀ := by
  filter_upwards [eventual_bound h₀ u v] with T hT
  intro d hr hc hD hh i
  apply le_trans _ (hT.trans (hh i))
  have hr₀:0 ≤ log (Fintype.card d.Row) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hc₀:0 ≤ log (Fintype.card d.Col) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hD₀:0 ≤ log (Fintype.card d.D) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  gcongr
  · exact le_abs_self _
  · exact log_bound Fintype.card_pos hr
  · exact log_bound Fintype.card_pos hc
  · exact log_bound Fintype.card_pos hD
end Height
variable {seed:Seed σ} {r:Plan seed} {T q:ℕ} {P:PacketSys (G seed.s ℤ)}
section
open Classical in
def data (box:BoxTheorems) (net:Network r q P)
    (f:Fits σ T q) (d:ProbeData K σ) (hd : ∀ i,d.h i = T*seed.H i) :
    Cost.Data K σ where
  toLooseProbeData := d.toLooseProbeData
  D := net.D
  Minus := Box seed.s r.start
  Plus := Box seed.s r.hub
  minus := net.minus
  plus := net.plus
  even_minus := net.minus_even
  even_plus := net.plus_even
  size_minus := (box.log_card (by have := seed.s_lo; omega) r.threshold').trans r.budget_start
  size_plus := (box.log_card (by have := seed.s_lo; omega)
    (r.threshold'.trans r.start_le_hub)).trans r.budget_hub
  R := net.R
  det_ne := net.det_ne
  small i j y x := by
    rw [hd]
    exact net.small f i j y x
end
end OAI.ABC.Assembly
namespace FermatCatalanBlocks.Column
open OAI.ABC OAI.ABC.Decoder OAI.ABC.Assembly
open Filter Real Joint
open scoped Classical
section
variable {s p q:ℕ} [Fact p.Prime]
abbrev ambient (p s q:ℕ) := 4*s^2*q*p^(s-1)
structure Cut (p s q:ℕ) [Fact p.Prime] where
  a:ℝ
  lo:coreRadius s (ambient p s q) ≤ a
  hi:a ≤ 2*coreRadius s (ambient p s q)
  growth:Grows p s (ambient p s q) a
lemma Cut.pos (c:Cut p s q) : 0 ≤ c.a :=
  le_trans (by unfold coreRadius; positivity) c.lo
def cuts (s q:ℕ) (hs:10^10 ≤ (s:ℝ)) (hq:0 < q)
    (p:ℕ) [hp:Fact p.Prime] : Cut p s q := by
  have pos:0 < s := by exact_mod_cast (show 0 < (s:ℝ) by linarith)
  have pp := hp.out.pos
  exact Classical.choice (show Nonempty (Cut p s q) from by
    obtain ⟨a,lo,hi,h⟩ := grow p s (ambient p s q) hs (by unfold ambient; positivity)
    exact ⟨⟨a,lo,hi,h⟩⟩)
section
variable [NeZero s]
def packets (c : ∀ (p:ℕ) [Fact p.Prime],Cut p s q) : PacketSys (G s ℤ) :=
  fun p _ => wide p (ambient p s q) word (c p).a (c p).pos
lemma packets_strong (c : ∀ (p:ℕ) [Fact p.Prime],Cut p s q)
    (hs:10^10 ≤ (s:ℝ)) (hq:0 < q) :
    (packets c).Strong (1/(s:ℝ)^7) q := by
  intro p hp
  apply wide_strong word _ hq rfl _ _ (c p).growth (window_dim p s _ hs (c p).lo) (room_pop p s q)
  intro g i x
  unfold point
  rw [act_word_simple,index]
abbrev Narrow (p s q:ℕ) := SmallCore p s (ambient p s q)
def narrow (c:Cut p s q) (g:G s ℤ) :
    Matrix (Room p s (ambient p s q)) (Narrow p s q) (ZMod p) :=
  (frame p (ambient p s q) c.a (word g)).submatrix id (embed c.lo)
def projection (p s q:ℕ) [Fact p.Prime] :
    Matrix (Narrow p s q) (Room p s (ambient p s q)) (ZMod p) :=
  Matrix.of fun b v => if b.val = v then 1 else 0
end
lemma narrow_left (c:Cut p s q) (g:G s ℤ) :
    projection p s q*narrow c g = 1 := by
  have hp:projection p s q = select (p := p) ((embed (p := p) c.lo).trans (inc p s _ c.a)) := by
    ext b v
    simp [projection,select,inc,embed,Matrix.one_apply]
    rfl
  rw [hp]
  exact project_frame _ _
section
variable [NeZero s]
lemma narrow_mem (c:Cut p s q) (g:G s ℤ) (x:ℤ)
    (h:Word s) (hc:IsCentral x h) (b:Narrow p s q) :
    (narrow c (g*Decoder.central s x)).col b ∈
      space p (ambient p s q) c.a (word g ++ h) := by
  have same:point p (word g ++ h) = point p (word (g*Decoder.central s x)) := by
    rw [point,point,append,hc,act_word_central]
  have eq:space p (ambient p s q) c.a (word g ++ h) =
      space p (ambient p s q) c.a (word (g*Decoder.central s x)) := by
    simp only [space,cell,same]
  rw [eq]
  exact included _ (embed c.lo b) le_rfl
open OAI.ABC.Transport
variable {σ:Scale} {seed:Seed σ} {r:Plan seed}
  {c : ∀ (p:ℕ) [Fact p.Prime],Cut p seed.s q}
  (net:Network r q (packets c))
lemma narrow_split (hs:10^10 ≤ (seed.s:ℝ)) :
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      Cost.HasSplit σ.lam σ.kappa σ.B (fun i j => discrepancy
        (fun x => narrow (c p) (net.minus x).val)
        (fun x => narrow (c p) ((net.plus x).val*Decoder.central seed.s (r.y i j)))
        (red p (net.R i j))) := by
  filter_upwards [net.via_good.eventually_leaks,eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro hp
  let u := -σ.lam*σ.B - (seed.s:ℝ)^3
  let v := -σ.kappa*σ.B - (seed.s:ℝ)^3
  let f := frame (s := seed.s) p (ambient p seed.s q) (c p).a
  let A (t:net.D) := f (word (net.minus t).val)
  let B (t:net.D) := f (word (net.plus t).val)
  let C (i:Fin σ.N) (j:Fin σ.n) (t:net.D) :=
    f (word ((net.plus t).val*Decoder.central seed.s (r.y i j)))
  have split := Hermite.split_core (a := u) (b := v) hs (c p).lo
    (fun _:Fin σ.n => A) (fun _ => B) C (fun _ => net.via) net.leg
    (fun _ => by rw [Fintype.card_prod,Nat.cast_mul (Fintype.card net.D),← mul_assoc]; exact @hv hp)
    (fun i j => by rw [Fintype.card_prod,Nat.cast_mul (Fintype.card net.D),← mul_assoc]; exact @hl i j hp)
  unfold u v at split
  rw [sub_add_cancel,sub_add_cancel] at split
  exact split
open NumberField
lemma decode_wide {T:ℕ} (eq:(seed.s:ℝ) = σ.S) (fits:Assembly.Fits σ T q)
    (d:ProbeData ℚ σ) (hd : ∀ i,d.h i = T*seed.H i)
    (certs : ∃ᶠ p:ℕ in atTop, ∃ (_:Fact p.Prime) (red:𝓞 ℚ →+* ZMod p),
      seed.Certified T d red) :
    (Assembly.data boxTheorems net fits d hd).Decodable := by
  have hs:10^10 ≤ (seed.s:ℝ) := eq.symm ▸ σ.hS
  obtain ⟨e,sz⟩ := room_size seed.s q
  have pol := Polar.polar r.moments seed.s_pos fits.two_le_q
  refine ⟨e,(certs.and_eventually (sz.and (pol.and (narrow_split net hs)))).mono ?_⟩
  rintro p ⟨⟨inst,red,cert⟩,size,polar,split⟩
  have pm:Nonempty (MapAt r.A p seed.s q) := by
    simpa only [MapAt,Fintype.card_fin] using! @polar inst
  obtain ⟨P⟩ := pm
  let l := ambient p seed.s q
  have ne:Nonempty (Room p seed.s l) := ⟨⟨0,by simp⟩⟩
  have nr:0 ≤ coreRadius seed.s l := by unfold coreRadius; positivity
  have me:Nonempty (Narrow p seed.s q) := ⟨⟨⟨0,by simp; positivity⟩,by simpa using nr⟩⟩
  let plus := fun i j (m:Box seed.s r.hub) =>
    narrow (c p) (m.val*Decoder.central seed.s (r.y i j))
  have lo:1/(seed.s:ℝ)^3*σ.n*q ≤ (T:ℝ) := by rw [eq]; exact fits.lo
  have hi:(T:ℝ) ≤ 2*(1/(seed.s:ℝ)^3)*σ.n*q := by rw [eq]; exact fits.hi
  choose h hc using fun i j => center_word (s := seed.s) (r.y i j)
  have dec:Decoder.HasDecode σ.beta (fun i u => (d.probe i u).map red) d.first
      (projection p seed.s q) plus := by
    rw [Scale.beta,← eq]
    refine axis_decode r.A seed.z P _ _ ?_ hs lo hi rfl (c p).pos (c p).hi _
      (fun _ _ => rfl) plus (fun m => word m.val) h hc ?_
    · intro target
      simpa only [Scale.Cstar,Scale.rho,← eq,mul_assoc] using cert target
    · intro i j e b
      exact narrow_mem (c p) e.val (r.y i j) (h i j) (hc i j) b
  let witness:(Assembly.data boxTheorems net fits d hd).Residue p := {
    red := red
    V := Room p seed.s l
    B := Narrow p seed.s q
    inhV := ne
    inhB := me
    aspect := by rw [← eq]; exact core_aspect p seed.s l hs
    «π» := projection p seed.s q
    Fminus := fun m => narrow (c p) m.val
    Fplus := plus
    proj_minus := fun _ => narrow_left _ _
    proj_plus := fun _ _ _ => narrow_left _ _
    split := @split inst
    decode := dec }
  exact ⟨inst,witness,@size inst⟩
end
end
end FermatCatalanBlocks.Column
end

open OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1
open OAI.ABC OAI.ABC.Witt Filter

open MvPolynomial in
private lemma unwrapJet {I X R C' : Type} [Fintype R] [DecidableEq C'] {p s : ℕ} [Fact p.Prime]
    (z : I → X → ℤ) (M : I → Fin 3 → Matrix R C' (ZMod p)) (D r : ℝ) (t:I) :
    t ∈ (jetSet (s:=s) z M D r).choose ↔
    HasCert (fun i x => (z i x : W p s (ZMod p))) M 0 t D r := by
  rw [(jetSet (s:=s) z M D r).choose_spec]
  have hx (u:ℤ) (x:X) (j:Fin s) :
      ((W.map (MvPolynomial.C (σ:=X × Fin s)) (u:W p s (ZMod p)) + wx x).slot j) =
      ((u:TruncatedWittVector p s (WP X s (ZMod p))) +
        TruncatedWittVector.mk p (fun l => MvPolynomial.X (x,l))).coeff j := by
    change (W.mathRingEquiv (W.map (MvPolynomial.C (σ:=X × Fin s))
      (u:W p s (ZMod p)) + wx x)).coeff j = _
    rw [map_add,map_intCast,map_intCast]
    rfl
  unfold HasCert Jet Witt.shift waeval
  simp only [hx]
  rfl

open FermatCatalanBlocks.Column OAI.ABC.Assembly OAI.ABC.Transport NumberField

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1.H2 := by
  rintro ⟨S,n,hS,hn,s,X,fX,dX,nX,Q,k,z,H,eq,lo,two,bin,bd,mult,big,sq,log,sep,small,u,probes⟩
  let σ : Scale := ⟨S,hS,n,hn⟩
  let seed : Seed σ := ⟨s,lo,eq.le,X,Q,two,bin,bd,mult,k,big,z,H,sq,log,sep,small⟩
  have : NeZero seed.s := ⟨seed.s_pos.ne'⟩
  have eq' : (seed.s:ℝ) = σ.S := eq
  obtain ⟨r⟩ := plan_exists Polar.signs seed
  obtain ⟨v,nets⟩ := networksExist boxTheorems Expansion.proved r
  refine ⟨S,n,hS,hn,fun x => ((attainable S n).choose_spec _).mpr ?_⟩
  have high := Assembly.tall (K := ℚ) (σ := σ) x u (2*v)
  obtain ⟨T,⟨R,C,fR,fC,dC,nR,nC,M,hr,hc,ha,hM,hp⟩,hTpos,⟨q,f,make⟩,large⟩ :=
    (probes.and_eventually ((eventually_gt_atTop 0).and ((eventually_fit σ nets).and high))).exists
  let d := Rational.mkData ℚ seed hTpos M ha (fun i => ((probeSet _ _).choose_spec _).mp (hM i))
  have hd : ∀ i,d.h i = T*seed.H i := fun _ => rfl
  have hs:10^10 ≤ (seed.s:ℝ) := eq'.symm ▸ σ.hS
  have hq:0 < q := lt_of_lt_of_le (by decide) f.two_le_q
  let c := cuts seed.s q hs hq
  have strong:(packets c).Strong σ.a q := by
    rw [Scale.a,← eq']
    exact packets_strong c hs hq
  obtain ⟨net,size⟩ := make (packets c) strong
  let Z := Assembly.data boxTheorems net f d hd
  have dec:Z.Decodable := by
    apply decode_wide net eq' f d hd
    refine hp.mono ?_
    rintro p ⟨inst,hcert⟩
    let red:𝓞 ℚ →+* ZMod p :=
      (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
    refine ⟨inst,red,fun target => ?_⟩
    have hprobe:(fun i l => (d.probe i l).map red) =
        fun i l => (M i l).map Int.cast := by
      funext i l r c
      exact map_intCast red _
    rw [hprobe,mul_assoc σ.Cstar,mul_assoc σ.rho]
    exact (unwrapJet (s:=s) (p:=p) z (fun i l => (M i l).map Int.cast)
      (S^2*(T*(p:ℝ)^(s-1))) (1/S^3*(T*(p:ℝ)^(s-1))) target).mp (hcert target)
  have htall:Z.Tall x := by
    refine large Z hr hc ?_ ?_
    · rw [pow_mul]
      exact size.trans (Nat.pow_le_pow_left f.q_le v)
    · intro i
      change (T:ℝ) ≤ d.h i
      rw [hd]
      exact le_mul_of_one_le_right (by positivity) (seed.one_le_H i)
  obtain ⟨e,hp'⟩ := dec
  refine ⟨R,C,Z.D,Z.Minus,Z.Plus,fR,fC,Z.finD,Z.finMinus,Z.finPlus,dC,Z.decD,nR,nC,
    Z.inhD,Z.inhMinus,Z.inhPlus,d.h,M,Z.minus,Z.plus,Z.R,d.h_pos,d.h_sep,ha,hM,
    Z.even_minus,Z.even_plus,Z.size_minus,Z.size_plus,Z.det_ne,Z.small,htall,e,hp'.mono ?_⟩
  rintro p ⟨inst,w,hsize⟩
  refine ((residueSet S Z.minus Z.plus Z.R M e).choose_spec p).mpr ⟨inst,w.V,w.B,w.finV,w.finB,
    w.decV,w.decB,w.inhV,w.inhB,w.π,w.Fminus,w.Fplus,hsize,w.aspect,w.proj_minus,
    w.proj_plus,w.split,?_⟩
  have hprobe:(fun i l => (Z.probe i l).map w.red) =
      fun i l => (M i l).map Int.cast := by
    funext i l r c
    exact map_intCast w.red _
  have hw := w.decode
  rw [hprobe] at hw
  exact hw
