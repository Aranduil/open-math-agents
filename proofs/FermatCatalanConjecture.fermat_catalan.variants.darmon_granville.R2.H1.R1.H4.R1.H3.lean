import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1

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
lemma ext {L M:Layout S X} (h : ∀ s x y,L.rel s x y ↔ M.rel s x y) : L = M := by
  have:L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl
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
@[simp]
lemma rel_atom (s t:S) (x y:X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
def subsingle (S X:Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩,id,fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x,fun _ => ⟨⟩⟩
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
def pi {A:I → Type} (L : ∀ i,Layout S (A i)) : Layout S (∀ i,A i) where
  rel s a b := ∀ i,(L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x,fun s i => hx i s⟩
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
abbrev pow (L:Layout S X) (n:ℕ) : Layout S (Fin n → X) := pi (fun _ => L)
abbrev wire (s t:S) (X:Type) := (atom s X).prod (atom t X)
abbrev shared (f:I → S) (X:Type) := pi (fun i => atom (f i) X)
variable (L:Layout S X) (M:Layout S Y)
@[simp]
lemma rel_prod (s:S) (a b:X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl
@[simp]
lemma rel_pi {A:I → Type} (Ls : ∀ i,Layout S (A i)) (s:S) (a b : ∀ i,A i) :
    (pi Ls).rel s a b ↔ ∀ i,(Ls i).rel s (a i) (b i) := Iff.rfl
@[simp]
lemma rel_map (f:S → S') (t:S') (x y:X) :
    (L.map f).rel t x y ↔ ∀ s,f s = t → L.rel s x y := Iff.rfl
def supp:Set S := {s | ∃ x y, ¬ L.rel s x y}
lemma rel_of_notMem {s:S} (h:s ∉ L.supp) (x y:X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩
def At (s:S) (f:X → K) : Prop :=
  ∀ x y,L.rel s x y → f x = f y
def Local (f:X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄,L.rel s x y → M.rel s (f x) (f y)
def Pure [CommMonoid K] (T:X → K) : Prop :=
  ∃ (s:Finset S) (c:K) (f:S → X → K),
    (∀ i,L.At i (f i)) ∧ ∀ x,T x = c * ∏ i ∈ s,f i x
def Res (L:Layout S X) [CommSemiring K] (T:X → K)
    (M:Layout S Y) (U:Y → K) : Prop :=
  ∃ f:X × Y → K,(L.prod M).Pure f ∧ ∀ y,U y = ∑ᶠ x,T x*f (x,y)
lemma res_iff [Fintype X] [CommSemiring K] (T:X → K) (U:Y → K) :
    L.Res T M U ↔ ∃ f:X × Y → K,(L.prod M).Pure f ∧ ∀ y,U y = ∑ x,T x*f (x,y) := by
  simp only [Res,finsum_eq_sum_of_fintype]
end Layout
def tmul [Mul K] (T:X → K) (U:Y → K) : X × Y → K :=
  fun p => T p.1*U p.2
def tpi [Fintype I] {A:I → Type} [CommMonoid K]
    (T : ∀ i,A i → K) : (∀ i,A i) → K :=
  fun x => ∏ i,T i (x i)
abbrev tpow [CommMonoid K] (T:X → K) (n:ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)
@[simp] lemma tmul_apply [Mul K] (T:X → K) (U:Y → K) (p:X × Y) :
    tmul T U p = T p.1*U p.2 := rfl
@[simp] lemma tpi_apply [Fintype I] {A:I → Type} [CommMonoid K]
    (T : ∀ i,A i → K) (x : ∀ i,A i) :
    tpi T x = ∏ i,T i (x i) := rfl
lemma tpow_apply [CommMonoid K] (T:X → K) (n:ℕ) (x:Fin n → X) :
    tpow T n x = ∏ i,T (x i) := rfl
open Classical
def wire (X K:Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0
def shared (I X K:Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j,p i = p j then 1 else 0
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor
abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {S X:Type}
def bits (X:Type) : ℝ := Real.logb 2 (Nat.card X)
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor.Layout
variable {S S' S'' X Y Z I K:Type}
variable {A:I → Type}
variable (L:Layout S X) (M:Layout S Y) (N:Layout S Z) (D : ∀ i,Layout S (A i))
lemma supp_prod:(L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1:L.rel s x.1 y.1
  · exact Or.inr ⟨x.2,y.2,fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1,y.1,h1⟩
lemma supp_pi:(pi D).supp ⊆ ⋃ i,(D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i,x i,y i,hi⟩
lemma supp_pow (n:ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)
@[simp]
lemma supp_map (f:S → S') : (L.map f).supp = f '' L.supp := by
  ext t
  constructor
  · rintro ⟨x,y,h⟩
    rw [rel_map] at h
    obtain ⟨s,hs⟩ := not_forall.mp h
    obtain ⟨he,hn⟩ := Classical.not_imp.mp hs
    exact ⟨s,⟨x,y,hn⟩,he⟩
  · rintro ⟨s,⟨x,y,h⟩,rfl⟩
    exact ⟨x,y,fun h' => h (h' s rfl)⟩
lemma injOn_rel:Set.InjOn L.rel L.supp := by
  classical
  rintro s ⟨x,y,h⟩ t - e
  by_contra hne
  obtain ⟨z,hz⟩ := L.glue x fun i => if i = s then x else y
  have hs:L.rel s z x := by simpa using hz s
  have ht:L.rel s z y := by rw [e]; simpa [Ne.symm hne] using hz t
  exact h (L.trans (L.symm hs) ht)
lemma finite_supp [Finite X] : L.supp.Finite :=
  Set.finite_univ.of_injOn (fun _ _ => Set.mem_univ _) L.injOn_rel
@[simp] lemma map_id:L.map id = L := by
  refine Layout.ext fun s x y => ?_
  simp
lemma map_comp (f:S → S') (g:S' → S'') : L.map (g ∘ f) = (L.map f).map g := by
  refine Layout.ext fun s x y => ?_
  constructor
  · intro h t ht u hu
    exact h u ((congrArg g hu).trans ht)
  · intro h u hu
    exact h (f u) hu u rfl
@[simp]
lemma map_atom (s:S) (X:Type) (f:S → S') :
    (atom s X).map f = atom (f s) X := by
  refine Layout.ext fun t x y => ?_
  constructor
  · exact fun h e => h s e.symm rfl
  · intro h u e e'
    exact h (e.symm.trans (congrArg f e'))
@[simp]
lemma map_prod (f:S → S') :
    (L.prod M).map f = (L.map f).prod (M.map f) := by
  refine Layout.ext fun s x y => ?_
  exact ⟨fun h => ⟨fun t e => (h t e).1,fun t e => (h t e).2⟩,
    fun h t e => ⟨h.1 t e,h.2 t e⟩⟩
@[simp]
lemma map_pi (f:S → S') :
    (pi D).map f = pi (fun i => (D i).map f) := by
  refine Layout.ext fun s x y => ?_
  exact ⟨fun h i t e => h t e i,fun h t e i => h i t e⟩
lemma map_congr {f g:S → S'} (h:Set.EqOn f g L.supp) : L.map f = L.map g := by
  refine Layout.ext fun s x y => ?_
  constructor
  · intro a t e
    by_cases ht:t ∈ L.supp
    · exact a t ((h ht).trans e)
    · exact L.rel_of_notMem ht x y
  · intro a t e
    by_cases ht:t ∈ L.supp
    · exact a t ((h ht).symm.trans e)
    · exact L.rel_of_notMem ht x y
lemma local_id:L.Local L id := fun _ _ _ => id
lemma local_const (y:Y) : L.Local M (fun _ => y) := fun s _ _ _ => M.refl s y
lemma local_fst:(L.prod M).Local L Prod.fst := fun _ _ _ h => h.1
lemma local_snd:(L.prod M).Local M Prod.snd := fun _ _ _ h => h.2
lemma local_atom_iff (s:S) (f:X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e
lemma at_atom (s:S) (f:X → Y) : (atom s X).At s f :=
  fun _ _ e => congrArg f (e rfl)
section
variable {L M N D}
lemma At.local_atom {s:S} {f:X → Y} (h:L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h
lemma Local.comp {g:Y → Z} {f:X → Y} (hg:M.Local N g) (hf:L.Local M f) :
    L.Local N (fun x => g (f x)) :=
  fun s _ _ e => hg s (hf s e)
lemma At.pull {s:S} {g:Y → K} {f:X → Y} (hg:M.At s g) (hf:L.Local M f) :
    L.At s (fun x => g (f x)) :=
  fun _ _ e => hg _ _ (hf s e)
lemma At.then_apply {s:S} {f:X → Y} (hf:L.At s f) (g:Y → Z) :
    L.At s (fun x => g (f x)) := fun _ _ e => congrArg g (hf _ _ e)
lemma local_pi {f:X → ∀ i,A i} (h : ∀ i,L.Local (D i) (fun x => f x i)) :
    L.Local (pi D) f :=
  fun s _ _ e i => h i s e
lemma Local.map {f:X → Y} (h:L.Local M f) (g:S → S') :
    (L.map g).Local (M.map g) f := fun _ _ _ e s es => h s (e s es)
lemma At.map {s:S} {f:X → K} (h:L.At s f) (g:S → S') :
    (L.map g).At (g s) f := fun _ _ e => h _ _ (e s rfl)
lemma Local.rel_iff {f:X → Y} (h:L.Local M f) (hf:Function.Injective f)
    (s:S) (x y:X) :
    M.rel s (f x) (f y) ↔ L.rel s x y := by
  refine ⟨?_,fun e => h s e⟩
  intro e
  classical
  obtain ⟨z,hz⟩ := L.glue x fun t => if t = s then x else y
  have hs:L.rel s z x := by simpa using hz s
  have he:f z = f y := by
    apply M.separate
    intro t
    by_cases et:t = s
    · subst t
      exact M.trans (h s hs) e
    · apply h t
      simpa [et] using hz t
  rw [← hf he]
  exact L.symm hs
lemma Local.symm {e:X ≃ Y} (h:L.Local M e) : M.Local L e.symm := by
  intro s x y he
  simpa [← h.rel_iff e.injective]
end
def setoid (s:S) : Setoid X := ⟨_,L.equivalence s⟩
abbrev Leg (s:S) := Quotient (L.setoid s)
def coord (s:S) (x:X) : L.Leg s := Quotient.mk _ x
@[simp]
lemma coord_eq_iff (s:S) (x y:X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩
lemma coord_surjective (s:S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective
lemma at_coord (s:S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr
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
lemma local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)
end OAI.Transcendence.Tensor.Layout
namespace OAI.Transcendence.Tensor.Layout
variable {S S' X Y Z X' Y' I K K':Type}
variable {L:Layout S X} {M:Layout S Y} {N:Layout S Z}
variable {T T':X → K} {U:Y → K} {V:Z → K}
section Monoid
variable [CommMonoid K]
lemma Pure.congr (h:L.Pure T) (e : ∀ x,T x = T' x) : L.Pure T' :=
  funext e ▸ h
lemma pure_const (L:Layout S X) (c:K) : L.Pure (fun _ => c) :=
  ⟨∅,c,fun _ _ => 1,fun _ _ _ _ => rfl,by simp⟩
lemma At.pure {s:S} (h:L.At s T) : L.Pure T := by
  classical
  refine ⟨{s},1,fun i x => if i = s then T x else 1, ?_,by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl
lemma Pure.mul (h:L.Pure T) (k:L.Pure T') : L.Pure (fun x => T x*T' x) := by
  classical
  obtain ⟨s,c,f,hf,he⟩ := h
  obtain ⟨t,d,g,hg,he'⟩ := k
  refine ⟨s ∪ t,c*d,fun i x =>
    (if i ∈ s then f i x else 1)*(if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e,hg i x y e]
  · intro x
    dsimp only
    rw [he,he',mul_mul_mul_comm,Finset.prod_mul_distrib,
      Finset.prod_ite_mem,Finset.prod_ite_mem]
    simp
lemma pure_prod {J:Type*} {s:Finset J} {T:J → X → K}
    (h : ∀ i ∈ s,L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s,T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.pure_const (1:K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma Pure.pull {f:Y → X} (h:L.Pure T) (hf:M.Local L f) :
    M.Pure (fun y => T (f y)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,c,fun i y => g i (f y),fun i => (hg i).pull hf,fun y => e (f y)⟩
lemma Pure.tmul (h:L.Pure T) (k:M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
lemma Pure.map (h:L.Pure T) (f:S → S') : (L.map f).Pure T := by
  obtain ⟨s,c,g,hg,e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)
lemma Pure.hom [CommMonoid K'] {F:Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h:L.Pure T) (f:F) :
    L.Pure (fun x => f (T x)) := by
  obtain ⟨s,c,g,hg,e⟩ := h
  exact ⟨s,f c,fun i x => f (g i x),fun i => (hg i).then_apply f,
    fun x => by simp only [e,map_mul,_root_.map_prod]⟩
lemma Pure.factor (h:L.Pure T) (s:Finset S) (hs:L.supp ⊆ s) :
    ∃ (c:K) (f:S → X → K),
      (∀ i,L.At i (f i)) ∧ ∀ x,T x = c * ∏ i ∈ s,f i x := by
  classical
  obtain ⟨t,c,f,hf,e⟩ := h
  rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
  · exact ⟨c,f,hf,fun x => isEmptyElim x⟩
  let v := t \ (s ∩ t)
  refine ⟨c * ∏ i ∈ v,f i a,fun i x => if i ∈ t then f i x else 1, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    have hv : ∏ i ∈ v,f i a = ∏ i ∈ v,f i x := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hi,his⟩ := Finset.mem_sdiff.mp hi
      apply hf i
      exact L.rel_of_notMem (fun hj => his (Finset.mem_inter.mpr ⟨hs hj,hi⟩)) a x
    dsimp only
    rw [e,hv,Finset.prod_ite_mem,mul_assoc,
        Finset.prod_sdiff Finset.inter_subset_right]
lemma Pure.factor_nonempty (h:L.Pure T) (s:Finset S) (hne:s.Nonempty)
    (hs:L.supp ⊆ s) :
    ∃ f:S → X → K,(∀ i,L.At i (f i)) ∧ ∀ x,T x = ∏ i ∈ s,f i x := by
  classical
  obtain ⟨c,f,hf,e⟩ := h.factor s hs
  obtain ⟨a,ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1)*f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e,Finset.prod_mul_distrib]
    simp [ha]
end Monoid
lemma pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g:X → Y} (hf:L.Local M f) (hg:L.Local M g) :
    L.Pure (fun x => if f x = g x then (1:K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s,1,fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e),(M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he:(∀ i ∈ s,M.coord i (f x) = M.coord i (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply M.separate
        intro i
        by_cases hi:i ∈ M.supp
        · exact (M.coord_eq_iff i ..).mp (h i (by simpa [s]))
        · exact M.rel_of_notMem hi _ _
      · intro h i _
        rw [h]
    simp only [one_mul,Finset.prod_boole,he]
variable [CommSemiring K]
lemma sum_factor [Fintype X] [Nonempty X] (s:Finset S) (hs:L.supp ⊆ s)
    (f:S → X → K) (hf : ∀ i,L.At i (f i)) :
    ∑ x, ∏ i ∈ s,f i x = ∏ i ∈ s, ∑ᶠ y:L.Leg i,f i y.out := by
  classical
  let (i:S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl),Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  rw [Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)
lemma Pure.contract [Fintype Y] {T:X × Y → K} (h:(L.prod M).Pure T) :
    L.Pure (fun x => ∑ y,T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0:K)
  obtain ⟨s,c,f,hf,e⟩ := h
  let s' := s ∪ M.finite_supp.toFinset
  let g (x:X) (i:S) (y:Y) := if i ∈ s then f i (x,y) else (1:K)
  refine ⟨s',c,fun i x => ∑ᶠ z:M.Leg i,g x i z.out, ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    simp only [g,hf i (x,z.out) (x',z.out) ⟨he,M.refl ..⟩]
  · intro x
    have hs':M.supp ⊆ s' := by
      intro i hi
      exact Finset.mem_union_right _ (by simpa)
    have hg : ∀ i,M.At i (g x i) := by
      intro i y y' he
      simp only [g,hf i (x,y) (x,y') ⟨L.refl ..,he⟩]
    dsimp only
    rw [← M.sum_factor s' hs' (g x) hg,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [g,e,Finset.prod_ite_mem]
    simp [s']
lemma res_kernel [Fintype X] (T:X → K) {f:X × Y → K} (hf:(L.prod M).Pure f) :
    L.Res T M (fun y => ∑ x,T x*f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f,hf,fun _ => rfl⟩
lemma Res.trans [Finite X] [Finite Y] (h:L.Res T M U) (k:M.Res U N V) :
    L.Res T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [res_iff] at h k ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := k
  let a (p:(X × Z) × Y) := (p.1.1,p.2)
  let b (p:(X × Z) × Y) := (p.2,p.1.2)
  have ha:((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hb:((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_,((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e',e,a,b,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
lemma res_pull_contract [Finite X] [Fintype Z] (T:X → K)
    {f:Y × Z → X} {g:Y × Z → K}
    (hf:(M.prod N).Local L f) (hg:(M.prod N).Pure g) :
    L.Res T M (fun y => ∑ z,T (f (y,z))*g (y,z)) := by
  classical
  let := Fintype.ofFinite X
  rw [res_iff]
  let a (p:(X × Y) × Z) := p.1.1
  let b (p:(X × Y) × Z) := (p.1.2,p.2)
  have ha:((L.prod M).prod N).Local L a := fun _ _ _ h => h.1.1
  have hb:((L.prod M).prod N).Local (M.prod N) b := fun _ _ _ h => ⟨h.1.2,h.2⟩
  refine ⟨_,((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
  intro y
  simp only [a,b,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x z => T x*_)]
  simp
lemma res_pull_mul [Finite X] (T:X → K) {f:Y → X} {g:Y → K}
    (hf:M.Local L f) (hg:M.Pure g) :
    L.Res T M (fun y => T (f y)*g y) := by
  have h := M.local_fst (subsingle S Unit)
  simpa using res_pull_contract T (hf.comp h) (hg.pull h)
lemma res_pull [Finite X] (T:X → K) {f:Y → X} (hf:M.Local L f) :
    L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1:K))
lemma res_refl [Finite X] (L:Layout S X) (T:X → K) :
    L.Res T L T := res_pull T L.local_id
lemma res_mul [Finite X] (T:X → K) (h:L.Pure T') :
    L.Res T L (fun x => T x*T' x) :=
  res_pull_mul T L.local_id h
lemma Res.map (h:L.Res T M U) (f:S → S') :
    (L.map f).Res T (M.map f) U := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨g,by rw [← map_prod]; exact hg.map f,e⟩
lemma Res.hom [Finite X] [CommSemiring K'] {F:Type*}
    [FunLike F K K'] [RingHomClass F K K'] (h:L.Res T M U) (f:F) :
    L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_,hg.hom f,fun y => by simp only [e,map_sum,map_mul]⟩
lemma Res.tmul [Finite X] [Finite X']
    {L':Layout S X'} {M':Layout S Y'} {T':X' → K} {U':Y' → K}
    (h:L.Res T M U) (h':L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p:(X × X') × (Y × Y')) := (p.1.1,p.2.1)
  let b (p:(X × X') × (Y × Y')) := (p.1.2,p.2.2)
  have ha:D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb:D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_,(hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply,e,e',Finset.sum_mul,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,tmul_apply,a,b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g:(I → X) → K) :
    ∑ x,Tensor.shared I X K x*g x = ∑ a,g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a:X) (_:I) := a
  have h (x:I → X) :
      Tensor.shared I X K x*g x = ∑ a,if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx:(∀ i j,x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared,hx]
    · intro b _ hb
      exact if_neg (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]
lemma res_sum_shared [Finite X] [Fintype I] {U:I → Y → K} (s:Finset S)
    (hL:L.supp ⊆ s) (hM:M.supp ⊆ s) (h : ∀ i,L.Res T M (U i)) :
    (L.prod (shared (fun a:s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i,U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs:(L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  ·
    have hc (i:I) : ∃ c:K, ∀ p,f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c,by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_,pure_const _ (∑ i,c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type,fun i => (hf i).2,hc,Tensor.shared,Finset.mul_sum]
    rw [Finset.sum_comm]
  · have:Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a:s) (p:(X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a,k a p,pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type,tmul_apply,fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum,sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2,Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
end OAI.Transcendence.Tensor.Layout
namespace OAI.Transcendence.Tensor
variable {S S' X Y Z:Type}
lemma bits_nonneg (X:Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
lemma bits_congr (e:X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]
lemma bits_eq (X:Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits,Nat.card_eq_fintype_card]
lemma bits_le_iff (X:Type) [Fintype X] [Nonempty X] (r:ℝ) :
    bits X ≤ r ↔ (Fintype.card X:ℝ) ≤ (2:ℝ)^r := by
  rw [bits_eq,Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
lemma rpow_bits (X:Type) [Fintype X] [Nonempty X] :
    (2:ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq,Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
lemma card_le_rpow_bits (X:Type) [Fintype X] :
    (Fintype.card X:ℝ) ≤ (2:ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero,Nat.cast_zero]
    positivity
  rw [rpow_bits]
lemma bits_subsingleton (X:Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] lemma bits_bool:bits Bool = 1 := by norm_num [bits_eq]
lemma bits_fun (X Y:Type) [Finite X] :
    bits (X → Y) = Nat.card X*bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
lemma bits_prod (X Y:Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X+bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor
variable {I:Type} {n:ℕ}
def wordType (f:Fin n → I) (i:I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i},Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
lemma perm_of_wordType_eq {f g:Fin n → I} (h:wordType f = wordType g) :
    ∃ e:Equiv.Perm (Fin n), ∀ j,g (e j) = f j := by
  classical
  have hc (i:I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_,Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
lemma eventually_poly_le (k:ℕ) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ n:ℕ in atTop,(↑(n+1:ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr:1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0:0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m:ℕ in atTop,(m:ℝ)^k/r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc,one_div,inv_mul_cancel₀ hr0.ne',one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num:(0:ℝ) ≤ 2)] at h
open Filter in
lemma eventually_bits_types (I:Type) [Finite I] {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ n:ℕ in atTop,bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact hn
lemma bits_wordType_fiber [Fintype I] (f:Fin n → I)
    (ℓ:I → ℝ) (hℓ : ∑ i,(2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j,ℓ (f j) := by
  classical
  let len (g:Fin n → I) := ∑ j,ℓ (g j)
  let W (g:Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g,W g ≤ 1 := by
    calc
      _ = ∑ g:Fin n → I, ∏ j,(2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num:(0:ℝ)<2),Finset.sum_neg_distrib]
      _ = (∑ i,(2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_:Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a:I → Fin (n+1)) := ∑ g : {g // wordType g = a},W g
  have ha:weight (wordType f) ≤ 1 := by
    have hsum : ∑ a,weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have:len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num:(0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have:Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor.Flat
open Filter Topology
open scoped Classical
abbrev sh (s:Finset Plane) (I:Type) := Layout.shared (fun x:s => x.val) I
structure Profile where
  ρ {X:Type} (L:Layout Plane X) (T:X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L:Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L:Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L:Layout Plane X} {M:Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X:I → Type} [∀ i,Finite (X i)] [∀ i,Nonempty (X i)]
    (L : ∀ i,Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i,ρ (L i) (T i)
  weak (s:Finset Plane) : ∃ c:ℝ,0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L:Layout Plane X),L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T:I → X → ℂ), ∃ i,
      ρ L (∑ i,T i) ≤ ρ L (T i)*2^(c*bits I)
namespace Profile
variable (v:Profile) {s:Finset Plane}
section
variable {X Y:Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L:Layout Plane X} {M:Layout Plane Y} {T:X → ℂ} {U:Y → ℂ}
lemma pull {f:Y → X} (hf:M.Local L f) (h : ∀ y,U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)
lemma equiv (e:Y ≃ X) (hf:M.Local L e) (h : ∀ y,U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h,e.apply_symm_apply]))
lemma pow (L:Layout Plane X) (T) (n:ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T^n :=
  (v.prod _ _).trans (by simp)
lemma pure_le (h:M.Pure U) (hne:T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x,hx⟩ : ∃ x,T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc,mul_inv_cancel₀ hx,one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))
lemma one_le (L:Layout Plane X) (h:T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h
def log (L:Layout Plane X) (T:X → ℂ) := Real.logb 2 (v.ρ L T)
lemma log_nn (L:Layout Plane X) (T:X → ℂ) : 0 ≤ v.log L T := by
  by_cases h:T = 0
  · simp [log,h,v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)
lemma rpow_log (L:Layout Plane X) (h:T ≠ 0) : (2:ℝ)^v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))
def shPrice (s:Finset Plane) (I:Type) := v.log (sh s I) (shared _ _ ℂ)
def overhead (s:Finset Plane) := v.shPrice s Bool
lemma overhead_nn (s:Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..
lemma shared_ne (J I:Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)
lemma sh_pow (s:Finset Plane) (I:Type) [Finite I] [Nonempty I] (n:ℕ) :
    v.shPrice s (Fin n → I) = n*v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared,Finset.prod_boole,funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i,fun h a b c d i => h i a b c d⟩ rfl rfl
lemma sh_mono (s:Finset Plane) (h:bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff,rpow_bits,Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]
lemma sh_eq (s:Finset Plane) (I:Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s*bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n,hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s*bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n*bits I⌋₊
  have lo:(m:ℝ) ≤ n*bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi:n*bits I ≤ m+1 := (Nat.lt_floor_add_one _).le
  have h1:m*v.overhead s ≤ n*v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  have h2:n*v.shPrice s I ≤ ↑(m+1:ℕ)*v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1,h2,mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]
lemma sh_eq_exp (s:Finset Plane) (I:Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2^(v.overhead s*bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm
end
end Profile
section
variable {K:Type} [CommSemiring K] {s t:Finset Plane} {I:Type} [Fintype I]
  {a b:Plane}
def Push {X Y:Type} [Fintype X] [Fintype Y]
    (L:Layout Plane X) (T:X → K) (M:Layout Plane Y) (U:Y → K) : Prop :=
  ∃ f,L.Local M f ∧ ∀ g:Y → K, ∑ x,T x*g (f x) = ∑ y,U y*g y
namespace Push
variable {X Y:Type} [Fintype X] [Fintype Y] {L:Layout Plane X} {M:Layout Plane Y}
  {T:X → K} {U:Y → K}
lemma formula (h:Push L T M U) [DecidableEq Y] :
    ∃ f,L.Local M f ∧ ∀ y,U y = ∑ x,T x*(if f x = y then 1 else 0) := by
  obtain ⟨f,hf,e⟩ := h
  exact ⟨f,hf,fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩
lemma res (h:Push L T M U) : L.Res T M U := by
  obtain ⟨_,hf,e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_,Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M),e⟩
lemma wire_mul (g:I × I → K) : ∑ x,wire I K x*g x = ∑ i,g (i,i) := by
  simp [Fintype.sum_prod_type,wire]
lemma sh_wire (ha:a ∈ s) (hb:b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have:Nonempty (↥s) := ⟨⟨a,ha⟩⟩
  refine ⟨fun x => (x ⟨_,ha⟩,x ⟨_,hb⟩),fun _ _ _ r => ⟨r ⟨_,ha⟩,r ⟨_,hb⟩⟩,fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x:s → I => g (x ⟨_,ha⟩,x ⟨_,hb⟩)),wire_mul]
lemma wire_sh (a b:Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a,b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_,fun g => ?_⟩
  · intro z x y r i e
    have h:i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert,Finset.mem_singleton] using i.property
    dsimp only
    split
    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have:Nonempty (↥({a,b} : Finset Plane)) := ⟨⟨a,by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)),Layout.sum_shared_mul]
    simp
end Push
end
namespace Profile
variable (v:Profile) {s t:Finset Plane}
lemma wire_eq (a b:Plane) (I:Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2^(v.overhead {a,b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)
def Tight:Prop := ∀ a b,v.overhead {a,b} = dist a b
end Profile
end OAI.Transcendence.Tensor.Flat
namespace OAI.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
section
variable {X Y:Type}
def eu [Fintype X] (x:X → ℂ) : ℝ := ‖WithLp.toLp 2 x‖
end
end OAI.Transcendence.Schanuel.ThermalPrice
namespace OAI.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
def ice {X:Type} (v:Profile) (L:Layout Plane X) (x:X → ℂ) : ℝ :=
  Real.log (v.ρ L x)
end OAI.Transcendence.Schanuel.ThermalPrice
namespace OAI.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
open scoped BigOperators
def DyadicNormBound {F X:Type} [Field F] (E:X → F) (b:ℝ) : Prop :=
  ∃ (k:ℤ) (d:ℕ),Odd d ∧ (2:ℝ)^(-k) ≤ b ∧
    ∀ i,IsIntegral ℤ (E i*2^(-k)*d:F)
def Height (v:Profile) : Prop :=
  ∀ {X:Type} [Fintype X] [Nonempty X] (L:Layout Plane X) (T:X → ℚ),T ≠ 0 →
    (∀ i,IsIntegral ℤ (T i)) →
    ∀ (a:(ℚ →+* ℂ) → ℝ) (b δ:ℝ),0 < δ →
      ∑ σ,(a σ+b) < 0 →
      ¬ ∀ᶠ n:ℕ in atTop,
        let Cheap (E:(Fin n → X) → ℚ) :=
          v.ρ (L.pow n) ((Rat.castHom ℂ) ∘ (tpow T n - E))
            ≤ Real.exp (n*(ice v L ((Rat.castHom ℂ) ∘ T) - δ))
        (∀ σ:ℚ →+* ℂ, ∃ E,Cheap E ∧ eu (σ ∘ E) ≤ Real.exp (n*a σ)) ∧
          (∃ E,Cheap E ∧ DyadicNormBound E (Real.exp (n*b)))
end OAI.Transcendence.Schanuel.ThermalPrice
namespace OAI.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
def Conic (v:Profile) : Prop :=
  ∀ {S X:Type} [Finite X] [Nonempty X] (L:Layout S X) (T:X → ℂ)
  (p q:S → Plane) {a b:ℝ},0 ≤ a → 0 ≤ b →
    v.log (L.map fun i => a • p i+b • q i) T ≤
      a*v.log (L.map p) T+b*v.log (L.map q) T
end OAI.Transcendence.PeriodRelations.Score
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor Tensor.Flat
def HeightObstruction:Prop :=
    ∃ v:Profile,v.Tight ∧ PeriodRelations.Score.Conic v ∧ ThermalPrice.Height v
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open scoped RealInnerProductSpace
namespace TransferProof
section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
section Blichfeldt
open MeasureTheory ZSpan
open scoped Pointwise
variable {ι:Type} [Fintype ι] [DecidableEq ι]
private lemma exists_short (e:OrthonormalBasis ι ℝ E) (b:Basis ι ℝ E)
    {r:ℝ} (hr:0 < r) (hd : |e.toBasis.det b| < r^finrank ℝ E) :
    ∃ x ∈ Submodule.span ℤ (Set.range b),x ≠ 0 ∧ ‖x‖ ≤ r * √(finrank ℝ E) := by
  borelize E
  let μ:Measure E := Measure.addHaar
  have hm:MeasurableSet (r • fundamentalDomain e.toBasis) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image'
      (fundamentalDomain_measurableSet _)
  have (p:Submodule ℤ E) : VAddInvariantMeasure p E μ :=
    inferInstanceAs (VAddInvariantMeasure p.toAddSubgroup E μ)
  have hmeas (p:Submodule ℤ E) : MeasurableVAdd p E :=
    inferInstanceAs (MeasurableVAdd p.toAddSubgroup E)
  have hlt:μ (fundamentalDomain b) < μ (r • fundamentalDomain e.toBasis) := by
    rw [measure_fundamentalDomain b μ e.toBasis,μ.addHaar_smul_of_nonneg hr.le]
    exact (ENNReal.mul_lt_mul_iff_left
      ((ZSpan.isAddFundamentalDomain e.toBasis μ).measure_ne_zero (NeZero.ne μ))
      (fundamentalDomain_isBounded _).measure_lt_top.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd)
  obtain ⟨x,y,hxy,h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain b μ) hm.nullMeasurableSet hlt
  obtain ⟨_,⟨_,⟨s,hs,rfl⟩,rfl⟩,_,⟨t,ht,rfl⟩,he⟩ := Set.not_disjoint_iff.mp h
  refine ⟨_,(x-y).property,fun h => sub_ne_zero.mpr hxy (Subtype.ext h), ?_⟩
  change y.val+r • t = x.val+r • s at he
  rw [show (x-y).val = r • (t-s) by
       rw [Submodule.coe_sub,smul_sub]; linear_combination (norm := abel) -he,
      norm_smul,Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [le_sqrt (norm_nonneg _) (by positivity), ← e.sum_sq_norm_inner_right]
  rw [Module.finrank_eq_card_basis b]
  apply le_trans (b := ∑ _i:ι,(1:ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_one₀ (norm_nonneg _)
  have hs := hs i
  have ht := ht i
  simp only [e.coe_toBasis_repr_apply,e.repr_apply_apply,Set.mem_Ico] at hs ht
  rw [Real.norm_eq_abs,abs_le,inner_sub_right]
  constructor <;> linarith
private lemma dual_basis (e:OrthonormalBasis ι ℝ E) (b:Basis ι ℝ E) :
    ∃ c:Basis ι ℝ E,(∀ i x, ⟪c i,x⟫ = b.repr x i) ∧
      |e.toBasis.det c| * |e.toBasis.det b| = 1 := by
  let D:E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let c := b.dualBasis.map (LinearMap.toContinuousLinearMap.trans D.symm)
  have h (i:ι) (x:E) : ⟪c i,x⟫ = b.repr x i := by
    change D (c i) x = _
    rw [Basis.map_apply,LinearEquiv.trans_apply,D.apply_symm_apply]
    exact b.dualBasis_apply i x
  refine ⟨c,h, ?_⟩
  have hd:(e.toBasis.toMatrix c).transpose*e.toBasis.toMatrix b = 1 := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Basis.toMatrix_apply,
      e.coe_toBasis_repr_apply,e.repr_apply_apply,real_inner_comm (c i)]
    rw [e.sum_inner_mul_inner,h]
    simp [Matrix.one_apply,Finsupp.single_apply,eq_comm]
  rw [← abs_mul,Basis.det_apply,Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_mul,hd,Matrix.det_one,abs_one]
end Blichfeldt
private def Dual (Γ:Submodule ℤ E) (y:E) : Prop :=
  ∀ z ∈ Γ, ∃ n:ℤ, ⟪y,z⟫ = n
private lemma short_dual [Nontrivial E] (Γ:Submodule ℤ E)
    (hspan:Submodule.span ℝ (Γ:Set E) = ⊤)
    {h:ℝ} (hh:0 < h) (hΓ : ∀ x ∈ Γ,x ≠ 0 → 2*finrank ℝ E < ‖x‖ * h) :
    ∃ y,Dual Γ y ∧ y ≠ 0 ∧ ‖y‖ ≤ h := by
  have hn:(0:ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have:DiscreteTopology Γ := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_iff]
    rintro _ rfl
    refine ⟨2*finrank ℝ E/h,by positivity,fun x hx => Subtype.ext ?_⟩
    rw [Metric.mem_ball,dist_zero_right,lt_div_iff₀ hh] at hx
    exact of_not_not (fun h => hx.asymm (hΓ _ x.property h))
  have:IsZLattice ℝ Γ := ⟨hspan⟩
  let b := Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)
  let a := b.ofZLatticeBasis ℝ Γ
  let e := stdOrthonormalBasis ℝ E
  let s := √(finrank ℝ E)
  have hs:0 < s := by positivity
  have hs':s^2 = (finrank ℝ E:ℝ) := sq_sqrt hn.le
  have hd:(2*s/h)^finrank ℝ E ≤ |e.toBasis.det a| := by
    by_contra! hh'
    obtain ⟨x,hx,hx0,hxn⟩ := exists_short _ _ (by positivity) hh'
    rw [b.ofZLatticeBasis_span ℝ] at hx
    refine (hΓ x hx hx0).not_ge ((mul_le_mul_of_nonneg_right hxn hh.le).trans ?_)
    change 2*s/h*s*h ≤ _
    rw [mul_right_comm,div_mul_cancel₀ _ hh.ne',mul_assoc, ← sq,hs']
  obtain ⟨c,hc,hcd⟩ := dual_basis e a
  have hd' : |e.toBasis.det c| < (h/s)^finrank ℝ E := by
    by_contra! hh'
    have := mul_le_mul hh' hd (by positivity) (abs_nonneg _)
    rw [hcd, ← mul_pow,show h/s*(2*s/h) = 2 by field_simp] at this
    exact (one_lt_pow₀ (by norm_num) Module.finrank_pos.ne').not_ge this
  obtain ⟨y,hy,hy0,hyn⟩ := exists_short _ _ (by positivity) hd'
  refine ⟨y, ?_,hy0,hyn.trans (div_mul_cancel₀ _ hs.ne').le⟩
  obtain ⟨m,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  suffices ∀ z:Γ, ∃ n:ℤ, ⟪∑ i,m i • c i,(z:E)⟫ = n from
    fun z hz => this ⟨z,hz⟩
  intro z
  use ∑ i,m i*b.repr z i
  rw [sum_inner,Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,hc,
    b.ofZLatticeBasis_repr_apply ℝ,Int.cast_mul]
end
section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma primitive (Γ:Submodule ℤ E) (hs:Submodule.span ℝ (Γ:Set E) = ⊤)
    {y:E} (hd:Dual Γ y) (hy:y ≠ 0) :
    ∃ w,Dual Γ w ∧ ‖w‖ ≤ ‖y‖ ∧ ∃ z ∈ Γ, ⟪w,z⟫ = 1 := by
  let f := innerₛₗ ℝ y
  let H := ((f.toAddMonoidHom).comp Γ.toAddSubgroup.subtype).range.comap (Int.castAddHom ℝ)
  obtain ⟨d,hd'⟩ := IsAddCyclic.exists_generator (α := H)
  obtain ⟨z,hz⟩ := d.property
  change ⟪y,(z:E)⟫ = d.val at hz
  have ha (x:E) (hx:x ∈ Γ) : ∃ m:ℤ, ⟪y,x⟫ = m*(d.val:ℝ) := by
    obtain ⟨n,hn⟩ := hd x hx
    obtain ⟨m,hm⟩ := hd' ⟨n,⟨⟨x,hx⟩,hn⟩⟩
    refine ⟨m,hn.trans ?_⟩
    have hm':n = m*d.val := congrArg Subtype.val hm.symm
    exact_mod_cast hm'
  have hd0:d.val ≠ 0 := by
    intro h
    have:Submodule.span ℝ (Γ:Set E) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun x hx => by
        obtain ⟨m,hm⟩ := ha x hx
        exact show ⟪y,x⟫ = 0 by simp [hm,h]
    exact hy (inner_self_eq_zero.mp (@this y (by simp [hs])))
  have hd1:1 ≤ |(d.val:ℝ)| := by exact_mod_cast (show 1 ≤ |d.val| by have := abs_pos.mpr hd0; omega)
  have hd2:(d.val:ℝ) ≠ 0 := by exact_mod_cast hd0
  refine ⟨(d.val:ℝ)⁻¹ • y, ?_, ?_,z,z.property,by
    rw [real_inner_smul_left,hz,inv_mul_cancel₀ hd2]⟩
  · intro x hx
    obtain ⟨m,hm⟩ := ha x hx
    exact ⟨m,by rw [real_inner_smul_left,hm]; field_simp⟩
  · rw [norm_smul,norm_inv,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd1)
end
section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open Submodule
private def Hyp (n:ℕ) (h:ℝ) (Γ:Submodule ℤ E) (x:E) :=
  ∀ y,Dual Γ y → ‖y‖^2 ≤ n*h^2 → ⟪y,x⟫ = 0
private def Claim (h:ℝ) (n:ℕ) : Prop :=
  ∀ {F:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F],finrank ℝ F = n →
  ∀ (Λ:Submodule ℤ F) (u:F),Hyp n h Λ u →
  ∃ z ∈ Λ, ‖u-z‖^2*h^2 ≤ (n:ℝ)^3
end
section
variable {E:Type} [NormedAddCommGroup E]
open Submodule
variable {n:ℕ} {h:ℝ} {Γ:Submodule ℤ E} {x:E}
private lemma short_sq (hh:0 < h) {w:E} (hw : ‖w‖ ≤ h) :
    ‖w‖^2 ≤ (↑(n+1:ℕ):ℝ)*h^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
    (le_mul_of_one_le_left (by positivity) (by simp))
end
section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Submodule
variable {n:ℕ} {h:ℝ} {Γ:Submodule ℤ E} {x:E}
private lemma combine (hh:0 < h) {w:E} (hw:w ≠ 0)
    (ho : ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x‖^2*h^2 ≤ (n:ℝ)^3)
    (hi : |⟪w,x⟫| * h ≤ (n+1) * ‖w‖) :
    ‖x‖^2*h^2 ≤ (↑(n+1:ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have hl : ‖(ℝ ∙ w).orthogonalProjectionOnto x‖ * h ≤ n+1 := by
    change ‖(ℝ ∙ w).starProjection x‖ * h ≤ _
    rw [starProjection_singleton,RCLike.ofReal_real_eq_id,norm_smul,
      Real.norm_eq_abs,abs_div,id_eq,abs_of_pos (sq_pos_of_pos hpos)]
    field_simp
    rwa [mul_comm ‖w‖]
  rw [norm_sq_eq_add_norm_sq_projection x (ℝ ∙ w),add_mul, ← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by positivity) hl _) ho).trans ?_
  push_cast
  nlinarith
end
section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open Submodule
variable {n:ℕ} {h:ℝ} {Γ:Submodule ℤ E} {x:E}
private lemma project (hh:0 < h) (ih:Claim h n) (hn:finrank ℝ E = n+1)
    (hx:Hyp (n+1) h Γ x) {w:E} (hw:w ≠ 0)
    (he:(w ∈ Γ ∧ ‖w‖ * h ≤ 2*(n+1)) ∨ (∀ z ∈ Γ, ⟪w,z⟫ = 0)) :
    ∃ z ∈ Γ, ‖x-z‖^2*h^2 ≤ (↑(n+1:ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have:Fact (finrank ℝ E = n+1) := ⟨hn⟩
  let W := (ℝ ∙ w)ᗮ
  let P := W.orthogonalProjectionOnto
  let Λ := Γ.map (P.toLinearMap.restrictScalars ℤ)
  have h₁:Hyp n h Λ (P x) := by
    intro u hu hn
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
    apply hx u.val _ (hn.trans (by gcongr; omega))
    intro z hz
    rw [← inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hu _ ⟨_,hz,rfl⟩
  obtain ⟨_,⟨z,hz,rfl⟩,hb⟩ := ih (finrank_orthogonal_span_singleton hw) _ _ h₁
  change ‖P x - P z‖^2*_ ≤ _ at hb
  rcases he with ⟨hwΓ,hwh⟩ | he
  · let r := ⟪w,x-z⟫ / ‖w‖^2
    refine ⟨_,Γ.add_mem hz (Γ.smul_mem (round r) hwΓ),combine hh hw ?_ ?_⟩
    · rwa [map_sub,map_add,map_zsmul,
        orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,smul_zero,add_zero]
    · have hr:r * ‖w‖^2 = ⟪w,x-z⟫ := div_mul_cancel₀ _ (by positivity)
      rw [← sub_sub,inner_sub_right, ← hr, ← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖w‖)]
      calc
        _ = |r - (round r:ℝ)| * (‖w‖ * h) * ‖w‖ := by ring
        _ ≤ 1/2*(2*(n+1)) * ‖w‖ := by gcongr; exact abs_sub_round r
        _ = _ := by ring
  · refine ⟨_,hz,combine hh hw (by rwa [map_sub]) ?_⟩
    let t := h / ‖w‖
    have ht:0 < t := div_pos hh hpos
    have hd:Dual Γ (t • w) := fun v hv =>
      ⟨0,by rw [real_inner_smul_left,he _ hv,mul_zero,Int.cast_zero]⟩
    have hs : ‖t • w‖ ≤ h := by
      rw [norm_smul,Real.norm_of_nonneg ht.le]
      exact (div_mul_cancel₀ h hpos.ne').le
    have ho := hx _ hd (short_sq hh hs)
    rw [real_inner_smul_left] at ho
    rw [inner_sub_right,he _ hz,sub_zero,(mul_eq_zero.mp ho).resolve_left ht.ne',
      abs_zero,zero_mul]
    positivity
end
section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Submodule
variable {n:ℕ} {h:ℝ} {Γ:Submodule ℤ E} {x:E}
private lemma restrict (hx:Hyp (n+1) h Γ x)
    {w z:E} (hw:Dual Γ w) (hs : ‖w‖ ≤ h) (hd : ⟪w,x⟫ = 0)
    (hz:z ∈ Γ) (ho : ⟪w,z⟫ = 1) :
    let W := (ℝ ∙ w)ᗮ
    Hyp n h (Γ.comap (W.subtype.restrictScalars ℤ)) (W.orthogonalProjectionOnto x) := by
  intro W u hu hn
  have step (s:ℝ) (k:ℤ) (hk : ⟪(u:E),z⟫ + s = k) (hs' : |s| ≤ 1) :
      ⟪(u:E),x⟫ + s*⟪w,x⟫ = 0 := by
    rw [← real_inner_smul_left, ← inner_add_left]
    apply hx
    · intro v hv
      obtain ⟨m,hm⟩ := hw v hv
      have hv':v - m • z ∈ W := mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right,hm,ho]
        ring)
      obtain ⟨l,hl⟩ := hu ⟨_,hv'⟩ (Γ.sub_mem hv (Γ.smul_mem m hz))
      change ⟪(u:E),v - m • z⟫ = _ at hl
      rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_right] at hl
      use l+k*m
      rw [inner_add_left,real_inner_smul_left,hm,Int.cast_add,Int.cast_mul, ← hl, ← hk]
      ring
    · have hsw : ‖s • w‖ ≤ h := by
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans hs
      have : ⟪w,(u:E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp u.property
      rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm w,this,
        mul_zero,mul_zero,add_zero,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add hn (pow_le_pow_left₀ (norm_nonneg _) hsw 2)
  let k := ⌈⟪(u:E),z⟫⌉
  let t := k - ⟪(u:E),z⟫
  have ht:0 ≤ t := sub_nonneg.mpr (Int.le_ceil _)
  have ht':t ≤ 1 := sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  have e := step t k (by dsimp [t]; ring) (by rwa [abs_of_nonneg ht])
  simpa only [hd,mul_zero,add_zero] using e
end
section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open Submodule
variable {n:ℕ} {h:ℝ} {Γ:Submodule ℤ E} {x:E}
private lemma main (hh:0 < h) (N:ℕ) : Claim h N := by
  induction N with
  | zero =>
      intro E _ _ _ hn Γ x hx
      have:Subsingleton E := Module.finrank_zero_iff.mp hn
      exact ⟨0,Γ.zero_mem,by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
      intro E _ _ _ hn Γ x hx
      have:Fact (finrank ℝ E = n+1) := ⟨hn⟩
      have:Nontrivial E := Module.finrank_pos_iff.mp (by rw [hn]; omega)
      by_cases hopen:Submodule.span ℝ (Γ:Set E) ≠ ⊤
      · have horth := mt orthogonal_eq_bot_iff.mp hopen
        obtain ⟨w,hw,hw0⟩ := exists_mem_ne_zero_of_ne_bot horth
        exact project hh ih hn hx hw0 (.inr fun z hz => by
          rw [real_inner_comm]; exact hw z (subset_span hz))
      rw [not_ne_iff] at hopen
      by_cases hΓ : ∀ u ∈ Γ,u ≠ 0 → 2*finrank ℝ E < ‖u‖ * h
      swap
      · push Not at hΓ
        obtain ⟨u,hu,hu0,hs⟩ := hΓ
        exact project hh ih hn hx hu0 (.inl ⟨hu,by simpa [hn] using hs⟩)
      obtain ⟨y,hd,hy,hys⟩ := short_dual Γ hopen hh hΓ
      obtain ⟨w,hw,hws,z,hz,ho⟩ := primitive Γ hopen hd hy
      have hw0:w ≠ 0 := by rintro rfl; simp at ho
      have hs := hws.trans hys
      have horth := hx w hw (short_sq hh hs)
      obtain ⟨u,hu,hb⟩ := ih (finrank_orthogonal_span_singleton hw0) _ _
        (restrict hx hw hs horth hz ho)
      refine ⟨(u:E),hu, ?_⟩
      apply combine hh hw0
      · rwa [map_sub,orthogonalProjectionOnto_mem_subspace_eq_self]
      · rw [inner_sub_right,mem_orthogonal_singleton_iff_inner_right.mp u.property,sub_zero]
        rw [horth,abs_zero,zero_mul]
        positivity
private lemma euclidean (Γ:Submodule ℤ E) (x:E) (H:ℝ) (hH:0 < H)
    (hx : ∀ y, ‖y‖ ≤ H → Dual Γ y → ⟪y,x⟫ = 0) :
    ∃ z ∈ Γ, ‖z-x‖ ≤ (finrank ℝ E:ℝ)^2/H := by
  cases subsingleton_or_nontrivial E
  · exact ⟨0,Γ.zero_mem,by rw [Subsingleton.elim x 0,sub_zero,norm_zero]; positivity⟩
  let n:ℝ := finrank ℝ E
  have hn:0 < n := Nat.cast_pos.mpr Module.finrank_pos
  let h := H / √n
  have he:n*h^2 = H^2 := by
    rw [div_pow,sq_sqrt hn.le]
    field_simp
  have hx':Hyp (finrank ℝ E) h Γ x := fun y hd hs =>
    hx y ((sq_le_sq₀ (norm_nonneg _) hH.le).mp (hs.trans_eq he)) hd
  obtain ⟨z,hz,hs⟩ := main (by positivity:0 < h) _ rfl Γ x hx'
  refine ⟨z,hz, ?_⟩
  change ‖z-x‖ ≤ n^2/H
  rw [norm_sub_rev,le_div_iff₀ hH, ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, ← he]
  change _ ≤ n^3 at hs
  linear_combination n*hs
variable {ι:Type} [Fintype ι]
open WithLp
lemma sup_norm (Γ:Submodule ℤ (ι → ℝ)) (x:ι → ℝ) (H:ℝ) (hH:0 < H)
    (hx : ∀ y:ι → ℝ,(∀ i, |y i| ≤ H) →
      (∀ z ∈ Γ, ∃ n:ℤ,y ⬝ᵥ z = n) → y ⬝ᵥ x = 0) :
    ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι:ℝ)^2/H := by
  let Λ := Γ.comap ((WithLp.linearEquiv 2 ℝ _).toLinearMap.restrictScalars ℤ)
  have he (y:EuclideanSpace ℝ ι) (z:ι → ℝ) : ⟪y,toLp 2 z⟫ = y.ofLp ⬝ᵥ z := by
    simp [PiLp.inner_apply,dotProduct,mul_comm]
  obtain ⟨w,hw,hd⟩ := euclidean Λ (toLp 2 x) H hH (fun y hy hd => by
    rw [he]
    apply hx _ (fun i => (PiLp.norm_apply_le _ _).trans hy)
    intro z hz
    rw [← he]
    exact hd _ hz)
  refine ⟨w.ofLp,hw, ?_⟩
  rw [← finrank_euclideanSpace (𝕜 := ℝ)]
  refine le_trans ?_ hd
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le (w - toLp 2 x))
end
end TransferProof
end OAI.Transcendence.Arith
namespace OAI.Transcendence.Tensor.WireGeometry
abbrev Distance (I:Type) := I → I → ℝ
variable {I J:Type}
def Distance.pull (d:Distance J) (f:I → J) : Distance I := fun x y => d (f x) (f y)
structure IsPseudo (d:Distance I) : Prop where
  self : ∀ x,d x x = 0
  comm : ∀ x y,d x y = d y x
  triangle : ∀ x y z,d x z ≤ d x y+d y z
abbrev IsPseudo.space {d:Distance I} (h:IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle
def NonTree (d:Distance I) : Prop :=
  ∃ a b c e,max (d a c+d b e) (d a e+d b c) < d a b+d c e
def Between (d:Distance I) (a b z:I) (t:ℝ) : Prop :=
  d a z = t*d a b ∧ d z b = (1-t)*d a b
structure WireLaws (d:Distance I) : Prop extends IsPseudo d where
  convex : ∀ a b z a' b' z', ∀ t ∈ Set.Icc (0:ℝ) 1,
    Between d a b z t → Between d a' b' z' t →
    d z z' ≤ (1-t)*d a a'+t*d b b'
  crossing : ∀ x y z w, ∀ t u δ:ℝ,
    0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
    t*d x y+u*d z w ≤
    max
      (t*(d x p+d y p')+u*(d z p+d w p')+Real.sqrt (t^2+u^2+δ)*d p p')
      (t*(d x m+d y m')+u*(d w m+d z m')+Real.sqrt (t^2+u^2-δ)*d m m')
structure Family where
  good : ∀ {I:Type} [Fintype I] [Nonempty I],Distance I → Prop
  closed : ∀ (I:Type) [Fintype I] [Nonempty I],IsClosed {d:Distance I | good d}
  pull : ∀ {I J:Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d:Distance J},good d → ∀ f:I → J,good (d.pull f)
  smul : ∀ {I:Type} [Fintype I] [Nonempty I] {d:Distance I},good d →
    ∀ s:ℝ,0 < s → good (s • d)
  insert : ∀ {I:Type} [Fintype I] [Nonempty I] {d:Distance I},good d →
    ∀ a b:I, ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∃ d':Distance (Option I),good d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
  laws : ∀ {I:Type} [Fintype I] [Nonempty I] {d:Distance I},good d → WireLaws d
end OAI.Transcendence.Tensor.WireGeometry
namespace OAI.Transcendence.Tensor.WireGeometry
structure LogPrice (S:Type) where
  val : ∀ {X:Type} [Finite X],Layout S X → (X → ℂ) → ℝ
  d:Distance S
  penalty:ℝ
  penalty_nonneg:0 ≤ penalty
  restriction : ∀ {X Y:Type} [Finite X] [Finite Y]
    {L:Layout S X} {T:X → ℂ} {M:Layout S Y} {U:Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y:Type} [Finite X] [Finite Y] (L:Layout S X) (M:Layout S Y)
    {T:X → ℂ} {U:Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T+val M U
  pow : ∀ {X:Type} [Finite X] (L:Layout S X) {T:X → ℂ},
    T ≠ 0 → ∀ n,val (L.pow n) (tpow T n) = n*val L T
  wire : ∀ (s t:S) (X:Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t*bits X
  add : ∀ {X:Type} [Finite X] (L:Layout S X) {T U:X → ℂ},
    T ≠ 0 → U ≠ 0 → T+U ≠ 0 → val L (T+U) ≤ max (val L T) (val L U)+penalty
structure PriceGeometry:Prop where
  laws {S:Type} [Finite S] [Nonempty S] (P:LogPrice S) : WireLaws P.d
end OAI.Transcendence.Tensor.WireGeometry
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y:Type} [Field K]
structure Raw (K S:Type) [Field K] where
  X:Type
  [finite:Finite X]
  lay:Layout S X
  val:X → K
instance inst_Raw_finite:type_of% @Raw.finite := @Raw.finite
variable {r s t:Raw K S}
namespace Raw
abbrev of [Finite X] (L:Layout S X) (T:X → K) : Raw K S := ⟨X,L,T⟩
def Iso (r s:Raw K S) : Prop :=
  ∃ e:r.X ≃ s.X,r.lay.Local s.lay e ∧ ∀ x,r.val x = s.val (e x)
lemma Iso.refl (r:Raw K S) : Iso r r := ⟨Equiv.refl _,r.lay.local_id,fun _ => rfl⟩
lemma Iso.symm (h:Iso r s) : Iso s r :=
  let ⟨e,he,hv⟩ := h
  ⟨e.symm,he.symm,fun x => by rw [hv,e.apply_symm_apply]⟩
lemma Iso.trans (h:Iso r s) (g:Iso s t) : Iso r t :=
  let ⟨e,he,hv⟩ := h
  let ⟨f,hf,hw⟩ := g
  ⟨e.trans f,hf.comp he,fun x => (hv x).trans (hw _)⟩
lemma Iso.zero (h:Iso r s) (z:s.val = 0) : r.val = 0 :=
  let ⟨_,_,hv⟩ := h
  funext fun x => by rw [hv,z]; rfl
def Rel (r s:Raw K S) := Iso r s ∨ (r.val = 0 ∧ s.val = 0)
lemma Rel.zero (h:Rel r s) (z:s.val = 0) : r.val = 0 :=
  h.elim (fun i => i.zero z) And.left
lemma Rel.refl (r:Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h:Rel r s) : Rel s r := h.imp Iso.symm And.symm
lemma Rel.trans (h:Rel r s) (g:Rel s t) : Rel r t := by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i => i.trans g) (fun zz => ⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩
def isoSetoid (K S:Type) [Field K] : Setoid (Raw K S) :=
  ⟨Rel,Rel.refl,Rel.symm,Rel.trans⟩
end Raw
def Obj (K S:Type) [Field K] := Quotient (Raw.isoSetoid K S)
def Raw.obj (r:Raw K S) : Obj K S := Quotient.mk _ r
lemma Raw.obj_eq:r.obj = s.obj ↔ Raw.Rel r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩
lemma Obj.induct {motive:Obj K S → Prop} (o:Obj K S) (mk : ∀ r,motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk
lemma Obj.exists_rep (o:Obj K S) : ∃ r:Raw K S,r.obj = o :=
  Quotient.mk_surjective o
abbrev Raw.one (K S:Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) (fun _ => 1)
abbrev Raw.prod (r s:Raw K S) : Raw K S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val)
lemma Raw.prod_zero_left (z:r.val = 0) : (r.prod s).val = 0 := by
  funext x
  change r.val x.1*_ = 0
  rw [z]
  exact zero_mul _
lemma Raw.prod_zero_right (z:s.val = 0) : (r.prod s).val = 0 := by
  funext x
  change _*s.val x.2 = 0
  rw [z]
  exact mul_zero _
instance:One (Obj K S) := ⟨(Raw.one K S).obj⟩
instance:Mul (Obj K S) where
  mul := Quotient.lift₂ (fun r s:Raw K S => (r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f,fun i _ _ h => ⟨he i h.1,hf i h.2⟩,
          fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a,Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a,Raw.prod_zero_left b⟩)
@[simp] lemma Raw.one_obj:(Raw.one K S).obj = 1 := rfl
@[simp] lemma Raw.prod_obj (r s:Raw K S) : (r.prod s).obj = r.obj*s.obj := rfl
instance:CommMonoid (Obj K S) where
  one_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj,Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit,fun _ _ _ h => h.2,fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj,Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit,fun _ _ _ h => h.1,fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj,Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X,fun _ _ _ h => ⟨h.2,h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    obtain ⟨t,rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj,Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X,fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩
namespace Raw
abbrev pi [Fintype I] (R:I → Raw K S) : Raw K S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val)
@[simp] lemma pi_obj [Fintype I] (R:I → Raw K S) :
    (pi R).obj = ∏ i,(R i).obj := by
  classical
  induction hn:Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj,obj_eq]
      exact .inl ⟨Equiv.ofUnique _ _,fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht:(pi T).obj = ∏ j : {j // j ≠ i},(R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj,obj_eq]
      exact .inl ⟨Equiv.piSplitAt i (fun j => (R j).X),fun _ _ _ h => ⟨h i,fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩
abbrev power (r:Raw K S) (n:ℕ) := pi (fun _:Fin n => r)
@[simp] lemma power_obj (r:Raw K S) (n:ℕ) : (r.power n).obj = r.obj^n := by
  simp only [power,pi_obj,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
abbrev map (f:S → S') (r:Raw K S) : Raw K S' :=
  .of (r.lay.map f) r.val
lemma map_prod (f:S → S') (r s:Raw K S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L (r.prod s).val) (Layout.map_prod ..)
lemma map_one (f:S → S') : map f (one K S) = one K S' := by
  refine congrArg (fun L => of L (one K S).val)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  refine Layout.ext fun _ _ _ => ?_
  simp
lemma map_map (f:S → S') (g:S' → S'') (r:Raw K S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L r.val) (Layout.map_comp ..).symm
lemma map_id (r:Raw K S) : r.map id = r :=
  congrArg (fun L => of L r.val) (Layout.map_id _)
lemma Iso.map (h:Iso r s) (f:S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e,he,hv⟩ := h
  ⟨e,he.map f,hv⟩
end Raw
abbrev Raw.zero (K S:Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) 0
instance:Zero (Obj K S) := ⟨(Raw.zero K S).obj⟩
@[simp] lemma Raw.zero_obj:(Raw.zero K S).obj = 0 := rfl
lemma Raw.obj_zero:r.obj = 0 ↔ r.val = 0 := by
  rw [← zero_obj,obj_eq]
  exact ⟨fun h => h.zero rfl,fun z => .inr ⟨z,rfl⟩⟩
lemma Raw.obj_ne:r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr Raw.obj_zero
lemma Raw.exists_ne (h:r.obj ≠ 0) : ∃ i,r.val i ≠ 0 := by
  by_contra! g
  exact h (obj_zero.mpr (funext g))
lemma Raw.iso_of (h:r.obj = s.obj) (z:r.obj ≠ 0) : r.Iso s :=
  (obj_eq.mp h).resolve_right fun hz => z (obj_zero.mpr hz.1)
instance:CommMonoidWithZero (Obj K S) where
  zero_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
  mul_zero x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)
instance:Nontrivial (Obj K S) :=
  ⟨1,0,fun h => one_ne_zero (congrFun ((Raw.obj_zero (r := .one K S)).mp h) ())⟩
def Obj.map (f:S → S') : Obj K S →*₀ Obj K S' where
  map_zero' := Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun r s h => Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i => i.map f) id))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)
@[simp] lemma Raw.map_obj (f:S → S') (r:Raw K S) :
    (r.map f).obj = Obj.map f r.obj := rfl
lemma Obj.map_map (f:S → S') (g:S' → S'') (x:Obj K S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)
lemma Obj.map_id (x:Obj K S) : map id x = x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)
instance:NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))
@[simp] lemma Obj.map_eq_zero (f:S → S') (x:Obj K S) : map f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj,Raw.obj_zero,Raw.obj_zero]
lemma Raw.res_zero (r:Raw K S) (z:s.val = 0) : r.lay.Res r.val s.lay s.val := by
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay (fun _ => 0)
  simpa using Layout.res_kernel r.val ((r.lay.prod s.lay).pure_const (0:K))
lemma Raw.Rel.res (h:Rel r s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i|z
  · obtain ⟨e,a,h⟩ := i.symm
    rw [funext h]
    exact Layout.res_pull _ a
  · exact Raw.res_zero r z.2
namespace Obj
def Res:Obj K S → Obj K S → Prop :=
  Quotient.lift₂ (fun r s:Raw K S => r.lay.Res r.val s.lay s.val) (by
    intro a b c d f g
    change a.Rel c at f
    change b.Rel d at g
    exact propext ⟨fun h => (f.symm.res.trans h).trans g.res,
      fun h => (f.res.trans h).trans g.symm.res⟩)
variable {x y z a b:Obj K S}
lemma res_obj:r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl
lemma Res.refl (x:Obj K S) : x.Res x := by
  induction x using Obj.induct
  exact res_obj.mpr (Layout.res_refl _ _)
lemma Res.trans (h:x.Res y) (g:y.Res z) : x.Res z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr ((res_obj.mp h).trans (res_obj.mp g))
lemma Res.zero (x:Obj K S) : x.Res 0 := by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl
lemma Res.mul (h:x.Res y) (g:a.Res b) : (x*a).Res (y*b) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)
lemma Res.ne (h:x.Res y) (hy:y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩ := h
  exact hy (Raw.obj_zero.mpr (funext fun i => by rw [e]; simp [Raw.zero,Raw.of]))
lemma Res.pure (hx:x ≠ 0) (h:r.lay.Pure r.val) : x.Res r.obj := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq:r.val = fun j => s.val i*((s.val i)⁻¹*r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := fun _ => i) s.val (fun k _ _ _ => s.lay.refl k i)
    ((r.lay.pure_const _).mul h)
lemma Res.one (hx:x ≠ 0) : x.Res 1 :=
  Res.pure (r := .one K S) hx (Layout.pure_const _ 1)
lemma Res.map (h:x.Res y) (f:S → S') : (Obj.map f x).Res (Obj.map f y) := by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f
lemma Res.pow (h:x.Res y) (n:ℕ) : (x^n).Res (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Res.refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h
def supp (x:Obj K S) : Set S := if x = 0 then ∅ else (Quotient.out x).lay.supp
@[simp] lemma supp_zero:(0:Obj K S).supp = ∅ := if_pos rfl
lemma supp_obj (hr:r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  rw [supp,if_neg hr]
  obtain ⟨e,he,_⟩ := Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x,e.symm y,fun g => h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x,e y,fun g => h ?_⟩
    simpa using he.symm i g
lemma supp_obj_le (r:Raw K S) : r.obj.supp ⊆ r.lay.supp := by
  by_cases h:r.obj = 0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset
lemma finite_supp (x:Obj K S) : x.supp.Finite := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)
lemma supp_mul (hx:x ≠ 0) (hy:y ≠ 0) : (x*y).supp = x.supp ∪ y.supp := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj,supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx,supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩ := Raw.exists_ne hx
  obtain ⟨j,_⟩ := Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j),fun a => h a.1⟩
  · exact ⟨(i,u),(i,v),fun a => h a.2⟩
lemma supp_of_dvd (hy:y ≠ 0) (h:x ∣ y) : x.supp ⊆ y.supp := by
  obtain ⟨z,rfl⟩ := h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left
lemma supp_map (f:S → S') (x:Obj K S) : (map f x).supp = f '' x.supp := by
  by_cases h:x = 0
  · simp [h]
  · obtain ⟨r,rfl⟩ := x.exists_rep
    rw [supp_obj h, ← Raw.map_obj,supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _
lemma map_congr {f g:S → S'} (h:Set.EqOn f g x.supp) : map f x = map g x := by
  by_cases z:x = 0
  · simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L => (Raw.of L r.val).obj) (r.lay.map_congr h)
end Obj
namespace Raw
variable (K)
abbrev edge (a b:S) (X:Type) [Finite X] : Raw K S :=
  .of (.wire a b X) (wire X K)
@[simp]
lemma edge_ne (a b:S) (X:Type) [Finite X] [Nonempty X] : (edge K a b X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (Classical.arbitrary X,Classical.arbitrary X)
  simp [wire] at g
variable (a b:S) [Finite X]
lemma map_edge (f:S → S') : (edge K a b X).map f = edge K (f a) (f b) X := by
  refine congrArg (fun L => of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]
lemma edge_equiv [Finite Y] (e:X ≃ Y) :
    (edge K a b X).obj = (edge K a b Y).obj := by
  refine obj_eq.mpr (.inl ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g),fun g => congrArg e (h.2 g)⟩, ?_⟩)
  intro p
  change wire X K p = wire Y K (e p.1,e p.2)
  simp [wire]
lemma edge_pow (n:ℕ) :
    (edge K a b X).obj^n = (edge K a b (Fin n → X)).obj := by
  rw [← power_obj,obj_eq]
  refine .inl ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i,wire X K (p i) = wire _ K (fun i => (p i).1,fun i => (p i).2)
  simp [wire,Finset.prod_boole,funext_iff]
variable [Finite I]
abbrev label (f:I → S) (X:Type) [Finite X] : Raw K S :=
  .of (.shared f X) (shared I X K)
@[simp] lemma label_ne (f:I → S) (X:Type) [Finite X] [Nonempty X] :
    (label K f X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (fun _ => Classical.arbitrary X)
  simp [shared] at g
lemma map_label (g:S → S') (f:I → S) :
    (label K f X).map g = label K (g ∘ f) X := by
  refine congrArg (fun L => of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]
lemma label_pow (f:I → S) (n:ℕ) :
    (label K f X).obj^n = (label K f (Fin n → X)).obj := by
  rw [← power_obj,obj_eq]
  refine .inl ⟨Equiv.piComm (fun _ _ => X),
    fun _ _ _ h i g => funext (fun j => h j i g), ?_⟩
  intro p
  change ∏ j,shared I X K (p j) = shared I _ K (fun i j => p j i)
  simp [shared,Finset.prod_boole,funext_iff]
  exact if_congr (forall_comm.trans (forall_congr' fun _ => forall_comm)) rfl rfl
end Raw
variable {L:Type} [Field L]
abbrev Raw.base (f:K →+* L) (r:Raw K S) : Raw L S :=
  .of r.lay (fun i => f (r.val i))
lemma Raw.base_obj_zero (f:K →+* L) : (r.base f).obj = 0 ↔ r.obj = 0 := by
  rw [obj_zero,obj_zero,funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change f (r.val i) = 0 ↔ r.val i = 0
  constructor
  · exact fun h => of_not_not fun g => ((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
  · rintro h; rw [h,map_zero]
def Obj.base (f:K →+* L) : Obj K S →*₀ Obj L S where
  toFun := Quotient.lift (fun r => (r.base f).obj) (by
    intro r s h
    rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
    · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i => congrArg f (h i)⟩)
    · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
        ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
  map_zero' := (Raw.base_obj_zero (r := .zero K S) f).mpr rfl
  map_one' := show ((Raw.one K S).base f).obj = (Raw.one L S).obj from
    congrArg (fun t => (Raw.of (.subsingle S Unit) t).obj) (funext fun _ => map_one f)
  map_mul' x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    exact congrArg (fun t => (Raw.of (r.lay.prod s.lay) t).obj)
      (funext fun i => map_mul f (r.val i.1) (s.val i.2))
@[simp] lemma Raw.base_obj (f:K →+* L) : (r.base f).obj = Obj.base f r.obj := rfl
lemma Obj.Res.base {x y:Obj K S} (h:x.Res y) (f:K →+* L) :
    (Obj.base f x).Res (Obj.base f y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.base_obj, ← Raw.base_obj,Obj.res_obj]
  exact (Obj.res_obj.mp h).hom f
@[simp]
lemma Obj.base_eq_zero (f:K →+* L) (x:Obj K S) : base f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact Raw.base_obj_zero f
lemma Obj.map_base (g:S → S') (f:K →+* L) (x:Obj K S) :
    map g (base f x) = base f (map g x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y:Type} [Field K]
open Filter Topology
open scoped Pointwise
def ShortEntry (c:ℝ) (x:K) : Prop :=
  NumberField K → IsIntegral ℤ x ∧ ∀ σ:K →+* ℂ, ‖σ x‖ ≤ 2^c
def Tests (A:Set (Obj K S)) (c b:ℝ)
    [Fintype X] (L:Layout S X) (t:X → K) : Prop :=
  ∃ W:Finset (X → K),(W.card:ℝ) ≤ 2^b ∧
    (∀ w ∈ W,(Raw.of L w).obj ∈ A) ∧
    ∀ f:X → K,(∀ x,ShortEntry c (f x)) →
      (∀ w ∈ W, ∑ x,f x*w x = 0) → ∑ x,f x*t x = 0
def DualBound (A:Set (Obj K S)) (c b:ℝ) (x:Obj K S) : Prop :=
  ∀ (X) [Fintype X] (L:Layout S X) (t:X → K),
    (Raw.of L t).obj = x → Tests A c b L t
abbrev Alpha (K S:Type) [Field K] := Set (ℕ × Obj K S)
def Words (A:Alpha K S) (n:ℕ) : Set (Obj K S) :=
  {x | ∃ (I:Type) (_:Fintype I) (l:I → ℕ) (w:I → Obj K S),
    (∀ i,0 < l i) ∧ (∀ i,(l i,w i) ∈ A) ∧ ∑ i,l i = n ∧ ∏ i,w i = x}
def Packets (U:Set (Obj K S)) : Alpha K S :=
  {p | ∃ y ∈ U^p.1,y.Res p.2}
def AsymptoticSpan (x:Obj K S) (U:Set (Obj K S)) : Prop :=
  ∀ c:ℝ, ∀ ε:ℝ,0 < ε →
    ∃ A:Alpha K S,A.Finite ∧ A ⊆ Packets U ∧
      ∀ᶠ n in atTop,DualBound (Words A n) (c*n) (ε*n) (x^n)
def AsymptoticOrder (U V:Set (Obj K S)) : Prop :=
  ∀ (T) [Finite T] [Nonempty T] (f:S → T) (m:ℕ) x,
    x ∈ (Obj.map f '' U)^m → ∀ s z:Obj K T,(s*x).Res z →
    AsymptoticSpan z ({s} * (Obj.map f '' V)^m)
def Live (U:Set (Obj K S)) := ∃ x ∈ U,x ≠ 0
structure IsPrice (p:Obj K S → ℝ) : Prop where
  zero:p 0 = 0
  nonneg (x) : 0 ≤ p x
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x+p y
  res {x y} : x.Res y → p y ≤ p x
  tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V,p x ≤ p y
def Price (K S:Type) [Field K] := {p:Obj K S → ℝ // IsPrice p}
instance:CoeFun (Price K S) fun _ => Obj K S → ℝ := ⟨Subtype.val⟩
instance:TopologicalSpace (Price K S) := by unfold Price; infer_instance
namespace Price
variable (p:Price K S)
lemma ext {p q:Price K S} (h : ∀ x,p x = q x) : p = q := Subtype.ext (funext h)
lemma spec:IsPrice (p:Obj K S → ℝ) := p.2
@[simp] lemma zero:p 0 = 0 := p.spec.zero
lemma nonneg (x) : 0 ≤ p x := p.spec.nonneg x
lemma mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x+p y := p.spec.mul
lemma res {x y} : x.Res y → p y ≤ p x := p.spec.res
lemma tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V,p x ≤ p y := p.spec.tx
@[simp] lemma one:p 1 = 0 := by
  have := p.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rwa [one_mul,eq_comm,add_eq_left] at this
lemma mul_le (x y) : p (x*y) ≤ p x+p y := by
  by_cases hx:x = 0
  · simpa [hx] using p.nonneg y
  by_cases hy:y = 0
  · simpa [hy] using p.nonneg x
  exact (p.mul hx hy).le
@[simp] lemma pow (x) (n:ℕ) : p (x^n) = n*p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h:x = 0
    · simp [h]
    rw [pow_succ,p.mul (pow_ne_zero _ h) h,ih,Nat.cast_succ,add_mul,one_mul]
lemma prod {J:Type*} (s:Finset J) (f:J → Obj K S) (h : ∀ i ∈ s,f i ≠ 0) :
    p (∏ i ∈ s,f i) = ∑ i ∈ s,p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      p.mul h.1 (Finset.prod_ne_zero_iff.mpr h.2),ih h.2]
lemma prod_le {J:Type*} (s:Finset J) (f:J → Obj K S) :
    p (∏ i ∈ s,f i) ≤ ∑ i ∈ s,p (f i) := by
  by_cases h : ∏ i ∈ s,f i = 0
  · rw [h,p.zero]
    exact Finset.sum_nonneg fun _ _ => p.nonneg _
  exact (p.prod _ _ (Finset.prod_ne_zero_iff.mp h)).le
def d (a b:S) := p (Raw.edge K a b (Fin 2)).obj
def width [Finite I] (g:I → S) := p (Raw.label K g (Fin 2)).obj
def ρ (x:Obj K S) : ℝ := if x = 0 then 0 else 2^p x
lemma nonneg_ρ (x) : 0 ≤ p.ρ x := by unfold ρ; split <;> positivity
@[simp] lemma ρ_zero:p.ρ 0 = 0 := by simp [ρ]
lemma ρ_of {x} (h:x ≠ 0) : p.ρ x = 2^p x := if_neg h
@[simp] lemma ρ_mul (x y) : p.ρ (x*y) = p.ρ x*p.ρ y := by
  by_cases hx:x = 0
  · simp [hx]
  by_cases hy:y = 0
  · simp [hy]
  rw [p.ρ_of (mul_ne_zero hx hy),p.ρ_of hx,p.ρ_of hy,p.mul hx hy,
    Real.rpow_add (by norm_num:(0:ℝ)<2)]
lemma ρ_res {x y} (h:x.Res y) : p.ρ y ≤ p.ρ x := by
  by_cases hy:y = 0
  · simpa [hy] using p.nonneg_ρ x
  rw [p.ρ_of hy,p.ρ_of (h.ne hy)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (p.res h)
@[simp] lemma ρ_one:p.ρ 1 = 1 := by simp [ρ]
lemma ρ_prod {J:Type*} (s:Finset J) (f:J → Obj K S) :
    p.ρ (∏ i ∈ s,f i) = ∏ i ∈ s,p.ρ (f i) :=
  map_prod (⟨⟨p.ρ,p.ρ_one⟩,p.ρ_mul⟩ : Obj K S →* ℝ) _ _
end Price
lemma AsymptoticOrder.map {U V:Set (Obj K S)} (h:AsymptoticOrder U V) (f:S → S') :
    AsymptoticOrder (Obj.map f '' U) (Obj.map f '' V) := by
  intro T _ _ g m
  rw [Set.image_image,Set.image_image]
  have eq:_ := funext (Obj.map_map (K := K) f g)
  simp_rw [eq]
  exact h T _ m
lemma Live.map {U:Set (Obj K S)} (h:Live U) (f:S → S') : Live (Obj.map f '' U) :=
  let ⟨x,hx,z⟩ := h
  ⟨Obj.map f x,⟨_,hx,rfl⟩,by simpa using z⟩
def Price.pull (p:Price K S') (f:S → S') : Price K S :=
  ⟨fun x => p (Obj.map f x), {
    zero := by simp
    nonneg := fun _ => p.nonneg _
    mul := by
      intro x y hx hy
      rw [map_mul]
      exact p.mul (by simpa using hx) (by simpa using hy)
    res := fun h => p.res (h.map _)
    tx := by
      intro x V hf hl h
      obtain ⟨_,⟨y,hy,rfl⟩,g⟩ := p.tx (hf.image _) (hl.map f)
        (x := Obj.map f x) (by simpa using h.map f)
      exact ⟨_,hy,g⟩
  }⟩
@[simp] lemma Price.pull_apply (p:Price K S') (f:S → S') (x) :
    p.pull f x = p (Obj.map f x) := rfl
lemma Price.pull_comp (p:Price K S'') (f:S → S') (g:S' → S'') :
    p.pull (g ∘ f) = (p.pull g).pull f := by
  refine Price.ext fun x => ?_
  simp [Obj.map_map]
namespace Price
variable (p:Price K S)
@[simp] lemma d_pull (f:S' → S) (a b) : (p.pull f).d a b = p.d (f a) (f b) := by
  simp only [d,pull_apply]
  rw [← Raw.map_obj,Raw.map_edge]
@[simp] lemma width_pull [Finite I] (f:S' → S) (g:I → S') :
    (p.pull f).width g = p.width (f ∘ g) := by
  simp only [width,pull_apply]
  rw [← Raw.map_obj,Raw.map_label]
def scale (c:ℝ) (h:0 ≤ c) : Price K S :=
  ⟨fun x => c*p x, {
    zero := by simp
    nonneg := fun _ => mul_nonneg h (p.nonneg _)
    mul := by intro x y hx hy; rw [p.mul hx hy,mul_add]
    res := fun g => mul_le_mul_of_nonneg_left (p.res g) h
    tx := by
      intro x V hf hl t
      obtain ⟨y,hy,g⟩ := p.tx hf hl t
      exact ⟨_,hy,mul_le_mul_of_nonneg_left g h⟩
  }⟩
@[simp] lemma scale_apply (c h x) : p.scale c h x = c*p x := rfl
@[simp] lemma d_scale (c h a b) : (p.scale c h).d a b = c*p.d a b := rfl
@[simp] lemma width_scale [Finite I] (c h) (g:I → S) :
    (p.scale c h).width g = c*p.width g := rfl
instance:Zero (Price K S) := ⟨⟨fun _ => 0, {
  zero := rfl
  nonneg := fun _ => le_rfl
  mul := by intros; simp
  res := fun _ => le_rfl
  tx := by
    rintro x V _ ⟨y,h,_⟩ _
    exact ⟨y,h,le_rfl⟩
}⟩⟩
@[simp] lemma zero_apply (x) : (0:Price K S) x = 0 := rfl
instance:Nonempty (Price K S) := ⟨0⟩
lemma continuous_val:Continuous (fun p:Price K S => (p:Obj K S → ℝ)) :=
  continuous_subtype_val
lemma continuous_eval (x) : Continuous (fun p:Price K S => p x) :=
  (continuous_apply x).comp continuous_val
lemma continuous_of {A:Type*} [TopologicalSpace A] {f:A → Price K S}
    (h : ∀ x,Continuous (fun a => f a x)) : Continuous f :=
  IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi h)
lemma continuous_pull (f:S → S') : Continuous (fun p:Price K S' => p.pull f) :=
  continuous_of (fun _ => continuous_eval _)
lemma continuous_d (a b:S) : Continuous (fun p:Price K S => p.d a b) :=
  continuous_eval _
instance:T2Space (Price K S) := inferInstanceAs (T2Space {p:Obj K S → ℝ // IsPrice p})
lemma closed:IsClosed {p:Obj K S → ℝ | IsPrice p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  let D := {p:Obj K S → ℝ | IsPrice p}
  have aux (E:Set _) (hc:IsClosed E) (hs:D ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p:Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (continuous_apply _) continuous_const)
      (fun _ g => g.zero)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (continuous_apply _))
        (fun _ g => g.nonneg _)
    mul := fun {x y} hx hy =>
      aux {p | p (x*y) = p x+p y}
        (isClosed_eq (continuous_apply _) ((e x).add (e y)))
        (fun _ g => g.mul hx hy)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x}
        (isClosed_le (continuous_apply _) (continuous_apply _)) (fun _ g => g.res hxy)
    tx := fun {x V} hf hl t =>
      aux {p | ∃ y ∈ V,p x ≤ p y} (by
        have eq : {p:Obj K S → ℝ | ∃ y ∈ V,p x ≤ p y} =
            ⋃ y ∈ V, {p | p x ≤ p y} := by ext; simp
        rw [eq]
        exact hf.isClosed_biUnion fun y _ => isClosed_le (e x) (e y))
        (fun _ g => g.tx hf hl t)
  }
lemma compact_of (E:Set (Price K S)) (he:IsClosed E)
    (hb : ∀ x, ∃ M, ∀ p ∈ E,p x ≤ M) : IsCompact E := by
  choose M h using hb
  have emb:IsClosedEmbedding (fun p:Price K S => (p:Obj K S → ℝ)) :=
    closed.isClosedEmbedding_subtypeVal
  rw [emb.isEmbedding.isCompact_iff]
  refine (isCompact_univ_pi (fun x => isCompact_Icc (a := 0) (b := M x))).of_isClosed_subset
    (emb.isClosedMap _ he) ?_
  rintro _ ⟨p,hp,rfl⟩ x _
  exact ⟨p.nonneg _,h x _ hp⟩
end Price
structure Laws:Prop where
  splice {K S:Type} [Field K] (x:Obj K S) (V:Set (Obj K S)) (hl:Live V)
    (h : ∀ c:ℝ,0 < c → ∀ ε:ℝ,0 < ε →
      ∃ (J:ℕ),0 < J ∧
        ∃ (A:Alpha K S),A.Finite ∧
        (∀ m y,(m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c*(J*n:ℕ)) (ε*(J*n:ℕ)) (x^(J*n))) :
    AsymptoticSpan x V
  compare {K S:Type} [Field K] [Finite S] [Nonempty S]
    (U V:Set (Obj K S)) (hu:U.Finite) (hu':Live U)
    (hv:V.Finite) (hv':Live V)
    (h : ∀ (p:Price K S) x,x ∈ U → ∃ y ∈ V,p x ≤ p y) :
    AsymptoticOrder U V
  wirelaws {K S:Type} [Field K] (σ:K →+* ℂ) (p:Price K S) :
    WireGeometry.WireLaws p.d
  stretch {K S T:Type} [Field K]
    [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p:Price K S) (i:S → T) (f g:T → S)
    (hf:Function.LeftInverse f i) (hg:Function.LeftInverse g i)
    (t:ℝ) (ht:t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q:Price K T,q.pull i = p ∧
      ∀ x,q x ≤ (1-t)*p (Obj.map f x)+t*p (Obj.map g x)
  plane (K:Type) [Field K] [NumberField K] : ∃ p:Price K Plane,p.d = dist
  compact {K S:Type} [Field K] (D:S → S → ℝ) :
    IsCompact {p:Price K S | ∀ a b,p.d a b ≤ D a b}
  lift {K S:Type} [Field K] (σ:K →+* ℂ) (p:Price K S) :
    ∃ q:Price ℂ S, ∀ x,q (Obj.base σ x) = p x
  profile (p:Price ℂ Plane) :
    ∃ v:Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L:Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj
  summation {K S:Type} [Field K] (p:Price K S)
    {X I J:Type} [Finite X] [Finite I] [Fintype J] [Nonempty J]
    (L:Layout S X) (t:J → X → K)
    (g:I → S) (h:L.supp ⊆ Set.range g) :
    ∃ j,p (Raw.of L (∑ j,t j)).obj ≤ p (Raw.of L (t j)).obj+p.width g*bits J
  wire {K S:Type} [Field K] (p:Price K S)
    (a b:S) (X:Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b*bits X
  label {K S:Type} [Field K] (p:Price K S)
    {I:Type} [Finite I] (g:I → S)
    (X:Type) [Finite X] [Nonempty X] :
    p (Raw.label K g X).obj = p.width g*bits X
  width_mono {K S:Type} [Field K] (p:Price K S)
    {I J:Type} [Finite I] [Finite J] (f:I → S) (g:J → S)
    (h:Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g
  d_width {K S:Type} [Field K] (p:Price K S)
    {I:Type} [Finite I] (g:I → S) (i j:I) :
    p.d (g i) (g j) ≤ p.width g
  width_star {K S:Type} [Field K] (p:Price K S)
    {I:Type} [Fintype I] (g:I → S) (a:S) :
    p.width g ≤ ∑ i,p.d a (g i)
  cost {K S:Type} [Field K] (p:Price K S)
    (r:Raw K S) {I:Type} [Finite I] (g:I → S) (h:r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g*bits r.X
  colocate {K S T:Type} [Field K] (p:Price K T)
    (x:Obj K S) (a:T) : p (Obj.map (fun _ => a) x) = 0
  move {K S T:Type} [Field K] (p:Price K T)
    (r:Raw K S) (s:Finset S) (hs:r.lay.supp ⊆ s) (f g:S → T) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj)+(∑ i ∈ s,p.d (f i) (g i))*bits r.X
section
variable [Fact Laws]
lemma buy_of_prices [Finite S] [Nonempty S] (x:Obj K S)
    (V:Set (Obj K S)) (hV:V.Finite) (hl:Live V)
    (h : ∀ p:Price K S, ∃ y ∈ V,p x ≤ p y) :
    AsymptoticSpan x V := by
  have t := Laws.compare Fact.out ({x,1} : Set (Obj K S)) V
    ((Set.finite_singleton _).insert _) ⟨1,by simp,one_ne_zero⟩ hV hl
    (by
      rintro p _ (rfl | rfl)
      · exact h p
      · obtain ⟨y,hy,_⟩ := hl
        exact ⟨y,hy,p.one.le.trans (p.nonneg y)⟩)
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  specialize t S id 1 x
  rw [e,Set.image_id,pow_one] at t
  specialize t (by simp) 1 x (by rw [one_mul]; exact Obj.Res.refl _)
  simpa using t
end
namespace Price
variable (p:Price K S)
lemma d_nonneg (a b) : 0 ≤ p.d a b := p.nonneg _
lemma width_nonneg [Finite I] (g:I → S) : 0 ≤ p.width g := p.nonneg _
end Price
section
variable [Fact Laws]
namespace Price
variable (p:Price K S)
lemma add_le [Finite X] (L:Layout S X) (t u:X → K)
    {I} [Finite I] (g:I → S) (h:L.supp ⊆ Set.range g) :
    p (Raw.of L (t+u)).obj ≤ max (p (Raw.of L t).obj) (p (Raw.of L u).obj)+p.width g := by
  obtain ⟨j,b⟩ := Laws.summation Fact.out p L (fun b:Bool => if b then t else u) g h
  have e:bits Bool = 1 := by norm_num [bits]
  rw [e,mul_one] at b
  simp only [Fintype.sum_bool, ↓reduceIte,Bool.false_eq_true] at b
  apply b.trans
  split
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _
end Price
lemma obj_motion [Fintype S] (x:Obj K S) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ {T} (p:Price K T) (f g:S → T),
      p (Obj.map f x) ≤ p (Obj.map g x)+(∑ i,p.d (f i) (g i))*C := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨bits r.X,bits_nonneg _,fun p => Laws.move Fact.out _ r _ (by simp)⟩
end
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X:Type} [Field K]
section ShortEntry
variable {x y:K} {a b:ℝ}
lemma ShortEntry.mono (h:ShortEntry a x) (g:a ≤ b) : ShortEntry b x :=
  fun k => ⟨(h k).1,fun σ => ((h k).2 σ).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩
lemma ShortEntry.mul (h:ShortEntry a x) (g:ShortEntry b y) : ShortEntry (a+b) (x*y) :=
  fun k => ⟨(h k).1.mul (g k).1,fun σ => by
    rw [map_mul,norm_mul,Real.rpow_add (by norm_num:(0:ℝ)<2)]
    exact mul_le_mul ((h k).2 σ) ((g k).2 σ) (norm_nonneg _) (by positivity)⟩
lemma ShortEntry.one:ShortEntry 0 (1:K) := fun _ => ⟨isIntegral_one,by simp⟩
lemma ShortEntry.zero (a) : ShortEntry a (0:K) :=
  fun _ => ⟨isIntegral_zero,fun _ => by simp only [map_zero,norm_zero]; positivity⟩
lemma ShortEntry.int (n:ℤ) (h : |(n:ℝ)| ≤ 2^a) : ShortEntry a (n:K) :=
  fun _ => ⟨isIntegral_intCast _,fun _ => by simpa using h⟩
lemma ShortEntry.sum [Fintype I] (f:I → K) (h : ∀ i,ShortEntry a (f i)) :
    ShortEntry (bits I+a) (∑ i,f i) := by
  intro k
  refine ⟨IsIntegral.sum _ (fun i _ => (h i k).1),fun σ => ?_⟩
  rw [map_sum,Real.rpow_add (by norm_num:(0:ℝ)<2)]
  calc
    _ ≤ ∑ _:I,(2:ℝ)^a :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i k).2 σ)
    _ = _*_ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits I) (by positivity)
end ShortEntry
section DualBound
variable {A B:Set (Obj K S)} {c b c' b':ℝ}
variable {x:Obj K S}
lemma DualBound.tests (h:DualBound A c b x) (r:Raw K S) [Fintype r.X]
    (he:r.obj = x) : Tests A c b r.lay r.val :=
  h _ _ _ he
lemma Tests.zero (A:Set (Obj K S)) (c b:ℝ) [Fintype X] (L:Layout S X) :
    Tests A c b L (0:X → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num:(0:ℝ)≤2) b,by simp,by simp⟩
lemma DualBound.zero (A:Set (Obj K S)) (c b:ℝ) : DualBound A c b 0 := by
  intro X _ L t e
  have:t = 0 := Raw.obj_zero.mp e
  rw [this]
  exact Tests.zero ..
lemma Tests.of_family {J:Type*} [Fintype X] {L:Layout S X} {t:X → K}
    (u:Finset J) (w:J → X → K)
    (hb:(u.card:ℝ) ≤ 2^b)
    (hw : ∀ i ∈ u,(Raw.of L (w i)).obj ∈ A)
    (h : ∀ f:X → K,(∀ x,ShortEntry c (f x)) →
      (∀ i ∈ u, ∑ x,f x*w i x = 0) → ∑ x,f x*t x = 0) :
    Tests A c b L t := by
  refine ⟨u.image w,(Nat.cast_le.mpr Finset.card_image_le).trans hb,
    ?_,fun f ht g => h f ht fun _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact hw _ hi
lemma Tests.ticket [Fintype X] {L:Layout S X} {t:X → K}
    (h:Tests A c b L t) : DualBound A c b (Raw.of L t).obj := by
  intro Y fy M s he
  by_cases z:(Raw.of M s).obj = 0
  · exact DualBound.zero A c b _ M s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Y ≃ X at e
  change M.Local L e at hl
  change ∀ y,s y = t (e y) at hv
  obtain ⟨W,hb,hw,h⟩ := h
  refine Tests.of_family W (fun w y => w (e y)) hb ?_ ?_
  · intro w hwi
    have eq:(Raw.of M (fun y => w (e y))).obj = (Raw.of L w).obj :=
      Raw.obj_eq.mpr (.inl ⟨e,hl,fun _ => rfl⟩)
    rw [eq]
    exact hw _ hwi
  · intro f ht g
    simp_rw [hv]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine h _ (fun _ => ht _) ?_
    intro w hwi
    rw [← e.sum_comp]
    simpa using g _ hwi
lemma DualBound.refl (h:x ∈ A) (c:ℝ) : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],fun _ _ g => g _ (by simp)⟩
lemma DualBound.mono (h:DualBound A c b x)
    (hab:A ⊆ B) (hc:c' ≤ c) (hb:b ≤ b') :
    DualBound B c' b' x := by
  intro X _ L t e
  obtain ⟨W,hw,hA,g⟩ := h _ _ _ e
  exact ⟨W,hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),
    fun _ hw => hab (hA _ hw),fun f ht => g f (fun x => (ht x).mono hc)⟩
lemma DualBound.prune (h:DualBound A c b x)
    (g : ∀ y ∈ A,y ≠ 0 → y.supp ⊆ x.supp → y ∈ B) :
    DualBound B c b x := by
  by_cases z:x = 0
  · exact z.symm ▸ DualBound.zero B c b
  intro X _ L t e
  obtain ⟨W,hw,hA,h⟩ := h _ _ _ e
  refine ⟨W.filter (· ≠ 0),
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hw,
    ?_,fun f ht r => h f ht ?_⟩
  · intro w hwi
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
    refine g _ (hA _ hm) (Raw.obj_ne.mpr hz) ?_
    subst x
    rw [Obj.supp_obj z]
    exact Obj.supp_obj_le _
  · intro w hm
    by_cases hz:w = 0
    · simp [hz]
    · exact r w (Finset.mem_filter.mpr ⟨hm,hz⟩)
lemma Tests.mono [Fintype X] {L:Layout S X} {t:X → K}
    (h:Tests A c b L t) (hab:A ⊆ B) (hc:c' ≤ c) (hb:b ≤ b') :
    Tests B c' b' L t :=
  (h.ticket.mono hab hc hb) _ _ _ rfl
lemma Tests.trans [Fintype X] {L:Layout S X} {t:X → K}
    (h:Tests A c b L t)
    (g : ∀ w,(Raw.of L w).obj ∈ A → Tests B c b' L w) :
    Tests B c (b+b') L t := by
  obtain ⟨W,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun w:W => g w (hA w w.prop)
  refine ⟨Finset.univ.biUnion W',?_, ?_,fun f ht r => h f ht ?_⟩
  · rw [Real.rpow_add (by norm_num:(0:ℝ)<2)]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun w _ => hw' w)).trans ?_
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (by norm_num:(0:ℝ) ≤ 2) b')
  · intro z hz
    obtain ⟨w,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hB w _ h
  · intro w hm
    exact hg ⟨w,hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩)
lemma DualBound.trans (h:DualBound A c b x)
    (g : ∀ y ∈ A,DualBound B c b' y) :
    DualBound B c (b+b') x := by
  intro X _ L t e
  exact (h _ _ _ e).trans fun _ hw => g _ hw _ _ _ rfl
lemma Tests.of_sum {I:Type*} [Fintype X] (L:Layout S X) (t:X → K)
    (u:Finset I) (w:I → X → K) (d:I → K)
    (hb:(u.card:ℝ) ≤ 2^b)
    (e : ∀ i,t i = ∑ j ∈ u,d j*w j i)
    (h : ∀ j ∈ u,(Raw.of L (w j)).obj ∈ A) :
    Tests A c b L t := by
  refine Tests.of_family u w hb h ?_
  intro f _ g
  simp only [e,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (f _) (d j)]
  rw [← Finset.mul_sum,g _ hj,mul_zero]
end DualBound
section
variable {A B:Alpha K S} {x y:Obj K S} {m n:ℕ}
lemma word_single (h:(m,x) ∈ A) (hm:0 < m) : x ∈ Words A m :=
  ⟨Unit,inferInstance,fun _ => m,fun _ => x,fun _ => hm,fun _ => h,by simp,by simp⟩
lemma word_mul (h:x ∈ Words A m) (g:y ∈ Words A n) :
    x*y ∈ Words A (m+n) := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  obtain ⟨J,_,l',w',hl',hw',rfl,rfl⟩ := g
  exact ⟨I ⊕ J,inferInstance,Sum.elim l l',Sum.elim w w',
    Sum.rec hl hl',Sum.rec hw hw',by simp,by simp⟩
lemma word_one:(1:Obj K S) ∈ Words A 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩
lemma words_mul (A:Alpha K S) (m n:ℕ) :
    Words A m*Words A n ⊆ Words A (m+n) := by
  rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g
lemma words_mono (h:A ⊆ B) : Words A n ⊆ Words B n :=
  fun _ ⟨I,_,l,w,hl,hw,h1,h2⟩ =>
    ⟨I,inferInstance,l,w,hl,fun i => h (hw i),h1,h2⟩
lemma word_induction {p:ℕ → Obj K S → Prop} (h:x ∈ Words A n)
    (one:p 0 1)
    (atom : ∀ m x,0 < m → (m,x) ∈ A → p m x)
    (mul : ∀ m x n y,p m x → p n y → p (m+n) (x*y)) : p n x := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  generalize (Finset.univ:Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact mul _ _ _ _ (atom _ _ (hl i) (hw i)) ih
def Alpha.generators (A:Alpha K S) : Set (Multiplicative ℕ × Obj K S) :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})
lemma Alpha.generators_finite (h:A.Finite) : A.generators.Finite :=
  (h.inter_of_left _).image _
lemma words_iff :
    x ∈ Words A m ↔ (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators := by
  constructor
  · intro h
    refine word_induction (p := fun m x => (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators) h ?_ ?_ ?_
    · exact Submonoid.one_mem _
    · exact fun i x hi hx => Submonoid.subset_closure ⟨(i,x),⟨hx,hi⟩,rfl⟩
    · exact fun _ _ _ _ h g => Submonoid.mul_mem _ h g
  · intro h
    refine Submonoid.closure_induction (motive := fun i _ => i.2 ∈ Words A i.1.toAdd) ?_ ?_ ?_ h
    · rintro _ ⟨⟨i,x⟩,⟨hx,hi⟩,rfl⟩
      exact word_single hx hi
    · exact word_one
    · exact fun _ _ _ _ h g => word_mul h g
lemma words_zero (A:Alpha K S) : Words A 0 = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr word_one)
  rintro x ⟨I,_,l,w,hl,_,h,rfl⟩
  have:IsEmpty I :=
    ⟨fun i => (hl i).ne' (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)|>.mp h i (Finset.mem_univ _))⟩
  simp
lemma words_empty (hm:0 < m) : Words (∅ : Alpha K S) m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨I,_,l,w,_,hw,rfl,rfl⟩
  have:IsEmpty I := ⟨hw⟩
  simp at hm
lemma word_union (h:x ∈ Words (A ∪ B) m) :
    ∃ i j,i+j=m ∧ x ∈ Words A i*Words B j := by
  refine word_induction (p := fun m x => ∃ i j,i+j=m ∧ x ∈ Words A i*Words B j) h ?_ ?_ ?_
  · exact ⟨_,_,zero_add _,_,word_one,_,word_one,one_mul _⟩
  · rintro n x hn (g|g)
    · exact ⟨_,_,add_zero _,_,word_single g hn,_,word_one,mul_one _⟩
    · exact ⟨_,_,zero_add _,_,word_one,_,word_single g hn,one_mul _⟩
  · rintro _ _ _ _ ⟨i,j,rfl,a,ha,b,hb,rfl⟩ ⟨k,l,rfl,c,hc,d,hd,rfl⟩
    exact ⟨i+k,j+l,add_add_add_comm ..,_,word_mul ha hc,_,word_mul hb hd,mul_mul_mul_comm ..⟩
lemma word_singleton (h:x ∈ Words {(n,y)} m) :
    ∃ k ≤ m,m = n*k ∧ x = y^k := by
  refine word_induction (p := fun m x => ∃ k ≤ m,m = n*k ∧ x = y^k) h ?_ ?_ ?_
  · exact ⟨0,le_rfl,(mul_zero _).symm,(pow_zero _).symm⟩
  · intro m x hm hx
    have e := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
    rw [e.1,e.2]
    exact ⟨1,e.1 ▸ hm,(mul_one _).symm,(pow_one _).symm⟩
  · rintro _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
    exact ⟨i+j,Nat.add_le_add hi hj,(mul_add ..).symm,(pow_add ..).symm⟩
lemma Packets.mono {U V:Set (Obj K S)} (h:U ⊆ V) : Packets U ⊆ Packets V :=
  fun _ ⟨x,hx,g⟩ => ⟨x,Set.pow_subset_pow_left h hx,g⟩
end
section
def Raw.Light (r:Raw K S) (c:ℝ) : Prop :=
  ∃ d:K,d ≠ 0 ∧ ∀ i,ShortEntry (c - bits r.X) (d*r.val i)
def Obj.Light (x:Obj K S) (c:ℝ) : Prop :=
  ∃ r:Raw K S,r.obj = x ∧ r.Light c
variable {x y:Obj K S} {a b c:ℝ}
lemma Obj.light_obj {r:Raw K S} : r.obj.Light c ↔ r.Light c := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,d,hd,h⟩
  refine ⟨d,hd,fun i => ?_⟩
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  · rw [bits_congr f,hv]
    exact h _
  · rw [z,Pi.zero_apply,mul_zero]
    exact ShortEntry.zero _
lemma Obj.Light.mono (h:x.Light a) (hab:a ≤ b) : x.Light b :=
  let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,fun i => (g i).mono (by gcongr)⟩
lemma Obj.Light.one:(1:Obj K S).Light 0 :=
  ⟨Raw.one K S,rfl,1,one_ne_zero,fun _ => by
    change ShortEntry (0 - bits Unit) (1*(1:K))
    rw [bits_subsingleton,sub_zero,one_mul]
    exact ShortEntry.one⟩
lemma Obj.Light.mul (h:x.Light a) (g:y.Light b) : (x*y).Light (a+b) := by
  obtain ⟨r,rfl,d,hd,u⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  refine ⟨r.prod s,rfl,d*e,mul_ne_zero hd he,?_⟩
  rintro ⟨i,j⟩
  have:Nonempty r.X := ⟨i⟩
  have:Nonempty s.X := ⟨j⟩
  change ShortEntry (a+b - bits (r.X × s.X)) ((d*e)*(r.val i*s.val j))
  rw [bits_prod,add_sub_add_comm,mul_mul_mul_comm]
  exact (u i).mul (v j)
lemma Obj.Light.pow (h:x.Light a) (n:ℕ) : (x^n).Light (a*n) := by
  induction n with
  | zero => simpa using (Obj.Light.one (K:=K) (S:=S))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
open NumberField in
lemma Obj.exists_light (x:Obj K S) : ∃ a:ℝ,0 ≤ a ∧ x.Light a := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases k:NumberField K
  swap
  · exact ⟨0,le_rfl,r,rfl,1,one_ne_zero,fun _ h => (k h).elim⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) r.val
  let D := algebraMap (𝓞 K) K d.val
  have hd:D ≠ 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).not.mpr (nonZeroDivisors.ne_zero d.prop)
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun j:r.X × (K →+* ℂ) => ‖j.2 (D*r.val j.1)‖)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num:(1:ℝ)<2)
  refine ⟨n+bits r.X,add_nonneg (by positivity) (bits_nonneg _),r,rfl,D,hd, ?_⟩
  intro i
  rw [add_sub_cancel_right]
  refine fun _ => ⟨?_,fun σ => ?_⟩
  · obtain ⟨z,hz⟩ := h i
    rw [Algebra.smul_def] at hz
    exact hz ▸ z.prop
  · rw [Real.rpow_natCast]
    exact (hC (Set.mem_range_self (i,σ))).trans hn.le
private lemma pierce [Fintype X] (t:X → K) (W:Finset (X → K))
    (h : ∀ f:X → K,(∀ x,ShortEntry (c+a) (f x)) →
      (∀ w ∈ W, ∑ x,f x*w x = 0) → ∑ x,f x*t x = 0)
    (r:Raw K S) [Fintype r.X] (hr:r.obj.Light a)
    (f:X → r.X → K) (hf : ∀ i j,ShortEntry c (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j,f i j*(w i*r.val j) = 0) :
    ∑ i, ∑ j,f i j*(t i*r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let F i := ∑ j,f i j*(d*r.val j)
  have eq (w:X → K) : ∑ i,F i*w i =
      d * ∑ i, ∑ j,f i j*(w i*r.val j) := by
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (mul_eq_zero.mp (show d*_ = 0 from ?_)).resolve_left hd
  rw [← eq]
  refine h F (fun i => ?_) (fun w hm => by rw [eq,hw _ hm,mul_zero])
  exact (ShortEntry.sum _ (fun j => (hf i j).mul (g j))).mono (by linarith)
lemma DualBound.mul {A B:Set (Obj K S)} {p q:ℝ}
    (h:DualBound A (c+a) p x) (g:DualBound B (c+b) q y)
    (ha:y.Light a) (hb : ∀ z ∈ A,z.Light b) :
    DualBound (A*B) c (p+q) (x*y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := h.tests r rfl
  obtain ⟨V,hv,hn,G⟩ := g.tests s rfl
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ V) (fun w => tmul w.1 w.2) ?_ ?_ ?_)
  · rw [Finset.card_product,Nat.cast_mul,Real.rpow_add (by norm_num:(0:ℝ)<2)]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
    exact Set.mul_mem_mul (hm _ hu) (hn _ hv)
  · intro f hf hw
    rw [Fintype.sum_prod_type]
    refine pierce _ _ H s ha (fun i j => f (i,j)) (fun _ _ => hf _) ?_
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [mul_comm (u _) (s.val _)]
    refine pierce _ _ G (Raw.of r.lay u) (hb _ (hm _ hu))
      (fun j i => f (i,j)) (fun _ _ => hf _) ?_
    intro v hv
    have eq := hw (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    rw [Fintype.sum_prod_type] at eq
    rw [Finset.sum_comm]
    simp_rw [mul_comm (v _) _]
    exact eq
lemma words_light {A:Alpha K S} (h:A.Finite) :
    ∃ R:ℝ,0 ≤ R ∧ ∀ n, ∀ x ∈ Words A n,x.Light (R*n) := by
  choose a _ ha using Obj.exists_light (K:=K) (S:=S)
  obtain ⟨C,hC⟩ := (h.image (fun p => a p.2)).bddAbove
  let R := max 0 C
  have hR:0 ≤ R := le_max_left ..
  refine ⟨R,hR,fun n x g => ?_⟩
  refine word_induction (p := fun m x => x.Light (R*m)) g ?_ ?_ ?_
  · simpa using (Obj.Light.one (K:=K) (S:=S))
  · intro m x hm hx
    exact (ha x).mono (((hC ⟨(m,x),hx,rfl⟩).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hR (by exact_mod_cast hm)))
  · intro _ _ _ _ a b
    rw [Nat.cast_add,mul_add]
    exact a.mul b
end
def Single (A:Alpha K S) (m:ℕ) (x:Obj K S) (p:ℝ) : Prop :=
  ∃ D:Alpha K S,D.Finite ∧ D ⊆ A ∧ ∀ c,DualBound (Words D m) c p x
def Complete (A:Alpha K S) : Prop :=
  ∀ m,0 < m → ∀ x, ∃ p,0 ≤ p ∧ Single A m x p
namespace Single
variable {A B:Alpha K S} {m n:ℕ} {x y:Obj K S} {p q:ℝ}
lemma mono (h:Single A m x p) (g:A ⊆ B) (l:p ≤ q) : Single B m x q :=
  let ⟨D,f,s,t⟩ := h
  ⟨D,f,s.trans g,fun c => (t c).mono (by rfl) le_rfl l⟩
lemma zero (A:Alpha K S) (m:ℕ) (p:ℝ) : Single A m 0 p :=
  ⟨∅,Set.finite_empty,Set.empty_subset _,fun _ => DualBound.zero _ _ _⟩
lemma atom (h:(m,x) ∈ A) (hm:0 < m) : Single A m x 0 :=
  ⟨{(m,x)},Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    DualBound.refl (word_single rfl hm)⟩
lemma powers (h:Single A m x p) :
    ∃ D:Alpha K S,D.Finite ∧ D ⊆ A ∧
      ∀ n c,DualBound (Words D (m*n)) c (p*n) (x^n) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨_,_,ha⟩ := x.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D,f,s,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Nat.cast_zero,mul_zero]
    exact DualBound.refl word_one
  | succ n ih =>
    intro c
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact ((ih _).mul (t _) ha (hb _)).mono (words_mul ..) le_rfl le_rfl
lemma of_finite {U:Set (Obj K S)}
    (hf:U.Finite) (h : ∀ c,DualBound U c p x)
    (g : ∀ z ∈ U,Single A m z q) :
    Single A m x (p+q) := by
  choose D f s t using fun i:U => g i i.prop
  let:Finite U := hf
  refine ⟨⋃ i,D i,Set.finite_iUnion f,Set.iUnion_subset s,fun c =>
    (h c).trans fun z hz =>
      (t ⟨z,hz⟩ c).mono (words_mono (Set.subset_iUnion _ _)) le_rfl le_rfl⟩
lemma of_sum [Finite X] (L:Layout S X) (t:X → K)
    [Fintype I] (w:I → X → K) (d:I → K)
    (e : ∀ i,t i = ∑ j,d j*w j i)
    (h : ∀ j,Single A m (Raw.of L (w j)).obj q) :
    Single A m (Raw.of L t).obj (bits I+q) := by
  let := Fintype.ofFinite X
  exact of_finite (Set.finite_range (fun j => (Raw.of L (w j)).obj)) (fun c =>
    Tests.ticket (Tests.of_sum L t Finset.univ w d (by simpa using card_le_rpow_bits I)
      e (fun j _ => Set.mem_range_self j))) (by rintro _ ⟨j,rfl⟩; exact h j)
end Single
lemma complete_of_basis {A:Alpha K S}
    (h : ∀ m,0 < m → ∀ {X} [Finite X] (L:Layout S X) i,
      ∃ d:K,d ≠ 0 ∧ (m,(Raw.of L (fun j => if j = i then d else 0)).obj) ∈ A) :
    Complete A := by
  intro m hm x
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  choose d hd hmem using h m hm r.lay
  refine ⟨bits r.X+0,add_nonneg (bits_nonneg _) le_rfl,
    Single.of_sum r.lay r.val _ (fun i => r.val i/d i) ?_
      (fun i => Single.atom (hmem i) hm)⟩
  intro i
  simp [hd]
lemma Live.complete {V:Set (Obj K S)} (h:Live V) :
    Complete (Packets V) := by
  obtain ⟨x,hx,z⟩ := h
  refine complete_of_basis ?_
  intro m _ X _ L i
  exact ⟨1,one_ne_zero,x^m,Set.pow_mem_pow hx,
    Obj.Res.pure (pow_ne_zero _ z)
      (Layout.pure_eq (M := L) L.local_id (fun _ _ _ _ => L.refl _ _))⟩
lemma Obj.leftInverse_map {f:S → S'} {g:S' → S}
    (h:Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) (Obj.map f) :=
  fun x => by rw [Obj.map_map,h.id,Obj.map_id]
def Alpha.pre (A:Alpha K S') (f:S → S') : Alpha K S :=
  {p | (p.1,Obj.map f p.2) ∈ A}
lemma Alpha.finite_pre {A:Alpha K S'} {f:S → S'} {g:S' → S}
    (ha:A.Finite) (h:Function.LeftInverse g f) : (A.pre f).Finite := by
  refine (ha.image (fun p => (p.1,Obj.map g p.2))).subset ?_
  rintro ⟨n,x⟩ hx
  exact ⟨(n,Obj.map f x),hx,Prod.ext rfl (Obj.leftInverse_map h _)⟩
lemma word_unmap {f:S → S'} {g:S' → S}
    (h:Function.LeftInverse g f)
    {x:Obj K S} (hx:x ≠ 0) {A:Alpha K S'} {m:ℕ}
    (w:Obj.map f x ∈ Words A m) : x ∈ Words (A.pre f) m := by
  obtain ⟨I,_,l,o,hl,ho,len,e⟩ := w
  refine ⟨I,inferInstance,l,fun i => Obj.map g (o i),hl,?_,len,
    by rw [← map_prod,e]; exact Obj.leftInverse_map h _⟩
  intro i
  have sup:(o i).supp ⊆ (Obj.map f x).supp :=
    Obj.supp_of_dvd (by simpa using hx)
      (by rw [← e]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  rw [Obj.supp_map] at sup
  have fi:Set.EqOn (f ∘ g) id (o i).supp := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := sup ha
    exact congrArg f (h _)
  change (l i,Obj.map f (Obj.map g (o i))) ∈ A
  rw [Obj.map_map,Obj.map_congr fi,Obj.map_id]
  exact ho _
lemma DualBound.unmap {A:Set (Obj K S')} {B:Set (Obj K S)}
    {x:Obj K S} {f:S → S'} {c b:ℝ}
    (t:DualBound A c b (Obj.map f x))
    (g : ∀ y:Obj K S,y ≠ 0 → Obj.map f y ∈ A → y ∈ B) :
    DualBound B c b x := by
  let D := {y | Obj.map f y ∈ A}
  have u:DualBound D c b x :=
    fun _ _ L w e => t _ (L.map f) w (congrArg (Obj.map f) e)
  exact u.prune fun y h z _ => g y z h
lemma DualBound.word_unmap {f:S → S'} {g:S' → S}
    (h:Function.LeftInverse g f)
    {x:Obj K S} {A:Alpha K S'} {m:ℕ} {c b:ℝ}
    (t:DualBound (Words A m) c b (Obj.map f x)) :
    DualBound (Words (A.pre f) m) c b x :=
  t.unmap (fun _ z => TensorPrice.word_unmap h z)
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X:Type} [Field K]
variable {A B C:Alpha K S} {r:ℝ} {m:ℕ} {x:Obj K S}
def Rate (A:Alpha K S) (m:ℕ) (x:Obj K S) (r:ℝ) : Prop :=
  ∀ c:ℝ,0 < c → ∀ ε:ℝ,0 < ε →
    ∃ D:Alpha K S,D.Finite ∧ D ⊆ A ∧
      ∀ᶠ n in atTop,
        DualBound (Words D (m*n)) (c*(m*n:ℕ)) ((r+ε)*(m*n:ℕ)) (x^n)
def Elastic (A B:Alpha K S) (r:ℝ) : Prop :=
  ∀ c:ℝ,0 < c → ∀ ε:ℝ,0 < ε →
    ∃ D:Alpha K S,D.Finite ∧ D ⊆ A ∧
      ∀ᶠ N:ℕ in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
        DualBound (Words D n) (c*N) (r*n+ε*N) x
lemma Elastic.empty (A:Alpha K S) (r:ℝ) : Elastic A ∅ r := by
  intro c _ ε he
  refine ⟨∅,Set.finite_empty,Set.empty_subset _,Eventually.of_forall ?_⟩
  intro N n _ x h
  cases n with
  | succ n =>
    rw [words_empty (Nat.succ_pos _)] at h
    exact h.elim
  | zero =>
    simp only [words_zero,Set.mem_singleton_iff] at h
    subst x
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact (DualBound.refl word_one _).mono Set.Subset.rfl le_rfl (by positivity)
lemma Elastic.union (h:Elastic A B r) (g:Elastic A C r) (hf:C.Finite) :
    Elastic A (B ∪ C) r := by
  obtain ⟨a,ha,light⟩ := words_light hf
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h (c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,hb,l⟩ := words_light fd
  obtain ⟨E,fe,se,u⟩ := g (c+b) (by positivity) (ε/2) (by positivity)
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [t,u] with N t u
  intro n hn x hx
  obtain ⟨i,j,rfl,y,hy,z,hz,rfl⟩ := word_union hx
  have hi:i ≤ N := by omega
  have hj:j ≤ N := by omega
  specialize t i hi y hy
  specialize u j hj z hz
  rw [add_mul] at t u
  refine (t.mul u ((light _ _ hz).mono (by gcongr))
    (fun _ h => (l _ _ h).mono (by gcongr))).mono ?_ le_rfl ?_
  · rintro _ ⟨_,p,_,q,rfl⟩
    exact word_mul (words_mono Set.subset_union_left p)
      (words_mono Set.subset_union_right q)
  · rw [Nat.cast_add]
    apply le_of_eq; ring
lemma Rate.elastic (h:Rate A m x r) (hc:Complete A)
    (hm:0 < m) (hr:0 ≤ r) : Elastic A {(m,x)} r := by
  intro c hpos ε he
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,e⟩ := u.powers
  obtain ⟨M,hM⟩ := exists_nat_gt (p/ε)
  rw [div_lt_iff₀ he,mul_comm _ ε] at hM
  have hMp:0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; linarith)
  obtain ⟨D,fd,sd,d⟩ := h (c*M) (by positivity) ε he
  obtain ⟨N₀,d'⟩ := eventually_atTop.1 d
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (M*N₀)] with N hN
  intro n hn y hy
  obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hy
  rcases le_total (M*k) N with z|z
  · refine (e k _).mono (words_mono Set.subset_union_right) le_rfl ?_
    calc
      _ ≤ ε*M*k := by gcongr
      _ = ε*(M*k:ℕ) := by push_cast; ring
      _ ≤ ε*N := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have big := Nat.le_of_mul_le_mul_left (hN.trans z) hMp
    refine (d' k big).mono (words_mono Set.subset_union_left) ?_ ?_
    · rw [mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (z.trans (Nat.mul_le_mul_left _ hk))) hpos.le
    · rw [add_mul]
      gcongr
lemma elastic_of (hc:Complete A) (hr:0 ≤ r)
    (hf:B.Finite) (h : ∀ m x,(m,x) ∈ B → 0 < m → Rate A m x r) :
    Elastic A B r := by
  induction B,hf using Set.Finite.induction_on with
  | empty => exact Elastic.empty A r
  | @insert p B _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih (fun m y hy => h m y (Set.mem_insert_of_mem _ hy))
    rcases Nat.eq_zero_or_pos m with z|hm
    · subst m
      intro c hc ε he
      obtain ⟨D,f,s,t⟩ := ih c hc ε he
      refine ⟨D,f,s,?_⟩
      filter_upwards [t] with N t
      rintro n hn y ⟨I,fi,l,w,hl,hw,rfl,rfl⟩
      refine t _ hn _ ⟨I,fi,l,w,hl,fun i => ?_,rfl,rfl⟩
      rcases hw i with e|e
      · exact ((hl i).ne' (Prod.mk.inj e).1).elim
      · exact e
    · rw [← Set.singleton_union]
      exact ((h _ _ (Set.mem_insert _ _) hm).elastic hc hm hr).union ih hf
lemma rate_multiples (hc:Complete A) (hm:0 < m)
    (h : ∀ c:ℝ,0 < c → ∀ ε:ℝ,0 < ε →
      ∃ J:ℕ,0 < J ∧ ∃ D:Alpha K S,D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D (m*(J*n))) (c*(m*(J*n) : ℕ)) (ε*(m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨J,hJ,D,fd,sd,t⟩ := h (2*c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  obtain ⟨M,hM⟩ := exists_nat_gt ((p*J)/(ε/2))
  rw [div_lt_iff₀ (by positivity:0 < ε/2),mul_comm _ (ε/2)] at hM
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (n₀*J),eventually_ge_atTop J,eventually_ge_atTop M]
    with N hn hn' hm'
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ :
      ∃ n i,N = J*n+i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨N/J,N%J,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ hJ,
      (Nat.le_div_iff_mul_le hJ).mpr hn,Nat.div_pos hn' hJ⟩
  subst N
  let L := m*(J*n+i)
  have bound:i ≤ J*n := le_trans hi.le (Nat.le_mul_of_pos_right _ hpos)
  rw [pow_add,zero_add]
  have prec :
      c*L+a*i ≤ (2*c+a)*(m*(J*n) : ℕ) := by
    rw [add_mul]
    apply add_le_add
    · have g:L ≤ 2*(m*(J*n)) := by
        rw [two_mul, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
      rw [mul_comm 2 c,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact_mod_cast g
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (bound.trans (Nat.le_mul_of_pos_left _ hm))) ha
  refine (((t' n hmin).mono Set.Subset.rfl prec le_rfl).mul (v i _)
    (la.pow i) (lb _)).mono ?_ le_rfl ?_
  · rw [Nat.mul_add]
    rintro _ ⟨_,g,_,k,rfl⟩
    exact word_mul (words_mono Set.subset_union_left g)
      (words_mono Set.subset_union_right k)
  · calc
      _ ≤ ε/2*L+ε/2*L := by
        apply add_le_add
        · unfold L
          gcongr; omega
        · refine le_trans (b := p*J) (by gcongr) (hM.le.trans ?_)
          have:M ≤ L := hm'.trans (Nat.le_mul_of_pos_left _ hm)
          gcongr
      _ = ε*L := by ring
lemma rate_splice (hc:Complete A) (hm:0 < m)
    (h : ∀ c:ℝ,0 < c → ∀ ε:ℝ,0 < ε →
      ∃ J:ℕ,0 < J ∧ ∃ B:Alpha K S,B.Finite ∧
        (∀ n y,(n,y) ∈ B → 0 < n → Rate A n y ε) ∧
        ∀ᶠ n in atTop,
          DualBound (Words B (m*(J*n))) (c*(m*(J*n) : ℕ)) (ε*(m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c hpos ε he
  obtain ⟨J,hJ,B,fb,g,t⟩ := h c hpos (ε/3) (by positivity)
  obtain ⟨D,fd,sd,u⟩ := elastic_of hc (by positivity:0 ≤ ε/3) fb g
    c hpos (ε/3) (by positivity)
  obtain ⟨N,u'⟩ := eventually_atTop.mp u
  refine ⟨J,hJ,D,fd,sd,?_⟩
  filter_upwards [t,eventually_ge_atTop N] with n tn hn
  have hl:N ≤ m*(J*n) :=
    (hn.trans (Nat.le_mul_of_pos_left _ hJ)).trans (Nat.le_mul_of_pos_left _ hm)
  exact (tn.trans (u' _ hl _ le_rfl)).mono Set.Subset.rfl le_rfl (by apply le_of_eq; ring)
lemma Rate.mono {s:ℝ} (h:Rate A m x r) (f:A ⊆ B) (g:r ≤ s) :
    Rate B m x s := by
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨D,fd,sd.trans f,t.mono fun _ tn => tn.mono Set.Subset.rfl le_rfl (by gcongr)⟩
lemma Single.rate (h:Single A m x (r*m)) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  refine ⟨D,fd,sd,Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_⟩
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith
lemma rate_zero (A:Alpha K S) (m:ℕ) : Rate A m 0 0 :=
  (Single.zero _ _ _).rate
lemma rate_of_exact (hc:Complete A) (hm:0 < m)
    (h : ∀ ε:ℝ,0 < ε → ∃ J:ℕ,0 < J ∧
      Single A (m*J) (x^J) (ε*(m*J:ℕ))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c _ ε he
  obtain ⟨J,hJ,g⟩ := h ε he
  obtain ⟨D,fd,sd,t⟩ := g.powers
  refine ⟨J,hJ,D,fd,sd,Eventually.of_forall fun n => ?_⟩
  rw [← Nat.mul_assoc,pow_mul]
  exact (t _ _).mono Set.Subset.rfl le_rfl (by rw [mul_assoc, ← Nat.cast_mul])
lemma Rate.substitute (h:Rate B m x 0) (hc:Complete A) (hm:0 < m)
    (g : ∀ n y,(n,y) ∈ B → 0 < n → Rate A n y 0) :
    Rate A m x 0 := by
  apply rate_splice hc hm
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨1,one_pos,D,fd,
    fun n y hy hn => (g n y (sd hy) hn).mono Set.Subset.rfl he.le,
    by simpa only [one_mul,zero_add] using t⟩
variable {U V W:Set (Obj K S)}
lemma buy_iff:AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  · intro h c _ ε he
    simpa only [one_mul,zero_add] using h c ε he
  · intro h c ε he
    obtain ⟨D,fd,sd,t⟩ := h (max 1 c) (lt_of_lt_of_le one_pos (le_max_left ..)) ε he
    simp only [one_mul,zero_add] at t
    refine ⟨D,fd,sd,t.mono fun _ tn => tn.mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl⟩
lemma AsymptoticSpan.zero (V:Set (Obj K S)) : AsymptoticSpan 0 V := buy_iff.mpr (rate_zero _ _)
lemma AsymptoticSpan.mono (h:AsymptoticSpan x U) (g:U ⊆ V) : AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).mono (Packets.mono g) le_rfl)
lemma AsymptoticSpan.res (h : ∃ y ∈ V,y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  rw [zero_mul]
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V^1,y.Res x by simpa
def pad (k:ℕ) (A:Alpha K S) : Alpha K S :=
  (fun p => (k*p.1,p.2)) '' A
lemma words_pad {k:ℕ} (hk:0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩
lemma AsymptoticSpan.padded (h:AsymptoticSpan x (V^m)) (hm:0 < m) :
    Rate (Packets V) m x 0 := by
  intro c _ ε he
  obtain ⟨D,f,g,t⟩ := h (c*m) (ε*m) (by positivity)
  refine ⟨pad m D,f.image _, ?_,t.mono fun _ tn =>
    tn.mono (words_pad hm) ?_ ?_⟩
  · rintro _ ⟨⟨n,y⟩,hy,rfl⟩
    obtain ⟨z,hz,r⟩ := g hy
    exact show ∃ w ∈ V^(m*n),w.Res y from
      ⟨z,by rw [pow_mul]; exact hz,r⟩
  · rw [Nat.cast_mul,mul_assoc]
  · rw [zero_add,mul_assoc,Nat.cast_mul]
lemma AsymptoticSpan.substitute (h:AsymptoticSpan x U) (hl:Live V)
    (g : ∀ m y,(m,y) ∈ Packets U → 0 < m → AsymptoticSpan y (V^m)) :
    AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).substitute hl.complete one_pos
    fun _ _ hy hm => (g _ _ hy hm).padded hm)
lemma splice (x:Obj K S) (V:Set (Obj K S)) (hl:Live V)
    (h : ∀ c:ℝ,0 < c → ∀ ε:ℝ,0 < ε →
      ∃ (J:ℕ),0 < J ∧
        ∃ (A:Alpha K S),A.Finite ∧
        (∀ m y,(m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c*(J*n:ℕ)) (ε*(J*n:ℕ)) (x^(J*n))) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  apply rate_splice hl.complete one_pos
  intro c hc ε he
  obtain ⟨J,hJ,D,f,g,t⟩ := h c hc ε he
  exact ⟨J,hJ,D,f,fun _ _ hy hm =>
    ((g _ _ hy hm).padded hm).mono Set.Subset.rfl he.le,by simpa only [one_mul]⟩
lemma Live.mono (h:Live U) (g:U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩
lemma Live.singleton (h:x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩
lemma Live.mul (h:Live U) (g:Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩
lemma Live.pow (h:Live U) (n:ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩
def Dominated (U V:Set (Obj K S)) : Prop :=
  ∀ ⦃x⦄,x ∈ U → ∃ y ∈ V,y.Res x
lemma Dominated.map (h:Dominated U V) (f:S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩
lemma Dominated.of_sub (h:U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩
lemma Dominated.pow (h:Dominated U V) (n:ℕ) : Dominated (U^n) (V^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    rintro _ ⟨_,a,_,b,rfl⟩
    obtain ⟨_,p,g⟩ := ih a
    obtain ⟨_,q,j⟩ := h b
    exact ⟨_,Set.mul_mem_mul p q,g.mul j⟩
lemma Dominated.tx (h:Dominated U V) : AsymptoticOrder U V := by
  intro _ _ _ f m x hx s z g
  obtain ⟨y,hy,r⟩ := (h.map f).pow m hx
  exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hy,
    ((Obj.Res.refl _).mul r).trans g⟩
lemma AsymptoticOrder.of_sub (h:U ⊆ V) : AsymptoticOrder U V := (Dominated.of_sub h).tx
lemma AsymptoticOrder.smaller {U':Set (Obj K S)} (h:AsymptoticOrder U V) (g:U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x (Set.pow_subset_pow_left (Set.image_mono g) hx)
lemma AsymptoticOrder.pow (h:AsymptoticOrder U V) (n:ℕ) : AsymptoticOrder (U^n) (V^n) := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _
lemma AsymptoticOrder.run (h:AsymptoticOrder U V) [Finite S] [Nonempty S] (hx:x ∈ U)
    {s z:Obj K S} (g:(s*x).Res z) : AsymptoticSpan z ({s} * V) := by
  specialize h S id 1 x
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  rw [e,Set.image_id,pow_one] at h
  simpa using h hx _ _ g
lemma AsymptoticOrder.buy (h:AsymptoticOrder U V) [Finite S] [Nonempty S] (hx:x ∈ U) : AsymptoticSpan x V := by
  simpa using h.run hx (s := 1) (z := x) (by rw [one_mul]; exact Obj.Res.refl _)
lemma AsymptoticOrder.trans (h:AsymptoticOrder U V) (g:AsymptoticOrder V W) (l:Live W) : AsymptoticOrder U W := by
  intro T _ _ f m x hx s z r
  by_cases hz:z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  refine (h _ f m _ hx _ _ r).substitute
    ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul ((l.map f).pow m)) ?_
  rintro n y ⟨u,hu,q⟩ _
  change u ∈ ({s} * _)^n at hu
  rw [mul_pow,Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  exact (((g.map f).pow m).pow n).run ht q
lemma AsymptoticOrder.mul_left (h:AsymptoticOrder U V) (W:Set (Obj K S)) : AsymptoticOrder (W*U) (W*V) := by
  intro T _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  refine (h _ f m _ hy _ _ r).mono ?_
  rw [← mul_assoc]
  exact Set.mul_subset_mul
    (Set.singleton_subset_iff.mpr (Set.mul_mem_mul (Set.mem_singleton _) hx)) Set.Subset.rfl
lemma AsymptoticOrder.mul_right (h:AsymptoticOrder U V) (W:Set (Obj K S)) : AsymptoticOrder (U*W) (V*W) := by
  rw [mul_comm U,mul_comm V]; exact h.mul_left W
lemma AsymptoticOrder.mul {Z:Set (Obj K S)} (h:AsymptoticOrder U V) (g:AsymptoticOrder W Z) (l:Live (V*Z)) :
    AsymptoticOrder (U*W) (V*Z) :=
  (h.mul_right W).trans (g.mul_left V) l
lemma mem_union_pow (h:x ∈ (U ∪ V)^m) :
    ∃ i j,i+j=m ∧ x ∈ U^i*V^j := by
  induction m generalizing x with
  | zero => exact ⟨0,0,rfl,by simpa using h⟩
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨_,a,y,b,rfl⟩ := h
    obtain ⟨i,j,rfl,u,hu,v,hv,rfl⟩ := ih a
    dsimp only
    rcases b with b|b
    · refine ⟨i+1,j,by omega,?_⟩
      rw [pow_succ,mul_right_comm u v y]
      exact Set.mul_mem_mul (Set.mul_mem_mul hu b) hv
    · refine ⟨i,j+1,by omega,?_⟩
      rw [pow_succ,mul_assoc u v y]
      exact Set.mul_mem_mul hu (Set.mul_mem_mul hv b)
lemma AsymptoticOrder.union (h:AsymptoticOrder U W) (g:AsymptoticOrder V W) (l:Live W) : AsymptoticOrder (U ∪ V) W := by
  intro T _ _ f m x hx s z r
  rw [Set.image_union] at hx
  obtain ⟨i,j,rfl,H⟩ := mem_union_pow hx
  rw [pow_add]
  exact (((h.map f).pow i).mul ((g.map f).pow j)
    (((l.map f).pow i).mul ((l.map f).pow j))).run H r
def Supplied (x:Obj K S) (V:Set (Obj K S)) (p:ℝ) : Prop :=
  ∃ (r:Raw K S),r.obj = x ∧
    ∃ (J:Type) (_:Fintype J) (_:Nonempty J),bits J ≤ p ∧
      ∃ t:J → r.X → K,(∀ i,r.val i = ∑ j,t j i) ∧
        ∀ j, ∃ y ∈ V,y.Res (Raw.of r.lay (t j)).obj
namespace Supplied
variable {p q:ℝ} {y:Obj K S}
lemma of_mem (h:x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨r,rfl,Unit,inferInstance,inferInstance,(bits_subsingleton _).le,
    fun _ => r.val,by simp,fun _ => ⟨_,h,.refl _⟩⟩
lemma mul (h:Supplied x U p) (g:Supplied y V q) : Supplied (x*y) (U*V) (p+q) := by
  obtain ⟨r,rfl,I,_,_,a,t,e,f⟩ := h
  obtain ⟨s,rfl,J,_,_,b,w,d,g⟩ := g
  refine ⟨r.prod s,rfl,I×J,inferInstance,inferInstance,?_,
    fun ij => tmul (t ij.1) (w ij.2),?_,?_⟩
  · rw [bits_prod]; exact add_le_add a b
  · rintro ⟨i,j⟩
    change r.val i*s.val j = _
    rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  · rintro ⟨i,j⟩
    obtain ⟨_,h,r⟩ := f i
    obtain ⟨_,k,s⟩ := g j
    exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩
lemma pow (h:Supplied x U p) (m:ℕ) : Supplied (x^m) (U^m) (p*m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,mul_zero]
    exact of_mem rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
lemma map (h:Supplied x U p) (f:S → S') : Supplied (Obj.map f x) (Obj.map f '' U) p :=
  let ⟨r,e,I,i,n,b,t,d,g⟩ := h
  ⟨r.map f,congrArg (Obj.map f) e,I,i,n,b,t,d,fun j =>
    let ⟨_,m,z⟩ := g j; ⟨_,⟨_,m,rfl⟩,z.map f⟩⟩
lemma res (h:Supplied x U p) (z:x.Res y) : Supplied y U p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj,Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  refine ⟨s,rfl,I,inferInstance,inferInstance,b,
    fun j i => ∑ k,t j k*a (k,i),?_,?_⟩
  · intro i
    simp only [e,d,Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro j
    obtain ⟨_,h,z⟩ := g j
    exact ⟨_,h,z.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩
lemma single (h:Supplied x (V^m) p) (hm:0 < m) :
    Single (Packets V) m x p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  refine Single.mono
    (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa using d)
      (fun j => Single.atom (A := Packets V) (g j) hm))
    Set.Subset.rfl ?_
  simpa using b
lemma overhead (x:Obj K S) : ∃ R:ℝ,0 ≤ R ∧ Supplied x 1 R := by
  by_cases z:x = 0
  · subst x
    exact ⟨0,le_rfl,(of_mem (show (1:Obj K S) ∈ (1:Set _) from rfl)).res (.zero _)⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have:Nonempty r.X := let ⟨i,_⟩ := Raw.exists_ne z; ⟨i⟩
  exact ⟨bits r.X,bits_nonneg _,r,rfl,r.X,inferInstance,inferInstance,le_rfl,
    fun j i => r.val j*(if i = j then 1 else 0),by simp,
    fun j => ⟨1,rfl,Obj.Res.pure one_ne_zero
      ((r.lay.pure_const _).mul
        (Layout.pure_eq (M := r.lay) r.lay.local_id (fun _ _ _ _ => r.lay.refl _ _)))⟩⟩
end Supplied
lemma tx_of_exact {x:Obj K S} (l:Live V)
    (h : ∀ ε:ℝ,0 < ε → ∃ n:ℕ,0 < n ∧ Supplied (x^n) (V^n) (ε*n)) :
    AsymptoticOrder {x} V := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz:z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h (ε/(m+1)) (by positivity)
  have b := (a.map f).pow m
  rw [Set.image_pow,map_pow,pow_right_comm _ n m,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem (Set.pow_mem_pow (n := n)
    (show s ∈ ({s} : Set _) from rfl))).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  refine ⟨n,hn,?_⟩
  rw [one_mul]
  refine ((c.res (r.pow n)).single hn).mono Set.Subset.rfl ?_
  rw [mul_right_comm]
  have:ε/(m+1)*m ≤ ε := by
    field_simp
    linarith
  gcongr
lemma AsymptoticOrder.of_iterates {g:Obj K S} (l:Live V)
    (h : ∀ d:ℕ,0 < d → ∃ j:ℕ,0 < j ∧
      AsymptoticOrder (U^(d*j)) (V^(d*j)*({g} : Set (Obj K S))^j)) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z r
  by_cases hz:z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  let W:Set (Obj K T) := {s} * (Obj.map f '' V)^m
  let g' := Obj.map f g
  have lw:Live W := (Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)
  obtain ⟨R,_,hr⟩ := Supplied.overhead g'
  change AsymptoticSpan z W
  rw [buy_iff]
  apply rate_splice lw.complete one_pos
  intro c hc ε he
  obtain ⟨d,hd,bd⟩ : ∃ d:ℕ,0 < d ∧ R*m ≤ ε*d := by
    obtain ⟨d,g⟩ := exists_nat_gt (max 0 (R*m/ε))
    rw [max_lt_iff,div_lt_iff₀ he,mul_comm _ ε] at g
    exact ⟨d,by exact_mod_cast g.1,g.2.le⟩
  obtain ⟨j,hj,t⟩ := h d hd
  let k := d*j
  have hk:0 < k := Nat.mul_pos hd hj
  have a:AsymptoticSpan (z^k) (W^k*({g'} : Set _)^(j*m)) := by
    specialize t T f m
    rw [Set.image_pow,Set.image_mul,Set.image_pow,Set.image_pow,Set.image_singleton,
      mul_pow,pow_right_comm _ _ m,pow_right_comm (Obj.map f '' V) _ m] at t
    unfold W g'
    rw [mul_pow,Set.singleton_pow,pow_mul _ j,mul_assoc]
    exact t _ (Set.pow_mem_pow hx) _ _ (by rw [← mul_pow]; exact r.pow _)
  obtain ⟨D,fd,sd,t⟩ := a (c*k) (ε*k) (by positivity)
  refine ⟨k,hk,pad k D,fd.image _,?_,?_⟩
  · intro n y hy hn
    obtain ⟨⟨i,v⟩,hv,e⟩ := hy
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    dsimp only at e1 e2
    subst n v
    obtain ⟨u,hu,ru⟩ := sd hv
    change u ∈ (_*_)^i at hu
    rw [mul_pow, ← pow_mul, ← pow_mul,Set.singleton_pow] at hu
    obtain ⟨x,hx,_,rfl,rfl⟩ := hu
    have b := ((Supplied.of_mem hx).mul (hr.pow (j*m*i))).res ru
    rw [one_pow,mul_one,zero_add] at b
    refine Single.rate ((b.single hn).mono Set.Subset.rfl ?_)
    unfold k
    push_cast
    calc
      _ = (R*m)*j*i := by ring
      _ ≤ (ε*d)*j*i := by gcongr
      _ = _ := by ring
  · filter_upwards [t] with n tn
    rw [one_mul,pow_mul]
    exact tn.mono (words_pad hk) (by rw [Nat.cast_mul,mul_assoc])
      (by rw [mul_assoc,← Nat.cast_mul])
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Tensor.Tropical
section
variable {A:Type*} [CommMonoid A] [SemilatticeSup A]
structure SupDistrib (A:Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c:A) : (a ⊔ b)*c = a*c ⊔ b*c
lemma SupDistrib.mul_sup [Fact (SupDistrib A)] (a b c:A) : a*(b ⊔ c) = a*b ⊔ a*c := by
  rw [mul_comm,SupDistrib.sup_mul (Fact.out:SupDistrib A),mul_comm b,mul_comm c]
structure Compatible (R:A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x*z) (y*z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x
structure IsPrice (R:A → A → Prop) (v:A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x*y) = v x+v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)
def IsPowerUnit (R:A → A → Prop) (u:A) : Prop :=
  ∀ x, ∃ n:ℕ,R x (u^n)
def catalytic (R:A → A → Prop) (x y:A) : Prop :=
  ∃ c,R (x*c) (y*c)
variable {R:A → A → Prop} {u x y z a b:A}
namespace Compatible
variable (hR:Compatible R)
lemma refl (hR:Compatible R) (x) : R x x := hR.of_le le_rfl
lemma mul_left (hR:Compatible R) (z) (h:R x y) : R (z*x) (z*y) := by
  rw [mul_comm z,mul_comm z]
  exact hR.mul_right _ h
lemma mul (hR:Compatible R) (h:R x a) (g:R y b) : R (x*y) (a*b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)
lemma le_mul_right (hR:Compatible R) (x y) : R x (x*y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)
lemma pow (hR:Compatible R) (n:ℕ) (h:R x y) : R (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact hR.mul ih h
lemma pow_mono (hR:Compatible R) (x) {m n:ℕ} (h:m ≤ n) : R (x^m) (x^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _
lemma reuse (hR:Compatible R) {c} (h:R (x*c) (y*c)) (n:ℕ) : R (x^n*c) (y^n*c) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ',pow_succ,mul_assoc,mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h
lemma powers_of_catalytic (hR:Compatible R) (hu:IsPowerUnit R u) (h:catalytic R x y) :
    ∃ k:ℕ, ∀ n:ℕ,R (x^n) (y^n*u^k) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨k,hk⟩ := hu c
  exact ⟨k,fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩
end Compatible
namespace IsPrice
variable {v:A → ℝ} (hv:IsPrice R v)
lemma one (hv:IsPrice R v) : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm
lemma nonneg (hv:IsPrice R v) (hR:Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)
lemma pow (hv:IsPrice R v) (x) (n:ℕ) : v (x^n) = n*v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ,hv.mul,ih,Nat.cast_succ,add_mul,one_mul]
lemma weaken (hv:IsPrice R v) {S:A → A → Prop} (h:S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g),hv.mul,hv.sup⟩
lemma scale (hv:IsPrice R v) {c:ℝ} (hc:0 ≤ c) : IsPrice R (fun x => c*v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul,mul_add]
  sup x y := by rw [hv.sup,mul_max_of_nonneg _ _ hc]
end IsPrice
lemma isPrice_zero:IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm
structure CancelOrder (R:A → A → Prop) : Prop extends Compatible R where
  cancel {x y c:A} : R (x*c) (y*c) → R x y
structure TotalOrder (R:A → A → Prop) : Prop extends CancelOrder R where
  total (x y:A) : R x y ∨ R y x
end
section
variable {A:Type*} [CommMonoid A]
variable {R:A → A → Prop} {u x y z a b:A}
lemma le_catalytic:R ≤ catalytic R :=
  fun _ _ h => ⟨1,by simpa⟩
end
section
variable {A:Type*} [CommMonoid A] [SemilatticeSup A]
variable {R:A → A → Prop} {u x y z a b:A}
lemma Compatible.catalytic_cancelOrder [Fact (SupDistrib A)] (hR:Compatible R) :
    CancelOrder (catalytic R) where
  of_le h := le_catalytic _ _ (hR.of_le h)
  one_le x := le_catalytic _ _ (hR.one_le x)
  mul_right z := by
    rintro ⟨c,hc⟩
    exact ⟨c,by rw [mul_right_comm,mul_right_comm _ z c]; exact hR.mul_right z hc⟩
  cancel := by
    rintro x y c ⟨d,hd⟩
    exact ⟨c*d,by simpa only [mul_assoc] using hd⟩
  trans := by
    rintro x y z ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c*d, ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right d hc) ?_
    rw [mul_right_comm,mul_comm c d, ← mul_assoc z]
    exact hR.mul_right c hd
  sup_le := by
    rintro x y z ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c*d, ?_⟩
    rw [SupDistrib.sup_mul (Fact.out:SupDistrib A)]
    apply hR.sup_le
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul_right d hc
    · rw [mul_comm c d, ← mul_assoc, ← mul_assoc]; exact hR.mul_right c hd
def impose (R:A → A → Prop) (a b x y:A) : Prop :=
  ∃ n:ℕ,R (x*b^n) (y*(a ⊔ b)^n)
lemma le_impose:R ≤ impose R a b :=
  fun _ _ h => ⟨0,by simpa⟩
lemma Compatible.impose_self (hR:Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one,pow_one,mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)
lemma Compatible.expand_impose (hR:Compatible R) {n:ℕ}
    (h:R (x*b^n) (y*(a ⊔ b)^n)) (m:ℕ) :
    R (x*b^(n+m)) (y*(a ⊔ b)^(n+m)) := by
  rw [pow_add,pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))
section Impose
variable [Fact (SupDistrib A)]
lemma CancelOrder.imposed (hR:CancelOrder R) (a b) : CancelOrder (impose R a b) where
  of_le h := le_impose _ _ (hR.of_le h)
  one_le x := le_impose _ _ (hR.one_le x)
  cancel := by
    rintro x y c ⟨n,hn⟩
    rw [mul_right_comm,mul_right_comm _ c] at hn
    exact ⟨n,hR.cancel hn⟩
  mul_right z := by
    rintro ⟨n,hn⟩
    exact ⟨n,by rw [mul_right_comm,mul_right_comm _ z]; exact hR.mul_right z hn⟩
  trans := by
    rintro x y z ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m, ?_⟩
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul_right _ hn) ?_
    rw [mul_right_comm,add_comm,pow_add, ← mul_assoc z]
    exact hR.mul_right _ hm
  sup_le := by
    rintro x y z ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m, ?_⟩
    rw [SupDistrib.sup_mul (Fact.out:SupDistrib A)]
    refine hR.sup_le (hR.expand_impose hn _) ?_
    rw [add_comm]
    exact hR.expand_impose hm _
lemma Compatible.sup_pow_le (hR:Compatible R) {k:ℕ}
    (h : ∀ i j:ℕ,i+j = k → R (x*a^i*b^j) z) :
    R (x*(a ⊔ b)^k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc,SupDistrib.mul_sup,SupDistrib.sup_mul (Fact.out:SupDistrib A)]
    apply hR.sup_le
    · refine ih fun i j hij => ?_
      rw [mul_assoc x, ← pow_succ']
      exact h _ _ (by omega)
    · refine ih fun i j hij => ?_
      rw [mul_right_comm x,mul_assoc _ b, ← pow_succ']
      exact h _ _ (by omega)
lemma CancelOrder.of_both (hR:CancelOrder R)
    (h:impose R a b x y) (g:impose R b a x y) : R x y := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  refine hR.cancel (c := (a ⊔ b)^(n+m)) ?_
  refine hR.sup_pow_le fun i j hij => ?_
  by_cases hj:n ≤ j
  · rw [mul_right_comm, ← hij,add_comm,pow_add, ← mul_assoc y]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij,pow_add, ← mul_assoc y]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))
end Impose
def BadDirected (bad:A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄,bad x y → bad a b → ∃ p q,bad p q ∧
    ∀ S,Compatible S → (S x y ∨ S a b) → S p q
lemma CancelOrder.directedUnion {c:Set (A → A → Prop)}
    (hs : ∀ s ∈ c,CancelOrder s) (hne:c.Nonempty) (hd:DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c,s x y) where
  of_le h :=
    let ⟨s,hsc⟩ := hne
    ⟨s,hsc,(hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s,hsc⟩ := hne
    ⟨s,hsc,(hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s,hsc,h⟩
    exact ⟨s,hsc,(hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s,hsc,h⟩
    exact ⟨s,hsc,(hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s,hsc,h⟩ ⟨t,htc,g⟩
    obtain ⟨r,hrc,hsr,htr⟩ := hd s hsc t htc
    exact ⟨r,hrc,(hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s,hsc,h⟩ ⟨t,htc,g⟩
    obtain ⟨r,hrc,hsr,htr⟩ := hd s hsc t htc
    exact ⟨r,hrc,(hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩
lemma Compatible.exists_total [Fact (SupDistrib A)] (hR:Compatible R)
    {bad:A → A → Prop} (hd:BadDirected bad)
    (ha : ∀ x y,bad x y → ¬ catalytic R x y) :
    ∃ S,TotalOrder S ∧ R ≤ S ∧ ∀ x y,bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y,bad x y → ¬ S x y}
  obtain ⟨S,hRS,⟨hS,hs⟩,hmax⟩ := zorn_le_nonempty₀ good (by
    intro c hc hchain t ht
    refine ⟨_,⟨CancelOrder.directedUnion (fun s h => (hc h).1) ⟨t,ht⟩ hchain.directedOn,
      ?_⟩,fun s h _ _ p => ⟨s,h,p⟩⟩
    rintro x y h ⟨s,hsc,g⟩
    exact (hc hsc).2 _ _ h g) (catalytic R) ⟨hR.catalytic_cancelOrder,ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y,bad x y ∧ impose S a b x y := by
    by_contra! h
    exact hn (hmax ⟨hS.imposed a b,h⟩ le_impose _ _ (hS.impose_self a b))
  refine ⟨S,⟨hS,fun a b => ?_⟩,le_catalytic.trans hRS,hs⟩
  by_contra! h
  obtain ⟨_,_,p,f⟩ := violation _ _ h.1
  obtain ⟨_,_,q,g⟩ := violation _ _ h.2
  obtain ⟨x,y,r,hu⟩ := hd p q
  refine hs _ _ r (hS.of_both (a := a) (b := b) ?_ ?_)
  · exact hu _ (hS.imposed a b).toCompatible (.inl f)
  · exact hu _ (hS.imposed b a).toCompatible (.inr g)
lemma le_of_amortized {x y:ℝ} (c:ℝ)
    (h : ∀ n:ℕ,0 < n → n*x ≤ n*y+c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (c/(x - y)))
  have hpos:0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt:c < n*(x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)
end
section
variable {A:Type*} [CommMonoid A]
variable {R:A → A → Prop} {u x y z a b:A}
lemma IsPowerUnit.mono {S} (hu:IsPowerUnit R u) (h:R ≤ S) : IsPowerUnit S u :=
  fun x =>
    let ⟨n,hn⟩ := hu x
    ⟨n,h _ _ hn⟩
end
section
variable {A:Type*} [CommMonoid A] [SemilatticeSup A]
variable {R:A → A → Prop} {u x y z a b:A}
namespace TotalOrder
variable (hR:TotalOrder R) (hu:IsPowerUnit R u) (hn : ¬ R u 1)
lemma bracket (hR:TotalOrder R) (hu:IsPowerUnit R u) (x) :
    ∃ m:ℕ,R (u^m) x ∧ R x (u^(m+1)) := by
  obtain ⟨k,hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0,by rw [pow_zero]; exact hR.one_le _,hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u^k) with h | h
    · exact ih h
    · exact ⟨k,h,hk⟩
lemma pow_reflect (hR:TotalOrder R) (hn : ¬ R u 1) {m n:ℕ} (h:R (u^m) (u^n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n+1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u^n) ?_)
  rw [one_mul, ← pow_succ']
  exact g
lemma slope (hR:TotalOrder R) (hu:IsPowerUnit R u) (hn : ¬ R u 1) (x) : ∃ p:ℝ, ∀ n:ℕ,0 < n → ∀ m:ℕ,
    (R (u^m) (x^n) → m ≤ n*p) ∧ (R (x^n) (u^m) → n*p ≤ m) := by
  let s := {a:ℝ | ∃ n:ℕ,0 < n ∧ ∃ m:ℕ,R (u^m) (x^n) ∧ a = m/(n:ℝ)}
  have upper {n m:ℕ} (hn':0 < n) (h:R (x^n) (u^m)) : (m/(n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k,hk,i,g,rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul,pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul,mul_comm k,pow_mul]
    exact hR.pow k h
  obtain ⟨i,hlo,hhi⟩ := hR.bracket hu (x^1)
  have hs:s.Nonempty := ⟨_,1,Nat.one_pos,i,hlo,rfl⟩
  have hb:BddAbove s := ⟨_,upper Nat.one_pos hhi⟩
  refine ⟨sSup s,fun n hpos m => ⟨fun h => ?_,fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n,hpos,m,h,rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))
lemma normalize (hR:TotalOrder R) (hu:IsPowerUnit R u) (hn : ¬ R u 1) : ∃ v,IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h:R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m,hl,hr⟩ := hR.bracket hu (x^n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v,⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1+1) fun n hp => ?_
      obtain ⟨i,hil,hir⟩ := hR.bracket hu (x^n)
      obtain ⟨j,hjl,hjr⟩ := hR.bracket hu (y^n)
      rw [mul_add]
    · refine ((hv (x*y) n hp ((i+1)+(j+1))).2 ?_).trans ?_
      · rw [mul_pow,pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ,Nat.cast_succ,add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x*y) n hp _).1 ?_) _
      rw [pow_add,mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l,r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))
end TotalOrder
lemma Compatible.weak_separate [Fact (SupDistrib A)] (hR:Compatible R) (hu:IsPowerUnit R u)
    (h : ¬ catalytic R x y) : ∃ v,IsPrice R v ∧ v u = 1 ∧ v y ≤ v x := by
  let bad a b := a = x ∧ b = y
  have hd:BadDirected bad := by
    rintro a b c d ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨_,_,⟨rfl,rfl⟩,fun _ _ => or_self_iff.mp⟩
  obtain ⟨S,hs,hRS,hbad⟩ := hR.exists_total hd (by rintro _ _ ⟨rfl,rfl⟩; exact h)
  have hn := hbad x y ⟨rfl,rfl⟩
  have hns : ¬ S u 1 := by
    intro he
    obtain ⟨m,hm⟩ := hu x
    have g := hs.pow m he
    rw [one_pow] at g
    exact hn (hs.trans (hRS _ _ hm) (hs.trans g (hs.one_le _)))
  obtain ⟨v,hv,hvu⟩ := hs.normalize (hu.mono hRS) hns
  exact ⟨v,hv.weaken hRS,hvu,hv.mono ((hs.total x y).resolve_left hn)⟩
lemma Compatible.catalytic_comparison [Fact (SupDistrib A)] (hR:Compatible R) (hu:IsPowerUnit R u)
    (h : ∀ v,IsPrice R v → v x ≤ v y) (m:ℕ) : catalytic R (x^m) (y^m*u) := by
  by_contra hn
  obtain ⟨v,hv,hvu,hle⟩ := hR.weak_separate hu hn
  rw [hv.mul,hvu,hv.pow,hv.pow] at hle
  exact not_lt_of_ge hle (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)) zero_lt_one)
lemma Compatible.iterates [Fact (SupDistrib A)] (hR:Compatible R) (hu:IsPowerUnit R u)
    (h : ∀ v,IsPrice R v → v x ≤ v y) (m:ℕ) :
    ∃ j:ℕ,0 < j ∧ R (x^(m*j)) (y^(m*j)*u^j) := by
  obtain ⟨k,hk⟩ := hR.powers_of_catalytic hu (hR.catalytic_comparison hu h (m*2))
  have hi := hk (k+1)
  rw [mul_pow, ← pow_mul, ← pow_mul,mul_assoc m,mul_assoc, ← pow_add] at hi
  exact ⟨2*(k+1),by omega,hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩
structure Constraints (L U:A → ℝ → Prop) : Prop where
  one:L 1 0
  upper {x:A} {p} : L x p → U x p
  mul {x y:A} {p q} : L x p → L y q → L (x*y) (p+q)
  mul_upper {x y:A} {p q} : U x p → U y q → U (x*y) (p+q)
  sup {x y:A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)
def Consistent (R:A → A → Prop) (L U:A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄,L x p → U y q → R x y → p ≤ q
variable {L U:A → ℝ → Prop} {c p:ℝ}
lemma Constraints.pow (hC:Constraints L U) (h:L x p) (n:ℕ) : L (x^n) (n*p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact hC.mul ih h
lemma Constraints.pow_upper (hC:Constraints L U) (h:U x p) (n:ℕ) : U (x^n) (n*p) := by
  induction n with
  | zero => simpa using (hC.upper hC.one)
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact hC.mul_upper ih h
lemma Compatible.total_consistent [Fact (SupDistrib A)] (hR:Compatible R)
    (hu:IsPowerUnit R u) (hc:U u c) (hC:Constraints L U) (h:Consistent R L U) :
    ∃ S,TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q,L x p ∧ U y q ∧ q < p
  have hd:BadDirected bad := by
    rintro x y a b ⟨p,q,hx,hy,hqp⟩ ⟨r,s,ha,hb,hsr⟩
    refine ⟨x*a,y*a ⊔ x*b,⟨_,_,hC.mul hx ha,hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb),max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y,bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p,q,hx,hy,hqp⟩ hxy
    obtain ⟨k,hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k*c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S,hs,hRS,hall⟩ := hR.exists_total hd hn
  exact ⟨S,hs,hRS,fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_,_,hx,hy,g⟩ hxy⟩
lemma Compatible.extend [Fact (SupDistrib A)] (hR:Compatible R)
    (hu:IsPowerUnit R u) (hc:U u c) (hC:Constraints L U) (h:Consistent R L U) :
    ∃ v,IsPrice R v ∧ (∀ x p,L x p → v x = p) ∧ (∀ x p,U x p → v x ≤ p) := by
  by_cases hex : ∃ w d,L w d ∧ 0 < d
  swap
  · have hn {x p} (hx:U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_,isPrice_zero,fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_,_,hx,hp⟩),fun _ _ => hn⟩
  obtain ⟨w,d,hw,hd⟩ := hex
  obtain ⟨S,hs,hRS,g⟩ := hR.total_consistent hu hc hC h
  have hwu:IsPowerUnit S w := by
    obtain ⟨k,hk⟩ := exists_nat_gt (c/d)
    have huv := (hs.total u (w^k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n,hn⟩ := hu x
    exact ⟨k*n,by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v,hv,hvw⟩ : ∃ v,IsPrice S v ∧ v w = d := by
    obtain ⟨v,hv,hvw⟩ := hs.normalize hwu hpos
    exact ⟨_,hv.scale hd.le,by rw [hvw,mul_one]⟩
  have upper (x p) (hx:U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m,hl,hr⟩ := hs.bracket hwu (x^n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow,hvw,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v,hv.weaken hRS, ?_,upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m,hl,hr⟩ := hs.bracket hwu (x^n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ,add_mul,one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _
variable {B:Type*} [CommMonoid B] [SemilatticeSup B]
  {S:B → B → Prop} {v:B → ℝ}
lemma Compatible.extend_image [Fact (SupDistrib A)] (hR:Compatible R)
    (hv:IsPrice S v) (f:B →* A)
    (hf : ∀ x y,f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y,R (f x) (f y) → S x y)
    {u:B} (hu:IsPowerUnit R (f u)) :
    ∃ w,IsPrice R w ∧ ∀ x,w (f x) = v x := by
  let L x p := ∃ b,f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x*y) (p+q) := by
    rintro ⟨b,rfl,rfl⟩ ⟨c,rfl,rfl⟩
    exact ⟨b*c,map_mul ..,hv.mul ..⟩
  have hc:Constraints L L :=
    ⟨⟨1,map_one _,hv.one⟩,fun h => h,hm,hm,by
      rintro _ _ _ _ ⟨b,rfl,rfl⟩ ⟨c,rfl,rfl⟩
      exact ⟨b ⊔ c,hf ..,hv.sup ..⟩⟩
  have h:Consistent R L L := by
    rintro _ _ _ _ ⟨b,rfl,rfl⟩ ⟨c,rfl,rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w,hw,he,_⟩ := hR.extend hu ⟨u,rfl,rfl⟩ hc h
  exact ⟨w,hw,fun x => he _ _ ⟨x,rfl,rfl⟩⟩
end
end OAI.Transcendence.Tensor.Tropical
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X:Type} [Field K]
structure Menu (K S:Type) [Field K] where
  carrier:Set (Obj K S)
  finite':carrier.Finite
  live':Live carrier
namespace Menu
variable {x y:Obj K S}
instance:SetLike (Menu K S) (Obj K S) where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl
lemma finite (m:Menu K S) : (m:Set (Obj K S)).Finite := m.2
lemma live (m:Menu K S) : Live (m:Set (Obj K S)) := m.3
lemma nonempty (m:Menu K S) : (m:Set (Obj K S)).Nonempty :=
  let ⟨_,h,_⟩ := m.live; ⟨_,h⟩
instance (m:Menu K S) : Nonempty m := m.nonempty.to_subtype
instance (m:Menu K S) : Fintype m := m.finite.fintype
instance:PartialOrder (Menu K S) := PartialOrder.lift _ SetLike.coe_injective
instance:Max (Menu K S) :=
  ⟨fun m n => ⟨_,m.finite.union n.finite,m.live.mono Set.subset_union_left⟩⟩
instance:SemilatticeSup (Menu K S) :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)
lemma le_iff {m n:Menu K S} : m ≤ n ↔ (m:Set (Obj K S)) ⊆ n := Iff.rfl
@[simp]
lemma coe_sup (m n:Menu K S) : ↑(m ⊔ n) = (m:Set (Obj K S)) ∪ ↑n := rfl
@[simp]
lemma mem_sup {m n:Menu K S} : x ∈ m ⊔ n ↔ x ∈ m ∨ x ∈ n := Iff.rfl
def single (x:Obj K S) (h:x ≠ 0) : Menu K S :=
  ⟨{x},Set.finite_singleton _,Live.singleton h⟩
@[simp] lemma coe_single (hx:x ≠ 0) : (single x hx:Set (Obj K S)) = {x} := rfl
@[simp] lemma mem_single (hx:x ≠ 0) : y ∈ single x hx ↔ y = x := Iff.rfl
instance:One (Menu K S) := ⟨single 1 one_ne_zero⟩
instance:Mul (Menu K S) :=
  ⟨fun m n => ⟨_,m.finite.mul n.finite,m.live.mul n.live⟩⟩
lemma finite_pow {α:Type*} [Monoid α] {s:Set α} (hs:s.Finite) (n:ℕ) :
    (s^n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul hs
instance:Pow (Menu K S) ℕ :=
  ⟨fun m n => ⟨_,finite_pow m.finite n,m.live.pow n⟩⟩
instance:CommMonoid (Menu K S) :=
  SetLike.coe_injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
instance:Fact (Tropical.SupDistrib (Menu K S)) :=
  ⟨⟨fun _ _ _ => SetLike.coe_injective Set.union_mul⟩⟩
def coeHom:Menu K S →* Set (Obj K S) := ⟨⟨SetLike.coe,rfl⟩,fun _ _ => rfl⟩
@[simp] lemma coe_one:(↑(1:Menu K S) : Set (Obj K S)) = 1 := rfl
@[simp] lemma mem_one:x ∈ (1:Menu K S) ↔ x = 1 := Iff.rfl
@[simp] lemma coe_mul (m n:Menu K S) : ↑(m*n) = (m:Set (Obj K S))*(n:Set (Obj K S)) := rfl
@[simp] lemma coe_pow (m:Menu K S) (n:ℕ) :
    (↑(m^n) : Set (Obj K S)) = (m:Set (Obj K S))^n := rfl
lemma mul_mem {m n:Menu K S} (hx:x ∈ m) (hy:y ∈ n) : x*y ∈ m*n :=
  Set.mul_mem_mul hx hy
lemma pow_mem {m:Menu K S} (hx:x ∈ m) (n:ℕ) : x^n ∈ m^n :=
  Set.pow_mem_pow hx
@[simp] lemma coe_prod {J:Type*} (s:Finset J) (f:J → Menu K S) :
    (↑(∏ i ∈ s,f i) : Set (Obj K S)) = ∏ i ∈ s,(f i:Set (Obj K S)) :=
  map_prod coeHom _ _
lemma single_mul (hx:x ≠ 0) (hy:y ≠ 0) :
    single (x*y) (mul_ne_zero hx hy) = single x hx*single y hy :=
  SetLike.coe_injective Set.singleton_mul_singleton.symm
def map (f:S → S') : Menu K S →* Menu K S' where
  toFun m := ⟨_,m.finite.image _,m.live.map f⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1:Set (Obj K S)) = 1
    rw [Set.image_one,map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)
@[simp] lemma coe_map (f:S → S') (m:Menu K S) :
    (map f m:Set (Obj K S')) = Obj.map f '' (m:Set (Obj K S)) := rfl
lemma mem_map {f:S → S'} {m:Menu K S} {y:Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m,Obj.map f x = y := Iff.rfl
def R (m n:Menu K S) := AsymptoticOrder (m:Set (Obj K S)) n
lemma compatible:Tropical.Compatible (R (K := K) (S := S)) where
  of_le := AsymptoticOrder.of_sub
  trans h g := AsymptoticOrder.trans h g (live _)
  mul_right z h := AsymptoticOrder.mul_right h z
  sup_le h g := AsymptoticOrder.union h g (live _)
  one_le m := by
    obtain ⟨x,h,z⟩ := m.live
    exact Dominated.tx (by rintro _ rfl; exact ⟨_,h,Obj.Res.one z⟩)
end Menu
namespace Price
def pay (p:Price K S) (m:Menu K S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x:m => p x)
lemma pay_continuous (m:Menu K S) : Continuous (fun p:Price K S => p.pay m) :=
  Continuous.finset_sup'_apply _ fun _ _ => continuous_eval _
variable (p:Price K S) {x:Obj K S}
lemma pay_le {m:Menu K S} {a:ℝ} : p.pay m ≤ a ↔ ∀ x ∈ m,p x ≤ a := by
  simp [pay]
lemma le_pay {m:Menu K S} (hx:x ∈ m) : p x ≤ p.pay m :=
  p.pay_le.mp le_rfl x hx
lemma pay_achieve (m:Menu K S) : ∃ x ∈ m,x ≠ 0 ∧ p.pay m = p x := by
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max (fun i:m => p i)
  have b:p.pay m ≤ p x := p.pay_le.mpr (fun _ h => hx' ⟨_,h⟩)
  by_cases z:x = 0
  · obtain ⟨y,hy,zy⟩ := m.live
    rw [z,p.zero] at b
    exact ⟨_,hy,zy,le_antisymm (b.trans (p.nonneg y)) (p.le_pay hy)⟩
  · exact ⟨_,hx,z,le_antisymm b (p.le_pay hx)⟩
@[simp]
lemma pay_single (h:x ≠ 0) : p.pay (Menu.single x h) = p x :=
  let ⟨_,h',_,e⟩ := p.pay_achieve (Menu.single x h)
  e.trans (congrArg p h')
lemma pay_nonneg (m:Menu K S) : 0 ≤ p.pay m :=
  let ⟨x,h⟩ := m.nonempty; (p.nonneg x).trans (p.le_pay h)
lemma pay_le_pay {m n:Menu K S} :
    p.pay m ≤ p.pay n ↔ ∀ x ∈ m, ∃ y ∈ n,p x ≤ p y := by
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  refine ⟨fun h _ hx => ⟨y,hy,(p.le_pay hx).trans (h.trans e.le)⟩,fun h =>
    p.pay_le.mpr (fun x hx => ?_)⟩
  obtain ⟨_,hz,k⟩ := h x hx
  exact k.trans (p.le_pay hz)
lemma pay_tx {m n:Menu K S} (h:AsymptoticOrder (m:Set (Obj K S)) n) : p.pay m ≤ p.pay n :=
  p.pay_le_pay.mpr (fun _ hx =>
    p.tx n.finite n.live (h.smaller (Set.singleton_subset_iff.mpr hx)))
lemma pay_mono:Monotone p.pay :=
  fun _ _ h => p.pay_tx (AsymptoticOrder.of_sub h)
@[simp] lemma pay_mul (m n:Menu K S) : p.pay (m*n) = p.pay m+p.pay n := by
  apply le_antisymm
  · rw [pay_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (p.mul_le x y).trans (add_le_add (p.le_pay hx) (p.le_pay hy))
  · obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
    obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
    rw [ex,ey,← p.mul zx zy]
    exact p.le_pay (Menu.mul_mem hx hy)
@[simp] lemma pay_sup (m n:Menu K S) : p.pay (m ⊔ n) = max (p.pay m) (p.pay n) := by
  refine le_antisymm (p.pay_le.mpr ?_)
    (max_le (p.pay_mono le_sup_left) (p.pay_mono le_sup_right))
  rintro x (h | h)
  · exact le_max_of_le_left (p.le_pay h)
  · exact le_max_of_le_right (p.le_pay h)
lemma tropical:Tropical.IsPrice Menu.R p.pay := ⟨p.pay_tx,p.pay_mul,p.pay_sup⟩
@[simp] lemma pay_one:p.pay 1 = 0 := p.tropical.one
@[simp] lemma pay_pow (m:Menu K S) (n:ℕ) : p.pay (m^n) = n*p.pay m :=
  p.tropical.pow _ _
@[simp]
lemma pay_pull (f:S' → S) (m:Menu K S') :
    (p.pull f).pay m = p.pay (Menu.map f m) := by
  refine le_antisymm ((p.pull f).pay_le.mpr (fun x hx => ?_)) (p.pay_le.mpr ?_)
  · rw [pull_apply]
    exact p.le_pay (Menu.mem_map.mpr ⟨x,hx,rfl⟩)
  · rintro _ ⟨_,hx,rfl⟩
    exact (p.pull f).le_pay hx
@[simp]
lemma pay_scale (c:ℝ) (hc:0 ≤ c) (m:Menu K S) : (p.scale c hc).pay m = c*p.pay m := by
  apply le_antisymm
  · exact (p.scale c hc).pay_le.mpr
      (fun _ hx => mul_le_mul_of_nonneg_left (p.le_pay hx) hc)
  · obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
    rw [e]
    exact (p.scale c hc).le_pay hx
@[simp]
lemma pay_zero (m:Menu K S) : (0:Price K S).pay m = 0 :=
  let ⟨_,_,_,e⟩ := (0:Price K S).pay_achieve m; e
lemma ext_pay {p q:Price K S} (e : ∀ m,p.pay m = q.pay m) : p = q := by
  refine Price.ext fun x => ?_
  by_cases h:x = 0
  · simp [h]
  · simpa using e (Menu.single x h)
end Price
namespace Menu
variable {v:Menu K S → ℝ} (hv:Tropical.IsPrice R v)
lemma single_le (hv:Tropical.IsPrice R v) {x:Obj K S} {m:Menu K S} (hx:x ≠ 0) (h:x ∈ m) :
    v (single x hx) ≤ v m :=
  hv.mono (AsymptoticOrder.of_sub (Set.singleton_subset_iff.mpr h))
lemma achieve (hv:Tropical.IsPrice R v) (m:Menu K S) :
    ∃ x ∈ m, ∃ hx,v m = v (single x hx) := by
  let T := {x:m // (x:Obj K S) ≠ 0}
  obtain ⟨y,hy,y0⟩ := m.live
  let y':T := ⟨⟨_,hy⟩,y0⟩
  have:Nonempty T := ⟨y'⟩
  let f:T → Menu K S := fun x => single x.1 x.2
  let n := Finset.univ.sup' Finset.univ_nonempty f
  have mem (z:T) : (z.1:Obj K S) ∈ n := by
    have le:f z ≤ n := Finset.le_sup' f (Finset.mem_univ _)
    exact le (Set.mem_singleton _)
  have r:R m n := Dominated.tx (by
    intro x hx
    by_cases z:x = 0
    · subst x; exact ⟨_,mem y',Obj.Res.zero _⟩
    · exact ⟨_,mem ⟨⟨_,hx⟩,z⟩,Obj.Res.refl _⟩)
  have k := hv.mono r
  dsimp only [n] at k
  rw [Finset.apply_sup'_eq_sup'_comp _ _ hv.sup] at k
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v ∘ f)
  exact ⟨_,x.1.2,x.2,le_antisymm (k.trans e.le) (single_le hv _ x.1.2)⟩
end Menu
lemma Price.of_tropical {v:Menu K S → ℝ} (hv:Tropical.IsPrice Menu.R v) :
    ∃ p:Price K S,v = p.pay := by
  let f := fun x:Obj K S => if h:x ≠ 0 then v (Menu.single x h) else 0
  have z:f 0 = 0 := dif_neg (not_not.mpr rfl)
  have s {x} (h:x ≠ 0) : f x = v (Menu.single x h) := dif_pos h
  have nn (x) : 0 ≤ f x := by
    by_cases h:x = 0
    · rw [h,z]
    · rw [s h]
      exact hv.nonneg Menu.compatible _
  have hf:IsPrice f := {
    zero := z
    nonneg := nn
    mul := by
      intro x y hx hy
      rw [s hx,s hy,s (mul_ne_zero hx hy),Menu.single_mul,hv.mul]
    res := by
      intro x y h
      by_cases hy:y = 0
      · rw [hy,z]; exact nn x
      rw [s hy,s (h.ne hy)]
      exact hv.mono (Dominated.tx (by intro b hb; rw [show b = y from hb]; exact ⟨_,rfl,h⟩))
    tx := by
      intro x V hf hl t
      let n:Menu K S := ⟨V,hf,hl⟩
      obtain ⟨y,hy,zy,e⟩ := Menu.achieve hv n
      refine ⟨y,hy,?_⟩
      by_cases hx:x = 0
      · rw [hx,z]; exact nn y
      rw [s hx,s zy,←e]
      exact hv.mono t
  }
  let p:Price K S := ⟨f,hf⟩
  refine ⟨p,funext (fun m => ?_)⟩
  apply le_antisymm
  · obtain ⟨x,hx,zx,e⟩ := Menu.achieve hv m
    rw [e,← s zx]
    exact p.le_pay hx
  · obtain ⟨x,hx,zx,e⟩ := p.pay_achieve m
    exact e.le.trans ((s zx).le.trans (Menu.single_le hv zx hx))
lemma Menu.compare_of_unit {g:Obj K S} (hg:g ≠ 0)
    (hu:Tropical.IsPowerUnit Menu.R (Menu.single g hg))
    {m n:Menu K S} (h : ∀ p:Price K S,p.pay m ≤ p.pay n) :
    AsymptoticOrder (m:Set (Obj K S)) n := by
  refine AsymptoticOrder.of_iterates (g := g) n.live (fun d _ => ?_)
  exact Menu.compatible.iterates (x := m) (y := n) hu (fun v hv => by
    obtain ⟨p,rfl⟩ := Price.of_tropical hv
    exact h p) d
lemma Menu.mem_sup' {J:Type*} {s:Finset J} (hs:s.Nonempty)
    {f:J → Menu K S} {x:Obj K S} :
    x ∈ s.sup' hs f ↔ ∃ i ∈ s,x ∈ f i := by
  constructor
  · refine Finset.sup'_induction hs f (p := fun m => x ∈ m → ∃ i ∈ s,x ∈ f i) ?_ ?_
    · exact fun _ a _ b => Or.rec a b
    · exact fun i hi hx => ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact (Menu.le_iff.mp (Finset.le_sup' f hi)) hx
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X:Type} [Field K]
variable {Y J:Type}
section
variable [Finite I] [Finite J] [Finite X] [Finite Y]
namespace Raw
variable (K)
lemma label_drop {f:I → S} {g:J → S} (hs:Set.range g ⊆ Set.range f) [Nonempty X] :
    (label K f X).obj.Res (label K g X).obj := by
  rcases isEmpty_or_nonempty J with h|h
  · refine Obj.Res.pure (label_ne _ _ _) ?_
    exact ((Layout.shared g X).pure_const (1:K)).congr (by
      intro x
      change _ = shared _ _ _ x
      simp [shared])
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have:Nonempty I := Nonempty.map j inferInstance
  have hf:((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply Obj.res_obj.mpr
  change (Layout.shared f X).Res (shared I X K) _ (shared J X K)
  rw [Layout.res_iff]
  refine ⟨_,Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z:J → X => if z = y then (1:K) else 0)
lemma label_inj (f:I → S) (e:X ↪ Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  have hf:(Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  apply Obj.res_obj.mpr
  change (Layout.shared f Y).Res (shared I Y K) _ (shared I X K)
  have k:shared I X K = fun a => shared I Y K (fun i => e (a i)) := by
    ext; simp [shared]
  rw [k]
  exact Layout.res_pull _ hf
lemma label_le_bits (f:I → S) [Nonempty X] [Nonempty Y] (h:bits X ≤ bits Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff,rpow_bits,Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact label_inj _ _ e
lemma edge_label (a b:S) :
    (edge K a b X).obj = (label K (fun i:Bool => if i then b else a) X).obj := by
  refine (obj_eq.mpr (.inl ⟨Equiv.boolArrowEquivProd X, ?_, ?_⟩)).symm
  · exact fun _ _ _ h => ⟨h false,h true⟩
  · intro x
    change shared Bool X K x = wire X K (x false,x true)
    simp [shared,wire,eq_comm]
lemma edge_symm (a b:S) :
    (edge K a b X).obj = (edge K b a X).obj := by
  refine obj_eq.mpr (.inl ⟨Equiv.prodComm _ _,fun _ _ _ h => ⟨h.2,h.1⟩, ?_⟩)
  rintro ⟨x,y⟩
  change wire X K (x,y) = wire X K (y,x)
  simp [wire,eq_comm]
end Raw
end
lemma bits_two:bits (Fin 2) = 1 := by norm_num [bits]
namespace Price
variable [Finite I] [Finite J] [Finite X] (p:Price K S)
lemma width_mono {f:I → S} {g:J → S} (h:Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g :=
  p.res (Raw.label_drop _ h)
lemma d_width (g:I → S) (i j:I) : p.d (g i) (g j) ≤ p.width g := by
  rw [d,Raw.edge_label]
  refine p.width_mono ?_
  rintro _ ⟨b,rfl⟩
  dsimp only
  split <;> exact Set.mem_range_self _
lemma d_symm (a b) : p.d a b = p.d b a := by
  rw [d,d,Raw.edge_symm]
lemma label [Nonempty X] (g:I → S) :
    p (Raw.label K g X).obj = p.width g*bits X := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n,hn⟩ := exists_nat_gt
    (p.width g / |p (Raw.label K g X).obj - p.width g*bits X|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n*bits X⌋₊
  have lo:(m:ℝ) ≤ n*bits X :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi:n*bits X ≤ m+1 := (Nat.lt_floor_add_one _).le
  have h1:m*p.width g ≤ n*p (Raw.label K g X).obj := by
    rw [width, ← p.pow, ← p.pow,Raw.label_pow,Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have h2:n*p (Raw.label K g X).obj ≤ ↑(m+1:ℕ)*p.width g := by
    rw [width, ← p.pow, ← p.pow,Raw.label_pow,Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1,h2,mul_le_mul_of_nonneg_right lo (p.width_nonneg g),
    mul_le_mul_of_nonneg_right hi (p.width_nonneg g)]
lemma edge [Nonempty X] (a b:S) :
    p (Raw.edge K a b X).obj = p.d a b*bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl
end Price
lemma Raw.select [Finite I] [Finite X] [Fintype J] [Nonempty J]
    (g:I → S) (r:Raw K S) (hr:r.lay.supp ⊆ Set.range g)
    (L:Layout S X) (hL:L.supp ⊆ Set.range g)
    (u:J → X → K) (hu : ∀ j,r.obj.Res (Raw.of L (u j)).obj) :
    (r.obj*(Raw.label K g J).obj).Res (Raw.of L (∑ j,u j)).obj := by
  let s := (Set.finite_range g).toFinset
  have e:(s:Set S) = Set.range g := Set.Finite.coe_toFinset _
  have sub:Set.range (fun i:s => (i:S)) ⊆ Set.range g := by
    rintro _ ⟨i,rfl⟩
    rw [← e]
    exact i.2
  refine ((Obj.Res.refl _).mul (Raw.label_drop _ sub)).trans ?_
  rw [← Raw.prod_obj,Obj.res_obj,show ∑ j,u j = fun x => ∑ j,u j x by ext; simp]
  exact Layout.res_sum_shared s (hr.trans (le_of_eq e.symm)) (hL.trans (le_of_eq e.symm))
    (fun j => Obj.res_obj.mp (hu j))
lemma Raw.format [Finite I] (g:I → S) (r:Raw K S) [Nonempty r.X]
    (hr:r.lay.supp ⊆ Set.range g) :
    (label K g r.X).obj.Res r.obj := by
  let := Fintype.ofFinite r.X
  let u (x y:r.X) := (if y = x then (1:K) else 0)*r.val x
  have h (x) : (Raw.one K S).obj.Res (Raw.of r.lay (u x)).obj :=
    Obj.Res.pure one_ne_zero ((Layout.pure_eq r.lay.local_id
      (r.lay.local_const _ x)).mul (r.lay.pure_const _))
  have e : ∑ x,u x = r.val := by ext; simp [u]
  have a := Raw.select g (Raw.one K S) (by
      rintro _ ⟨x,y,n⟩
      exact (n trivial).elim) r.lay hr u h
  rw [one_obj,one_mul,e] at a
  exact a
lemma Price.cost [Finite I] (p:Price K S) (r:Raw K S) (g:I → S)
    (hr:r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g*bits r.X := by
  by_cases z:r.obj = 0
  · rw [z,p.zero]; exact mul_nonneg (p.width_nonneg g) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have:Nonempty r.X := ⟨x⟩
  rw [← p.label]
  exact p.res (r.format g hr)
def coin (K S:Type) [Field K] [Finite S] : Obj K S :=
  (Raw.label K id (Fin 2)).obj
section Compare
variable [Finite S]
lemma coin_ne:coin K S ≠ 0 := Raw.label_ne _ _ _
lemma coin_large (x:Obj K S) :
    ∀ᶠ n in atTop,((coin K S)^n).Res x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z:r.obj = 0
  · exact Eventually.of_forall (fun _ => by rw [z]; exact Obj.Res.zero _)
  obtain ⟨i,_⟩ := r.exists_ne z
  have:Nonempty r.X := ⟨i⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (bits r.X))]
    with n hn
  rw [coin,Raw.label_pow]
  refine Obj.Res.trans ?_ (r.format id (by simp))
  apply Raw.label_le_bits
  simpa [bits_fun,bits_two]
lemma coin_unit:Tropical.IsPowerUnit Menu.R (Menu.single (coin K S) coin_ne) := by
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun x:m => coin_large (x:Obj K S))).exists
  exact ⟨n,Dominated.tx (fun x hx => ⟨_,Set.pow_mem_pow (Set.mem_singleton _),hn ⟨x,hx⟩⟩)⟩
lemma AsymptoticOrder.of_prices (U V:Set (Obj K S)) (hu:U.Finite) (hu':Live U)
    (hv:V.Finite) (hv':Live V)
    (h : ∀ (p:Price K S) x,x ∈ U → ∃ y ∈ V,p x ≤ p y) :
    AsymptoticOrder U V :=
  Menu.compare_of_unit coin_ne coin_unit (m := ⟨U,hu,hu'⟩) (n := ⟨V,hv,hv'⟩)
    (fun p => p.pay_le_pay.mpr (h p))
end Compare
lemma relay [Finite X] [Fintype I] [Finite Y] (t:X → K)
    (L M:Layout S X)
    (c:I → X → Y) (a b:I → S)
    (hold : ∀ i,L.At (b i) (c i)) (hnew : ∀ i,M.At (a i) (c i))
    (hsep : ∀ x y,(∀ i,c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i,(Raw.edge K (a i) (b i) Y).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) Y
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj,Obj.res_obj]
  change q.lay.Res q.val M t
  let f:X × X → q.X := fun p => (p.2,fun i => (c i p.1,c i p.2))
  have hf:(M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y:X) : q.val (f (x,y)) = t y*(if x = y then 1 else 0) := by
    change t y * ∏ i,(if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i,c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)
namespace Price
variable (p:Price K S)
lemma relay_cost [Finite X] [Fintype I] [Finite Y] [Nonempty Y]
    (t:X → K) (L M:Layout S X)
    (c:I → X → Y) (a b:I → S)
    (hold : ∀ i,L.At (b i) (c i)) (hnew : ∀ i,M.At (a i) (c i))
    (hsep : ∀ x y,(∀ i,c i x = c i y) → x = y) :
    p (Raw.of M t).obj ≤ p (Raw.of L t).obj+(∑ i,p.d (a i) (b i))*bits Y := by
  refine (p.res (relay t L M c a b hold hnew hsep)).trans ((p.mul_le _ _).trans ?_)
  gcongr
  exact (p.prod_le _ _).trans (by simp only [p.edge,Finset.sum_mul]; rfl)
lemma pure_cost (r:Raw K S) (h:r.lay.Pure r.val) : p r.obj = 0 :=
  le_antisymm ((p.res (Obj.Res.pure one_ne_zero h)).trans p.one.le) (p.nonneg _)
lemma colocate (x:Obj K S') (a:S) :
    p (Obj.map (fun _ => a) x) = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj]
  apply p.pure_cost
  have h:(r.lay.map (fun _ => a)).At a r.val :=
    fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl))
  exact h.pure
lemma width_star [Fintype I] (g:I → S) (a:S) :
    p.width g ≤ ∑ i,p.d a (g i) := by
  let r := Raw.label K g (Fin 2)
  let c (i:I) (x:I → Fin 2) := x i
  have h (i:I) : r.lay.At (g i) (c i) := fun _ _ e => e i rfl
  refine (p.relay_cost r.val (r.lay.map (fun _ => a)) r.lay c g (fun _ => a)
    (fun i => (h i).map _) h (fun _ _ e => funext e)).trans ?_
  change p (Obj.map (fun _ => a) r.obj)+_ ≤ _
  simp_rw [p.colocate,zero_add,bits_two,mul_one]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => p.d_symm _ _))
lemma move (r:Raw K S') (s:Finset S') (hs:r.lay.supp ⊆ s) (f g:S' → S) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj)+(∑ i ∈ s,p.d (f i) (g i))*bits r.X := by
  by_cases z:r.obj = 0
  · rw [z,map_zero,map_zero,p.zero,zero_add]
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..)) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have:Nonempty r.X := ⟨x⟩
  let c (i:s) (x:r.X) := (r.lay.coord i x).out
  have h (i:s) : r.lay.At i (c i) := (r.lay.at_coord i).then_apply _
  have k (y z:r.X) (e : ∀ i,c i y = c i z) : y = z := by
    refine r.lay.separate (fun i => ?_)
    by_cases hi:i ∈ r.lay.supp
    · rw [← r.lay.coord_eq_iff]
      simpa only [c,Layout.coord_out] using congrArg (r.lay.coord i) (e ⟨i,hs hi⟩)
    exact r.lay.rel_of_notMem hi y z
  rw [← Finset.sum_attach]
  exact p.relay_cost r.val (r.lay.map g) (r.lay.map f) c (fun i => f i) (fun i => g i)
    (fun i => (h i).map g) (fun i => (h i).map f) k
lemma empty_sites [IsEmpty S] (x:Obj K S) : p x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z:r.obj = 0
  · rw [z,p.zero]
  obtain ⟨i,_⟩ := r.exists_ne z
  exact p.pure_cost r ((r.lay.pure_const (r.val i)).congr (fun _ =>
    congrArg r.val (r.lay.separate (by simp))))
lemma bound (D:S → S → ℝ) (x:Obj K S) :
    ∃ (M:ℝ) (s:Finset S), ∀ p:Price K S,
      (∀ a ∈ s, ∀ b ∈ s,p.d a b ≤ D a b) → p x ≤ M := by
  rcases isEmpty_or_nonempty S with e | ⟨⟨a⟩⟩
  · exact ⟨0, ∅,fun p _ => (p.empty_sites _).le⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  refine ⟨(∑ i ∈ s,D i a)*bits r.X,insert a s,fun p h => ?_⟩
  have k := p.move r s (by simp [s]) id (fun _ => a)
  rw [Obj.map_id,p.colocate,zero_add] at k
  exact k.trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum (fun _ hi => h _ (Finset.mem_insert_of_mem hi) _ (by simp)))
    (bits_nonneg _))
lemma compact (D:S → S → ℝ) :
    IsCompact {p:Price K S | ∀ a b,p.d a b ≤ D a b} := by
  apply compact_of
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun a =>
      isClosed_iInter (fun b => isClosed_le (continuous_d a b) continuous_const))
  · intro x
    obtain ⟨_,_,h⟩ := bound D x
    exact ⟨_,fun p hp => h p (fun a _ b _ => hp a b)⟩
lemma ultralimit {A:Type*} (D:S → S → ℝ) (f:A → Price K S) (l:Ultrafilter A)
    (h : ∀ a b, ∀ᶠ i in (l:Filter A),(f i).d a b ≤ D a b) :
    ∃ p,Tendsto f (l:Filter A) (𝓝 p) := by
  have lim (x) : ∃ v,Tendsto (fun i => f i x) (l:Filter A) (𝓝 v) := by
    obtain ⟨M,s,hM⟩ := bound D x
    have ev : ∀ᶠ i in (l:Filter A), ∀ a ∈ s, ∀ b ∈ s,(f i).d a b ≤ D a b :=
      (eventually_all_finset _).mpr (fun a _ =>
        (eventually_all_finset _).mpr (fun b _ => h a b))
    obtain ⟨v,_,k⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Set.Icc 0 M) (l.map (fun i => f i x))
      (le_principal_iff.mpr (ev.mono (fun i hi => ⟨(f i).nonneg _,hM _ hi⟩)))
    exact ⟨_,k⟩
  choose v hv using lim
  have t:Tendsto (fun i => (f i:Obj K S → ℝ)) (l:Filter A) (𝓝 v) :=
    tendsto_pi_nhds.mpr hv
  exact ⟨⟨v,closed.mem_of_tendsto t (Eventually.of_forall (fun i => (f i).spec))⟩,
    tendsto_subtype_rng.mpr t⟩
end Price
section Sum
variable [Finite I] [Finite X] [Fintype J] [Nonempty J]
lemma tx_sum (L:Layout S X) (t:J → X → K)
    (g:I → S) (h:L.supp ⊆ Set.range g)
    (V:Set (Obj K S)) (hl:Live V)
    (hV : ∀ j,(Raw.of L (t j)).obj*(Raw.label K g J).obj ∈ V) :
    AsymptoticOrder {(Raw.of L (∑ j,t j)).obj} V := by
  apply tx_of_exact hl
  intro ε he
  obtain ⟨n,hn,hcard⟩ :=
    ((eventually_gt_atTop 0).and (eventually_bits_types J he)).exists
  let w (f:Fin n → J) := tpi (fun i => t (f i))
  have eq (f) : (Raw.of (L.pow n) (w f)).obj = ∏ i,(Raw.of L (t (f i))).obj :=
    Raw.pi_obj (fun i => Raw.of L (t (f i)))
  refine ⟨n,hn,(Raw.of L (∑ j,t j)).power n,Raw.power_obj ..,
    J → Fin (n+1),inferInstance,inferInstance,hcard,
    fun a => ∑ f,if wordType f = a then w f else 0, ?_, ?_⟩
  · intro x
    change ∏ i,(∑ j,t j) (x i) = ∑ _,_
    rw [show (∑ j,t j) = fun y => ∑ j,t j y by ext; simp,Fintype.prod_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [w,ite_apply]
  intro a
  obtain ⟨f,hf⟩ : ∃ f:Fin n → J, ∀ b,wordType b = a → wordType f = a := by
    by_cases k : ∃ f:Fin n → J,wordType f = a
    · exact ⟨_,fun _ _ => k.choose_spec⟩
    · exact ⟨Classical.ofNonempty,fun _ q => (k ⟨_,q⟩).elim⟩
  have hs := (L.supp_pow n).trans h
  refine ⟨_,?_,Raw.select g (Raw.of (L.pow n) (w f)) hs (L.pow n) hs _ (fun b => ?_)⟩
  · rw [eq, ← Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      ⟨fun i => (Raw.of L (t (f i))).obj*(Raw.label K g J).obj,fun i => hV _,
        by simp [Finset.prod_mul_distrib]⟩
  · dsimp only
    split
    next hb =>
      obtain ⟨e,he⟩ := perm_of_wordType_eq ((hf b hb).trans hb.symm)
      rw [eq,eq,Fintype.prod_equiv e _ (fun i => (Raw.of L (t (b i))).obj)
        (fun i => by simp only [he])]
      exact Obj.Res.refl _
    next =>
      rw [(Raw.obj_zero (r := Raw.of _ 0)).mpr rfl]
      exact Obj.Res.zero _
namespace Price
variable (p:Price K S)
lemma sum_hit (L:Layout S X) (t:J → X → K)
    (g:I → S) (h:L.supp ⊆ Set.range g)
    (z:(Raw.of L (∑ j,t j)).obj ≠ 0) :
    ∃ j,(Raw.of L (t j)).obj ≠ 0 ∧
      p (Raw.of L (∑ j,t j)).obj ≤ p (Raw.of L (t j)).obj+p.width g*bits J := by
  have hn : ∃ j,t j ≠ 0 := by
    by_contra! k
    exact Raw.obj_ne.mp z (show ∑ j,t j = _ from Finset.sum_eq_zero (fun _ _ => k _))
  obtain ⟨i,hi⟩ := hn
  let y (j) := (Raw.of L (t j)).obj*(Raw.label K g J).obj
  let V:Menu K S := ⟨Set.range y,Set.finite_range _,
    y i,Set.mem_range_self _,mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve V
  obtain ⟨_,hx,k⟩ := p.tx V.finite V.live
    (tx_sum L t g h _ V.live (fun _ => Set.mem_range_self _))
  rw [← p.label]
  exact ⟨j,(mul_ne_zero_iff.mp hz).1,
    k.trans ((p.le_pay hx).trans (e.le.trans (p.mul_le _ _)))⟩
lemma summation (L:Layout S X) (t:J → X → K)
    (g:I → S) (h:L.supp ⊆ Set.range g) :
    ∃ j,p (Raw.of L (∑ j,t j)).obj ≤ p (Raw.of L (t j)).obj+p.width g*bits J := by
  by_cases z:(Raw.of L (∑ j,t j)).obj = 0
  · rw [z,p.zero]
    exact ⟨Classical.ofNonempty,
      add_nonneg (p.nonneg _) (mul_nonneg (p.width_nonneg _) (bits_nonneg _))⟩
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact ⟨_,b⟩
lemma ρ_sum (L:Layout S X) (t:J → X → K)
    (g:I → S) (h:L.supp ⊆ Set.range g) :
    ∃ j,p.ρ (Raw.of L (∑ j,t j)).obj ≤
      p.ρ (Raw.of L (t j)).obj*2^(p.width g*bits J) := by
  by_cases z:(Raw.of L (∑ j,t j)).obj = 0
  · rw [z,p.ρ_zero]
    exact ⟨Classical.ofNonempty,mul_nonneg (p.nonneg_ρ _) (by positivity)⟩
  obtain ⟨j,hj,k⟩ := p.sum_hit L t g h z
  refine ⟨j,?_⟩
  rw [p.ρ_of z,p.ρ_of hj,← Real.rpow_add (by norm_num:(0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) k
end Price
end Sum
lemma profile (p:Price ℂ Plane) :
    ∃ v:Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L:Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj := by
  let r {X} (L:Layout Plane X) t :=
    if _:Finite X then p.ρ (Raw.of L t).obj else 0
  have eq {X} [Finite X] (L:Layout Plane X) t:r L t = p.ρ (Raw.of L t).obj :=
    dif_pos (by assumption)
  let v:Flat.Profile := {
    ρ := r
    nonneg := by intros; rw [eq]; exact p.nonneg_ρ _
    zero := by intros; rw [eq,Raw.obj_zero.mpr,p.ρ_zero]; rfl
    mono := by intros; rw [eq,eq]; apply p.ρ_res; exact Obj.res_obj.mpr (by assumption)
    prod := by
      intro J _ X _ _ L t
      simp only [eq, ← p.ρ_prod]
      exact congrArg p.ρ (Raw.pi_obj (fun i => Raw.of (L i) (t i)))
    weak := by
      intro s
      let g (i:s) := (i:Plane)
      refine ⟨_,p.width_nonneg g,?_⟩
      intro X _ _ L h J _ _ t
      simp only [eq]
      exact p.ρ_sum L t g (fun _ hx => ⟨⟨_,h hx⟩,rfl⟩)
  }
  exact ⟨v,fun _ _ => eq ..⟩
open WireGeometry
def Price.logPrice [Finite S] (p:Price ℂ S) : LogPrice S where
  val L T := p (Raw.of L T).obj
  d := p.d
  penalty := p.width id
  penalty_nonneg := p.width_nonneg _
  restriction _ h := p.res (Obj.res_obj.mpr h)
  prod L M T U h k := p.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj) (Raw.obj_ne.mpr h) (Raw.obj_ne.mpr k)
  pow L T _ n := by
    change p ((Raw.of L T).power n).obj = _
    rw [Raw.power_obj,p.pow]
  wire _ _ _ _ _ := p.edge _ _
  add {X} _ L {T U} _ _ _ := by
    obtain ⟨j,b⟩ := p.summation L (fun b:Bool => if b then T else U) id (by simp)
    simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
    apply b.trans
    split
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
lemma Price.complex_laws [Fact PriceGeometry] (p:Price ℂ S) : WireLaws p.d := by
  have h {J:Type} [Finite J] [Nonempty J] (f:J → S) : WireLaws (Distance.pull p.d f) := by
    rw [show Distance.pull p.d f = (p.pull f).d from funext
      (fun _ => funext (fun _ => (p.d_pull ..).symm))]
    exact PriceGeometry.laws Fact.out (p.pull f).logPrice
  exact {
    self := fun x => (h ![x]).self 0
    comm := p.d_symm
    triangle := fun x y z => (h ![x,y,z]).triangle 0 1 2
    convex := fun a b z a' b' z' => (h ![a,b,z,a',b',z']).convex 0 1 2 3 4 5
    crossing := fun x y z w t u δ ht hu hl hr a a' m m' =>
      (h ![x,y,z,w,a,a',m,m']).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
  }
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor
section
variable {S X Y:Type} [Fintype X] [Fintype Y]
def SignExpansion (L:Layout S X) (n:ℕ) : Prop :=
  ∀ (I:Type) [Fintype I] (f:I → X → ℂ),
    ∃ c:Fin n → ℤ, ∃ d:Fin n → X → ℤ,
      (∀ x, ∑ j,c j*d j x = 1) ∧
      ∀ j,L.Pure (d j) ∧
        ∑ i, ‖∑ x,d j x*f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2
end
section
variable {S X Y:Type} [Fintype Y]
variable {I:Type} [Fintype I]
private lemma tintSign (f:I → X → ℂ) (s:Finset X) :
    ∃ σ:X → ℤ,(∀ x,σ x = 1 ∨ σ x = -1) ∧
      ∑ i, ‖∑ x ∈ s,σ x*f i x‖ ^ 2 ≤ ∑ i, ∑ x ∈ s, ‖f i x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => Or.inl rfl,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨σ,hσ,h⟩ := ih
    let z (i) := ∑ y ∈ s,σ y*f i y
    obtain ⟨e,he,h'⟩ : ∃ e:ℤ,(e = 1 ∨ e = -1) ∧
        ∑ i, ‖z i+e*f i x‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 + ∑ i, ‖f i x‖ ^ 2 := by
      by_contra! bad
      have p := bad 1 (Or.inl rfl)
      have m := bad (-1) (Or.inr rfl)
      simp only [Int.cast_one,one_mul,Int.cast_neg,neg_mul, ← sub_eq_add_neg] at p m
      have a := Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun i _ => parallelogram_law_with_norm ℂ (z i) (f i x))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_add_distrib] at a
      linarith only [p,m,a]
    let τ (y) := if y = x then e else σ y
    refine ⟨τ,fun y => ?_, ?_⟩
    · unfold τ; split
      · exact he
      · exact hσ y
    have t (i) : ∑ y ∈ insert x s,τ y*f i y = z i+e*f i x := by
      rw [Finset.sum_insert hx,add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have:y ≠ x := by rintro rfl; exact hx hy
        simp [τ,this]
      · simp [τ]
    simp only [t,Finset.sum_insert hx,Finset.sum_add_distrib]
    rw [add_comm]
    exact h'.trans (add_le_add_left h _)
end
section
variable {S X Y:Type} [Fintype X] [Fintype Y]
variable {I:Type} [Fintype I]
private lemma tintMask [DecidableEq X] (f:I → X → ℂ)
    (n:ℕ) (s:Finset X) (hs:s.card < 2^n) :
    ∃ c:Fin n → ℤ, ∃ d:Fin n → X → ℤ,
      (∀ x, ∑ j,c j*d j x = if x ∈ s then 1 else 0) ∧
      ∀ j, ∑ i, ‖∑ x,d j x*f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero,Nat.lt_one_iff,Finset.card_eq_zero] at hs
    exact ⟨0,0,by simp [hs],fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨σ,hσ,h⟩ := tintSign f s
    let d₀ (x) := if x ∈ s then σ x else 0
    obtain ⟨e,t,ht,ht'⟩ : ∃ (e:ℤ) (t:Finset X),t.card < 2^n ∧ ∀ x,
        e*d₀ x+2*(if x ∈ t then 1 else 0) = (if x ∈ s then 1 else 0) := by
      rw [pow_succ] at hs
      have a := Finset.card_filter_add_card_filter_not (s := s) (fun x => σ x = 1)
      by_cases b:(s.filter fun x => σ x = 1).card < 2^n
      · refine ⟨-1,_,b,fun x => ?_⟩
        by_cases hx:x ∈ s <;> rcases hσ x with u|u <;> simp [d₀,hx,u]
      refine ⟨1,s.filter fun x => ¬ σ x = 1,by omega,fun x => ?_⟩
      by_cases hx:x ∈ s <;> rcases hσ x with u|u <;> simp [d₀,hx,u]
    obtain ⟨c,d,hc,hd⟩ := ih t ht
    refine ⟨Fin.cons e (fun j => 2*c j),Fin.cons d₀ d,fun x => ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,mul_assoc, ← Finset.mul_sum,hc,ht']
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        have a (i) : ∑ x,d₀ x*f i x = ∑ x ∈ s,σ x*f i x := by
          simp [d₀,apply_ite Int.cast,ite_mul]
        simp only [a]
        refine h.trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      · simpa only [Fin.cons_succ] using hd j
lemma tint_atom (s:S) (n) (h:Fintype.card X < 2^n) :
    SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c,d,hc,hd⟩ := tintMask f n Finset.univ h
  exact ⟨c,d,by simpa using hc,fun j => ⟨(Layout.at_atom s _).pure,hd j⟩⟩
variable {L:Layout S X} {M:Layout S Y}
lemma SignExpansion.prod {a b} (h:SignExpansion L a) (k:SignExpansion M b) :
    SignExpansion (L.prod M) (b*a) := by
  intro I _ f
  obtain ⟨c,d,hc,hd⟩ := k (I × X) (fun z y => f z.1 (z.2,y))
  let g (j) (i) (x) := ∑ y,d j y*f i (x,y)
  choose u v hu hv using (fun j => h I (g j))
  let C (p:Fin b × Fin a) := c p.1*u p.1 p.2
  let D (p:Fin b × Fin a) := tmul (v p.1 p.2) (d p.1)
  let e := finProdFinEquiv (m := b) (n := a)
  refine ⟨(fun j => C (e.symm j)),(fun j => D (e.symm j)), ?_, ?_⟩
  · rintro ⟨x,y⟩
    rw [← e.sum_comp,Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have row (m n) : C (m,n)*D (m,n) (x,y) =
        (c m*d m y)*(u m n*v m n x) := by
      unfold C D tmul
      ring
    simp_rw [row, ← Finset.mul_sum,hu,mul_one]
    exact hc y
  · intro j
    dsimp only
    rcases e.symm j with ⟨m,n⟩
    refine ⟨(hv m n).1.tmul (hd m).1, ?_⟩
    have row (i) : ∑ z,D (m,n) z*f i z = ∑ x,v m n x*g m i x := by
      rw [Fintype.sum_prod_type]
      simp [D,g,Int.cast_mul,mul_assoc,Finset.mul_sum]
    simp_rw [row,Fintype.sum_prod_type]
    refine (hv m n).2.trans ?_
    simpa only [Fintype.sum_prod_type] using (hd m).2
lemma SignExpansion.pull {b} (k:SignExpansion M b) (e:X ≃ Y) (he:L.Local M e) :
    SignExpansion L b := by
  intro I _ f
  obtain ⟨c,d,hc,hd⟩ := k I (fun i y => f i (e.symm y))
  refine ⟨c,fun j x => d j (e x),fun x => hc _,fun j => ⟨(hd j).1.pull he, ?_⟩⟩
  simpa only [← e.sum_comp,Equiv.symm_apply_apply] using (hd j).2
lemma tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨fun _ => 1,fun _ _ => 1,by simp,fun j => ⟨L.pure_const _, ?_⟩⟩
  rcases isEmpty_or_nonempty X with _|_
  · simp
  · let:Unique X := {default := Classical.ofNonempty,uniq := fun _ => Subsingleton.elim ..}
    simp
lemma tint_pi {A:I → Type} [∀ i,Fintype (A i)] [DecidableEq I]
    (D : ∀ i,Layout S (A i)) {b} (h : ∀ i,SignExpansion (D i) b) :
    SignExpansion (Layout.pi D) (b^Fintype.card I) := by
  generalize hn:Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [pow_zero]
    exact tint_subsingleton
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have hc:Fintype.card {j // j ≠ i} = n := by
      change Fintype.card {j // ¬ j = i} = n
      rw [Fintype.card_subtype_compl,hn]
      simp
    apply ((h i).prod (ih (fun j : {j // j ≠ i} => D j.val) (fun j => h _) hc)).pull
      (Equiv.piSplitAt i A)
    exact fun _ _ _ e => ⟨e i,fun j => e j.val⟩
lemma tint [Fintype S] [Nonempty X] (L:Layout S X) (n) (h:Fintype.card X < 2^n) :
    SignExpansion L (n^Fintype.card S) := by
  classical
  let (s:S) := Fintype.ofFinite (L.Leg s)
  have h' (s) : Fintype.card (L.Leg s) < 2^n :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ (L.coord_surjective s)) h
  exact (tint_pi _ (fun s => tint_atom s n (h' s))).pull L.legEquiv L.local_legEquiv
variable {K:Type} [Field K] [Fintype S]
lemma mask_pow {m:X → K} (hm:L.Pure m) (n:ℕ) :
    ∃ (B:Type) (_:Fintype B),Fintype.card B ≤ (n+1)^Fintype.card X ∧
    ∃ c:B → K, ∃ mask:B → (Fin n → X) → ℤ,
      (∀ z,tpow m n z = ∑ i,c i*mask i z) ∧
      (∀ i,(L.pow n).Pure (mask i)) ∧
      (∀ i z,mask i z = 0 ∨ mask i z = 1) := by
  classical
  obtain ⟨r,f,hf,h⟩ := hm.factor Finset.univ (by simp)
  let g (z:Fin n → X) (s:S) := ∏ j,f s (z j)
  have hpow (z) : tpow m n z = r^n * ∏ s,g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Finset.prod_comm]
  let B:Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z,z,rfl⟩
  let mask (i:B) (z) : ℤ := if i = hit z then 1 else 0
  refine ⟨B,inferInstance, ?_,fun i => r^n * ∏ s,i.val s,mask,fun z => ?_,
    fun i => ?_,by intros; unfold mask; split <;> simp⟩
  · choose p hp using (fun i:B => i.property)
    have inj:Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ,hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow,Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask,hi])]
    simp [mask,hit]
  · let gate (s:S) (z) : ℤ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ,1,gate, ?_,fun z => ?_⟩
    · intro s x y e
      have hxy:g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate,hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate,hit]
      · next hne =>
        have hneq : ¬ ∀ s,i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s,hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)).symm
private lemma tint_pow [Nonempty X] (L:Layout S X) (n:ℕ) :
    SignExpansion (L.pow n) ((n+1)^(Fintype.card X*Fintype.card S)) := by
  rw [pow_mul]
  apply tint
  rw [Fintype.card_fun,Fintype.card_fin]
  calc
    _ ≤ 2^(Fintype.card X*n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,add_comm _ 1,add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n:ℤ)) (by omega) (Fintype.card X)
lemma benign_power [Nonempty X] {m:X × Y → K}
    (hm:(L.prod M).Pure m) (n:ℕ) (f:I → (Fin n → X) → ℂ) :
    ∃ (J:Type) (_:Fintype J),
      Fintype.card J ≤ (n+1)^(Fintype.card (X × Y)+Fintype.card X*Fintype.card S) ∧
      ∃ (c:J → K) (d:J → (Fin n → X) × (Fin n → Y) → ℤ),
        (∀ x y, ∏ j,m (x j,y j) = ∑ b,c b*d b (x,y)) ∧
        ∀ b,((L.pow n).prod (M.pow n)).Pure (d b) ∧
          ∑ i, ∑ y, ‖∑ x,f i x*d b (x,y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B,tB,hB,r,mask,hmask,hpur,hd⟩ := mask_pow hm n
  let g (b:B) (z:I × (Fin n → Y)) (x) :=
    f z.1 x*mask b (fun j => (x j,z.2 j))
  choose c d hc h using (fun b => tint_pow L n _ (g b))
  let J := B × Fin ((n+1)^(Fintype.card X*Fintype.card S))
  let D (a:J) (z:(Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1*mask a.1 (fun j => (z.1 j,z.2 j))
  refine ⟨J,inferInstance, ?_,(fun a => r a.1*c a.1 a.2),D,
    fun x y => ?_,fun a => ⟨?_, ?_⟩⟩
  · simpa [J,pow_add] using Nat.mul_le_mul_right
      ((n+1)^(Fintype.card X*Fintype.card S)) hB
  · rw [Fintype.sum_prod_type]
    refine (hmask (fun j => (x j,y j))).trans (Finset.sum_congr rfl fun b _ => ?_)
    have one:(1:K) = ↑(∑ t,c b t*d b t x) := by rw [hc,Int.cast_one]
    rw [← mul_one (r b),one,Int.cast_sum,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D,Int.cast_mul,mul_assoc]
  · exact ((h a.1 a.2).1.pull ((L.pow n).local_fst (M.pow n))).mul
      ((hpur a.1).pull (fun s _ _ e j => ⟨e.1 j,e.2 j⟩))
  · have act (i y x) : f i x*D a (x,y) = d a.1 a.2 x*g a.1 (i,y) x := by
      simp only [D,g,Int.cast_mul]; ring
    simp_rw [act]
    have cost := (h a.1 a.2).2
    simp only [Fintype.sum_prod_type] at cost
    refine cost.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun y _ =>
      (show ∑ x, ‖g a.1 (i,y) x‖ ^ 2 ≤ ∑ x, ‖f i x‖ ^ 2 from
        Finset.sum_le_sum fun x _ => ?_)).trans (by simp)
    rcases hd a.1 (fun j => (x j,y j)) with e|e
    · simp [g,e]
    · simp [g,e]
end
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X:Type} [Field K]
variable {Y:Type}
def Mask (r s:Raw K S) : Prop :=
  ∃ k:r.X × s.X → ℤ,(r.lay.prod s.lay).Pure k ∧
    (∀ p,k p = 0 ∨ k p = 1) ∧
    ∀ j,s.val j = ∑ᶠ i,r.val i*(k (i,j) : K)
lemma Mask.res {r s:Raw K S} (h:Mask r s) : r.obj.Res s.obj :=
  let ⟨_,hk,_,e⟩ := h
  Obj.res_obj.mpr ⟨_,hk.hom (Int.castRingHom K),e⟩
lemma mask_basis (r:Raw K S) (hz:r.obj ≠ 0) [Finite X] (L:Layout S X) (i:X) :
    ∃ d:K,d ≠ 0 ∧ Mask r (Raw.of L (fun j => if j = i then d else 0)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨x,z⟩ := r.exists_ne hz
  refine ⟨r.val x,z,_,Layout.pure_eq (r.lay.prod L).local_id
    ((r.lay.prod L).local_const _ (x,i)),?_,?_⟩
  · intro; split <;> simp
  · intro j
    change (if j = i then _ else _) = _
    simp [finsum_eq_sum_of_fintype,ite_and]
def Receives (A:Alpha K S) (V:Set (Obj K S)) : Prop :=
  ∀ m:ℕ,0 < m → ∀ x ∈ V^m, ∃ r:Raw K S,r.obj = x ∧
    ∀ (n:ℕ),0 < n → ∀ s:Raw K S,Mask (r.power n) s → (m*n,s.obj) ∈ A
section
variable {A:Alpha K S} {V:Set (Obj K S)}
lemma Receives.complete (h:Receives A V) (hl:Live V) : Complete A := by
  apply complete_of_basis
  intro m hm X _ L i
  obtain ⟨x,hx,z⟩ := hl.pow m
  obtain ⟨r,rfl,hr⟩ := h m hm x hx
  obtain ⟨d,hd,k⟩ := mask_basis (r.power 1) (by rwa [Raw.power_obj,pow_one]) L i
  exact ⟨d,hd,by simpa using hr _ Nat.one_pos _ k⟩
variable [Finite S]
lemma rate_mask (hc:Complete A) {m:ℕ} (hm:0 < m)
    (r s:Raw K S) (h:r.obj.Res s.obj)
    (g : ∀ n:ℕ,0 < n → ∀ z:Raw K S,Mask (r.power n) z → (m*n,z.obj) ∈ A) :
    Rate A m s.obj 0 := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨k,hk,e⟩ := (Layout.res_iff ..).mp (Obj.res_obj.mp h)
  apply rate_of_exact hc hm
  intro ε he
  obtain ⟨n,hn,np⟩ := ((eventually_gt_atTop 0).and
    (eventually_poly_le (Fintype.card (r.X × s.X))
      (show 0 < ε*m by positivity))).exists
  obtain ⟨B,_,hB,c,k',sync,pure,zeroone⟩ := TensorHeight.mask_pow hk n
  let mask (b:B) (z:(Fin n → r.X) × (Fin n → s.X)) :=
    k' b (fun i => (z.1 i,z.2 i))
  have sync' (x:Fin n → r.X) (y:Fin n → s.X) :
      ∏ i,k (x i,y i) = ∑ b,c b*mask b (x,y) :=
    sync (fun i => (x i,y i))
  let t b y := ∑ x,tpow r.val n x*(mask b (x,y) : K)
  have sum (y) : tpow s.val n y = ∑ b,c b*t b y := by
    simp_rw [tpow_apply,e,Fintype.prod_sum,Finset.prod_mul_distrib,sync',Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [t,Finset.mul_sum,mul_left_comm]
  have masks (b) : Mask (r.power n) (Raw.of (s.lay.pow n) (t b)) := by
    refine ⟨mask b,(pure b).pull (fun _ _ _ h i => ⟨h.1 i,h.2 i⟩),fun _ => zeroone b _,?_⟩
    intro y
    rw [finsum_eq_sum_of_fintype]
  refine ⟨n,hn,?_⟩
  rw [← Raw.power_obj]
  refine (Single.of_sum (s.lay.pow n) _ t c sum
    (fun b => Single.atom (g n hn _ (masks b)) (by positivity))).mono Set.Subset.rfl ?_
  rw [add_zero,Nat.cast_mul,← mul_assoc]
  rcases isEmpty_or_nonempty B with _|_
  · rw [bits_subsingleton]; positivity
  · rw [bits_le_iff]
    exact le_trans (by exact_mod_cast hB) np
lemma AsymptoticSpan.mask {x:Obj K S} (buy:AsymptoticSpan x V) (hl:Live V) (h:Receives A V) :
    Rate A 1 x 0 := by
  have hc := h.complete hl
  refine (buy_iff.mp buy).substitute hc Nat.one_pos ?_
  rintro m z ⟨y,hy,k⟩ hm
  obtain ⟨r,rfl,g⟩ := h m hm y hy
  obtain ⟨s,rfl⟩ := z.exists_rep
  exact rate_mask hc hm _ _ k g
end
variable {F:Type} [Field F] (σ:K →+* F)
lemma Raw.unbase [Finite X] (L:Layout S X) (t:X → F)
    (x:Obj K S) (h:(of L t).obj = Obj.base σ x) :
    ∃ u:X → K,(of L u).obj = x ∧ ∀ i,σ (u i) = t i := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← base_obj] at h
  rcases obj_eq.mp h with ⟨e,he,k⟩ | ⟨z,k⟩
  · exact ⟨fun i => r.val (e i),obj_eq.mpr (.inl ⟨e,he,fun _ => rfl⟩),fun i => (k i).symm⟩
  · refine ⟨0,(obj_zero.mpr rfl).trans ((base_obj_zero σ).mp (obj_zero.mpr k)).symm,?_⟩
    change t = 0 at z
    simp [z]
lemma ShortEntry.base {c:ℝ} {x:K} (h:ShortEntry c x) : ShortEntry c (σ x) := by
  intro hf
  obtain ⟨hx,g⟩ := h (NumberField.of_ringEquiv _ _ σ.rangeRestrictFieldEquiv.symm)
  exact ⟨hx.map σ.toIntAlgHom,fun τ => g (τ.comp σ)⟩
lemma DualBound.unbase {A:Set (Obj K S)} {B:Set (Obj F S)}
    {c b:ℝ} {x:Obj K S}
    (t:DualBound B c b (Obj.base σ x)) (g:B ⊆ Obj.base σ '' A) :
    DualBound A c b x := by
  rintro X _ L v rfl
  obtain ⟨W,n,m,h⟩ := t _ L (fun i => σ (v i)) rfl
  have lift (w) (hw:w ∈ W) : ∃ u:X → K,(Raw.of L u).obj ∈ A ∧ ∀ i,σ (u i) = w i := by
    obtain ⟨y,hy,e⟩ := g (m w hw)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ L w y e.symm
    exact ⟨_,hy,k⟩
  choose! u hu e using lift
  refine Tests.of_family W u n hu (fun f hf k => σ.injective ?_)
  rw [map_zero,map_sum]
  simp_rw [map_mul]
  refine h (fun i => σ (f i)) (fun i => (hf i).base _) (fun w hw => ?_)
  simpa [map_sum,e w hw] using congrArg σ (k w hw)
lemma Mask.unbase (r:Raw K S) (s:Raw F S) (h:Mask (r.base σ) s) :
    ∃ x:Obj K S,r.obj.Res x ∧ Obj.base σ x = s.obj := by
  let := Fintype.ofFinite r.X
  obtain ⟨k,hk,d,e⟩ := h
  let t (j:s.X) := ∑ i,r.val i*(k (i,j) : K)
  have m:Mask r (Raw.of s.lay t) :=
    ⟨k,hk,d,fun _ => by rw [finsum_eq_sum_of_fintype]⟩
  have eq:(fun j => σ (t j)) = s.val := by
    funext j
    rw [e,finsum_eq_sum_of_fintype]
    simp only [t,map_sum,map_mul,map_intCast]
  exact ⟨_,m.res,congrArg (fun v => (Raw.of s.lay v).obj) eq⟩
lemma Raw.base_power (r:Raw K S) (n:ℕ) :
    (r.power n).base σ = (r.base σ).power n :=
  congrArg (Raw.of (r.lay.pow n)) (funext (fun x => _root_.map_prod σ (fun i => r.val (x i)) Finset.univ))
variable {V:Set (Obj K S)}
def basePkt (p:ℕ × Obj K S) : ℕ × Obj F S := (p.1,Obj.base σ p.2)
lemma receives_base :
    Receives (basePkt σ '' Packets V) (Obj.base σ '' V) := by
  intro m _ x hx
  rw [← Set.image_pow] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := y.exists_rep
  refine ⟨r.base σ,rfl,fun n _ s h => ?_⟩
  rw [← Raw.base_power] at h
  obtain ⟨z,hz,e⟩ := h.unbase σ _ _
  refine ⟨(m*n,z),⟨_,?_,hz⟩,Prod.ext rfl e⟩
  change _ ∈ V^(m*n)
  rw [pow_mul,Raw.power_obj]
  exact Set.pow_mem_pow hy
lemma words_base {A:Alpha K S} {B:Alpha F S} (h:B ⊆ basePkt σ '' A)
    (n:ℕ) :
    Words B n ⊆ Obj.base σ '' Words A n := by
  rintro _ ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  have e (i) : ∃ x,(l i,x) ∈ A ∧ Obj.base σ x = w i := by
    obtain ⟨⟨m,x⟩,hx,k⟩ := h (hw i)
    change (m,_) = _ at k
    obtain ⟨rfl,g⟩ := Prod.mk.inj k
    exact ⟨_,hx,g⟩
  choose x hx g using e
  exact ⟨_,⟨_,inferInstance,_,_,hl,hx,rfl,rfl⟩,by rw [map_prod]; simp [g]⟩
lemma Live.base (h:Live V) : Live (Obj.base σ '' V) :=
  let ⟨_,hx,z⟩ := h
  ⟨_,⟨_,hx,rfl⟩,by simpa using z⟩
lemma AsymptoticSpan.unbase [Finite S] {x:Obj K S}
    (buy:AsymptoticSpan (Obj.base σ x) (Obj.base σ '' V)) (hl:Live V) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  intro c hc ε he
  obtain ⟨D,hD,h,t⟩ := buy.mask (hl.base σ) (receives_base σ) c hc ε he
  have := hD.fintype
  choose a ha e using fun d:D => h d.2
  refine ⟨Set.range a,Set.finite_range _,Set.range_subset_iff.mpr ha,?_⟩
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.unbase σ (words_base σ (fun d hd => ⟨_,Set.mem_range_self ⟨d,hd⟩,e _⟩) _)
lemma AsymptoticOrder.unbase {U:Set (Obj K S)}
    (t:AsymptoticOrder (Obj.base σ '' U) (Obj.base σ '' V)) (hl:Live V) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z k
  by_cases z0:z = 0
  · rw [z0]; exact AsymptoticSpan.zero _
  have sl := Live.singleton ((mul_ne_zero_iff.mp (k.ne z0)).1)
  refine AsymptoticSpan.unbase σ ?_ (sl.mul ((hl.map f).pow _))
  have eq (W:Set (Obj K S)) :
      (Obj.map f '' (Obj.base σ '' W))^m =
      Obj.base σ '' (Obj.map f '' W)^m := by
    rw [Set.image_pow,Set.image_image,Set.image_image]
    simp_rw [Obj.map_base]
  rw [Set.image_mul,Set.image_singleton,← eq]
  refine t _ f m (Obj.base σ x) (by rw [eq]; exact ⟨_,hx,rfl⟩) _ _ ?_
  rw [← map_mul]
  exact k.base σ
def Menu.base:Menu K S →* Menu F S where
  toFun m := ⟨_,m.finite.image _,m.live.base σ⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1:Set (Obj K S)) = 1
    rw [Set.image_one,map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)
lemma Menu.base_single {x:Obj K S} (hx:x ≠ 0) :
    base σ (single x hx) = single (Obj.base σ x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton
lemma Raw.base_label [Finite I] (g:I → S) [Finite X] :
    (label K g X).base σ = label F g X := by
  refine congrArg (of (Layout.shared g X)) (funext (fun x => ?_))
  change σ (shared _ _ _ x) = shared _ _ _ x
  unfold shared
  split <;> simp
lemma Raw.base_edge (a b:S) [Finite X] :
    (edge K a b X).base σ = edge F a b X := by
  refine congrArg (of (Layout.wire a b X)) (funext (fun x => ?_))
  change σ (wire _ _ x) = wire _ _ x
  unfold wire
  split <;> simp
lemma Menu.base_coin [Finite S] :
    base σ (single (coin K S) coin_ne) = single (coin F S) coin_ne := by
  apply SetLike.coe_injective
  rw [base_single]
  simp only [coe_single,coin,← Raw.base_obj,Raw.base_label]
lemma extend_finite [Finite S] (p:Price K S) :
    ∃ q:Price F S, ∀ x,q (Obj.base σ x) = p x := by
  obtain ⟨v,hv,h⟩ := Menu.compatible.extend_image p.tropical (Menu.base σ)
    (fun _ _ => SetLike.coe_injective (Set.image_union ..))
    (fun _ m t => AsymptoticOrder.unbase σ t m.live) (by rw [Menu.base_coin]; exact coin_unit)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,fun x => ?_⟩
  by_cases z:x = 0
  · simp [z]
  simpa [Menu.base_single] using h (Menu.single x z)
lemma glue [Nonempty S] (D:S → S → ℝ)
    (C:Finset S → Set (Price K S)) (hc : ∀ s,IsClosed (C s))
    (hm:Antitone C)
    (he : ∀ s:Finset S, [Nonempty s] → ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s,p.d a b = D a b) :
    ∃ p:Price K S,p.d = D ∧ ∀ s,p ∈ C s := by
  have h (s) : ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s,p.d a b = D a b := by
    let s' := insert (Classical.arbitrary S) s
    have:Nonempty s' := ⟨_,Finset.mem_insert_self _ _⟩
    have le:s ≤ s' := Finset.subset_insert _ _
    obtain ⟨p,hp,g⟩ := he s'
    exact ⟨_,hm le hp,fun _ ha _ hb => g _ (le ha) _ (le hb)⟩
  choose f hf hd using h
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop:Filter (Finset S))
  have ev (a b) : ∀ᶠ s in (l:Filter (Finset S)),(f s).d a b = D a b :=
    ((eventually_ge_atTop ({a,b} : Finset S)).filter_mono hl).mono (fun s hs =>
      hd s a (hs (by simp)) b (hs (by simp)))
  obtain ⟨p,hp⟩ := Price.ultralimit D f l (fun a b => (ev a b).mono (fun _ e => e.le))
  exact ⟨p,funext (fun a => funext (fun b =>
    (isClosed_eq (Price.continuous_d a b) continuous_const).mem_of_tendsto hp (ev a b))),
    fun s => (hc s).mem_of_tendsto hp
      (((eventually_ge_atTop s).filter_mono hl).mono (fun t h => hm h (hf t)))⟩
lemma extended_d (p:Price K S) (q:Price F S)
    (h : ∀ x,q (Obj.base σ x) = p x) :
    q.d = p.d := by
  funext a b
  rw [Price.d,Price.d,← h,← Raw.base_obj,Raw.base_edge]
lemma extend_field (p:Price K S) :
    ∃ q:Price F S, ∀ x,q (Obj.base σ x) = p x := by
  rcases isEmpty_or_nonempty S with _|_
  · exact extend_finite σ p
  let C (s:Finset S) : Set (Price F S) :=
    {q | ∀ x:Obj K S,x.supp ⊆ s → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono:Antitone C := fun _ _ h _ hq x hx => hq x (hx.trans h)
  obtain ⟨q,_,hq⟩ := glue p.d C closed mono (by
    intro s _
    let i:s → S := Subtype.val
    obtain ⟨v,hv⟩ := extend_finite σ (p.pull i)
    let f (a:S) : s := if h:a ∈ s then ⟨a,h⟩ else Classical.ofNonempty
    have eq:Set.EqOn (i ∘ f) id s := fun _ ha => by simp [i,f,Finset.mem_coe.mp ha]
    refine ⟨v.pull f, ?_,fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply,Obj.map_base,hv,Price.pull_apply,Obj.map_map,
        Obj.map_congr (eq.mono hx),Obj.map_id]
    · rw [Price.d_pull,extended_d σ _ _ hv,Price.d_pull]
      exact congrArg₂ p.d (eq ha) (eq hb))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩
lemma wirelaws [Fact WireGeometry.PriceGeometry] (f:K →+* ℂ) (p:Price K S) :
    WireGeometry.WireLaws p.d := by
  obtain ⟨q,hq⟩ := extend_field f p
  rw [← extended_d f p q hq]
  exact q.complex_laws
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X:Type} [Field K]
lemma AsymptoticSpan.unmap {x:Obj K S} {i:S → S'} {f:S' → S}
    {Y:Set (Obj K S')} {Z:Set (Obj K S)}
    (h:AsymptoticSpan (Obj.map i x) Y) (hi:Function.LeftInverse f i)
    (g:(Packets Y).pre i ⊆ Packets Z) :
    AsymptoticSpan x Z := by
  intro c ε he
  obtain ⟨A,hf,ha,t⟩ := h c ε he
  refine ⟨A.pre i,Alpha.finite_pre hf hi,fun p hp => g (ha hp), ?_⟩
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.word_unmap hi
lemma AsymptoticOrder.retract {i:S → S'}
    {A Z:Set (Obj K S)} {Y:Set (Obj K S')}
    (h:AsymptoticOrder (Obj.map i '' A) Y)
    [Finite I] [Nonempty I] (f:I → S' → S)
    (hf : ∀ j,Function.LeftInverse (f j) i)
    (g : ∀ (m:ℕ) y,y ∈ Y^m → ∃ j,Obj.map (f j) y ∈ Z^m) :
    AsymptoticOrder A Z := by
  intro T _ _ r m x hx s z hr
  let d:T → I → T := fun a _ => a
  let e:I → (I → T) → T := fun j u => u j
  have hed (j) : Function.LeftInverse (e j) d := fun _ => rfl
  let b:S' → I → T := fun s j => r (f j s)
  have hx':Obj.map d x ∈ (Obj.map b '' (Obj.map i '' A))^m := by
    rw [← Set.image_pow] at hx
    rw [← Set.image_pow, ← Set.image_pow]
    obtain ⟨x,hx,rfl⟩ := hx
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    rw [Obj.map_map,Obj.map_map,
      show b ∘ i = d ∘ r from funext (fun _ => funext (fun j => congrArg r (hf j _)))]
  have hr' := hr.map d
  rw [map_mul] at hr'
  refine (h _ b m _ hx' _ _ hr').unmap (hed Classical.ofNonempty) ?_
  rintro ⟨n,u⟩ ⟨w,hw,k⟩
  change w.Res (Obj.map d u) at k
  rw [mul_pow,Set.singleton_pow, ← pow_mul, ← Set.image_pow] at hw
  obtain ⟨_,rfl,_,⟨y,hy,rfl⟩,rfl⟩ := hw
  obtain ⟨j,hj⟩ := g _ _ hy
  have mvd:Obj.map (e j) (Obj.map b y) = Obj.map r (Obj.map (f j) y) := by
    rw [Obj.map_map,Obj.map_map]
    rfl
  have k' := k.map (e j)
  rw [map_mul,map_pow,mvd,Obj.leftInverse_map (hed j),Obj.leftInverse_map (hed j)] at k'
  refine ⟨_,?_,k'⟩
  rw [mul_pow,Set.singleton_pow, ← pow_mul, ← Set.image_pow]
  exact Set.mul_mem_mul rfl ⟨_,hj,rfl⟩
lemma balance {k m:ℕ} (hk:0 < k) (w:Fin (k*m) → ℝ) (b M:ℝ)
    (hw : ∀ i,w i ∈ Set.Icc 0 M)
    (h : ∑ i,w i ≤ m*b) :
    ∃ e:Fin m × Fin k ≃ Fin (k*m), ∀ i, ∑ j,w (e (i,j)) ≤ b+M := by
  obtain _|k := k
  · cases hk
  let e := (Equiv.prodComm (Fin m) (Fin (k+1))).trans
    (finProdFinEquiv.trans (Tuple.sort w))
  refine ⟨e,fun i => ?_⟩
  have dif (i') : ∑ j,w (e (i,j)) ≤ ∑ j,w (e (i',j))+M := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun j => w (e (i',j)))]
    refine add_le_add ((Finset.sum_le_sum (fun j _ => ?_)).trans
      (le_add_of_nonneg_left (hw _).1)) (hw _).2
    refine Tuple.monotone_sort w (a := finProdFinEquiv (j.castSucc,i))
      (b := finProdFinEquiv (j.succ,i')) ?_
    change i.val+m*j.val ≤ i'.val+m*(j.val+1)
    rw [Nat.mul_add,Nat.mul_one];omega
  have sum : ∑ i', ∑ j,w (e (i',j)) = ∑ a,w a :=
    (Fintype.sum_prod_type (fun p => w (e p))).symm.trans (e.sum_comp _)
  have hm:0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [← mul_le_mul_iff_right₀ hm,mul_add]
  have d := Finset.sum_le_sum (s := Finset.univ) (fun i' _ => dif i')
  simp only [Finset.sum_add_distrib,sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at d
  exact d.trans (add_le_add h le_rfl)
section
variable [Fintype I] [Nonempty I] (p:Price K S)
  (i:S → S') (f:I → S' → S)
  (hf : ∀ j,Function.LeftInverse (f j) i)
  (t:I → ℝ) (ht : ∀ j,0 ≤ t j) (hone : ∑ j,t j = 1)
lemma some_le_average (ht : ∀ j,0 ≤ t j) (hone : ∑ j,t j = 1) (c:I → ℝ) :
    ∃ j,c j ≤ ∑ l,t l*c l := by
  obtain ⟨j,hj⟩ := Finite.exists_min c
  exact ⟨j,calc
    c j = ∑ l,t l*c j := by rw [← Finset.sum_mul,hone,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (hj _) (ht _))⟩
lemma stretch_bound (hf : ∀ j,Function.LeftInverse (f j) i) (t:I → ℝ) (ht : ∀ j,0 ≤ t j) (hone : ∑ j,t j = 1) (A:Menu K S) (Y:Menu K S') (b:ℝ)
    (hb : ∀ y ∈ Y, ∑ j,t j*p (Obj.map (f j) y) ≤ b)
    (h:Menu.R (Menu.map i A) Y) :
    p.pay A ≤ b := by
  let W := Finset.univ.sup' Finset.univ_nonempty (fun j => Menu.map (f j) Y)
  have mem (j) (y) (hy:y ∈ Y) : Obj.map (f j) y ∈ W :=
    (Menu.mem_sup' _).mpr ⟨j,Finset.mem_univ _,Menu.mem_map.mpr ⟨y,hy,rfl⟩⟩
  let M := p.pay W
  apply Tropical.le_of_amortized M
  intro k hk
  let Z:Menu K S := ⟨{x | x ∈ W^k ∧ p x ≤ k*b+M},((W^k).finite).subset
    (fun _ hx => hx.1),by
      obtain ⟨y,hy,z⟩ := Y.live
      obtain ⟨j,hj⟩ := some_le_average t ht hone (fun j => p (Obj.map (f j) y))
      refine ⟨_,⟨Menu.pow_mem (mem j y hy) k,?_⟩,pow_ne_zero k (by simpa using z)⟩
      rw [p.pow]
      exact (mul_le_mul_of_nonneg_left (hj.trans (hb y hy)) (by positivity)).trans
        (le_add_of_nonneg_right (p.pay_nonneg _))⟩
  rw [← p.pay_pow]
  suffices H:Menu.R (A^k) Z from
    (p.pay_tx H).trans (p.pay_le.mpr (fun _ hx => hx.2))
  have hk':Menu.R (Menu.map i (A^k)) (Y^k) := by
    rw [map_pow]
    exact AsymptoticOrder.pow h _
  refine AsymptoticOrder.retract hk' f hf ?_
  intro m y hy
  rw [Menu.coe_pow, ← pow_mul] at hy
  obtain ⟨w,hw,rfl⟩ := Set.mem_pow_iff_prod.mp hy
  obtain ⟨j,hj⟩ := some_le_average t ht hone (fun j => ∑ l,p (Obj.map (f j) (w l)))
  simp_rw [Finset.mul_sum] at hj
  rw [Finset.sum_comm] at hj
  let x := fun l => Obj.map (f j) (w l)
  have hx (l) : x l ∈ W := mem _ _ (hw l)
  have tot : ∑ l,p (x l) ≤ m*(k*b) := by
    calc
      _ ≤ ∑ _l:Fin (k*m),b := hj.trans (Finset.sum_le_sum (fun _ _ => hb _ (hw _)))
      _ = _ := by simp; ring
  obtain ⟨e,he⟩ := balance hk (fun l => p (x l)) _ M
    (fun l => ⟨p.nonneg _,p.le_pay (hx l)⟩) tot
  refine ⟨j,Set.mem_pow_iff_prod.mpr ⟨fun u => ∏ l,x (e (u,l)),fun u =>
    ⟨Set.mem_pow_iff_prod.mpr ⟨_,fun _ => hx _,rfl⟩,
      (p.prod_le _ _).trans (he u)⟩,?_⟩⟩
  rw [map_prod]
  exact (Fintype.prod_prod_type (fun a => x (e a))).symm.trans (e.prod_comp _)
lemma stretch_finite (hf : ∀ j,Function.LeftInverse (f j) i) (t:I → ℝ) (ht : ∀ j,0 ≤ t j) (hone : ∑ j,t j = 1) [Finite S'] :
    ∃ q:Price K S',q.pull i = p ∧
      ∀ x,q x ≤ ∑ j,t j*p (Obj.map (f j) x) := by
  let r x := ∑ j,t j*p (Obj.map (f j) x)
  let L (m:Menu K S') b := ∃ A,Menu.map i A = m ∧ p.pay A = b
  let U (m:Menu K S') b := ∀ x ∈ m,r x ≤ b
  have c:Tropical.Constraints L U := {
    one := ⟨1,map_one _,p.pay_one⟩
    upper := by
      rintro _ _ ⟨A,rfl,rfl⟩ _ ⟨x,hx,rfl⟩
      have e (j) := Obj.leftInverse_map (hf j) x
      simp only [r,e,← Finset.sum_mul,hone,one_mul]
      exact p.le_pay hx
    mul := by
      rintro _ _ _ _ ⟨A,rfl,rfl⟩ ⟨B,rfl,rfl⟩
      exact ⟨_,map_mul _ _ _,p.pay_mul _ _⟩
    mul_upper := by
      rintro m n a b ha hb _ ⟨x,hx,y,hy,rfl⟩
      refine le_trans ?_ (add_le_add (ha x hx) (hb y hy))
      unfold r
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [map_mul,← mul_add]
      exact mul_le_mul_of_nonneg_left (p.mul_le _ _) (ht j)
    sup := by
      rintro _ _ _ _ ha hb x (h|h)
      · exact le_max_of_le_left (ha x h)
      · exact le_max_of_le_right (hb x h)
  }
  have up {x} (h:x ≠ 0) : U (Menu.single x h) (r x) := fun _ hy => (congrArg r hy).le
  obtain ⟨v,hv,he,hb⟩ := Menu.compatible.extend coin_unit (up coin_ne) c (by
    rintro _ Y _ b ⟨A,rfl,rfl⟩
    exact stretch_bound p i f hf t ht hone A Y b)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,Price.ext_pay (fun A => (q.pay_pull i A).trans (he _ _ ⟨_,rfl,rfl⟩)),
    fun x => ?_⟩
  by_cases z:x = 0
  · simp [z]
  rw [← q.pay_single z]
  exact hb _ _ (up z)
end
lemma stretch [Finite S'] (p:Price K S) (i:S → S') (f g:S' → S)
    (hf:Function.LeftInverse f i) (hg:Function.LeftInverse g i)
    (t:ℝ) (ht:t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q:Price K S',q.pull i = p ∧
      ∀ x,q x ≤ (1-t)*p (Obj.map f x)+t*p (Obj.map g x) := by
  simpa [Fintype.sum_bool] using stretch_finite p i (fun b:Bool => cond b f g)
    (by rintro (_|_); exact hg; exact hf) (fun b => cond b (1-t) t)
    (by rintro (_|_); exact ht.1; exact sub_nonneg.mpr ht.2) (by simp)
end OAI.Transcendence.Schanuel.TensorPrice
section
open Filter
namespace OAI.Transcendence.Tensor.Diagonal
namespace Crossing
abbrev Label (w:ℕ) := Fin (2^w)
abbrev Table (w u v:ℕ) := Label w → Label u → Label v → ℤ
structure Term (w:ℕ) where
  u:ℕ
  v:ℕ
  width:u+v ≤ w
  t₁:Table w u v
  t₂:Table w u v
  t₃:Table w u v
  t₄:Table w u v
  e:ℤ
def Term.contract {w} (t:Term w) (x₁ x₂ x₃ x₄:Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b*t.t₂ x₂ i a*t.t₃ x₃ j a*t.t₄ x₄ j b
def Term.Small {w} (t:Term w) (C:ℕ) : Prop :=
  |t.e| ≤ (C*w:ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2^(C*w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2^(C*w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2^(C*w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2^(C*w))
end Crossing
open Crossing
def CrossingRule:Prop :=
  ∀ A D:ℕ,0 < D → ∃ C:ℕ, ∀ᶠ w:ℕ in atTop,
    ∃ (r:ℕ) (t:Fin r → Term w),
      r ≤ 2^(w/D) ∧
      (∀ i,(t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄:Label w, ∃ z:ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1:ℝ) else 0)
         - (∑ i,(2:ℝ)^(t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2^(A*w)*z| ≤ (2^(A*w))⁻¹
structure NoCrossing:Prop where
  impossible : ¬ CrossingRule
end OAI.Transcendence.Tensor.Diagonal
end
namespace OAI.Transcendence.Shared.SpectralBooks
def IsSegment {X:Type*} [MetricSpace X] (γ:ℝ → X) (x y:X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y
def IsGeodesic (X:Type*) [MetricSpace X] : Prop :=
  ∀ x y:X, ∃ γ,IsSegment γ x y
section
open Set
variable {X:Type*} [MetricSpace X]
def SectorFraction (a b z:X) (t:ℝ) : Prop :=
  dist a z = t*dist a b ∧ dist z b = (1-t)*dist a b
def SectorBusemann (X:Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w:X, ∀ t ∈ Icc (0:ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t)*dist a a'+t*dist b b'
def sectorSegment (g:IsGeodesic X) (a b:X) : ℝ → X := (g a b).choose
lemma sectorSegment_fraction (g:IsGeodesic X) (a b:X) {t:ℝ} (ht:t ∈ Icc 0 1) :
    SectorFraction a b (sectorSegment g a b t) t := by
  have h:IsSegment (sectorSegment g a b) a b := (g a b).choose_spec
  constructor
  · calc
      dist a _ = dist (sectorSegment g a b 0) (sectorSegment g a b t) := by rw [h.1]
      _ = _ := by simpa [abs_of_nonneg ht.1] using h.2.2 0 (by norm_num) t ht
  · calc
      dist _ b = dist (sectorSegment g a b t) (sectorSegment g a b 1) := by rw [h.2.1]
      _ = _ := by simpa [abs_of_nonpos (sub_nonpos.mpr ht.2)] using h.2.2 t ht 1 (by norm_num)
lemma SectorBusemann.fraction_unique (hB:SectorBusemann X) {a b z w:X} {t:ℝ}
    (ht:t ∈ Icc 0 1) (hz:SectorFraction a b z t) (hw:SectorFraction a b w t) :
    z = w := by
  exact dist_le_zero.mp (by simpa using hB a b a b z w t ht hz hw)
def sectorDomain (D:Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ∈ D}
private lemma sectorRatio_mem {u v:ℝ} (hu:0 ≤ u) (hv:0 ≤ v) :
    v/(u+v) ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · simp [← h]
  exact ⟨div_nonneg hv h.le,(div_le_one h).mpr (by linarith)⟩
def sectorMap (g:IsGeodesic X) (a b:ℝ → X) (p:ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))
lemma sectorMap_boundary_dist (g:IsGeodesic X) {a b:ℝ → X} {D:Set ℝ} {c:ℝ}
    (hsep : ∀ r ∈ D,dist (a r) (b r) = c*r) {p:ℝ × ℝ} (hp:p ∈ sectorDomain D) :
    dist (a (p.1+p.2)) (sectorMap g a b p) = c*p.2 ∧
    dist (sectorMap g a b p) (b (p.1+p.2)) = c*p.1 := by
  obtain ⟨hu,hv,hD⟩ := hp
  obtain ⟨ha,hb⟩ := sectorSegment_fraction g (a (p.1+p.2)) (b (p.1+p.2))
    (sectorRatio_mem hu hv)
  change dist _ (sectorMap g a b p) = _ at ha
  change dist (sectorMap g a b p) _ = _ at hb
  rw [hsep _ hD] at ha hb
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · have hu0:p.1 = 0 := by linarith
    have hv0:p.2 = 0 := by linarith
    simpa [hu0,hv0] using And.intro ha hb
  · constructor
    · rw [ha]
      field_simp
    · rw [hb]
      field_simp
      ring
private lemma radial_fraction {a:ℝ → X} {D:Set ℝ} {A:ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D,dist (a r) (a s) = |r-s| * A)
    {r s t:ℝ} (hr:r ∈ D) (hs:s ∈ D) (ht:t ∈ Icc 0 1)
    (hi:(1-t)*r+t*s ∈ D) :
    SectorFraction (a r) (a s) (a ((1-t)*r+t*s)) t := by
  constructor
  · rw [ha _ hr _ hi,ha _ hr _ hs,show r-((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul,abs_of_nonneg ht.1]
    ring
  · rw [ha _ hi _ hs,ha _ hr _ hs,show (1-t)*r+t*s-s = (1-t)*(r-s) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
lemma sectorMap_affine (g:IsGeodesic X) (hB:SectorBusemann X)
    {a b:ℝ → X} {D:Set ℝ} (hD:Convex ℝ D) {A B c:ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D,dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ D, ∀ s ∈ D,dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ D,dist (a r) (b r) = c*r)
    {p q:ℝ × ℝ} (hp:p ∈ sectorDomain D) (hq:q ∈ sectorDomain D)
    {t:ℝ} (ht:t ∈ Icc 0 1) :
    sectorMap g a b ((1-t) • p+t • q) =
      sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t := by
  let k := (1-t) • p+t • q
  let w := sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t
  have hw:SectorFraction (sectorMap g a b p) (sectorMap g a b q) w t :=
    sectorSegment_fraction g _ _ ht
  have hk₁:k.1 = (1-t)*p.1+t*q.1 := rfl
  have hk₂:k.2 = (1-t)*p.2+t*q.2 := rfl
  have hr:k.1+k.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [hk₁,hk₂]; ring
  have ht' := sub_nonneg.mpr ht.2
  have hsum:(1-t)*(p.1+p.2)+t*(q.1+q.2) ∈ D :=
    hD hp.2.2 hq.2.2 ht' ht.1 (by ring)
  have hk:k ∈ sectorDomain D := ⟨add_nonneg (mul_nonneg ht' hp.1) (mul_nonneg ht.1 hq.1),
    add_nonneg (mul_nonneg ht' hp.2.1) (mul_nonneg ht.1 hq.2.1),hr ▸ hsum⟩
  have hp' := sectorMap_boundary_dist g hsep hp
  have hq' := sectorMap_boundary_dist g hsep hq
  have hleft := hB _ _ _ _ _ _ t ht (radial_fraction ha hp.2.2 hq.2.2 ht hsum) hw
  have hright := hB _ _ _ _ _ _ t ht hw (radial_fraction hb hp.2.2 hq.2.2 ht hsum)
  rw [←hr,hp'.1,hq'.1] at hleft
  rw [←hr,hp'.2,hq'.2] at hright
  rw [show (1-t)*(c*p.2)+t*(c*q.2) = c*k.2 by rw [hk₂]; ring] at hleft
  rw [show (1-t)*(c*p.1)+t*(c*q.1) = c*k.1 by rw [hk₁]; ring] at hright
  have htr := dist_triangle (a (k.1+k.2)) w (b (k.1+k.2))
  rw [hsep _ hk.2.2] at htr
  have hval := sectorMap_boundary_dist g hsep hk
  have hfra := sectorSegment_fraction g (a (k.1+k.2)) (b (k.1+k.2)) (sectorRatio_mem hk.1 hk.2.1)
  apply hB.fraction_unique (sectorRatio_mem hk.1 hk.2.1) hfra
  constructor
  · rw [←hfra.1]
    change dist _ w = dist _ (sectorMap g a b k)
    rw [hval.1]
    linarith only [hleft,hright,htr]
  · rw [←hfra.2]
    change dist w _ = dist (sectorMap g a b k) _
    rw [hval.2]
    linarith only [hleft,hright,htr]
lemma sectorMap_axes (g:IsGeodesic X) {a b:ℝ → X} {D:Set ℝ} {c r:ℝ}
    (hsep : ∀ s ∈ D,dist (a s) (b s) = c*s) (hr:0 ≤ r) (hrD:r ∈ D) :
    sectorMap g a b (r,0) = a r ∧ sectorMap g a b (0,r) = b r := by
  have h₁ := (sectorMap_boundary_dist g hsep (p := (r,0)) ⟨hr,le_rfl,by simpa⟩).1
  have h₂ := (sectorMap_boundary_dist g hsep (p := (0,r)) ⟨le_rfl,hr,by simpa⟩).2
  constructor
  · exact (dist_eq_zero.mp (by simpa using h₁)).symm
  · exact dist_eq_zero.mp (by simpa using h₂)
end
section
open Set Filter
open scoped Topology
variable {X E:Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C:Set E} (H:E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t:ℝ,t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p+t • q)) = t*dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t:ℝ,t ∈ Icc 0 1 →
      dist (H ((1-t) • z+t • p)) (H ((1-t) • z+t • q)) ≤ t*dist (H p) (H q))
lemma convex_chord_dist_le (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t:ℝ,t ∈ Icc 0 1 → dist (H p) (H ((1 - t) • p+t • q)) = t*dist (H p) (H q)) (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t:ℝ,t ∈ Icc 0 1 → dist (H ((1-t) • z+t • p)) (H ((1-t) • z+t • q)) ≤ t*dist (H p) (H q)) {p q r s:E} (hp:p ∈ interior C)
    (hq:q ∈ C) (hr:r ∈ C) (hs:s ∈ C) {c:ℝ} (hc:0 < c)
    (he:q - p = c • (s - r)) : dist (H p) (H q) ≤ c*dist (H r) (H s) := by
  let z (t:ℝ) := (1-t)⁻¹ • (p - t • r)
  have hcont:ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ),z t ∈ C := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont (mem_interior_iff_mem_nhds.1 ?_)
    simpa [z] using hp
  have ht₁ : ∀ᶠ t in 𝓝[>] (0:ℝ),t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  have htc : ∀ᶠ t in 𝓝[>] (0:ℝ),t < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  have ht₀ : ∀ᶠ t in 𝓝[>] (0:ℝ),0 < t := self_mem_nhdsWithin
  obtain ⟨t,hz,ht₁,htc,ht₀⟩ := (hz.and (ht₁.and (htc.and ht₀))).exists
  have hbase:(1-t) • z t+t • r = p := by
    simp [z,smul_smul,sub_ne_zero.mpr ht₁.ne']
  have htI:t/c ∈ Icc 0 1 := ⟨div_nonneg ht₀.le hc.le,(div_le_one hc).2 htc.le⟩
  have htq:(t/c) • (q - p) = t • (s - r) := by
    rw [he,smul_smul,div_mul_cancel₀ _ hc.ne']
  have hend:(1-t) • z t+t • s = (1 - t/c) • p+(t/c) • q := by
    calc
      (1-t) • z t+t • s = ((1-t) • z t+t • r)+t • (s-r) := by rw [smul_sub]; abel
      _ = p+(t/c) • (q - p) := by rw [hbase,htq]
      _ = _ := by rw [smul_sub,sub_smul,one_smul]; abel
  have h := hcon (z t) hz r hr s hs t ⟨ht₀.le,ht₁.le⟩
  rw [hbase,hend,hseg p (interior_subset hp) q hq _ htI] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc,mul_div_cancel₀ _ hc.ne'] at h'
  apply le_of_mul_le_mul_left _ ht₀
  convert h' using 1
  ring
lemma convex_chord_dist_eq (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t:ℝ,t ∈ Icc 0 1 → dist (H p) (H ((1 - t) • p+t • q)) = t*dist (H p) (H q)) (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t:ℝ,t ∈ Icc 0 1 → dist (H ((1-t) • z+t • p)) (H ((1-t) • z+t • q)) ≤ t*dist (H p) (H q)) {p q r s:E} (hp:p ∈ interior C)
    (hq:q ∈ C) (hr:r ∈ interior C) (hs:s ∈ C) {c:ℝ} (hc:0 < c)
    (he:q - p = c • (s-r)) : dist (H p) (H q) = c*dist (H r) (H s) := by
  refine le_antisymm (convex_chord_dist_le H hseg hcon hp hq (interior_subset hr) hs hc he) ?_
  have he':s - r = c⁻¹ • (q-p) := by rw [he,inv_smul_smul₀ hc.ne']
  have h := convex_chord_dist_le H hseg hcon hr hs (interior_subset hp) hq (inv_pos.mpr hc) he'
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le
end
section
open Filter Set
open scoped Topology
variable {E X:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]
lemma convex_chord_dist_boundary {C:Set E} (hC:Convex ℝ C)
    (hI:(interior C).Nonempty) (H:E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t:ℝ,t ∈ Icc 0 1 →
      dist (H p) (H ((1-t) • p+t • q)) = t*dist (H p) (H q))
    (N:Seminorm ℝ E) (hN : ∀ p ∈ interior C, ∀ q ∈ interior C,
      dist (H p) (H q) = N (p-q)) :
    ∀ p ∈ C, ∀ q ∈ C,dist (H p) (H q) = N (p-q) := by
  obtain ⟨o,ho⟩ := hI
  let chord (x:E) (t:ℝ) := (1-t) • x+t • o
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ),t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hzero:Tendsto (fun t:ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim (x:E) (hx:x ∈ C) :
      Tendsto (fun t ↦ H (chord x t)) (𝓝[>] 0) (𝓝 (H x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hzero.mul_const (dist (H x) (H o))
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hsmall] with t ht
    exact (hseg x hx o (interior_subset ho) t ⟨ht.1.le,ht.2.le⟩).symm.trans (dist_comm _ _)
  have hint (x:E) (hx:x ∈ C) (t:ℝ) (ht:t ∈ Ioo 0 1) :
      chord x t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨1-t,t,sub_pos.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩
  intro p hp q hq
  have hnorm := ((tendsto_const_nhds (x := (1:ℝ))).sub hzero).mul_const (N (p-q))
  apply tendsto_nhds_unique ((hlim p hp).dist (hlim q hq))
  simp only [sub_zero,one_mul] at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  rw [hN _ (hint p hp t ht) _ (hint q hq t ht)]
  simp only [chord,add_sub_add_right_eq_sub, ← smul_sub,map_smul_eq_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
end
section
open Filter Set Topology
variable {E X:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]
private lemma seminorm_of_interior_chords {U:Set E} (hU:IsOpen U) (hne:U.Nonempty)
    (H:E → X)
    (hchord : ∀ {p q r s:E},p ∈ U → q ∈ U → r ∈ U → s ∈ U →
      ∀ {c:ℝ},0 < c → q - p = c • (s - r) → dist (H p) (H q) = c*dist (H r) (H s)) :
    ∃ N:Seminorm ℝ E, ∀ p ∈ U, ∀ q ∈ U,dist (H p) (H q) = N (p - q) := by
  classical
  obtain ⟨o,ho⟩ := hne
  have shrink (v:E) : ∀ᶠ t:ℝ in 𝓝[>] 0,o+t • v ∈ U := by
    have hlim:Tendsto (fun t:ℝ ↦ o+t • v) (𝓝[>] 0) (𝓝 o) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ) ≤ 𝓝 0)).smul_const v).const_add o
    exact hlim (hU.mem_nhds ho)
  have hpos : ∀ᶠ t:ℝ in 𝓝[>] 0,0 < t := self_mem_nhdsWithin
  choose k hk hkU using fun v ↦ (hpos.and (shrink v)).exists
  let f (v:E) := dist (H o) (H (o+k v • v))/k v
  have rep {p q:E} (hp:p ∈ U) (hq:q ∈ U) {c:ℝ} (hc:0 < c) (v:E)
      (he:q - p = c • v) : dist (H p) (H q) = c*f v := by
    calc
      _ = (c/k v)*dist (H o) (H (o+k v • v)) := by
        apply hchord hp hq ho (hkU v) (div_pos hc (hk v))
        rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ (hk v).ne',he]
      _ = _ := by dsimp [f]; ring
  have fzero:f 0 = 0 := by simp [f]
  have fneg (v:E) : f (-v) = f v := by
    have h := rep (hkU v) ho (hk v) (-v) (by simp)
    rw [dist_comm,rep ho (hkU v) (hk v) v (by simp)] at h
    exact (mul_left_cancel₀ (hk v).ne' h).symm
  have fpos (a:ℝ) (ha:0 < a) (v:E) : f (a • v) = a*f v := by
    let t := k (a • v)
    have ht:0 < t := hk _
    have h:o+t • (a • v) ∈ U := hkU _
    have hd := rep ho h ht (a • v) (by simp)
    rw [rep ho h (mul_pos ht ha) v (by rw [add_sub_cancel_left,smul_smul]),mul_assoc] at hd
    exact (mul_left_cancel₀ ht.ne' hd).symm
  have fadd (v w:E) : f (v+w) ≤ f v+f w := by
    obtain ⟨t,ht,hv,hvw⟩ := (hpos.and ((shrink v).and (shrink (v+w)))).exists
    have hd := dist_triangle (H o) (H (o+t • v)) (H (o+t • (v+w)))
    rw [rep ho hvw ht (v+w) (by simp),rep ho hv ht v (by simp),
      rep hv hvw ht w (by simp [smul_add]), ← mul_add] at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd (fun a v ↦ ?_),fun p hp q hq ↦ ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := fpos (-a) (neg_pos.mpr ha) v
      rw [neg_smul,fneg] at h
      simpa [Real.norm_eq_abs,abs_of_neg ha] using h
    · simp [fzero]
    · rw [Real.norm_of_nonneg ha.le,fpos a ha]
  · change dist (H p) (H q) = f (p-q)
    rw [dist_comm]
    simpa using rep hq hp zero_lt_one (p-q) (by simp)
lemma convex_seminorm_of_affine {C:Set E} (hC:Convex ℝ C)
    (hI:(interior C).Nonempty) (H:E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t:ℝ,t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p+t • q)) = t*dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t:ℝ,t ∈ Icc 0 1 →
      dist (H ((1-t) • z+t • p)) (H ((1-t) • z+t • q)) ≤ t*dist (H p) (H q)) :
    ∃ N:Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C,dist (H p) (H q) = N (p-q) := by
  obtain ⟨N,hN⟩ := seminorm_of_interior_chords isOpen_interior hI H
    (fun {_ _ _ _} hp hq hr hs {_} hc he ↦ convex_chord_dist_eq H hseg hcon hp (interior_subset hq)
      hr (interior_subset hs) hc he)
  exact ⟨N,convex_chord_dist_boundary hC hI H hseg N hN⟩
end
section
open Set
lemma convex_sectorDomain {D:Set ℝ} (hD:Convex ℝ D) : Convex ℝ (sectorDomain D) := by
  intro p hp q hq a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  change (a*p.1+b*q.1)+(a*p.2+b*q.2) ∈ D
  rw [show (a*p.1+b*q.1)+(a*p.2+b*q.2) = a*(p.1+p.2)+b*(q.1+q.2) by ring]
  exact hD hp.2.2 hq.2.2 ha hb hab
lemma sectorDomain_Icc_interior_nonempty {R:ℝ} (hR:0 < R) :
    (interior (sectorDomain (Icc 0 R))).Nonempty := by
  let U := Ioo 0 (R/2) ×ˢ Ioo 0 (R/2)
  have hU:IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub:U ⊆ sectorDomain (Icc 0 R) := by
    intro p hp
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hp
    exact ⟨hx.le,hy.le,add_nonneg hx.le hy.le,by linarith⟩
  refine ⟨(R/4,R/4),interior_maximal hsub hU ?_⟩
  have hquarter:R/4 ∈ Ioo 0 (R/2) := ⟨by linarith,by linarith⟩
  exact ⟨hquarter,hquarter⟩
variable {X:Type*} [MetricSpace X]
lemma sectorMap_triangle_seminorm (g:IsGeodesic X) (hB:SectorBusemann X)
    {a b:ℝ → X} {A B c R:ℝ} (hR:0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R,dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R,dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R,dist (a r) (b r) = c*r) :
    ∃ N:Seminorm ℝ (ℝ × ℝ), ∀ p ∈ sectorDomain (Icc 0 R), ∀ q ∈ sectorDomain (Icc 0 R),
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p-q) := by
  let H := sectorMap g a b
  have hfrac {p q:ℝ × ℝ} (hp:p ∈ sectorDomain (Icc 0 R))
      (hq:q ∈ sectorDomain (Icc 0 R)) {t:ℝ} (ht:t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p+t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Icc _ _) ha hb hsep hp hq ht]
    exact sectorSegment_fraction g _ _ ht
  apply convex_seminorm_of_affine (convex_sectorDomain (convex_Icc _ _))
    (sectorDomain_Icc_interior_nonempty hR) H
  · exact fun _ hp _ hq _ ht ↦ (hfrac hp hq ht).1
  · intro z hz p hp q hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac hz hp ht) (hfrac hz hq ht)
end
end OAI.Transcendence.Shared.SpectralBooks
namespace OAI.Transcendence.Tensor.WireGeometry
open Set OAI.Transcendence.Shared.SpectralBooks
variable {I J:Type}
lemma IsPseudo.nonneg {d:Distance I} (h:IsPseudo d) (x y:I) : 0 ≤ d x y := by
  let := h.space
  exact @dist_nonneg I _ x y
lemma Distance.of_pull_eq {d:Distance J} {e:Distance I} {f:I → J}
    (h:d.pull f = e) (x y:I) : d (f x) (f y) = e x y :=
  congrFun (congrFun h x) y
lemma Distance.continuous_pull (f:I → J) :
    Continuous (fun d:Distance J => d.pull f) := by unfold pull; fun_prop
def Local (F:Family) (d:Distance I) : Prop :=
  ∀ {J:Type} [Fintype J] [Nonempty J] (p:J → I),F.good (d.pull p)
variable {F:Family}
lemma Local.laws {d:Distance I} (h:Local F d) : WireLaws d where
  self x := (F.laws (h ![x])).self 0
  comm x y := (F.laws (h ![x,y])).comm 0 1
  triangle x y z := (F.laws (h ![x,y,z])).triangle 0 1 2
  convex a b z a' b' z' t ht hz hz' :=
    (F.laws (h ![a,b,z,a',b',z'])).convex 0 1 2 3 4 5 t ht hz hz'
  crossing x y z w t u δ ht hu hl hr p p' m m' :=
    (F.laws (h ![x,y,z,w,p,p',m,m'])).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
lemma Local.busemann [MetricSpace I] (h:Local F (dist:Distance I)) :
    SectorBusemann I :=
  fun _ _ _ _ _ _ => h.laws.convex _ _ _ _ _ _
lemma local_closed:IsClosed {d:Distance I | Local F d} := by
  simp only [Local,Set.ofPred_forall]
  exact isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun p => (F.closed J).preimage (Distance.continuous_pull p)
inductive Term (I:Type) where
| leaf (i:I)
| mix (a b:Term I) (t:Icc (0:ℝ) 1)
open Term
def height:Term I → ℕ
| .leaf _ => 0
| .mix a b _ => max (height a) (height b)+1
structure Request (I:Type) where
  a:Term I
  b:Term I
  t:Icc (0:ℝ) 1
def Request.z (v:Request I) := mix v.a v.b v.t
lemma Request.lt (v:Request I) :
    height v.a < height v.z ∧ height v.b < height v.z := by
  simp only [z,height]; omega
def req (v:Request I) : Set (Distance (Term I)) :=
  {d | Between d v.a v.b v.z v.t}
lemma req_closed (v:Request I) : IsClosed (req v) :=
  (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
variable [Fintype I] [Nonempty I]
lemma satisfy_finite {d:Distance I} (hd:F.good d) {M:ℝ} (hdM : ∀ x y,d x y ≤ M)
    (s:Finset (Request I)) :
    ∃ (J:Type) (_:Fintype J) (_:Nonempty J) (e:Distance J) (f:Term I → J),
      F.good e ∧ (∀ x y,e x y ≤ M) ∧ e.pull (f ∘ leaf) = d ∧
      ∀ v ∈ s,e.pull f ∈ req v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hne
    · let f:Term I → I
        | .leaf i => i
        | .mix .. => Classical.arbitrary _
      exact ⟨I,inferInstance,inferInstance,d,f,hd,hdM,rfl,by simp [he]⟩
    obtain ⟨v,hv,hmax⟩ := s.exists_max_image (fun v => height v.z) hne
    obtain ⟨J,_,_,e,f,he,heM,hef,hi⟩ := ih _ (Finset.erase_ssubset hv)
    obtain ⟨e',he',hp,hz⟩ := F.insert he (f v.a) (f v.b) v.t v.t.property
    have hd' := Distance.of_pull_eq hp
    let f' (u:Term I) := if u = v.z then none else some (f u)
    refine ⟨Option J,inferInstance,inferInstance,e',f',he', ?_, ?_, ?_⟩
    · have h := F.laws he'
      have hh (x:J) : e' none (some x) ≤ M := by
        apply le_trans (h.convex _ _ _ (some x) (some x) _ _ v.t.property hz
          (by simp [Between,h.self]))
        rw [hd',hd']
        exact le_trans (add_le_add
          (mul_le_mul_of_nonneg_left (heM ..) (sub_nonneg.mpr v.t.property.2))
          (mul_le_mul_of_nonneg_left (heM ..) v.t.property.1)) (by linarith)
      rintro (_ | x) (_ | y)
      · simpa [h.self,(F.laws he).self] using heM (f v.a) (f v.a)
      · exact hh y
      · rw [h.comm]; exact hh x
      · rw [hd']; exact heM x y
    · rw [← hef]
      funext i j
      simp [Distance.pull,f',Request.z,hd']
    · intro w hw
      change Between e' (f' _) (f' _) (f' _) _
      have ha:w.a ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.1 (hmax w hw)).ne
      have hb:w.b ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.2 (hmax w hw)).ne
      by_cases hwv:w = v
      · subst w
        simpa [f',ha,hb] using hz
      · have hzw:w.z ≠ v.z := by cases w; cases v; simpa [Request.z] using hwv
        simp only [f',if_neg ha,if_neg hb,if_neg hzw,Between,hd']
        exact hi w (Finset.mem_erase.mpr ⟨hwv,hw⟩)
lemma satisfy_all {d:Distance I} (hd:F.good d) :
    ∃ e:Distance (Term I),Local F e ∧ e.pull leaf = d ∧ ∀ v,e ∈ req v := by
  obtain ⟨M,hM⟩ := (finite_range (Function.uncurry d)).bddAbove
  have hc:IsCompact ({e:Distance (Term I) | ∀ x y,e x y ∈ Icc 0 M} ∩
      {e | Local F e ∧ e.pull leaf = d}) :=
    (isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
      (local_closed.inter (isClosed_eq (Distance.continuous_pull leaf) continuous_const))
  obtain ⟨e,⟨-,he,he'⟩,hreq⟩ := hc.inter_iInter_nonempty req req_closed fun s => by
    obtain ⟨J,_,_,e,f,he,hM,hl,hr⟩ := satisfy_finite hd
      (fun x y => hM (mem_range_self (x,y))) s
    refine ⟨e.pull f,⟨?_,fun p => F.pull he (f ∘ p),hl⟩,mem_iInter₂.mpr hr⟩
    exact fun x y => ⟨(F.laws he).nonneg _ _,hM ..⟩
  exact ⟨e,he,he',mem_iInter.mp hreq⟩
lemma geodesic_of_fraction {X:Type} [MetricSpace X] (hb:SectorBusemann X)
    (h : ∀ x y:X, ∀ t ∈ Icc (0:ℝ) 1, ∃ z,SectorFraction x y z t) :
    IsGeodesic X := by
  intro x y
  have:Nonempty X := ⟨x⟩
  choose! f hf using h x y
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (dist_eq_zero.mp (by simpa using (hf 0 (by simp)).1)).symm
  · exact dist_eq_zero.mp (by simpa using (hf 1 (by simp)).2)
  have hh {s t:ℝ} (hs:s ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1) (hst:s < t) :
      dist (f s) (f t) = (t - s)*dist x y := by
    have htp:0 < t := lt_of_le_of_lt hs.1 hst
    obtain ⟨z,hz,hz'⟩ := h x (f t) (s/t) ⟨div_nonneg hs.1 ht.1,(div_le_one htp).mpr hst.le⟩
    rw [(hf t ht).1, ← mul_assoc,div_mul_cancel₀ _ htp.ne'] at hz
    rw [(hf t ht).1, ← mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ htp.ne'] at hz'
    have he:f s = z := hb.fraction_unique hs (hf s hs) ⟨hz,by
      linarith only [hz,hz',(hf t ht).2,dist_triangle z (f t) y,dist_triangle x z y]⟩
    rwa [he]
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hst),hh hs ht hst]
  · simp
  · rw [abs_of_pos (sub_pos.mpr hts),dist_comm,hh ht hs hts]
lemma Family.realize (F:Family) {d:Distance I} (hd:F.good d) :
    ∃ (X:Type) (_:MetricSpace X) (f:I → X),
      Local F (dist:Distance X) ∧ (∀ x y,dist (f x) (f y) = d x y) ∧ IsGeodesic X := by
  obtain ⟨e,he,hl,hr⟩ := satisfy_all hd
  let := he.laws.space
  let X := SeparationQuotient (Term I)
  let π:Term I → X := SeparationQuotient.mk
  have hp:Function.Surjective π := SeparationQuotient.surjective_mk
  have hX:Local F (dist:Distance X) := by
    intro J _ _ p
    choose q hq using fun j => hp (p j)
    rw [show p = π ∘ q from (funext hq).symm]
    exact he q
  refine ⟨X,inferInstance,π ∘ leaf,hX,Distance.of_pull_eq hl, ?_⟩
  apply geodesic_of_fraction hX.busemann
  intro x y t ht
  obtain ⟨a,rfl⟩ := hp x
  obtain ⟨b,rfl⟩ := hp y
  let v:Request I := ⟨a,b,t,ht⟩
  exact ⟨π v.z,hr v⟩
end OAI.Transcendence.Tensor.WireGeometry
namespace OAI.Transcendence.Shared.SpectralBooks
section
open Filter Topology
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def ShiftedCrossingCost (E:Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y:E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ:ℝ,0 < t → 0 < u →
    -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p m:E,
    t+u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t^2+u^2+δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t^2+u^2 - δ))
private lemma exists_positive_direction (L:E →L[ℝ] ℝ) {r:ℝ}
    (hr:0 ≤ r) (h:r < ‖L‖) : ∃ z:E,r * ‖z‖ < L z := by
  obtain ⟨z,hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs,lt_abs] at hz
  rcases hz with h | h
  · exact ⟨z,h⟩
  · exact ⟨-z,by simpa using h⟩
private lemma eventually_cost_lt {x y z:E} {f g:E →L[ℝ] ℝ} {t u r:ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf:HasFDerivAt (‖·‖) f x) (hg:HasFDerivAt (‖·‖) g y)
    (hz:r * ‖z‖ < t*f z+u*g z) :
    ∀ᶠ ε:ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t+u := by
  let cost (ε:ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε*(‖z‖ * r)
  have dx:HasDerivAt (fun ε:ℝ => ‖x - ε • z‖) (-f z) 0 := by
    simpa [HasLineDerivAt,sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy:HasDerivAt (fun ε:ℝ => ‖y - ε • z‖) (-g z) 0 := by
    simpa [HasLineDerivAt,sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd:HasDerivAt cost (t * -f z+u * -g z + ‖z‖ * r) 0 := by
    simpa [cost,Pi.add_def] using ((dx.const_mul t).add (dy.const_mul u)).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (‖z‖ * r))
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0:ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z+u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs,self_mem_nhdsWithin] with ε hε hpos
  have hp:0 < ε := hpos
  rw [slope_def_field,sub_zero,div_lt_iff₀ hp,zero_mul,sub_lt_zero] at hε
  simpa [cost,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_assoc,hx,hy] using hε
lemma ShiftedCrossingCost.smooth_dual {x y:E} {f g:E →L[ℝ] ℝ}
    (cost:ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf:HasFDerivAt (‖·‖) f x) (hg:HasFDerivAt (‖·‖) g y)
    {t u:ℝ} (ht:0 < t) (hu:0 < u) :
    ‖t • f+u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2*(t^2+u^2) := by
  let A := ‖t • f+u • g‖
  let B := ‖t • f - u • g‖
  let S := t^2+u^2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA:A ≤ t+u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB:B ≤ t+u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀:0 ≤ A := norm_nonneg _
  have hB₀:0 ≤ B := norm_nonneg _
  have hA₂:A^2 ≤ 2*S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t+u) ≤ A) hA,sq_nonneg (t-u)]
  have hB₂:B^2 ≤ 2*S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t+u) ≤ B) hB,sq_nonneg (t-u)]
  change A^2+B^2 ≤ 2*S
  by_contra! hfail
  let δ := (A^2 - B^2)/2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax:δ < S := by dsimp [δ]; linarith
  have hplus:Real.sqrt (S+δ) < A := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S+δ by linarith),show S+δ < A^2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S+δ)]
  have hminus:Real.sqrt (S - δ) < B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S - δ by linarith),show S - δ < B^2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S - δ)]
  obtain ⟨p,hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m,hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg':HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1:ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε,h₁,h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m)))
    (max_lt h₁ h₂)
end
end
section
open Real
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def smoothNormDerivatives (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x:E, ‖x‖ = 1 ∧ HasFDerivAt (fun z:E => ‖z‖) f x}
lemma smoothNormDerivatives_norm_le_one {f:E →L[ℝ] ℝ}
    (hf:f ∈ smoothNormDerivatives E) : ‖f‖ ≤ 1 := by
  obtain ⟨x,_,hx⟩ := hf
  rw [← hx.fderiv]
  exact NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E))
lemma exists_smoothNormDerivative_gt [FiniteDimensional ℝ E] [Nontrivial E]
    (v:E) {r:ℝ} (hr:r < ‖v‖) :
    ∃ f ∈ smoothNormDerivatives E,r < f v := by
  obtain ⟨x,hxv,hx⟩ := Metric.dense_iff.mp (dense_differentiableAt_norm (E := E))
    v ((‖v‖ - r)/2) (by linarith)
  change DifferentiableAt ℝ (fun z:E => ‖z‖) x at hx
  have hx0:x ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hx)
  let f := fderiv ℝ (fun z:E => ‖z‖) x
  have hmem:f ∈ smoothNormDerivatives E :=
    ⟨‖x‖⁻¹ • x,norm_smul_inv_norm (𝕜 := ℝ) hx0,
      hx.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  refine ⟨f,hmem, ?_⟩
  have hdiff:f (x - v) ≤ ‖x - v‖ := calc
    f (x - v) ≤ ‖f (x - v)‖ := le_norm_self _
    _ ≤ ‖f‖ * ‖x - v‖ := f.le_opNorm _
    _ ≤ 1 * ‖x - v‖ := by gcongr; exact smoothNormDerivatives_norm_le_one hmem
    _ = ‖x - v‖ := one_mul _
  rw [map_sub,show f x = ‖x‖ from hx.fderiv_norm_self] at hdiff
  rw [Metric.mem_ball,dist_eq_norm] at hxv
  have htri := norm_sub_norm_le v x
  rw [norm_sub_rev] at htri
  linarith
end
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma mem_closure_convexHull_of_norming {S:Set (E →L[ℝ] ℝ)}
    (hS : ∀ x:E, ∀ r < ‖x‖, ∃ g ∈ S,r < g x) {f:E →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) :
    f ∈ closure (convexHull ℝ S) := by
  by_contra hout
  obtain ⟨L,r,hsep,hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S).closure isClosed_closure hout
  let L':Module.Dual ℝ (Module.Dual ℝ E) :=
    L.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  let x := (Module.evalEquiv ℝ E).symm L'
  have heval (g:E →L[ℝ] ℝ) : g x = L g :=
    Module.apply_evalEquiv_symm_apply ℝ E g.toLinearMap L'
  have hfx:f x ≤ ‖x‖ := calc
    f x ≤ ‖f x‖ := le_abs_self _
    _ ≤ 1 * ‖x‖ := f.le_of_opNorm_le hf x
    _ = ‖x‖ := one_mul _
  rw [← heval f] at hr
  obtain ⟨g,hg,hrg⟩ := hS x r (hr.trans_le hfx)
  rw [heval g] at hrg
  exact (hsep g (subset_closure (subset_convexHull ℝ S hg))).not_gt hrg
end
section
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma crossingBound_closure_convexHull (S:Set E) (t u C:ℝ)
    (h : ∀ f ∈ S, ∀ g ∈ S, ‖t • f+u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C)
    {f g:E} (hf:f ∈ closure (convexHull ℝ S)) (hg:g ∈ closure (convexHull ℝ S)) :
    ‖t • f+u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C := by
  let plus:E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E+u • LinearMap.snd ℝ E E
  let minus:E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E - u • LinearMap.snd ℝ E E
  let A := {p:E × E | ‖t • p.1+u • p.2‖ ^ 2 + ‖t • p.1 - u • p.2‖ ^ 2 ≤ C}
  have hsq:ConvexOn ℝ univ (fun x:E ↦ ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hplus:ConvexOn ℝ univ (fun p:E × E ↦ ‖plus p‖ ^ 2) := hsq.comp_linearMap plus
  have hminus:ConvexOn ℝ univ (fun p:E × E ↦ ‖minus p‖ ^ 2) := hsq.comp_linearMap minus
  have hc:Convex ℝ A := by
    simpa [A,plus,minus] using (hplus.add hminus).convex_le C
  have hclosed:IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hp:(f,g) ∈ closure (convexHull ℝ (S ×ˢ S)) := by
    rw [convexHull_prod,closure_prod_eq]
    exact ⟨hf,hg⟩
  exact closure_minimal (convexHull_min (fun p hp ↦ h p.1 hp.1 p.2 hp.2) hc) hclosed hp
variable [FiniteDimensional ℝ E] [Nontrivial E]
lemma closure_convexHull_smoothNormDerivatives :
    closure (convexHull ℝ (smoothNormDerivatives E)) = Metric.closedBall 0 1 := by
  apply Subset.antisymm
  · apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall ..)
    intro f hf
    simpa using smoothNormDerivatives_norm_le_one hf
  · exact fun _ hf ↦ mem_closure_convexHull_of_norming
      (fun x _ hr ↦ exists_smoothNormDerivative_gt x hr) (by simpa using hf)
lemma dualBall_crossingBound_of_smooth (t u:ℝ)
    (h : ∀ (x y:E) (f g:E →L[ℝ] ℝ), ‖x‖ = 1 → ‖y‖ = 1 →
      HasFDerivAt (fun z:E ↦ ‖z‖) f x → HasFDerivAt (fun z:E ↦ ‖z‖) g y →
      ‖t • f+u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2*(t^2+u^2))
    (f g:E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖t • f+u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2*(t^2+u^2) := by
  apply crossingBound_closure_convexHull (smoothNormDerivatives E) t u
  · rintro a ⟨x,hx,ha⟩ b ⟨y,hy,hb⟩
    exact h x y a b hx hy ha hb
  · simpa [closure_convexHull_smoothNormDerivatives] using hf
  · simpa [closure_convexHull_smoothNormDerivatives] using hg
end
section
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma parallelogram_eq_of_le (h : ∀ a b:V,
    ‖a+b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2*(‖a‖ ^ 2 + ‖b‖ ^ 2)) (x y:V) :
    ‖x+y‖ ^ 2 + ‖x - y‖ ^ 2 = 2*(‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine le_antisymm (h x y) ?_
  have h' := h (x+y) (x - y)
  have hp:x+y+(x - y) = (2:ℝ) • x := by rw [two_smul]; abel
  have hm:x+y - (x - y) = (2:ℝ) • y := by rw [two_smul]; abel
  rw [hp,hm,norm_smul,norm_smul,Real.norm_ofNat] at h'
  linarith
lemma innerProductSpace_of_dualParallelogramLe
    (h : ∀ a b:StrongDual ℝ V,
      ‖a+b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2*(‖a‖ ^ 2 + ‖b‖ ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  let:InnerProductSpace ℝ (StrongDual ℝ V) :=
    InnerProductSpace.ofNorm ℝ fun a b ↦ by simpa [sq] using parallelogram_eq_of_le h a b
  let j := NormedSpace.inclusionInDoubleDualLi (E := V) ℝ
  let r := (InnerProductSpace.toDual ℝ (StrongDual ℝ V)).symm
  refine ⟨InnerProductSpace.ofNorm ℝ fun x y ↦ ?_⟩
  simpa only [← r.map_add, ← r.map_sub, ← j.map_add, ← j.map_sub,
    LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
    using parallelogram_law_with_norm_mul ℝ (r (j x)) (r (j y))
lemma innerProductSpace_of_dualBallParallelogramLe
    (h : ∀ (t u:ℝ),0 < t → 0 < u → ∀ f g:StrongDual ℝ V, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
      ‖t • f+u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2*(t^2+u^2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  apply innerProductSpace_of_dualParallelogramLe
  intro a b
  by_cases ha:a = 0
  · subst a; simp; linarith
  by_cases hb:b = 0
  · subst b; simp; linarith
  have normed (v:StrongDual ℝ V) (hv:v ≠ 0) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hv)]
  simpa [smul_smul,norm_ne_zero_iff.mpr ha,norm_ne_zero_iff.mpr hb] using
    h ‖a‖ ‖b‖ (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
      (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (normed a ha) (normed b hb)
end
lemma ShiftedCrossingCost.innerProductSpace {E:Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (cost:ShiftedCrossingCost E) :
    Nonempty (InnerProductSpace ℝ E) := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨InnerProductSpace.ofNorm ℝ (fun a b ↦ ?_)⟩
    simp [Subsingleton.elim a 0,Subsingleton.elim b 0]
  | inr h =>
    apply innerProductSpace_of_dualBallParallelogramLe
    exact fun t u ht hu ↦ dualBall_crossingBound_of_smooth t u
      (fun _ _ _ _ hx hy hf hg ↦ cost.smooth_dual hx hy hf hg ht hu)
end OAI.Transcendence.Shared.SpectralBooks
namespace OAI.Transcendence.Tensor.WireGeometry
open Set Filter Topology OAI.Transcendence.Shared.SpectralBooks
variable {F:Family}
def HasPlane (F:Family) : Prop :=
  Local F (dist:Distance (EuclideanSpace ℝ (Fin 2)))
section Linear
variable {E:Type} [NormedAddCommGroup E]
lemma Local.shifted [NormedSpace ℝ E] (h:Local F (dist:Distance E)) :
    ShiftedCrossingCost E := by
  intro x y hx hy t u δ ht hu hl hr p m
  have ha (z:E) : dist z (-z) = 2 * ‖z‖ := by
    rw [dist_eq_norm,sub_neg_eq_add, ← two_smul ℝ,norm_smul,Real.norm_ofNat]
  have hh := h.laws.crossing x (-x) y (-y) t u δ ht hu hl hr p (-p) m (-m)
  rw [ha,ha,ha,ha,hx,hy,dist_neg_neg,dist_neg_neg,dist_neg_neg,
    show dist y (-m) = dist (-y) m by simpa using dist_neg_neg (-y) m] at hh
  simp only [dist_eq_norm,le_max_iff] at hh
  rw [le_max_iff]
  rcases hh with h'|h'
  · left; linarith only [h']
  · right; linarith only [h']
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
lemma isometry_of_dim {E':Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (h:Module.finrank ℝ E ≤ Module.finrank ℝ E') :
    Nonempty (E →ₗᵢ[ℝ] E') := by
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp h
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ f.range)
    (finCongr (LinearMap.finrank_range_of_inj hf).symm)
  exact ⟨f.range.subtypeₗᵢ.comp e.toLinearIsometry⟩
lemma Local.line (h:Local F (dist:Distance E)) (hn : ¬HasPlane F) :
    Nonempty (E →ₗᵢ[ℝ] ℝ) := by
  apply isometry_of_dim
  rw [Module.finrank_self]
  by_contra! hdim
  have:Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨e⟩ := isometry_of_dim this
  apply hn
  intro I _ _ p
  convert h (e ∘ p) using 1
  funext x y
  exact (e.dist_map _ _).symm
lemma Local.acute (h:Local F (dist:Distance E)) (hn : ¬HasPlane F) (x y:E)
    (hlt : ‖x-y‖ < ‖x‖ + ‖y‖) : ‖x-y‖^2 < ‖x‖^2 + ‖y‖^2 := by
  obtain ⟨e⟩ := h.line hn
  rw [← e.norm_map, ← e.norm_map x, ← e.norm_map y,map_sub] at *
  simp only [Real.norm_eq_abs] at *
  have hh := pow_lt_pow_left₀ hlt (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs,add_sq,sq_abs,sq_abs,mul_assoc, ← abs_mul] at hh
  have hp:0 < e x*e y := by
    by_contra! hh'
    rw [abs_of_nonpos hh'] at hh
    linarith only [hh]
  simp only [sq_abs]
  linarith only [hp]
end Linear
structure SectorLaws (F:Family) (a c d:ℝ) (D:ℝ → ℝ) : Prop where
  quadratic : ∀ t ∈ Icc (0:ℝ) 1,D t ^2 = (1-t)*a^2+t*d^2 - t*(1-t)*c^2
  acute : ¬HasPlane F → d < a+c → d^2 < a^2+c^2
lemma sector_E {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h:Local F (dist:Distance E))
    (x y:E) {D:ℝ → ℝ} (hD : ∀ t ∈ Icc (0:ℝ) 1,D t = ‖x - t • y‖) :
    SectorLaws F ‖x‖ ‖y‖ ‖x-y‖ D := by
  let:InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ (by
    obtain ⟨_⟩ := h.shifted.innerProductSpace
    exact parallelogram_law_with_norm_mul ℝ)
  refine ⟨?_,fun hn => h.acute hn x y⟩
  intro t ht
  rw [hD t ht,norm_sub_sq_real,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.1]
  ring
lemma sector_N {E:Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (N:Seminorm ℝ E) (h:Local F (fun x y => N (x-y)))
    (x y:E) {D:ℝ → ℝ} (hD : ∀ t ∈ Icc (0:ℝ) 1,D t = N (x - t • y)) :
    SectorLaws F (N x) (N y) (N (x-y)) D := by
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let:NormedSpace ℝ E := ⟨fun r z => (map_smul_eq_mul N r z).le⟩
  let π := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hs:Function.Surjective π := SeparationQuotient.surjective_mk
  let := FiniteDimensional.of_surjective π hs
  have hn (z:E) : N z = ‖π z‖ := rfl
  rw [hn,hn y,hn (x-y),map_sub]
  refine sector_E ?_ _ _ fun t ht => ?_
  · intro I _ _ p
    choose q hq using fun i => hs (p i)
    convert h q using 1
    funext i j
    change dist _ _ = N _
    rw [hn,map_sub,hq,hq,dist_eq_norm]
  · rw [hD t ht,hn,map_sub,map_smul]
variable {X:Type} [MetricSpace X]
lemma patch (h:Local F (dist:Distance X))
    {C:Set (ℝ × ℝ)} (hc:(interior C).Nonempty)
    (H:ℝ × ℝ → X) (N:Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ x ∈ C, ∀ y ∈ C,dist (H x) (H y) = N (x-y)) :
    Local F (fun x y => N (x-y)) := by
  intro I _ _ p
  obtain ⟨z,hz⟩ := hc
  have hev : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i,z+r • p i ∈ C := by
    apply eventually_all.mpr
    intro i
    have hh:ContinuousAt (fun r:ℝ => z+r • p i) 0 := by fun_prop
    apply hh.continuousWithinAt
    simpa using mem_interior_iff_mem_nhds.mp hz
  obtain ⟨r,hpos,hr⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hr0:0 < r := hpos
  convert F.smul (h (fun i => H (z+r • p i))) (r⁻¹) (inv_pos.mpr hr0) using 1
  funext i j
  change N _ = r⁻¹*dist (H _) (H _)
  rw [hN _ (hr i) _ (hr j),add_sub_add_left_eq_sub, ← smul_sub,map_smul_eq_mul,
    Real.norm_of_nonneg hr0.le,inv_mul_cancel_left₀ hr0.ne']
lemma sector (h:Local F (dist:Distance X)) (g:IsGeodesic X)
    {o x z:X} {a b:ℝ → X} (ha:IsSegment a o x) (hb:IsSegment b o z)
    (hs : ∀ t ∈ Icc (0:ℝ) 1,dist (a t) (b t) = dist x z*t) :
    SectorLaws F (dist o x) (dist o z) (dist x z) (fun t => dist x (b t)) := by
  obtain ⟨N,hN⟩ := sectorMap_triangle_seminorm g h.busemann zero_lt_one ha.2.2 hb.2.2 hs
  have haxes (s) (hs':s ∈ Icc (0:ℝ) 1) (t) (ht:t ∈ Icc (0:ℝ) 1) :
      dist (a s) (b t) = N ((s,0)-(0,t)) := by
    rw [← (sectorMap_axes g hs hs'.1 hs').1, ← (sectorMap_axes g hs ht.1 ht).2,hN]
    · exact ⟨hs'.1,le_rfl,by simpa⟩
    · exact ⟨le_rfl,ht.1,by simpa⟩
  have hx:dist o x = N (1,0) := by
    rw [dist_comm]
    simpa [ha.2.1,hb.1, ← Prod.zero_eq_mk] using haxes 1 (by simp) 0 (by simp)
  have hz:dist o z = N (0,1) := by
    simpa only [ha.1,hb.2.1, ← Prod.zero_eq_mk,zero_sub,map_neg_eq_map] using haxes 0 (by simp) 1 (by simp)
  have hxz := haxes 1 (by simp) 1 (by simp)
  rw [ha.2.1,hb.2.1] at hxz
  rw [hx,hz,hxz]
  refine sector_N N (patch h (sectorDomain_Icc_interior_nonempty zero_lt_one) _ _ hN)
    _ _ fun t ht => ?_
  simpa [ha.2.1,Prod.smul_mk] using haxes 1 (by simp) t ht
variable {I:Type} [Fintype I] [Nonempty I] {d:Distance I}
def Tight (F:Family) (o x y:I) (d:Distance I) : Prop :=
  ∀ e:Distance I,F.good e → e ≤ d → e o = d o → e x y = d x y → e = d
lemma tighten (hd:F.good d) (o x y:I) :
    ∃ e:Distance I,F.good e ∧ e ≤ d ∧ e o = d o ∧ e x y = d x y ∧ Tight F o x y e := by
  let K := Icc 0 d ∩ {e | F.good e ∧ e o = d o ∧ e x y = d x y}
  have hc:IsCompact K := isCompact_Icc.inter_right ((F.closed _).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)))
  have hk:d ∈ K := ⟨⟨(F.laws hd).nonneg,le_rfl⟩,hd,rfl,rfl⟩
  obtain ⟨e,⟨⟨-,he⟩,hg,ho,hxy⟩,hm⟩ := hc.exists_isMinOn ⟨d,hk⟩
    (f := fun e => ∑ p:I × I,e p.1 p.2) (by fun_prop)
  refine ⟨e,hg,he,ho,hxy, ?_⟩
  intro b hb hle hbo hbxy
  funext i j
  by_contra hne
  refine not_lt_of_ge (isMinOn_iff.mp hm b
    ⟨⟨(F.laws hb).nonneg,hle.trans he⟩,hb,hbo.trans ho,hbxy.trans hxy⟩) ?_
  exact Finset.sum_lt_sum (fun _ _ => hle _ _) ⟨(i,j),Finset.mem_univ _,(hle i j).lt_of_ne hne⟩
variable {o x y:I}
lemma Tight.scaling (htg:Tight F o x y d) (hs:d o x+d o y = d x y)
    (h:Local F (dist:Distance X)) {p:I → X} (hp : ∀ i j,dist (p i) (p j) = d i j)
    {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) {q:I → X}
    (hq : ∀ i,SectorFraction (p o) (p i) (q i) t) (i j:I) :
    dist (q i) (q j) = t*d i j := by
  have hle (a b) : dist (q a) (q b) ≤ t*d a b := by
    simpa [dist_self, ← hp] using h.busemann _ _ _ _ _ _ _ ht (hq a) (hq b)
  rcases ht.1.eq_or_lt with h0|ht0
  · exact (hle i j).antisymm (by rw [← h0,zero_mul]; exact dist_nonneg)
  let e:Distance I := fun a b => t⁻¹*dist (q a) (q b)
  have hed:e ≤ d := fun a b => (inv_mul_le_iff₀ ht0).mpr (hle a b)
  have hor:e o = d o := by
    funext a
    have he:p o = q o := dist_eq_zero.mp (by simpa using (hq o).1)
    dsimp [e]
    rw [← he,(hq a).1,hp,inv_mul_cancel_left₀ ht0.ne']
  have hxy:e x y = d x y := by
    refine (hed x y).antisymm ((le_inv_mul_iff₀ ht0).mpr ?_)
    have hx := dist_triangle (p x) (q x) (p y)
    rw [hp,dist_comm (p x),(hq x).2,hp] at hx
    have hy := dist_triangle (q x) (q y) (p y)
    rw [(hq y).2,hp] at hy
    rw [← hs] at hx ⊢
    linarith only [hx,hy]
  rw [← htg e (F.smul (h q) _ (inv_pos.mpr ht0)) hed hor hxy]
  exact (mul_inv_cancel_left₀ ht0.ne' _).symm
lemma glue {t L c dx dy:ℝ} {D E:ℝ → ℝ} (ht:t ∈ Icc (0:ℝ) 1) (hL:0 ≤ L)
    (hx:SectorLaws F (t*L) c dx D)
    (hy:SectorLaws F ((1-t)*L) c dy E)
    (hsum : ∀ s,L ≤ D s+E s) :
    c^2 ≤ (1-t)*dx^2+t*dy^2 - t*(1-t)*L^2 ∧
      (¬HasPlane F → t*L+c ≤ dx ∨ (1-t)*L+c ≤ dy) := by
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have he:c^2 ≤ (1-t)*dx^2+t*dy^2 - t*(1-t)*L^2 := by
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ),
        (1-s)*c^2 ≤ (1-t)*dx^2+t*dy^2 - t*(1-t)*L^2 := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      have hw:t*(1-t)*L^2 ≤ (1-t)*D s^2+t*E s^2 := by
        linear_combination t*(1-t)*(pow_le_pow_left₀ hL (hsum s) 2)
          + sq_nonneg ((1-t)*D s - t*E s)
      rw [hx.quadratic s ⟨hs.1.le,hs.2⟩,hy.quadratic s ⟨hs.1.le,hs.2⟩] at hw
      apply le_of_mul_le_mul_left _ hs.1
      linear_combination hw
    have hcont:ContinuousAt (fun s:ℝ => (1-s)*c^2) 0 := by fun_prop
    simpa using le_of_tendsto hcont.continuousWithinAt hev
  refine ⟨he,fun hn => ?_⟩
  by_contra! hh
  have hxa := hx.acute hn hh.1
  have hya := hy.acute hn hh.2
  rcases h0.eq_or_lt with h | h
  · rw [← h] at he hxa
    linarith only [he,hxa]
  · linarith only [he,mul_le_mul_of_nonneg_left hxa.le h1,mul_lt_mul_of_pos_left hya h]
lemma comparisons (hd:F.good d) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1)
    (ho:Between d x y o t) (z:I) :
    d o z^2 ≤ (1-t)*d x z^2+t*d y z^2 - t*(1-t)*d x y^2 ∧
      (¬HasPlane F → d o x+d o z ≤ d x z ∨ d o y+d o z ≤ d y z) := by
  obtain ⟨e,he,hle,hor,hxy,htg⟩ := tighten hd o x y
  have hx:d o x = t*d x y := ((F.laws hd).comm o x).trans ho.1
  have hs:e o x+e o y = e x y := by rw [hor,hx,ho.2,hxy]; ring
  obtain ⟨X,_,p,hX,hp,g⟩ := F.realize he
  let f (i:I) := sectorSegment g (p o) (p i)
  have hf (i:I) : IsSegment (f i) (p o) (p i) := (g (p o) (p i)).choose_spec
  have hlaws (i:I) : SectorLaws F (d o i) (d o z) (e i z)
      (fun s => dist (p i) (f z s)) := by
    rw [← hor, ← hp, ← hp o z, ← hp i z]
    apply sector hX g (hf i) (hf z)
    intro s hs'
    rw [hp,mul_comm]
    exact htg.scaling hs hX hp hs' (q := fun j => f j s)
      (fun _ => sectorSegment_fraction g _ _ hs') i z
  have hxl := hlaws x
  have hyl := hlaws y
  rw [hx] at hxl
  rw [ho.2] at hyl
  obtain ⟨hc,ha⟩ := glue ht ((F.laws hd).nonneg _ _) hxl hyl fun s => by
    rw [← hxy, ← hp]; exact dist_triangle_right ..
  have hsq (i:I) : e i z^2 ≤ d i z^2 :=
    pow_le_pow_left₀ ((F.laws he).nonneg ..) (hle i z) 2
  rw [hx,ho.2]
  exact ⟨hc.trans (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (hsq x) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hsq y) ht.1)) le_rfl),
    fun hn => (ha hn).imp (·.trans (hle x z)) (·.trans (hle y z))⟩
lemma Family.cat (F:Family) (hd:F.good d) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1)
    (ho:Between d x y o t) (z:I) :
    d o z^2 ≤ (1-t)*d x z^2+t*d y z^2 - t*(1-t)*d x y^2 :=
  (comparisons hd ht ho z).1
lemma Family.plane (F:Family) (hd:F.good d) (hnt:NonTree d)
    {J:Type} [Fintype J] [Nonempty J] (p:J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y)) := by
  suffices h:HasPlane F from h p
  obtain ⟨x,y,z,w,h⟩ := hnt
  rw [max_lt_iff] at h
  have hL := F.laws hd
  have hp:0 < d x y := by
    linarith only [h.1,hL.triangle z x w,hL.triangle x y w,hL.comm x z]
  let a := (d x z - d y z+d x y)/2
  have ha:a ∈ Icc 0 (d x y) := by
    unfold a
    constructor <;> linarith only [hL.triangle x y z,hL.triangle y x z,hL.comm x y]
  have ht:a/d x y ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha.1 hp.le,(div_le_one hp).mpr ha.2⟩
  obtain ⟨e,he,hef,ho⟩ := F.insert hd x y _ ht
  by_contra hn
  have heq := Distance.of_pull_eq hef
  have hLe := F.laws he
  have hx:e none (some x) = a := by
    rw [hLe.comm,ho.1,heq,div_mul_cancel₀ _ hp.ne']
  have hy:e none (some y) = d x y - a := by
    rw [ho.2,heq,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  have hz := (comparisons he ht ho (some z)).2 hn
  have hw := (comparisons he ht ho (some w)).2 hn
  rw [heq,heq,hx,hy] at hz hw
  have hzw := hLe.triangle (some z) none (some w)
  rw [heq,hLe.comm (some z)] at hzw
  unfold a at hz hw
  rcases hz with hz | hz <;> rcases hw with hw | hw <;>
    linarith only [hz,hw,hzw,h.1,h.2]
end OAI.Transcendence.Tensor.WireGeometry
namespace OAI.Transcendence.Schanuel.CAT
open Filter
open scoped unitInterval Topology NNReal
structure Space (X:Type*) [MetricSpace X] : Prop where
  segment (a b:X) (t:I) : ∃ c:X, ∀ z:X,
    dist z c^2 ≤ (1 - (t:ℝ))*dist z a^2+t*dist z b^2 -
      (1 - (t:ℝ))*t*dist a b^2
section
variable {X Y:Type*} [MetricSpace X] [Fact (Space X)] [MetricSpace Y] [Fact (Space Y)]
def chord (a b:X) (t:I) : X :=
  (Space.segment (Fact.out:Space X) a b t).choose
lemma cn (a b:X) (t:I) (z:X) :
    dist z (chord a b t)^2 ≤
      (1 - (t:ℝ))*dist z a^2+t*dist z b^2 -
      (1 - (t:ℝ))*t*dist a b^2 :=
  (Space.segment (Fact.out:Space X) a b t).choose_spec z
variable {a b z:X} {t:I}
lemma eq_chord (ha:dist z a ≤ t*dist a b)
    (hb:dist z b ≤ (1 - (t:ℝ))*dist a b) : z = chord a b t := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) le_rfl
  have ha' := pow_le_pow_left₀ dist_nonneg ha 2
  have hb' := pow_le_pow_left₀ dist_nonneg hb 2
  have h0:0 ≤ (t:ℝ) := t.2.1
  have h1:0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.2.2
  linear_combination (1 - (t:ℝ))*ha'+(t:ℝ)*hb'
@[simp] lemma chord_same (a:X) (t:I) : chord a a t = a := by
  symm
  exact eq_chord (by simp) (by simp)
private lemma chord_endpoints (a b:X) (t:I) :
    dist (chord a b t) a = t*dist a b ∧
    dist (chord a b t) b = (1 - (t:ℝ))*dist a b := by
  have h0:0 ≤ (t:ℝ) := t.2.1
  have h1:0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.2.2
  have ha:dist (chord a b t) a ≤ t*dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self]
    exact le_of_eq (by ring)
  have hb:dist (chord a b t) b ≤ (1 - (t:ℝ))*dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self,dist_comm b a]
    exact le_of_eq (by ring)
  constructor
  · linarith [dist_triangle_left a b (chord a b t)]
  · linarith [dist_triangle_left a b (chord a b t)]
@[simp] lemma dist_chord_left (a b:X) (t:I) :
    dist (chord a b t) a = t*dist a b := (chord_endpoints a b t).1
@[simp] lemma dist_chord_right (a b:X) (t:I) :
    dist (chord a b t) b = (1 - (t:ℝ))*dist a b := (chord_endpoints a b t).2
@[simp] lemma chord_symm (a b:X) (t:I) :
    chord a b (σ t) = chord b a t := by
  apply eq_chord
  · rw [dist_chord_right,unitInterval.coe_symm_eq,sub_sub_cancel,dist_comm a b]
  · rw [dist_chord_left,unitInterval.coe_symm_eq,dist_comm a b]
lemma dist_chord_tip (a b c:X) (t:I) :
    dist (chord a b t) (chord a c t) ≤ t*dist b c := by
  have h0:0 ≤ (t:ℝ) := t.2.1
  have h1:0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.2.2
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
  rw [dist_chord_left,dist_comm _ c]
  have h := cn a b t c
  rw [dist_comm c a,dist_comm c b] at h
  linear_combination (t:ℝ)*h
lemma dist_chord_le (a b c d:X) (t:I) :
    dist (chord a b t) (chord c d t) ≤ (1 - (t:ℝ))*dist a c+t*dist b d := by
  refine (dist_triangle _ (chord c b t) _).trans (add_le_add ?_ (dist_chord_tip c b d t))
  simpa only [chord_symm,unitInterval.coe_symm_eq] using dist_chord_tip b a c (σ t)
def halfTime:I := ⟨1/2,by constructor <;> norm_num⟩
@[simp] lemma coe_halfTime:(halfTime:ℝ) = 1/2 := rfl
@[simp] lemma symm_halfTime:σ halfTime = halfTime := by ext; simp; norm_num
lemma chord_halfTime_symm (a b:X) : chord a b halfTime = chord b a halfTime := by
  simpa only [symm_halfTime] using chord_symm a b halfTime
def Geoconvex (s:Set X) : Prop :=
  ∀ ⦃a:X⦄,a ∈ s → ∀ ⦃b:X⦄,b ∈ s → ∀ t,chord a b t ∈ s
namespace Geoconvex
variable {s u:Set X}
lemma closedBall (x:X) (r:ℝ) : Geoconvex (Metric.closedBall x r) := by
  intro a ha b hb t
  rw [Metric.mem_closedBall] at *
  have h := dist_chord_le a b x x t
  rw [chord_same] at h
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  linear_combination h+(1 - (t:ℝ))*ha+(t:ℝ)*hb
end Geoconvex
def cross (a b c d:X) : ℝ :=
  (dist a d^2+dist b c^2 - dist a c^2 - dist b d^2)/2
end
section
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y] [Fact (Space Y)]
variable {a b z:X} {t:I}
lemma cross_neg (a b c d:X) : cross a b d c = -cross a b c d := by
  simp only [cross]; ring
end
section
variable {X Y:Type*} [MetricSpace X] [Fact (Space X)] [MetricSpace Y] [Fact (Space Y)]
variable {a b z:X} {t:I}
lemma cn_joint (a b c d:X) (t:I) :
    dist (chord a c t) (chord b d t)^2 ≤
    (1 - (t:ℝ))^2*dist a b^2+(t:ℝ)^2*dist c d^2 +
      2*(1 - (t:ℝ))*t*cross a b c d := by
  refine (cn _ _ _ _).trans ?_
  rw [dist_comm _ b,dist_comm _ d]
  have hb := cn a c t b
  have hd := cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a,dist_comm d c] at hd
  unfold cross
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  linear_combination (1 - (t:ℝ))*hb+(t:ℝ)*hd
private lemma polar {A B c:ℝ} (a:0 < A) (b:0 < B)
    (h : ∀ t:I,0 ≤ (1 - (t:ℝ))^2*A^2+(t:ℝ)^2*B^2 +
      2*(1 - (t:ℝ))*t * -c) : c ≤ A*B := by
  let t:I := ⟨A/(A+B),unitInterval.div_mem a.le (by positivity) (by linarith)⟩
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  linear_combination h
lemma cross_le (a b c d:X) : cross a b c d ≤ dist a b*dist c d := by
  by_cases hab:a = b
  · subst b; simp only [cross,dist_self]; exact le_of_eq (by ring)
  by_cases hcd:c = d
  · subst d; simp only [cross,dist_self]; exact le_of_eq (by ring)
  refine polar (dist_pos.mpr hab) (dist_pos.mpr hcd) ?_
  intro t
  rw [dist_comm c d, ← cross_neg]
  exact (sq_nonneg _).trans (cn_joint _ _ _ _ _)
end
end OAI.Transcendence.Schanuel.CAT
namespace OAI.Transcendence.Schanuel.Cube.Geodesic
open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval
variable {K S T:Type} [Field K]
structure Geometry (K:Type) [Field K] : Prop where
  wirelaws {S:Type} (p:Price K S) : WireLaws p.d
  compact {S:Type} (D:S → S → ℝ) :
    IsCompact {p:Price K S | ∀ a b,p.d a b ≤ D a b}
  stretch {S T:Type} [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p:Price K S) (i:S → T) (f g:T → S)
    (hf:Function.LeftInverse f i) (hg:Function.LeftInverse g i)
    (t:ℝ) (ht:t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q:Price K T,q.pull i = p ∧
      ∀ x,q x ≤ (1-t)*p (Obj.map f x)+t*p (Obj.map g x)
lemma geometry [Fact Laws] (e:K →+* ℂ) : Geometry K where
  wirelaws := Laws.wirelaws Fact.out e
  compact := Laws.compact Fact.out
  stretch := Laws.stretch Fact.out
lemma pull_id (p:Price K S) : p.pull id = p := by
  refine Price.ext fun _ => ?_; rw [Price.pull_apply,Obj.map_id]
lemma dist_pull (p:Price K T) (f:S → T) :
    (p.pull f).d = Distance.pull p.d f :=
  funext fun a => funext fun b => Price.d_pull _ _ a b
lemma lift_obj {A:Type} [Nonempty A] (x:Obj K S) (e:A → S)
    (h:x.supp ⊆ range e) : ∃ y:Obj K A,Obj.map e y = x := by
  use Obj.map (Function.invFun e) x
  rw [Obj.map_map,Obj.map_congr (f := e ∘ Function.invFun e) (g := id)
      (fun _ hi => Function.invFun_eq (h hi)),Obj.map_id]
lemma finite_source [Nonempty S] (x:Obj K S) :
    ∃ (A:Type) (_:Finite A) (_:Nonempty A) (e:A → S) (y:Obj K A),Obj.map e y = x := by
  let a := Classical.arbitrary S
  let s := insert a x.supp
  have:Nonempty s := ⟨⟨a,mem_insert ..⟩⟩
  exact ⟨s,x.finite_supp.insert _,this,Subtype.val,
    lift_obj x _ (fun _ hi => ⟨⟨_,Or.inr hi⟩,rfl⟩)⟩
section
variable [Fact (Geometry K)]
lemma proper [Nonempty S] : IsProperMap (Price.d:Price K S → Distance S) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi fun _ => continuous_pi fun _ => Price.continuous_d .., ?_⟩
  intro F d hd
  have lim (x:Obj K S) : ∃ r,Tendsto (fun p:Price K S => p x) F (𝓝 r) := by
    obtain ⟨A,_,_,e,y,rfl⟩ := finite_source x
    let P (p:Price K S) := p.pull e
    have bound : ∀ᶠ p in F, ∀ a b,(P p).d a b ≤ d (e a) (e b)+1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      unfold P; simp only [Price.d_pull]
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd (e a)) (e b) (ge_mem_nhds (lt_add_one _))
    obtain ⟨q,_,h⟩ := (Geometry.compact (Fact.out:Geometry K) fun a b => d (e a) (e b)+1)
      |>.ultrafilter_le_nhds (F.map P) (le_principal_iff.mpr bound)
    exact ⟨_,((Price.continuous_eval y).tendsto q).comp (show Tendsto P F (𝓝 q) from h)⟩
  choose p hp using lim
  exact ⟨⟨p,Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr hp) (Eventually.of_forall Price.spec)⟩,
    tendsto_id'.mp (IsInducing.subtypeVal.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hp))⟩
lemma stretch [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p:Price K S) (i:S → T) (f g:T → S)
    (hf:Function.LeftInverse f i) (hg:Function.LeftInverse g i)
    {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) :
    ∃ q:Price K T,q.pull i = p ∧
      (∀ x,q x ≤ (1-t)*p (Obj.map f x)+t*p (Obj.map g x)) ∧
      ∀ z,Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q,eq,h⟩ := Geometry.stretch (Fact.out:Geometry K) p i f g hf hg t ht
  refine ⟨q,eq,h,fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y)+t*p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  have e:q.d (i (f z)) (i (g z)) = p.d (f z) (g z) := by rw [← Price.d_pull,eq]
  rw [hf,hg,(Geometry.wirelaws (Fact.out:Geometry K) p).self] at a b
  have c := (Geometry.wirelaws (Fact.out:Geometry K) q).triangle (i (f z)) z (i (g z))
  unfold Between
  rw [e] at c ⊢
  constructor <;> linarith only [a,b,c]
lemma addSite [Finite S] [Nonempty S] (p:Price K S) (a b:S)
    {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) :
    ∃ q:Price K (Option S),q.pull some = p ∧ Between q.d (some a) (some b) none t :=
  let ⟨q,e,_,h⟩ := stretch p some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  ⟨q,e,h none⟩
def family (K:Type) [Field K] [Fact (Geometry K)] : Family where
  good {S} _ _ d := ∃ p:Price K S,p.d = d
  closed _ _ _ := proper.isClosed_range
  pull := by
    rintro _ _ _ _ _ _ _ ⟨p,rfl⟩ f; exact ⟨_,dist_pull p f⟩
  smul := by
    rintro _ _ _ _ ⟨p,rfl⟩ s hs; exact ⟨p.scale s hs.le,rfl⟩
  insert := by
    rintro _ _ _ _ ⟨p,rfl⟩ a b t ht
    obtain ⟨q,e,h⟩ := addSite p a b ht
    exact ⟨q.d,⟨q,rfl⟩,by rw [← dist_pull,e],h⟩
  laws := by
    rintro _ _ _ _ ⟨p,rfl⟩; exact Geometry.wirelaws (Fact.out:Geometry K) p
lemma plane [Finite S] [Nonempty S] (p:Price K S) (h:NonTree p.d) :
    ∃ q:Price K Plane,q.d = dist := by
  let := Fintype.ofFinite S
  let A := Finset Plane
  let site (s:A) : Option s → Plane := fun x => x.elim 0 Subtype.val
  let f (s:A) (x:Plane) : Option s := if hx:x ∈ s then some ⟨x,hx⟩ else none
  let d (s:A) (x y:Plane) := dist (site s (f s x)) (site s (f s y))
  have lim:Tendsto d atTop (𝓝 dist) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
      tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_finset_mem_atTop x,eventually_finset_mem_atTop y]
      with s (hx:x ∈ s) (hy:y ∈ s)
    simp [d,f,site,hx,hy]
  apply proper.isClosed_range.mem_of_tendsto lim
  refine Eventually.of_forall fun s => ?_
  obtain ⟨q,e⟩ := (family K).plane ⟨p,rfl⟩ h (site s)
  exact ⟨q.pull (f s),by rw [dist_pull,e]; rfl⟩
lemma space_of_segments [MetricSpace S] (p:Price K S) (e:p.d = dist)
    (h : ∀ (a b:S) (t:I), ∃ c,Between dist a b c t) : CAT.Space S where
  segment a b t := by
    obtain ⟨c,hc⟩ := h a b t
    refine ⟨c,fun z => ?_⟩
    let f:Fin 4 → S := ![a,b,c,z]
    have g:(family K).good (fun i j => dist (f i) (f j)) :=
      ⟨p.pull f,by rw [dist_pull,e]; rfl⟩
    rw [dist_comm z c,dist_comm z a,dist_comm z b,
      mul_comm (1 - (t:ℝ)) (t:ℝ)]
    exact (family K).cat (x := 0) (y := 1) (o := 2) g t.2 hc 3
inductive Term (S:Type)
| leaf (s:S)
| join (a b:Term S) (t:I)
open Term
def Term.height:Term S → ℕ
  | .leaf _ => 0
  | .join a b _ => max a.height b.height+1
def request (K:Type) [Field K] : Term S → Set (Price K (Term S))
  | .leaf _ => univ
  | .join a b t => {q | Between q.d a b (join a b t) t}
end
section
open Term
lemma closed_request (v:Term S) : IsClosed (request K v) := by
  cases v with
  | leaf => exact isClosed_univ
  | join a b t =>
    exact (isClosed_eq (Price.continuous_d ..)
        (continuous_const.mul (Price.continuous_d ..))).inter
      (isClosed_eq (Price.continuous_d ..) (continuous_const.mul (Price.continuous_d ..)))
end
section
variable [Fact (Geometry K)]
open Term
private lemma extension [Finite S] [Nonempty S] (p:Price K S) (a b:S) (t:I)
    {M:ℝ} (hd : ∀ x y,p.d x y ≤ M) :
    ∃ q:Price K (Option S),(∀ x y,q.d x y ≤ M) ∧
      q.pull some = p ∧ Between q.d (some a) (some b) none t := by
  let f (x:Option S) := x.getD a
  let g (x:Option S) := x.getD b
  obtain ⟨q,eq,h,h'⟩ := stretch p some f g (fun _ => rfl) (fun _ => rfl) t.2
  refine ⟨q,fun x y => ?_,eq,h' none⟩
  calc
    _ ≤ (1-(t:ℝ))*(p.pull f).d x y+t*(p.pull g).d x y := h _
    _ ≤ (1-(t:ℝ))*M+t*M := by
      rw [Price.d_pull,Price.d_pull]
      exact add_le_add (mul_le_mul_of_nonneg_left (hd ..) (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left (hd ..) t.2.1)
    _ = M := by ring
private lemma finiteRequests [Finite S] [Nonempty S] (p:Price K S) {M:ℝ}
    (hd : ∀ x y,p.d x y ≤ M) (s:Finset (Term S)) :
    ∃ (A:Type) (_:Finite A) (_:Nonempty A) (q:Price K A) (f:Term S → A),
      (∀ x y,q.d x y ≤ M) ∧ q.pull (f ∘ leaf) = p ∧
      ∀ v ∈ s,q.pull f ∈ request K v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · let f:Term S → S
        | .leaf i => i
        | _ => Classical.arbitrary S
      exact ⟨S,inferInstance,inferInstance,p,f,hd,pull_id p,by simp⟩
    obtain ⟨v,hv,hmax⟩ := s.exists_max_image Term.height hne
    obtain ⟨A,_,_,q,f,hq,he,req⟩ := ih _ (Finset.erase_ssubset hv)
    cases v with
    | leaf i =>
      refine ⟨A,inferInstance,inferInstance,q,f,hq,he,fun w hw => ?_⟩
      rcases eq_or_ne w (leaf i) with rfl|ne
      · trivial
      · exact req _ (Finset.mem_erase.mpr ⟨ne,hw⟩)
    | join a b t =>
      let v := join a b t
      obtain ⟨q',hq',e,bet⟩ := extension q (f a) (f b) t hq
      let g (u:Term S) := if u = v then none else some (f u)
      refine ⟨Option A,inferInstance,inferInstance,q',g,hq', ?_, ?_⟩
      · rw [show g ∘ leaf = some ∘ (f ∘ leaf) by ext; simp [g,v],Price.pull_comp,e,he]
      intro w hw
      cases w with
      | leaf => trivial
      | join x y z =>
        have lt:max x.height y.height+1 ≤ v.height := hmax _ hw
        have hx:x ≠ v := ne_of_apply_ne Term.height (by omega)
        have hy:y ≠ v := ne_of_apply_ne Term.height (by omega)
        change Between (q'.pull g).d x y (join x y z) z
        simp only [Between,Price.d_pull,g,if_neg hx,if_neg hy]
        split
        · rename_i hh
          obtain ⟨rfl,rfl,rfl⟩ := Term.join.inj hh
          exact bet
        · rename_i hh
          have r:Between (q.pull f).d x y (join x y z) z :=
            req _ (Finset.mem_erase.mpr ⟨hh,hw⟩)
          simpa only [← e,Between,Price.d_pull] using r
private lemma terms [Finite S] [Nonempty S] (p:Price K S) :
    ∃ q:Price K (Term S),q.pull leaf = p ∧ ∀ v,q ∈ request K v := by
  obtain ⟨M,hM⟩ := (finite_range (Function.uncurry p.d)).bddAbove
  have cmp := (Geometry.compact (Fact.out:Geometry K) (fun _ _ => M)).inter_right
    (isClosed_eq (Price.continuous_pull Term.leaf) (continuous_const (y := p)))
  obtain ⟨r,⟨-,hr⟩,h⟩ := cmp.inter_iInter_nonempty (request K) closed_request fun s => by
    obtain ⟨A,_,_,q,f,hq,he,req⟩ := finiteRequests p
      (fun x y => hM (mem_range_self (x,y))) s
    rw [Price.pull_comp] at he
    exact ⟨_,⟨fun x y => (q.d_pull f x y).le.trans (hq ..),he⟩,mem_iInter₂.mpr req⟩
  exact ⟨r,hr,mem_iInter.mp h⟩
end
section
open Term
variable [Fact Laws]
private lemma pull_le (p:Price K T) (f g:S → T) (h : ∀ i,p.d (f i) (g i) = 0)
    (x:Obj K S) : p.pull f x ≤ p.pull g x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  simpa [h] using Laws.move Fact.out p r (r.lay.finite_supp.toFinset) (by simp) f g
end
section
variable [Fact (Geometry K)]
open Term
variable [Fact Laws]
lemma pull_eq (p:Price K T) (f g:S → T) (h : ∀ i,p.d (f i) (g i) = 0) :
    p.pull f = p.pull g :=
  Price.ext fun x => (pull_le p f g h x).antisymm (pull_le _ _ _
    (fun i => ((Geometry.wirelaws (Fact.out:Geometry K) p).comm ..).trans (h i)) _)
lemma realize [Finite S] [Nonempty S] (p:Price K S) :
    ∃ (X:Type) (_:MetricSpace X) (_:Fact (CAT.Space X))
      (p':Price K X) (f:S → X),p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q,he,req⟩ := terms p
  let := (Geometry.wirelaws (Fact.out:Geometry K) q).space
  let X := SeparationQuotient (Term S)
  let π:Term S → X := SeparationQuotient.mk
  choose g hg using (show Function.Surjective π from SeparationQuotient.surjective_mk)
  have iso (x y) : q.d x y = dist (π x) (π y) := rfl
  have e:(q.pull g).d = dist := by
    funext x y
    rw [Price.d_pull,iso,hg,hg]
  have sp:CAT.Space X := space_of_segments _ e fun x y t => by
    rw [← hg x, ← hg y]
    refine ⟨π (join (g x) (g y) t),req (join (g x) (g y) t)⟩
  refine ⟨X,inferInstance,⟨sp⟩,q.pull g,π ∘ leaf,e, ?_⟩
  rw [← Price.pull_comp, ← he]
  apply pull_eq
  intro i; rw [iso,Function.comp_apply,hg]; exact dist_self _
private lemma joint_finite [Finite S] [Finite T] [Nonempty T]
    (p:Price K T) (a b c:S → T) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i,Between p.d (a i) (b i) (c i) t) (x:Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x+t*p.pull b x := by
  obtain ⟨q,rfl,h,h'⟩ := stretch p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have laws := Geometry.wirelaws (Fact.out:Geometry K) q
  have eq:q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply pull_eq
    intro i
    have bet:Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between,Price.d_pull] using hb i
    have bet':Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact le_antisymm
      ((laws.convex _ _ _ _ _ _ _ ht bet bet').trans (by simp [laws.self]))
      (q.d_nonneg ..)
  rw [← Price.pull_comp,eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map,Obj.map_map] at h
  exact h
lemma joint (p:Price K T) (a b c:S → T) {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i,Between p.d (a i) (b i) (c i) t) (x:Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x+t*p.pull b x := by
  rcases isEmpty_or_nonempty S with he|hne
  · rw [Subsingleton.elim a c,Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A,_,_,e,y,rfl⟩ := finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between,Price.d_pull]; exact hb (e i)) y
  simp only [Price.pull_apply,Obj.map_map] at h ⊢
  exact h
lemma chord [MetricSpace T] [Fact (CAT.Space T)] (p:Price K T) (e:p.d = dist)
    (a b:S → T) (t:I) (x:Obj K S) :
    p.pull (fun i => CAT.chord (a i) (b i) t) x ≤
      (1-(t:ℝ))*p.pull a x+t*p.pull b x := by
  refine joint p a b _ t.2 (fun i => ?_) x
  rw [e]
  exact ⟨(dist_comm ..).trans (CAT.dist_chord_left ..),CAT.dist_chord_right ..⟩
end
end OAI.Transcendence.Schanuel.Cube.Geodesic
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor Tensor.WireGeometry
open scoped Classical
open Filter Topology
open scoped Pointwise
namespace Square
abbrev S := Fin 4
abbrev bridge (a b:S) := (Raw.edge ℚ a b (Fin 2)).obj
abbrev Side₁ := bridge 0 1*bridge 2 3
abbrev Side₂ := bridge 0 3*bridge 2 1
abbrev diagonal := (Raw.edge ℚ (0:S) 2 (Fin 2)).prod (Raw.edge ℚ (1:S) 3 (Fin 2))
abbrev cross := diagonal.obj
def stock:Set (Obj ℚ S) := {Side₁,Side₂}
lemma bridge_ne {a b:S} : bridge a b ≠ 0 := Raw.edge_ne _ _ _ _
lemma live:Live stock :=
  ⟨Side₁, .inl rfl,mul_ne_zero bridge_ne bridge_ne⟩
lemma buy (h : ∀ p:Price ℚ S, ¬ NonTree p.d) : AsymptoticSpan cross stock := by
  refine AsymptoticOrder.buy (AsymptoticOrder.of_prices {cross} stock (Set.finite_singleton _) ?_
    ((Set.finite_singleton _).insert _) live ?_) rfl
  · exact ⟨cross,rfl,mul_ne_zero bridge_ne bridge_ne⟩
  rintro p _ (rfl:_ = cross)
  have pair (a b c d:S) : p (bridge a b*bridge c d) = p.d a b+p.d c d :=
    p.mul bridge_ne bridge_ne
  have g:p cross ≤ max (p Side₁) (p Side₂) := by
    unfold cross diagonal Side₁ Side₂
    rw [Raw.prod_obj,pair,pair,pair]
    exact le_of_not_gt fun e => h p ⟨0,2,1,3,e⟩
  rcases le_max_iff.mp g with g|g
  · exact ⟨Side₁, .inl rfl,g⟩
  · exact ⟨Side₂, .inr rfl,g⟩
end Square
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Schanuel.TensorPrice.Square
open Matrix
private def wordMesh {X J:Type} [Fintype J] (W:J → X → ℤ) (D Q:ℤ) :
    AddSubgroup (X → ℝ) where
  carrier := {x | ∃ (c:J → ℤ) (z:X → ℤ), ∀ i,
    x i = (∑ j,(c j:ℝ)*(W j i:ℝ))/D+Q*z i}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,u,ha⟩ ⟨b,v,hb⟩
    refine ⟨a+b,u+v,fun i => ?_⟩
    simp only [Pi.add_apply,ha,hb,Int.cast_add,add_mul,Finset.sum_add_distrib,add_div]
    ring
  neg_mem' := by
    rintro x ⟨a,u,ha⟩
    refine ⟨-a, -u,fun i => ?_⟩
    simp only [Pi.neg_apply,ha,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
    ring
lemma real_mesh {X J:Type} [Fintype X] [Fintype J]
    (W:J → X → ℤ) (Y:X → ℤ) (D Q:ℤ) (hD:0 < D) (hQ:0 < Q)
    (H B:ℝ) (hH:0 < H) (hb : ∀ j i, |(W j i:ℝ)| ≤ B)
    (hgap:(Fintype.card X:ℝ)*H*B < D)
    (ht : ∀ f:X → ℤ,(∀ i, |(f i:ℝ)| ≤ Q*H) →
      (∀ j, ∑ i,f i*W j i = 0) → ∑ i,f i*Y i = 0) :
    ∃ c:J → ℤ,(∀ j, |c j| ≤ Q*D) ∧ ∀ i, ∃ z:ℤ,
      |(Y i:ℝ) - (∑ j,(c j:ℝ)*(W j i:ℝ))/D - Q*z| ≤
        (Fintype.card X:ℝ)^2/H := by
  classical
  have hD':0 < (D:ℝ) := by exact_mod_cast hD
  have hQ':0 < (Q:ℝ) := by exact_mod_cast hQ
  have dual (y:X → ℝ) (hy : ∀ i, |y i| ≤ H)
      (hint : ∀ v ∈ wordMesh W D Q, ∃ n:ℤ,y ⬝ᵥ v = n) :
      y ⬝ᵥ (fun i => (Y i:ℝ)) = 0 := by
    have scaled (i:X) : ∃ a:ℤ,(Q:ℝ)*y i = a := by
      have hm:Pi.single i (Q:ℝ) ∈ wordMesh W D Q := by
        refine ⟨0,Pi.single i 1,fun k => ?_⟩
        by_cases h:k = i <;> simp [h]
      obtain ⟨a,ha⟩ := hint _ hm
      rw [dotProduct_single] at ha
      exact ⟨a,(mul_comm _ _).trans ha⟩
    choose f hf using scaled
    have small (i) : |(f i:ℝ)| ≤ Q*H := by
      rw [← hf,abs_mul,abs_of_pos hQ']
      exact mul_le_mul_of_nonneg_left (hy i) hQ'.le
    have dot (x:X → ℤ) :
        ((∑ i,f i*x i:ℤ) : ℝ) = Q*(y ⬝ᵥ fun i => (x i:ℝ)) := by
      simp only [dotProduct,Int.cast_sum,Int.cast_mul, ← hf,Finset.mul_sum,mul_assoc]
    have ann (j:J) : ∑ i,f i*W j i = 0 := by
      have hm:(D:ℝ)⁻¹ • (fun i => (W j i:ℝ)) ∈ wordMesh W D Q := by
        refine ⟨Pi.single j 1,0,fun i => ?_⟩
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp [div_eq_inv_mul]
        · intro k _ h
          simp [Pi.single_eq_of_ne h]
      obtain ⟨a,ha⟩ := hint _ hm
      rw [dotProduct_smul,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ hD'.ne'] at ha
      have lt : |y ⬝ᵥ (fun i => (W j i:ℝ))| < (D:ℝ) := by
        refine lt_of_le_of_lt ?_ hgap
        rw [dotProduct,mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hy i) (hb j i) (abs_nonneg _) hH.le)
      have hz:a = 0 := by
        by_contra h
        rw [ha,abs_mul,abs_of_pos hD'] at lt
        exact lt.not_ge (le_mul_of_one_le_right hD'.le (by exact_mod_cast Int.one_le_abs h))
      apply Int.cast_injective (α := ℝ)
      rw [dot,ha,hz,Int.cast_zero,mul_zero,mul_zero]
    have h := dot Y
    rw [ht f small ann,Int.cast_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hQ'.ne'
  obtain ⟨x,⟨c,z,hx⟩,close⟩ :=
    Arith.TransferProof.sup_norm (wordMesh W D Q).toIntSubmodule
      (fun i => (Y i:ℝ)) H hH dual
  let r (j:J) := c j % (Q*D)
  let t (j:J) := c j/(Q*D)
  refine ⟨r,fun j => ?_,fun i => ⟨z i + ∑ j,t j*W j i, ?_⟩⟩
  · have hp := mul_pos hQ hD
    rw [abs_of_nonneg (show 0 ≤ r j from Int.emod_nonneg _ hp.ne')]
    exact (Int.emod_lt_of_pos _ hp).le
  · have splitSum : ∑ j,(c j:ℝ)*(W j i:ℝ) =
        (∑ j,(r j:ℝ)*(W j i:ℝ))+(Q:ℝ)*D * ↑(∑ j,t j*W j i:ℤ) := by
      rw [Int.cast_sum,Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have he:(c j:ℝ) = (r j:ℝ)+(Q:ℝ)*D*(t j:ℝ) := by
        exact_mod_cast (Int.emod_add_mul_ediv (c j) (Q*D)).symm
      rw [he,Int.cast_mul]
      ring
    have repr:x i = (∑ j,(r j:ℝ)*(W j i:ℝ))/D +
        Q * ↑(z i + ∑ j,t j*W j i:ℤ) := by
      rw [hx i,splitSum,Int.cast_add]
      field_simp
      ring
    rw [sub_sub, ← repr,abs_sub_comm]
    exact (norm_le_pi_norm (x - fun i => (Y i:ℝ)) i).trans close
end OAI.Transcendence.Schanuel.TensorPrice.Square
namespace OAI.Transcendence.Schanuel.TensorPrice.Square
open Tensor
open scoped Pointwise
def maskAlphabet:Alpha ℚ S :=
  {p | ∃ r t:Raw ℚ S,r.obj ∈ stock^p.1 ∧ t.obj = p.2 ∧ Mask r t}
lemma maskReceives:Receives maskAlphabet stock := by
  intro m _ x hx
  obtain ⟨r,rfl⟩ := x.exists_rep
  refine ⟨r,rfl,fun n _ t h => ⟨r.power n,t,?_,rfl,h⟩⟩
  change (r.power n).obj ∈ stock^(m*n)
  rw [Raw.power_obj,pow_mul]
  exact Set.pow_mem_pow hx
lemma Mask.prod {r u t v:Raw ℚ S} (h:Mask r t) (g:Mask u v) :
    Mask (r.prod u) (t.prod v) := by
  obtain ⟨k,hk,bk,ek⟩ := h
  obtain ⟨l,hl,bl,el⟩ := g
  have localPair:((r.lay.prod u.lay).prod (t.lay.prod v.lay)).Local
      ((r.lay.prod t.lay).prod (u.lay.prod v.lay))
      (fun x => ((x.1.1,x.2.1),x.1.2,x.2.2)) :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2.1⟩,e.1.2,e.2.2⟩
  refine ⟨_,(hk.tmul hl).pull localPair,?_,?_⟩
  · rintro ⟨⟨i,j⟩,⟨a,b⟩⟩
    change k (i,a)*l (j,b) = 0 ∨ k (i,a)*l (j,b) = 1
    rcases bk (i,a) with e|e <;> rcases bl (j,b) with f|f <;> simp [e,f]
  · let := Fintype.ofFinite r.X
    let := Fintype.ofFinite u.X
    rintro ⟨a,b⟩
    change t.val a*v.val b = ∑ᶠ i:r.X × u.X,
      (r.val i.1*u.val i.2)*((k (i.1,a)*l (i.2,b) : ℤ) : ℚ)
    rw [ek,el]
    simp only [finsum_eq_sum_of_fintype,Fintype.sum_prod_type,Int.cast_mul]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma mask_source {r u t:Raw ℚ S} (h:Mask r t) (e:u.obj = r.obj) (z:u.obj ≠ 0) :
    Mask u t := by
  obtain ⟨k,hk,bk,ek⟩ := h
  obtain ⟨f,hf,hv⟩ := Raw.iso_of e z
  have pull:(u.lay.prod t.lay).Local (r.lay.prod t.lay) (fun x => (f x.1,x.2)) :=
    fun i _ _ a => ⟨hf i a.1,a.2⟩
  refine ⟨_,hk.pull pull,fun _ => bk _,?_⟩
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite u.X
  intro j
  rw [ek,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,← f.sum_comp]
  simp only [hv]
private lemma mask_target {r u t:Raw ℚ S} (h:Mask r u) (e:t.obj = u.obj) :
    Mask r t := by
  by_cases z:t.obj = 0
  · refine ⟨fun _ => 0,Layout.pure_const ..,fun _ => .inl rfl,?_⟩
    intro j
    rw [Raw.obj_zero.mp z]
    simp
  obtain ⟨k,hk,bk,ek⟩ := h
  obtain ⟨f,hf,hv⟩ := Raw.iso_of e z
  have pull:(r.lay.prod t.lay).Local (r.lay.prod u.lay) (fun x => (x.1,f x.2)) :=
    fun i _ _ a => ⟨a.1,hf i a.2⟩
  exact ⟨_,hk.pull pull,fun _ => bk _,fun j => (hv j).trans (ek (f j))⟩
lemma word_mask {n:ℕ} {t:Raw ℚ S} (h:t.obj ∈ Words maskAlphabet n) :
    ∃ r:Raw ℚ S,r.obj ∈ stock^n ∧ Mask r t := by
  have hw:(n,t.obj) ∈ maskAlphabet := by
    refine word_induction (p := fun m x => (m,x) ∈ maskAlphabet) h ?_ (fun _ _ _ a => a) ?_
    · refine ⟨Raw.one ℚ S,Raw.one ℚ S,?_,rfl,fun _ => 1,Layout.pure_const ..,
        fun _ => .inr rfl,?_⟩
      · change (Raw.one ℚ S).obj ∈ stock^0
        rw [Raw.one_obj,pow_zero,Set.mem_one]
      · intro j
        change (1:ℚ) = ∑ᶠ _i:Unit,(1:ℚ)*((1:ℤ) : ℚ)
        simp [finsum_eq_sum_of_fintype]
    · rintro m x l y ⟨r,t,hr,ht,h⟩ ⟨u,v,hu,hv,g⟩
      refine ⟨r.prod u,t.prod v,?_,?_,Mask.prod h g⟩
      · change r.obj*u.obj ∈ stock^(m+l)
        rw [pow_add]
        exact Set.mul_mem_mul hr hu
      · exact congrArg₂ (· * ·) ht hv
  obtain ⟨r,u,hr,hu,g⟩ := hw
  exact ⟨r,hr,mask_target g hu.symm⟩
end OAI.Transcendence.Schanuel.TensorPrice.Square
namespace OAI.Transcendence.Schanuel.TensorPrice.Square
open OAI.Transcendence.Tensor
open OAI.Transcendence.Tensor.Diagonal
abbrev pairQ (a b c d:S) (w:ℕ) :=
  (Raw.edge ℚ a b (Crossing.Label w)).prod (Raw.edge ℚ c d (Crossing.Label w))
abbrev boundaryQ (u v:ℕ) := (pairQ 0 1 2 3 u).prod (pairQ 1 2 0 3 v)
abbrev crossQ (n:ℕ) := pairQ 0 2 1 3 n
private lemma mask_bits {X:Type} {L:Layout S X} {k:X → ℤ}
    (hk:L.Pure k) (hz : ∀ x,k x = 0 ∨ k x = 1) :
    ∃ g:S → X → ℤ,(∀ s,L.At s (g s)) ∧
      (∀ s x, |g s x| ≤ 1) ∧ ∀ x,k x = ∏ s,g s x := by
  obtain ⟨f,hf,he⟩ := hk.factor_nonempty Finset.univ Finset.univ_nonempty (by simp)
  let bit (a:ℤ) : ℤ := if a = 0 then 0 else 1
  refine ⟨fun s x => bit (f s x),fun s => (hf s).then_apply bit, ?_, ?_⟩
  · intro s x
    by_cases h:f s x = 0 <;> simp [bit,h]
  intro x
  rcases hz x with hx | hx
  · obtain ⟨s,hs,hzero⟩ := Finset.prod_eq_zero_iff.mp ((he x).symm.trans hx)
    rw [hx]
    symm
    exact Finset.prod_eq_zero hs (show bit (f s x) = 0 from if_pos hzero)
  · have hn : ∏ s,f s x ≠ 0 := by rw [← he,hx]; norm_num
    rw [hx]
    symm
    exact Finset.prod_eq_one fun s hs => if_neg (Finset.prod_ne_zero_iff.mp hn s hs)
private abbrev diagQ {u v:ℕ} (i j:Crossing.Label u) (a b:Crossing.Label v) :
    (boundaryQ u v).X := (((i,i),(j,j)),((a,a),(b,b)))
private abbrev sameQ {n:ℕ} (x:Crossing.Label n) : (crossQ n).X :=
  ((x,x),(x,x))
private lemma diagQ_sum {u v:ℕ} (g:(boundaryQ u v).X → ℚ) :
    ∑ y,(boundaryQ u v).val y*g y =
      ∑ i, ∑ j, ∑ a, ∑ b,g (diagQ i j a b) := by
  change ∑ y,(wire _ ℚ y.1.1*wire _ ℚ y.1.2 *
    (wire _ ℚ y.2.1*wire _ ℚ y.2.2))*g y = _
  simp only [Fintype.sum_prod_type,mul_assoc, ← Finset.mul_sum]
  simp [wire,diagQ]
lemma mask_table {n u v:ℕ} (hu:u+v = n) (w:(crossQ n).X → ℚ)
    (h:Mask (boundaryQ u v) (Raw.of (crossQ n).lay w)) :
    ∃ t:Crossing.Term n,t.Small 0 ∧ ∀ x:(crossQ n).X,
      w x = (t.contract x.1.1 x.2.1 x.1.2 x.2.2:ℚ) := by
  obtain ⟨k,hk,hz,hw⟩ := h
  obtain ⟨g,hg,hb,he⟩ := mask_bits hk hz
  let T (s:S) : Crossing.Table n u v := fun x i a =>
    g s (diagQ i i a a,sameQ x)
  have small (s:S) (x i a) : |T s x i a| ≤ (2:ℤ)^(0*n) := by
    rw [zero_mul,pow_zero]
    exact hb s _
  have link (x:(crossQ n).X) (i j:Crossing.Label u) (a b:Crossing.Label v) :
      k (diagQ i j a b,x) =
        T 0 x.1.1 i b*T 1 x.2.1 i a*T 2 x.1.2 j a*T 3 x.2.2 j b := by
    rw [he,Fin.prod_univ_four]
    unfold T
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
    all_goals
      refine hg _ _ _ ?_
      simp +decide [diagQ,sameQ,crossQ,boundaryQ,pairQ,Raw.edge,Raw.prod,Raw.of,
        Layout.wire]
  refine ⟨⟨u,v,hu.le,T 0,T 1,T 2,T 3,0⟩,
    ⟨?_,small 0,small 1,small 2,small 3⟩, ?_⟩
  · simp
  intro x
  have eq:w x = ∑ᶠ y,(boundaryQ u v).val y*(k (y,x) : ℚ) := hw x
  rw [eq,finsum_eq_sum_of_fintype,diagQ_sum]
  simp only [link,Crossing.Term.contract,Int.cast_sum]
end OAI.Transcendence.Schanuel.TensorPrice.Square
namespace OAI.Transcendence.Schanuel.TensorPrice.Square
open Tensor Tensor.Diagonal Tensor.WireGeometry Filter
open scoped Pointwise Classical
lemma bridge_pow (a b:S) (w:ℕ) :
    (bridge a b)^w = (Raw.edge ℚ a b (Crossing.Label w)).obj := by
  rw [bridge,Raw.edge_pow]
  exact Raw.edge_equiv _ _ _ (Fintype.equivOfCardEq (by simp [Crossing.Label]))
lemma cross_power (n:ℕ) : cross^n = (crossQ n).obj := by
  change (bridge 0 2*bridge 1 3)^n = _
  rw [mul_pow,bridge_pow,bridge_pow]
  rfl
lemma stock_pair {n:ℕ} {x:Obj ℚ S} (h:x ∈ stock^n) :
    ∃ u v,u+v=n ∧ x = Side₁^u*Side₂^v := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,Set.mem_one] at h
    exact ⟨0,0,rfl,by simp [h]⟩
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨u,v,e,rfl⟩ := ih ha
    rcases hb with (rfl|hb)
    · exact ⟨u+1,v,by omega,by rw [pow_succ]; ac_rfl⟩
    · obtain rfl:b = Side₂ := hb
      exact ⟨u,v+1,by omega,by rw [pow_succ]; exact mul_assoc _ _ _⟩
lemma boundary_eq (u v:ℕ) : (boundaryQ u v).obj = Side₁^u*Side₂^v := by
  have s:bridge 2 1 = bridge 1 2 := Raw.edge_symm ℚ _ _
  rw [Side₁,Side₂,s,mul_comm (bridge 0 3),mul_pow,mul_pow]
  simp only [bridge_pow]
  rfl
lemma word_table {n:ℕ} {w:(crossQ n).X → ℚ}
    (h:(Raw.of (crossQ n).lay w).obj ∈ Words maskAlphabet n) :
    ∃ t:Crossing.Term n,t.Small 0 ∧ ∀ x:(crossQ n).X,
      w x = (t.contract x.1.1 x.2.1 x.1.2 x.2.2:ℚ) := by
  obtain ⟨r,hr,hm⟩ := word_mask h
  obtain ⟨u,v,hv,he⟩ := stock_pair hr
  have hn:(boundaryQ u v).obj ≠ 0 := by
    rw [boundary_eq]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero bridge_ne bridge_ne))
      (pow_ne_zero _ (mul_ne_zero bridge_ne bridge_ne))
  exact mask_table hv w (mask_source hm ((boundary_eq u v).trans he.symm) hn)
abbrev tableEntry {n:ℕ} (t:Crossing.Term n) (x:(crossQ n).X) : ℤ :=
  t.contract x.1.1 x.2.1 x.1.2 x.2.2
lemma table_bound {n} {t:Crossing.Term n} (h:t.Small 0) (x:(crossQ n).X) :
    |(tableEntry t x:ℝ)| ≤ 2^(2*n) := by
  rcases h with ⟨_,h₁,h₂,h₃,h₄⟩
  simp only [zero_mul,pow_zero] at h₁ h₂ h₃ h₄
  have le : |tableEntry t x| ≤
      ∑ _i:Crossing.Label t.u, ∑ _j:Crossing.Label t.u,
        ∑ _a:Crossing.Label t.v, ∑ _b:Crossing.Label t.v,(1:ℤ) := by
    unfold tableEntry Crossing.Term.contract
    iterate 4
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => ?_)
    simp only [abs_mul]
    apply le_trans (mul_le_mul (mul_le_mul
      (mul_le_mul (h₁ _ _ _) (h₂ _ _ _) (abs_nonneg _) zero_le_one)
      (h₃ _ _ _) (abs_nonneg _) (by norm_num)) (h₄ _ _ _) (abs_nonneg _) (by norm_num))
    norm_num
  have w := t.width
  simp only [Crossing.Label,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one, ← pow_add] at le
  have l : |tableEntry t x| ≤ (2:ℤ)^(2*n) :=
    le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact_mod_cast l
def scaledTable {n} (t:Crossing.Term n) (c:ℤ) (k:ℕ) : Crossing.Term n :=
  { t with t₁ := fun x i b => c*t.t₁ x i b,e := -(k:ℤ) }
lemma scaled_small {n C k:ℕ} {t:Crossing.Term n} {c:ℤ} (ht:t.Small 0)
    (hc : |c| ≤ 2^(C*n)) (hk:k ≤ C*n) : (scaledTable t c k).Small C := by
  rcases ht with ⟨_,a,b,d,g⟩
  simp only [zero_mul,pow_zero] at a b d g
  have one:(1:ℤ) ≤ 2^(C*n) := one_le_pow₀ (by decide)
  refine ⟨?_, ?_,fun x i j => (b x i j).trans one,fun x i j => (d x i j).trans one,
    fun x i j => (g x i j).trans one⟩
  · change |-(k:ℤ)| ≤ _
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact_mod_cast hk
  · intro x i j
    change |c*t.t₁ x i j| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (a _ _ _)).trans hc
lemma scaled_amount {n} (t:Crossing.Term n) (c:ℤ) (k:ℕ) (x:(crossQ n).X) :
    (2:ℝ)^(scaledTable t c k).e*tableEntry (scaledTable t c k) x =
      (c:ℝ)*tableEntry t x/(2:ℝ)^k := by
  have eq:tableEntry (scaledTable t c k) x = c*tableEntry t x := by
    simp only [tableEntry,scaledTable,Crossing.Term.contract,Finset.mul_sum,mul_assoc]
    rfl
  rw [eq,Int.cast_mul]
  simp only [scaledTable,zpow_neg,zpow_natCast,div_eq_inv_mul]
def targetEntry {n} (x:(crossQ n).X) : ℤ :=
  if x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 then 1 else 0
lemma target_rat {n} (x:(crossQ n).X) :
    (crossQ n).val x = (targetEntry x:ℚ) := by
  change wire _ ℚ x.1*wire _ ℚ x.2 = _
  by_cases a:x.1.1 = x.1.2 <;> by_cases b:x.2.1 = x.2.2 <;> simp [targetEntry,wire,a,b]
lemma rate_count {D n:ℕ} (hd:0 < D) (hn:D ≤ n) :
    (2:ℝ)^((1/(2*(D:ℝ)))*n) ≤ (2:ℝ)^(n/D) := by
  have h:n ≤ 2*D*(n/D) := by
    have hp := Nat.div_pos hn hd
    have hm := Nat.mod_lt n hd
    nlinarith [Nat.mod_add_div n D,Nat.mul_le_mul_left D hp]
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h
lemma table_approx {A n:ℕ} (hn:0 < n)
    {J:Type} [Fintype J] (t:J → Crossing.Term n) (ht : ∀ j,(t j).Small 0)
    (test : ∀ f:(crossQ n).X → ℚ,
      (∀ x,ShortEntry (((2*A+8)*n:ℕ):ℝ) (f x)) →
      (∀ j, ∑ i,f i*(tableEntry (t j) i:ℚ) = 0) →
        ∑ i,f i*(targetEntry i:ℚ) = 0) :
    ∃ c:J → ℤ,(∀ j, |c j| ≤ 2^((2*A+15)*n)) ∧
      ∀ x:(crossQ n).X, ∃ z:ℤ,
        |(targetEntry x:ℝ) - (∑ j,(c j:ℝ)*tableEntry (t j) x)/2^((A+15)*n) -
          2^(A*n)*z| ≤ (2^(A*n) : ℝ)⁻¹ := by
  have card:(Fintype.card (crossQ n).X:ℝ) = 2^(4*n) := by
    simp only [crossQ,pairQ,Raw.edge,Raw.prod,Raw.of,Crossing.Label,Fintype.card_prod,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat, ← pow_add]
    ring_nf
  have hg:(Fintype.card (crossQ n).X:ℝ)*2^((A+8)*n)*2^(2*n) <
      ((2^((A+15)*n) : ℤ) : ℝ) := by
    rw [card, ← pow_add, ← pow_add,Int.cast_pow,Int.cast_ofNat]
    apply pow_lt_pow_right₀ (by norm_num)
    nlinarith
  obtain ⟨c,hc,hw⟩ := real_mesh (fun j => tableEntry (t j)) targetEntry
    (2^((A+15)*n)) (2^(A*n)) (by positivity) (by positivity)
    (2^((A+8)*n)) (2^(2*n)) (by positivity) (fun j i => table_bound (ht j) i) hg (by
      intro f hf h
      have small (i) : ShortEntry (((2*A+8)*n:ℕ):ℝ) (f i:ℚ) := by
        apply ShortEntry.int
        refine (hf i).trans ?_
        rw [Real.rpow_natCast,Int.cast_pow,Int.cast_ofNat, ← pow_add,
          show A*n+(A+8)*n=(2*A+8)*n by ring]
      have eq := test _ small (fun j => by exact_mod_cast h j)
      exact_mod_cast eq)
  refine ⟨c,fun j => ?_,fun x => ?_⟩
  · simpa only [← pow_add,show A*n+(A+15)*n=(2*A+15)*n by ring] using hc j
  · obtain ⟨z,hz⟩ := hw x
    refine ⟨z, ?_⟩
    rw [card, ← pow_mul,show (A+8)*n=4*n*2+A*n by ring,
      pow_add,mul_comm ((2:ℝ)^(4*n*2)),div_mul_eq_div_div] at hz
    simp only [Int.cast_pow,Int.cast_ofNat] at hz
    convert hz using 1
    field_simp
lemma rate_to_crossing (h:Rate maskAlphabet 1 cross 0) :
    CrossingRule := by
  intro A D hd
  obtain ⟨U,_,hu,hfreq⟩ :=
    h ((2*A+8:ℕ) : ℝ) (by positivity) (1/(2*(D:ℝ))) (by positivity)
  refine ⟨2*A+15,?_⟩
  filter_upwards [hfreq,eventually_ge_atTop D] with n hb hn
  rw [one_mul,zero_add, ← Nat.cast_mul] at hb
  obtain ⟨W,hw,mem,test⟩ := hb (crossQ n).X (crossQ n).lay (crossQ n).val (cross_power n).symm
  choose t ht eq using fun j : ↥W =>
    word_table (n := n) (w := j.val) (words_mono hu (mem j j.property))
  obtain ⟨c,hc,hx⟩ := table_approx (A := A) (hd.trans_le hn) t ht (by
    intro f hs annih
    have hh : ∀ w ∈ W, ∑ i,f i*w i = 0 := by
      intro w hw
      have e:w = fun i => (tableEntry (t ⟨w,hw⟩) i:ℚ) := funext (eq ⟨w,hw⟩)
      exact (congrArg (fun z => ∑ i,f i*z i) e).trans (annih ⟨w,hw⟩)
    refine Eq.trans ?_ (test f hs hh)
    exact Finset.sum_congr rfl fun i _ => congrArg (f i * ·) (target_rat i).symm)
  let e := (Fintype.equivFin ↥W).symm
  let T (j : ↥W) := scaledTable (t j) (c j) ((A+15)*n)
  refine ⟨_,fun j => T (e j),?_,fun _ => scaled_small (ht _) (hc _) (Nat.mul_le_mul_right _ (by omega)),?_⟩
  · rw [Fintype.card_coe]
    exact_mod_cast hw.trans (rate_count hd hn)
  · intro x₁ x₂ x₃ x₄
    let x:(crossQ n).X := ((x₁,x₃),(x₂,x₄))
    obtain ⟨z,hz⟩ := hx x
    refine ⟨z,?_⟩
    have sy:(targetEntry x:ℝ) = if x₁=x₃ ∧ x₂=x₄ then 1 else 0 := by
      simp [targetEntry,x,apply_ite]
    have sw:(∑ j,(2:ℝ)^(T (e j)).e*tableEntry (T (e j)) x) =
        (∑ j,(c j:ℝ)*tableEntry (t j) x)/2^((A+15)*n) := by
      rw [e.sum_comp (fun i => (2:ℝ)^(T i).e*tableEntry (T i) x),Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => scaled_amount _ _ _ x
    rw [sy, ← sw] at hz
    exact hz
lemma nonTree_direct [Fact NoCrossing] :
    ∃ p:Price ℚ S,NonTree p.d := by
  by_contra! h
  exact NoCrossing.impossible Fact.out
    (rate_to_crossing ((buy h).mask live maskReceives))
end OAI.Transcendence.Schanuel.TensorPrice.Square
namespace OAI.Transcendence.Schanuel.TensorPrice
open Tensor Tensor.WireGeometry Tensor.Diagonal
lemma plane [Fact NoCrossing] [Fact PriceGeometry] (K:Type) [Field K] [CharZero K] :
    ∃ q:Price K Plane,q.d = dist := by
  obtain ⟨p,h⟩ := Square.nonTree_direct
  have:Fact (Cube.Geodesic.Geometry ℚ) := ⟨⟨wirelaws (Rat.castHom ℂ),Price.compact,stretch⟩⟩
  obtain ⟨u,e⟩ := Cube.Geodesic.plane p h
  obtain ⟨q,g⟩ := extend_field (Rat.castHom K) u
  exact ⟨q,(extended_d _ u q g).trans e⟩
lemma of_estimates [Fact NoCrossing] [Fact PriceGeometry] :
    Laws where
  splice := splice
  compare := AsymptoticOrder.of_prices
  wirelaws := wirelaws
  stretch := stretch
  plane K := plane K
  compact := Price.compact
  lift := extend_field
  profile := profile
  summation p := p.summation
  wire p a b _ := p.edge a b
  label p := fun g _ => p.label g
  width_mono p := fun _ _ => p.width_mono
  d_width p := p.d_width
  width_star p := p.width_star
  cost p r := p.cost r
  colocate := Price.colocate
  move := Price.move
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Schanuel.Cube
open Tensor
open TensorPrice
open Filter Topology
open scoped Classical BigOperators
variable {K S:Type} [Field K]
structure Outline (H:Price K Plane) where
  B:Type
  [fintype:Fintype B]
  [nonempty:Nonempty B]
  b:B → Plane
  unit : ∃ i j,dist (b i) (b j) = 1
  U:Set (Price K B)
  nhds:U ∈ 𝓝 (H.pull b)
  β:ℝ
  nonneg:0 ≤ β
  C:ℕ
instance inst_Outline_fintype:type_of% @Outline.fintype := @Outline.fintype
instance inst_Outline_nonempty:type_of% @Outline.nonempty := @Outline.nonempty
structure Device (K S B:Type) [Field K] where
  N:ℕ
  J:ℕ
  Npos:0 < N
  Jpos:0 < J
  Tile:Type
  [tiles:Fintype Tile]
  card:Fintype.card Tile = N*J
  X:Type
  [hidden:Fintype X]
  tile:Tile → S → X
  scaffold:Raw K (B ⊕ X)
  live:scaffold.obj ≠ 0
  indicator : ∀ x,scaffold.val x = 0 ∨ scaffold.val x = 1
instance inst_Device_tiles:type_of% @Device.tiles := @Device.tiles
instance inst_Device_hidden:type_of% @Device.hidden := @Device.hidden
def Device.place {B:Type} (d:Device K S B) (i:d.Tile) :
    Obj K S →*₀ Obj K (B ⊕ d.X) :=
  Obj.map (Sum.inr ∘ d.tile i)
structure Good {H:Price K Plane} (w:Outline H) (s:S → Plane) (T:Obj K S)
    (L:Finset (Obj K S)) (d:Device K S w.B) : Prop where
  sparse:(Function.support d.scaffold.val).ncard ≤ 2^(w.C*d.J)
  lower (q:Price K (w.B ⊕ d.X)) : q.pull Sum.inl ∈ w.U →
    d.J*(w.β+H.pull s T - 1) ≤
      q d.scaffold.obj + ∑ i,q (d.place i T)
  upper {B':Type} [Finite B'] (f:w.B → B') (p:Price K B') : p.pull f ∈ w.U →
    ∃ q':Price K (B' ⊕ d.X),q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ d.J*(w.β+1) ∧
      ∃ e:d.Tile → ℝ,(∀ i,0 ≤ e i) ∧ (∑ i,e i) ≤ (d.N:ℝ)*d.J ∧
        ∀ i, ∀ W ∈ L,d.N*q (d.place i W) ≤ H.pull s W+e i
  rough {B':Type} (f:w.B → B') (p:Price K B') :
    ∃ q':Price K (B' ⊕ d.X),q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ (w.C:ℝ)*d.J*p.width f ∧
        ∀ i W,q (d.place i W) = 0
def Square (H:Price K Plane) : Prop :=
  ∀ {S:Type} [Finite S] [Nonempty S] (s:S → Plane)
    (T:Obj K S) (L:Finset (Obj K S)),
    ∃ w:Outline H, ∀ t:ℕ, ∃ d:Device K S w.B,t ≤ d.N ∧ Good w s T L d
def Amplification:Prop :=
  ∀ (K:Type) [Field K] [NumberField K] (σ:K →+* ℂ),
    ∃ H:Price K Plane,H.d = dist ∧ Square H ∧
      ∃ v:Flat.Profile,v.Tight ∧ PeriodRelations.Score.Conic v ∧
        ∀ {X:Type} [Finite X] [Nonempty X] (L:Layout Plane X) (T:X → K),
          v.ρ L (σ ∘ T) = H.ρ (Raw.of L T).obj
end OAI.Transcendence.Schanuel.Cube
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor
variable {K:Type} [Field K]
abbrev LocalIndex (K:Type) [Field K] := Option (K →+* ℂ)
def DyadicBound (a:ℝ) (x:K) : Prop :=
  ∃ (k:ℤ),k ≤ a ∧ ∃ d:ℕ,Odd d ∧ IsIntegral ℤ (x*2^k*d)
namespace DyadicBound
variable {x y:K} {a b:ℝ}
lemma mono (hx:DyadicBound a x) (h:a ≤ b) : DyadicBound b x := by
  obtain ⟨k,hk,d⟩ := hx
  exact ⟨k,hk.trans h,d⟩
lemma zero:DyadicBound a (0:K) :=
  ⟨⌊a⌋,Int.floor_le _,1,odd_one,by simp [isIntegral_zero]⟩
lemma of_int (h:IsIntegral ℤ x) : DyadicBound 0 x :=
  ⟨0,by simp,1,odd_one,by simpa⟩
lemma neg (hx:DyadicBound a x) : DyadicBound a (-x) := by
  obtain ⟨k,hk,d,hd,h⟩ := hx
  exact ⟨k,hk,d,hd,by rw [neg_mul,neg_mul]; exact h.neg⟩
variable [CharZero K]
lemma mul (hx:DyadicBound a x) (hy:DyadicBound b y) :
    DyadicBound (a+b) (x*y) := by
  obtain ⟨k,hk,d,hd,h⟩ := hx
  obtain ⟨l,hl,e,he,h'⟩ := hy
  refine ⟨k+l,by rw [Int.cast_add]; exact add_le_add hk hl,d*e,hd.mul he, ?_⟩
  rw [zpow_add₀ (by norm_num),Nat.cast_mul,mul_mul_mul_comm x y,
    mul_mul_mul_comm (x*_) (y*_)]
  exact h.mul h'
lemma at_floor (hx:DyadicBound a x) :
    ∃ d:ℕ,Odd d ∧ IsIntegral ℤ (x*2 ^ ⌊a⌋ * d) := by
  obtain ⟨k,hk,d,hd,h⟩ := hx
  have := Int.le_floor.mpr hk
  obtain ⟨n,hn⟩ : ∃ n:ℕ, ⌊a⌋ = k+n := ⟨(⌊a⌋-k).toNat,by omega⟩
  refine ⟨d,hd, ?_⟩
  rw [hn,zpow_add₀ (by norm_num),zpow_natCast, ← mul_assoc,mul_right_comm]
  exact h.mul ((show IsIntegral ℤ (2:K) by simpa using isIntegral_natCast (B:=K) 2).pow _)
lemma add (hx:DyadicBound a x) (hy:DyadicBound a y) : DyadicBound a (x+y) := by
  obtain ⟨d,hd,h⟩ := hx.at_floor
  obtain ⟨e,he,h'⟩ := hy.at_floor
  refine ⟨⌊a⌋,Int.floor_le _,d*e,hd.mul he, ?_⟩
  rw [add_mul,add_mul,Nat.cast_mul, ← mul_assoc,mul_comm (d:K) e, ← mul_assoc (y*_)]
  exact (h.mul (isIntegral_natCast _)).add (h'.mul (isIntegral_natCast _))
lemma sum {I:Type*} (s:Finset I) (f:I → K) (h : ∀ i ∈ s,DyadicBound a (f i)) :
    DyadicBound a (∑ i ∈ s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
lemma int_floor (hx:DyadicBound a x) (hi:IsIntegral ℤ x) :
    IsIntegral ℤ (x*2 ^ ⌊a⌋) := by
  obtain ⟨d,hd,h⟩ := hx.at_floor
  let n := (-⌊a⌋).toNat
  have co := (Nat.coprime_two_right.mpr hd).pow_right n
  have h':IsIntegral ℤ (x*2 ^ ⌊a⌋ * (2:K)^n) := by
    rw [mul_assoc, ← zpow_natCast (2:K) n, ← zpow_add₀ (by norm_num)]
    refine hi.mul ?_
    obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌊a⌋ + n by unfold n; omega)
    rw [hm,zpow_natCast]
    simpa using isIntegral_natCast (B:=K) (2^m)
  have e := Nat.gcd_eq_gcd_ab d (2^n)
  rw [co] at e
  have e' := congrArg (Int.cast:ℤ → K) e
  push_cast at e'
  rw [← mul_one (x*_),e',mul_add, ← mul_assoc, ← mul_assoc (x*_) ((2:K)^n)]
  exact (h.mul (isIntegral_intCast _)).add (h'.mul (isIntegral_intCast _))
end DyadicBound
section
variable [NumberField K]
def tax (u:LocalIndex K → ℝ) : ℝ :=
  (∑ σ:K →+* ℂ,(u (some σ)+u none))/(2*Fintype.card (K →+* ℂ))
lemma tax_const (x:ℝ) : tax (K:=K) (fun _ => x) = x := by
  unfold tax
  rw [div_eq_iff (by positivity)]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring
lemma tax_add (u v:LocalIndex K → ℝ) :
    tax (fun t => u t+v t) = tax u+tax v := by
  unfold tax
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma tax_scale (c:ℝ) (u:LocalIndex K → ℝ) :
    tax (fun t => c*u t) = c*tax u := by
  unfold tax
  simp only [← mul_add, ← Finset.mul_sum,mul_div_assoc]
lemma tax_neg_iff (u:LocalIndex K → ℝ) :
    tax u < 0 ↔ ∑ σ,(u (some σ)+u none) < 0 := by
  rw [tax,div_lt_iff₀ (by positivity),zero_mul]
private lemma prod_lb (y:K) (hi:IsIntegral ℤ y) (hy:y ≠ 0) :
    1 ≤ ∏ σ:K →+* ℂ, ‖σ y‖ := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ:K →+* ℂ => ‖σ y‖)
      (fun τ => ‖τ y‖) (fun _ => rfl),
    ← norm_prod, ← Algebra.norm_eq_prod_embeddings]
  let z:NumberField.RingOfIntegers K := ⟨y,hi⟩
  rw [show y = z from rfl, ← Algebra.coe_norm_int,map_intCast,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr
    (show z ≠ 0 from fun h => hy (congrArg Subtype.val h)))
lemma exit_zero (u:LocalIndex K → ℝ) (x:K) (hi:IsIntegral ℤ x)
    (hu:tax u < 0)
    (ha : ∀ σ:K →+* ℂ, ‖σ x‖ ≤ (2:ℝ)^(u (some σ)))
    (hd:DyadicBound (u none) x) : x = 0 := by
  by_contra hx
  refine lt_irrefl (1:ℝ) <| lt_of_le_of_lt
    (prod_lb _ (hd.int_floor hi) (mul_ne_zero hx (zpow_ne_zero _ (by norm_num)))) ?_
  have h:(2:ℝ)^(∑ σ,(u (some σ)+u none)) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((tax_neg_iff _).mp hu)
  rw [Real.rpow_sum_of_pos (by norm_num)] at h
  refine lt_of_le_of_lt (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun σ _ => ?_) h
  rw [map_mul,norm_mul,map_zpow₀,map_ofNat,norm_zpow,Complex.norm_ofNat,
    ← Real.rpow_intCast,Real.rpow_add (by norm_num)]
  exact mul_le_mul (ha σ)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _))
    (by positivity) (by positivity)
end
section
variable {X Y:Type} [Fintype X] [Fintype Y]
lemma two_add (a b:ℝ) : (2:ℝ)^(a+b) = 2^a*2^b := Real.rpow_add (by norm_num) ..
lemma two_mono {a b:ℝ} (h:a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h
def LocalBound (t:LocalIndex K) (v:X → K) (a:ℝ) : Prop :=
  match t with
  | none => ∀ x,DyadicBound a (v x)
  | some σ => ∑ x, ‖σ (v x)‖ ^ 2 ≤ ((2:ℝ)^a)^2
namespace LocalBound
variable {t:LocalIndex K} {σ:K →+* ℂ} {a b:ℝ} {v w:X → K}
lemma neg (h:LocalBound t v a) : LocalBound t (-v) a := by
  cases t with
  | none => exact fun x => (h x).neg
  | some => simpa [LocalBound] using h
lemma mono (h:LocalBound t v a) (e:a ≤ b) : LocalBound t v b := by
  cases t with
  | none => exact fun x => (h x).mono e
  | some =>
    simp only [LocalBound] at h ⊢
    exact h.trans (pow_le_pow_left₀ (by positivity) (two_mono e) _)
lemma comap (h:LocalBound t v a) (e:Y ≃ X) : LocalBound t (v ∘ e) a := by
  cases t with
  | none => exact fun x => h _
  | some =>
    simp only [LocalBound,Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h
lemma entry (h:LocalBound (some σ) v a) (x) :
    ‖σ (v x)‖ ≤ (2:ℝ)^a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖σ (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h)
    (by positivity)
variable [CharZero K]
lemma prod {u:Y → K} (h:LocalBound t v a) (k:LocalBound t u b) :
    LocalBound t (tmul v u) (a+b) := by
  cases t with
  | none => exact fun _ => (h _).mul (k _)
  | some =>
    simp only [LocalBound] at h k ⊢
    simp_rw [Fintype.sum_prod_type,tmul_apply,map_mul,norm_mul,mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [two_add,mul_pow]
    exact mul_le_mul h k (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
lemma add (h:LocalBound t v a) (k:LocalBound t w a) :
    LocalBound t (v+w) (a+1) := by
  cases t with
  | none => exact fun x => ((h x).add (k x)).mono (by linarith)
  | some σ =>
    simp only [LocalBound,Pi.add_apply,map_add] at h k ⊢
    have p (z u:ℂ) : ‖z+u‖ ^ 2 ≤ 2*(‖z‖ ^ 2 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _).trans
        (by nlinarith only [sq_nonneg (‖z‖ - ‖u‖)])
    refine (Finset.sum_le_sum fun _ _ => p ..).trans ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,two_add,Real.rpow_one]
    linarith only [h,k]
end LocalBound
def IntegralEntries (v:X → K) := ∀ x,IsIntegral ℤ (v x)
end
section
variable {X Y:Type}
lemma IntegralEntries.prod {v:X → K} {u:Y → K} (h:IntegralEntries v) (k:IntegralEntries u) :
    IntegralEntries (tmul v u) := fun _ => (h _).mul (k _)
end
section
variable {X Y:Type} [Fintype X] [Fintype Y]
lemma solid_dot {v w:X → K} (h:IntegralEntries v) (k:IntegralEntries w) :
    IsIntegral ℤ (∑ x,v x*w x) :=
  IsIntegral.sum _ (fun x _ => (h x).mul (k x))
open NumberField in
lemma clear [NumberField K] (v:X → K) :
    ∃ z:K,z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) v
  refine ⟨algebraMap (RingOfIntegers K) K b.val, ?_,fun x => ?_⟩
  · intro hb
    exact (nonZeroDivisors.ne_zero b.property) (Subtype.ext hb)
  · rw [Pi.smul_apply,smul_eq_mul, ← Algebra.smul_def]
    obtain ⟨y,hy⟩ := h x
    rw [← hy]
    exact y.property
end
section
variable {X Y:Type} [Fintype Y]
lemma IntegralEntries.pow {v:X → K} (h:IntegralEntries v) (n) :
    IntegralEntries (tpow v n) := fun _ => IsIntegral.prod _ (fun _ _ => h _)
end
section
variable {X Y:Type} [Fintype X] [Fintype Y]
lemma IntegralEntries.fits [NumberField K] {v:X → K} (h:IntegralEntries v) :
    ∃ a:ℝ, ∀ t,LocalBound t v a := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun σ:K →+* ℂ => ∑ x, ‖σ (v x)‖ ^ 2)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt c (by norm_num:(1:ℝ)<2)
  refine ⟨n, ?_⟩
  rintro (_|σ)
  · exact fun x => (DyadicBound.of_int (h x)).mono (by positivity)
  · simp only [LocalBound,Real.rpow_natCast]
    refine (hc (Set.mem_range_self σ)).trans (hn.le.trans ?_)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
lemma LocalBound.unit [Unique X] (t:LocalIndex K) : LocalBound t (fun _:X => 1) 0 := by
  cases t with
  | none => exact fun _ => DyadicBound.of_int isIntegral_one
  | some => simp [LocalBound]
lemma LocalBound.pow [CharZero K] {t:LocalIndex K} {v:X → K} {a}
    (h:LocalBound t v a) (n:ℕ) :
    LocalBound t (tpow v n) (n*a) := by
  induction n with
  | zero =>
    rw [show tpow v 0 = (fun _ => 1) by funext; simp,Nat.cast_zero,zero_mul]
    exact unit t
  | succ n ih =>
    let e := (Fin.consEquiv (fun _:Fin (n+1) => X)).symm
    have eq:tpow v (n+1) = tmul v (tpow v n) ∘ e := by
      funext x
      exact Fin.prod_univ_succ _
    rw [eq,Nat.cast_succ,add_mul,one_mul,add_comm _ a]
    exact (h.prod ih).comap e
end
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y:Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
abbrev WeightTest (K S:Type) [Field K] := Obj K S → ℤ → Prop
def LocalExpansion (L:Layout S X) (v:X → K) (a b:ℝ) (W:WeightTest K S) : Prop :=
  IntegralEntries v ∧ ∃ u:LocalIndex K → ℝ,tax u ≤ a ∧
  ∀ t, ∃ (I:Type) (_:Fintype I),
    Fintype.card I ≤ (2:ℝ)^b ∧
    ∃ (w:I → X → K) (j:I → ℤ),
      (∀ x,v x = ∑ i,w i x) ∧
      ∀ i,LocalBound t (w i) (u t+j i) ∧
        ((Raw.of L (w i)).obj ≠ 0 → W (Raw.of L (w i)).obj (j i))
def SpanBound (L:Layout S X) (v:X → K) (a b:ℝ) (W:WeightTest K S) : Prop :=
  ∃ (I:Type) (_:Fintype I),
    Fintype.card I ≤ (2:ℝ)^b ∧
    ∃ (c:I → K) (y:I → X → K),
      (∀ x,v x = ∑ i,c i*y i x) ∧
      ∀ i,LocalExpansion L (y i) (a+bits X) b W
def HasSpanBound (r:Obj K S) (a b:ℝ) (W:WeightTest K S) : Prop :=
  ∀ ⦃X⦄ [Fintype X] (L:Layout S X) (v:X → K),
    (Raw.of L v).obj = r → SpanBound L v a b W
variable {L:Layout S X} {M:Layout S Y} {v:X → K} {z:Y → K}
variable {a b a' b':ℝ} {W W' W'':WeightTest K S}
namespace LocalExpansion
lemma mono (h:LocalExpansion L v a b W) (ea:a ≤ a') (eb:b ≤ b')
    (ew : ∀ r j,W r j → W' r j) : LocalExpansion L v a' b' W' := by
  obtain ⟨hv,u,hu,h⟩ := h
  refine ⟨hv,u,hu.trans ea,fun t => ?_⟩
  obtain ⟨I,tI,hi,w,j,e,g⟩ := h t
  exact ⟨I,tI,hi.trans (two_mono eb),w,j,e,
    fun i => ⟨(g i).1,fun h => ew _ _ ((g i).2 h)⟩⟩
lemma trivial (hv:IntegralEntries v) (h : ∀ t,LocalBound t v a)
    (hw:W (Raw.of L v).obj 0) : LocalExpansion L v a 0 W := by
  refine ⟨hv,(fun _ => a),(tax_const a).le,fun t => ?_⟩
  exact ⟨Unit,inferInstance,by simp,(fun _ => v),(fun _ => 0),
    by simp,fun _ => ⟨by simpa using h t,fun _ => hw⟩⟩
lemma prod (hv:LocalExpansion L v a b W) (hz:LocalExpansion M z a' b' W')
    (hw : ∀ r j s i,W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    LocalExpansion (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  obtain ⟨hv,u,hu,h⟩ := hv
  obtain ⟨hz,u',hu',h'⟩ := hz
  refine ⟨hv.prod hz,_,(tax_add u u').le.trans (add_le_add hu hu'),fun t => ?_⟩
  obtain ⟨I,tI,hi,w,i,e,g⟩ := h t
  obtain ⟨J,tJ,hj,w',j,e',g'⟩ := h' t
  refine ⟨I × J,inferInstance, ?_,
    (fun p => tmul (w p.1) (w' p.2)),(fun p => i p.1+j p.2),fun x => ?_,
    fun p => ⟨?_, ?_⟩⟩
  · rw [Fintype.card_prod,Nat.cast_mul,two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply,e,e',Finset.sum_mul,Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · dsimp only
    rw [Int.cast_add,add_add_add_comm]
    exact (g _).1.prod (g' _).1
  · let x := (Raw.of L (w p.1)).obj
    let y := (Raw.of M (w' p.2)).obj
    intro hn
    change x*y ≠ 0 at hn
    exact hw x _ y _ ((g _).2 (left_ne_zero_of_mul hn)) ((g' _).2 (right_ne_zero_of_mul hn)) hn
lemma comap (h:LocalExpansion L v a b W) (e:Y ≃ X) (he:M.Local L e) :
    LocalExpansion M (v ∘ e) a b W := by
  obtain ⟨hv,u,hu,h⟩ := h
  refine ⟨fun y => hv _,u,hu,fun t => ?_⟩
  obtain ⟨I,tI,hi,w,i,f,g⟩ := h t
  refine ⟨I,tI,hi,(fun k => w k ∘ e),i,fun y => f _,fun k => ⟨(g k).1.comap e, ?_⟩⟩
  have eq:(Raw.of M (w k ∘ e)).obj = (Raw.of L (w k)).obj :=
    Raw.obj_eq.mpr (.inl ⟨e,he,fun _ => rfl⟩)
  simpa only [eq] using (g k).2
end LocalExpansion
namespace SpanBound
lemma zero:SpanBound L (0:X → K) a b W :=
  ⟨Empty,inferInstance,by simp; positivity,Empty.elim,Empty.elim,
    by simp,fun i => i.elim⟩
lemma mono (h:SpanBound L v a b W) (ea:a ≤ a') (eb:b ≤ b')
    (ew : ∀ r j,W r j → W' r j) : SpanBound L v a' b' W' := by
  obtain ⟨I,tI,hi,c,y,e,g⟩ := h
  exact ⟨I,tI,hi.trans (two_mono eb),c,y,e,
    fun i => (g i).mono (by gcongr) eb ew⟩
lemma prod [Nonempty X] [Nonempty Y]
    (hv:SpanBound L v a b W) (hz:SpanBound M z a' b' W')
    (hw : ∀ r j s i,W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    SpanBound (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  obtain ⟨I,tI,hi,c,w,e,g⟩ := hv
  obtain ⟨J,tJ,hj,c',w',e',g'⟩ := hz
  refine ⟨I × J,inferInstance, ?_,(fun p => c p.1*c' p.2),
    (fun p => tmul (w p.1) (w' p.2)),fun x => ?_,fun p => ?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply,e,e',Finset.sum_mul,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · rw [bits_prod,add_add_add_comm]
    exact (g _).prod (g' _) hw
lemma comap (h:SpanBound L v a b W) (e:Y ≃ X) (he:M.Local L e) :
    SpanBound M (v ∘ e) a b W := by
  obtain ⟨I,tI,hi,c,y,f,g⟩ := h
  refine ⟨I,tI,hi,c,(fun i => y i ∘ e),fun _ => f _,fun i => ?_⟩
  rw [bits_congr e]
  exact (g i).comap e he
lemma liquid (h:SpanBound L v a b W) :
    HasSpanBound (Raw.of L v).obj a b W := by
  intro Y _ M z eq
  rcases Raw.obj_eq.mp eq with ⟨e,he,hz⟩|⟨hz,_⟩
  · rw [show z = v ∘ e from funext hz]
    exact h.comap e he
  · rw [show z = 0 from hz]
    exact zero
end SpanBound
namespace HasSpanBound
variable {x y:Obj K S}
lemma mono (h:HasSpanBound x a b W) (ea:a ≤ a') (eb:b ≤ b')
    (ew : ∀ r j,W r j → W' r j) : HasSpanBound x a' b' W' :=
  fun ⦃_⦄ _ L v e => (h L v e).mono ea eb ew
lemma zero:HasSpanBound (0:Obj K S) a b W := by
  intro X _ L v e
  rw [show v = 0 from Raw.obj_zero.mp e]
  exact SpanBound.zero
lemma one (hw:W 1 0) : HasSpanBound (1:Obj K S) 0 0 W := by
  apply SpanBound.liquid (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
  refine ⟨Unit,inferInstance,by simp,(fun _ => 1),(fun _ => (Raw.one K S).val),
    by simp,fun _ => ?_⟩
  rw [bits_subsingleton,add_zero]
  exact LocalExpansion.trivial (fun _ => isIntegral_one) (fun _ => LocalBound.unit _) hw
lemma mul (hx:HasSpanBound x a b W) (hy:HasSpanBound y a' b' W')
    (hw : ∀ r j s i,W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    HasSpanBound (x*y) (a+a') (b+b') W'' := by
  by_cases e:x*y = 0
  · rw [e]; exact zero
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have:Nonempty r.X := ⟨(Raw.exists_ne (left_ne_zero_of_mul e)).choose⟩
  have:Nonempty s.X := ⟨(Raw.exists_ne (right_ne_zero_of_mul e)).choose⟩
  exact ((hx r.lay r.val rfl).prod (hy s.lay s.val rfl) hw).liquid
end HasSpanBound
section LocalFinite
open Filter
variable {I:Type*} {V:I → WeightTest K S} {l:Filter I}
lemma LocalExpansion.finite_mono (h:LocalExpansion L v a b W)
    (ew : ∀ r j,r ≠ 0 → W r j → ∀ᶠ i in l,V i r j) :
    ∀ᶠ i in l,LocalExpansion L v a b (V i) := by
  obtain ⟨hv,u,hu,h⟩ := h
  choose J tJ hi w j e g using h
  have eg : ∀ᶠ i in l, ∀ t k,
      (Raw.of L (w t k)).obj ≠ 0 → V i (Raw.of L (w t k)).obj (j t k) := by
    simp only [eventually_all]
    exact fun t k hx => ew _ _ hx ((g t k).2 hx)
  filter_upwards [eg] with i gi
  exact ⟨hv,u,hu,fun t => ⟨J t,tJ t,hi t,w t,j t,e t,
    fun k => ⟨(g t k).1,gi t k⟩⟩⟩
lemma HasSpanBound.finite_mono {x:Obj K S} (h:HasSpanBound x a b W)
    (ew : ∀ r j,r ≠ 0 → W r j → ∀ᶠ i in l,V i r j) :
    ∀ᶠ i in l,HasSpanBound x a b (V i) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨J,tJ,hi,c,y,e,g⟩ := h r.lay r.val rfl
  filter_upwards [eventually_all.mpr fun j => (g j).finite_mono ew] with i gi
  exact SpanBound.liquid (L:=r.lay) (v:=r.val) ⟨J,tJ,hi,c,y,e,gi⟩
end LocalFinite
section DiskExit
variable {c:ℝ} {A:Set (Obj K S)}
lemma LocalExpansion.exit (h:LocalExpansion L v a b W) (hb:0 ≤ b) (hc:0 ≤ c)
    (hneg:a+(b+c+bits X) < 0)
    (hw : ∀ r j,W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (bits (LocalIndex K)+b) L v := by
  obtain ⟨hv,u,hu,h⟩ := h
  choose I tI hi w j e g using h
  let U (t) := Finset.univ.filter fun i =>
    0 ≤ j t i ∧ (Raw.of L (w t i)).obj ≠ 0
  let R (t) := (U t).image (w t)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add,rpow_bits]
    calc
      _ ≤ ∑ t,((R t).card:ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t:LocalIndex K,(2:ℝ)^b := by
        refine Finset.sum_le_sum fun t _ => le_trans ?_ (hi t)
        exact_mod_cast (Finset.card_image_le.trans (U t).card_le_univ)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · intro y hy
    obtain ⟨t,_,hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,hj,hne⟩ := Finset.mem_filter.mp hi
    exact hw _ _ ((g t i).2 hne) hne hj
  · intro f hf hz
    have hf':IntegralEntries f := fun x => (hf x inferInstance).1
    have eq (t) : ∑ x,f x*v x = ∑ i, ∑ x,f x*w t i x := by
      simp_rw [e t,Finset.mul_sum]
      exact Finset.sum_comm
    have hterm (t i) :
        (∑ x,f x*w t i x = 0) ∨ LocalBound t (w t i) (u t) := by
      rcases lt_or_ge (j t i) 0 with h|h
      · right
        exact (g t i).1.mono (add_le_of_nonpos_right (by exact_mod_cast h.le))
      left
      by_cases hne:(Raw.of L (w t i)).obj = 0
      · rw [show w t i = 0 from Raw.obj_zero.mp hne]
        simp
      exact hz _ (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,h,hne⟩)⟩)
    apply exit_zero (fun t => u t+(b+c+bits X)) _ (solid_dot hf' hv)
    · rw [tax_add,tax_const]
      linarith only [hu,hneg]
    · intro σ
      let t := some σ
      rw [eq t,map_sum]
      calc
        _ ≤ ∑ _i:I t,(2:ℝ)^(bits X)*(2^c*2^(u t)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rcases hterm t i with h|h
          · rw [h,map_zero,norm_zero]
            positivity
          rw [map_sum]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_rpow_bits X)
            (by positivity:0 ≤ (2:ℝ)^c*2^(u t)))
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [map_mul,norm_mul]
          exact mul_le_mul ((hf x inferInstance).2 σ) (h.entry x) (by positivity)
            (by positivity)
        _ ≤ (2:ℝ)^b*(2^(bits X)*(2^c*2^(u t))) := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hi _) (by positivity)
        _ = _ := by rw [two_add,two_add,two_add]; dsimp [t]; ring
    · rw [eq none]
      apply DyadicBound.sum
      intro i _
      rcases hterm none i with h|h
      · rw [h]; exact DyadicBound.zero
      refine DyadicBound.sum _ _ fun x _ =>
        ((DyadicBound.of_int (hf' x)).mul (h x)).mono ?_
      linarith only [hb,hc,bits_nonneg X]
lemma SpanBound.exit (h:SpanBound L v a b W) (hb:0 ≤ b) (hc:0 ≤ c)
    (hneg:a+b+c+2*bits X < 0)
    (hw : ∀ r j,W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (b+(bits (LocalIndex K)+b)) L v := by
  obtain ⟨I,tI,hi,d,y,e,g⟩ := h
  choose R small inA test using
    (fun i => (g i).exit hb hc (by linarith only [hneg]) hw)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add]
    calc
      _ ≤ ∑ i,((R i).card:ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i:I,(2:ℝ)^(bits (LocalIndex K)+b) := Finset.sum_le_sum fun i _ => small i
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hi (by positivity)
  · intro z hz
    obtain ⟨i,_,hz⟩ := Finset.mem_biUnion.mp hz
    exact inA i z hz
  · intro f hf hz
    simp_rw [e,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm _ (d i), ← Finset.mul_sum]
    rw [test i f hf _,mul_zero]
    exact fun z h => hz z (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
end DiskExit
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
section
variable {K S X Y:Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
def charge (d n:ℕ) : ℝ :=
  d*bits (Fin (n+1))
lemma charge_nonneg (d n) : 0 ≤ charge d n :=
  mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)
lemma charge_add (d e n) :
    charge (d+e) n = charge d n+charge e n := by
  rw [charge,charge,charge,Nat.cast_add,add_mul]
lemma two_charge (d n) :
    (2:ℝ)^charge d n = ↑(n+1:ℕ)^d := by
  rw [charge,mul_comm,Real.rpow_mul_natCast (by norm_num),rpow_bits,Fintype.card_fin]
open Filter in
lemma eventually_charge_le (d) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ n in atTop,charge d n ≤ ε*n := by
  filter_upwards [eventually_poly_le d hε] with n hn
  exact (Real.rpow_le_rpow_left_iff (by norm_num:(1:ℝ)<2)).mp ((two_charge d n).le.trans hn)
private def act (d:X × Y → ℤ) (v:X → K) (y:Y) : K :=
  ∑ x,v x*d (x,y)
end
section
variable {K S X Y:Type} [Field K] [Fintype X]
variable {σ:K →+* ℂ}
private lemma entry_act (d:X × Y → ℤ) (v:X → K) (z:ℂ) (y) :
    z*σ (act d v y) = ∑ x,(z*σ (v x))*d (x,y) := by
  simp [act,map_sum,map_intCast,mul_assoc,Finset.mul_sum]
end
section
variable {K S X Y:Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
variable {σ:K →+* ℂ}
private lemma fits_act_none (d:X × Y → ℤ) {v:X → K} {a}
    (h:LocalBound none v a) : LocalBound none (act d v) a := by
  intro y
  refine DyadicBound.sum _ _ fun x _ => ?_
  simpa only [add_zero] using (h x).mul (DyadicBound.of_int (isIntegral_intCast (B:=K) (d (x,y))))
end
section
variable {K S X Y:Type} [Field K] [Fintype X] [Fintype Y]
variable {σ:K →+* ℂ}
private lemma fits_scaled {v:X → K} (a g:ℝ) :
    LocalBound (some σ) v (g+a) ↔
      ∑ x, ‖↑((2:ℝ)^(-a))*σ (v x)‖ ^ 2 ≤ ((2:ℝ)^g)^2 := by
  simp only [LocalBound,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    ← Finset.mul_sum]
  rw [Real.rpow_neg (by norm_num),inv_pow,inv_mul_le_iff₀ (by positivity),two_add,
    mul_pow,mul_comm (((2:ℝ)^g)^2)]
end
section
variable {K S X Y:Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
variable {σ:K →+* ℂ}
variable {L:Layout S X} {M:Layout S Y} {v:X → K} {z:Y → K}
variable {W:WeightTest K S}
private lemma liquid_of_tintable {a b c:ℝ}
    (h:LocalExpansion L v a b W)
    (stable : ∀ r s j,Obj.Res r s → W r j → s ≠ 0 → W s j)
    (hb:0 ≤ b) (hc:0 ≤ c)
    (tintable :
      ∀ (E:Type) [Fintype E] (f:E → X → ℂ),
        ∃ (B:Type) (_:Fintype B),Fintype.card B ≤ (2:ℝ)^c ∧
        ∃ (p:B → K) (d:B → X × Y → ℤ),
        (∀ y,z y = ∑ i,p i*act (d i) v y) ∧
        ∀ i,(L.prod M).Pure (d i) ∧
          ∑ e, ∑ y, ‖∑ x,f e x*d i (x,y)‖ ^ 2 ≤
            Fintype.card Y * ∑ e, ∑ x, ‖f e x‖ ^ 2) :
    HasSpanBound (Raw.of M z).obj (a+(bits (K →+* ℂ)+b)) (b+c) W := by
  obtain ⟨hv,u,hu,h⟩ := h
  choose I tI hi w j eq g using h
  let E := Σ σ:K →+* ℂ,I (some σ)
  let wt (e:E) : ℝ := u (some e.1)+j (some e.1) e.2
  let f (e:E) (x:X) : ℂ :=
    ↑((2:ℝ)^(-wt e))*e.1 (w (some e.1) e.2 x)
  obtain ⟨B,tB,hB,p,d,ez,h⟩ := tintable E f
  let r := bits (K →+* ℂ)+b
  let extra := bits Y+r
  have he:0 ≤ extra := add_nonneg (bits_nonneg _) (add_nonneg (bits_nonneg _) hb)
  have cost : ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ (2:ℝ)^r := by
    have little (e:E) : ∑ x, ‖f e x‖ ^ 2 ≤ 1 := by
      have a := (fits_scaled (σ:=e.1) (wt e) 0 (v:=w (some e.1) e.2))
      rw [zero_add,Real.rpow_zero,one_pow] at a
      exact a.mp (g _ _).1
    refine (Finset.sum_le_sum fun e _ => little e).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    unfold E r
    rw [Fintype.card_sigma,Nat.cast_sum,two_add,rpow_bits,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ _ => hi _
  have cost' : ↑(Fintype.card Y) * ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ ((2:ℝ)^extra)^2 := by
    calc
      _ ≤ (2:ℝ)^extra := by
        unfold extra
        rw [two_add]
        exact mul_le_mul_of_nonneg (card_le_rpow_bits Y) cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) he)
  apply SpanBound.liquid
  refine ⟨B,tB,hB.trans (two_mono (le_add_of_nonneg_left hb)),p,
    (fun i => act (d i) v),ez,fun i => ?_⟩
  refine ⟨fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra+u t), ?_,fun t => ?_⟩
  · rw [tax_add,tax_const]
    unfold extra r
    linarith only [hu]
  refine ⟨I t,tI t,(hi t).trans (two_mono (le_add_of_nonneg_right hc)),
    (fun k => act (d i) (w t k)),j t,fun y => ?_,fun k => ⟨?_,fun hn => ?_⟩⟩
  · unfold act
    simp_rw [eq t,Finset.sum_mul]
    exact Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | none => exact (fits_act_none _ (g _ k).1).mono (le_add_of_nonneg_left he)
    | some σ =>
      rw [fits_scaled]
      simp_rw [entry_act]
      refine le_trans ?_ ((h i).2.trans cost')
      have e (x) : ↑((2:ℝ)^(-(u (some σ)+ j (some σ) k))) *
          σ (w (some σ) k x) = f ⟨σ,k⟩ x := rfl
      simp_rw [e]
      exact Finset.single_le_sum (f:=fun e =>
        ∑ y, ‖∑ x,f e x*d i (x,y)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨σ,k⟩:E))
  · have rel:Obj.Res (Raw.of L (w t k)).obj
        (Raw.of M (act (d i) (w t k))).obj :=
      Obj.res_obj.mpr ((Layout.res_iff L M _ _).mpr
        ⟨_,(h i).1.hom (Int.castRingHom K),fun _ => rfl⟩)
    exact stable _ _ _ rel ((g t k).2 (rel.ne hn)) hn
private lemma liquid_power [Fintype S] [Nonempty X]
    (res:L.Res v M z) :
    ∃ d, ∀ (n:ℕ) (a b:ℝ) (W:WeightTest K S),
      0 ≤ b →
      (∀ r s j,Obj.Res r s → W r j → s ≠ 0 → W s j) →
      LocalExpansion (L.pow n) (tpow v n) a b W →
      HasSpanBound ((Raw.of M z).obj^n)
        (a+(bits (K →+* ℂ)+b)) (b+charge d n) W := by
  obtain ⟨m,hm,hz⟩ := (Layout.res_iff _ _ _ _).mp res
  refine ⟨Fintype.card (X × Y)+Fintype.card X*Fintype.card S,
    fun n a b W hb stable h => ?_⟩
  rw [←Raw.power_obj]
  refine liquid_of_tintable (M:=M.pow n) (z:=tpow z n) h stable hb (charge_nonneg ..) ?_
  intro E tE f
  obtain ⟨B,tB,hB,p,d,e,pure⟩ := benign_power hm n f
  refine ⟨B,tB,by rw [two_charge]; exact_mod_cast hB,p,d,fun y => ?_,pure⟩
  rw [tpow_apply]
  simp_rw [hz,Fintype.prod_sum,Finset.prod_mul_distrib,e,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold act
  simp_rw [Finset.mul_sum,tpow_apply]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm ..
universe u
structure WeightedPrices (K S:Type) [Field K] (I:Type u) where
  price:I → Price K S
  slope:I → ℝ
  nonneg : ∀ i,0 ≤ slope i
variable {I:Type u}
def WeightedPrices.within (P:WeightedPrices K S I) (b:I → ℝ) : WeightTest K S :=
  fun x j => ∀ i,P.price i x+P.slope i*j ≤ b i
def PowerBound (P:WeightedPrices K S I) (x:Obj K S) (a:ℝ) (b:I → ℝ) : Prop :=
  x ≠ 0 →
  ∃ (X:Type) (_:Fintype X) (L:Layout S X) (v:X → K),
    Obj.Res (Raw.of L v).obj x ∧
    ∃ d, ∀ n:ℕ,LocalExpansion (L.pow n) (tpow v n) (n*a) (charge d n)
      (P.within (fun i => n*b i))
namespace PowerBound
variable {P:WeightedPrices K S I} {x y:Obj K S} {a a':ℝ} {b b':I → ℝ}
lemma mono (h:PowerBound P x a b) (ha:a ≤ a') (hb : ∀ i,b i ≤ b' i) :
    PowerBound P x a' b' := by
  intro hx
  obtain ⟨X,tX,L,v,rel,d,g⟩ := h hx
  exact ⟨X,tX,L,v,rel,d,fun n => (g n).mono
    (by gcongr) le_rfl (fun _ _ h i => (h i).trans
      (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)))⟩
lemma res (h:PowerBound P x a b) (rel:x.Res y) :
    PowerBound P y a b := by
  intro hy
  obtain ⟨X,tX,L,v,r,g⟩ := h (rel.ne hy)
  exact ⟨X,tX,L,v,r.trans rel,g⟩
private lemma via_obj {α β}
    (eq:(Raw.of L v).obj = (Raw.of M z).obj)
    (ne:(Raw.of L v).obj ≠ 0)
    (h:LocalExpansion M z α β W) : LocalExpansion L v α β W := by
  obtain ⟨e,he,eq⟩ := Raw.iso_of eq ne
  rw [show v = z ∘ e from funext eq]
  exact h.comap e he
lemma mul (hx:PowerBound P x a b) (hy:PowerBound P y a' b') :
    PowerBound P (x*y) (a+a') (fun i => b i+b' i) := by
  intro hn
  obtain ⟨X,tX,L,v,r,c,g⟩ := hx (left_ne_zero_of_mul hn)
  obtain ⟨Y,tY,M,z,s,d,h⟩ := hy (right_ne_zero_of_mul hn)
  refine ⟨X × Y,inferInstance,L.prod M,tmul v z,r.mul s,c+d,fun n => ?_⟩
  rw [charge_add,mul_add]
  refine via_obj ?_ ?_ ((g n).prod (h n) ?_)
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj =
      ((Raw.of L v).power n).obj*((Raw.of M z).power n).obj
    rw [Raw.power_obj,Raw.power_obj,Raw.power_obj,Raw.prod_obj,mul_pow]
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj ≠ 0
    rw [Raw.power_obj,Raw.prod_obj]
    exact pow_ne_zero _ ((r.mul s).ne hn)
  · intro x j y k hx hy _ i
    rw [Int.cast_add]
    linarith only [hx i,hy i,(P.price i).mul_le x y]
lemma of_fits (hv:IntegralEntries v) (g : ∀ t,LocalBound t v a) :
    PowerBound P (Raw.of L v).obj a (fun i => P.price i (Raw.of L v).obj) := by
  intro _
  refine ⟨X,inferInstance,L,v, .refl _,0,fun n => ?_⟩
  rw [charge,Nat.cast_zero,zero_mul]
  refine LocalExpansion.trivial (hv.pow _) (fun t => (g t).pow _) ?_
  intro i
  rw [Int.cast_zero,mul_zero,add_zero]
  change P.price i ((Raw.of L v).power n).obj ≤ _
  rw [Raw.power_obj,(P.price i).pow]
lemma one:PowerBound P (1:Obj K S) 0 (fun _ => 0) := by
  refine (of_fits (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
    (fun _ => isIntegral_one) (fun _ => LocalBound.unit _)).mono le_rfl fun i => ?_
  exact (P.price i).one.le
lemma prod {J:Type*} (t:Finset J) (x:J → Obj K S) (a:J → ℝ) (b:J → I → ℝ)
    (h : ∀ j ∈ t,PowerBound P (x j) (a j) (b j)) :
    PowerBound P (∏ j ∈ t,x j) (∑ j ∈ t,a j) (fun i => ∑ j ∈ t,b j i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (one (P:=P))
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul
      (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))
lemma crude (x:Obj K S) :
    ∃ a, ∀ {T:Type} {J:Type u} (P:WeightedPrices K T J) (f:S → T),
      PowerBound P (Obj.map f x) a (fun i => P.price i (Obj.map f x)) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z,hz,h⟩ := clear r.val
  obtain ⟨a,ha⟩ := h.fits
  refine ⟨a,fun {T J} P f => ?_⟩
  let L := r.lay.map f
  let x := (Raw.of L r.val).obj
  let y := (Raw.of L (z • r.val)).obj
  have rel:x.Res y := by
    apply Obj.res_obj.mpr
    rw [show z • r.val = (fun i => r.val i*z) from funext fun _ => mul_comm ..]
    exact Layout.res_mul _ (L.pure_const _)
  have inv:y.Res x := by
    apply Obj.res_obj.mpr
    change L.Res (z • r.val) L r.val
    have eq:(fun i => (z • r.val) i*z⁻¹) = r.val := funext fun i => by
      rw [Pi.smul_apply,smul_eq_mul,mul_right_comm,mul_inv_cancel₀ hz,one_mul]
    simpa only [eq] using Layout.res_mul (z • r.val) (L.pure_const z⁻¹)
  exact (((of_fits (L:=L) h ha).res inv).mono le_rfl fun i => (P.price i).res rel)
private lemma liquidity_core [Fintype S] (h:PowerBound P x a b) (hx:x ≠ 0) :
    ∃ d, ∀ n:ℕ,
      let e := bits (K →+* ℂ)+charge d n
      HasSpanBound (x^n) (n*a+e) e (P.within (fun i => n*b i)) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨X,tX,L,v,rel,c,g⟩ := h hx
  have:Nonempty X := ⟨(Raw.exists_ne (rel.ne hx)).choose⟩
  obtain ⟨d,p⟩ := liquid_power (Obj.res_obj.mp rel)
  refine ⟨c+d,fun n => ?_⟩
  dsimp only
  rw [charge_add]
  have transfer : ∀ r s j,Obj.Res r s → P.within (fun i => n*b i) r j →
      s ≠ 0 → P.within (fun i => n*b i) s j :=
    fun _ _ _ rs hr _ i => (add_le_add_left ((P.price i).res rs) _).trans (hr i)
  refine (p n _ _ _ (charge_nonneg ..) transfer (g n)).mono
    ?_ (le_add_of_nonneg_left (bits_nonneg _)) (fun _ _ => id)
  linarith only [charge_nonneg d n]
lemma liquid [Finite S] (h:PowerBound P x a b) :
    ∃ e,HasSpanBound x (a+e) e (P.within b) := by
  by_cases hx:x = 0
  · rw [hx]
    exact ⟨0,HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d,g⟩ := h.liquidity_core hx
  exact ⟨bits (K →+* ℂ)+charge d 1,by simpa using g 1⟩
open Filter in
lemma liquid_pow [Finite S] (h:PowerBound P x a b) {ε:ℝ} (he:0 < ε) :
    ∃ n:ℕ,0 < n ∧
      HasSpanBound (x^n) (n*a+ε*n) (ε*n) (P.within (fun i => n*b i)) := by
  by_cases hx:x = 0
  · exact ⟨1,by decide,by rw [hx,pow_one]; exact HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d,g⟩ := h.liquidity_core hx
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (bits (K →+* ℂ)/(ε/2)))
  obtain ⟨n,np,hn,cn⟩ := ((eventually_gt_atTop 0).and
    (big.and (eventually_charge_le d (half_pos he)))).exists
  have le:bits (K →+* ℂ)+charge d n ≤ ε*n := by
    linarith only [(div_le_iff₀ (half_pos he)).mp hn,cn]
  exact ⟨n,np,(g n).mono (by gcongr) le (fun _ _ => id)⟩
end PowerBound
end
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S X Y:Type} [Field K] [Fintype X] [Fintype Y]
variable {t:LocalIndex K}
lemma LocalBound.sum [CharZero K] {v:Y → X → K} {a:ℝ}
    (h : ∀ y,LocalBound t (v y) a) :
    LocalBound t (∑ y,v y) (a+bits Y) := by
  cases t with
  | none =>
    intro x
    rw [Finset.sum_apply]
    exact (DyadicBound.sum _ _ (fun y _ => h y x)).mono
      (le_add_of_nonneg_right (bits_nonneg _))
  | some σ =>
    have entry (x:X) :
        ‖σ ((∑ y,v y) x)‖ ^ 2 ≤ 2^bits Y * ∑ y, ‖σ (v y x)‖ ^ 2 := by
      rw [Finset.sum_apply,map_sum]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
        (fun y => ‖σ (v y x)‖)
      simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        mul_one] at cs
      exact cs.trans (mul_le_mul_of_nonneg_right (card_le_rpow_bits Y) (by positivity))
    refine (Finset.sum_le_sum (fun x _ => entry x)).trans ?_
    rw [← Finset.mul_sum,Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun y _ => (show ∑ x, ‖σ (v y x)‖ ^ 2 ≤ _ from h y)))
      (by positivity)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_comm,two_add,
      mul_pow,pow_two ((2:ℝ)^bits Y),mul_assoc]
    gcongr
    exact card_le_rpow_bits _
lemma DyadicBound.prod [CharZero K] {I:Type*} (s:Finset I)
    (a:I → ℝ) (v:I → K) (h : ∀ i,DyadicBound (a i) (v i)) :
    DyadicBound (∑ i ∈ s,a i) (∏ i ∈ s,v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact .of_int isIntegral_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih
lemma LocalBound.pi [CharZero K] [DecidableEq Y] {v:Y → X → K} {a:Y → ℝ}
    (h : ∀ y,LocalBound t (v y) (a y)) :
    LocalBound t (tpi v) (∑ y,a y) := by
  cases t with
  | none => exact fun x => .prod _ _ _ (fun y => h y _)
  | some σ =>
    simp only [LocalBound,tpi_apply,map_prod,norm_prod,
      Real.rpow_sum_of_pos (by norm_num:(0:ℝ)<2), ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun y x => ‖σ (v y x)‖ ^ 2)]
    exact Finset.prod_le_prod (fun _ _ => by positivity) (fun y _ => h y)
def AtMost (p:Price K S) (x:Obj K S) (b:ℝ) : Prop :=
  x ≠ 0 → p x ≤ b
variable {p:Price K S} {x:Obj K S} {b b':ℝ}
  {I:Type} [Finite I] {L:Layout S X} {g:I → S}
lemma AtMost.mono (h:AtMost p x b) (le:b ≤ b') : AtMost p x b' :=
  fun hx => (h hx).trans le
lemma AtMost.prod {x:Y → Obj K S} {b:Y → ℝ} (h : ∀ i,AtMost p (x i) (b i)) :
    AtMost p (∏ i,x i) (∑ i,b i) := by
  intro hn
  exact (p.prod_le _ _).trans
    (Finset.sum_le_sum fun i hi => h i (Finset.prod_ne_zero_iff.mp hn i hi))
lemma AtMost.pi {n:ℕ} {v:Fin n → X → K} {b:Fin n → ℝ}
    (h : ∀ i,AtMost p (Raw.of L (v i)).obj (b i)) :
    AtMost p (Raw.of (L.pow n) (tpi v)).obj (∑ i,b i) := by
  change AtMost p (Raw.pi (fun i => Raw.of L (v i))).obj _
  rw [Raw.pi_obj]
  exact prod h
section
variable [Fact Laws]
lemma AtMost.sum (hg:L.supp ⊆ Set.range g)
    {v:Y → X → K} (h : ∀ i,AtMost p (Raw.of L (v i)).obj b) :
    AtMost p (Raw.of L (∑ i,v i)).obj (b+p.width g*bits Y) := by
  intro hn
  obtain ⟨i,hi⟩ : ∃ i,(Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    exact hn (Raw.obj_zero.mpr (Finset.sum_eq_zero fun i _ => Raw.obj_zero.mp (he i)))
  have:Nonempty Y := ⟨i⟩
  obtain ⟨j,hj⟩ := Laws.summation Fact.out p L v g hg
  refine hj.trans (add_le_add_left ?_ _)
  by_cases e:(Raw.of L (v j)).obj = 0
  · rw [e,p.zero]
    exact (p.nonneg _).trans (h i hi)
  · exact h j e
end
private lemma tally [DecidableEq Y] {n:ℕ} (f:Fin n → Y) (j:Y → ℤ) :
    ∑ i,j (f i) = ∑ y,((wordType f y).val:ℤ)*j y := by
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [wordType]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => congrArg j i.property
private lemma fiber_le {n:ℕ} (a:Bool → Fin (n+1)) :
    bits {f // wordType f = a} ≤ n := by
  rcases isEmpty_or_nonempty {f // wordType f = a} with he | ⟨⟨f,rfl⟩⟩
  · simp [bits]
  · simpa using bits_wordType_fiber f (fun _ => 1)
      (by rw [Fintype.sum_bool,Real.rpow_neg_one]; norm_num)
section
variable [Fact Laws]
lemma PowerBound.binary [NumberField K]
    {D:Type*} {P:WeightedPrices K S D} {v:X → K} {u:LocalIndex K → ℝ}
    {a:ℝ} {b:D → ℝ}
    (hv:IntegralEntries v) (hg:L.supp ⊆ Set.range g) (hu:tax u ≤ a)
    (split : ∀ t, ∃ (w:Bool → X → K) (j:Bool → ℤ),
      v = ∑ i,w i ∧
      ∀ i,LocalBound t (w i) (u t - 1+j i) ∧
        ∀ k,AtMost (P.price k) (Raw.of L (w i)).obj
          (b k - (P.price k).width g - P.slope k*j i)) :
    PowerBound P (Raw.of L v).obj a b := by
  intro _
  refine ⟨X,inferInstance,L,v, .refl _,Fintype.card Bool,fun n =>
    ⟨hv.pow n,(fun t => n*u t),by rw [tax_scale]; gcongr,fun t => ?_⟩⟩
  obtain ⟨w,j,eq,e⟩ := split t
  let T := Bool → Fin (n+1)
  let wt (r:T) : ℤ := ∑ i,((r i).val:ℤ)*j i
  let word (f:Fin n → Bool) := tpi (fun i => w (f i))
  refine ⟨T,inferInstance,by rw [two_charge]; simp [T],
    (fun r => ∑ f : {f // wordType f = r},word f.val),wt,fun x => ?_,fun r => ?_⟩
  · simp only [tpow_apply,eq,Finset.sum_apply]
    exact (Fintype.prod_sum (fun i k => w k (x i))).trans
      (Fintype.sum_fiberwise wordType (fun f => word f x)).symm
  let F := {f // wordType f = r}
  have wt_eq (f:F) : ∑ i,(j (f.val i) : ℝ) = (wt r:ℝ) := by
    rw [← Int.cast_sum,tally,f.property]
  have low:bits F ≤ _ := fiber_le r
  constructor
  · have each (f:F) : LocalBound t (word f.val) (n*(u t - 1)+wt r) := by
      simpa only [Finset.sum_add_distrib,wt_eq f,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        using LocalBound.pi (fun i => (e (f.val i)).1)
    exact (LocalBound.sum each).mono (by linarith only [low])
  · intro hn k
    have each (f:F) : AtMost (P.price k) (Raw.of (L.pow n) (word f.val)).obj
        (n*(b k - (P.price k).width g) - P.slope k*wt r) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum,wt_eq f,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_sub] using AtMost.pi (fun i => (e (f.val i)).2 k)
    have est := AtMost.sum ((L.supp_pow n).trans hg) each hn
    linarith only [est,mul_le_mul_of_nonneg_left low ((P.price k).width_nonneg g)]
end
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
section
variable {K S X Y:Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
structure PriceDefect (p:Price K S) where
  tile:Obj K S
  live:tile ≠ 0
  tests:Finset (Obj K S)
  slope:ℝ
  nonneg:0 ≤ slope
  bond {T:Type} {I:Type 1}
      (f:S → T) (P:WeightedPrices K T I) (scale err:I → ℝ) :
    (∀ i,0 ≤ scale i) →
    (∀ i,P.slope i = scale i*slope) →
    (∀ i, ∀ x ∈ tests,P.price i (Obj.map f x) ≤ scale i*p x+err i) →
    PowerBound P (Obj.map f tile) (-1)
      (fun i => scale i*(p tile - 20)+2*err i)
section
variable [Fact Laws] [Finite S] {p:Price K S} {L:Layout S X} {v:X → K}
private lemma discount_binary (hn:(Raw.of L v).obj ≠ 0)
    (hv:IntegralEntries v) {u:LocalIndex K → ℝ} (hu:tax u ≤ -1)
    {r:ℝ} (hr:0 ≤ r)
    (split : ∀ t, ∃ (w:Bool → X → K) (j:Bool → ℤ),
      v = ∑ i,w i ∧
      ∀ i,LocalBound t (w i) (u t - 1+j i) ∧
        AtMost p (Raw.of L (w i)).obj
          (p (Raw.of L v).obj - 20 - p.width id - r*j i)) :
    Nonempty (PriceDefect p) := by
  choose w j eq h using split
  let bit:Obj K S := (Raw.label K id (Fin 2)).obj
  let F := fun a:LocalIndex K × Bool => (Raw.of L (w a.1 a.2)).obj
  refine ⟨⟨_,hn,insert bit (Finset.univ.image F),_,hr, ?_⟩⟩
  intro T I f P scale err nn sl low
  have supp:(L.map f).supp ⊆ Set.range f := by
    rw [Layout.supp_map]
    exact Set.image_subset_range _ _
  refine PowerBound.binary hv supp hu (fun t => ⟨w t,j t,eq t,fun i =>
    ⟨(h t i).1,fun k live => ?_⟩⟩)
  have width:(P.price k).width f ≤ scale k*p.width id+err k := by
    refine ((P.price k).width_pull f id).symm.le.trans ?_
    exact low k bit (Finset.mem_insert_self ..)
  let x := (Raw.of L (w t i)).obj
  change Obj.map f x ≠ 0 at live
  have lx:x ≠ 0 := fun e => live (by rw [e,map_zero])
  apply (low k x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(t,i),Finset.mem_univ _,rfl⟩))).trans
  rw [sl]
  linarith only [width,mul_le_mul_of_nonneg_left ((h t i).2 lx) (nn k)]
end
end
section
variable {K S X Y:Type} [Field K] [Fintype X] [Fintype Y]
section
variable [Fact Laws] [Finite S] {p:Price K S} {L:Layout S X} {v:X → K}
private lemma cost_other (e:X → K)
    (h:AtMost p (Raw.of L (v-e)).obj (p (Raw.of L v).obj)) :
    p (Raw.of L e).obj ≤ p (Raw.of L v).obj+p.width id := by
  have rel:Obj.Res (Raw.of L (v-e)).obj (Raw.of L (-(v-e))).obj := by
    apply Obj.res_obj.mpr
    rw [show -(v-e) = (fun i => (v-e) i*(-1)) from
      funext fun _ => (mul_neg_one _).symm]
    exact Layout.res_mul _ (L.pure_const _)
  calc
    _ = p (Raw.of L (v + -(v-e))).obj := by rw [← sub_eq_add_neg,sub_sub_cancel]
    _ ≤ _ := by
      refine (p.add_le L _ _ id (by simp)).trans
        (add_le_add_left (max_le le_rfl ((p.res rel).trans ?_)) _)
      by_cases n:(Raw.of L (v-e)).obj = 0
      · rw [n,p.zero]; exact p.nonneg _
      · exact h n
end
end
section
variable {K S X Y:Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]
section
variable [Fact Laws] [Finite S] {p:Price K S} {L:Layout S X} {v:X → K}
open Filter
def FiniteObstruction (K S:Type) [Field K] [NumberField K] (p:Price K S) : Prop :=
  ∀ {X} [Fintype X] (L:Layout S X) (v:X → K),
    v ≠ 0 → IntegralEntries v →
    ∀ (a:LocalIndex K → ℝ),tax a < 0 → ∀ δ:ℝ,0 < δ →
      ¬ ∀ᶠ n:ℕ in atTop, ∀ t, ∃ e,LocalBound t e (n*a t) ∧
        AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
          (n*(p (Raw.of L v).obj - δ))
end
section
variable [Finite S] {p:Price K S} {L:Layout S X} {v:X → K}
open Filter
lemma eventually_large {c:ℝ} (hc:0 < c) (a:ℝ) :
    ∀ᶠ n:ℕ in atTop,a ≤ n*c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (a/c))] with _ hn
  exact (div_le_iff₀ hc).mp hn
private lemma fits_shift (hv:IntegralEntries v) (a:LocalIndex K → ℝ) :
    ∃ C:ℕ,(0:ℝ) < C ∧ ∀ t,LocalBound t v (a t+C) := by
  obtain ⟨b,hb⟩ := hv.fits
  obtain ⟨m,hm⟩ := (Set.finite_range (fun t => b - a t)).bddAbove
  obtain ⟨C,hc⟩ := exists_nat_gt (max m 0)
  exact ⟨C,(le_max_right ..).trans_lt hc,fun t => (hb t).mono
    (by have h:b - a t ≤ m := hm ⟨t,rfl⟩
        linarith only [h,(le_max_left ..).trans hc.le])⟩
end
section
variable [Fact Laws] [Finite S] {p:Price K S} {L:Layout S X} {v:X → K}
open Filter
lemma fence_of_no_discount (ng:PriceDefect p → False) : FiniteObstruction K S p := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨C,hc,fit⟩ := fits_shift hv a
  let r := δ/2/C
  have hr:0 < r := div_pos (half_pos hd) hc
  have rC:r*C = δ/2 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨M,hM⟩ := (eventually_large hr (20+2*p.width id)).exists
  obtain ⟨n,choose,taxroom,room⟩ := (fail.and
    ((eventually_large (neg_pos.mpr ha) (M+3)).and
    (eventually_large (half_pos hd) (20+p.width id)))).exists
  have block:(Raw.of (L.pow n) (tpow v n)).obj = (Raw.of L v).obj^n :=
    (Raw.of L v).power_obj n
  have live:(Raw.of (L.pow n) (tpow v n)).obj ≠ 0 :=
    block.symm ▸ pow_ne_zero n (mt Raw.obj_zero.mp hn)
  let u := fun t => n*a t+((M:ℝ)+2)
  have hu:tax u ≤ -1 := by
    rw [tax_add,tax_const,tax_scale]
    linarith only [taxroom]
  apply ng
  apply Classical.choice
  refine discount_binary live (hv.pow n) hu hr.le ?_
  intro t
  obtain ⟨e,he,low⟩ := choose t
  refine ⟨(fun i => if i then tpow v n - e else e),
    (fun i => if i then n*C else -(M:ℤ)),
    by simp, ?_⟩
  intro i
  cases i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte,Int.cast_neg,Int.cast_natCast]
    refine ⟨he.mono (by unfold u; linarith only),fun _ => ?_⟩
    have weak:AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
        (p (Raw.of (L.pow n) (tpow v n)).obj) := by
      refine low.mono ?_
      rw [block,p.pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) (Nat.cast_nonneg _)
    exact (cost_other e weak).trans (by linarith only [hM])
  | true =>
    simp only [↓reduceIte,Int.cast_mul,Int.cast_natCast]
    refine ⟨?_,low.mono ?_⟩
    · rw [sub_eq_add_neg (tpow v n)]
      refine (((fit t).pow n).add (he.neg.mono ?_)).mono ?_
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le)
          (Nat.cast_nonneg _)
      · unfold u
        linarith only [Nat.cast_nonneg (α:=ℝ) M]
    · rw [block,p.pow,mul_left_comm r,rC]
      linarith only [room]
end
end
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Tensor.Tropical
lemma finite_sites (A:Set Plane) (h:A.Finite) :
    ∃ (J:Type) (_:Fintype J) (_:Nonempty J) (q:J → Plane) (r:Plane → J),
      Function.Injective q ∧ ∀ x ∈ A,q (r x) = x := by
  let D := insert (0:Plane) A
  let q:D → Plane := Subtype.val
  have:Nonempty D := ⟨⟨_,Set.mem_insert _ _⟩⟩
  obtain ⟨r,hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D,(h.insert 0).fintype,inferInstance,q,r,Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x,Set.mem_insert_of_mem _ hx⟩)⟩
end OAI.Transcendence.Tensor.Tropical
namespace OAI.Transcendence.Schanuel.ThermalPrice
open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
section
variable {I X Y Z W:Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
lemma eu_nonneg (x:X → ℂ) : 0 ≤ eu x := norm_nonneg _
lemma eu_sq (x:X → ℂ) : eu x^2 = ∑ i, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)
end
end OAI.Transcendence.Schanuel.ThermalPrice
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open Filter
lemma fence_plane {K} [Field K] [NumberField K] (H:Price K Plane)
    (h : ∀ {S} [Finite S] [Nonempty S] (f:S → Plane),FiniteObstruction K S (H.pull f)) :
    FiniteObstruction K Plane H := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨S,_,_,f,g,_,eg⟩ := Tropical.finite_sites _ L.finite_supp
  let M := L.map g
  have e:M.map f = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g:=id) (fun x => eg x)).trans L.map_id
  apply h f M v hn hv a ha δ hd
  have eq:H.pull f (Raw.of M v).obj = H (Raw.of L v).obj := by rw [← e]; rfl
  filter_upwards [fail] with n h
  have en:(M.pow n).map f = L.pow n := by
    simp only [Layout.pow,Layout.map_pi,e]
  intro t
  obtain ⟨w,hw,g⟩ := h t
  refine ⟨w,hw, ?_⟩
  rw [eq]
  intro nz
  have mapnz:Obj.map f (Raw.of (M.pow n) (tpow v n - w)).obj ≠ 0 := by
    simpa using nz
  rw [← en] at g
  exact g mapnz
lemma height_of_fence
    (H:Price ℚ Plane) (p:Flat.Profile)
    (match_price : ∀ {X} [Finite X] [Nonempty X] (L:Layout Plane X) (v:X → ℚ),
      p.ρ L ((Rat.castHom ℂ) ∘ v) = H.ρ (Raw.of L v).obj)
    (fence:FiniteObstruction ℚ Plane H) : ThermalPrice.Height p := by
  intro X tX ne L v hn hv a b δ hd ha fail
  have ice:ThermalPrice.ice p L ((Rat.castHom ℂ) ∘ v) = H (Raw.of L v).obj*Real.log 2 := by
    rw [ThermalPrice.ice,match_price,H.ρ_of (mt Raw.obj_zero.mp hn),
      Real.log_rpow (by norm_num)]
  have hp:0 < Real.log 2 := Real.log_pos (by norm_num)
  let u (t:LocalIndex ℚ) : ℝ := t.elim b a/Real.log 2
  have hu:tax u < 0 := by
    rw [tax_neg_iff]
    simp only [u,Option.elim, ← add_div, ← Finset.sum_div]
    exact div_neg_of_neg_of_pos ha hp
  apply fence L v hn hv u hu (δ/Real.log 2) (div_pos hd hp)
  filter_upwards [fail] with n h
  have cheap (e:(Fin n → X) → ℚ)
      (he:p.ρ (L.pow n) ((Rat.castHom ℂ) ∘ (tpow v n - e)) ≤
        Real.exp (n*(ThermalPrice.ice p L ((Rat.castHom ℂ) ∘ v) - δ))) :
      AtMost H (Raw.of (L.pow n) (tpow v n - e)).obj
        (n*(H (Raw.of L v).obj - δ/Real.log 2)) := by
    intro nz
    rw [match_price,H.ρ_of nz,ice,Real.rpow_def_of_pos (by norm_num),
      mul_comm (Real.log 2),Real.exp_le_exp] at he
    apply le_of_mul_le_mul_right _ hp
    rwa [mul_assoc (n:ℝ),sub_mul,div_mul_cancel₀ δ hp.ne']
  have conv (t) : 2^(n*u t) = Real.exp (n*t.elim b a) := by
    rw [Real.rpow_def_of_pos (by norm_num),mul_left_comm,mul_comm (Real.log 2),
      div_mul_cancel₀ _ hp.ne']
  intro t
  cases t with
  | none =>
    obtain ⟨e,he,k,d,odd,sz,hi⟩ := h.2
    refine ⟨e,fun i => ⟨-k, ?_,d,odd,hi i⟩,cheap e he⟩
    apply (Real.rpow_le_rpow_left_iff (by norm_num:(1:ℝ)<2)).mp
    rw [conv,Real.rpow_intCast]
    exact sz
  | some σ =>
    obtain ⟨e,he,sz⟩ := h.1 σ
    refine ⟨e, ?_,cheap e he⟩
    rw [LocalBound,conv]
    exact (ThermalPrice.eu_sq (σ ∘ e)).symm.trans_le
      (pow_le_pow_left₀ (ThermalPrice.eu_nonneg _) sz 2)
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open Multiplicative
variable {M:Type*} [CommMonoid M]
def cut (w:M →* Multiplicative ℤ) (P:Submonoid M) : Submonoid M where
  carrier := {x ∈ P | 0 ≤ toAdd (w x)}
  one_mem' := ⟨P.one_mem,by simp⟩
  mul_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    exact ⟨P.mul_mem hx hy,by rw [map_mul,toAdd_mul]; exact add_nonneg h k⟩
lemma fg_cut (w:M →* Multiplicative ℤ) {P:Submonoid M} (hP:P.FG) :
    (cut w P).FG := by
  obtain ⟨s,rfl⟩ := hP
  let G := Multiplicative (Option s → ℕ)
  have:WellQuasiOrderedLE G := inferInstanceAs (WellQuasiOrderedLE (Option s → ℕ))
  let eval:G →* M :=
    { toFun := fun x => ∏ a:s,(a:M)^(toAdd x (some a))
      map_one' := by simp [G]
      map_mul' := by
        intro x y
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ => pow_add .. }
  let balance:G →* Multiplicative ℤ :=
    { toFun := fun x => ofAdd (toAdd x none)
      map_one' := rfl
      map_mul' := by
        intro x y
        exact congrArg ofAdd (Int.natCast_add ..) }
  suffices cut w (Submonoid.closure s) =
      Submonoid.map eval ((w.comp eval).eqLocusM balance) by
    rw [this]
    exact (Submonoid.fg_eqLocusM ..).map _
  ext x
  constructor
  · rintro ⟨hx,hw⟩
    obtain ⟨n,_,hn⟩ := Submonoid.mem_closure_finset.mp hx
    obtain ⟨a,ha⟩ := Int.eq_ofNat_of_zero_le hw
    let v:G := ofAdd (fun i => i.elim a (fun j => n j))
    have eq:eval v = x := (s.prod_attach (fun i => i^n i)).trans hn
    refine ⟨v, ?_,eq⟩
    change w (eval v) = ofAdd (a:ℤ)
    rw [eq, ← ha]
    rfl
  · rintro ⟨v,hv,rfl⟩
    refine ⟨Submonoid.prod_mem _ fun a _ => pow_mem
      (Submonoid.subset_closure a.property) _, ?_⟩
    change w (eval v) = balance v at hv
    rw [hv]
    exact Int.natCast_nonneg _
variable {A:Type*}
structure Batch (P:M → Set A → ℝ → Prop) : Prop where
  mono {x s t b c} : P x s b → s ⊆ t → b ≤ c → P x t c
  one:P 1 ∅ 0
  mul {s x y b c} : P x s b → P y s c → P (x*y) s (b+c)
namespace Batch
variable {P:M → Set A → ℝ → Prop} (h:Batch P)
lemma pow (h:Batch P) {x s b} (hx:P x s b) (n:ℕ) :
    P (x^n) s (n*b) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact h.mono h.one (Set.empty_subset s) le_rfl
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact h.mul ih hx
lemma allpowers (h:Batch P) {x:M} {s:Set A} {b:ℝ} {d:ℕ}
    (hx:P x s b) (hd:0 < d) (hfree:P (x^d) s 0) :
    ∃ c:ℝ, ∀ n:ℕ,P (x^n) s c := by
  refine ⟨d*max 0 b,fun n => ?_⟩
  rw [← Nat.mod_add_div n d,pow_add,pow_mul]
  refine h.mono (h.mul (h.pow hx _) (h.pow hfree _)) Set.Subset.rfl ?_
  rw [mul_zero,add_zero]
  exact mul_le_mul_of_nonneg (Nat.cast_le.mpr (Nat.mod_lt n hd).le)
    (le_max_right _ _) (Nat.cast_nonneg _) (le_max_left _ _)
private lemma uniformly_finset (h:Batch P)
    (U:Finset M)
    (g : ∀ x ∈ U,
      ∃ (s:Set A) (_:s.Finite) (b:ℝ), ∀ n:ℕ,P (x^n) s b) :
    ∃ (s:Set A) (_:s.Finite) (b:ℝ),
      ∀ x ∈ Submonoid.closure (U:Set M),P x s b := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty,Submonoid.closure_empty]
    refine ⟨∅,Set.finite_empty,0, ?_⟩
    rintro _ rfl
    exact h.one
  | insert x s hx ih =>
    obtain ⟨u,hu,b,p⟩ := g x (Finset.mem_insert_self ..)
    obtain ⟨v,hv,c,q⟩ := ih fun y hy => g y (Finset.mem_insert_of_mem hy)
    refine ⟨u ∪ v,hu.union hv,b+c,fun a ha => ?_⟩
    obtain ⟨n,_,rfl⟩ := Submonoid.mem_closure_finset.mp ha
    rw [Finset.prod_insert hx]
    exact h.mul (h.mono (p _) Set.subset_union_left le_rfl)
      (h.mono (q _ (Submonoid.prod_mem _ fun y hy =>
        pow_mem (Submonoid.subset_closure hy) _)) Set.subset_union_right le_rfl)
lemma uniformly (h:Batch P) {U:Set M} (hf:U.Finite)
    (single : ∀ x ∈ U, ∃ (s:Set A) (_:s.Finite) (b:ℝ),P x s b)
    (large : ∀ x ∈ U, ∃ (s:Set A) (_:s.Finite) (n:ℕ),0 < n ∧ P (x^n) s 0) :
    ∃ (s:Set A) (_:s.Finite) (b:ℝ), ∀ x ∈ Submonoid.closure U,P x s b := by
  rw [← hf.coe_toFinset]
  refine h.uniformly_finset _ fun x hx => ?_
  have hx':x ∈ U := hf.mem_toFinset.mp hx
  obtain ⟨s,hs,b,p⟩ := single x hx'
  obtain ⟨t,ht,n,hn,q⟩ := large x hx'
  exact ⟨s ∪ t,hs.union ht,
    h.allpowers (h.mono p Set.subset_union_left le_rfl) hn
      (h.mono q Set.subset_union_right le_rfl)⟩
end Batch
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative
abbrev GradedTensor (K S:Type) [Field K] :=
  (Multiplicative ℕ × Obj K S) × Multiplicative ℤ
variable {K S:Type} [Field K] {I:Type*}
abbrev issue (n:ℕ) (x:Obj K S) (j:ℤ) : GradedTensor K S :=
  ((ofAdd n,x),ofAdd j)
def WeightedPrices.bank (P:WeightedPrices K S I) (b:I → ℝ) : Submonoid (GradedTensor K S) where
  carrier := {t | P.within (fun i => toAdd t.1.1*b i) t.1.2 (toAdd t.2) ∧
    (toAdd t.1.1 = 0 → t.1.2 = 1)}
  one_mem' := by
    refine ⟨fun i => ?_,fun _ => rfl⟩
    change P.price i 1+_ ≤ _
    simp
  mul_mem' := by
    rintro ⟨⟨n,x⟩,j⟩ ⟨⟨m,y⟩,k⟩ ⟨h,hx⟩ ⟨g,hy⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Prod.fst_mul,Prod.snd_mul,toAdd_mul,Int.cast_add,Nat.cast_add]
      linarith only [h i,g i,(P.price i).mul_le x y]
    · change toAdd (n*m) = 0 → x*y = 1
      rw [toAdd_mul]
      intro e
      rcases Nat.add_eq_zero_iff.mp e with ⟨a,b⟩
      exact (congrArg₂ (· * ·) (hx a) (hy b)).trans (one_mul _)
def issues (M:Submonoid (GradedTensor K S)) (n:ℕ) : WeightTest K S :=
  fun x j => issue n x j ∈ M
section
variable [NumberField K]
private def reserve (P:WeightedPrices K S I) (b:I → ℝ)
    (s:Set (GradedTensor K S)) : Submonoid (GradedTensor K S) :=
  Submonoid.closure (s ∩ P.bank b)
private def Cashable (P:WeightedPrices K S I) (b:I → ℝ) (a δ:ℝ)
    (t:Multiplicative ℕ × Obj K S) (s:Set (GradedTensor K S)) (c:ℝ) : Prop :=
  let n := toAdd t.1
  HasSpanBound t.2 (n*a+(n*δ+c)) (n*δ+c) (issues (reserve P b s) n)
private lemma batch (P:WeightedPrices K S I) (b:I → ℝ) (a δ:ℝ) :
    Batch (Cashable P b a δ) where
  mono h hs le := by
    unfold Cashable at *
    exact h.mono (by gcongr) (by gcongr)
      (fun _ _ hx => Submonoid.closure_mono (Set.inter_subset_inter_left _ hs) hx)
  one := by
    simp only [Cashable,Prod.snd_one,Prod.fst_one,toAdd_one,Nat.cast_zero,
      zero_mul,add_zero]
    exact HasSpanBound.one (Submonoid.one_mem _)
  mul hx hy := by
    simp only [Cashable,Prod.snd_mul,Prod.fst_mul,toAdd_mul,Nat.cast_add,
      add_mul] at *
    rw [add_add_add_comm (_*δ),add_add_add_comm (_*a)]
    exact hx.mul hy (fun _ _ _ _ hr hs _ => Submonoid.mul_mem _ hr hs)
variable {P:WeightedPrices K S I} {b:I → ℝ} {a δ:ℝ}
private lemma cash {n:ℕ} {x:Obj K S} {e c:ℝ}
    (hn:0 < n)
    (h:HasSpanBound x (n*a+e) e (P.within (fun i => n*b i)))
    (le:e ≤ n*δ+c) :
    ∃ s,s.Finite ∧ Cashable P b a δ (ofAdd n,x) s c := by
  have key : ∀ᶠ s:Finset (GradedTensor K S) in atTop,
      HasSpanBound x (n*a+e) e (issues (reserve P b s) n) := by
    apply h.finite_mono
    intro y j _ hy
    filter_upwards [eventually_finset_mem_atTop (issue n y j)] with s hs
    exact Submonoid.subset_closure ⟨hs,hy,fun z => (hn.ne' z).elim⟩
  obtain ⟨s,hs⟩ := key.exists
  exact ⟨s,s.finite_toSet,hs.mono (add_le_add_right le _) le (fun _ _ => id)⟩
lemma stock [Finite S] {A:Alpha K S} (hf:A.Finite)
    (hb : ∀ n x,(n,x) ∈ A → PowerBound P x (n*a) (fun i => n*b i))
    (hd:0 < δ) :
    ∃ M:Submonoid (GradedTensor K S),M.FG ∧ M ≤ P.bank b ∧
      ∃ c:ℝ, ∀ n, ∀ x ∈ Words A n,
        HasSpanBound x (n*a+(n*δ+c)) (n*δ+c) (issues M n) := by
  refine (fun H => ?_) ((batch P b a δ).uniformly
    (Alpha.generators_finite hf) ?_ ?_)
  · obtain ⟨s,fs,c,g⟩ := H
    refine ⟨reserve P b s, ?_,
      Submonoid.closure_le.mpr Set.inter_subset_right,
      c,fun n x hx => g (ofAdd n,x) (words_iff.mp hx)⟩
    have f := fs.inter_of_left (P.bank b)
    exact ⟨f.toFinset,by rw [f.coe_toFinset]; rfl⟩
  · rintro _ ⟨⟨n,x⟩,⟨hx,hn⟩,rfl⟩
    obtain ⟨c,h⟩ := (hb n x hx).liquid
    obtain ⟨s,fs,g⟩ := cash (δ:=δ) (c:=c) hn h
      (le_add_of_nonneg_left (by positivity))
    exact ⟨s,fs,c,g⟩
  · rintro _ ⟨⟨n,x⟩,⟨hx,hn⟩,rfl⟩
    change 0 < n at hn
    obtain ⟨m,hm,h⟩ := (hb n x hx).liquid_pow
      (by positivity:(0:ℝ) < n*δ)
    simp only [← mul_assoc (m:ℝ), ← Nat.cast_mul] at h
    obtain ⟨s,fs,g⟩ := cash (δ:=δ) (c:=0) (Nat.mul_pos hm hn) h
      (by rw [Nat.cast_mul,add_zero]; exact le_of_eq (by ring))
    refine ⟨s,fs,m,hm, ?_⟩
    have eq:(ofAdd n,x)^m = (ofAdd (m*n),x^m) :=
      Prod.ext (ofAdd_nsmul m n).symm rfl
    rw [eq]
    exact g
end
section
variable {P:WeightedPrices K S I} {b:I → ℝ} {a δ:ℝ}
lemma withdraw {M:Submonoid (GradedTensor K S)}
    (fg:M.FG) (ok:M ≤ P.bank b) :
    ∃ B:Alpha K S,B.Finite ∧
      (∀ n x,(n,x) ∈ B → ∀ i,P.price i x ≤ n*b i) ∧
      ∀ n x j,issues M n x j → 0 ≤ j → x ∈ Words B n := by
  let w:GradedTensor K S →* _ := MonoidHom.snd _ _
  obtain ⟨s,hs⟩ := fg_cut w fg
  let B:Alpha K S := (fun t => (toAdd t.1.1,t.1.2)) '' (s:Set (GradedTensor K S))
  have good (t) (ht:t ∈ (s:Set (GradedTensor K S))) :
      t ∈ P.bank b ∧ 0 ≤ toAdd t.2 := by
    have h:t ∈ cut w M := by rw [← hs]; exact Submonoid.subset_closure ht
    exact ⟨ok h.1,h.2⟩
  refine ⟨B,s.finite_toSet.image _, ?_, ?_⟩
  · rintro n x ⟨t,ht,e⟩ i
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨⟨h,_⟩,pos⟩ := good t ht
    refine le_trans ?_ (h i)
    exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _) (by exact_mod_cast pos))
  · have all (t) (ht:t ∈ cut w M) : t.1.2 ∈ Words B (toAdd t.1.1) := by
      rw [← hs] at ht
      induction ht using Submonoid.closure_induction with
      | mem t ht =>
        rcases Nat.eq_zero_or_pos (toAdd t.1.1) with hz | hp
        · rw [(good t ht).1.2 hz,hz]; exact word_one
        · exact word_single ⟨t,ht,rfl⟩ hp
      | one => exact word_one
      | mul _ _ _ _ h k => exact word_mul h k
    exact fun n x j h hj => all (issue n x j) ⟨h,hj⟩
end
section
variable [NumberField K]
variable {P:WeightedPrices K S I} {b:I → ℝ} {a δ:ℝ}
lemma redeem [Finite S] {A:Alpha K S} (hf:A.Finite)
    (hb : ∀ n x,(n,x) ∈ A → PowerBound P x (n*a) (fun i => n*b i))
    (r:Raw K S) {c ε:ℝ} (hc:0 < c) (he:0 < ε)
    (room:a+ε/2+c+2*bits r.X ≤ 0) :
    ∃ B:Alpha K S,B.Finite ∧
      (∀ n x,(n,x) ∈ B → ∀ i,P.price i x ≤ n*b i) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A n) (c*n) (ε/2*n) (r.obj^n) →
        DualBound (Words B n) (c*n) (ε*n) (r.obj^n) := by
  have hd:0 < ε/8 := by positivity
  obtain ⟨M,fg,ok,d,stock⟩ := stock hf hb hd
  obtain ⟨B,fb,cheap,bank⟩ := withdraw fg ok
  refine ⟨B,fb,cheap, ?_⟩
  have large (x:ℝ) : ∀ᶠ n:ℕ in atTop,x < n*(ε/8) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_gt_atTop _)
  filter_upwards [large (-d),large (d+bits (LocalIndex K))] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket (L := r.lay.pow n) (t := tpow r.val n)
  rw [show ε*n = ε/2*n+ε/2*n by ring]
  refine (t _ _ _ rfl).trans (fun w hw => ?_)
  have g := stock n _ hw (r.lay.pow n) w rfl
  refine (g.exit (by linarith only [h1])
    (mul_nonneg hc.le (Nat.cast_nonneg n)) ?_
    (fun y j hy _ hj => bank n y j hy hj)).mono
    Set.Subset.rfl le_rfl ?_
  · rw [bits_fun,Nat.card_fin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room,
      h2,bits_nonneg (LocalIndex K)]
  · linarith only [h2,bits_nonneg (LocalIndex K)]
end
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Classical
variable {K S T:Type} [Field K] [NumberField K] {I:Type*}
open Filter
open scoped Pointwise
def UniformBound (P:WeightedPrices K S I) (U:Set (Obj K S)) (a:ℝ) (b:I → ℝ) : Prop :=
  ∀ x ∈ U,PowerBound P x a b
namespace UniformBound
variable {P:WeightedPrices K S I} {U V:Set (Obj K S)}
variable {a a':ℝ} {b b':I → ℝ}
lemma singleton {x:Obj K S} (h:PowerBound P x a b) : UniformBound P {x} a b := by
  rintro _ rfl
  exact h
lemma mono (h:UniformBound P U a b) (ha:a ≤ a') (hb : ∀ i,b i ≤ b' i) :
    UniformBound P U a' b' :=
  fun _ hx => (h _ hx).mono ha hb
lemma mul (h:UniformBound P U a b) (k:UniformBound P V a' b') :
    UniformBound P (U*V) (a+a') (fun i => b i+b' i) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact (h _ hx).mul (k _ hy)
lemma pow (h:UniformBound P U a b) (n:ℕ) :
    UniformBound P (U^n) (n*a) (fun i => n*b i) := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    exact singleton PowerBound.one
  | succ n ih =>
    simp only [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h
private lemma pad {x:Obj K S} {J:ℕ}
    (hj:0 < J) (h:UniformBound P U (J*a) (fun i => J*b i))
    (buy:AsymptoticSpan (x^J) U) (c:ℝ) {ε:ℝ} (he:0 < ε) :
    ∃ A:Alpha K S,A.Finite ∧
      (∀ n y,(n,y) ∈ A → PowerBound P y (n*a) (fun i => n*b i)) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A (J*n)) (c*(J*n:ℕ)) (ε*(J*n:ℕ)) (x^(J*n)) := by
  obtain ⟨B,fb,hb,yes⟩ := buy (c*J) (ε*J) (by positivity)
  refine ⟨TensorPrice.pad J B,fb.image _, ?_,yes.mono ?_⟩
  · rintro n y ⟨⟨m,z⟩,hz,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨w,hw,rel⟩ := hb hz
    simp only [Nat.mul_comm J,Nat.cast_mul,mul_assoc]
    exact (h.pow m w hw).res rel
  · intro n t
    rw [pow_mul,Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
    exact t.mono (words_pad hj) le_rfl le_rfl
end UniformBound
lemma engine [Fact Laws] [Finite S] [Nonempty S]
    (x:Obj K S) (V:Set (Obj K S)) (b:Price K S → ℝ)
    (live:Live V) (finite : ∀ n:ℕ,(V^n).Finite)
    (budget : ∀ i, ∃ y ∈ V,b i ≤ i y)
    (finance : ∀ a:ℝ,
      ∃ (J:ℕ) (_:0 < J),
      ∃ (T:Type) (_:Finite T) (f:S → T) (_:Function.Injective f),
      ∃ (P:WeightedPrices K T (Price K S)) (_ : ∀ i,(P.price i).pull f = i),
      ∃ (U:Set (Obj K T)),UniformBound P U (J*a) (fun i => J*b i) ∧
        AsymptoticSpan ((Obj.map f x)^J) U) :
    AsymptoticSpan x V := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  apply Laws.splice Fact.out _ _ live
  intro c hc ε he
  let a := -(ε/2+c+2*bits r.X)
  obtain ⟨J,hj,T,_,f,hf,P,ext,U,fund,buy⟩ := finance a
  obtain ⟨g,hg⟩ := hf.hasLeftInverse
  obtain ⟨A,fa,hb,tickets⟩ := UniformBound.pad hj fund buy c (half_pos he)
  have room:a+ε/2+c+2*bits r.X ≤ 0 := by unfold a; linarith only
  obtain ⟨B,fb,cheap,upgrade⟩ := redeem fa hb (r.map f) hc he room
  refine ⟨J,hj,B.pre f,Alpha.finite_pre fb hg,fun m y hy _ => ?_, ?_⟩
  · refine buy_of_prices _ _ (finite m) (live.pow m) (fun i => ?_)
    obtain ⟨z,hz,low⟩ := budget i
    have hi:i y ≤ m*b i :=
      (congrArg (fun q:Price K S => q y) (ext i)).symm.trans_le
        (cheap m (Obj.map f y) hy i)
    exact ⟨z^m,Set.pow_mem_pow hz,hi.trans (by rw [i.pow]; gcongr)⟩
  · have tend:Tendsto (J * ·) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hj) tendsto_id
    filter_upwards [tickets,tend.eventually upgrade] with n t u
    apply DualBound.word_unmap hg
    rw [map_pow]
    exact u t
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice
open scoped Pointwise Classical
variable {K S:Type} [Field K] [NumberField K]
def PriceComparison (lo hi:Price K S → ℝ) : Prop :=
  ∀ a:ℝ,
    ∃ (J:ℕ) (_:0 < J),
    ∃ (T:Type) (_:Finite T) (i:S → T) (_:Function.Injective i),
    ∃ (P:WeightedPrices K T (Price K S)) (_ : ∀ p,(P.price p).pull i = p),
    ∃ U:Menu K T,UniformBound P U (J*a) (fun p => J*hi p) ∧
      ∀ q:Price K T,J*lo (q.pull i) ≤ q.pay U
def Finance (D Y:Menu K S) : Prop :=
  PriceComparison (fun p => p.pay D) (fun p => p.pay Y)
universe u
lemma crude (d:Menu K S) :
    ∃ a, ∀ {T} {I:Type u} (P:WeightedPrices K T I) (i:S → T),
      UniformBound P (Menu.map i d) a (fun p => ((P.price p).pull i).pay d) := by
  choose mass h using fun x:d => PowerBound.crude.{u} x.val
  obtain ⟨y,hy⟩ := Finite.exists_max mass
  refine ⟨mass y,fun P i => ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (h ⟨x,hx⟩ P i).mono (hy _) (fun p => ((P.price p).pull i).le_pay hx)
namespace Finance
variable {D Y:Menu K S}
lemma pow (h:Finance D Y) {n:ℕ} (hn:0 < n) :
    Finance (D^n) (Y^n) := by
  intro a
  obtain ⟨J,hj,T,ft,i,hi,P,ext,U,fund,low⟩ := h (a/n)
  refine ⟨J,hj,T,ft,i,hi,P,ext,U^n,(fund.pow n).mono ?_ ?_,fun q => ?_⟩
  · rw [mul_left_comm,mul_div_cancel₀ _ (by positivity)]
  · intro p
    dsimp only
    rw [mul_left_comm,p.pay_pow]
  · dsimp only
    rw [Price.pay_pow,q.pay_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low q) (Nat.cast_nonneg _)
lemma credit (s:Menu K S)
    (h:PriceComparison (fun p => p.pay D - p.pay s) (fun p => p.pay Y - p.pay s)) :
    Finance D Y := by
  obtain ⟨b,crude⟩ := crude.{1} s
  intro a
  obtain ⟨J,hj,T,ft,i,hi,P,ext,U,fund,low⟩ := h (a-b)
  refine ⟨J,hj,T,ft,i,hi,P,ext,(Menu.map i s)^J*U,
    (((crude P i).pow J).mul fund).mono (by linarith only) ?_,fun q => ?_⟩
  · intro p
    rw [ext]
    linarith only
  · rw [q.pay_mul,q.pay_pow, ← q.pay_pull]
    linarith only [low q]
lemma spectator (h:Finance D Y) (s:Menu K S) :
    Finance (s*D) (s*Y) := by
  apply credit s
  simpa only [Finance,Price.pay_mul,add_sub_cancel_left] using h
variable [Fact Laws]
lemma buy [Finite S] [Nonempty S] (h:Finance D Y)
    {x z:Obj K S} (hx:x ∈ D) (rel:x.Res z) :
    AsymptoticSpan z Y := by
  apply engine z Y (fun p => p.pay Y) Y.live (Menu.finite_pow Y.finite)
  · intro p
    obtain ⟨y,hy,_,eq⟩ := p.pay_achieve Y
    exact ⟨y,hy,eq.le⟩
  · intro a
    obtain ⟨J,hj,T,ft,i,hi,P,ext,U,fund,low⟩ := h a
    have:Nonempty T := Nonempty.map i inferInstance
    refine ⟨J,hj,T,ft,i,hi,P,ext,U,fund,
      buy_of_prices _ _ U.finite U.live (fun q => ?_)⟩
    obtain ⟨y,hy,_,eq⟩ := q.pay_achieve U
    refine ⟨y,hy,le_trans ?_ ((low q).trans eq.le)⟩
    rw [q.pow, ← q.pull_apply]
    exact mul_le_mul_of_nonneg_left (((q.pull i).res rel).trans
      ((q.pull i).le_pay hx)) (Nat.cast_nonneg _)
lemma tx (h : ∀ {T} [Finite T] [Nonempty T] (f:S → T),
    Finance (Menu.map f D) (Menu.map f Y)) :
    AsymptoticOrder (D:Set (Obj K S)) Y := by
  intro T ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [pow_zero] at hx ⊢
    exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hx,rel⟩
  by_cases hz:z = 0
  · rw [hz]
    exact AsymptoticSpan.zero _
  have hs := left_ne_zero_of_mul (rel.ne hz)
  exact (((h f).pow pos).spectator (Menu.single s hs)).buy
    (Menu.mul_mem (Menu.mem_single hs |>.mpr rfl) hx) rel
end Finance
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open TensorPrice
open Filter Topology
variable {K S:Type} [Field K]
private lemma separate_of_lt {p q:Price K S} (base:Menu K S)
    (same:p.pay base = q.pay base) (pos:0 < p.pay base)
    (x:Menu K S) (lt:p.pay x < q.pay x) :
    ∃ y z:Menu K S,p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨r,hr,lr⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right pos).mpr lt)
  let a:ℚ≥0 := ⟨r,by
    exact_mod_cast (div_nonneg (p.pay_nonneg _) pos.le).trans hr.le⟩
  have ad:(0:ℝ) < a.den := by exact_mod_cast a.den_pos
  rw [show (r:ℝ) = (a:ℝ) by simp [a],NNRat.cast_def] at hr lr
  rw [div_lt_div_iff₀ pos ad] at hr
  rw [div_lt_div_iff₀ ad pos] at lr
  refine ⟨x^a.den,base^a.num, ?_, ?_⟩
  · rwa [p.pay_pow,p.pay_pow,mul_comm]
  · rwa [q.pay_pow,q.pay_pow, ← same,mul_comm _ (q.pay x)]
private lemma separate {p q:Price K S} (base:Menu K S)
    (same:p.pay base = q.pay base) (pos:0 < p.pay base)
    (ne:p ≠ q) :
    ∃ y z:Menu K S,p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨x,hx⟩ := not_forall.mp (mt Price.ext_pay ne)
  rcases lt_or_gt_of_ne hx with lt|gt
  · exact separate_of_lt base same pos x lt
  obtain ⟨y,z,h,g⟩ := separate_of_lt base same.symm (pos.trans_eq same) x gt
  exact ⟨z,y,g,h⟩
lemma penalty (p:Price K S) (base:Menu K S) (pos:0 < p.pay base)
    {R:Set (Price K S)} (compact:IsCompact R)
    (norm : ∀ q ∈ R,q.pay base = p.pay base)
    (away:p ∉ R)
    {f:Price K S → ℝ} (cont:Continuous f) :
    ∃ x y:Menu K S,p.pay x = p.pay y ∧ (∀ q:Price K S,q.pay x ≤ q.pay y) ∧
      ∀ q ∈ R,f q ≤ q.pay y - q.pay x := by
  refine compact.induction_on (p:=fun s =>
    ∃ x y:Menu K S,p.pay x = p.pay y ∧ (∀ q:Price K S,q.pay x ≤ q.pay y) ∧
      ∀ q ∈ s,f q ≤ q.pay y - q.pay x) ?_ ?_ ?_ ?_
  · exact ⟨1,1,rfl,fun _ => le_rfl,by simp⟩
  · rintro s t le ⟨x,y,h,g,k⟩
    exact ⟨x,y,h,g,fun _ hq => k _ (le hq)⟩
  · rintro s t ⟨x,y,h,g,k⟩ ⟨x',y',h',g',k'⟩
    refine ⟨x*x',y*y',by simp [h,h'],fun q => ?_,fun q hq => ?_⟩
    · rw [q.pay_mul,q.pay_mul]
      exact add_le_add (g _) (g' _)
    · rw [q.pay_mul,q.pay_mul]
      rcases hq with hq | hq
      · linarith only [k _ hq,g' q]
      · linarith only [k' _ hq,g q]
  · intro q hq
    obtain ⟨y,x,h,g⟩ := separate base (norm q hq).symm pos (by rintro rfl; contradiction)
    obtain ⟨n,hn⟩ := exists_nat_gt (f q/(q.pay y - q.pay x))
    rw [div_lt_iff₀ (by exact sub_pos.mpr g),mul_sub] at hn
    let z := x^n ⊔ y^n
    have loc:f q < q.pay z - q.pay (x^n) := by
      simp only [z,q.pay_sup,q.pay_pow]
      exact hn.trans_le (sub_le_sub (le_max_right ..) le_rfl)
    refine ⟨{q | f q < q.pay z - q.pay (x^n)},mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt cont ((Price.pay_continuous z).sub
          (Price.pay_continuous (x^n)))).mem_nhds loc),
      x^n,z, ?_,fun q => q.pay_mono le_sup_left,fun _ e => le_of_lt e⟩
    simp only [z,p.pay_sup,p.pay_pow]
    exact (max_eq_left (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n))).symm
section
variable [Finite S]
private def ruler:Menu K S :=
  Menu.single (Raw.label K id (Fin 2)).obj (Raw.label_ne _ _ _)
private lemma ruler_pay (p:Price K S) : p.pay ruler = p.width id :=
  p.pay_single _
private lemma width_cont:Continuous (fun p:Price K S => p.width id) :=
  Price.continuous_eval _
def BoundaryBound (U:Set (Price K S)) (γ R:ℝ) (D C Y:Menu K S) (q:Price K S) : Prop :=
  (∃ (t:ℝ) (ht:0 < t),q.scale t ht.le ∈ U ∧
    t*q.pay D ≤ t*q.pay C+(γ - 1) ∧
    t*q.pay C+(γ - 10) ≤ t*q.pay Y)
    ∨ (q.pay D ≤ q.pay C ∧ q.pay C+R*q.width id ≤ q.pay Y)
namespace BoundaryBound
variable {p:Price K S} {U:Set (Price K S)} {γ R:ℝ} {D C Y:Menu K S}
lemma unscale {t:ℝ} (ht:0 < t) (h:BoundaryBound U γ R D C Y (p.scale t ht.le)) :
    BoundaryBound U γ R D C Y p := by
  rcases h with ⟨u,hu,mem,d,y⟩ | ⟨d,y⟩
  · left
    have eq:p.scale (u*t) (mul_pos hu ht).le =
        (p.scale t ht.le).scale u hu.le := by
      refine Price.ext fun _ => ?_
      simp [mul_assoc]
    refine ⟨u*t,mul_pos hu ht,by rwa [eq], ?_, ?_⟩
    · simpa only [Price.pay_scale,mul_assoc] using d
    · simpa only [Price.pay_scale,mul_assoc] using y
  · right
    simp only [Price.pay_scale,Price.width_scale] at d y
    refine ⟨(mul_le_mul_iff_right₀ ht).mp d,(mul_le_mul_iff_right₀ ht).mp ?_⟩
    rwa [mul_add,mul_left_comm t R]
variable [Fact Laws]
lemma all {w:ℝ} (hw:0 < w) (h : ∀ q:Price K S,q.width id = w → BoundaryBound U γ R D C Y q)
    (p:Price K S) : BoundaryBound U γ R D C Y p := by
  rcases (p.width_nonneg id).eq_or_lt with he | hp
  · have zero:p = 0 := by
      refine Price.ext fun x => ?_
      rw [Price.zero_apply]
      apply le_antisymm _ (p.nonneg _)
      obtain ⟨r,rfl⟩ := x.exists_rep
      exact (Laws.cost Fact.out p r id (by simp)).trans (by rw [← he,zero_mul])
    right
    rw [← he,zero]
    simp
  · exact unscale (div_pos hw hp)
      (h _ (by rw [Price.width_scale,div_mul_cancel₀ _ hp.ne']))
end BoundaryBound
private lemma compact_slice [Fact Laws] (w:ℝ) :
    IsCompact {p:Price K S | p.width id = w} :=
  (Laws.compact Fact.out (fun _ _ => w)).of_isClosed_subset
    (isClosed_eq width_cont continuous_const)
    (fun p hp a b => (Laws.d_width Fact.out p id a b).trans (le_of_eq hp))
end
private lemma seed_coupon (p:Price K S) {γ:ℝ} (hg:0 ≤ γ)
    {a b:S} (one:p.d a b = 1) :
    ∃ d c y:Menu K S,p.pay y < p.pay d ∧
      p.pay d < p.pay c+(γ - 1) ∧ p.pay c+(γ - 10) < p.pay y := by
  let A := Menu.single (Raw.edge K a b (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  have anchor:p.pay A = 1 := (p.pay_single _).trans one
  refine ⟨A^(⌊γ⌋₊+1),A^4,A^⌊γ⌋₊, ?_⟩
  simp only [p.pay_pow,anchor,mul_one,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact ⟨lt_add_one _,by linarith only [Nat.floor_le hg],
    by linarith only [Nat.lt_floor_add_one γ]⟩
section
variable [Finite S]
lemma coupons [Fact Laws] (p:Price K S) {a b:S} (one:p.d a b = 1)
    {U:Set (Price K S)} (mem:U ∈ 𝓝 p)
    {γ:ℝ} (hg:0 ≤ γ) (R:ℝ) :
    ∃ D C Y:Menu K S,p.pay Y < p.pay D ∧ ∀ q,BoundaryBound U γ R D C Y q := by
  have pos:0 < p.width id :=
    (lt_of_lt_of_eq zero_lt_one one.symm).trans_le (Laws.d_width Fact.out p id a b)
  obtain ⟨d,c,y,gap,hd,hy⟩ := seed_coupon p hg one
  let near := U ∩ {q | q.pay d < q.pay c+(γ - 1) ∧ q.pay c+(γ - 10) < q.pay y}
  have near_mem:near ∈ 𝓝 p := by
    refine inter_mem mem (inter_mem ?_ ?_)
    · exact (isOpen_lt (Price.pay_continuous d)
        ((Price.pay_continuous c).add continuous_const)).mem_nhds hd
    · exact (isOpen_lt ((Price.pay_continuous c).add continuous_const)
        (Price.pay_continuous y)).mem_nhds hy
  obtain ⟨N,sub,opn,pin⟩ := mem_nhds_iff.mp near_mem
  have cont:Continuous (fun q:Price K S =>
      max (q.pay d - q.pay c) (q.pay c+R*q.width id - q.pay y)) :=
    ((Price.pay_continuous d).sub (Price.pay_continuous c)).max
      (((Price.pay_continuous c).add (continuous_const.mul width_cont)).sub
        (Price.pay_continuous y))
  obtain ⟨x,z,eq,mono,big⟩ := penalty p ruler (by rwa [ruler_pay])
    ((compact_slice (p.width id)).diff opn)
    (fun _ h => by rw [ruler_pay,ruler_pay]; exact h.1) (fun h => h.2 pin) cont
  refine ⟨d*x*x,c*x*z,y*z*z, ?_,BoundaryBound.all pos (fun q norm => ?_)⟩
  · simp only [p.pay_mul,eq]
    linarith only [gap]
  · by_cases h:q ∈ N
    · obtain ⟨mem,low,high⟩ := sub h
      left
      have e:q.scale 1 zero_le_one = q := by refine Price.ext fun _ => ?_; simp
      refine ⟨1,zero_lt_one,by rwa [e], ?_, ?_⟩
      · simp only [q.pay_mul,one_mul]
        linarith only [low,mono q]
      · simp only [q.pay_mul,one_mul]
        linarith only [high,mono q]
    · obtain ⟨low,high⟩ := max_le_iff.mp (big q ⟨norm,h⟩)
      right
      simp only [q.pay_mul]
      exact ⟨by linarith only [low],by linarith only [high]⟩
end
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor TensorPrice _root_.OAI.Transcendence.Schanuel.Cube
open scoped Classical
variable {K S B:Type} [Field K]
private lemma bond_sparse [NumberField K] (r:Raw K S)
    (ind : ∀ x,r.val x = 0 ∨ r.val x = 1) {n:ℕ}
    (sp:(Function.support r.val).ncard ≤ 2^n)
    {I:Type*} (P:WeightedPrices K S I) :
    PowerBound P r.obj n (fun i => P.price i r.obj) := by
  let := Fintype.ofFinite r.X
  have solid:IntegralEntries r.val := by
    intro x
    rcases ind x with h | h
    · rw [h]; exact isIntegral_zero
    · rw [h]; exact isIntegral_one
  refine PowerBound.of_fits (L:=r.lay) solid ?_
  intro t
  cases t with
  | none =>
    exact fun x => (DyadicBound.of_int (solid x)).mono (by positivity)
  | some σ =>
    rw [Set.ncard_eq_toFinset_card] at sp
    let s := (Function.support r.val).toFinite.toFinset
    calc
      ∑ x, ‖σ (r.val x)‖ ^ 2
        = ∑ x ∈ s, ‖σ (r.val x)‖ ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
          intro x _ hx
          simp [s] at hx
          simp [hx]
      _ ≤ ∑ _x ∈ s,(1:ℝ) := Finset.sum_le_sum (fun x _ => by
        rcases ind x with h|h <;> simp [h])
      _ ≤ (2:ℝ)^(n:ℝ) := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_one,Real.rpow_natCast]
        exact_mod_cast sp
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))
private def grid (d:Device K S B) (z:Obj K S) : Obj K (B ⊕ d.X) :=
  d.scaffold.obj * ∏ i,d.place i z
private lemma placed {d:Device K S B} {z:Obj K S} (hz:z ≠ 0) (i) :
    d.place i z ≠ 0 := by simpa [Device.place] using hz
private lemma grid_live (d:Device K S B) {z:Obj K S} (hz:z ≠ 0) :
    grid d z ≠ 0 :=
  mul_ne_zero d.live (Finset.prod_ne_zero_iff.mpr fun i _ => placed hz i)
private lemma grid_price (d:Device K S B) {z:Obj K S} (hz:z ≠ 0)
    (q:Price K (B ⊕ d.X)) :
    q (grid d z) = q d.scaffold.obj + ∑ i,q (d.place i z) := by
  have live := grid_live d hz
  unfold grid at *
  rw [q.mul d.live (right_ne_zero_of_mul live),
    q.prod _ _ (fun i _ => placed hz i)]
section Square
variable {H:Price K Plane} {w:Outline H} {s:S → Plane}
  {z:Obj K S} {L:Finset (Obj K S)} {d:Device K S w.B}
  {D C Y:Menu K w.B}
private lemma lower (h:Good w s z L d) (hz:z ≠ 0)
    (q:Price K (w.B ⊕ d.X))
    (off:BoundaryBound w.U (w.β+H.pull s z) w.C D C Y (q.pull Sum.inl)) :
    d.J*((q.pull Sum.inl).pay D - (q.pull Sum.inl).pay C) ≤
      q (grid d z) := by
  rcases off with ⟨t,ht,mem,low,_⟩ | ⟨low,_⟩
  · have g := h.lower (q.scale t ht.le) mem
    rw [← grid_price d hz,q.scale_apply] at g
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [low]) (Nat.cast_nonneg _)).trans g
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr low)).trans (q.nonneg _)
private lemma rates {I:Type} [Fintype I] {N J:ℕ}
    (card:Fintype.card I = N*J) (npos:0 < N)
    {t:ℝ} (ht:0 < t)
    {e:I → ℝ} (he:(∑ i,e i) ≤ (N:ℝ)*J)
    (x:ℝ) :
    t * ∑ i,(t⁻¹*(N:ℝ)⁻¹*(x - 20)+2*(t⁻¹*(N:ℝ)⁻¹*e i)) ≤
      J*(x - 18) := by
  have np:(0:ℝ) < N := by positivity
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,card,
    nsmul_eq_mul,Nat.cast_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ t*((N:ℝ)*J*(t⁻¹*(N:ℝ)⁻¹*(x - 20)) +
        2*(t⁻¹*(N:ℝ)⁻¹*(N*J))) := by gcongr
    _ = _ := by
      rw [show (N:ℝ)*J*(t⁻¹*(N:ℝ)⁻¹*(x - 20)) +
          2*(t⁻¹*(N:ℝ)⁻¹*(N*J)) =
          t⁻¹*((N:ℝ)*(N:ℝ)⁻¹*(J*(x - 18))) by ring,
        mul_inv_cancel₀ np.ne',one_mul,mul_inv_cancel_left₀ ht.ne']
private lemma upper (h:Good w s z L d)
    [Finite B] (f:w.B → B) (p:Price K B)
    (off:BoundaryBound w.U (w.β+H.pull s z) w.C D C Y (p.pull f)) :
    ∃ (q':Price K (B ⊕ d.X)) (scale:ℝ) (err:d.Tile → ℝ),
      q'.pull Sum.inl = p ∧ 0 ≤ scale ∧
      let q := q'.pull (Sum.map f id)
      (∀ i, ∀ x ∈ L,q (d.place i x) ≤ scale*H.pull s x+err i) ∧
      q d.scaffold.obj +
        ∑ i,(scale*(H.pull s z - 20)+2*err i) ≤
          d.J*((p.pull f).pay Y - (p.pull f).pay C) := by
  have jp:(0:ℝ) ≤ d.J := Nat.cast_nonneg _
  rcases off with ⟨t,ht,mem,_,yield⟩ | ⟨_,yield⟩
  · obtain ⟨q',ext,sp,e,_,he,low⟩ := h.upper f (p.scale t ht.le) mem
    let q := q'.pull (Sum.map f id)
    refine ⟨q'.scale t⁻¹ (by positivity),t⁻¹*(d.N:ℝ)⁻¹,
      (fun i => t⁻¹*(d.N:ℝ)⁻¹*e i), ?_,by positivity, ?_⟩
    · change (q'.pull Sum.inl).scale t⁻¹ (by positivity) = p
      rw [ext]
      refine Price.ext fun _ => ?_
      rw [Price.scale_apply,Price.scale_apply,inv_mul_cancel_left₀ ht.ne']
    dsimp only
    constructor
    · intro i x hx
      change t⁻¹*q (d.place i x) ≤ _
      rw [← mul_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((le_inv_mul_iff₀ (by exact_mod_cast d.Npos)).mpr (low i x hx))
        (by positivity)
    · change t⁻¹*q d.scaffold.obj+_ ≤ _
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_add,mul_inv_cancel_left₀ ht.ne']
      refine (add_le_add sp (rates d.card d.Npos ht he _)).trans ?_
      rw [← mul_add,mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp
  · obtain ⟨q',ext,sp,low⟩ := h.rough f p
    refine ⟨q',0,(fun _ => 0),ext,le_rfl, ?_⟩
    dsimp only
    refine ⟨fun i x _ => by rw [low,zero_mul,add_zero], ?_⟩
    simp only [zero_mul,mul_zero,add_zero,Finset.sum_const_zero]
    rw [Price.width_pull,Function.comp_id] at yield
    refine sp.trans ?_
    rw [mul_comm (w.C:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp
end Square
variable [NumberField K]
variable {H:Price K Plane} {w:Outline H} {s:S → Plane}
  {D C Y:Menu K w.B}
private lemma grid_finance (sale:PriceDefect (H.pull s))
    (supply : ∀ t:ℕ, ∃ d,t ≤ d.N ∧ Good w s sale.tile sale.tests d)
    (off : ∀ p,BoundaryBound w.U (w.β+H.pull s sale.tile) w.C D C Y p)
    [Finite B] (f:w.B → B) :
    Finance (Menu.map f D) (Menu.map f Y) := by
  apply Finance.credit (Menu.map f C)
  intro a
  obtain ⟨n,hn⟩ := exists_nat_gt ((w.C:ℝ) - a)
  obtain ⟨d,nd,h⟩ := supply n
  have ha:(w.C:ℝ) - d.N ≤ a :=
    sub_le_comm.mp (hn.le.trans (Nat.cast_le.mpr nd))
  let F := Sum.map f (id:d.X → d.X)
  choose q scale err ext nn track hi using
    fun p => upper h f p (off (p.pull f))
  let P:WeightedPrices K (B ⊕ d.X) (Price K B) :=
    ⟨q,(fun p => scale p*sale.slope),
      fun p => mul_nonneg (nn p) sale.nonneg⟩
  have live:Obj.map F (grid d sale.tile) ≠ 0 := by
    simpa using grid_live d sale.live
  refine ⟨d.J,d.Jpos,_,inferInstance,Sum.inl,Sum.inl_injective,P,ext,
    Menu.single _ live,UniformBound.singleton ?_,fun q' => ?_⟩
  · have tiles (i:d.Tile) :
        PowerBound P (Obj.map F (d.place i sale.tile)) (-1)
          (fun p => scale p*(H.pull s sale.tile - 20)+2*err p i) := by
      rw [Device.place,Obj.map_map]
      apply sale.bond _ P scale (fun p => err p i) nn (fun _ => rfl)
      intro p x hx
      rw [← Obj.map_map]
      exact track p i x hx
    have scaf:PowerBound P (Obj.map F d.scaffold.obj) ↑(w.C*d.J:ℕ)
        (fun p => (P.price p) (Obj.map F d.scaffold.obj)) :=
      bond_sparse (d.scaffold.map F) d.indicator h.sparse P
    rw [grid,map_mul,map_prod]
    refine (scaf.mul (PowerBound.prod _ _ _ _ (fun i _ => tiles i))).mono ?_ (fun p => ?_)
    · rw [Finset.sum_const,Finset.card_univ,d.card,nsmul_eq_mul,
        Nat.cast_mul,Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d.J)]
    · dsimp only
      rw [← p.pay_pull, ← p.pay_pull]
      exact hi p
  · dsimp only
    rw [q'.pay_single, ← Price.pay_pull, ← Price.pay_pull]
    have eq:(q'.pull Sum.inl).pull f = (q'.pull F).pull Sum.inl := by
      rw [← q'.pull_comp, ← q'.pull_comp]
      rfl
    rw [eq]
    exact lower h sale.live (q'.pull F) (off _)
lemma fence_square [Fact Laws] (H:Price K Plane) (metric:H.d = dist)
    (sq:Square H) [Finite S] [Nonempty S] (s:S → Plane) :
    FiniteObstruction K S (H.pull s) := by
  apply fence_of_no_discount
  intro sale
  obtain ⟨w,supply⟩ := sq s sale.tile sale.tests
  obtain ⟨a,b,unit⟩ := w.unit
  have one:(H.pull w.b).d a b = 1 := by rw [H.d_pull,metric,unit]
  obtain ⟨D,C,Y,gap,off⟩ := coupons _ one w.nhds
    (add_nonneg w.nonneg ((H.pull s).nonneg sale.tile)) w.C
  apply gap.not_ge
  apply Price.pay_tx
  apply Finance.tx
  intro T _ _ f
  exact grid_finance sale supply off f
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.TensorHeight
lemma HeightObstruction.of_estimates:TensorPrice.Laws → Cube.Amplification → HeightObstruction := by
  intro laws cube
  have:Fact TensorPrice.Laws := ⟨laws⟩
  obtain ⟨H,metric,square,v,tight,conic,eq⟩ := cube ℚ (Rat.castHom ℂ)
  exact ⟨v,tight,conic,height_of_fence H v eq (fence_plane H
    (fun f => fence_square H metric square f))⟩
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence.Schanuel.Cube
open Finset
open scoped Classical BigOperators
abbrev Vec := EuclideanSpace ℝ (Fin 2)
def grid (ι:Type) [Fintype ι] (n:ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range n
def box (ι:Type) [Fintype ι] (n:ℕ) : Finset (ι → ℕ) := grid ι (n+1)
def step {ι:Type} (i:ι) (k:ℕ) : ι → ℕ := fun j => if j = i then k else 0
variable {ι:Type}
@[simp] lemma step_self (i:ι) (k:ℕ) : step i k i = k := if_pos rfl
lemma step_of_ne {j i:ι} (h:j ≠ i) (k:ℕ) : step i k j = 0 := if_neg h
lemma step_le (i:ι) (k:ℕ) (j:ι) : step i k j ≤ k := by
  unfold step; split <;> simp
lemma step_add (i:ι) (k l:ℕ) : step i (k+l) = step i k+step i l := by
  ext j
  by_cases h:j = i <;> simp [step,h]
section
variable [Fintype ι] {m n:ℕ} {x y:ι → ℕ}
lemma mem_grid:x ∈ grid ι n ↔ ∀ i,x i < n := by simp [grid]
lemma mem_box:x ∈ box ι n ↔ ∀ i,x i ≤ n := by simp [box,mem_grid]
lemma zero_grid (hn:0 < n) : (0:ι → ℕ) ∈ grid ι n := mem_grid.mpr fun _ => hn
lemma grid_nonempty (hn:0 < n) : (grid ι n).Nonempty := ⟨0,zero_grid hn⟩
lemma zero_box (n:ℕ) : (0:ι → ℕ) ∈ box ι n := zero_grid n.succ_pos
lemma card_grid (ι:Type) [Fintype ι] (n:ℕ) :
    #(grid ι n) = n^Fintype.card ι := by simp [grid]
lemma grid_box (hx:x ∈ grid ι n) : x ∈ box ι n :=
  mem_box.mpr fun i => (mem_grid.mp hx i).le
lemma grid_unit_step (hx:x ∈ grid ι n) (i:ι) : x+step i 1 ∈ box ι n :=
  mem_box.mpr fun j => (Nat.add_le_add_left (step_le i 1 j) _).trans (mem_grid.mp hx j)
lemma box_add (hx:x ∈ box ι m) (hy:y ∈ box ι n) : x+y ∈ box ι (m+n) :=
  mem_box.mpr fun i => Nat.add_le_add (mem_box.mp hx i) (mem_box.mp hy i)
section Telescoping
open Function
lemma expect_reset (hn:0 < n) (f:(ι → ℕ) → ℝ) (i:ι) :
    (𝔼 x ∈ grid ι n,f x) = 𝔼 x ∈ grid ι n,𝔼 k ∈ range n,f (update x i k) := by
  symm
  let σ:(ι → ℕ) × ℕ → _ := fun ⟨x,k⟩ => (update x i k,x i)
  let t := grid ι n ×ˢ range n
  have inv : ∀ a ∈ t,σ (σ a) = a := by
    rintro ⟨x,k⟩ -
    simp [σ]
  have mem : ∀ a ∈ t,σ a ∈ t := by
    simp only [σ,t,Prod.forall,mem_product,mem_grid,mem_range]
    rintro x k ⟨hx,hk⟩
    refine ⟨fun j => ?_,hx _⟩
    by_cases h:j = i
    · simpa [h]
    rw [update_of_ne h]; exact hx j
  rw [← expect_product']
  refine (expect_nbij' (g := fun p => f p.1) σ σ mem mem inv inv (fun _ _ => rfl)).trans ?_
  simp [t,expect_product,expect_const (nonempty_range_iff.mpr hn.ne')]
lemma expect_derivative_bound (hm:0 < m) (hn:n ≤ 2*m) (i:ι)
    {f:(ι → ℕ) → ℝ} {C:ℝ} (hf : ∀ x ∈ box ι m, |f x| ≤ C) :
    |𝔼 x ∈ grid ι m,(n:ℝ)*(f x - f (x+step i 1))| ≤ 4*C := by
  have hc := (abs_nonneg _).trans (hf 0 (zero_box _))
  rw [expect_reset hm _ i]
  refine (abs_expect_le ..).trans (expect_le (grid_nonempty hm) fun x hx => ?_)
  have e (k:ℕ) : update x i k+step i 1 = update x i (k+1) := by
    ext j
    by_cases h:j = i
    · simp [h]
    simp [update_of_ne h,step_of_ne h]
  rw [← mul_expect,expect_eq_sum_div_card,card_range]
  simp_rw [e]
  rw [sum_range_sub' (fun k => f (update x i k))]
  have hx' (k:ℕ) (hk:k ≤ m) : update x i k ∈ box ι m := by
    apply mem_box.mpr
    intro j
    by_cases h:j = i
    · simpa [h]
    rw [update_of_ne h]
    exact (mem_grid.mp hx _).le
  rw [← mul_div_assoc,abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*m:ℝ)*(C+C) :=
      mul_le_mul (by exact_mod_cast hn)
        ((abs_sub ..).trans (add_le_add (hf _ (hx' _ (by omega))) (hf _ (hx' _ le_rfl))))
        (by positivity) (by positivity)
    _ = _ := by ring
end Telescoping
section Positions
variable (v:ι → Vec)
def pos (n:ℕ) (x:ι → ℕ) : Vec := ∑ i,((x i:ℝ)/n) • v i
def extent:ℝ := ∑ i, ‖v i‖
lemma extent_nonneg:0 ≤ extent v := sum_nonneg fun _ _ => norm_nonneg _
lemma pos_add (n:ℕ) (x y:ι → ℕ) : pos v n (x+y) = pos v n x+pos v n y := by
  simp [pos,add_div,add_smul,sum_add_distrib]
lemma pos_step (n:ℕ) (i:ι) (k:ℕ) :
    pos v n (step i k) = ((k:ℝ)/n) • v i := by
  unfold pos
  rw [sum_eq_single i]
  · rw [step_self]
  · intro j _ h
    simp [step_of_ne h]
  · simp
lemma dist_pos_step (n:ℕ) (x:ι → ℕ) (i:ι) (k:ℕ) :
    dist (pos v n x) (pos v n (x+step i k)) = ((k:ℝ)/n) * ‖v i‖ := by
  rw [dist_comm,pos_add,dist_eq_norm,add_sub_cancel_left,pos_step,
    norm_smul,Real.norm_of_nonneg (by positivity)]
lemma norm_pos (hx:x ∈ box ι m) (n:ℕ) :
    ‖pos v n x‖ ≤ ((m:ℝ)/n)*extent v := by
  refine (norm_sum_le ..).trans ?_
  rw [extent,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  gcongr
  exact mem_box.mp hx i
lemma norm_pos_self (hn:0 < n) (hx:x ∈ box ι n) : ‖pos v n x‖ ≤ extent v := by
  simpa [show (n:ℝ) ≠ 0 by positivity] using norm_pos v hx n
lemma dist_pos_add (x:ι → ℕ) (hy:y ∈ box ι m) (n:ℕ) :
    dist (pos v n x) (pos v n (x+y)) ≤ ((m:ℝ)/n)*extent v := by
  rw [dist_comm,pos_add,dist_eq_norm,add_sub_cancel_left]
  exact norm_pos v hy n
end Positions
section Cells
variable {b:ℕ}
def cell (b:ℕ) (x:ι → ℕ) : ι → ℕ := fun i => x i/b
lemma cell_box (hb:0 < b) (hx:x ∈ box ι (n*b)) : cell b x ∈ box ι n :=
  mem_box.mpr fun i => (Nat.div_le_div_right (mem_box.mp hx i)).trans (Nat.mul_div_cancel _ hb).le
end Cells
end
section
variable {m n:ℕ} {x y:ι → ℕ}
section Cells
variable {b:ℕ}
lemma cell_step (hb:0 < b) (x:ι → ℕ) (i:ι) (l:ℕ) :
    cell b (x+step i (l*b)) = cell b x+step i l := by
  ext j
  by_cases h:j = i
  · simp [cell,h,Nat.add_mul_div_right _ _ hb]
  · simp [cell,step_of_ne h]
end Cells
end
section
variable [Fintype ι] {m n:ℕ} {x y:ι → ℕ}
section Cells
variable {b:ℕ}
lemma cell_add (hb:0 < b) (x:ι → ℕ) (hy:y ∈ box ι b) :
    ∃ z ∈ box ι 1,cell b (x+y) = cell b x+z := by
  have h (i) : cell b x i ≤ cell b (x+y) i := Nat.div_le_div_right (Nat.le_add_right ..)
  refine ⟨cell b (x+y) - cell b x,mem_box.mpr (fun i => ?_), ?_⟩
  · have:cell b (x+y) i ≤ cell b x i+1 := by
      calc
        _ ≤ (x i+b)/b := Nat.div_le_div_right (Nat.add_le_add_left (mem_box.mp hy i) _)
        _ = _ := Nat.add_div_right _ hb
    simp only [Pi.sub_apply]; omega
  · ext i; exact (Nat.add_sub_of_le (h i)).symm
lemma cell_dist (hb:0 < b) (v:ι → Vec) (n:ℕ) (x:ι → ℕ) :
    dist (pos v n (cell b x)) (pos v (n*b) x) ≤ (n:ℝ)⁻¹*extent v := by
  let y:ι → ℕ := fun i => cell b x i*b
  let z:ι → ℕ := fun i => x i % b
  have py:pos v n (cell b x) = pos v (n*b) y := by
    simp [pos,y,mul_div_mul_right _ _ (show (b:ℝ) ≠ 0 by positivity)]
  have hz:z ∈ box ι b := mem_box.mpr fun _ => (Nat.mod_lt _ hb).le
  have e:y+z = x := by
    ext i
    change (x i/b)*b+_ = _
    rw [Nat.mul_comm]
    exact Nat.div_add_mod ..
  rw [py]
  have := dist_pos_add v y hz (n*b)
  rw [e,Nat.cast_mul,div_mul_eq_div_div_swap,div_self (by positivity),one_div] at this
  exact this
end Cells
structure Batch where
  n:ℕ
  pow : ∃ k:ℕ,n = 2^k
  two_le:2 ≤ n
variable (r b:Batch)
def Batch.h:ℝ := (r.n:ℝ)⁻¹
def Batch.side:ℕ := r.n*r.n
def N:ℕ := r.side*b.n
def L:ℕ := r.n*b.n
def core:ℕ := N r b - L r b
lemma Batch.pos:0 < r.n := by have := r.two_le; omega
lemma Batch.pos_real:0 < (r.n:ℝ) := Nat.cast_pos.mpr r.pos
lemma Batch.one_le:1 ≤ (r.n:ℝ) := by exact_mod_cast r.pos
lemma Batch.hpos:0 < r.h := inv_pos.mpr r.pos_real
lemma Batch.h_le:r.h ≤ 1 := inv_le_one_of_one_le₀ r.one_le
lemma Batch.side_pos:0 < r.side := Nat.mul_pos r.pos r.pos
lemma Batch.inv_side:(r.side:ℝ)⁻¹ = r.h^2 := by simp [Batch.side,Batch.h,sq]
lemma Batch.n_mul_h:(r.n:ℝ)*r.h = 1 := mul_inv_cancel₀ r.pos_real.ne'
lemma N_pos:0 < N r b := Nat.mul_pos r.side_pos b.pos
lemma L_pow : ∃ k:ℕ,L r b = 2^k := by
  obtain ⟨i,hi⟩ := r.pow
  obtain ⟨j,hj⟩ := b.pow
  exact ⟨i+j,by rw [L,hi,hj,pow_add]⟩
lemma L_pos:0 < L r b := Nat.mul_pos r.pos b.pos
lemma n_le_N:b.n ≤ N r b := Nat.le_mul_of_pos_left _ r.side_pos
lemma twice_L_le:2*L r b ≤ N r b := by
  rw [L,N,Batch.side,mul_assoc]
  exact Nat.mul_le_mul_right _ r.two_le
lemma core_le:core r b ≤ N r b := Nat.sub_le ..
lemma core_twice:N r b ≤ 2*core r b := by
  have := twice_L_le r b
  unfold core
  omega
lemma core_L:core r b+L r b = N r b := by
  have := twice_L_le r b
  unfold core; omega
lemma L_div_N:(L r b:ℝ)/(N r b) = r.h := by
  have hn:N r b = r.n*L r b := mul_assoc ..
  rw [hn,Nat.cast_mul,div_mul_eq_div_div_swap,
    div_self (by exact_mod_cast (L_pos r b).ne'),one_div]
  rfl
lemma cell_div_N:(b.n:ℝ)/(N r b) = r.h^2 := by
  rw [N,Nat.cast_mul,div_mul_eq_div_div_swap,
    div_self b.pos_real.ne',one_div,r.inv_side]
lemma core_div_N:(core r b:ℝ)/(N r b) = 1-r.h := by
  apply eq_sub_of_add_eq
  rw [← L_div_N r b, ← add_div, ← Nat.cast_add,core_L,
    div_self (by exact_mod_cast (N_pos r b).ne')]
def Batch.of (k:ℕ) : Batch where
  n := 2^(k+1)
  pow := ⟨k+1,rfl⟩
  two_le := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)
lemma Batch.exists_ge (k:ℕ) : ∃ b:Batch,k ≤ b.n :=
  ⟨of k,le_trans (Nat.le_succ _) (Nat.lt_two_pow_self).le⟩
open Filter Topology
lemma Batch.tendsto_h:Tendsto (fun k => (of k).h) atTop (𝓝 0) := by
  unfold h
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id)
    (fun k => le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le) tendsto_id)
abbrev BP (ι:Type) [Fintype ι] (n:ℕ) := ↥(box ι n)
def boxZero:BP ι n := ⟨0,zero_box _⟩
instance boxPointNonempty:Nonempty ↥(box ι n) := ⟨boxZero⟩
def clip (n:ℕ) (x:ι → ℕ) : BP ι n :=
  if h:x ∈ box ι n then ⟨x,h⟩ else boxZero
lemma val_clip (hx:x ∈ box ι n) : (clip n x).val = x := by simp [clip,hx]
@[simp] lemma clip_val (x:BP ι n) : clip n x.val = x :=
  Subtype.ext (val_clip x.property)
variable (ι)
abbrev Cell (r:Batch) := BP ι r.side
abbrev Corner := BP ι 1
abbrev Boundary (r:Batch) := BP ι (r.side+1) ⊕ Option ι
abbrev Hidden (r b:Batch) := BP ι (N r b)
abbrev Tile (r b:Batch) := ↥(grid ι (N r b))
abbrev Sites (r b:Batch) := Boundary ι r ⊕ Hidden ι r b
variable {ι}
def anchor (x:ι → ℕ) : Boundary ι r := .inl (clip _ x)
def far (i:ι) : Boundary ι r := .inr (some i)
def refPos (v:ι → Vec) : Boundary ι r → Vec
  | .inl x => pos v r.side x.val
  | .inr (some i) => (r.n:ℝ) • v i
  | .inr none => EuclideanSpace.single 0 1
variable {r b}
lemma ref_anchor (v:ι → Vec) (hx:x ∈ box ι (r.side+1)) :
    refPos r v (anchor r x) = pos v r.side x := by
  simp [anchor,refPos,val_clip hx]
lemma ref_unit (r) (v:ι → Vec) :
    dist (refPos r v (anchor r 0)) (refPos r v (.inr none)) = 1 := by
  rw [ref_anchor _ (zero_box ..)]
  simp [pos,refPos]
def pins (c:Cell ι r) (z:Corner ι) : Boundary ι r :=
  anchor r (c.val+z.val)
lemma pins_zero (c:Cell ι r) : pins c boxZero = anchor r c.val := by
  simp [pins,boxZero]
lemma pins_mem (c:Cell ι r) (z:Corner ι) :
    c.val+z.val ∈ box ι (r.side+1) := box_add c.property z.property
lemma cell_plus (c:Cell ι r) : c.val ∈ box ι (r.side+1) :=
  mem_box.mpr fun i => Nat.le_succ_of_le (mem_box.mp c.property i)
lemma ref_pins (v:ι → Vec) (c:Cell ι r) (z:Corner ι) :
    dist (refPos r v (anchor r c.val)) (refPos r v (pins c z)) ≤ r.h^2*extent v := by
  rw [ref_anchor _ (cell_plus c),pins,ref_anchor _ (pins_mem c z), ← r.inv_side]
  simpa only [Nat.cast_one,one_div] using dist_pos_add v c.val z.property r.side
abbrev Posts (b:Batch) (c:Cell ι r) :=
  Corner ι ⊕ {x:Hidden ι r b // cell b.n x.val = c.val}
def span (b) (c:Cell ι r) : Posts b c → Sites ι r b
  | .inl z => .inl (pins c z)
  | .inr x => .inr x.val
def place (x:Tile ι r b) (i:ι) : Hidden ι r b :=
  ⟨x.val+step i 1,grid_unit_step x.property i⟩
end
end OAI.Transcendence.Schanuel.Cube
namespace OAI.Transcendence.Schanuel.Cube
open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval
section
variable {ι:Type} [Fintype ι]
structure Frame (v:ι → Vec) (r b:Batch) (t:ℝ) (X:Type) [MetricSpace X] where
  m:ℕ
  m_le:m ≤ N r b
  twice:N r b ≤ 2*m
  g:(ι → ℕ) → X
  F:ι → X
  tol:r.h ≤ t
  axis : ∀ x ∈ grid ι m, ∀ i,
    (N r b:ℝ)*dist (g x) (g (x+step i 1)) ≤ ‖v i‖ + t
  geo : ∀ x ∈ box ι m, ∀ i,
    |dist (g x) (F i) - dist (pos v (N r b) x) ((r.n:ℝ) • v i)| ≤ t
  span : ∀ i j,r.h*dist (F i) (F j) ≤ dist (v i) (v j)+t
namespace Frame
variable {v:ι → Vec} {r b:Batch} {t:ℝ} {X:Type} [MetricSpace X]
variable (D:Frame v r b t X) {x:ι → ℕ} (i j:ι)
lemma tol_pos (D:Frame v r b t X) : 0 < t := r.hpos.trans_le D.tol
lemma m_pos:0 < D.m := by
  have := D.twice
  have := N_pos r b
  omega
def reach (v:ι → Vec) (i:ι) (t:ℝ) : ℝ :=
  ‖v i‖ + t*extent v+t*t
def err (v:ι → Vec) (i:ι) (t:ℝ) : ℝ :=
  t*(reach v i t+reach v i t)+t*(extent v)^2
def pot (i:ι) (x:ι → ℕ) : ℝ :=
  r.h*dist (D.g x) (D.F i)^2
def trend (v:ι → Vec) (r b:Batch) (i:ι) (x:ι → ℕ) : ℝ :=
  r.h * ‖(r.n:ℝ) • v i‖^2 - 2*⟪pos v (N r b) x,v i⟫
lemma reach_and_pot (hx:x ∈ box ι D.m) :
    r.h*dist (D.g x) (D.F i) ≤ reach v i t ∧
    |D.pot i x - trend v r b i x| ≤ err v i t := by
  let u := pos v (N r b) x
  let a := dist u ((r.n:ℝ) • v i)
  let d := dist (D.g x) (D.F i)
  have ha:0 ≤ a := dist_nonneg
  have hd:0 ≤ d := dist_nonneg
  have ht := D.tol_pos
  have hr := r.hpos
  have diff : |d - a| ≤ t := D.geo _ hx i
  have hu : ‖u‖ ≤ extent v :=
    norm_pos_self v (N_pos ..) (mem_box.mpr fun k => (mem_box.mp hx k).trans D.m_le)
  have ha':r.h*a ≤ ‖v i‖ + t*extent v := by
    have h:a ≤ ‖u‖ + r.n * ‖v i‖ := by
      rw [← Real.norm_of_nonneg (show 0 ≤ (r.n:ℝ) from r.pos_real.le), ← norm_smul]
      exact dist_le_norm_add_norm ..
    have e:r.h * ‖u‖ ≤ t*extent v :=
      mul_le_mul D.tol hu (norm_nonneg _) ht.le
    linear_combination e+r.h*h + ‖v i‖ * r.n_mul_h
  have ha'':r.h*a ≤ reach v i t :=
    ha'.trans (le_add_of_nonneg_right (by positivity))
  have hd':r.h*d ≤ reach v i t := by
    have e:r.h*(d-a) ≤ t*t :=
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) diff) hr.le).trans
        (mul_le_mul_of_nonneg_right D.tol ht.le)
    unfold reach
    linear_combination e+ha'
  refine ⟨hd', ?_⟩
  refine (abs_sub_le _ (r.h*a^2) _).trans (add_le_add ?_ ?_)
  · change |r.h*d^2 - _| ≤ _
    rw [show r.h*d^2 - r.h*a^2 = (d-a)*(r.h*d+r.h*a) by ring,
      abs_mul,abs_of_nonneg (show 0 ≤ r.h*d+r.h*a by positivity)]
    exact mul_le_mul diff (add_le_add hd' ha'') (by positivity) ht.le
  · have e:r.h*a^2 - trend v r b i x = r.h * ‖u‖^2 := by
      unfold a trend
      rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_right]
      linear_combination -2 * ⟪u,v i⟫ * r.n_mul_h
    rw [e,abs_of_nonneg (by positivity)]
    exact mul_le_mul D.tol (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity) ht.le
def progress (i j:ι) (x:ι → ℕ) : ℝ :=
  N r b*(D.pot j x - D.pot j (x+step i 1))
lemma mean_progress :
    |(𝔼 x ∈ grid ι D.m,D.progress i j x) - 2*⟪v i,v j⟫| ≤ 4*err v j t := by
  rw [← expect_const (grid_nonempty (ι:=ι) D.m_pos) (2*_), ← expect_sub_distrib]
  refine Eq.trans_le ?_ (expect_derivative_bound D.m_pos D.twice i
    (f := fun x => D.pot j x - trend v r b j x)
    (fun _ hx => (D.reach_and_pot _ hx).2))
  congr 1
  apply expect_congr rfl
  intro x _
  unfold progress trend
  rw [pos_add,pos_step,inner_add_left,real_inner_smul_left,Nat.cast_one]
  have hN:(N r b:ℝ) ≠ 0 := by exact_mod_cast (N_pos ..).ne'
  linear_combination 2 * ⟪v i,v j⟫ * (mul_inv_cancel₀ hN)
def time (r b:Batch) : I :=
  ⟨r.h/N r b,by
    have hp:(1:ℝ) ≤ N r b := by exact_mod_cast N_pos r b
    exact ⟨div_nonneg r.hpos.le (by positivity),
      div_le_one_of_le₀ (r.h_le.trans hp) (by positivity)⟩⟩
lemma n_mul_time (r b:Batch) : N r b*((time r b):ℝ) = r.h :=
  mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')
section
variable [Fact (Space X)]
def y (x:ι → ℕ) (i:ι) : X := chord (D.g x) (D.F i) (time r b)
def loss (x:ι → ℕ) (i:ι) : ℝ :=
  N r b*dist (D.g (x+step i 1)) (D.y x i)
lemma loss_nonneg (x:ι → ℕ) (i:ι) : 0 ≤ D.loss x i := by unfold loss; positivity
def pair (x:ι → ℕ) (i j:ι) : ℝ :=
  N r b*dist (D.y x i) (D.y x j)
lemma pair_nonneg (x:ι → ℕ) (i j:ι) : 0 ≤ D.pair x i j := by unfold pair; positivity
lemma pair_le (x:ι → ℕ) (i j:ι) :
    D.pair x i j ≤ dist (v i) (v j)+t := by
  apply le_trans _ (D.span ..)
  rw [← n_mul_time r b,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dist_chord_tip ..) (by positivity)
lemma loss_step (hx:x ∈ grid ι D.m) :
    D.loss x i^2+D.progress i i x ≤ (‖v i‖ + t)^2+(reach v i t)^2 := by
  have ha := pow_le_pow_left₀ (by positivity) (D.axis _ hx i) 2
  rw [dist_comm] at ha
  have hr := (D.reach_and_pot i (grid_box hx)).1
  rw [← n_mul_time r b] at hr
  have ht := (time r b).property.1
  have hb := pow_le_pow_left₀ (by positivity) hr 2
  have hc:0 ≤ ((time r b):ℝ) *
      (N r b*dist (D.g (x+step i 1)) (D.g x))^2 := by positivity
  unfold loss y progress pot
  rw [← n_mul_time r b]
  linear_combination (N r b:ℝ)^2 *
    cn (D.g x) (D.F i) (time r b) (D.g (x+step i 1))+ha+hb+hc
def lossBound (v:ι → Vec) (i:ι) (t:ℝ) : ℝ :=
  Real.sqrt ((‖v i‖ + t)^2+(reach v i t)^2 - 2*‖v i‖^2+4*err v i t)
lemma loss_avg:(𝔼 x ∈ grid ι D.m,D.loss x i) ≤ lossBound v i t := by
  have ne := grid_nonempty (ι := ι) D.m_pos
  have h := expect_mul_sq_le_sq_mul_sq (grid ι D.m)
    (fun x => D.loss x i) (fun _ => 1)
  simp only [mul_one,one_pow,expect_const ne] at h
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  have hl := expect_le ne (fun x hx => D.loss_step i hx)
  rw [expect_add_distrib] at hl
  have hp := (abs_le.mp (D.mean_progress i i)).1
  rw [real_inner_self_eq_norm_sq] at hp
  linear_combination hl+hp
def skew (i j:ι) (x:ι → ℕ) : ℝ :=
  D.progress i i x+D.progress j j x - D.progress i j x - D.progress j i x
end
lemma skew_avg :
    2*dist (v i) (v j)^2 - 8*(err v i t+err v j t) ≤ 𝔼 x ∈ grid ι D.m,D.skew i j x := by
  simp only [skew,expect_sub_distrib,expect_add_distrib]
  rw [dist_eq_norm,norm_sub_sq_real]
  have ii := (abs_le.mp (D.mean_progress i i)).1
  have jj := (abs_le.mp (D.mean_progress j j)).1
  have ij := (abs_le.mp (D.mean_progress i j)).2
  have ji := (abs_le.mp (D.mean_progress j i)).2
  rw [real_inner_self_eq_norm_sq] at ii jj
  rw [real_inner_comm] at ji
  linear_combination ii+jj+ij+ji
section
variable [Fact (Space X)]
lemma skew_le (x:ι → ℕ) :
    D.skew i j x/2 ≤ (D.loss x i+D.pair x i j+D.loss x j)*(dist (v i) (v j)+t) := by
  let a := D.g (x+step i 1)
  let c := D.g (x+step j 1)
  have he:D.skew i j x/2 =
      N r b*r.h*cross a c (D.F i) (D.F j) := by
    unfold skew progress pot cross a c
    ring
  have ht := D.tol_pos
  have hr := r.hpos
  calc
    _ ≤ N r b*r.h*(dist a c*dist (D.F i) (D.F j)) :=
      he.trans_le (mul_le_mul_of_nonneg_left (cross_le ..) (by positivity))
    _ = (N r b*dist a c)*(r.h*dist (D.F i) (D.F j)) := by ring
    _ ≤ _ := by
      refine mul_le_mul ?_ (D.span ..) (by positivity) ?_
      · unfold loss pair
        simp only [← mul_add]
        exact mul_le_mul_of_nonneg_left
          ((dist_triangle_right a c (D.y x j)).trans
            (add_le_add_left (dist_triangle a (D.y x i) (D.y x j)) _)) (by positivity)
      · unfold loss pair; positivity
def pairBound (v:ι → Vec) (i j:ι) (t:ℝ) : ℝ :=
  let d := dist (v i) (v j)
  (d+t)^2 - d^2+2*t*(d+t)+2*(d+t)*(lossBound v i t+lossBound v j t) +
    8*(err v i t+err v j t)
lemma pair_avg :
    (𝔼 x ∈ grid ι D.m,(D.pair x i j - dist (v i) (v j))^2) ≤ pairBound v i j t := by
  have ht := D.tol_pos
  let d := dist (v i) (v j)
  have pt (x:ι → ℕ) (_:x ∈ grid ι D.m) :
      (D.pair x i j - d)^2+D.skew i j x ≤
      ((d+t)^2+d^2+2*t*(d+t))+2*(d+t)*(D.loss x i+D.loss x j) := by
    dsimp [d]
    have h := D.pair_le x i j
    linear_combination 2*D.skew_le i j x +
      pow_le_pow_left₀ (D.pair_nonneg ..) h 2+2*t*h
  have h := expect_le_expect pt
  rw [expect_add_distrib,expect_add_distrib,expect_const (grid_nonempty D.m_pos),
    ← mul_expect,expect_add_distrib] at h
  dsimp only [d] at h
  dsimp only [pairBound]
  linear_combination h+D.skew_avg i j +
    2*(dist (v i) (v j)+t)*D.loss_avg i+2*(dist (v i) (v j)+t)*D.loss_avg j
def bill (x:ι → ℕ) : ℝ :=
  (∑ i,D.loss x i) + ∑ i, ∑ j,(D.pair x i j - dist (v i) (v j))^2
lemma loss_le_bill (x:ι → ℕ) : (∑ i,D.loss x i) ≤ D.bill x := by
  unfold bill
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
lemma bill_nonneg (x:ι → ℕ) : 0 ≤ D.bill x :=
  (sum_nonneg fun _ _ => D.loss_nonneg ..).trans (D.loss_le_bill x)
lemma pair_le_bill (x:ι → ℕ) (i j:ι) :
    (D.pair x i j - dist (v i) (v j))^2 ≤ D.bill x := by
  unfold bill
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => D.loss_nonneg ..) ?_
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  exact single_le_sum (f := fun k => (D.pair x i k - dist (v i) (v k))^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
def billBound (v:ι → Vec) (t:ℝ) : ℝ :=
  (∑ i,lossBound v i t) + ∑ i, ∑ j,pairBound v i j t
lemma bill_avg:(𝔼 x ∈ grid ι D.m,D.bill x) ≤ billBound v t := by
  simp only [bill,expect_add_distrib,expect_sum_comm]
  exact add_le_add (sum_le_sum fun _ _ => D.loss_avg _)
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.pair_avg ..)
lemma continuous_billBound (v:ι → Vec) : Continuous (billBound v) := by
  unfold billBound pairBound lossBound err reach
  fun_prop
lemma billBound_zero (v:ι → Vec) : billBound v 0 = 0 := by
  have herr (i:ι) : err v i 0 = 0 := by simp [err]
  have hl (i:ι) : lossBound v i 0 = 0 := by
    unfold lossBound
    rw [herr]
    unfold reach
    convert Real.sqrt_zero using 1
    congr 1; ring
  simp [billBound,pairBound,herr,hl]
end
end Frame
section Regularize
section
variable {X:Type} [MetricSpace X] [Fact (Space X)]
abbrev Mesh (ι X:Type) := (ι → ℕ) → X
def mid (f g:Mesh ι X) : Mesh ι X :=
  fun x => chord (f x) (g x) halfTime
def Axis (m n:ℕ) (p:ι → ℝ) (h:ι → ℕ) (g:Mesh ι X) : Prop :=
  ∀ (i:ι) (x:ι → ℕ),(∀ j,(x+step i (h i)) j ≤ m+h j) →
    n*dist (g x) (g (x+step i (h i))) ≤ h i*p i
def Smooth (l:ℕ) (f g:Mesh ι X) : Prop :=
  ∀ P:Mesh ι X → Prop,(∀ y ∈ box ι l,P (fun x => f (x+y))) →
    (∀ u v,P u → P v → P (mid u v)) →
    P g
end
end Regularize
end
section
variable {ι:Type}
section Regularize
section
variable {X:Type} [MetricSpace X] [Fact (Space X)]
private lemma halve {m n:ℕ} {p:ι → ℝ} {h:ι → ℕ} (k:ι) {g:Mesh ι X}
    (hg:Axis m n p (h+step k (h k)) g) :
    Axis m n p h (mid g (fun x => g (x+step k (h k)))) := by
  intro i x hx
  let s := step k (h k)
  have bound (j) : (x+step i (h i)+s) j ≤ m+(h+s) j := by
    rw [Pi.add_apply,Pi.add_apply h, ← add_assoc]
    gcongr; exact hx j
  have hn:(0:ℝ) ≤ n := by positivity
  unfold mid
  by_cases hik:i = k
  · subst i
    rw [chord_halfTime_symm]
    refine (mul_le_mul_of_nonneg_left (dist_chord_tip ..) hn).trans ?_
    specialize hg k x
    rw [Pi.add_apply h _ k,step_self,step_add, ← add_assoc] at hg
    rw [coe_halfTime]
    specialize hg bound
    push_cast at hg
    linear_combination hg/2
  · specialize hg i
    simp only [Pi.add_apply h _ i,step_of_ne hik,add_zero] at hg
    refine (mul_le_mul_of_nonneg_left (dist_chord_le ..) hn).trans ?_
    have h0 := hg x (fun j => (Nat.le_add_right ..).trans (bound j))
    have h1 := hg (x+s)
    rw [add_right_comm] at h1
    rw [coe_halfTime]
    linear_combination h0/2+h1 bound /2
end
end Regularize
end
section
variable {ι:Type} [Fintype ι]
section Regularize
section
variable {X:Type} [MetricSpace X] [Fact (Space X)]
private lemma descent {l:ℕ} (hl : ∃ k:ℕ,l = 2^k) (P:(ι → ℕ) → Prop)
    (base:P (fun _ => l))
    (move : ∀ h i,P (h+step i (h i)) → P h) :
    P (fun _ => 1) := by
  obtain ⟨a,ha⟩ := hl
  have lp:0 < l := by rw [ha]; positivity
  by_contra bad
  let ok (h:ι → ℕ) := ∀ i, ∃ k:ℕ,h i*2^k = l
  let s := (box ι l).filter fun h => ok h ∧ ¬ P h
  have mem (h) : h ∈ s ↔ ok h ∧ ¬ P h := by
    rw [mem_filter,and_iff_right_iff_imp]
    intro hh
    refine mem_box.mpr fun i => ?_
    obtain ⟨k,e⟩ := hh.1 i
    exact e ▸ Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨h,hh,hmax⟩ := exists_maximal (s := s)
    ⟨fun _ => 1,(mem _).mpr ⟨fun i => ⟨a,by rw [one_mul,ha]⟩,bad⟩⟩
  obtain ⟨okh,nh⟩ := (mem _).mp hh
  obtain ⟨i,ne⟩ : ∃ i,h i ≠ l := by
    by_contra! e
    exact nh (funext e ▸ base)
  obtain ⟨_ | k,e⟩ := okh i
  · simp at e; contradiction
  let h' := h+step i (h i)
  have ok':ok h' := by
    intro j
    by_cases he:j = i
    · subst j
      refine ⟨k,(?_:_ = _).trans e⟩
      rw [show h' i = h i+h i by simp [h'],pow_succ]
      ring
    · simpa [h',step_of_ne he] using okh j
  have hle:h ≤ h' := fun _ => Nat.le_add_right ..
  have hh':h' ∈ s := (mem _).mpr ⟨ok',mt (move h i) nh⟩
  have hle' := hmax hh' hle i
  simp [h'] at hle'
  rw [hle',zero_mul] at e
  omega
lemma smooth {m n l:ℕ} {p:ι → ℝ} {f:Mesh ι X}
    (hl : ∃ k:ℕ,l = 2^k) (hf:Axis m n p (fun _ => l) f) :
    ∃ g,Axis m n p (fun _ => 1) g ∧ Smooth l f g := by
  let P (h:ι → ℕ) := ∃ g,Axis m n p h g ∧ ∀ y ≤ h,Smooth l f (fun x => g (x+y))
  suffices hp:P (fun _ => 1) by
    obtain ⟨g,hg,H⟩ := hp
    exact ⟨g,hg,by simpa using H 0 (fun _ => Nat.zero_le _)⟩
  apply descent hl P
  · exact ⟨f,hf,fun y hy _ root _ => root y (mem_box.mpr hy)⟩
  · rintro h i ⟨g,hg,H⟩
    refine ⟨_,halve i hg, ?_⟩
    intro y hy Q base move
    let s := step i (h i)
    have h1 := H y (hy.trans fun _ => Nat.le_add_right ..) Q base move
    have h2 := H (y+s) (add_le_add hy le_rfl) Q base move
    simp only [← add_assoc] at h2
    exact move _ _ h1 h2
end
section
variable {X:Type} [MetricSpace X]
lemma Axis.fine {m n:ℕ} {p:ι → ℝ} {g:Mesh ι X}
    (hg:Axis m n p (fun _ => 1) g)
    (x) (hx:x ∈ grid ι m) (i:ι) :
    n*dist (g x) (g (x+step i 1)) ≤ p i := by
  simpa using hg i x (fun j => Nat.le_succ_of_le (mem_box.mp (grid_unit_step hx i) j))
end
end Regularize
section Setup
variable {X:Type} [MetricSpace X] {r b:Batch} {v:ι → Vec}
def tol (v:ι → Vec) (C h:ℝ) : ℝ :=
  h*(2*C+2+4*extent v)
def Net (v:ι → Vec) (A:Boundary ι r → X) : Prop :=
  ∀ a b, |dist (A a) (A b) - dist (refPos r v a) (refPos r v b)| ≤ r.h^3
def mark (r b:Batch) (x:ι → ℕ) : Boundary ι r :=
  anchor r (cell b.n x)
lemma Batch.sq_le (r:Batch) : r.h^2 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)
lemma Batch.cube_le (r:Batch) : r.h^3 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)
variable {A:Boundary ι r → X}
lemma Net.bound (h:Net v A) (a b) :
    dist (A a) (A b) ≤ dist (refPos r v a) (refPos r v b)+r.h^3 :=
  sub_le_iff_le_add'.mp (abs_le.mp (h a b)).2
lemma le_tol {C:ℝ} (hc:0 ≤ C) (v:ι → Vec) (r:Batch) :
    r.h ≤ tol v C r.h := by
  have hw := extent_nonneg v
  exact le_mul_of_one_le_right r.hpos.le (by linarith)
private lemma Net.frame_aux [Fact (Space X)] (h:Net v A) {m l:ℕ}
    (hm:m ≤ N r b) (hm2:N r b ≤ 2*m)
    (hl : ∃ k:ℕ,l = 2^k)
    (hd : ∃ d,l = d*b.n)
    (pad:m+l ≤ N r b+b.n)
    (vlo:r.h^2 ≤ (l:ℝ)/(N r b))
    (vhi:(l:ℝ)/(N r b) ≤ r.h)
    {C:ℝ} (hc:0 ≤ C) {f:Mesh ι X}
    (hf : ∀ x ∈ box ι (m+l),
      dist (f x) (A (mark r b x)) ≤ (l/(N r b):ℝ)*(C*r.h)) :
    ∃ D:Frame v r b (tol v C r.h) X,
      D.m = m ∧ D.F = A ∘ far r ∧ Smooth l f D.g := by
  have hn:(0:ℝ) < N r b := by exact_mod_cast N_pos ..
  let q := (l:ℝ)/N r b
  have hq:0 ≤ q := (sq_nonneg _).trans vlo
  have hr := r.hpos
  have hw := extent_nonneg v
  have er (x) (hx:x ∈ box ι (m+l)) :
      refPos r v (mark r b x) = pos v r.side (cell b.n x) := by
    apply ref_anchor
    apply cell_box b.pos
    rw [Nat.add_mul,Nat.one_mul]
    exact mem_box.mpr fun i => (mem_box.mp hx i).trans pad
  have hax:Axis m (N r b) (fun i => ‖v i‖ + tol v C r.h) (fun _ => l) f := by
    obtain ⟨d,he⟩ := hd
    have hqd:q = (d:ℝ)/r.side := by
      rw [show q = (l:ℝ)/N r b from rfl,he,N,Nat.cast_mul,Nat.cast_mul,
        mul_div_mul_right _ _ b.pos_real.ne']
    intro i x hx
    let y := x+step i l
    have hy:y ∈ box ι (m+l) := mem_box.mpr hx
    have hx0:x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (Nat.le_add_right ..).trans (hx j)
    suffices hxy:dist (f x) (f y) ≤ q*(‖v i‖ + tol v C r.h) by
      calc
        _ ≤ (N r b:ℝ)*(q*(‖v i‖ + tol v C r.h)) :=
          mul_le_mul_of_nonneg_left hxy hn.le
        _ = _ := by rw [← mul_assoc,show q = (l:ℝ)/N r b from rfl,mul_div_cancel₀ _ hn.ne']
    have hh := h.bound (mark r b x) (mark r b y)
    have ey:cell b.n y = cell b.n x+step i d := by
      unfold y
      rw [he,cell_step b.pos]
    rw [er _ hx0,er _ hy,ey,dist_pos_step, ← hqd] at hh
    refine (dist_triangle4 _ (A (mark r b x)) (A (mark r b y)) _).trans ?_
    rw [dist_comm _ (f y)]
    unfold tol
    have slack:0 ≤ q*r.h*(1+4*extent v) := by positivity
    change ∀ x ∈ _,_ ≤ q*_ at hf
    change _ ≤ q at vlo
    linear_combination hf x hx0+hh+hf y hy+r.h*vlo+slack
  obtain ⟨g,hg,hs⟩ := smooth hl hax
  refine ⟨⟨m,hm,hm2,g,A ∘ far r,le_tol hc ..,hg.fine, ?_, ?_⟩,rfl,rfl,hs⟩
  · intro x hx i
    have hx':x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (mem_box.mp hx j).trans (Nat.le_add_right ..)
    have ha z (hz:z ∈ box ι (m+l)) :
        dist (refPos r v (mark r b z)) (pos v (N r b) z) ≤ r.h*extent v := by
      rw [er z hz]
      refine (cell_dist b.pos v r.side z).trans ?_
      rw [r.inv_side]
      exact mul_le_mul_of_nonneg_right r.sq_le hw
    have hg0:dist (g x) (A (mark r b x)) ≤ r.h*(C+1+3*extent v) := by
      refine hs (fun g => dist (g x) (A (mark r b x)) ≤ _) (fun y hy => ?_)
        (fun u v hu hv => Geoconvex.closedBall _ _ hu hv halfTime)
      have hz := box_add hx hy
      apply (dist_triangle _ (A (mark r b (x+y))) _).trans
      rw [dist_comm _ (A (mark r b x))]
      have dz := ha _ hz
      rw [dist_comm] at dz
      have hxy := dist_triangle4 (refPos r v (mark r b x)) (pos v (N r b) x)
        (pos v (N r b) (x+y)) (refPos r v (mark r b (x+y)))
      linear_combination hf _ hz+(C*r.h)*(vhi.trans r.h_le) +
        h.bound (mark r b x) (mark r b (x+y))+r.cube_le +
        hxy+ha _ hx'+dz+dist_pos_add v x hy (N r b)+(extent v)*vhi
    calc
      _ ≤ r.h*(C+1+3*extent v)+(r.h^3+r.h*extent v) := by
        refine (abs_sub_le _ (dist (A (mark r b x)) (A (far r i))) _).trans (add_le_add
          ((abs_dist_sub_le ..).trans hg0) ?_)
        exact (abs_sub_le _ (dist (refPos r v (mark r b x)) (refPos r v (far r i))) _).trans
          (add_le_add (h ..) ((abs_dist_sub_le ..).trans (ha _ hx')))
      _ ≤ _ := by unfold tol; linear_combination r.cube_le+r.h*hc
  · intro i j
    refine (mul_le_mul_of_nonneg_left (h.bound (far r i) (far r j)) hr.le).trans ?_
    simp only [far,refPos,dist_smul₀,Real.norm_of_nonneg r.pos_real.le]
    rw [mul_add, ← mul_assoc,mul_comm r.h (r.n:ℝ),r.n_mul_h,one_mul]
    exact add_le_add le_rfl
      ((mul_le_of_le_one_right hr.le (r.cube_le.trans r.h_le)).trans (le_tol hc ..))
lemma Net.lower [Fact (Space X)] (h:Net v A)
    {C:ℝ} (hc:0 ≤ C) {f:Mesh ι X}
    (hf : ∀ x ∈ box ι (N r b),
      dist (f x) (A (mark r b x)) ≤ r.h^2*C) :
    ∃ D:Frame v r b (tol v C r.h) X,
      D.m = core r b ∧ D.F = A ∘ far r ∧ Smooth (L r b) f D.g := by
  refine h.frame_aux (core_le ..) (core_twice ..) (L_pow ..)
    ⟨r.n,rfl⟩ (by rw [core_L]; omega) (by rw [L_div_N]; exact r.sq_le)
    (L_div_N ..).le hc ?_
  rw [core_L,L_div_N]
  exact fun x hx => (hf x hx).trans_eq (by ring)
lemma Net.upper [Fact (Space X)] (h:Net v A) (b:Batch)
    {C:ℝ} (hc:0 ≤ C) :
    ∃ D:Frame v r b (tol v C r.h) X,
      D.m = N r b ∧ D.F = A ∘ far r ∧ Smooth b.n (A ∘ mark r b) D.g := by
  refine h.frame_aux le_rfl (by omega) b.pow ⟨1,(one_mul _).symm⟩ le_rfl
    (cell_div_N ..).ge ((cell_div_N ..).trans_le r.sq_le) hc ?_
  intro x _
  rw [Function.comp_apply,dist_self]
  have := r.hpos
  positivity
end Setup
end
end OAI.Transcendence.Schanuel.Cube
namespace OAI.Transcendence.Schanuel.Cube
open Tensor TensorPrice Set Filter Topology
open Geodesic (Geometry)
open scoped Classical
variable {K S:Type} [Field K]
structure Base (H:Price K Plane) : Prop where
  dist:H.d = dist
  minimal (p:Price K Plane) : p.d = Dist.dist → (∀ x,p x ≤ H x) → p = H
def Homog (p:Price K Plane) : Prop :=
  ∀ (t:ℝ),0 ≤ t → ∀ x,p.pull (t • ·) x = t*p x
private lemma minimal {D:Set (Price K S)} (h:IsCompact D) (hne:D.Nonempty) :
    ∃ p ∈ D, ∀ q ∈ D,(∀ x,q x ≤ p x) → q = p := by
  let:PartialOrder (Price K S) :=
    PartialOrder.lift (fun p => OrderDual.toDual p.1) Subtype.val_injective
  obtain ⟨p₀,hp₀⟩ := hne
  refine (zorn_le_nonempty₀ D ?_ p₀ hp₀).elim fun p ⟨_,m⟩ =>
    ⟨p,m.prop,fun _ g k => (m.eq_of_le g k).symm⟩
  intro c hc hc' y hy
  have:Nonempty c := ⟨⟨y,hy⟩⟩
  have := hc'.directedOn.isDirectedOrder
  obtain ⟨p,hp,hp'⟩ := h.exists_mapClusterPt (f := atTop) (u := Subtype.val)
    (le_principal_iff.mpr (mem_map.mpr <| Eventually.of_forall fun x:c => hc x.2))
  refine ⟨p,hp,fun z hz x => ?_⟩
  exact (isClosed_le (Price.continuous_eval x) (continuous_const (y := z x))).mem_of_mapClusterPt hp'
    ((eventually_ge_atTop (⟨z,hz⟩ : c)).mono fun _ g => g x)
lemma compact_plane [Fact (Geometry K)] : IsCompact {p:Price K Plane | p.d = dist} :=
  Geodesic.proper.isCompact_preimage (isCompact_singleton (x := dist))
lemma base [Fact Laws] [NumberField K] [Fact (Geometry K)] : ∃ H:Price K Plane,Base H :=
  let ⟨H,h,m⟩ := minimal compact_plane (Laws.plane Fact.out K)
  ⟨H,h,m⟩
lemma Homog.place {p:Price K Plane} (h:Homog p) {t:ℝ} (ht:0 ≤ t)
    (v:S → Plane) (x) : p.pull (fun i => t • v i) x = t*p.pull v x := by
  rw [show (fun i => t • v i) = (t • ·) ∘ v from rfl,Price.pull_comp]
  exact h _ ht (Obj.map v x)
private def zoom (p:Price K Plane) {t:ℝ} (ht:0 < t) :=
  (p.pull (t • ·)).scale t⁻¹ (by positivity)
private lemma zoom_d {p:Price K Plane} (h:p.d = dist) {t:ℝ} (ht:0 < t) :
    (zoom p ht).d = dist := by
  funext x y
  rw [zoom,Price.d_scale,Price.d_pull,h,dist_smul₀,Real.norm_of_nonneg ht.le,
    inv_mul_cancel_left₀ ht.ne']
section
variable [Fact Laws] [Fact (Geometry K)] {p:Price K Plane}
private lemma convex (h:p.d = dist) (f g:S → Plane)
    {t:ℝ} (ht:t ∈ Icc (0:ℝ) 1) (x) :
    p.pull (fun i => (1-t) • f i+t • g i) x ≤
      (1-t)*p.pull f x+t*p.pull g x := by
  refine Geodesic.joint p f g _ ht (fun i => ?_) x
  rw [h, ← AffineMap.lineMap_apply_module]
  constructor
  · rw [dist_left_lineMap,Real.norm_of_nonneg ht.1]
  · rw [dist_lineMap_right,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
private lemma zoom_le (h:p.d = dist) {t:ℝ} (ht:0 < t) (hle:t ≤ 1)
    (x) : zoom p ht x ≤ p x := by
  rw [zoom,Price.scale_apply,inv_mul_le_iff₀ ht]
  have g := convex h (fun _ => 0) id ⟨ht.le,hle⟩ x
  rw [Geodesic.pull_id,show p.pull (fun _ => 0) x = 0 from Laws.colocate Fact.out ..] at g
  simpa only [mul_zero,smul_zero,zero_add,id_eq] using g
end
section
variable [Fact Laws] {p:Price K Plane}
private lemma homogeneous (h : ∀ {t:ℝ} (ht:0 < t),t ≤ 1 → zoom p ht = p) : Homog p := by
  have small (t:ℝ) (ht:0 < t) (hle:t ≤ 1) (x) :
      p.pull (t • ·) x = t*p x := by
    rw [← inv_mul_eq_iff_eq_mul₀ ht.ne']
    exact congrArg (fun q:Price K Plane => q x) (h ht hle)
  intro t ht x
  rcases ht.eq_or_lt with rfl|ht
  · simp only [zero_smul,zero_mul]; exact Laws.colocate Fact.out ..
  rcases le_total t 1 with le|le
  · exact small t ht le x
  have g := small t⁻¹ (by positivity) (inv_le_one_of_one_le₀ le) (Obj.map (t • ·) x)
  rw [Price.pull_apply,Obj.map_map,show ((t⁻¹ • ·) ∘ (t • ·)) = id from
    funext fun _ => inv_smul_smul₀ ht.ne' _,Obj.map_id] at g
  exact (inv_mul_eq_iff_eq_mul₀ ht.ne').mp g.symm
end
section
variable [Fact Laws] [Fact (Geometry K)] {p:Price K Plane}
lemma Base.homog (h:Base p) : Homog p :=
  homogeneous fun ht hle => h.minimal _ (zoom_d h.dist ht) (zoom_le h.dist ht hle)
lemma Homog.add (h:Homog p) (hd:p.d = dist)
    (f g:S → Plane) (x) :
    p.pull (fun i => f i+g i) x ≤ p.pull f x+p.pull g x := by
  have a := convex hd f g (t := 1/2) (by constructor <;> norm_num) x
  have b := h.place (t := 1/2) (by norm_num) (fun i => f i+g i) x
  simp_rw [smul_add] at b
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,b] at a
  linarith only [a]
end
private lemma base_edge (e:K →+* ℂ) (a b:S) :
    Obj.base e (Raw.edge K a b (Fin 2)).obj = (Raw.edge ℂ a b (Fin 2)).obj := by
  apply congrArg (fun t => (Raw.of (Layout.wire a b (Fin 2)) t).obj)
  show (fun i => e (wire _ K i)) = _
  ext; simp [wire]
private lemma extends_homog [Fact Laws] (p:Price K Plane) (hd:p.d = dist)
    (h:Homog p) (e:K →+* ℂ) :
    ∃ q:Price ℂ Plane,q.d = dist ∧ Homog q ∧ ∀ x,q (Obj.base e x) = p x := by
  have := Fact.mk (Geodesic.geometry (RingHom.id ℂ))
  let D := {q:Price ℂ Plane | ∀ x,q (Obj.base e x) = p x}
  have dist' (q) (hq:q ∈ D) : q.d = dist := by
    rw [← hd]
    funext a b
    rw [Price.d, ← base_edge e]; exact hq _
  have cmp:IsCompact D := compact_plane.of_isClosed_subset
    (by
      unfold D; rw [ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (Price.continuous_eval _) continuous_const)
    (fun q hq => dist' q hq)
  obtain ⟨q,hq,m⟩ := minimal cmp (Laws.lift Fact.out e p)
  have dq := dist' q hq
  refine ⟨q,dq,homogeneous ?_,hq⟩
  intro t ht le
  refine m _ ?_ (zoom_le dq ht le)
  intro x
  rw [zoom,Price.scale_apply,inv_mul_eq_iff_eq_mul₀ ht.ne',
    Price.pull_apply,Obj.map_base,hq]
  exact h _ ht.le _
lemma Base.profile [Fact Laws] {p:Price K Plane} (h:Base p) (e:K →+* ℂ) :
    ∃ v:Flat.Profile,v.Tight ∧ PeriodRelations.Score.Conic v ∧
      ∀ {X:Type} [Finite X] [Nonempty X] (L:Layout Plane X) (T:X → K),
        v.ρ L (e ∘ T) = p.ρ (Raw.of L T).obj := by
  have := Fact.mk (Geodesic.geometry e)
  obtain ⟨q,hd,hom,ext⟩ := extends_homog p h.dist h.homog e
  have := Fact.mk (Geodesic.geometry (RingHom.id ℂ))
  obtain ⟨v,hv⟩ := Laws.profile Fact.out q
  have log {X} [Finite X] [Nonempty X] (L:Layout Plane X) T :
      v.log L T = q (Raw.of L T).obj := by
    rw [Flat.Profile.log,hv]
    by_cases hx:(Raw.of L T).obj = 0
    · simp [hx]
    · rw [q.ρ_of hx,Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro a b
    rw [← hd]
    have g := log (Layout.wire a b (Fin 2)) (wire _ ℂ)
    rw [Flat.Profile.log,v.wire_eq,Real.logb_rpow (by norm_num) (by norm_num),
      show bits (Fin 2) = 1 by norm_num [bits],mul_one] at g
    exact g
  · intro S X _ _ L T f g a b ha hb
    rw [log,log,log]
    have z := hom.add hd (fun i => a • f i) (fun i => b • g i) (Raw.of L T).obj
    rw [hom.place ha,hom.place hb] at z
    exact z
  · intro X _ _ L T
    rw [hv]
    change q.ρ (Obj.base e (Raw.of L T).obj) = _
    simp only [Price.ρ,Obj.base_eq_zero,ext]
def Certified (H:Price K Plane) (v:S → Plane) (T:Obj K S)
    (L:Finset (Obj K S)) (η:ℝ) : Prop :=
  ∀ q:Price K S,
    (∀ i j, |q.d i j - dist (v i) (v j)| ≤ η) →
    (∀ x ∈ L,q x ≤ H.pull v x+η) →
    H.pull v T - 1/8 ≤ q T
private lemma compactness [Fact (Geometry K)] {H:Price K Plane} (h:Base H)
    (tgt:Obj K Plane) :
    ∃ (A:Finset Plane) (B:Finset (Obj K Plane)) (η:ℝ),0 < η ∧ η ≤ 1/4 ∧
      ∀ p:Price K Plane,
        (∀ a ∈ A, ∀ b ∈ A, |p.d a b - dist a b| ≤ η) →
        (∀ x ∈ B,p x ≤ H x+η) → H tgt - 1/8 ≤ p tgt := by
  by_contra! bad
  let J := Finset Plane × Finset (Obj K Plane) × ℕ
  let F:Ultrafilter J := Ultrafilter.of (atTop ×ˢ (atTop ×ˢ atTop))
  have f:(F:Filter J) ≤ atTop ×ˢ (atTop ×ˢ atTop) := Ultrafilter.of_le _
  have ta:Tendsto (fun i:J => i.1) F atTop := tendsto_fst.mono_left f
  have tb:Tendsto (fun i:J => i.2.1) F atTop :=
    (tendsto_fst.comp tendsto_snd).mono_left f
  have tn:Tendsto (fun i:J => i.2.2) F atTop :=
    (tendsto_snd.comp tendsto_snd).mono_left f
  let η (i:J) : ℝ := min (1/(i.2.2+1:ℝ)) (1/4)
  choose p hd hb hlo using fun i:J =>
    bad i.1 i.2.1 (η i) (by unfold η; positivity) (min_le_right ..)
  have lim:Tendsto η F (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp tn).min
      (tendsto_const_nhds (x := (1:ℝ)/4))
    rwa [min_eq_left (by norm_num:(0:ℝ) ≤ 1/4)] at this
  have limd:Tendsto Price.d (F.map p:Filter (Price K Plane)) (𝓝 dist) := by
    refine tendsto_map'_iff.mpr (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
        dist_nonneg) ?_ lim))
    filter_upwards [ta.eventually (eventually_finset_mem_atTop a),
      ta.eventually (eventually_finset_mem_atTop b)] with i ha hb'
    exact hd i a ha b hb'
  obtain ⟨q,hq,lq⟩ := Geodesic.proper.ultrafilter_le_nhds_of_tendsto limd
  have l (x) := ((Price.continuous_eval x).tendsto q).comp (show Tendsto p F (𝓝 q) from lq)
  have eq:q = H := by
    refine h.minimal q hq fun x => ?_
    rw [← add_zero (H x)]
    refine le_of_tendsto_of_tendsto (l x) (tendsto_const_nhds.add lim) ?_
    filter_upwards [tb.eventually (eventually_finset_mem_atTop x)] with i hi
    exact hb i x hi
  have low := le_of_tendsto' (l tgt) fun i => (hlo i).le
  rw [eq] at low
  linarith only [low]
lemma Base.certified [Fact (Geometry K)] {H:Price K Plane} (h:Base H) [Finite S]
    (s:S → Plane) (T:Obj K S) :
    ∃ (ι:Type) (_:Fintype ι) (_:Nonempty ι) (v:ι → Plane) (k:S → ι),
      v ∘ k = s ∧ ∃ L η,0 < η ∧ η ≤ 1/4 ∧ Certified H v (Obj.map k T) L η := by
  obtain ⟨A,B,η,hη,le,g⟩ := compactness h (Obj.map s T)
  let D := insert (0:Plane) (range s ∪ A ∪ ⋃ x ∈ B,x.supp)
  have hd:D.Finite :=
    (((finite_range s).union A.finite_toSet).union (B.finite_toSet.biUnion
      fun x _ => x.finite_supp)).insert _
  have:Nonempty D := ⟨⟨0,mem_insert ..⟩⟩
  let v:D → Plane := Subtype.val
  let f := Function.invFun v
  have e {a} (ha:a ∈ D) : v (f a) = a := Function.invFun_eq ⟨⟨_,ha⟩,rfl⟩
  have vk:v ∘ (f ∘ s) = s :=
    funext fun i => e (.inr (.inl (.inl (mem_range_self i))))
  refine ⟨D,hd.fintype,this,v,f ∘ s,vk,B.image (Obj.map f),η,hη,le, ?_⟩
  intro q dq test
  rw [Price.pull_apply,Obj.map_map,vk, ← Obj.map_map]
  refine g (q.pull f) ?_ ?_
  · intro a ha b hb
    specialize dq (f a) (f b)
    rw [e (.inr (.inl (.inr ha))),e (.inr (.inl (.inr hb)))] at dq
    rwa [Price.d_pull]
  · intro x hx
    specialize test _ (Finset.mem_image_of_mem _ hx)
    have eq:EqOn (v ∘ f) id x.supp :=
      fun _ hi => e (.inr (.inr (mem_iUnion₂_of_mem hx hi)))
    rw [Price.pull_apply,Obj.map_map,Obj.map_congr eq,Obj.map_id] at test
    exact test
variable {ι B:Type}
abbrev Device.reindex (d:Device K ι B) (k:S → ι) : Device K S B :=
  { d with tile := fun i => d.tile i ∘ k }
lemma Device.place_map (d:Device K ι B) (k:S → ι) (i) (T) :
    d.place i (Obj.map k T) = (d.reindex k).place i T :=
  Obj.map_map ..
lemma Good.reindex {H:Price K Plane} {w:Outline H}
    {v:ι → Plane} {k:S → ι} {T:Obj K S} {L:Finset (Obj K S)}
    {L':Finset (Obj K ι)} {d:Device K ι w.B}
    (g:Good w v (Obj.map k T) L' d)
    (h : ∀ x ∈ L,Obj.map k x ∈ L') :
    Good w (v ∘ k) T L (d.reindex k) where
  sparse := g.sparse
  lower q hq := by
    have := g.lower q hq
    simp_rw [Device.place_map] at this
    rw [Price.pull_comp]
    exact this
  upper f p hp := by
    obtain ⟨q,eq,bound,e,nn,le,tile⟩ := g.upper f p hp
    refine ⟨q,eq,bound,e,nn,le,fun i x hx => ?_⟩
    specialize tile i _ (h x hx)
    rw [Device.place_map] at tile
    rw [Price.pull_comp]
    exact tile
  rough f p := by
    obtain ⟨q,eq,bound,tile⟩ := g.rough f p
    refine ⟨q,eq,bound,fun i x => ?_⟩
    rw [← Device.place_map]
    exact tile ..
structure Challenge (K ι:Type) [Field K] where
  H:Price K Plane
  base:Base H
  v:ι → Plane
  T:Obj K ι
  L:Finset (Obj K ι)
  target:T ∈ L
  η:ℝ
  pos:0 < η
  le:η ≤ 1/4
  cert:Certified H v T L η
def Challenge.Won (c:Challenge K ι) : Prop :=
  ∃ w:Outline c.H, ∀ t:ℕ, ∃ d:Device K ι w.B,t ≤ d.N ∧ Good w c.v c.T c.L d
lemma reduction [Fact (Geometry K)]
    (win : ∀ {ι:Type} [Fintype ι] [Nonempty ι] (c:Challenge K ι),c.Won)
    {H:Price K Plane} (h:Base H) : Square H := by
  intro S _ _ s T L
  obtain ⟨ι,_,_,v,k,rfl,B,η,pos,le,cert⟩ := h.certified s T
  let M := insert (Obj.map k T) (B ∪ L.image (Obj.map k))
  let c:Challenge K ι :=
    ⟨H,h,v,Obj.map k T,M,Finset.mem_insert_self ..,η,pos,le,
      fun q g e => cert q g (fun x hx => e x
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))⟩
  obtain ⟨w,p⟩ := win c
  refine ⟨w,fun t => ?_⟩
  obtain ⟨d,large,good⟩ := p t
  exact ⟨d.reindex k,large,good.reindex fun x hx => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
end OAI.Transcendence.Schanuel.Cube
namespace OAI.Transcendence.Schanuel.Cube
open Tensor TensorPrice Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical
variable {K ι:Type} [Field K] [Fintype ι] (r b:Batch)
def J (ι:Type) [Fintype ι] (r b:Batch) := N r b^(Fintype.card ι - 1)
def budget (ι:Type) [Fintype ι] (r:Batch) := Fintype.card (Cell ι r)*r.side
lemma J_pos (ι:Type) [Fintype ι] (r b:Batch) : 0 < J ι r b := pow_pos (N_pos ..) _
lemma tiles [Nonempty ι] : Fintype.card (Tile ι r b) = N r b*J ι r b := by
  unfold Tile
  rw [Fintype.card_coe,card_grid,J, ← pow_succ',Nat.sub_add_cancel Fintype.card_pos]
abbrev Slots (ι:Type) [Fintype ι] (r b:Batch) :=
  Cell ι r × Fin (r.side*J ι r b)
variable (K ι)
abbrev scaffold:Raw K (Sites ι r b) :=
  Raw.pi fun s:Slots ι r b => Raw.label K (span b s.1) (Fin 2)
lemma support (x:(scaffold K ι r b).X) (h:(scaffold K ι r b).val x ≠ 0) :
    (scaffold K ι r b).val x = 1 ∧
      ∃ f:Slots ι r b → Fin 2,x = fun s _ => f s := by
  change (∏ s,shared _ _ K (x s)) ≠ 0 at h
  have k (s) : ∀ i j,x s i = x s j := by
    by_contra e
    exact prod_ne_zero_iff.mp h s (mem_univ _) (if_neg e)
  constructor
  · apply prod_eq_one
    intro s _
    exact if_pos (k s)
  · exact ⟨fun s => x s (.inl boxZero),funext fun s => funext fun _ => k ..⟩
lemma sparse:(Function.support (scaffold K ι r b).val).ncard ≤
    2^(budget ι r*J ι r b) := by
  let g (f:Slots ι r b → Fin 2) : (scaffold K ι r b).X := fun s _ => f s
  have sub:Function.support (scaffold K ι r b).val ⊆ g '' Set.univ := by
    intro x hx
    obtain ⟨f,rfl⟩ := (support K ι r b x hx).2
    exact ⟨f,trivial,rfl⟩
  apply (Set.ncard_le_ncard sub).trans
  apply (Set.ncard_image_le (Set.finite_univ)).trans
  simp only [Set.ncard_univ,Nat.card_eq_fintype_card,Slots,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_fin,budget,mul_assoc,le_refl]
abbrev device [Nonempty ι] : Device K ι (Boundary ι r) where
  N := N r b
  J := J ι r b
  Npos := N_pos ..
  Jpos := J_pos ..
  Tile := Tile ι r b
  card := tiles ..
  X := Hidden ι r b
  tile := place
  scaffold := scaffold K ι r b
  live := by
    unfold scaffold
    rw [Raw.pi_obj]
    exact prod_ne_zero_iff.mpr fun _ _ => Raw.label_ne _ _ _
  indicator x := or_iff_not_imp_left.mpr fun h => (support _ _ _ _ x h).1
variable {K ι r b}
def baseline (p:Price K (Boundary ι r)) : ℝ :=
  r.side * ∑ c,p.width (pins c)
lemma baseline_nonneg (p:Price K (Boundary ι r)) : 0 ≤ baseline p :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => p.width_nonneg _)
lemma continuous_baseline:Continuous (baseline:Price K (Boundary ι r) → _) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => Price.continuous_eval _)
lemma expense (q:Price K (Sites ι r b)) :
    q (scaffold K ι r b).obj =
      J ι r b*(r.side * ∑ c,q.width (span b c)) := by
  unfold scaffold
  rw [Raw.pi_obj,q.prod,Fintype.sum_prod_type]
  change (∑ c, ∑ _:Fin (r.side*J ι r b),q.width (span b c)) = _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    ← mul_sum]
  ring
  exact fun _ _ => Raw.label_ne _ _ _
lemma expense_le (q:Price K (Sites ι r b))
    (h : ∀ c,q.width (span b c) ≤ (q.pull Sum.inl).width (pins c)) :
    q (scaffold K ι r b).obj ≤ J ι r b*baseline (q.pull Sum.inl) := by
  rw [expense,baseline]
  gcongr with c
  exact h c
lemma pins_le [Fact Laws] (q:Price K (Sites ι r b)) (c) :
    (q.pull Sum.inl).width (pins c) ≤ q.width (span b c) := by
  rw [Price.width_pull]
  apply Laws.width_mono Fact.out
  rintro _ ⟨z,rfl⟩
  exact ⟨.inl z,rfl⟩
lemma expense_ge [Fact Laws] (q:Price K (Sites ι r b)) :
    J ι r b*baseline (q.pull Sum.inl) ≤ q (scaffold K ι r b).obj := by
  rw [expense,baseline]
  gcongr with c
  exact pins_le q c
lemma width_gap [Fact Laws] (q:Price K (Sites ι r b)) {g:ℝ}
    (h:q (scaffold K ι r b).obj ≤ J ι r b*(baseline (q.pull Sum.inl)+g)) (c) :
    q.width (span b c) - (q.pull Sum.inl).width (pins c) ≤ r.h^2*g := by
  rw [expense,mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (J_pos ..)), ← sub_le_iff_le_add',
    baseline, ← mul_sub, ← sum_sub_distrib] at h
  rw [← r.inv_side,le_inv_mul_iff₀ (Nat.cast_pos.mpr r.side_pos)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  exact single_le_sum (fun i _ => sub_nonneg.mpr (pins_le q i)) (mem_univ c)
lemma rough [Fact Laws] [Nonempty ι] {B':Type}
    (f:Boundary ι r → B') (p:Price K B') :
    ∃ q':Price K (B' ⊕ Hidden ι r b),q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q (scaffold K ι r b).obj ≤ (budget ι r:ℝ)*J ι r b*p.width f ∧
        ∀ i W,q ((device K ι r b).place i W) = 0 := by
  let a := anchor (ι := ι) r 0
  let k:B' ⊕ Hidden ι r b → B' := Sum.elim id (fun _ => f a)
  refine ⟨p.pull k,by rw [← Price.pull_comp]; exact Geodesic.pull_id p, ?_⟩
  dsimp only
  rw [← Price.pull_comp]
  let q := p.pull (k ∘ Sum.map f id)
  have hw (c:Cell ι r) : q.width (span b c) ≤ p.width f := by
    unfold q
    rw [Price.width_pull]
    apply Laws.width_mono Fact.out
    rintro _ ⟨z|x,rfl⟩
    · exact ⟨pins c z,rfl⟩
    · exact ⟨a,rfl⟩
  constructor
  · rw [expense]
    calc
      _ ≤ J ι r b*(r.side * ∑ _:Cell ι r,p.width f) := by
        gcongr with c; exact hw c
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,budget,Nat.cast_mul]; ring
  · intro i W
    rw [Price.pull_apply,Device.place,Obj.map_map]
    exact Laws.colocate Fact.out p W (f a)
namespace Challenge
variable (c:Challenge K ι)
def price:Price K ι := c.H.pull c.v
def ref (r) := c.H.pull (refPos r c.v)
structure Near (p:Price K (Boundary ι r)) : Prop where
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h^3
  estimate : |baseline p - baseline (c.ref r)| ≤ 1/8
  remote (W) : W ∈ c.L → r.h*p.pull (far r) W ≤ c.price W+c.η
lemma ref_remote [Fact Laws] [Fact (Geometry K)] (r) (W) :
    r.h*(c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e:refPos r c.v ∘ far r = fun i => (r.n:ℝ) • c.v i := rfl
  rw [e,c.base.homog.place r.pos_real.le, ← mul_assoc,mul_comm r.h,
    r.n_mul_h,one_mul,price]
private lemma eventually_abs {A:Type*} [TopologicalSpace A] (x:A) {f:A → ℝ}
    (hf:Continuous f) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)
lemma nhds [Fact Laws] [Fact (Geometry K)] (r) : ∀ᶠ p in 𝓝 (c.ref r),c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h^3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d i j) (pow_pos r.hpos _)
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L,r.h*p.pull (far r) W ≤ c.price W+c.η := by
    refine (eventually_all_finset _).mpr fun W _ => ?_
    have cont:Continuous (fun p:Price K (Boundary ι r) => r.h*p.pull (far r) W) :=
      continuous_const.mul (Price.continuous_eval _)
    exact (cont.tendsto _).eventually (ge_mem_nhds (by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos))
  filter_upwards [hp,eventually_abs (c.ref r) continuous_baseline (ε := 1/8) (by norm_num),h]
    with p hp' hb h'
  exact ⟨hp',hb,h'⟩
abbrev outline [Fact Laws] [Fact (Geometry K)] (r:Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_,_,ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  β := baseline (c.ref r)
  nonneg := baseline_nonneg _
  C := budget ι r
def allowance:ℝ :=
  Fintype.card (Corner ι)*(extent c.v+1)+c.price c.T
lemma allowance_nonneg:0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity
variable {c}
lemma Near.pins_bound [Fact Laws] {p:Price K (Boundary ι r)} (h:c.Near p) (i) :
    p.width (pins i) ≤ r.h^2*(Fintype.card (Corner ι)*(extent c.v+1)) := by
  refine (Laws.width_star Fact.out p _ (anchor r i.val)).trans ?_
  calc
    _ ≤ ∑ _:Corner ι,(r.h^2*extent c.v+r.h^2) := by
      apply sum_le_sum
      intro z _
      refine (sub_le_iff_le_add'.mp (abs_le.mp (h.pairs _ _)).2).trans ?_
      exact add_le_add (ref_pins c.v i z)
        (pow_le_pow_of_le_one r.hpos.le r.h_le (by decide:2 ≤ 3))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
lemma Near.close [Fact Laws] {q:Price K (Sites ι r b)} (h:c.Near (q.pull Sum.inl))
    (low:q (scaffold K ι r b).obj ≤
      J ι r b*(baseline (q.pull Sum.inl)+c.price c.T)) (x:Hidden ι r b) :
    q.d (.inr x) (.inl (mark r b x.val)) ≤ r.h^2*c.allowance := by
  let i:Cell ι r := ⟨_,cell_box b.pos x.2⟩
  have w:q.width (span b i) ≤ r.h^2*c.allowance := by
    rw [allowance,mul_add]
    exact (sub_le_iff_le_add'.mp (width_gap q low i)).trans (add_le_add (h.pins_bound _) le_rfl)
  change q.d _ (.inl (anchor r i.val)) ≤ _
  rw [← pins_zero]
  exact (Laws.d_width Fact.out q (span b i) (.inr ⟨x,rfl⟩) (.inl boxZero)).trans w
lemma Near.net {X:Type} [MetricSpace X] {p:Price K X} (e:p.d = dist)
    {A:Boundary ι r → X} (h:c.Near (p.pull A)) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..
end Challenge
def stencil {ι X:Type} (g:Mesh ι X) (x:ι → ℕ) : ι → X :=
  fun i => g (x+step i 1)
variable {X:Type}
def fill (b) (A:Boundary ι r → X) (g:Mesh ι X) : Sites ι r b → X :=
  Sum.elim A (fun x => g x.val)
lemma tile_fill [Nonempty ι] (p:Price K X)
    (A:Boundary ι r → X) (g:Mesh ι X) (x:Tile ι r b) (T) :
    p.pull (fill b A g) ((device K ι r b).place x T) =
      p.pull (stencil g x.val) T := by
  rw [Device.place,Price.pull_apply,Obj.map_map]
  rfl
open CAT
section
variable [Fact Laws] [Fact (Geometry K)] [MetricSpace X] [Fact (Space X)] {p:Price K X}
lemma Smooth.sum (e:p.d = dist) {l m n:ℕ} {f g:Mesh ι X}
    (h:Smooth l f g) (hm:m+l ≤ n) (T) :
    ∑ x ∈ grid ι m,p.pull (stencil g x) T ≤
      ∑ x ∈ grid ι n,p.pull (stencil f x) T := by
  refine h (fun g => (∑ x ∈ grid ι m,p.pull (stencil g x) T) ≤
      ∑ x ∈ grid ι n,p.pull (stencil f x) T) ?_ ?_
  · intro y hy
    calc
      _ = ∑ z ∈ (grid ι m).image (· + y),p.pull (stencil f z) T := by
        rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
        refine sum_congr rfl fun x _ => ?_
        rw [show stencil (fun t => f (t+y)) x = stencil f (x+y) from
          funext fun i => congrArg f (add_right_comm ..)]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Price.nonneg ..)
        intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact mem_grid.mpr fun i =>
          (add_lt_add_of_lt_of_le (mem_grid.mp hx i) (mem_box.mp hy i)).trans_le hm
  · intro u v hu hv
    refine (sum_le_sum (fun x _ =>
      Geodesic.chord p e (stencil u x) (stencil v x) halfTime T)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum,coe_halfTime]
    linarith only [hu,hv]
end
section
variable {p:Price K X}
lemma boundary_fill (b) (A:Boundary ι r → X) (g:Mesh ι X) :
    (p.pull (fill b A g)).pull Sum.inl = p.pull A :=
  (Price.pull_comp ..).symm
end
section
variable [Fact Laws] [Fact (Geometry K)] [MetricSpace X] [Fact (Space X)] {p:Price K X}
lemma Smooth.expense (e:p.d = dist) {A:Boundary ι r → X} {g}
    (h:Smooth b.n (A ∘ mark r b) g) :
    p.pull (fill b A g) (scaffold K ι r b).obj ≤
      J ι r b*baseline (p.pull A) := by
  refine h (fun g => p.pull (fill b A g) _ ≤ _) ?_ ?_
  · intro y hy
    rw [← boundary_fill b A (fun x => (A ∘ mark r b) (x+y))]
    apply expense_le
    intro c
    rw [boundary_fill,Price.width_pull,Price.width_pull]
    apply Laws.width_mono Fact.out
    rintro _ ⟨z|x,rfl⟩
    · exact ⟨z,rfl⟩
    · obtain ⟨z,hz,eq⟩ := cell_add b.pos x.val.val hy
      refine ⟨⟨z,hz⟩, ?_⟩
      change A (anchor r (c.val+z)) = A (anchor r (cell b.n (x.val.val+y)))
      rw [eq,x.property]
  · intro u v hu hv
    have eq:fill b A (mid u v) =
        fun i => chord (fill b A u i) (fill b A v i) halfTime := by
      ext i
      cases i with
      | inl i => exact (chord_same (A i) halfTime).symm
      | inr => rfl
    rw [eq]
    refine (Geodesic.chord p e ..).trans ?_
    rw [coe_halfTime]
    linarith only [hu,hv]
end
end OAI.Transcendence.Schanuel.Cube
namespace OAI.Transcendence.Schanuel.Cube
open Tensor TensorPrice CAT Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical BigOperators
namespace Challenge
variable {K ι:Type} [Field K] [Fintype ι]
structure Ready (c:Challenge K ι) (A:ℝ) (r:Batch) : Prop where
  nn:0 ≤ A
  motion {X:Type} (p:Price K X) (f g:ι → X) {W} :
    W ∈ c.L → p.pull f W ≤ p.pull g W+(∑ i,p.d (f i) (g i))*A
  pay:c.price c.T ≤ c.η^2*A
  small:Frame.billBound c.v (tol c.v c.allowance r.h)*A ≤ 1/4
  core :
    c.price c.T - 3/4 ≤ (1 - r.h)^Fintype.card ι*(c.price c.T - 1/2)
lemma prep [Fact Laws] (c:Challenge K ι) : ∃ A r,Ready c A r := by
  choose m nn move using fun W:Obj K ι => obj_motion W
  let A := max (∑ W ∈ c.L,m W) (c.price c.T/c.η^2)
  let fee h := Frame.billBound c.v (tol c.v c.allowance h)*A
  let floor h := ((1:ℝ)-h)^Fintype.card ι*(c.price c.T - 1/2)
  have f₀:fee 0 = 0 := by simp [fee,tol,Frame.billBound_zero]
  have hi:c.price c.T - 3/4 < floor 0 := by simp [floor]; norm_num
  have lim (f:ℝ → ℝ) (hf:Continuous f) :
      Tendsto (fun k => f (Batch.of k).h) atTop (𝓝 (f 0)) :=
    (hf.tendsto _).comp Batch.tendsto_h
  obtain ⟨k,hs,hc⟩ := (((lim fee (by unfold fee tol; exact ((Frame.continuous_billBound c.v).comp (continuous_id.mul continuous_const)).mul continuous_const)).eventually
    (ge_mem_nhds (show fee 0 < 1/4 by rw [f₀]; norm_num))).and
    ((lim floor (by unfold floor; fun_prop)).eventually (le_mem_nhds hi))).exists
  refine ⟨A,Batch.of k,⟨?_, ?_, ?_,hs,hc⟩⟩
  · exact (sum_nonneg (fun W _ => nn W)).trans (le_max_left ..)
  · intro X p f g W hW
    exact (move W p f g).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((single_le_sum (fun x _ => nn x) hW).trans (le_max_left ..))
      (sum_nonneg fun _ _ => p.d_nonneg ..)))
  · rw [← div_le_iff₀' (pow_pos c.pos _)]
    exact le_max_right ..
section
variable [Fact Laws] [Fact (Geometry K)] {c:Challenge K ι} {A:ℝ} {r b:Batch}
lemma Ready.frame (ok:Ready c A r)
    {X:Type} [MetricSpace X] [Fact (Space X)] {p:Price K X} (e:p.d = dist)
    {a:Boundary ι r → X} (near:c.Near (p.pull a))
    (D:Frame c.v r b (tol c.v c.allowance r.h) X)
    (hF:D.F = a ∘ far r) :
    ∃ err:(ι → ℕ) → ℝ,(∀ x,0 ≤ err x) ∧
      (𝔼 x ∈ grid ι D.m,err x) ≤ 1/2 ∧
      ∀ x,
        c.price c.T ≤ N r b*p.pull (stencil D.g x) c.T+err x ∧
        ∀ W ∈ c.L,N r b*p.pull (stencil D.g x) W ≤ c.price W+err x := by
  refine ⟨fun x => 1/4+D.bill x*A,fun x => add_nonneg (by norm_num)
    (mul_nonneg (D.bill_nonneg x) ok.nn), ?_, ?_⟩
  · rw [expect_add_distrib,expect_const (grid_nonempty D.m_pos), ← expect_mul]
    have := (mul_le_mul_of_nonneg_right D.bill_avg ok.nn).trans ok.small
    linarith only [this]
  intro x
  let q := p.scale (N r b) (by positivity)
  let f := stencil D.g x
  let g := D.y x
  have up W (hW:W ∈ c.L) : q.pull g W ≤ c.price W+c.η := by
    have t := Geodesic.chord p e (fun _ => D.g x) D.F (Frame.time r b) W
    rw [show p.pull (fun _ => D.g x) W = 0 from Laws.colocate Fact.out ..,mul_zero,zero_add] at t
    refine (mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ N r b by positivity)).trans ?_
    rw [← mul_assoc,Frame.n_mul_time,hF,Price.pull_comp]
    exact near.remote _ hW
  have d i j:q.d i j = N r b*dist i j := by rw [← e]; rfl
  have bill:(∑ i,q.d (f i) (g i))*A ≤ D.bill x*A := by
    simp_rw [d]
    exact mul_le_mul_of_nonneg_right (D.loss_le_bill x) ok.nn
  constructor
  · change c.price c.T ≤ q.pull f c.T+_
    rcases le_total (D.bill x) (c.η^2) with small|big
    ·
      have l:c.price c.T - 1/8 ≤ q.pull g c.T := by
        refine c.cert _ (fun i j => ?_) up
        rw [Price.d_pull,d]
        exact le_of_sq_le_sq (by rw [sq_abs]; exact (D.pair_le_bill x i j).trans small) c.pos.le
      have h := ok.motion q g f c.target
      simp_rw [show ∀ i,q.d (g i) (f i) = q.d (f i) (g i)
        from fun _ => (Geometry.wirelaws (Fact.out:Geometry K) q).comm ..] at h
      linarith only [bill,l,h]
    ·
      linarith only [ok.pay.trans (mul_le_mul_of_nonneg_right big ok.nn),
        (q.pull f).nonneg c.T]
  · intro W hW
    change q.pull f W ≤ _
    linarith only [ok.motion q f g hW,up W hW,c.le,bill]
end
section
variable [Fact (Geometry K)] {c:Challenge K ι} {A:ℝ} {r b:Batch}
section
variable [Nonempty ι]
lemma tiles_real (r b:Batch) :
    (#(grid ι (N r b)):ℝ) = N r b*(J ι r b:ℝ) := by
  rw [← Fintype.card_coe]
  exact_mod_cast tiles (ι := ι) r b
lemma core_real (r b:Batch) :
    (#(grid ι (Cube.core r b)):ℝ) =
      N r b*(J ι r b:ℝ)*(1-r.h)^Fintype.card ι := by
  rw [← tiles_real,card_grid,card_grid,Nat.cast_pow,Nat.cast_pow,
    ← mul_pow, ← core_div_N r b,mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')]
end
end
section
variable [Fact Laws] [Fact (Geometry K)] {c:Challenge K ι} {A:ℝ} {r b:Batch}
lemma hull (q:Price K (Sites ι r b)) :
    ∃ (X:Type) (_:MetricSpace X) (_:Fact (Space X)) (p:Price K X)
      (a:Boundary ι r → X) (f:Mesh ι X),
      p.d = dist ∧ p.pull (fill b a f) = q := by
  obtain ⟨X,_,_,p,t,e,h⟩ := Geodesic.realize q
  let a := t ∘ Sum.inl
  let f x := t (.inr (clip _ x))
  refine ⟨X,inferInstance,inferInstance,p,a,f,e, ?_⟩
  have eq:fill b a f = t := by
    ext i
    cases i with
    | inl => rfl
    | inr x =>
      change t (.inr (clip _ x.val)) = _
      rw [clip_val]
  rwa [eq]
section
variable [Nonempty ι]
lemma Ready.tile_bound (ok:Ready c A r) (q:Price K (Sites ι r b))
    (h:c.Near (q.pull Sum.inl))
    (cheap:q (scaffold K ι r b).obj ≤
      J ι r b*(baseline (q.pull Sum.inl)+c.price c.T)) :
    J ι r b*(c.price c.T - 3/4) ≤
      ∑ x:Tile ι r b,q ((device K ι r b).place x c.T) := by
  obtain ⟨X,_,_,p,a,f,e,rfl⟩ := hull q
  have near:c.Near (p.pull a) := by rwa [boundary_fill] at h
  have close : ∀ x ∈ box ι (N r b),
      dist (f x) (a (mark r b x)) ≤ r.h^2*c.allowance := by
    intro x hx
    have t := h.close cheap (⟨x,hx⟩ : Hidden ι r b)
    rw [Price.d_pull,e] at t
    exact t
  obtain ⟨D,hm,hF,smooth⟩ := (near.net e).lower c.allowance_nonneg close
  obtain ⟨err,_,avg,good⟩ := ok.frame e near D hF
  let price x := p.pull (stencil D.g x) c.T
  have lo:c.price c.T - 1/2 ≤ N r b*𝔼 x ∈ grid ι D.m,price x := by
    have hl := expect_le_expect (s := grid ι D.m) (fun x _ => (good x).1)
    rw [expect_const (grid_nonempty D.m_pos),expect_add_distrib, ← mul_expect] at hl
    exact sub_le_iff_le_add.mpr (hl.trans (add_le_add le_rfl avg))
  calc
    _ ≤ J ι r b*((1-r.h)^Fintype.card ι*(N r b*𝔼 x ∈ grid ι D.m,price x)) :=
      mul_le_mul_of_nonneg_left (ok.core.trans
        (mul_le_mul_of_nonneg_left lo (pow_nonneg (sub_nonneg.mpr r.h_le) _))) (by positivity)
    _ = ∑ x ∈ grid ι D.m,price x := by
      rw [← card_mul_expect,hm,core_real]
      ring
    _ ≤ ∑ x ∈ grid ι (N r b),p.pull (stencil f x) c.T :=
      smooth.sum e (by rw [hm,core_L]) c.T
    _ = _ := by
      rw [← sum_attach]
      exact sum_congr rfl fun x _ => (tile_fill p a f x c.T).symm
lemma Ready.lower (ok:Ready c A r) (q:Price K (Sites ι r b))
    (h:c.Near (q.pull Sum.inl)) :
    J ι r b*(baseline (c.ref r)+c.price c.T - 1) ≤
      q (scaffold K ι r b).obj + ∑ x:Tile ι r b,q ((device K ι r b).place x c.T) := by
  have est := (abs_le.mp h.estimate).1
  rcases le_total (q (scaffold K ι r b).obj)
      (J ι r b*(baseline (q.pull Sum.inl)+c.price c.T)) with cheap|expensive
  · refine le_trans ?_ (add_le_add (expense_ge q) (ok.tile_bound q h cheap))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)
  · refine le_add_of_le_of_nonneg (le_trans ?_ expensive) (sum_nonneg fun _ _ => q.nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)
lemma Ready.good (ok:Ready c A r) (b) :
    Good (c.outline r) c.v c.T c.L (device K ι r b) where
  sparse := sparse ..
  rough f p := rough f p
  lower := ok.lower
  upper := by
    intro B' _ f q h
    change Boundary ι r → B' at f
    change c.Near (q.pull f) at h
    have:Nonempty B' := ⟨f (anchor r 0)⟩
    obtain ⟨X,_,_,p,k,e,rfl⟩ := Geodesic.realize q
    rw [← Price.pull_comp] at h
    obtain ⟨D,hm,hF,smooth⟩ := (h.net e).upper b c.allowance_nonneg
    obtain ⟨err,nn,avg,good⟩ := ok.frame e h D hF
    let F:B' ⊕ Hidden ι r b → X := Sum.elim k (fun x => D.g x.val)
    refine ⟨p.pull F,(Price.pull_comp ..).symm, ?_⟩
    have eq:(p.pull F).pull (Sum.map f id) = p.pull (fill b (k ∘ f) D.g) := by
      rw [← Price.pull_comp]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq]
    refine ⟨?_,fun x:Tile ι r b => err x.val,fun x => nn _, ?_, ?_⟩
    · refine (smooth.expense e).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      change _ ≤ baseline (c.ref r)+1
      linarith only [(abs_le.mp h.estimate).2]
    · refine le_trans (sum_attach (grid ι (N r b)) err).le ?_
      change _ ≤ (N r b:ℝ)*(J ι r b:ℝ)
      rw [← tiles_real, ← hm, ← card_mul_expect]
      exact mul_le_of_le_one_right (by positivity) (avg.trans (by norm_num))
    · intro x W hW
      rw [tile_fill]
      exact (good x.val).2 W hW
lemma wins (c:Challenge K ι) : c.Won := by
  obtain ⟨_,r,ok⟩ := prep c
  refine ⟨c.outline r,fun t => ?_⟩
  obtain ⟨b,hb⟩ := Batch.exists_ge t
  exact ⟨device K ι r b,hb.trans (n_le_N ..),ok.good b⟩
end
end
end Challenge
lemma of_estimates [Fact Laws] : Amplification := by
  intro K _ _ e
  have := Fact.mk (Geodesic.geometry e)
  obtain ⟨H,h⟩ := base (K := K)
  exact ⟨H,h.dist,reduction Challenge.wins h,h.profile e⟩
end OAI.Transcendence.Schanuel.Cube
namespace OAI.Transcendence.Tensor.Diagonal
abbrev Port := Fin 4
abbrev Dart (V:Type) := V × Port
variable {I V W α β:Type}
abbrev onDart (f:V → W) (d:Dart V) : Dart W := (f d.1,d.2)
structure Map (V:Type) where
  flip:Dart V → Dart V
  involutive:Function.Involutive flip
structure Env (α:Type) where
  self:α
  nbr:Port → α × Port
def Env.map (f:α → β) (e:Env α) : Env β := ⟨f e.self,fun i => onDart f (e.nbr i)⟩
@[simp] lemma Env.self_map (f:α → β) (e:Env α) : (e.map f).self = f e.self := rfl
@[simp] lemma Env.nbr_map (f:α → β) (e:Env α) (i:Port) :
    (e.map f).nbr i = (f (e.nbr i).1,(e.nbr i).2) := rfl
namespace Map
variable (G:Map V)
@[simp] lemma flip_flip (d:Dart V) : G.flip (G.flip d) = d := G.involutive d
def env (L:V → α) (v:V) : Env α := ⟨L v,fun i => onDart L (G.flip (v,i))⟩
@[simp] lemma env_self (L:V → α) (v:V) : (G.env L v).self = L v := rfl
@[simp] lemma env_nbr (L:V → α) (v:V) (i:Port) :
    (G.env L v).nbr i = (L (G.flip (v,i)).1,(G.flip (v,i)).2) := rfl
def Adj (x y:V) := ∃ i,(G.flip (x,i)).1 = y
def Reach := Relation.ReflTransGen G.Adj
variable {G} {x y z:V}
lemma Reach.refl (x:V) : G.Reach x x := Relation.ReflTransGen.refl
@[simp] lemma reach_refl (G:Map V) (x:V) : G.Reach x x := .refl x
end Map
end OAI.Transcendence.Tensor.Diagonal
end

open OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1
open OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1
open OAI.Transcendence Tensor
private lemma validLayout {S X : Type} (L:Layout S X) :
    L.rel ∈ (layouts S X).choose :=
  ((layouts S X).choose_spec _).mpr
    ⟨L.equivalence,fun _ _ => L.separate,L.glue⟩

private def asLayout {S X:Type} (r:S → X → X → Prop) (h:r ∈ (layouts S X).choose) :
    Layout S X :=
  let u := ((layouts S X).choose_spec _).mp h
  ⟨r,u.1,fun {_ _} => u.2.1 _ _,u.2.2⟩

private lemma resIff {S X Y : Type} (L:Layout S X) (M:Layout S Y) (T:X → ℂ) (U:Y → ℂ) :
    U ∈ (restrictions L.rel M.rel T).choose ↔ L.Res T M U :=
  (restrictions L.rel M.rel T).choose_spec U

open Tensor.WireGeometry Tensor.Diagonal Schanuel Filter
open scoped Classical

private noncomputable def evalOn {S : Type} (P:LogPrice S) (X:Type) [Finite X]
    (r:S → X → X → Prop) (T:X → ℂ) : ℝ :=
  if h:r ∈ (layouts S X).choose then P.val (asLayout r h) T else 0

private lemma evalOn_rel {S X : Type} [Finite X] (P:LogPrice S) (L:Layout S X) (T) :
    evalOn P X L.rel T = P.val L T := dif_pos (validLayout L)

private lemma evalOn_mem {S:Type} (P:LogPrice S) :
    evalOn P ∈ (costs S P.d P.penalty).choose := by
  apply ((costs S P.d P.penalty).choose_spec _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro X Y _ _ L hL M hM T U hu h
    rw [evalOn,dif_pos hM,evalOn,dif_pos hL]
    exact P.restriction hu ((resIff (asLayout L hL) (asLayout M hM) T U).mp h)
  · intro X Y _ _ L hL M hM T U ht hu
    let A := asLayout L hL
    let B := asLayout M hM
    change evalOn P _ (A.prod B).rel (tmul T U) = evalOn P _ A.rel T + evalOn P _ B.rel U
    rw [evalOn_rel,evalOn_rel,evalOn_rel,P.prod A B ht hu]
  · intro X _ L hL T ht n
    let A := asLayout L hL
    change evalOn P _ (A.pow n).rel (tpow T n) = n*evalOn P _ A.rel T
    rw [evalOn_rel,evalOn_rel,P.pow A ht]
  · intro s t X _ _
    exact (evalOn_rel P (Layout.wire s t X) (wire X ℂ)).trans (P.wire s t X)
  · intro X _ L hL T U ht hu h
    simp only [evalOn,dif_pos hL]
    exact P.add (asLayout L hL) ht hu h

private noncomputable def raw (v:Flat.Profile) (X:Type) (r:Plane → X → X → Prop) (T:X → ℂ) : ℝ :=
  if h:r ∈ (layouts Plane X).choose then v.ρ (asLayout r h) T else 0

private lemma raw_rel {X:Type} (v:Flat.Profile) (L:Layout Plane X) (T) :
    raw v X L.rel T = v.ρ L T := dif_pos (validLayout L)

private lemma raw_profile (v:Flat.Profile) : raw v ∈ (profiles Plane).choose := by
  apply ((profiles Plane).choose_spec _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro X _ _ r h T
    rw [raw,dif_pos h]
    exact v.nonneg _ _
  · intro X _ _ r h
    rw [raw,dif_pos h]
    exact v.zero _
  · intro X Y _ _ _ _ r hr s hs T U h
    simp only [raw,dif_pos hs,dif_pos hr]
    exact v.mono ((resIff (asLayout r hr) (asLayout s hs) T U).mp h)
  · intro I _ X _ _ r hr T
    let L := fun i => asLayout (r i) (hr i)
    change raw v _ (Layout.pi L).rel (tpi T) = ∏ i,raw v _ (L i).rel (T i)
    simp only [raw_rel,v.prod]
  · intro s
    obtain ⟨c,hc,h⟩ := v.weak s
    refine ⟨c,hc,?_⟩
    intro X _ _ r hr hs I _ _ T
    simp only [raw,dif_pos hr]
    exact h (asLayout r hr) hs T

private lemma raw_height (h:TensorHeight.HeightObstruction) :
    heightProfiles.choose.Nonempty := by
  obtain ⟨v,tight,conic,height⟩ := h
  refine ⟨raw v,heightProfiles.choose_spec _ |>.mpr ⟨?_,?_⟩⟩
  · apply (planeProfiles.choose_spec _).mpr
    refine ⟨raw_profile v,?_,?_⟩
    · intro a b
      refine Eq.trans ?_ ((congrArg (Real.logb 2)
        (raw_rel v (Flat.sh {a,b} Bool) (shared _ _ ℂ))).trans (tight a b))
      congr 2
      funext x
      simp only [shared]
      split <;> simp_all only
    · intro S X _ _ L hL T p q a b ha hb
      let M := asLayout L hL
      change Real.logb 2 (raw v X (M.map fun i => a • p i+b • q i).rel T) ≤
        a*Real.logb 2 (raw v X (M.map p).rel T)+b*Real.logb 2 (raw v X (M.map q).rel T)
      simp only [raw_rel]
      exact conic M T p q ha hb
  · intro X _ _ r hr T ht hi a b δ hd ha he
    let L := asLayout r hr
    apply height L T ht hi a b δ hd ha
    filter_upwards [he] with n hn
    dsimp only at hn ⊢
    have eq : (fun s (x y : Fin n → X) => ∀ i,r s (x i) (y i)) = (L.pow n).rel := rfl
    have eq' : r = L.rel := rfl
    rw [eq,eq'] at hn
    simp only [raw_rel] at hn
    exact hn

theorem OMA.solution : OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1_H4_R1.H3 := by
  intro geometry forbid
  have pg : PriceGeometry := by
    constructor
    intro S _ _ P
    obtain ⟨a,b,c,d,e⟩ := geometry S P.d P.penalty P.penalty_nonneg ⟨_,evalOn_mem P⟩
    exact ⟨⟨a,b,c⟩,d,e⟩
  have nc : NoCrossing := by
    constructor
    intro rule
    apply forbid
    intro A D hD
    obtain ⟨C,h⟩ := rule A D hD
    refine ⟨C,h.mono ?_⟩
    rintro w ⟨r,t,hr,hs,he⟩
    exact ((crossingWidths A C D).choose_spec w).mpr
      ⟨r,fun i => (t i).u,fun i => (t i).v,fun i => (t i).e,
        fun i => (t i).t₁,fun i => (t i).t₂,fun i => (t i).t₃,fun i => (t i).t₄,
        hr,fun i => (t i).width,hs,he⟩
  have laws := @TensorPrice.of_estimates ⟨nc⟩ ⟨pg⟩
  exact raw_height (TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates ⟨laws⟩))
