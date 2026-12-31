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
namespace OAI.ABC
structure Scale where
 S:ℝ
 hS:10^10 ≤ S
 n:ℕ
 hn:1 ≤ n
namespace Scale
variable (σ:Scale)
def zeta:ℝ:=1/σ.S
def B:ℝ:=σ.S^200
def mstar:ℕ := ⌈Real.exp (100*σ.n*σ.B)⌉₊
def separation:ℝ:=1+64*σ.mstar/σ.zeta
def N:ℕ := ⌈Real.exp (1000*σ.n*σ.B)⌉₊
def beta:ℝ:=1/σ.S^10
def lam:ℝ:=1/σ.S^5
def kappa:ℝ:=σ.S^11
def cmask:ℝ:=σ.S^20
end Scale
end OAI.ABC
section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.Transcendence.Arith
section
variable (K:Type*) [Field K] [NumberField K]
abbrev FinPlace:=HeightOneSpectrum (𝓞 K)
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
lemma natCast_mem (n:ℕ) : (n:𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n:=by
 rw [← Int.cast_natCast,v.intCast_mem,Int.natCast_dvd_natCast]
lemma prime_mem_iff (n:ℕ) (hn:n.Prime) :
   (n:𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n:=by
 rw [natCast_mem,Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int:v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val:ℤ)} :=
 (Int.ideal_span_absNorm_eq_self _).symm
abbrev place:Place K := .fin v
def e:ℕ:=v.asIdeal.ramificationIdx ℤ
def f:ℕ:=v.asIdeal.inertiaDeg ℤ
def deg:ℕ:=v.e*v.f
lemma e_pos:0 < v.e:=by
 let:AddMonoid.FG (𝓞 K):=AddMonoid.fg_of_addGroup_fg
 exact Ideal.ramificationIdx_pos ..
lemma f_pos:0 < v.f:=by
 let:AddMonoid.FG (𝓞 K):=AddMonoid.fg_of_addGroup_fg
 exact Ideal.inertiaDeg_pos ..
lemma deg_pos:0 < v.deg:=Nat.mul_pos v.e_pos v.f_pos
def mathlib:FinitePlace K:=FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq:Ideal.absNorm v.asIdeal = v.resPrime.val^v.f :=
 (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
   IsNonarchimedean (fun x=>v.mathlib.val x^(v.deg:ℝ)⁻¹):=by
 intro x y
 rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
 · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
 · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
def abv:AbsoluteValue K ℝ where
 toFun x:=v.mathlib.val x^(v.deg:ℝ)⁻¹
 map_mul' x y :=
   (congrArg (fun r:ℝ=>r^(v.deg:ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
     (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
 nonneg' x:=Real.rpow_nonneg (v.mathlib.val.nonneg x) _
 eq_zero' x :=
   (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
     ⟨fun h=>v.mathlib.val.eq_zero.mp h.1,
       fun h=>⟨v.mathlib.val.eq_zero.mpr h,inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
 add_le' _ _:=v.isNonarchimedean'.add_le
   (fun x=>Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean:IsNonarchimedean v.abv:=v.isNonarchimedean'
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
def abv:AbsoluteValue K ℝ:=match v with
 | .inf w=>w.val
 | .fin w=>w.abv
def deg:ℕ:=match v with
 | .inf w=>w.mult
 | .fin w=>w.deg
def base:Option Nat.Primes:=match v with
 | .inf _=>none
 | .fin w=>some w.resPrime
def IsInf:Prop:=v.base = none
def weight:ℝ:=v.deg/(Module.finrank ℚ K:ℝ)
section
variable (w:InfinitePlace K) (z:FinPlace K)
@[simp] lemma abv_inf:(inf w).abv = w.val:=rfl
@[simp] lemma abv_fin:(fin z).abv = z.abv:=rfl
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
@[simp] lemma deg_inf:(inf w).deg = w.mult:=rfl
@[simp] lemma deg_fin:(fin z).deg = z.deg:=rfl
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
@[simp] lemma base_inf:(inf w).base = none:=rfl
@[simp] lemma base_fin:(fin z).base = some z.resPrime:=rfl
@[simp] lemma isInf_inf:(inf w).IsInf:=rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf:=Option.some_ne_none _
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
@[simp] lemma _root_.OAI.Transcendence.Arith.FinPlace.place_eq:z.place = fin z:=rfl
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
lemma deg_pos:0 < v.deg:=by
 cases v with
 | inf _=>exact InfinitePlace.mult_pos
 | fin w=>exact w.deg_pos
lemma weight_pos:0 < v.weight:=by
 rw [weight]
 have:=v.deg_pos
 have:0 < Module.finrank ℚ K:=Module.finrank_pos
 positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv:=by
 cases v with
 | inf _=>simp at h
 | fin w=>exact w.isNonarchimedean
end Place
lemma FinPlace.abv_lt_one_iff (v:FinPlace K) (x:𝓞 K) :
   v.abv (x:K) < 1 ↔ x ∈ v.asIdeal:=by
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
lemma ext {L M:Layout S X} (h : ∀ s x y,L.rel s x y ↔ M.rel s x y) : L = M:=by
 have:L.rel = M.rel:=by funext s x y; exact propext (h s x y)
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
 rel t x y:=t = s → x = y
 equivalence _ :=
   ⟨fun _ _=>rfl,fun h e=>(h e).symm,fun h k e=>(h e).trans (k e)⟩
 separate h:=h s rfl
 glue _ f:=⟨_,fun _ e=>congrArg f e.symm⟩
def subsingle (S X:Type) [Subsingleton X] : Layout S X where
 rel _ _ _:=True
 equivalence _:=⟨fun _=>⟨⟩,id,fun _=>id⟩
 separate _:=Subsingleton.elim ..
 glue x _:=⟨x,fun _=>⟨⟩⟩
def prod (L:Layout S X) (M:Layout S Y) : Layout S (X × Y) where
 rel s a b:=L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
 equivalence s :=
   ⟨fun a=>⟨L.refl s a.1,M.refl s a.2⟩,
     fun h=>⟨L.symm h.1,M.symm h.2⟩,
     fun h k=>⟨L.trans h.1 k.1,M.trans h.2 k.2⟩⟩
 separate h:=Prod.ext (L.separate fun s=>(h s).1) (M.separate fun s=>(h s).2)
 glue a f:=by
   obtain ⟨x,hx⟩:=L.glue a.1 fun s=>(f s).1
   obtain ⟨y,hy⟩:=M.glue a.2 fun s=>(f s).2
   exact ⟨(x,y),fun s=>⟨hx s,hy s⟩⟩
def pi {A:I → Type} (L : ∀ i,Layout S (A i)) : Layout S (∀ i,A i) where
 rel s a b := ∀ i,(L i).rel s (a i) (b i)
 equivalence s :=
   ⟨fun a i=>(L i).refl s (a i),
     fun h i=>(L i).symm (h i),
     fun h k i=>(L i).trans (h i) (k i)⟩
 separate h:=funext fun i=>(L i).separate fun s=>h s i
 glue a f:=by
   obtain ⟨x,hx⟩:=Classical.axiomOfChoice fun i=>(L i).glue (a i) fun s=>f s i
   exact ⟨x,fun s i=>hx i s⟩
def comap (L:Layout S X) (e:Y ≃ X) : Layout S Y where
 rel s a b:=L.rel s (e a) (e b)
 equivalence s:=⟨fun a=>L.refl s (e a),fun h=>L.symm h,fun h k=>L.trans h k⟩
 separate h:=e.injective (L.separate h)
 glue a f:=by
   obtain ⟨x,hx⟩:=L.glue (e a) fun s=>e (f s)
   exact ⟨e.symm x,by simpa only [Equiv.apply_symm_apply]⟩
def map (L:Layout S X) (f:S → S') : Layout S' X where
 rel t x y := ∀ s,f s = t → L.rel s x y
 equivalence t :=
   ⟨fun x s _=>L.refl s x,
     fun h s e=>L.symm (h s e),
     fun h k s e=>L.trans (h s e) (k s e)⟩
 separate h:=L.separate fun s=>h (f s) s rfl
 glue x g:=by
   obtain ⟨y,hy⟩:=L.glue x fun s=>g (f s)
   exact ⟨y,fun t s e=>e ▸ hy s⟩
abbrev pow (L:Layout S X) (n:ℕ) : Layout S (Fin n → X):=pi (fun _=>L)
abbrev wire (s t:S) (X:Type):=(atom s X).prod (atom t X)
abbrev triple (s t u:S) (X:Type):=(atom s X).prod (wire t u X)
abbrev shared (f:I → S) (X:Type):=pi (fun i=>atom (f i) X)
variable (L:Layout S X) (M:Layout S Y)
@[simp]
lemma rel_pi {A:I → Type} (Ls : ∀ i,Layout S (A i)) (s:S) (a b : ∀ i,A i) :
   (pi Ls).rel s a b ↔ ∀ i,(Ls i).rel s (a i) (b i):=Iff.rfl
@[simp]
lemma rel_comap (e:Y ≃ X) (s:S) (a b:Y) :
   (L.comap e).rel s a b ↔ L.rel s (e a) (e b):=Iff.rfl
@[simp]
lemma rel_map (f:S → S') (t:S') (x y:X) :
   (L.map f).rel t x y ↔ ∀ s,f s = t → L.rel s x y:=Iff.rfl
def supp:Set S := {s | ∃ x y, ¬ L.rel s x y}
lemma rel_of_notMem {s:S} (h:s ∉ L.supp) (x y:X) : L.rel s x y :=
 Classical.byContradiction fun hn=>h ⟨x,y,hn⟩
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
   L.Res T M U ↔ ∃ f:X × Y → K,(L.prod M).Pure f ∧ ∀ y,U y = ∑ x,T x*f (x,y):=by
 simp only [Res,finsum_eq_sum_of_fintype]
end Layout
def tmul [Mul K] (T:X → K) (U:Y → K) : X × Y → K :=
 fun p=>T p.1*U p.2
def tpi [Fintype I] {A:I → Type} [CommMonoid K]
   (T : ∀ i,A i → K) : (∀ i,A i) → K :=
 fun x => ∏ i,T i (x i)
abbrev tpow [CommMonoid K] (T:X → K) (n:ℕ) : (Fin n → X) → K :=
 tpi (fun _=>T)
@[simp] lemma tmul_apply [Mul K] (T:X → K) (U:Y → K) (p:X × Y) :
   tmul T U p = T p.1*U p.2:=rfl
@[simp] lemma tpi_apply [Fintype I] {A:I → Type} [CommMonoid K]
   (T : ∀ i,A i → K) (x : ∀ i,A i) :
   tpi T x = ∏ i,T i (x i):=rfl
lemma tpow_apply [CommMonoid K] (T:X → K) (n:ℕ) (x:Fin n → X) :
   tpow T n x = ∏ i,T (x i):=rfl
open Classical
def wire (X K:Type) [Zero K] [One K] : X × X → K :=
 fun p=>if p.1 = p.2 then 1 else 0
def triple (X K:Type) [Zero K] [One K] : X × X × X → K :=
 fun p=>if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0
def shared (I X K:Type) [Zero K] [One K] : (I → X) → K :=
 fun p=>if ∀ i j,p i = p j then 1 else 0
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor
abbrev Plane:=EuclideanSpace ℝ (Fin 2)
variable {S X:Type}
def bits (X:Type) : ℝ:=Real.logb 2 (Nat.card X)
def perim3 [Dist S] (a b c:S):=(dist a b+dist b c+dist c a)/2
structure Wires (S:Type) where
 E:Type
 [finE:Fintype E]
 src:E → S
 dst:E → S
 alphabet:E → Type
 [finA : ∀ i,Fintype (alphabet i)]
 [nonempty : ∀ i,Nonempty (alphabet i)]
instance inst_Wires_finE:type_of% @Wires.finE := @Wires.finE
instance inst_Wires_finA:type_of% @Wires.finA := @Wires.finA
instance inst_Wires_nonempty:type_of% @Wires.nonempty := @Wires.nonempty
namespace Wires
variable (W:Wires S)
abbrev Index := ∀ i,W.alphabet i × W.alphabet i
def layout:Layout S W.Index :=
 Layout.pi fun i=>Layout.wire (W.src i) (W.dst i) (W.alphabet i)
def tensor (K:Type) [CommSemiring K] : W.Index → K :=
 tpi fun i=>wire (W.alphabet i) K
def cost [Dist S] : ℝ :=
 ∑ i,dist (W.src i) (W.dst i)*bits (W.alphabet i)
end Wires
variable [Dist S]
def Supply (L:Layout S X) (T:X → ℂ) (p:ℝ) : Prop :=
 ∃ W:Wires S,W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T
def ShortSupply (L:Layout S X) (T:X → ℂ) (p r:ℝ) : Prop :=
 ∃ (I:Type) (_:Fintype I) (U:I → X → ℂ),
   (Fintype.card I:ℝ) ≤ (2:ℝ)^r ∧ (∀ i,Supply L (U i) p) ∧ T = ∑ i,U i
def TP (L:Layout S X) (T:X → ℂ) (p:ℝ) : Prop :=
 ∀ ε:ℝ,0 < ε → ∀ᶠ n:ℕ in Filter.atTop,
   ShortSupply (L.pow n) (tpow T n) ((p+ε)*n) (ε*n)
structure Width (A:Set S) (w:ℝ) : Prop where
 nonneg:0 ≤ w
 tp {I:Type} [Finite I] (f:I → S) (hf : ∀ i,f i ∈ A)
   (X:Type) [Finite X] :
   TP (Layout.shared f X) (shared I X ℂ) (w*bits X)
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
def logBot (x:ℝ) : WithBot ℝ:=if x = 0 then ⊥ else Real.log x
def expBot (x:WithBot ℝ) : ℝ:=WithBot.recBotCoe 0 Real.exp x
def scaleBot (a:ℝ) (x:WithBot ℝ) : WithBot ℝ:=x.map (a * ·)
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
structure LocalPrice {S K:Type} [Field K] (W:Finset S → ℝ) (v:AbsoluteValue K ℝ)
   extends FlexPrice S v where
 width_nonneg (s:Finset S) (hs:s.Nonempty) : 0 ≤ W s
 width_singleton (a:S) : W {a} = 0
 val_wire [DecidableEq S] (a b:S) (X:Type) [Finite X] [Nonempty X] :
   val (Layout.wire a b X) (wire X K) = ↑(W {a,b} * Real.log (Nat.card X))
 val_sum_le {X I:Type} [Finite X] [Fintype I] {s:Finset S} {L:Layout S X}
     (hs:s.Nonempty) (hL:L.supp ⊆ s) {T:I → X → K}
     {b:WithBot ℝ} (h : ∀ i,val L (T i) ≤ b) :
   val L (∑ i,T i) ≤ b + ↑(W s*Real.log (Fintype.card I))
structure Price {S K:Type} [Field K] (W:Finset S → ℝ) (v:AbsoluteValue K ℝ)
   extends FlexPrice S v where
 width_nonneg (s:Finset S) (hs:s.Nonempty) : 0 ≤ W s
 width_singleton (a:S) : W {a} = 0
 direct {X I:Type} [Finite X] [Fintype I] {s:Finset S} {L:Layout S X}
     {T:I → X → K} (hs:s.Nonempty) (hL:L.supp ⊆ s) (hT:IsBlock s L T) :
   val L (∑ i,T i) = soft (W s) (fun i=>val L (T i))
def FlexPrice.real {S K X:Type} [Field K] {v:AbsoluteValue K ℝ}
   (P:FlexPrice S v) [Finite X] (L:Layout S X) (T:X → K) : ℝ :=
 (P.val L T).unbotD 0
abbrev PlanePrice {K:Type} [Field K] (v:AbsoluteValue K ℝ):=Price Flat.width v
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
def abv (v:Place K) : AbsoluteValue K ℝ:=v.abv
def IsArch (v:Place K) : Prop:=v.IsInf
def mean (f:Place K → ℝ) : ℝ := ∑ᶠ v,v.weight*f v
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
abbrev Light (f:Place K → ℝ) : Prop:=Function.HasFiniteSupport f
def arch (v:Place K) (c:ℝ) : ℝ:=if IsArch v then c else 0
end OAI.Transcendence.Arith.Gauge
namespace OAI.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
universe u v
variable {K:Type u} [Field K] [NumberField K]
lemma mean_place (f:Place K → ℝ) :
   mean f = ∑ᶠ w,w.weight*f w:=rfl
end OAI.Transcendence.Arith.Gauge
namespace OAI.ABC
open NumberField
open OAI.Transcendence.Arith
structure LooseProbeData (K:Type) [Field K] [NumberField K] (σ:Scale)
   (Label:Type:=Fin σ.N) where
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
instance inst_LooseProbeData_rowDec:type_of% @LooseProbeData.rowDec := @LooseProbeData.rowDec
instance inst_LooseProbeData_colDec:type_of% @LooseProbeData.colDec := @LooseProbeData.colDec
instance inst_LooseProbeData_altDec:type_of% @LooseProbeData.altDec := @LooseProbeData.altDec
instance inst_LooseProbeData_rowNe:type_of% @LooseProbeData.rowNe := @LooseProbeData.rowNe
instance inst_LooseProbeData_colNe:type_of% @LooseProbeData.colNe := @LooseProbeData.colNe
instance inst_LooseProbeData_altNe:type_of% @LooseProbeData.altNe := @LooseProbeData.altNe
variable {K:Type} [Field K] [NumberField K] {σ:Scale} {L L':Type}
def LooseProbeData.Saves (d:LooseProbeData K σ L) (i:L) : Prop :=
 ∃ f:Place K → ℝ,Gauge.Light f ∧
   Gauge.mean f ≤ -σ.zeta*d.h i ∧
   ∀ v, ∃ l, ∀ r c,v.abv (d.probe i l r c:K) ≤ Real.exp (f v)
structure LooseProbeData.Wins (d:LooseProbeData K σ) (i:Fin σ.N) : Prop where
 sep : ∀ j,j < i → σ.separation*d.h j ≤ d.h i
 saving:d.Saves i
structure ProbeData (K:Type) [Field K] [NumberField K] (σ:Scale) extends
   LooseProbeData K σ where
 h_sep : ∀ i j,i < j → σ.separation*h i ≤ h j
 saving : ∀ i,toLooseProbeData.Saves i
lemma ProbeData.wins (d:ProbeData K σ) (i:Fin σ.N) : d.Wins i where
 sep j:=d.h_sep j i
 saving:=d.saving i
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
   piKronecker A x y = ∏ i,A i (x i) (y i):=rfl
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
         = piKronecker (fun j=>proj*P j) ⊗ₖ (1:Matrix D D k))
end OAI.ABC.Decoder
namespace OAI.ABC.Transport
variable {ι κ τ G V B K:Type}
def discrepancy [Ring K] (x y:ι → Matrix V B K) (R:Matrix ι ι K) :
   Matrix (ι × V) (ι × B) K :=
 Matrix.of fun (i,v) (j,b)=>R i j*(x j v b - y i v b)
def red (p:ℕ) (R:Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
 R.map (Int.castRingHom (ZMod p))
def RowCost [Fintype κ] (R:Matrix ι κ ℤ) (h:ℝ) : Prop :=
 ∀ i, ∑ j, |(R i j:ℝ)| ≤ Real.exp h
def EvenFibers (f:κ → ι) : Prop :=
 ∀ a b,Nat.card {j // f j = a} = Nat.card {j // f j = b}
end OAI.ABC.Transport
namespace OAI.ABC.Cost
open OAI.Transcendence.MatrixApprox (LowRank)
variable {I X Y F:Type} {n:ℕ}
def vcat (A:I → Matrix Y X F) : Matrix (I × Y) X F :=
 Matrix.of fun p x=>A p.1 p.2 x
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
   (σ:Scale) (Label:Type:=Fin σ.N) extends LooseProbeData K σ Label where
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
instance inst_decD:type_of% @decD := @decD
instance inst_inhD:type_of% @inhD := @inhD
instance inst_finMinus:type_of% @finMinus := @finMinus
instance inst_decMinus:type_of% @decMinus := @decMinus
instance inst_inhMinus:type_of% @inhMinus := @inhMinus
instance inst_finPlus:type_of% @finPlus := @finPlus
instance inst_decPlus:type_of% @decPlus := @decPlus
instance inst_inhPlus:type_of% @inhPlus := @inhPlus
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
 decode:Decoder.HasDecode σ.beta (fun i a=>(d.probe i a).map red) d.first π Fplus
instance inst_Residue_finV:type_of% @Residue.finV := @Residue.finV
instance inst_Residue_finB:type_of% @Residue.finB := @Residue.finB
instance inst_Residue_decV:type_of% @Residue.decV := @Residue.decV
instance inst_Residue_decB:type_of% @Residue.decB := @Residue.decB
instance inst_Residue_inhV:type_of% @Residue.inhV := @Residue.inhV
instance inst_Residue_inhB:type_of% @Residue.inhB := @Residue.inhB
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
def A (_s:Scene) : Plane:=pt (-1) 0
def L:Plane:=pt 0 s.t
def M:Plane:=pt 1 s.t
def T:Plane:=pt (1+s.g) 0
def sites:Finset Plane := {s.A,s.L,s.M,s.T}
@[simp] lemma A_mem:s.A ∈ s.sites:=by simp [sites]
@[simp] lemma L_mem:s.L ∈ s.sites:=by simp [sites]
@[simp] lemma M_mem:s.M ∈ s.sites:=by simp [sites]
@[simp] lemma T_mem:s.T ∈ s.sites:=by simp [sites]
lemma sites_nonempty:s.sites.Nonempty:=⟨_,s.A_mem⟩
def L0 (_s:Scene) : Plane:=pt 0 0
def M0 (_s:Scene) : Plane:=pt 1 0
def flat:Scene:=⟨s.g,0,s.gone,by constructor <;> norm_num⟩
def flip:Scene:=⟨s.g, -s.t,s.gone,by
 constructor <;> linarith only [s.th.1,s.th.2]⟩
lemma mid_L :
   (1/2:ℝ) • s.L+(1/2:ℝ) • s.flip.L = s.flat.L:=by
 ext i
 fin_cases i <;> simp [L,pt,flat,flip]
lemma mid_M :
   (1/2:ℝ) • s.M+(1/2:ℝ) • s.flip.M = s.flat.M:=by
 ext i
 fin_cases i <;> norm_num [M,pt,flat,flip]
lemma dist_pt (x y x' y':ℝ) :
   dist (pt x y) (pt x' y') = Real.sqrt ((x' - x)^2+(y' - y)^2):=by
 rw [dist_comm,EuclideanSpace.dist_eq]
 simp [pt,Fin.sum_univ_two,Real.dist_eq]
lemma dist_AT:dist s.A s.T = 2+s.g:=by
 rw [A,T,dist_pt,sub_self,pow_two (0:ℝ),zero_mul,add_zero,
     show 1+s.g - -1 = 2+s.g by ring]
 exact Real.sqrt_sq (by linarith only [s.gone])
lemma dist_LM:dist s.L s.M = 1:=by
 rw [L,M,dist_pt]
 simp
lemma dist_AL0:dist s.A s.L0 = 1:=by
 rw [A,L0,dist_pt]
 simp
lemma dist_M0T:dist s.M0 s.T = s.g:=by
 rw [M0,T,dist_pt]
 simp [Real.sqrt_sq (show 0 ≤ s.g from zero_le_one.trans s.gone)]
lemma dist_AL:dist s.A s.L = Real.sqrt (1+s.t^2):=by
 rw [A,L,dist_pt]
 simp
lemma dist_MT:dist s.M s.T = Real.sqrt (s.g^2+s.t^2):=by
 rw [M,T,dist_pt]
 simp
lemma dist_AM:dist s.A s.M = Real.sqrt (4+s.t^2):=by
 rw [A,M,dist_pt]
 norm_num
lemma dist_flip_AL:dist s.flip.A s.flip.L = dist s.A s.L:=by
 rw [dist_AL,dist_AL]
 simp [flip]
lemma dist_flip_MT:dist s.flip.M s.flip.T = dist s.M s.T:=by
 rw [dist_MT,dist_MT]
 simp [flip]
lemma gap {a b:ℝ} (ha:0 < a) :
   Real.sqrt (a^2+b^2) - a ∈ Set.Icc 0 (b^2/(2*a)):=by
 constructor
 · rw [sub_nonneg]
   exact (Real.sqrt_sq ha.le).symm.trans_le
     (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
 · refine (le_div_iff₀ (by positivity:0 < 2*a)).mpr ?_
   linarith only [sq_nonneg (Real.sqrt (a^2+b^2) - a),
     Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)]
lemma al:dist s.A s.L - 1 ∈ Set.Icc 0 (s.t^2/2):=by
 rw [dist_AL]
 simpa using gap (b:=s.t) zero_lt_one
lemma mt:dist s.M s.T - s.g ∈ Set.Icc 0 (s.t^2/(2*s.g)):=by
 rw [dist_MT]
 exact gap (zero_lt_one.trans_le s.gone)
lemma mt':(dist s.M s.T - s.g)*s.g ≤ s.t^2/2:=by
 have:=s.mt.2
 rw [← div_div,le_div_iff₀ (zero_lt_one.trans_le s.gone)] at this
 exact this
lemma am:2+s.t^2/5 ≤ dist s.A s.M:=by
 rw [dist_AM]
 refine Real.le_sqrt_of_sq_le ?_
 have h:s.t^2 ≤ 1:=by
   linarith only [mul_nonneg (sub_nonneg.mpr s.th.1) (sub_nonneg.mpr s.th.2)]
 linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s.t),sq_nonneg s.t]
def ofScale (S:ℝ) (hS:1 ≤ S) : Scene :=
 have hs:1 ≤ S^40:=one_le_pow₀ hS
 ⟨S^20,1/S^40,one_le_pow₀ hS,
   (show 0 ≤ 1/S^40 from by positivity).trans' (by norm_num),
   (div_le_one (zero_lt_one.trans_le hs)).mpr hs⟩
end Scene
end OAI.ABC.Cost
namespace OAI.Transcendence.Tensor.Layout
variable {S S' S'' X Y Z I K:Type}
variable {A:I → Type}
variable (L:Layout S X) (M:Layout S Y) (N:Layout S Z) (D : ∀ i,Layout S (A i))
lemma supp_atom (s:S) (X:Type) : (atom s X).supp ⊆ {s}:=by
 rintro t ⟨x,y,h⟩
 change t = s
 exact Classical.byContradiction fun h'=>h fun e=>(h' e).elim
lemma supp_prod:(L.prod M).supp ⊆ L.supp ∪ M.supp:=by
 rintro s ⟨x,y,h⟩
 by_cases h1:L.rel s x.1 y.1
 · exact Or.inr ⟨x.2,y.2,fun h2=>h ⟨h1,h2⟩⟩
 · exact Or.inl ⟨x.1,y.1,h1⟩
lemma supp_pi:(pi D).supp ⊆ ⋃ i,(D i).supp:=by
 rintro s ⟨x,y,h⟩
 rw [rel_pi] at h
 obtain ⟨i,hi⟩:=not_forall.mp h
 exact Set.mem_iUnion.mpr ⟨i,x i,y i,hi⟩
lemma supp_pow (n:ℕ) : (L.pow n).supp ⊆ L.supp :=
 (supp_pi _).trans (Set.iUnion_subset fun _=>Set.Subset.rfl)
@[simp]
lemma supp_comap (e:Y ≃ X) : (L.comap e).supp = L.supp:=by
 ext s
 constructor
 · rintro ⟨x,y,h⟩
   exact ⟨_,_,h⟩
 · rintro ⟨x,y,h⟩
   exact ⟨e.symm x,e.symm y,by simpa⟩
@[simp]
lemma supp_map (f:S → S') : (L.map f).supp = f '' L.supp:=by
 ext t
 constructor
 · rintro ⟨x,y,h⟩
   rw [rel_map] at h
   obtain ⟨s,hs⟩:=not_forall.mp h
   obtain ⟨he,hn⟩:=Classical.not_imp.mp hs
   exact ⟨s,⟨x,y,hn⟩,he⟩
 · rintro ⟨s,⟨x,y,h⟩,rfl⟩
   exact ⟨x,y,fun h'=>h (h' s rfl)⟩
lemma injOn_rel:Set.InjOn L.rel L.supp:=by
 classical
 rintro s ⟨x,y,h⟩ t - e
 by_contra hne
 obtain ⟨z,hz⟩:=L.glue x fun i=>if i = s then x else y
 have hs:L.rel s z x:=by simpa using hz s
 have ht:L.rel s z y:=by rw [e]; simpa [Ne.symm hne] using hz t
 exact h (L.trans (L.symm hs) ht)
lemma finite_supp [Finite X] : L.supp.Finite :=
 Set.finite_univ.of_injOn (fun _ _=>Set.mem_univ _) L.injOn_rel
@[simp] lemma map_id:L.map id = L:=by
 refine Layout.ext fun s x y => ?_
 simp
lemma map_comp (f:S → S') (g:S' → S'') : L.map (g ∘ f) = (L.map f).map g:=by
 refine Layout.ext fun s x y => ?_
 constructor
 · intro h t ht u hu
   exact h u ((congrArg g hu).trans ht)
 · intro h u hu
   exact h (f u) hu u rfl
@[simp]
lemma map_atom (s:S) (X:Type) (f:S → S') :
   (atom s X).map f = atom (f s) X:=by
 refine Layout.ext fun t x y => ?_
 constructor
 · exact fun h e=>h s e.symm rfl
 · intro h u e e'
   exact h (e.symm.trans (congrArg f e'))
@[simp]
lemma map_prod (f:S → S') :
   (L.prod M).map f = (L.map f).prod (M.map f):=by
 refine Layout.ext fun s x y => ?_
 exact ⟨fun h=>⟨fun t e=>(h t e).1,fun t e=>(h t e).2⟩,
   fun h t e=>⟨h.1 t e,h.2 t e⟩⟩
@[simp]
lemma map_pi (f:S → S') :
   (pi D).map f = pi (fun i=>(D i).map f):=by
 refine Layout.ext fun s x y => ?_
 exact ⟨fun h i t e=>h t e i,fun h t e i=>h i t e⟩
@[simp]
lemma map_comap (f:S → S') (e:Y ≃ X) :
   (L.comap e).map f = (L.map f).comap e:=by
 refine Layout.ext fun _ _ _ => ?_; exact Iff.rfl
lemma map_congr {f g:S → S'} (h:Set.EqOn f g L.supp) : L.map f = L.map g:=by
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
lemma local_id:L.Local L id:=fun _ _ _=>id
lemma local_const (y:Y) : L.Local M (fun _=>y):=fun s _ _ _=>M.refl s y
lemma local_fst:(L.prod M).Local L Prod.fst:=fun _ _ _ h=>h.1
lemma local_snd:(L.prod M).Local M Prod.snd:=fun _ _ _ h=>h.2
lemma local_eval (i:I) : (pi D).Local (D i) (fun x=>x i):=fun _ _ _ h=>h i
lemma local_comap (e:Y ≃ X) : (L.comap e).Local L e:=fun _ _ _=>id
lemma local_atom_iff (s:S) (f:X → Y) : L.Local (atom s Y) f ↔ L.At s f:=by
 constructor
 · exact fun h x y e=>h s e rfl
 · rintro h _ _ _ e rfl
   exact h _ _ e
lemma at_atom (s:S) (f:X → Y) : (atom s X).At s f :=
 fun _ _ e=>congrArg f (e rfl)
section
variable {L M N D}
lemma At.local_atom {s:S} {f:X → Y} (h:L.At s f) : L.Local (atom s Y) f :=
 (L.local_atom_iff s f).mpr h
lemma Local.comp {g:Y → Z} {f:X → Y} (hg:M.Local N g) (hf:L.Local M f) :
   L.Local N (fun x=>g (f x)) :=
 fun s _ _ e=>hg s (hf s e)
lemma At.pull {s:S} {g:Y → K} {f:X → Y} (hg:M.At s g) (hf:L.Local M f) :
   L.At s (fun x=>g (f x)) :=
 fun _ _ e=>hg _ _ (hf s e)
lemma At.then_apply {s:S} {f:X → Y} (hf:L.At s f) (g:Y → Z) :
   L.At s (fun x=>g (f x)):=fun _ _ e=>congrArg g (hf _ _ e)
lemma Local.prod {f:X → Y} {g:X → Z} (hf:L.Local M f) (hg:L.Local N g) :
   L.Local (M.prod N) (fun x=>(f x,g x)) :=
 fun s _ _ e=>⟨hf s e,hg s e⟩
lemma local_pi {f:X → ∀ i,A i} (h : ∀ i,L.Local (D i) (fun x=>f x i)) :
   L.Local (pi D) f :=
 fun s _ _ e i=>h i s e
lemma Local.map {f:X → Y} (h:L.Local M f) (g:S → S') :
   (L.map g).Local (M.map g) f:=fun _ _ _ e s es=>h s (e s es)
lemma At.map {s:S} {f:X → K} (h:L.At s f) (g:S → S') :
   (L.map g).At (g s) f:=fun _ _ e=>h _ _ (e s rfl)
lemma Local.rel_iff {f:X → Y} (h:L.Local M f) (hf:Function.Injective f)
   (s:S) (x y:X) :
   M.rel s (f x) (f y) ↔ L.rel s x y:=by
 refine ⟨?_,fun e=>h s e⟩
 intro e
 classical
 obtain ⟨z,hz⟩:=L.glue x fun t=>if t = s then x else y
 have hs:L.rel s z x:=by simpa using hz s
 have he:f z = f y:=by
   apply M.separate
   intro t
   by_cases et:t = s
   · subst t
     exact M.trans (h s hs) e
   · apply h t
     simpa [et] using hz t
 rw [← hf he]
 exact L.symm hs
lemma Local.symm {e:X ≃ Y} (h:L.Local M e) : M.Local L e.symm:=by
 intro s x y he
 simpa [← h.rel_iff e.injective]
lemma local_equiv_iff (e:X ≃ Y) : L.Local M e ↔ L = M.comap e:=by
 constructor
 · intro h
   refine Layout.ext fun s x y => ?_
   exact (h.rel_iff e.injective s x y).symm
 · rintro rfl
   exact M.local_comap e
end
def setoid (s:S) : Setoid X:=⟨_,L.equivalence s⟩
abbrev Leg (s:S):=Quotient (L.setoid s)
def coord (s:S) (x:X) : L.Leg s:=Quotient.mk _ x
@[simp]
lemma coord_eq_iff (s:S) (x y:X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
 ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩
lemma at_coord (s:S) : L.At s (L.coord s):=fun x y=>(L.coord_eq_iff s x y).mpr
lemma coord_out (s:S) (x:L.Leg s) : L.coord s x.out = x :=
 Quotient.out_eq _
instance [Nonempty X] (s:S) : Nonempty (L.Leg s) :=
 ⟨L.coord s (Classical.arbitrary X)⟩
def legEquiv [Nonempty X] : X ≃ ∀ s,L.Leg s :=
 Equiv.ofBijective (fun x s=>L.coord s x) (by
   constructor
   · intro x y e
     exact L.separate fun s=>(L.coord_eq_iff s x y).mp (congrFun e s)
   · intro f
     obtain ⟨x,hx⟩:=L.glue (Classical.arbitrary X) fun s=>(f s).out
     exact ⟨x,funext fun s =>
       ((L.coord_eq_iff s ..).mpr (hx s)).trans (L.coord_out s _)⟩)
@[simp] lemma legEquiv_apply [Nonempty X] (x:X) (s:S) :
   L.legEquiv x s = L.coord s x:=rfl
def legEquivOn [Nonempty X] (B:Set S) (hB:L.supp ⊆ B) :
   X ≃ ∀ s:B,L.Leg s :=
 Equiv.ofBijective (fun x s=>L.coord s x) (by
   classical
   constructor
   · intro x y e
     apply L.separate
     intro s
     by_cases hs:s ∈ L.supp
     · exact (L.coord_eq_iff s x y).mp (congrFun e ⟨s,hB hs⟩)
     · exact L.rel_of_notMem hs x y
   · intro f
     let g (s:S) : L.Leg s:=if hs:s ∈ B then f ⟨s,hs⟩ else Classical.arbitrary _
     obtain ⟨x,e⟩:=L.legEquiv.surjective g
     exact ⟨x,funext fun s=>by simpa [g,s.property] using congrFun e s.val⟩)
@[simp] lemma legEquivOn_apply [Nonempty X] (B:Set S) (hB:L.supp ⊆ B)
   (x:X) (s:B) :
   L.legEquivOn B hB x s = L.coord s x:=rfl
end OAI.Transcendence.Tensor.Layout
namespace OAI.ABC
def Scale.scene (σ:Scale) : Cost.Scene :=
 .ofScale σ.S (le_trans (by norm_num:(1:ℝ) ≤ 10^10) σ.hS)
namespace Cost.Data
open NumberField OAI.Transcendence.Tensor
open Fintype (card)
open Real (log)
variable {K:Type} [Field K] [NumberField K] {σ:Scale} (d:Data K σ)
abbrev MinusN:=Fin σ.n → d.Minus
abbrev PlusN:=Fin σ.n → d.Plus
abbrev DN:=Fin σ.n → d.D
abbrev MLeg:=Fin σ.N × d.Alt × d.DN × d.Col
abbrev Base:=d.MinusN × d.DN × d.MLeg × d.PlusN
abbrev X:=d.Base × d.Row
def baseLayout:Layout Plane d.Base :=
 (Layout.atom σ.scene.A _).prod
   ((Layout.atom σ.scene.L _).prod
     ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))
def layout:Layout Plane d.X :=
 d.baseLayout.prod (.atom σ.scene.T _)
abbrev Blocks:=Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)
def stack (z:d.Blocks) : d.X → 𝓞 K :=
 fun ((a,x,(i,l,y,c),b),r) =>
   if a = d.minus ∘ x ∧ b = d.plus ∘ y then
     (∏ j,(d.R i j (y j) (x j) : 𝓞 K))*z i l r c
   else 0
def old (j:ℕ) : d.Blocks :=
 fun i l=>if i.val < j then d.probe i d.first - d.probe i l else 0
def spike (target:Fin σ.N) (z:Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
 fun i l=>if i = target ∧ l = d.first then z else 0
def U (j:ℕ) : d.X → 𝓞 K :=
 d.stack (d.old j)
def C (target:Fin σ.N) : d.X → 𝓞 K :=
 d.stack (d.spike target (d.probe target d.first))
def P:ℝ :=
 dist σ.scene.A σ.scene.L*log (card d.MinusN) +
 dist σ.scene.L σ.scene.M*log (card d.DN) +
 dist σ.scene.M σ.scene.T*log (card d.PlusN) +
 dist σ.scene.M σ.scene.T*log (card d.Row)
lemma layout_supp:d.layout.supp ⊆ σ.scene.sites:=by
 unfold layout baseLayout
 repeat' first
 | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
 | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
 all_goals simp
lemma stack_apply (z:d.Blocks) (a x i l y c b r) :
   d.stack z ((a,x,(i,l,y,c),b),r) =
     if a = d.minus ∘ x ∧ b = d.plus ∘ y then
       (∏ j,(d.R i j (y j) (x j) : 𝓞 K))*z i l r c
     else 0:=rfl
lemma map_stack_apply {A:Type} [CommRing A] (f:𝓞 K →+* A)
   (z:d.Blocks) (a x i l y c b r) :
   (f ∘ d.stack z) ((a,x,(i,l,y,c),b),r) =
     if a = d.minus ∘ x ∧ b = d.plus ∘ y then
       (∏ j,(d.R i j (y j) (x j) : A))*f (z i l r c)
     else 0:=by
 simp only [Function.comp_apply,stack_apply,apply_ite f,map_mul,map_prod,
   map_intCast,map_zero]
end Cost.Data
end OAI.ABC
namespace OAI.ABC.Cost
open NumberField OAI.ERH
namespace Data
variable {K:Type} [Field K] [NumberField K] {σ:Scale}
structure InRange (d:Data K σ) (H:ColdPrice K) (z:d.X → 𝓞 K) : Prop where
 ne:algebraMap (𝓞 K) K ∘ z ≠ 0
 lower:d.P - 3*σ.n*σ.S^120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
 upper:H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P
end Data
def BoundSpec:Prop :=
 ∀ {K:Type} [Field K] [NumberField K] {σ:Scale}
   (d:Data K σ) (H:ColdPrice K),d.Decodable →
   (∀ j,0 < j → d.InRange H (d.U j)) ∧
   ∀ i,d.InRange H (d.C i)
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor
variable {S X R R':Type}
def wave (L:Layout S X) (M:S) (m:ℕ) : Layout S (Fin m × (Fin m → X)) :=
 (Layout.atom M _).prod (L.pow m)
def markedTensor [CommMonoid R] (m:ℕ) (U C:X → R)
   (z:Fin m × (Fin m → X)) : R :=
 ∏ j,(if j = z.1 then C else U) (z.2 j)
lemma wave_supp {L:Layout S X} {M:S} (m:ℕ) {s:Set S}
   (hL:L.supp ⊆ s) (hM:M ∈ s) : (wave L M m).supp ⊆ s :=
 (Layout.supp_prod _ _).trans (Set.union_subset
   ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hM))
   ((L.supp_pow _).trans hL))
lemma markedTensor_eq_mul_prod_erase [CommMonoid R] (m:ℕ) (U C:X → R)
   (k:Fin m) (x:Fin m → X) :
   markedTensor m U C (k,x) = C (x k) * ∏ j ∈ Finset.univ.erase k,U (x j):=by
 unfold markedTensor
 rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
 simp only [↓reduceIte]
 exact congrArg _ (Finset.prod_congr rfl fun j hj=>by
   rw [if_neg (Finset.mem_erase.mp hj).1])
lemma markedTensor_map [CommMonoid R] [CommMonoid R'] {F:Type*} [FunLike F R R']
   [MonoidHomClass F R R'] (f:F) (m:ℕ) (U C:X → R) :
   f ∘ markedTensor m U C = markedTensor m (f ∘ U) (f ∘ C):=by
 funext ⟨k,x⟩
 simp only [Function.comp_apply,markedTensor_eq_mul_prod_erase,map_mul,map_prod]
lemma markedTensor_sub [CommRing R] (m:ℕ) (U C C':X → R) :
   markedTensor m U (C - C') = markedTensor m U C - markedTensor m U C':=by
 funext ⟨k,x⟩
 simp only [Pi.sub_apply,markedTensor_eq_mul_prod_erase,sub_mul]
end OAI.ABC.Cost
namespace OAI.ERH
open OAI.Transcendence Tensor Arith
open NumberField
variable {K:Type} [Field K] [NumberField K]
namespace Price
def archEu {X:Type} (v:InfinitePlace K) (T:X → K) : ℝ :=
 Real.sqrt (∑ᶠ x,v (T x)^2)
def arch {X:Type} (T:X → K) : ℝ :=
 ∑ v,(Place.inf v).weight*Real.log (archEu v T)
end Price
variable {A:Type} [Field A]
namespace ColdPrice
structure Sample (H:ColdPrice A) (i:K →+* A) (t:ℝ) (v:FinPlace K) where
 av:AbsoluteValue A ℝ
 price:LocalPrice Flat.width av
 av_map (x:K) : av (i x) = v.abv x^t
 upper {X:Type} [Finite X] (L:Layout Plane X) {T:X → A} (h : ∀ x,av (T x) ≤ 1) :
   price.val L T ≤ H.val L T
def ProductFormulaAt (H:ColdPrice A) (i:K →+* A) : Prop :=
 ∀ {X:Type} [Finite X] (L:Layout Plane X) {T:X → K},
   T ≠ 0 → (∀ x,IsIntegral ℤ (T x)) →
   ∀ (s:Finset (FinPlace K)) {t:ℝ},0 < t →
   ∃ P : ∀ v:s,Sample H i t v,
     0 ≤ (∑ v:s,v.val.place.weight*((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
       t*Price.arch T
end ColdPrice
end OAI.ERH
namespace OAI.ABC.HeightPrice
open OAI.Transcendence Tensor Arith
open OAI.ERH Real
variable {K:Type} [Field K] [NumberField K]
def Menu (H:ColdPrice K) : Prop :=
 ∀ {X:Type} [Finite X] {s:Finset Plane} {L:Layout Plane X} {T:X → K}
   {ζ h p:ℝ} {a:Place K → ℝ},
   s.Nonempty → L.supp ⊆ s →
   0 < ζ → ζ ≤ 1 → 16 ≤ ζ*h → log (Nat.card X) ≤ ζ*h/8 →
   Gauge.Light a →
   Gauge.mean a ≤ -ζ*h/2 →
   (∀ (v:Place K) x,v.abv (T x) ≤ exp (Gauge.arch v (10*h))) →
   (∀ (v:Place K), ∃ Y,H.val L Y ≤ ↑p ∧ ∀ x,v.abv ((T - Y) x) ≤ exp (a v)) →
   H.val L T ≤ ↑(p+(Flat.width s+1)*300/ζ)
def HasPrice:Prop :=
   ∃ H:ColdPrice ℚ,Menu H ∧ H.ProductFormulaAt (RingHom.id ℚ)
end OAI.ABC.HeightPrice
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH
open Real (log)
def markingCost (σ:Scale) : ℝ :=
 1+(Flat.width σ.scene.sites+1)*300/σ.zeta
def intercept (σ:Scale) : ℝ :=
 σ.n*σ.B+log σ.N+log σ.S+σ.n*(σ.cmask*σ.B)
def threshold (σ:Scale) : ℝ :=
 (16+8*(log σ.mstar+σ.mstar*(intercept σ+2*σ.n)))/σ.zeta
def MarkedBound:Prop :=
 ∀ {σ:Scale} {K:Type} [Field K] [NumberField K]
   (d:Data K σ) (H:ColdPrice K) (i:Fin σ.N),
   d.Tall (threshold σ) → HeightPrice.Menu H → d.Wins i →
   H.real d.layout (algebraMap _ K ∘ d.U (i.val+1)) ≤
     H.real d.layout (algebraMap _ K ∘ d.U i.val)+1/σ.mstar →
   ∀ m:ℕ,1 ≤ m → m ≤ σ.mstar →
     H.val (wave d.layout σ.scene.M m)
         (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
       ↑((m:ℝ)*H.real d.layout (algebraMap _ K ∘ d.U i.val)+markingCost σ)
end OAI.ABC.Cost
namespace OAI.Transcendence.MatrixApprox
open Matrix Function
variable {ι:Type*} [Fintype ι] {μ ν κ:ι → Type*} {R S:Type*}
def piKVec [CommMonoid R] (v : ∀ i,μ i → R) (x : ∀ i,μ i) : R :=
 ∏ i,v i (x i)
section
variable [CommMonoid R]
lemma piKVec_apply (v : ∀ i,μ i → R) (x : ∀ i,μ i) :
   piKVec v x = ∏ i,v i (x i):=rfl
variable [DecidableEq ι]
lemma piKronecker_split (A : ∀ i,Matrix (μ i) (ν i) R) (i) :
   piKronecker A =
     (kronecker (A i) (piKronecker (fun j : {j // j ≠ i}=>A j))).submatrix
       (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν):=by
 ext
 exact Fintype.prod_eq_mul_prod_subtype_ne _ i
lemma piKronecker_update (A : ∀ i,Matrix (μ i) (ν i) R) (i B) :
   piKronecker (update A i B) =
     (kronecker B (piKronecker (fun j : {j // j ≠ i}=>A j))).submatrix
       (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν):=by
 rw [piKronecker_split _ i,update_self,
   show (fun j : {j // j ≠ i}=>update A i B j) = (fun j : {j // j ≠ i}=>A j) from
     funext fun j=>update_of_ne j.prop ..]
end
section
variable [CommMonoidWithZero R]
lemma piKronecker_eq_zero (A : ∀ i,Matrix (μ i) (ν i) R) {i} (h:A i = 0) :
   piKronecker A = 0:=by
 ext x y
 exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M=>M (x i) (y i)) h)
@[simp] lemma piKronecker_one [∀ i,DecidableEq (μ i)] :
   piKronecker (fun i=>(1:Matrix (μ i) (μ i) R)) = 1:=by
 ext
 simp only [piKronecker_apply,Matrix.one_apply,Fintype.prod_ite_zero, ← funext_iff,
   Finset.prod_const_one]
end
section
variable [CommSemiring R]
def piKroneckerMulti:MultilinearMap R (fun i=>Matrix (μ i) (ν i) R)
   (Matrix (∀ i,μ i) (∀ i,ν i) R) where
 toFun:=piKronecker
 map_update_add' _ _ _ _:=by
   simp only [piKronecker_update]
   ext
   exact add_mul _ _ _
 map_update_smul' _ _ _ _:=by
   simp only [piKronecker_update]
   ext
   exact mul_assoc _ _ _
lemma piKroneckerMulti_apply (A : ∀ i,Matrix (μ i) (ν i) R) :
   piKroneckerMulti A = piKronecker A:=rfl
variable [DecidableEq ι]
lemma piKVec_dotProduct [∀ i,Fintype (μ i)] (v w : ∀ i,μ i → R) :
   piKVec v ⬝ᵥ piKVec w = ∏ i,v i ⬝ᵥ w i:=by
 simp only [dotProduct,Fintype.prod_sum,Finset.prod_mul_distrib,piKVec_apply]
lemma piKronecker_mul [∀ i,Fintype (ν i)] (A : ∀ i,Matrix (μ i) (ν i) R)
   (B : ∀ i,Matrix (ν i) (κ i) R) :
   piKronecker (fun i=>A i*B i) = piKronecker A*piKronecker B:=by
 ext x y
 exact (piKVec_dotProduct (fun i=>A i (x i)) (fun i j=>B i j (y i))).symm
variable [∀ i,Fintype (μ i)] [∀ i,DecidableEq (μ i)]
def piKroneckerHom:(∀ i,Matrix (μ i) (μ i) R) →*
   Matrix (∀ i,μ i) (∀ i,μ i) R where
 toFun:=piKronecker
 map_one':=piKronecker_one
 map_mul':=piKronecker_mul
lemma isUnit_piKronecker {A : ∀ i,Matrix (μ i) (μ i) R} (hA : ∀ i,IsUnit (A i)) :
   IsUnit (piKronecker A) :=
 (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom
end
end OAI.Transcendence.MatrixApprox
namespace OAI.ABC.Cost
open OAI.Transcendence.MatrixApprox (piKronecker)
variable {I D b V A C F:Type} [Field F] {n:ℕ}
def tail (β:ℝ) (f g:Fin n → Matrix V b F) :
   Matrix (Fin n → V) (Fin n → b) F :=
 ∑ J:Finset (Fin n) with β*n < J.card,
   piKronecker (J.piecewise (f - g) g)
abbrev TailIdx (n:ℕ) (I D b V:Type) :=
 (Fin n → b) × (Fin n → D) × (I × (Fin n → D)) × (Fin n → V)
def tailTensor (β:ℝ) (m:D → A) (l:D → C) (R:I → Fin n → Matrix D D F)
   (f:A → Matrix V b F) (g:I → Fin n → C → Matrix V b F) :
   TailIdx n I D b V → F :=
 fun (a,x,(i,y),v) =>
   (∏ j,R i j (y j) (x j)) *
     tail β (fun j=>f (m (x j))) (fun j=>g i j (l (y j))) v a
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.ERH OAI.Transcendence.Tensor
structure UpperPrice (F:Type) [Field F] where
 Cheap {X:Type} [Finite X] (L:Layout Plane X) (T:X → F) (b:ℝ) : Prop
 mono' {X:Type} [Finite X] {L:Layout Plane X} {T:X → F} {b b':ℝ} :
   Cheap L T b → b ≤ b' → Cheap L T b'
 zero {X:Type} [Finite X] (L:Layout Plane X) (b:ℝ) :
   Cheap L 0 b
 tmul' {X Y:Type} [Finite X] [Finite Y] {L:Layout Plane X} {M:Layout Plane Y}
     {T:X → F} {U:Y → F} {b c:ℝ} :
   Cheap L T b → Cheap M U c → Cheap (L.prod M) (tmul T U) (b+c)
 res' {X Y:Type} [Finite X] [Finite Y] {L:Layout Plane X} {M:Layout Plane Y}
     {T:X → F} {U:Y → F} {b:ℝ} :
   Cheap L T b → L.Res T M U → Cheap M U b
 sum {X I:Type} [Finite X] [Fintype I] {L:Layout Plane X} {T:I → X → F}
     {s:Finset Plane} (hs:s.Nonempty) (hL:L.supp ⊆ s) {b:ℝ} :
   (∀ i,Cheap L (T i) b) →
     Cheap L (∑ i,T i) (b+Flat.width s*Real.log (Fintype.card I))
 tpi {I:Type} [Fintype I] {X:I → Type} [∀ i,Finite (X i)]
     {L : ∀ i,Layout Plane (X i)} {T : ∀ i,X i → F} {b:I → ℝ} :
   (∀ i,Cheap (L i) (T i) (b i)) → Cheap (Layout.pi L) (tpi T) (∑ i,b i)
 wire (a b:Plane) (X:Type) [Finite X] :
   Cheap (Layout.wire a b X) (wire X F) (dist a b*Real.log (Nat.card X))
namespace UpperPrice
variable {F:Type} [Field F] (R:UpperPrice F)
def HasMid (w:ℝ) (n:ℕ) : Prop :=
 ∀ {X I:Type} [Finite X] {L:Layout I X} {a b:I → Plane} {T:X → F} {u v:ℝ},
   R.Cheap (L.map a) T u → R.Cheap (L.map b) T v →
   ∀ {s:Finset Plane},s.Nonempty → (L.map b).supp ⊆ s →
   Flat.width s ≤ w → Nat.card X ≤ n →
   R.Cheap (L.map ((2:ℝ)⁻¹ • a+(2:ℝ)⁻¹ • b)) T
     ((u+v+Flat.width s*Real.log 2)/2)
open NumberField
structure Recovers (w:ℝ) (n:ℕ) {K:Type} [Field K] [NumberField K]
   (H:ColdPrice K) (red:𝓞 K →+* F)
   {X:Type} [Finite X] (L:Layout Plane X) (T:X → 𝓞 K) : Prop where
 mid:R.HasMid w n
 reduce {Y:Type} [Finite Y] {M:Layout Plane Y} {U:Y → 𝓞 K} {c:ℝ}
   (h:H.val M (algebraMap _ K ∘ U) ≤ ↑c) : R.Cheap M (red ∘ U) c
 recover {Y:Type} [Finite Y] [Nonempty Y] {a b:Plane} {c:ℝ}
   (h:R.Cheap (L.prod (Layout.wire a b Y))
     (tmul (red ∘ T) (OAI.Transcendence.Tensor.wire Y F)) c)
   {s:Finset Plane} (hs:s.Nonempty) (hL:L.supp ⊆ s) (ha:a ∈ s) (hb:b ∈ s)
   (hw:Flat.width s ≤ w) (hn:Nat.card X*(Nat.card Y)^2 ≤ n) :
   H.val L (algebraMap _ K ∘ T)+(↑(dist a b*Real.log (Nat.card Y)) : WithBot ℝ)
     ≤ ↑(c+Flat.width s*Real.log 2+1)
end UpperPrice
open NumberField Filter
def Recovery {K:Type} [Field K] [NumberField K] (H:ColdPrice K) : Prop :=
 ∀ {X:Type} [Finite X] (L:Layout Plane X) (T:X → 𝓞 K) (w:ℝ) (D:ℕ),
   ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] (red:𝓞 K →+* ZMod p),
     ∃ R:UpperPrice (ZMod p),R.Recovers w (p^D) H red L T
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor NumberField
open Fintype (card)
open Real (log)
def TailSpec:Prop :=
 ∀ {K:Type} [Field K] [NumberField K] {σ:Scale} (d:Data K σ)
   {p:ℕ} [Fact p.Prime] (r:d.Residue p)
   (R:UpperPrice (ZMod p)) {w:ℝ} {n:ℕ},
   R.HasMid w n → 2 ≤ w →
   Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
   R.Cheap
     ((Layout.atom σ.scene.A _).prod
       ((Layout.atom σ.scene.L _).prod
         ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
     (tailTensor σ.beta d.minus d.plus (fun i j=>Transport.red p (d.R i j))
       r.Fminus r.Fplus)
     (dist σ.scene.L σ.scene.M*log (card d.DN) +
       dist σ.scene.A σ.scene.T*log (card (Fin σ.n → r.B)) - σ.n*σ.S^180)
end OAI.ABC.Cost
namespace OAI.ABC.Cost
variable {X H B V K:Type} [Fintype H] [Fintype V] [CommSemiring K]
def act (f:X × H → B → V → K) (g:X × H → B → V → H → K)
   (Z:X × H → K) : (X × H) × B × B → K :=
 fun y => ∑ w, ∑ h,g y.1 y.2.2 w h*(f y.1 y.2.1 w*Z (y.1.1,h))
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor
variable {S X R:Type}
abbrev FocusIdx (m:ℕ) (X:Type) :=
 (Fin m × (Fin m → X)) × Fin m × Fin m
def focal (L:Layout S X) (M A T:S) (m:ℕ) : Layout S (FocusIdx m X) :=
 (wave L M m).prod (Layout.wire A T _)
def focus [CommMonoidWithZero R] (m:ℕ) (U C:X → R)
   (y:FocusIdx m X) : R :=
 if y.2.1 = y.1.1 ∧ y.2.2 = y.1.1 then markedTensor m U C y.1 else 0
lemma focus_map [CommMonoidWithZero R] {R':Type} [CommMonoidWithZero R']
   {F:Type*} [FunLike F R R'] [MonoidWithZeroHomClass F R R']
   (f:F) (m:ℕ) (U C:X → R) :
   f ∘ focus m U C = focus m (f ∘ U) (f ∘ C):=by
 funext y
 rw [Function.comp_apply,focus,focus]
 split
 · exact congrFun (markedTensor_map ..) _
 · exact map_zero _
lemma FocusIdx.wire_supp {A T:S} {s:Set S} (hA:A ∈ s) (hT:T ∈ s) :
   (Layout.wire A T X).supp ⊆ s :=
 (Layout.supp_prod _ _).trans (Set.union_subset
   ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hA))
   ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hT)))
lemma focal_supp {L:Layout S X} {M A T:S} (m:ℕ) {s:Set S}
   (hL:L.supp ⊆ s) (hM:M ∈ s) (hA:A ∈ s) (hT:T ∈ s) :
   (focal L M A T m).supp ⊆ s :=
 (Layout.supp_prod _ _).trans (Set.union_subset
   (wave_supp _ hL hM) (FocusIdx.wire_supp hA hT))
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH
def Bonus (s cs:Finset Plane) : Prop :=
 ∀ ⦃K:Type⦄ [Field K] {v:AbsoluteValue K ℝ} (p:PlanePrice v)
   {I X:Type} [Fintype I] [Nonempty I] [Finite X]
   {L:Layout Plane X} {t:I → X → K} {b:ℝ},
   L.supp ⊆ s → IsBlock cs L t →
   (∀ i,(b:WithBot ℝ) ≤ p.val L (t i)) →
   ((b+Flat.width cs*Real.log (Fintype.card I) : ℝ) : WithBot ℝ) ≤ p.val L (∑ i,t i)
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH NumberField
def HasTest {k:Type} [Field k] {X H:Type} [Finite X] [Fintype H]
   (R:UpperPrice k) (A T:Plane) (B V:Type) [Finite B] [Fintype V]
   (L:Layout Plane (X × H)) (U C:X × H → k) (err:ℝ) : Prop :=
 ∃ (f:X × H → B → V → k) (g:X × H → B → V → H → k),
   L.At A f ∧ L.At T g ∧
   R.Cheap (L.prod (Layout.wire A T B)) (act f g U) err ∧
   R.Cheap (L.prod (Layout.wire A T B)) (act f g C - tmul C (wire B k)) err
def Activation:Prop :=
 ∀ {K k:Type} [Field K] [NumberField K] [Field k]
   {X H B V:Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
   {A M T:Plane} {s:Finset Plane}
   {m:ℕ} {L:Layout Plane (X × H)}
   {U C:X × H → 𝓞 K}
   {P:ColdPrice K} {R:UpperPrice k} {red:𝓞 K →+* k}
   {u c fee err widthBudget:ℝ} {sizeBudget:ℕ}
   (_hm:2 ≤ m)
   (_hA:A ∈ s) (_hM:M ∈ s) (_hT:T ∈ s)
   (_hBonus:Bonus s {A,M,T})
   (_hShape : ∃ D:Layout Plane X,L = D.prod (Layout.atom T H))
   (_hL:L.supp ⊆ s)
   (_hU:P.val L (algebraMap _ K ∘ U) = ↑u)
   (_hC:(↑c:WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
   (_hFee:0 ≤ fee)
   (_hMarked : ∀ i:ℕ,1 ≤ i → i ≤ m →
     P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
       ↑((i:ℝ)*u+fee))
   (_hRec:R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
   (_hw:Flat.width s ≤ widthBudget)
   (_hn:Nat.card (FocusIdx m (X × H))*Nat.card B^2 ≤ sizeBudget)
   (_hTest:HasTest R A T B V L (red ∘ U) (red ∘ C) err),
   c+Flat.width {A,M,T} * Real.log m+dist A T*Real.log (Nat.card B) ≤
     fee+max
       (u+dist A T*Real.log m+dist A T*Real.log (Nat.card V))
       (err+Flat.width s*(Real.log m+Real.log 2)) +
     2*Flat.width s*Real.log 2+1
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open NumberField
def TestSpec:Prop :=
 ∀ {K:Type} [Field K] [NumberField K] {σ:Scale} (d:Data K σ)
   {p:ℕ} [Fact p.Prime] (r:d.Residue p)
   (R:UpperPrice (ZMod p)) {w:ℝ} {n:ℕ},
   R.HasMid w n → 2 ≤ w →
   Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
   ∀ i:Fin σ.N,
   HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
     (r.red ∘ d.U i.val) (r.red ∘ d.C i)
     (d.P+dist σ.scene.A σ.scene.T*Real.log (Nat.card (Fin σ.n → r.B)) -
       σ.n*σ.S^180)
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open Matrix
open scoped Kronecker
variable {R A K I J U V:Type}
lemma leftInverse_detect [CommRing R] [CommRing A] [Nontrivial A] [Field K]
   [Fintype I] [Fintype J] [DecidableEq J]
   {q:R →+* A} (hq:Function.Surjective q)
   {i:R →+* K} (hi:Function.Injective i)
   {S:Matrix I J R} {B:Matrix J I A} (h:B*S.map q = 1) :
   ∃ C:Matrix J I K,C*S.map i = 1:=by
 obtain ⟨T,hT⟩ : ∃ T:Matrix J I R,T.map q = B :=
   ⟨B.map (fun a=>(hq a).choose),Matrix.ext fun _ _=>(hq _).choose_spec⟩
 have hn:(T*S).det ≠ 0:=by
   intro hz
   have hd:((T*S).map q).det = 0 :=
     (q.map_det _).symm.trans (by rw [hz,map_zero])
   rw [Matrix.map_mul,hT,h,Matrix.det_one] at hd
   exact one_ne_zero hd
 have hu:IsUnit ((T*S).map i).det:=by
   rw [show ((T*S).map i).det = _ from (i.map_det _).symm,isUnit_iff_ne_zero]
   exact (map_ne_zero_iff i hi).mpr hn
 refine ⟨((T*S).map i)⁻¹*T.map i, ?_⟩
 rw [Matrix.mul_assoc, ← Matrix.map_mul,Matrix.nonsing_inv_mul _ hu]
lemma leftInverse_of_kronecker [Semiring R] [Fintype U] [Fintype I]
   [DecidableEq V] [DecidableEq J] [Nonempty V]
   {P:Matrix U V R} {S:Matrix I J R} {B:Matrix (V × J) (U × I) R}
   (h:B*(P ⊗ₖ S) = 1) :
   ∃ C:Matrix J I R,C*S = 1:=by
 obtain ⟨v⟩ := ‹Nonempty V›
 refine ⟨Matrix.of (fun j i => ∑ u,B (v,j) (u,i)*P u v), ?_⟩
 ext j k
 rw [Matrix.mul_apply]
 simp only [Matrix.of_apply,Finset.sum_mul]
 rw [Finset.sum_comm]
 have e:=congrArg (fun M=>M (v,j) (v,k)) h
 simpa only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
   Matrix.one_apply,Prod.mk.injEq,true_and, ← mul_assoc] using e
lemma leftInverse_sub [Ring R] [Fintype I] [DecidableEq J]
   {S T:Matrix I J R} (hST : ∀ i,(∀ j,S i j = 0) ∨ (∀ j,T i j = 0))
   {B:Matrix J I R} (h:B*S = 1) :
   ∃ C:Matrix J I R,C*(S - T) = 1:=by
 classical
 refine ⟨Matrix.of (fun j i=>if ∀ k,T i k = 0 then B j i else 0), ?_⟩
 rw [← h]
 ext j k
 rw [Matrix.mul_apply,Matrix.mul_apply]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [Matrix.of_apply,Matrix.sub_apply]
 split
 · next ht=>rw [ht,sub_zero]
 · next ht=>rw [zero_mul,((hST i).resolve_right ht),mul_zero]
end OAI.ABC.Cost
namespace OAI.ABC.Cost.Data
open NumberField OAI.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker
variable {K:Type} [Field K] [NumberField K] {σ:Scale}
namespace Residue
variable {d:Data K σ} {p:ℕ} [Fact p.Prime] (r:d.Residue p)
lemma card_B_le:card r.B ≤ card r.V:=by
 obtain ⟨a⟩:=(inferInstance:Nonempty d.Minus)
 calc
   _ = (r.π*r.Fminus a).rank:=by rw [r.proj_minus,Matrix.rank_one]
   _ ≤ r.π.rank:=Matrix.rank_mul_le_left _ _
   _ ≤ card r.V:=Matrix.rank_le_card_width _
lemma left_inv_first_red (i:Fin σ.N) :
   ∃ B:Matrix d.Col d.Row (ZMod p),B*(d.probe i d.first).map r.red = 1:=by
 obtain ⟨m⟩:=(inferInstance:Nonempty (Fin σ.n → d.Plus))
 obtain ⟨D,hD⟩:=r.decode i m
 have hsmall:((∅ : Finset (Fin σ.n)).card:ℝ) ≤ σ.beta*σ.n:=by
   simp only [Finset.card_empty,Nat.cast_zero]
   have:0 ≤ σ.S:=le_trans (by norm_num:(0:ℝ) ≤ 10^10) σ.hS
   unfold Scale.beta
   positivity
 have h:=(hD i (fun j=>r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
 simp only [r.proj_plus,piKronecker_one,Matrix.one_kronecker_one] at h
 exact leftInverse_of_kronecker h
end Residue
variable (d:Data K σ)
lemma left_inv_first (h:d.Decodable) (i:Fin σ.N) :
   ∃ B:Matrix d.Col d.Row K,
     B*(d.probe i d.first).map (algebraMap (𝓞 K) K) = 1:=by
 obtain ⟨_,hf⟩:=h
 obtain ⟨p,hp,r, -⟩:=hf.exists
 obtain ⟨_,hB⟩:=r.left_inv_first_red i
 exact leftInverse_detect (i:=algebraMap (𝓞 K) K)
   (ZMod.ringHom_surjective r.red) Subtype.val_injective hB
lemma left_inv_diff (h:d.Decodable) (i:Fin σ.N) (l:d.Alt) (hl:l ≠ d.first) :
   ∃ B:Matrix d.Col d.Row K,
     B*(d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1:=by
 obtain ⟨B,hB⟩:=d.left_inv_first h i
 rw [Matrix.map_sub]
 case hf=>exact map_sub _
 refine leftInverse_sub ?_ hB
 intro r
 simp only [Matrix.map_apply]
 by_cases hz : ∀ c,d.probe i d.first r c = 0
 · exact Or.inl (by simp only [hz,map_zero,implies_true])
 · obtain ⟨c,hc⟩:=not_forall.mp hz
   exact Or.inr (by simp only [d.disjoint i l hl r c hc,map_zero,implies_true])
end OAI.ABC.Cost.Data
namespace OAI.ABC.Cost.Data
open OAI.ERH NumberField
open OAI.Transcendence.Tensor Filter
variable {K:Type} [Field K] [NumberField K] {σ:Scale} (d:Data K σ)
lemma select_residue (hd:d.Decodable)
   {H:ColdPrice K} (hH:Recovery H) (w:ℝ)
   {X:Type} [Finite X] (L:Layout Plane X) (F:X → 𝓞 K) :
   ∃ (p:ℕ) (_:Fact p.Prime) (r:d.Residue p)
     (R:UpperPrice (ZMod p)) (b:ℕ),
     R.Recovers w b H r.red L F ∧
     Nat.card X*Nat.card (Fin σ.n → r.B)^2 ≤ b ∧
     Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ b:=by
 obtain ⟨e,he⟩:=hd
 let c:=σ.N*(Nat.card d.D^σ.n)^2
 obtain ⟨p,⟨hp,r,hr⟩,recov,hx,hc⟩ :=
   (he.and_eventually ((hH L F w (1+e*σ.n*2)).and
     ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
 obtain ⟨R,hR⟩:=recov r.red
 have hv:Nat.card r.V ≤ p^e:=by rwa [Nat.card_eq_fintype_card]
 have hb:Nat.card r.B ≤ p^e:=by
   rw [Nat.card_eq_fintype_card]
   exact r.card_B_le.trans hr
 refine ⟨p,hp,r,R,_,hR, ?_, ?_⟩
 · simpa only [Nat.card_fun,Nat.card_fin,pow_add,pow_one,pow_mul] using
     Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb σ.n) 2)
 · calc
     _ = c*(Nat.card r.B^σ.n*Nat.card r.V^σ.n):=by
       simp only [TailIdx,Nat.card_prod,Nat.card_fun,Nat.card_fin,c,pow_two]
       ac_rfl
     _ ≤ p*((p^e)^σ.n*(p^e)^σ.n) :=
       Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
     _ = _:=by simp only [pow_add,pow_one,pow_mul,pow_two]
end OAI.ABC.Cost.Data
namespace OAI.Transcendence
open MeasureTheory ProbabilityTheory Real Set
lemma normalized_integral_abs_gaussianReal :
   √(2*π)*(∫ x:ℝ, |x| ∂(gaussianReal 0 1)) = 2:=by
 have hpos:(∫ x:ℝ in Ioi 0,x*exp (-(1/2)*x^2)) = 1:=by
   have h:=integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=1) (b:=1/2)
     (by norm_num) (by norm_num) (by norm_num)
   norm_num [Real.Gamma_one] at h
   simpa only [neg_mul] using h
 have hfull:(∫ x:ℝ, |x| * exp (-(1/2)*x^2)) = 2:=by
   have h:=integral_comp_abs (f:=fun x:ℝ ↦ x*exp (-(1/2)*x^2))
   change (∫ x:ℝ, |x| * exp (-(1/2) * |x| ^ 2)) =
     2 * ∫ x:ℝ in Ioi 0,x*exp (-(1/2)*x^2) at h
   simpa only [sq_abs,hpos,mul_one] using h
 rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
 convert hfull using 1
 congr 1
 ext x
 simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul]
 rw [← mul_assoc, ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,mul_comm]
 congr 2
 ring
end OAI.Transcendence
namespace OAI.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
namespace Cap
abbrev μ:=stdGaussian Plane
lemma integ (x:Plane) : Integrable (fun g => ⟪x,g⟫) μ :=
 IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)
lemma marginal (x:Plane) :
   μ.map (fun g => ⟪x,g⟫) = gaussianReal 0 (‖x‖^2).toNNReal:=by
 simpa only [LinearIsometryEquiv.norm_map,variance_dual_stdGaussian,integral_strongDual_stdGaussian] using!
   (IsGaussian.map_eq_gaussianReal (μ:=stdGaussian Plane)
     (InnerProductSpace.toDual ℝ _ x))
lemma abs_projection (x:Plane) :
   √(2*Real.pi)*(∫ g, |⟪x,g⟫| ∂μ) = 2 * ‖x‖ := by
 have h:μ.map (fun g => ⟪x,g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t):=by
   rw [marginal,gaussianReal_map_const_mul,mul_zero,mul_one]
   congr 1
   ext
   exact Real.coe_toNNReal _ (by positivity)
 rw [← integral_map (φ:=fun g => ⟪x,g⟫) (f:=fun t => |t|) (by fun_prop) (by fun_prop),h,
   integral_map (by fun_prop) (by fun_prop)]
 simp only [abs_mul,abs_norm,integral_const_mul]
 rw [mul_left_comm,normalized_integral_abs_gaussianReal,mul_comm]
lemma projection_ae {x:Plane} (hx:x ≠ 0) : ∀ᵐ g ∂μ, ⟪x,g⟫ ≠ 0:=by
 have h:(‖x‖^2).toNNReal ≠ 0:=by positivity
 have:=nullSingletonClass_gaussianReal (μ:=0) h
 refine (ae_map_iff (f:=fun g => ⟪x,g⟫) (p:=(· ≠ 0))
   (by fun_prop) (measurableSet_singleton _).compl).mp ?_
 rw [marginal,ae_iff]
 simp
variable {s:Finset Plane}
def support (s:Finset Plane) (g:Plane) :=
 if h:s.Nonempty then s.sup' h (fun x => ⟪x,g⟫) else 0
lemma width_eq (s:Finset Plane) :
   width s = √(2*Real.pi) * ∫ g,support s g ∂μ:=by
 by_cases h:s.Nonempty
 · simp only [width,support,dif_pos h]
   exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
     congrArg _ (funext (fun x=>real_inner_comm ..))))
 · simp [width,support,h]
lemma support_one (x g:Plane) : support {x} g = ⟪x,g⟫ := by simp [support]
lemma ins (hs:s.Nonempty) (x g:Plane) :
   support (insert x s) g = max ⟪x,g⟫ (support s g):=by
 rw [support,dif_pos (Finset.insert_nonempty ..),Finset.sup'_insert hs,
   support,dif_pos hs]
lemma le_support {x:Plane} (hx:x ∈ s) (g:Plane) : ⟪x,g⟫ ≤ support s g:=by
 rw [support,dif_pos ⟨x,hx⟩]
 exact Finset.le_sup' (fun x => ⟪x,g⟫) hx
lemma integrable (s:Finset Plane) : Integrable (support s) μ:=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · rw [show support ∅ = (fun _=>0) from funext (fun _=>by simp [support])]
   exact integrable_zero ..
 induction hs using Finset.Nonempty.cons_induction with
 | singleton x=>simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
 | cons x s h hs ih =>
   rw [Finset.cons_eq_insert,funext (ins hs x)]
   exact (integ x).sup ih
lemma range_three (a b c:ℝ) :
   max a (max b c)+max (-a) (max (-b) (-c)) =
     (|a-b|+|b-c|+|c-a|)/2:=by
 grind [abs_eq_max_neg]
lemma width_triangle (a b c:Plane) :
   width {a,b,c} = perim3 a b c:=by
 let s:Finset Plane := {a,b,c}
 have eq (g:Plane) : support s g+support s (-g) =
     (|⟪a-b,g⟫| + |⟪b-c,g⟫| + |⟪c-a,g⟫|)/2:=by
   simp [s,ins (Finset.insert_nonempty ..),ins (Finset.singleton_nonempty _),
     support_one,inner_sub_left,range_three]
 have hμ:MeasurePreserving (fun g => -g) μ μ :=
   ⟨by fun_prop,stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
 have hi:=(integrable s).aestronglyMeasurable
 have hn:Integrable (fun g=>support s (-g)) μ :=
   (hμ.integrable_comp hi).mpr (integrable s)
 have hm:(∫ g,support s (-g) ∂μ) = ∫ g,support s g ∂μ:=by
   rw [← integral_map hμ.measurable.aemeasurable (f:=support s)
     (by rwa [hμ.map_eq]),hμ.map_eq]
 have heq:=integral_congr_ae (μ:=μ) (.of_forall eq)
 have hab:Integrable (fun g => |⟪a-b,g⟫| + |⟪b-c,g⟫|) μ :=
   (integ _).abs.add (integ _).abs
 rw [integral_add (integrable _) hn,hm,integral_div,
   integral_add hab (integ _).abs,
   integral_add (integ _).abs (integ _).abs] at heq
 have hlin:=congrArg (√(2*Real.pi) * ·) heq
 change width s = _
 rw [width_eq,perim3,dist_eq_norm,dist_eq_norm,dist_eq_norm]
 linarith only [hlin,abs_projection (a-b),abs_projection (b-c),abs_projection (c-a)]
lemma width_pair (a b:Plane) : width {a,b} = dist a b:=by
 simpa [perim3,dist_comm b a] using width_triangle a b b
lemma far (hs:s.Nonempty) {ε:ℝ} (he:0 < ε) :
   ∃ z:Plane,(∀ x ∈ s, ‖x‖ < ‖z‖) ∧
     width (insert (-z) (insert z s)) ≤ dist (-z) z+ε:=by
 obtain ⟨u,hu⟩:=exists_ne (0:Plane)
 let z (r:ℝ):=r • u
 let D (r:ℝ) (g:Plane) :=
   support (insert (-(z r)) (insert (z r) s)) g - support {-(z r),z r} g
 have hd (r:ℝ) (g:Plane) :
     D r g = max 0 (support s g - |r * ⟪u,g⟫|):=by
   unfold D
   rw [ins (Finset.insert_nonempty ..),ins hs,ins (Finset.singleton_nonempty _),
     support_one,inner_neg_left,real_inner_smul_left]
   grind [abs_eq_max_neg]
 have lim:Tendsto (fun r => ∫ g,D r g ∂μ) atTop (𝓝 0):=by
   rw [← show (∫ _g:Plane,(0:ℝ) ∂μ) = 0 from integral_zero ..]
   refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
     (integrable s).abs ?_
   · exact .of_forall (fun _=>((integrable _).sub (integrable _)).aestronglyMeasurable)
   · refine .of_forall fun r => .of_forall fun g => ?_
     rw [hd,Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
     exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))
   · filter_upwards [projection_ae hu] with g hg
     refine tendsto_const_nhds.congr' ?_
     filter_upwards [eventually_ge_atTop (support s g / |⟪u,g⟫|)] with r hr
     rw [hd,abs_mul,max_eq_left]
     exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
 have ev:=lim.const_mul (√(2*Real.pi))
 rw [mul_zero] at ev
 obtain ⟨r,hsmall,hr⟩:=((ev.eventually (ge_mem_nhds he)).and
   (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
 refine ⟨z r,fun x hx=>(Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
 · rw [norm_smul,Real.norm_eq_abs]
   exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
 rw [← width_pair,width_eq,width_eq, ← sub_le_iff_le_add', ← mul_sub,
   ← integral_sub (integrable _) (integrable _)]
 exact hsmall
structure Frame (s:Finset Plane) where
 h:Plane → ℝ
 y:Plane → ℝ
 repr (g:Plane) : ∃ r q k:ℝ, ∀ v:Plane, ⟪v,g⟫ = r*h v+q*y v+k
 x:ℝ → Plane
 hx (t) : h (x t) = t
 yx (t) : y (x t) = 0
 start:ℝ
 contact:x start ∈ s
 above (v) : v ∈ s → 0 ≤ y v
 nearest (v) : v ∈ s → y v = 0 → h v ≤ start
def orth (z:Plane) : Plane := !₂[-(z 1),z 0]
lemma projection (v g z:Plane) :
   ⟪v,g⟫ * ‖z‖^2 = ⟪z,g⟫ * ⟪v,z⟫ + ⟪orth z,g⟫ * ⟪v,orth z⟫ := by
 rw [← real_inner_self_eq_norm_sq]
 simp only [PiLp.inner_apply,orth,Fin.sum_univ_two,Real.inner_apply]
 simp
 ring
lemma frame {z:Plane} (hs:s.Nonempty) (hz:z ∉ s)
   (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k:Frame s,k.start < 0 ∧ k.x 0 = z:=by
 let h (v:Plane) := ⟪v-z,z⟫
 let j (v:Plane) := ⟪v-z,orth z⟫
 have hn (v) (hv:v ∈ s) : h v < 0:=by
   have hne:v-z ≠ 0:=fun g=>hz (sub_eq_zero.mp g ▸ hv)
   have hpos:0 < ‖v-z‖^2:=by positivity
   unfold h
   rw [inner_sub_left,real_inner_self_eq_norm_sq]
   rw [norm_sub_sq_real] at hpos
   linarith only [hpos,pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
 obtain ⟨u,hu,hslope⟩:=Finset.exists_min_image s (fun v=>j v / -h v) hs
 let m:=j u / -h u
 let y (v):=j v - m*(-h v)
 have hu0:y u = 0 :=
   sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
 obtain ⟨a,ha,ha'⟩:=Finset.exists_max_image (s.filter (fun v=>y v = 0)) h
   ⟨u,Finset.mem_filter.mpr ⟨hu,hu0⟩⟩
 obtain ⟨has,hya⟩:=Finset.mem_filter.mp ha
 have nz : ‖z‖ ≠ 0:=norm_ne_zero_iff.mpr (by intro e; simpa [h,e] using hn a has)
 let x (t:ℝ):=(t/h a) • (a-z)+z
 have hx (t) : h (x t) = t:=by
   unfold h x
   rw [add_sub_cancel_right,real_inner_smul_left]
   exact div_mul_cancel₀ _ (hn a has).ne
 have x0:x 0 = z:=by simp [x]
 refine ⟨⟨h,y, ?_,x,hx, ?_,h a, ?_, ?_, ?_⟩,hn a has,x0⟩
 · intro g
   refine ⟨(⟪z,g⟫ - m * ⟪orth z,g⟫) / ‖z‖^2, ⟪orth z,g⟫ / ‖z‖^2, ⟪z,g⟫,fun v => ?_⟩
   unfold y j h
   have e:=projection (v-z) g z
   rw [inner_sub_left] at e
   field_simp
   linarith only [e]
 · intro t
   have eq:y (x t) = t/h a*y a:=by
     unfold y j h x
     rw [add_sub_cancel_right,real_inner_smul_left,real_inner_smul_left]
     ring
   rw [eq,hya,mul_zero]
 · simpa [x,(hn a has).ne]
 · exact fun v hv=>sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
 · exact fun v hv e=>ha' v (Finset.mem_filter.mpr ⟨hv,e⟩)
namespace Frame
variable (k:Frame s)
def slope (b:Plane) (t:ℝ):=(k.h b - t)/k.y b
def win (b:Plane) : Set ℝ :=
 {t | ∀ c ∈ s,0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}
lemma closed_win (b:Plane) : IsClosed (k.win b):=by
 unfold win
 simp only [Set.ofPred_forall]
 refine isClosed_iInter (fun c=>isClosed_iInter (fun _=>isClosed_iInter (fun _ => ?_)))
 by_cases h:0 < k.y b
 · simp only [h,true_and]
   unfold slope
   exact isClosed_le (by fun_prop) (by fun_prop)
 · simp [h]
lemma cover (t:ℝ) : ∃ b ∈ s,t ∈ k.win b:=by
 by_cases h:(s.filter (fun b=>0 < k.y b)).Nonempty
 · obtain ⟨b,hb,hw⟩:=Finset.exists_max_image _ (fun b=>k.slope b t) h
   obtain ⟨hs,hp⟩:=Finset.mem_filter.mp hb
   exact ⟨b,hs,fun c hc hg=>⟨hp,hw _ (Finset.mem_filter.mpr ⟨hc,hg⟩)⟩⟩
 · exact ⟨_,k.contact,fun c hc hg=>(h ⟨c,Finset.mem_filter.mpr ⟨hc,hg⟩⟩).elim⟩
lemma max_diff {a b c m:ℝ} (hm:b ≤ m) (hc:a ≤ max c m)
   (h:a < c → b < c → m ≤ max a b) :
   max c m - max a m = max a (max b c) - max a b:=by grind
lemma increment {t u:ℝ} (ht:k.start ≤ t) (hu:t < u)
   {b:Plane} (hb:b ∈ s) (htb:t ∈ k.win b) (hub:u ∈ k.win b) (g:Plane) :
   support (insert (k.x u) s) g - support (insert (k.x t) s) g =
     support {k.x t,b,k.x u} g - support {k.x t,b} g:=by
 have hs:s.Nonempty:=⟨_,hb⟩
 obtain ⟨r,q,p,hg⟩:=k.repr g
 have he (z) : ⟪k.x z,g⟫ = r*z+p:=by rw [hg,k.hx,k.yx,mul_zero,add_zero]
 simp only [ins hs,ins (Finset.insert_nonempty ..),ins (Finset.singleton_nonempty _),
   support_one]
 refine max_diff (le_support hb g) ?_ ?_
 · rcases le_total 0 r with hr|hr
   · rw [he,he]
     exact le_max_of_le_left (by gcongr)
   · refine le_max_of_le_right (le_trans ?_ (le_support k.contact g))
     rw [he,he]
     linarith only [mul_le_mul_of_nonpos_left ht hr]
 intro htu hbu
 have hr:0 ≤ r:=by
   rw [he,he] at htu
   by_contra! hr
   linarith only [htu,mul_le_mul_of_nonpos_left hu.le hr.le]
 rw [support,dif_pos hs]
 refine Finset.sup'_le _ _ (fun c hc => ?_)
 rcases (k.above c hc).eq_or_lt with hz|hp
 · refine le_max_of_le_left ?_
   rw [he,hg, ← hz]
   linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
 have hb':=(htb _ hc hp).1
 have proj {z:ℝ} (hz:z ∈ k.win b) :
     (⟪c,g⟫ - ⟪k.x z,g⟫)*k.y b ≤ (⟪b,g⟫ - ⟪k.x z,g⟫)*k.y c:=by
   rw [he,hg,hg]
   linarith only [mul_le_mul_of_nonneg_left
     ((div_le_div_iff₀ hp hb').mp (hz _ hc hp).2) hr]
 rcases le_total ⟪b,g⟫ ⟪k.x t,g⟫ with h|h
 · refine le_max_of_le_left ((mul_le_mul_iff_left₀ hb').mp ?_)
   linarith only [proj htb,mul_le_mul_of_nonneg_right h hp.le]
 · refine le_max_of_le_right ((mul_le_mul_iff_left₀ hb').mp ?_)
   rcases le_total (k.y b) (k.y c) with h'|h'
   · linarith only [proj hub,mul_le_mul_of_nonpos_left h' (sub_nonpos.mpr hbu.le)]
   · linarith only [proj htb,mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr h)]
end Frame
structure Step (s t:Finset Plane) (a b c:Plane) : Prop where
 left:a ∈ s
 right:b ∈ s
 fresh:c ∉ s
 ne:t.Nonempty
 sub:t ⊆ insert c s
 exact_gain:width t - width s = perim3 a b c - dist a b
inductive Chain:Finset Plane → Finset Plane → ℕ → Prop where
 | refl (s n) : Chain s s n
 | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n+1)
namespace Frame
variable (k:Frame s)
def stage (t:ℝ):=insert (k.x t) s
lemma step {t u:ℝ} (ht:k.start ≤ t) (hu:t < u)
   {b:Plane} (hb:b ∈ s) (htb:t ∈ k.win b) (hub:u ∈ k.win b) :
   Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
 left:=Finset.mem_insert_self ..
 right:=Finset.mem_insert_of_mem hb
 fresh:=by
   intro h
   rcases Finset.mem_insert.mp h with he|hm
   · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
   · have hn:=k.nearest _ hm (k.yx _)
     rw [k.hx] at hn
     exact hu.not_ge (hn.trans ht)
 ne:=Finset.insert_nonempty ..
 sub:=Finset.insert_subset_insert _ (Finset.subset_insert ..)
 exact_gain:=by
   rw [← width_triangle, ← width_pair]
   simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
   exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))
lemma chain {t r:ℝ} (ht:k.start ≤ t) (hr:t ≤ r)
   {F:Finset Plane} (hf:F ⊆ s)
   (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F,z ∈ k.win b) :
   Chain (k.stage t) (k.stage r) F.card:=by
 induction F using Finset.strongInductionOn generalizing t with
 | _ F ih =>
   rcases hr.eq_or_lt with rfl|hlt
   · exact .refl ..
   have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b:F,z ∈ k.win b :=
     (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz=>by
       obtain ⟨b,hb,hz⟩:=hc z hz
       exact ⟨⟨b,hb⟩,hz⟩
   obtain ⟨⟨b,hb⟩,hfreq'⟩:=frequently_exists.mp hfreq
   have htb:t ∈ k.win b :=
     (k.closed_win b).mem_of_frequently_of_tendsto (f:=id) hfreq'
       (tendsto_id.mono_left nhdsWithin_le_nhds)
   obtain ⟨u,⟨hu,hub⟩,hmax⟩:=(isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
     ⟨t,⟨le_rfl,hr⟩,htb⟩
   obtain ⟨z,hz,hzr⟩:=(hfreq'.and_eventually
     (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
   have htu:=hzr.1.trans_le (hmax ⟨⟨hzr.1.le,hzr.2⟩,hz⟩)
   rw [← Finset.card_erase_add_one hb]
   refine .cons (k.step ht htu (hf hb) htb hub)
     (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
       ((Finset.erase_subset ..).trans hf) ?_)
   rintro y ⟨hy,hy'⟩
   obtain ⟨c,hc,hcy⟩:=hc y ⟨htu.trans hy,hy'⟩
   refine ⟨c,Finset.mem_erase.mpr ⟨?_,hc⟩,hcy⟩
   rintro rfl
   exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le,hy'⟩,hcy⟩)
end Frame
lemma chain {z:Plane} (hs:s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
   Chain s (insert z s) s.card:=by
 by_cases hz:z ∈ s
 · rw [Finset.insert_eq_of_mem hz]
   exact .refl ..
 obtain ⟨k,hk,e⟩:=frame hs hz hm
 simpa only [Frame.stage,Finset.insert_eq_of_mem k.contact,e] using
   k.chain le_rfl hk.le (F:=s) (by rfl) (fun u _=>k.cover u)
end Cap
end OAI.Transcendence.Tensor.Flat
namespace OAI.ABC.Cost.Scene
open OAI.Transcendence.Tensor MeasureTheory Flat Cap
open scoped RealInnerProductSpace
variable (s:Scene)
private lemma support_identity (v:Plane) :
   Cap.support s.sites v+Cap.support {s.A,s.M} v =
   Cap.support {s.A,s.M,s.T} v+Cap.support {s.A,s.M,s.L} v:=by
 rw [show s.sites = {s.L,s.T,s.A,s.M} by ext; simp [sites]; tauto]
 rw [show ({s.A,s.M,s.T} : Finset Plane) = {s.T,s.A,s.M} by ext; simp; tauto]
 rw [show ({s.A,s.M,s.L} : Finset Plane) = {s.L,s.A,s.M} by ext; simp; tauto]
 rw [ins (Finset.insert_nonempty ..),ins (Finset.insert_nonempty ..),
     ins (Finset.insert_nonempty ..)]
 rcases le_total 0 (v 0) with hv|hv
 · have hl : ⟪s.L,v⟫ ≤ Cap.support {s.A,s.M} v:=by
     refine le_trans ?_ (le_support (show s.M ∈ ({s.A,s.M} : Finset Plane) by simp) v)
     simp [L,M,pt,PiLp.inner_apply,Fin.sum_univ_two,hv]
   rw [max_eq_right (hl.trans (le_max_right ..)),max_eq_right hl]
 · have ht : ⟪s.T,v⟫ ≤ Cap.support {s.A,s.M} v:=by
     refine le_trans ?_ (le_support (show s.A ∈ ({s.A,s.M} : Finset Plane) by simp) v)
     simp [T,A,pt,PiLp.inner_apply,Fin.sum_univ_two]
     linarith only [hv,mul_nonpos_of_nonpos_of_nonneg hv (zero_le_one.trans s.gone)]
   rw [max_eq_right ht,add_comm]
private lemma width_identity :
   width s.sites+dist s.A s.M =
   width {s.A,s.M,s.T} + width {s.A,s.M,s.L}:=by
 rw [← width_pair,width_eq,width_eq,width_eq,width_eq, ← mul_add, ← mul_add,
     ← integral_add (Cap.integrable _) (Cap.integrable _),
     ← integral_add (Cap.integrable _) (Cap.integrable _)]
 exact congrArg _ (integral_congr_ae (.of_forall (support_identity s)))
lemma width_increment :
   width s.sites = width {s.A,s.M,s.T} +
     (dist s.A s.L+dist s.M s.L - dist s.A s.M)/2:=by
 linarith only [s.width_identity,dist_comm s.L s.A,
   show width {s.A,s.M,s.L} = (dist s.A s.M+dist s.M s.L+dist s.L s.A)/2
     from width_triangle ..]
lemma width_eq_perimeter :
   width s.sites = (dist s.A s.L+1+dist s.M s.T+dist s.A s.T)/2:=by
 rw [width_increment,width_triangle,perim3,dist_comm s.M s.L,
     dist_comm s.T s.A,dist_LM]
 ring
lemma width_upper:width s.sites ≤ dist s.A s.T+s.t^2:=by
 rw [width_eq_perimeter,dist_AT]
 linarith only [s.al.2,s.mt',sq_nonneg s.t,
   mul_le_mul_of_nonneg_left s.gone s.mt.1]
lemma width_lower :
   dist s.A s.T+s.t^2/10 ≤ width {s.A,s.M,s.T}:=by
 rw [width_triangle,perim3,dist_comm s.T s.A,dist_AT]
 linarith only [s.mt.1,s.am]
end OAI.ABC.Cost.Scene
namespace OAI.Transcendence.Tensor.Layout
variable {S S' X Y Z X' Y' I K K':Type}
variable {L:Layout S X} {M:Layout S Y} {N:Layout S Z}
variable {T T':X → K} {U:Y → K} {V:Z → K}
section Monoid
variable [CommMonoid K]
lemma Pure.congr (h:L.Pure T) (e : ∀ x,T x = T' x) : L.Pure T' :=
 funext e ▸ h
lemma pure_const (L:Layout S X) (c:K) : L.Pure (fun _=>c) :=
 ⟨∅,c,fun _ _=>1,fun _ _ _ _=>rfl,by simp⟩
lemma At.pure {s:S} (h:L.At s T) : L.Pure T:=by
 classical
 refine ⟨{s},1,fun i x=>if i = s then T x else 1, ?_,by simp⟩
 intro i x y e
 dsimp only
 split
 · subst i; exact h x y e
 · rfl
lemma Pure.mul (h:L.Pure T) (k:L.Pure T') : L.Pure (fun x=>T x*T' x):=by
 classical
 obtain ⟨s,c,f,hf,he⟩:=h
 obtain ⟨t,d,g,hg,he'⟩:=k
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
   (h : ∀ i ∈ s,L.Pure (T i)) : L.Pure (fun x => ∏ i ∈ s,T i x):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using L.pure_const (1:K)
 | @insert i s his ih =>
   simp only [Finset.prod_insert his]
   exact (h i (by simp)).mul (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
lemma Pure.pull {f:Y → X} (h:L.Pure T) (hf:M.Local L f) :
   M.Pure (fun y=>T (f y)):=by
 obtain ⟨s,c,g,hg,e⟩:=h
 exact ⟨s,c,fun i y=>g i (f y),fun i=>(hg i).pull hf,fun y=>e (f y)⟩
lemma Pure.map (h:L.Pure T) (f:S → S') : (L.map f).Pure T:=by
 obtain ⟨s,c,g,hg,e⟩:=h
 rw [funext e]
 exact (pure_const _ c).mul (pure_prod fun i _=>((hg i).map f).pure)
lemma Pure.hom [CommMonoid K'] {F:Type*} [FunLike F K K'] [MonoidHomClass F K K']
   (h:L.Pure T) (f:F) :
   L.Pure (fun x=>f (T x)):=by
 obtain ⟨s,c,g,hg,e⟩:=h
 exact ⟨s,f c,fun i x=>f (g i x),fun i=>(hg i).then_apply f,
   fun x=>by simp only [e,map_mul,_root_.map_prod]⟩
lemma Pure.factor (h:L.Pure T) (s:Finset S) (hs:L.supp ⊆ s) :
   ∃ (c:K) (f:S → X → K),
     (∀ i,L.At i (f i)) ∧ ∀ x,T x = c * ∏ i ∈ s,f i x:=by
 classical
 obtain ⟨t,c,f,hf,e⟩:=h
 rcases isEmpty_or_nonempty X with hem | ⟨⟨a⟩⟩
 · exact ⟨c,f,hf,fun x=>isEmptyElim x⟩
 let v:=t \ (s ∩ t)
 refine ⟨c * ∏ i ∈ v,f i a,fun i x=>if i ∈ t then f i x else 1, ?_, ?_⟩
 · intro i x y he
   dsimp only
   rw [hf i x y he]
 · intro x
   have hv : ∏ i ∈ v,f i a = ∏ i ∈ v,f i x:=by
     apply Finset.prod_congr rfl
     intro i hi
     obtain ⟨hi,his⟩:=Finset.mem_sdiff.mp hi
     apply hf i
     exact L.rel_of_notMem (fun hj=>his (Finset.mem_inter.mpr ⟨hs hj,hi⟩)) a x
   dsimp only
   rw [e,hv,Finset.prod_ite_mem,mul_assoc,
       Finset.prod_sdiff Finset.inter_subset_right]
lemma Pure.factor_nonempty (h:L.Pure T) (s:Finset S) (hne:s.Nonempty)
   (hs:L.supp ⊆ s) :
   ∃ f:S → X → K,(∀ i,L.At i (f i)) ∧ ∀ x,T x = ∏ i ∈ s,f i x:=by
 classical
 obtain ⟨c,f,hf,e⟩:=h.factor s hs
 obtain ⟨a,ha⟩:=hne
 refine ⟨fun i x=>(if i = a then c else 1)*f i x, ?_, ?_⟩
 · intro i x y he
   dsimp only
   rw [hf i x y he]
 · intro x
   simp only [e,Finset.prod_mul_distrib]
   simp [ha]
end Monoid
lemma pure_eq [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
   {f g:X → Y} (hf:L.Local M f) (hg:L.Local M g) :
   L.Pure (fun x=>if f x = g x then (1:K) else 0):=by
 classical
 let s:=M.finite_supp.toFinset
 refine ⟨s,1,fun i x=>if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
 · intro i x y e
   dsimp only
   rw [(M.coord_eq_iff i ..).mpr (hf i e),(M.coord_eq_iff i ..).mpr (hg i e)]
 · intro x
   have he:(∀ i ∈ s,M.coord i (f x) = M.coord i (g x)) ↔ f x = g x:=by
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
   ∑ x, ∏ i ∈ s,f i x = ∏ i ∈ s, ∑ᶠ y:L.Leg i,f i y.out:=by
 classical
 let (i:S):=Fintype.ofFinite (L.Leg i)
 simp only [finsum_eq_sum_of_fintype]
 rw [Finset.prod_subtype s (p:=(· ∈ s)) (fun _=>Iff.rfl),Fintype.prod_sum]
 apply Fintype.sum_equiv (L.legEquivOn s hs)
 intro x
 rw [Finset.prod_subtype s (p:=(· ∈ s)) (fun _=>Iff.rfl)]
 apply Finset.prod_congr rfl
 intro i _
 exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)
lemma Pure.contract [Fintype Y] {T:X × Y → K} (h:(L.prod M).Pure T) :
   L.Pure (fun x => ∑ y,T (x,y)):=by
 classical
 rcases isEmpty_or_nonempty Y with hem | hn
 · simpa using L.pure_const (0:K)
 obtain ⟨s,c,f,hf,e⟩:=h
 let s':=s ∪ M.finite_supp.toFinset
 let g (x:X) (i:S) (y:Y):=if i ∈ s then f i (x,y) else (1:K)
 refine ⟨s',c,fun i x => ∑ᶠ z:M.Leg i,g x i z.out, ?_, ?_⟩
 · intro i x x' he
   apply finsum_congr
   intro z
   simp only [g,hf i (x,z.out) (x',z.out) ⟨he,M.refl ..⟩]
 · intro x
   have hs':M.supp ⊆ s':=by
     intro i hi
     exact Finset.mem_union_right _ (by simpa)
   have hg : ∀ i,M.At i (g x i):=by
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
 (L.res_iff M ..).mpr ⟨f,hf,fun _=>rfl⟩
lemma Res.trans [Finite X] [Finite Y] (h:L.Res T M U) (k:M.Res U N V) :
   L.Res T N V:=by
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite Y
 rw [res_iff] at h k ⊢
 obtain ⟨f,hf,e⟩:=h
 obtain ⟨g,hg,e'⟩:=k
 let a (p:(X × Z) × Y):=(p.1.1,p.2)
 let b (p:(X × Z) × Y):=(p.2,p.1.2)
 have ha:((L.prod N).prod M).Local (L.prod M) a:=fun _ _ _ h=>⟨h.1.1,h.2⟩
 have hb:((L.prod N).prod M).Local (M.prod N) b:=fun _ _ _ h=>⟨h.2,h.1.2⟩
 refine ⟨_,((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
 intro z
 simp only [e',e,a,b,Finset.sum_mul,Finset.mul_sum,mul_assoc]
 rw [Finset.sum_comm]
lemma res_pull_contract [Finite X] [Fintype Z] (T:X → K)
   {f:Y × Z → X} {g:Y × Z → K}
   (hf:(M.prod N).Local L f) (hg:(M.prod N).Pure g) :
   L.Res T M (fun y => ∑ z,T (f (y,z))*g (y,z)):=by
 classical
 let:=Fintype.ofFinite X
 rw [res_iff]
 let a (p:(X × Y) × Z):=p.1.1
 let b (p:(X × Y) × Z):=(p.1.2,p.2)
 have ha:((L.prod M).prod N).Local L a:=fun _ _ _ h=>h.1.1
 have hb:((L.prod M).prod N).Local (M.prod N) b:=fun _ _ _ h=>⟨h.1.2,h.2⟩
 refine ⟨_,((hg.pull hb).mul (pure_eq ha (hf.comp hb))).contract, ?_⟩
 intro y
 simp only [a,b,Finset.mul_sum]
 rw [Finset.sum_comm (f:=fun x z=>T x*_)]
 simp
lemma res_pull_mul [Finite X] (T:X → K) {f:Y → X} {g:Y → K}
   (hf:M.Local L f) (hg:M.Pure g) :
   L.Res T M (fun y=>T (f y)*g y):=by
 have h:=M.local_fst (subsingle S Unit)
 simpa using res_pull_contract T (hf.comp h) (hg.pull h)
lemma res_pull [Finite X] (T:X → K) {f:Y → X} (hf:M.Local L f) :
   L.Res T M (fun y=>T (f y)):=by
 simpa using res_pull_mul T hf (M.pure_const (1:K))
lemma res_refl [Finite X] (L:Layout S X) (T:X → K) :
   L.Res T L T:=res_pull T L.local_id
lemma res_contract [Finite X] [Fintype Y] (L:Layout S X) (M:Layout S Y)
   (T:X × Y → K) :
   (L.prod M).Res T L (fun x => ∑ y,T (x,y)):=by
 simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1:K))
lemma res_mul [Finite X] (T:X → K) (h:L.Pure T') :
   L.Res T L (fun x=>T x*T' x) :=
 res_pull_mul T L.local_id h
lemma Res.tmul [Finite X] [Finite X']
   {L':Layout S X'} {M':Layout S Y'} {T':X' → K} {U':Y' → K}
   (h:L.Res T M U) (h':L'.Res T' M' U') :
   (L.prod L').Res (tmul T T') (M.prod M') (tmul U U'):=by
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite X'
 rw [res_iff] at h h' ⊢
 obtain ⟨f,hf,e⟩:=h
 obtain ⟨g,hg,e'⟩:=h'
 let D:=(L.prod L').prod (M.prod M')
 let a (p:(X × X') × (Y × Y')):=(p.1.1,p.2.1)
 let b (p:(X × X') × (Y × Y')):=(p.1.2,p.2.2)
 have ha:D.Local (L.prod M) a:=fun _ _ _ h=>⟨h.1.1,h.2.1⟩
 have hb:D.Local (L'.prod M') b:=fun _ _ _ h=>⟨h.1.2,h.2.2⟩
 refine ⟨_,(hf.pull ha).mul (hg.pull hb), ?_⟩
 intro y
 rw [tmul_apply,e,e',Finset.sum_mul,Fintype.sum_prod_type]
 simp only [Finset.mul_sum,tmul_apply,a,b]
 exact Finset.sum_congr rfl fun _ _ =>
   Finset.sum_congr rfl fun _ _=>mul_mul_mul_comm ..
lemma res_tpi [Fintype I] {X Y:I → Type} [∀ i,Finite (X i)]
   {L : ∀ i,Layout S (X i)} {M : ∀ i,Layout S (Y i)}
   {T : ∀ i,X i → K} {U : ∀ i,Y i → K}
   (h : ∀ i,(L i).Res (T i) (M i) (U i)) :
   (pi L).Res (tpi T) (pi M) (tpi U):=by
 classical
 let (i:I):=Fintype.ofFinite (X i)
 simp only [res_iff] at h ⊢
 obtain ⟨f,hf⟩:=Classical.axiomOfChoice h
 let a (i:I) (p:(∀ j,X j) × (∀ j,Y j)):=(p.1 i,p.2 i)
 have ha (i:I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
   fun _ _ _ h=>⟨h.1 i,h.2 i⟩
 refine ⟨fun p => ∏ i,f i (a i p),pure_prod (fun i _=>(hf i).1.pull (ha i)), ?_⟩
 intro y
 simp only [tpi_apply,fun i=>(hf i).2,Fintype.prod_sum,Finset.prod_mul_distrib,a]
lemma Res.tpow [Finite X] (h:L.Res T M U) (n:ℕ) :
   (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
 res_tpi (fun _=>h)
lemma sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
   (g:(I → X) → K) :
   ∑ x,Tensor.shared I X K x*g x = ∑ a,g (fun _=>a):=by
 classical
 let i:=Classical.arbitrary I
 let f (a:X) (_:I):=a
 have h (x:I → X) :
     Tensor.shared I X K x*g x = ∑ a,if x = f a then g x else 0:=by
   rw [Finset.sum_eq_single (x i)]
   · have hx:(∀ i j,x i = x j) ↔ x = f (x i) :=
       ⟨fun e=>funext (fun _=>e _ _),
         fun e i j=>(congrFun e i).trans (congrFun e j).symm⟩
     simp [Tensor.shared,hx]
   · intro b _ hb
     exact if_neg (fun e=>hb (congrFun e i).symm)
   · simp
 simp_rw [h]
 rw [Finset.sum_comm]
 simp [f]
lemma res_sum_shared [Finite X] [Fintype I] {U:I → Y → K} (s:Finset S)
   (hL:L.supp ⊆ s) (hM:M.supp ⊆ s) (h : ∀ i,L.Res T M (U i)) :
   (L.prod (shared (fun a:s=>(a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
     (fun y => ∑ i,U i y):=by
 classical
 let:=Fintype.ofFinite X
 simp only [res_iff] at h ⊢
 obtain ⟨f,hf⟩:=Classical.axiomOfChoice h
 have hs:(L.prod M).supp ⊆ s :=
   (L.supp_prod M).trans (Set.union_subset hL hM)
 rcases s.eq_empty_or_nonempty with rfl | hne
 ·
   have hc (i:I) : ∃ c:K, ∀ p,f i p = c:=by
     obtain ⟨c,g,_,e⟩:=(hf i).1.factor ∅ hs
     exact ⟨c,by simpa using e⟩
   obtain ⟨c,hc⟩:=Classical.axiomOfChoice hc
   refine ⟨_,pure_const _ (∑ i,c i), ?_⟩
   intro y
   simp [Fintype.sum_prod_type,fun i=>(hf i).2,hc,Tensor.shared,Finset.mul_sum]
   rw [Finset.sum_comm]
 · have:Nonempty (↥s):=hne.to_subtype
   obtain ⟨g,hg⟩:=Classical.axiomOfChoice fun i=>(hf i).1.factor_nonempty s hne hs
   let k (a:s) (p:(X × (s → I)) × Y):=g (p.1.2 a) a (p.1.1,p.2)
   refine ⟨fun p => ∏ a,k a p,pure_prod (fun a _=>At.pure (s:=a.val) ?_), ?_⟩
   · intro p q e
     dsimp only [k]
     rw [e.1.2 a rfl]
     exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
   · intro y
     simp only [Fintype.sum_prod_type,tmul_apply,fun i=>(hf i).2,
       mul_assoc, ← Finset.mul_sum,sum_shared_mul]
     rw [Finset.sum_comm]
     apply Finset.sum_congr rfl
     intro x _
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro i _
     rw [(hg i).2,Finset.prod_subtype s (p:=(· ∈ s)) (fun _=>Iff.rfl)]
end OAI.Transcendence.Tensor.Layout
namespace OAI.ERH
open OAI.Transcendence.Tensor
open scoped Classical
variable {S K X Y Z:Type} [Field K] {v:AbsoluteValue K ℝ}
lemma trivAV_apply (x:K) : trivAV K x = if x = 0 then 0 else 1:=rfl
lemma trivAV_eq_one {x:K} (hx:x ≠ 0) : trivAV K x = 1:=if_neg hx
lemma trivAV_le_one (x:K) : trivAV K x ≤ 1:=by
 simp only [trivAV_apply]; split <;> simp
lemma trivAV_ultra (K:Type) [Field K] : IsNonarchimedean (trivAV K):=by
 intro x y
 by_cases hx:x = 0
 · simp [hx]
 exact (trivAV_le_one _).trans ((trivAV_eq_one hx).symm.le.trans (le_max_left ..))
namespace FlexPrice
variable (P:FlexPrice S v)
section
variable [Finite X] [Finite Y]
@[simp]
lemma val_zero (L:Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl
@[simp]
lemma real_zero (L:Layout S X) : P.real L 0 = 0:=by simp [real]
lemma val_eq_real (L:Layout S X) {T:X → K} (hT:T ≠ 0) :
   P.val L T = ↑(P.real L T):=by
 unfold real
 have h:P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
 cases e:P.val L T
 · exact (h e).elim
 · rfl
lemma val_le_real (L:Layout S X) (T) : P.val L T ≤ ↑(P.real L T):=by
 rcases eq_or_ne T 0 with rfl | h
 · simp
 rw [P.val_eq_real L h]
lemma val_le_of_pull_mul {L:Layout S X} {M:Layout S Y} {T:X → K} {U:Y → K}
   {f:Y → X} {g:Y → K}
   (hf:M.Local L f) (hg:M.Pure g) (hi : ∀ y,v (g y) ≤ 1)
   (h : ∀ y,U y = T (f y)*g y) :
   P.val M U ≤ P.val L T:=by
 let:=Fintype.ofFinite X
 refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
   (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
 · intro ⟨x,y⟩
   by_cases hxy:x = f y <;> simp [hxy,hi]
 · intro y
   simp [h]
lemma val_le_of_pull {L:Layout S X} {M:Layout S Y} {T:X → K} {U:Y → K}
   {f:Y → X}
   (hf:M.Local L f)
   (h : ∀ y,U y = T (f y)) : P.val M U ≤ P.val L T :=
 P.val_le_of_pull_mul hf (M.pure_const 1) (by simp) (by simpa)
lemma val_pull_le {L:Layout S X} {M:Layout S Y} (T:X → K)
   {f:Y → X} (hf:M.Local L f) :
   P.val M (T ∘ f) ≤ P.val L T :=
 P.val_le_of_pull hf fun _=>rfl
lemma val_equiv {L:Layout S X} {M:Layout S Y} {T:X → K} {U:Y → K} (e:X ≃ Y)
   (he:L.Local M e) (h : ∀ x,T x = U (e x)) :
   P.val L T = P.val M U :=
 le_antisymm (P.val_le_of_pull he h)
   (P.val_le_of_pull he.symm fun y=>by rw [h,e.apply_symm_apply])
lemma val_comap (L:Layout S X) (T) (e:Y ≃ X) :
   P.val (L.comap e) (T ∘ e) = P.val L T :=
 P.val_equiv e (L.local_comap e) (fun _=>rfl)
lemma real_comap (L:Layout S X) (T) (e:Y ≃ X) :
   P.real (L.comap e) (T ∘ e) = P.real L T:=by rw [real,val_comap]; rfl
end
lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
   {L:Layout S X} {M:Layout S Y} {T:X → K} {U:Y → K} {f:X → Y}
   (hf:L.Local M f) (h : ∀ y,U y = ∑ x,if f x = y then T x else 0) :
   P.val M U ≤ P.val L T :=
 P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
   (by intro; split <;> simp) (by simp [h])
lemma val_contract_le [Finite X] [Fintype Y]
   (L:Layout S X) (M:Layout S Y) (T:X × Y → K) :
   P.val L (fun x => ∑ y,T (x,y)) ≤ P.val (L.prod M) T:=by
 let:=Fintype.ofFinite X
 refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
 rw [Fintype.sum_prod_type,Finset.sum_comm
   (s:=Finset.univ (α:=X))]
 simp
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
   {L:Layout S X} {M:Layout S Y} (N:Layout S Z) {T:X → K} {U:Y → K}
   (f:Y × Z → X) (g:Y × Z → K)
   (hf:(M.prod N).Local L f) (hg:(M.prod N).Pure g) (hi : ∀ i,v (g i) ≤ 1)
   (h : ∀ y,U y = ∑ z,T (f (y,z))*g (y,z)) :
   P.val M U ≤ P.val L T:=by
 rw [funext h]
 exact (P.val_contract_le M N (fun i=>T (f i)*g i)).trans
   (P.val_le_of_pull_mul hf hg hi fun _=>rfl)
section
variable [Finite X]
lemma val_one (L:Layout S X) [Nonempty X] :
   P.val L (fun _=>1) = 0:=by
 let T:X → K:=fun _=>1
 change P.val L T = 0
 have hT:T ≠ 0:=fun h=>one_ne_zero (congrFun h (Classical.arbitrary X))
 have h:P.val (L.prod L) (tmul T T) = P.val L T :=
   le_antisymm
     (P.val_le_of_pull (L.local_fst L) fun _=>mul_one _)
     (P.val_le_of_pull (L.local_id.prod L.local_id) fun _=>(mul_one _).symm)
 rw [P.val_tmul,P.val_eq_real L hT, ← WithBot.coe_add,WithBot.coe_eq_coe] at h
 rw [P.val_eq_real L hT,add_eq_left.mp h]
 rfl
lemma val_const (L:Layout S X) (c:K) [Nonempty X] :
   P.val L (fun _=>c) = logBot (v c):=by
 rw [show (fun _:X=>c) = c • fun _=>(1:K) from funext fun _=>(mul_one _).symm,
   P.val_smul,P.val_one,add_zero]
lemma entry_le_val (L:Layout S X) (T:X → K) (x:X) :
   logBot (v (T x)) ≤ P.val L T:=by
 have:Nonempty X:=⟨x⟩
 rw [← P.val_const L]
 exact P.val_pull_le T (L.local_const L x)
lemma val_pure {L:Layout S X} {T:X → K} (hT:L.Pure T)
   (x:X) (hx : ∀ y,v (T y) ≤ v (T x)) :
   P.val L T = logBot (v (T x)):=by
 refine le_antisymm ?_ (P.entry_le_val ..)
 have:Nonempty X:=⟨x⟩
 by_cases hz:T x = 0
 · have he:T = 0:=funext fun y =>
     v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
   exact (P.val_eq_bot.mpr he).le.trans bot_le
 rw [← P.val_const L]
 refine P.val_le_of_pull_mul L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
 · intro y
   rw [map_mul,map_inv₀]
   exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
 · intro y
   exact (mul_inv_cancel_left₀ hz _).symm
lemma val_delta [DecidableEq X] (L:Layout S X) (x:X) :
   P.val L (fun y=>if y = x then 1 else 0) = 0:=by
 refine (P.val_pure (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
 · intro y; by_cases h:y = x <;> simp [h]
 · simp [logBot]
lemma val_atom (a:S) (T:X → K) (x:X)
   (hx : ∀ y,v (T y) ≤ v (T x)) :
   P.val (Layout.atom a X) T = logBot (v (T x)) :=
 P.val_pure (Layout.at_atom a T).pure x hx
end
lemma val_tpi {I:Type} [Fintype I] {A:I → Type} [∀ i,Finite (A i)]
   (L : ∀ i,Layout S (A i)) (T) :
   P.val (Layout.pi L) (tpi T) = ∑ i,P.val (L i) (T i):=by
 rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
 · rw [Fintype.sum_empty]
   rw [show tpi T = fun _=>1 from funext (fun x=>Fintype.prod_empty _)]
   exact P.val_one _
 rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
   ← val_tpi (fun j : {j // j ≠ i}=>L j) (fun j=>T j),
   ← P.val_tmul]
 refine P.val_equiv (Equiv.piSplitAt i A)
   (fun _ _ _ h=>⟨h i,fun j=>h j⟩)
   (fun x=>Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x:=i) (· rfl)
lemma val_tpow [Finite X] (L:Layout S X) (T) (n:ℕ) :
   P.val (L.pow n) (tpow T n) = n • P.val L T:=by
 simp [Layout.pow,tpow,val_tpi]
end FlexPrice
lemma tmul_ne_zero {T:X → K} {U:Y → K} (hT:T ≠ 0) (hU:U ≠ 0) :
   tmul T U ≠ 0:=by
 obtain ⟨x,hx⟩:=Function.ne_iff.mp hT
 obtain ⟨y,hy⟩:=Function.ne_iff.mp hU
 exact Function.ne_iff.mpr ⟨(x,y),mul_ne_zero hx hy⟩
namespace FlexPrice
variable (P:FlexPrice S v)
lemma real_tmul [Finite X] [Finite Y] (L:Layout S X) (M:Layout S Y)
   {T U} (hT:T ≠ 0) (hU:U ≠ 0) :
   P.real (L.prod M) (tmul T U) = P.real L T+P.real M U:=by
 have h:=P.val_tmul L M T U
 rwa [P.val_eq_real _ (tmul_ne_zero hT hU),P.val_eq_real _ hT,P.val_eq_real _ hU,
   ← WithBot.coe_add,WithBot.coe_eq_coe] at h
end FlexPrice
end OAI.ERH
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor
open OAI.ERH
open Finset
open Real (exp)
lemma markedTensor_pigeonhole {x:ℝ} {N:ℕ}
   (hx:1 ≤ x) (hN:exp (1000*x) ≤ N)
   (f:ℕ → ℝ) (hf:f N - f 1 ≤ 100*x) :
   ∃ i:Fin N,1 ≤ i.val ∧
     ∀ k:ℝ,0 ≤ k → k ≤ 2*exp (100*x) →
     k*f (i.val+1) ≤ k*f i.val+1:=by
 have hnx:(1:ℝ) < N:=lt_of_lt_of_le
   ((lt_add_of_pos_left _ (by linarith:0 < 1000*x)).trans_le (Real.add_one_le_exp _))
   hN
 have hn:1 < N:=by exact_mod_cast hnx
 have hxp:1 ≤ exp (100*x):=Real.one_le_exp (by linarith)
 have h:(∑ i ∈ Ico 1 N,2*exp (100*x)*(f (i+1) - f i)) ≤
     ∑ _i ∈ Ico 1 N,(1:ℝ):=by
   rw [← mul_sum,sum_Ico_sub _ hn.le,sum_const,Nat.card_Ico,nsmul_eq_mul,
     mul_one,Nat.cast_sub hn.le,Nat.cast_one]
   calc
     _ ≤ 2*exp (100*x)*(100*x):=by gcongr
     _ = (200*x+1)*exp (100*x) - exp (100*x):=by ring
     _ ≤ exp (900*x)*exp (100*x) - 1:=by
       gcongr
       exact le_trans (by linarith) (Real.add_one_le_exp _)
     _ ≤ _:=by
       rw [← Real.exp_add,show 900*x+100*x = 1000*x by ring]
       gcongr
 obtain ⟨i,hi,hstep⟩:=exists_le_of_sum_le (nonempty_Ico.mpr hn) h
 obtain ⟨hip,hin⟩:=mem_Ico.mp hi
 refine ⟨⟨i,hin⟩,hip,fun k hk hku => ?_⟩
 rw [← sub_le_iff_le_add', ← mul_sub]
 rcases le_total 0 (f (i+1) - f i) with hpos|hneg
 · exact (mul_le_mul_of_nonneg_right hku hpos).trans hstep
 · exact (mul_nonpos_of_nonneg_of_nonpos hk hneg).trans zero_le_one
variable {K X:Type} [Field K]
lemma markedTensor_abv {v:AbsoluteValue K ℝ} (m:ℕ) {U C:X → K} {e c:ℝ}
   (he:0 ≤ e) (hU : ∀ x,v (U x) ≤ exp e)
   (hC : ∀ x,v (C x) ≤ exp c) (z:Fin m × (Fin m → X)) :
   v (markedTensor m U C z) ≤ exp (c+m*e):=by
 rcases z with ⟨k,x⟩
 rw [markedTensor_eq_mul_prod_erase,map_mul,map_prod,Real.exp_add]
 refine mul_le_mul (hC _) ?_ (prod_nonneg fun _ _=>v.nonneg _) (Real.exp_pos _).le
 calc
   _ ≤ ∏ _j ∈ univ.erase k,exp e :=
     prod_le_prod (fun _ _=>v.nonneg _) (fun _ _=>hU _)
   _ = exp ((univ.erase k).card*e):=by rw [prod_const,Real.exp_nat_mul]
   _ ≤ _:=by
     gcongr
     exact (card_erase_le ..).trans_eq (by simp)
lemma markedTensor_price_le [Finite X]
   (H:ColdPrice K) (m:ℕ) (L:Layout Plane X) (M:Plane)
   (T U C:X → K) (f:Bool × X → X)
   (hf:((Layout.atom M Bool).prod L).Local L f)
   (hU : ∀ x,U x = T (f (false,x)))
   (hC : ∀ x,C x = T (f (true,x))) :
   H.val (wave L M m) (markedTensor m U C) ≤ ↑((m:ℝ)*H.real L T):=by
 calc
   _ ≤ H.val (L.pow m) (tpow T m):=by
     refine H.val_le_of_pull (f:=fun (k,x) j=>f (decide (j = k),x j)) ?_ ?_
     · rintro a ⟨k,x⟩ ⟨k',x'⟩ ⟨hk,hx⟩ j
       exact hf a ⟨fun e=>congrArg (fun i=>decide (j = i)) (hk e),hx j⟩
     · rintro ⟨k,x⟩
       exact prod_congr rfl (fun j _=>by
         by_cases hj:j = k <;> simp [hj,hU,hC])
   _ = m • H.val L T:=H.val_tpow L T m
   _ ≤ _:=by
     rw [← nsmul_eq_mul,WithBot.coe_nsmul]
     exact nsmul_le_nsmul_right (H.val_le_real L T) m
end OAI.ABC.Cost
namespace OAI.ABC.Scale
variable (σ:Scale)
lemma S_pos:0 < σ.S:=lt_of_lt_of_le (by norm_num) σ.hS
lemma S_gt_one:1 < σ.S:=lt_of_lt_of_le (by norm_num) σ.hS
lemma n_pos:0 < σ.n:=σ.hn
lemma zeta_pos:0 < σ.zeta:=one_div_pos.mpr σ.S_pos
lemma zeta_lt_one:σ.zeta < 1:=(div_lt_one σ.S_pos).mpr σ.S_gt_one
lemma zeta_le_one:σ.zeta ≤ 1:=σ.zeta_lt_one.le
lemma B_pos:0 < σ.B:=pow_pos σ.S_pos _
lemma mstar_pos:0 < σ.mstar:=Nat.ceil_pos.mpr (Real.exp_pos _)
lemma N_pos:0 < σ.N:=Nat.ceil_pos.mpr (Real.exp_pos _)
instance:NeZero σ.n:=⟨σ.n_pos.ne'⟩
instance:NeZero σ.mstar:=⟨σ.mstar_pos.ne'⟩
instance:NeZero σ.N:=⟨σ.N_pos.ne'⟩
lemma lam_pos:0 < σ.lam:=one_div_pos.mpr (pow_pos σ.S_pos _)
lemma kappa_pos:0 < σ.kappa:=pow_pos σ.S_pos _
lemma cmask_pos:0 < σ.cmask:=pow_pos σ.S_pos _
lemma mstar_gt_one:1 < σ.mstar:=by
 apply Nat.lt_ceil.mpr
 rw [Nat.cast_one,Real.one_lt_exp_iff]
 exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos
end OAI.ABC.Scale
namespace OAI.ABC.Scale
open Real (exp log)
private lemma ceil_exp_le {x:ℝ} (hx:0 ≤ x) :
   (⌈exp x⌉₊ : ℝ) ≤ 2*exp x :=
 Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp hx))
private lemma log_ceil_exp_le {x:ℝ} (hx:0 ≤ x) :
   log ⌈exp x⌉₊ ≤ 1+x:=by
 rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.exp_pos x))),
   Real.exp_add]
 refine (ceil_exp_le hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le)
 exact le_trans (by norm_num) (Real.add_one_le_exp 1)
section
variable (σ:Scale)
lemma one_le_S:1 ≤ σ.S:=σ.S_gt_one.le
lemma one_le_B:1 ≤ σ.B:=one_le_pow₀ σ.one_le_S
lemma one_le_nB:1 ≤ σ.n*σ.B :=
 one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) σ.one_le_B
lemma mstar_le:σ.mstar ≤ 2*exp (100*σ.n*σ.B) :=
 ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)
lemma le_log_mstar:100*σ.n*σ.B ≤ log σ.mstar :=
 (Real.le_log_iff_exp_le (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.le_ceil _)
lemma log_mstar_le:log σ.mstar ≤ 101*σ.n*σ.B:=by
 refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
 linarith only [σ.one_le_nB]
lemma log_N_le:log σ.N ≤ 1001*σ.n*σ.B:=by
 refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
 linarith only [σ.one_le_nB]
end
end OAI.ABC.Scale
namespace OAI.ABC
namespace Scale
lemma mul_power_le (σ:Scale) {c:ℝ} {a b:ℕ} (hc:c ≤ 10^10) (hab:a < b) :
   c*σ.S^a ≤ σ.S^b:=by
 calc
   _ ≤ σ.S*σ.S^a:=mul_le_mul_of_nonneg_right (hc.trans σ.hS)
     (pow_nonneg σ.S_pos.le _)
   _ = σ.S^(a+1):=by rw [pow_succ']
   _ ≤ σ.S^b:=pow_le_pow_right₀ σ.S_gt_one.le hab
end Scale
end OAI.ABC
namespace OAI.ABC.Cost.Final
open OAI.Transcendence.Tensor Real
variable (σ:Scale)
private lemma one:1 ≤ ((σ.n:ℝ)*σ.S^120) :=
 one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) (one_le_pow₀ σ.one_le_S)
private lemma span:(dist σ.scene.A σ.scene.T)+2 ≤ σ.S^21:=by
 rw [Scene.dist_AT]
 calc
   _ ≤ 5*σ.scene.g:=by linarith only [σ.scene.gone]
   _ ≤ _:=σ.mul_power_le (by norm_num) (by decide)
lemma width:(Flat.width σ.scene.sites)+1 ≤ σ.S^21:=by
 have:σ.scene.t^2 ≤ 1:=by
   nlinarith only [σ.scene.th.1,σ.scene.th.2]
 linear_combination σ.scene.width_upper+this+span σ
private lemma fee:markingCost σ ≤ 2*((σ.n:ℝ)*σ.S^120):=by
 have:=σ.one_le_S
 rw [markingCost,Scale.zeta,one_div,div_inv_eq_mul,two_mul]
 refine add_le_add (one σ) ?_
 calc
   _ ≤ σ.S^21*300*σ.S:=by gcongr; exact width σ
   _ = 300*σ.S^22:=by ring
   _ ≤ σ.S^120:=σ.mul_power_le (by norm_num) (by decide)
   _ ≤ _:=le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)
private lemma bit:(Flat.width σ.scene.sites)*log 2 ≤ ((σ.n:ℝ)*σ.S^120):=by
 have:=σ.one_le_S
 calc
   _ ≤ σ.S^21*1:=mul_le_mul
     (by linarith only [width σ])
     (by linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
     (log_nonneg (by norm_num)) (by positivity)
   _ ≤ σ.S^120:=by rw [mul_one]; gcongr; decide
   _ ≤ _:=le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)
private lemma premium:(dist σ.scene.A σ.scene.T)*(σ.n*σ.S^5) ≤ ((σ.n:ℝ)*σ.S^120):=by
 have:=σ.one_le_S
 calc
   _ ≤ σ.S^21*(σ.n*σ.S^5):=by gcongr; linarith only [span σ]
   _ = σ.n*σ.S^26:=by ring
   _ ≤ ((σ.n:ℝ)*σ.S^120):=by gcongr; decide
private lemma rate:σ.scene.t^2*σ.B = σ.S^120:=by
 have:=σ.S_pos
 change (1/σ.S^40)^2*σ.S^200 = _
 field_simp
private lemma gain :
   (dist σ.scene.A σ.scene.T)*log σ.mstar+10*((σ.n:ℝ)*σ.S^120) ≤ Flat.width {σ.scene.A,σ.scene.M,σ.scene.T} * log σ.mstar:=by
 have:0 ≤ log σ.mstar:=log_natCast_nonneg _
 linear_combination
   log σ.mstar*σ.scene.width_lower +
   (σ.scene.t^2/10)*σ.le_log_mstar -
   10*(σ.n:ℝ)*rate σ
private lemma full:(Flat.width σ.scene.sites)*log σ.mstar ≤ (dist σ.scene.A σ.scene.T)*log σ.mstar+σ.n*σ.S^180:=by
 have:0 ≤ log σ.mstar:=log_natCast_nonneg _
 have small:101*σ.S^120 ≤ σ.S^180:=σ.mul_power_le (by norm_num) (by decide)
 linear_combination
   log σ.mstar*σ.scene.width_upper +
   σ.scene.t^2*σ.log_mstar_le +
   101*(σ.n:ℝ)*rate σ+(σ.n:ℝ)*small
lemma mismatch {u P v b:ℝ} (hu:u ≤ P) (hv:v ≤ σ.n*σ.S^5+b) :
   markingCost σ +
       max
         (u+(dist σ.scene.A σ.scene.T)*log σ.mstar+(dist σ.scene.A σ.scene.T)*v)
         (P+(dist σ.scene.A σ.scene.T)*b - σ.n*σ.S^180+(Flat.width σ.scene.sites)*(log σ.mstar+log 2)) +
       2*(Flat.width σ.scene.sites)*log 2+1 <
     P - 3*σ.n*σ.S^120 +
       Flat.width {σ.scene.A,σ.scene.M,σ.scene.T} * log σ.mstar+(dist σ.scene.A σ.scene.T)*b:=by
 have upper :
     max
       (u+(dist σ.scene.A σ.scene.T)*log σ.mstar+(dist σ.scene.A σ.scene.T)*v)
       (P+(dist σ.scene.A σ.scene.T)*b - σ.n*σ.S^180+(Flat.width σ.scene.sites)*(log σ.mstar+log 2)) ≤
     P+(dist σ.scene.A σ.scene.T)*b+(dist σ.scene.A σ.scene.T)*log σ.mstar+((σ.n:ℝ)*σ.S^120) :=
   max_le
     (by linear_combination hu+(dist σ.scene.A σ.scene.T)*hv+premium σ)
     (by linear_combination full σ+bit σ)
 have gap:0 < ((σ.n:ℝ)*σ.S^120):=zero_lt_one.trans_le (one σ)
 linear_combination fee σ+upper+2*bit σ+one σ+gap+gain σ
end OAI.ABC.Cost.Final
namespace OAI.ABC.Cost
lemma small_step {σ:Scale} (f:ℕ → ℝ)
   (bd:f σ.N - f 1 ≤ 3*σ.n*σ.S^120) :
   ∃ i:Fin σ.N,1 ≤ i.val ∧ f (i.val+1) ≤ f i.val+1/(2*σ.mstar):=by
 have hs:=σ.one_le_S
 have hm:(0:ℝ) < σ.mstar:=Nat.cast_pos.mpr σ.mstar_pos
 obtain ⟨i,hi,step⟩:=markedTensor_pigeonhole (N:=σ.N) σ.one_le_nB
   (by rw [← mul_assoc]; exact Nat.le_ceil _) (fun j=>2*f j) (by
     calc
       _ ≤ 6*σ.n*σ.S^120:=by linear_combination 2*bd
       _ ≤ 100*(σ.n*σ.B):=by rw [← mul_assoc]; unfold Scale.B; gcongr <;> norm_num)
 specialize step σ.mstar hm.le (by rw [← mul_assoc]; exact σ.mstar_le)
 refine ⟨i,hi, ?_⟩
 rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
 linear_combination step
end OAI.ABC.Cost
namespace OAI.ERH
open Function
@[simp] lemma expBot_bot:expBot ⊥ = 0:=rfl
@[simp] lemma expBot_coe (x:ℝ) : expBot x = Real.exp x:=rfl
@[simp] lemma expBot_zero:expBot 0 = 1:=Real.exp_zero
lemma expBot_add (x y:WithBot ℝ) : expBot (x+y) = expBot x*expBot y:=by
 induction x <;> induction y <;> simp [← WithBot.coe_add,Real.exp_add]
lemma expBot_sum {ι:Type*} (s:Finset ι) (f:ι → WithBot ℝ) :
   expBot (∑ i ∈ s,f i) = ∏ i ∈ s,expBot (f i):=by
 classical
 induction s using Finset.induction_on <;> simp_all [expBot_add]
lemma expBot_strictMono:StrictMono expBot:=by
 intro x y
 induction x <;> induction y <;> simp [Real.exp_pos]
lemma expBot_injective:Injective expBot:=expBot_strictMono.injective
variable {x y:WithBot ℝ}
@[simp] lemma expBot_le_expBot:expBot x ≤ expBot y ↔ x ≤ y:=expBot_strictMono.le_iff_le
@[simp] lemma expBot_eq_expBot:expBot x = expBot y ↔ x = y:=expBot_injective.eq_iff
@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x:=expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)
@[simp] lemma expBot_eq_zero:expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot,expBot_eq_expBot]
variable {a b:ℝ}
@[simp] lemma logBot_zero:logBot 0 = ⊥ := by simp [logBot]
lemma logBot_of_ne_zero (ha:a ≠ 0) : logBot a = Real.log a:=if_neg ha
@[simp] lemma logBot_eq_bot:logBot a = ⊥ ↔ a = 0:=by simp [logBot]
@[simp] lemma logBot_one:logBot 1 = 0:=by simp [logBot]
@[simp] lemma logBot_exp (a:ℝ) : logBot (Real.exp a) = a:=by simp [logBot]
@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x:=by induction x <;> simp
lemma expBot_logBot (ha:0 ≤ a) : expBot (logBot a) = a:=by
 rcases ha.eq_or_lt with h | h
 · simp [← h]
 rw [logBot_of_ne_zero h.ne',expBot_coe,Real.exp_log h]
lemma logBot_le_logBot (ha:0 ≤ a) (hb:0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b:=by
 rw [← expBot_le_expBot,expBot_logBot ha,expBot_logBot hb]
lemma logBot_mono (ha:0 ≤ a) (hab:a ≤ b) : logBot a ≤ logBot b :=
 (logBot_le_logBot ha (ha.trans hab)).mpr hab
lemma logBot_mul (a b:ℝ) : logBot (a*b) = logBot a+logBot b:=by
 by_cases ha:a = 0
 · simp [ha]
 by_cases hb:b = 0
 · simp [hb]
 simp [logBot,ha,hb,Real.log_mul ha hb]
@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl
@[local simp] lemma scaleBot_coe (a b:ℝ) : scaleBot a b = ↑(a*b):=rfl
@[simp] lemma scaleBot_eq_bot:scaleBot a x = ⊥ ↔ x = ⊥ := by
 induction x <;> simp [-WithBot.coe_mul]
@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x:=by induction x <;> simp
@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0:=by simpa using scaleBot_coe a 0
lemma scaleBot_add (a x y) : scaleBot a (x+y) = scaleBot a x+scaleBot a y:=by
 induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul,mul_add]
lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a*b) x:=by
 induction x <;> simp [-WithBot.coe_mul,mul_assoc]
lemma scaleBot_sum {ι:Type*} (s:Finset ι) (a) (f:ι → WithBot ℝ) :
   scaleBot a (∑ i ∈ s,f i) = ∑ i ∈ s,scaleBot a (f i):=by
 classical
 induction s using Finset.induction_on <;> simp_all [scaleBot_add]
lemma scaleBot_injective (ha:a ≠ 0) : Injective (scaleBot a) :=
 WithBot.map_injective (mul_right_injective₀ ha)
lemma scaleBot_mono (ha:0 ≤ a) : Monotone (scaleBot a):=by
 intro x y
 induction x <;> induction y <;> simp [-WithBot.coe_mul]
 exact fun h=>mul_le_mul_of_nonneg_left h ha
lemma scaleBot_strictMono (ha:0 < a) : StrictMono (scaleBot a) :=
 (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')
lemma scaleBot_le_scaleBot (ha:0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
 (scaleBot_strictMono ha).le_iff_le
variable {I J:Type*} [Fintype I] [Fintype J] {w:ℝ}
lemma soft_zero (c:I → WithBot ℝ) : soft 0 c = Finset.univ.sup c:=if_pos rfl
lemma expBot_soft (hw:w ≠ 0) (c:I → WithBot ℝ) :
   expBot (scaleBot w⁻¹ (soft w c)) = ∑ i,expBot (scaleBot w⁻¹ (c i)):=by
 rw [soft,if_neg hw,scaleBot_scaleBot,inv_mul_cancel₀ hw,scaleBot_one,expBot_logBot]
 exact Finset.sum_nonneg (fun _ _=>expBot_nonneg _)
@[simp] lemma soft_eq_bot {c:I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i,c i = ⊥ := by
 by_cases h:w = 0
 · simp [h,soft_zero,Finset.sup_eq_bot_iff]
 rw [soft,if_neg h,scaleBot_eq_bot,logBot_eq_bot,
     Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>expBot_nonneg _)]
 simp
@[simp] lemma soft_bot (w:ℝ) : soft w (fun _:I => ⊥) = ⊥ := by simp
@[simp] lemma soft_empty [IsEmpty I] (w:ℝ) (c:I → WithBot ℝ) : soft w c = ⊥ := by simp
lemma soft_equiv (w:ℝ) (e:I ≃ J) (c:J → WithBot ℝ) :
   soft w (fun i=>c (e i)) = soft w c:=by
 by_cases h:w = 0
 · rw [h,soft_zero,soft_zero]
   simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
 apply scaleBot_injective (inv_ne_zero h)
 apply expBot_injective
 rw [expBot_soft h,expBot_soft h]
 exact e.sum_comp (fun i=>expBot (scaleBot w⁻¹ (c i)))
lemma soft_add_const (w:ℝ) (c:I → WithBot ℝ) (x:WithBot ℝ) :
   soft w (fun i=>c i+x) = soft w c+x:=by
 by_cases h:w = 0
 · rw [h,soft_zero,soft_zero]
   exact (Finset.apply_sup_eq_sup_comp (· + x)
     (show Monotone (· + x) from fun _ _ h=>add_le_add_left h x).map_sup (by simp)).symm
 apply scaleBot_injective (inv_ne_zero h)
 apply expBot_injective
 rw [expBot_soft h,scaleBot_add,expBot_add,expBot_soft h]
 simp_rw [scaleBot_add,expBot_add,Finset.sum_mul]
lemma soft_const [Nonempty I] (w:ℝ) (x:WithBot ℝ) :
   soft w (fun _:I=>x) = x + ↑(w*Real.log (Fintype.card I)):=by
 by_cases h:w = 0
 · rw [h,soft_zero,Finset.sup_const Finset.univ_nonempty,zero_mul,WithBot.coe_zero,add_zero]
 apply scaleBot_injective (inv_ne_zero h)
 apply expBot_injective
 rw [expBot_soft h,Finset.sum_const,Finset.card_univ,scaleBot_add,expBot_add,
     scaleBot_coe,inv_mul_cancel_left₀ h,expBot_coe,Real.exp_log (by positivity),
     nsmul_eq_mul,mul_comm]
lemma soft_mono (hw:0 ≤ w) {c d:I → WithBot ℝ} (h : ∀ i,c i ≤ d i) :
   soft w c ≤ soft w d:=by
 rcases hw.eq_or_lt with hz | hp
 · rw [← hz,soft_zero,soft_zero]
   exact Finset.sup_mono_fun (fun i _=>h i)
 rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot,expBot_soft hp.ne',
     expBot_soft hp.ne']
 exact Finset.sum_le_sum (fun i _ =>
   expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))
lemma le_soft (hw:0 ≤ w) (c:I → WithBot ℝ) (i:I) : c i ≤ soft w c:=by
 rcases hw.eq_or_lt with hz | hp
 · rw [← hz,soft_zero]
   exact Finset.le_sup (Finset.mem_univ i)
 rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot,expBot_soft hp.ne']
 exact Finset.single_le_sum (f:=fun j=>expBot (scaleBot w⁻¹ (c j)))
   (fun j _=>expBot_nonneg _) (Finset.mem_univ i)
lemma soft_le_add_log_card (hw:0 ≤ w) {c:I → WithBot ℝ} (h : ∀ i,c i ≤ x) :
   soft w c ≤ x + ↑(w*Real.log (Fintype.card I)):=by
 cases isEmpty_or_nonempty I
 · simp
 rw [← soft_const]
 exact soft_mono hw h
variable {K:I → Type*} [∀ i,Fintype (K i)]
lemma soft_sigma (w:ℝ) (c:(Σ i,K i) → WithBot ℝ) :
   soft w c = soft w (fun i=>soft w (fun j=>c ⟨i,j⟩)):=by
 by_cases h:w = 0
 · simp only [h,soft_zero]
   simpa using Finset.sup_sigma Finset.univ (fun _=>Finset.univ) c
 apply scaleBot_injective (inv_ne_zero h)
 apply expBot_injective
 simp_rw [expBot_soft h]
 exact Fintype.sum_sigma _
lemma soft_fiberwise [DecidableEq J] (w:ℝ) (f:I → J) (c:I → WithBot ℝ) :
   soft w c = soft w (fun j=>soft w (fun i : {i // f i = j}=>c i)):=by
 rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c,soft_sigma]
 rfl
lemma sum_soft [DecidableEq I] (w:ℝ) (c : ∀ i:I,K i → WithBot ℝ) :
   ∑ i,soft w (c i) = soft w (fun f : ∀ i,K i => ∑ i,c i (f i)):=by
 by_cases h:w = 0
 ·
   simp only [h,soft_zero]
   apply le_antisymm
   · by_cases hn : ∀ i,Nonempty (K i)
     · choose f _ hf using fun i=>Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
       simp_rw [hf]
       exact Finset.le_sup (f:=fun f : ∀ i,K i => ∑ i,c i (f i)) (Finset.mem_univ f)
     · obtain ⟨i,hi⟩:=not_forall.mp hn
       have:=not_nonempty_iff.mp hi
       exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i,Finset.mem_univ _,by simp⟩))
         bot_le
   · exact Finset.sup_le fun f _ =>
       Finset.sum_le_sum fun i _=>Finset.le_sup (Finset.mem_univ (f i))
 apply scaleBot_injective (inv_ne_zero h)
 apply expBot_injective
 simp_rw [expBot_soft h,scaleBot_sum,expBot_sum,expBot_soft h]
 exact Fintype.prod_sum _
lemma nsmul_soft (n:ℕ) (w:ℝ) (c:I → WithBot ℝ) :
   n • soft w c = soft w (fun f:Fin n → I => ∑ i,c (f i)):=by
 simpa using sum_soft w (fun _:Fin n=>c)
private noncomputable def expIso:WithBot ℝ ≃o NNReal where
 toFun x:=⟨expBot x,expBot_nonneg x⟩
 invFun a:=logBot a
 left_inv x:=logBot_expBot x
 right_inv a:=NNReal.eq (expBot_logBot a.2)
 map_rel_iff':=expBot_le_expBot
lemma continuous_expBot:Continuous expBot :=
 NNReal.continuous_coe.comp expIso.continuous
lemma continuous_logBot:Continuous logBot:=by
 have habs:Continuous (fun x:ℝ=>(⟨|x|,abs_nonneg _⟩ : NNReal)) :=
   continuous_id.abs.subtype_mk _
 refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
 change logBot |x| = logBot x
 simp [logBot]
lemma continuous_scaleBot (ha:0 < a) : Continuous (scaleBot a):=by
 let e:WithBot ℝ ≃o WithBot ℝ :=
   { toFun:=scaleBot a
     invFun:=scaleBot a⁻¹
     left_inv:=by
       intro x
       rw [scaleBot_scaleBot,inv_mul_cancel₀ ha.ne',scaleBot_one]
     right_inv:=by
       intro x
       rw [scaleBot_scaleBot,mul_inv_cancel₀ ha.ne',scaleBot_one]
     map_rel_iff':=scaleBot_le_scaleBot ha }
 exact e.continuous
scoped instance:ContinuousAdd (WithBot ℝ) where
 continuous_add:=by
   have h:Continuous (fun p:WithBot ℝ × WithBot ℝ=>logBot (expBot p.1*expBot p.2)):=by
     exact continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
   simpa [← expBot_add] using h
lemma continuous_soft (hw:0 ≤ w) : Continuous (soft (I:=I) w):=by
 rcases hw.eq_or_lt with hz | hp
 · subst w
   unfold soft
   simp only [↓reduceIte]
   exact Continuous.finset_sup_apply fun i _=>continuous_apply i
 unfold soft
 simp only [if_neg hp.ne']
 exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
   continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))
end OAI.ERH
namespace OAI.ERH.Price
open OAI.Transcendence.Tensor
open scoped Classical
variable {S K X Y I:Type} [Field K] {W:Finset S → ℝ} {v:AbsoluteValue K ℝ}
   [Finite X] [Finite Y] [Fintype I] (P:Price W v)
   {L:Layout S X} {s:Finset S}
lemma direct_tags [DecidableEq Y] (hs:s.Nonempty) (hL:L.supp ⊆ s)
   {M:Layout S Y} (hM:M.supp ⊆ s)
   {f:I → Y} (hf : ∀ a ∈ s, ∀ i j,M.rel a (f i) (f j) → i = j)
   (T:I → X → K) :
   P.val (L.prod M) (∑ i,tmul (T i) (fun y=>if y = f i then 1 else 0)) =
     soft (W s) (fun i=>P.val L (T i)):=by
 rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
 · simp [P.val_tmul,P.val_delta]
 · intro a ha i j x y h hx hy
   simp at hx hy
   apply hf a ha
   rw [← hx.1, ← hy.1]
   exact h.2
lemma val_sum_le_soft (hs:s.Nonempty) (hL:L.supp ⊆ s) (T:I → X → K) :
   P.val L (∑ i,T i) ≤ soft (W s) (fun i=>P.val L (T i)):=by
 let M:=Layout.shared (Subtype.val:s → S) I
 let f (i:I) : s → I:=fun _=>i
 have hM:M.supp ⊆ s :=
   (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
     (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
 rw [← P.direct_tags hs hL hM (f:=f) (fun a ha i j h=>h ⟨a,ha⟩ rfl) T]
 refine (P.val_contract_le L M _).trans_eq' ?_
 congr 1
 funext x
 simp only [Finset.sum_apply,tmul_apply]
 rw [Finset.sum_comm]
 simp
lemma val_label_soft [DecidableEq X] (hs:s.Nonempty) (hL:L.supp ⊆ s)
   {f:I → X} (hf : ∀ a ∈ s, ∀ i j,L.rel a (f i) (f j) → i = j) :
   P.val L (∑ i,fun x=>if x = f i then 1 else 0) =
     soft (W s) (fun _:I=>0):=by
 rw [P.direct hs hL]
 · simp [P.val_delta]
 · intro a ha i j x y h hx hy
   simp at hx hy
   apply hf a ha
   rwa [← hx, ← hy]
lemma val_shared_soft [DecidableEq S] [Nonempty I]
   (f:I → S) (X:Type) [Fintype X] :
   P.val (Layout.shared f X) (shared I X K) =
     soft (W (Finset.univ.image f)) (fun _:X=>0):=by
 let g (x:X) : I → X:=fun _=>x
 have hd:shared I X K = ∑ x,fun y=>if y = g x then 1 else 0:=by
   funext y
   rw [Finset.sum_apply]
   let i:I:=Classical.arbitrary I
   rw [Finset.sum_eq_single (y i)]
   · unfold shared
     have:(∀ i j,y i = y j) ↔ y = g (y i) :=
       ⟨fun h=>funext (fun _=>h ..),
        fun h i j=>(congrFun h i).trans (congrFun h j).symm⟩
     simp only [this]
   · exact fun x _ hx=>if_neg (fun h=>hx (congrFun h i).symm)
   · simp
 rw [hd]
 apply P.val_label_soft (Finset.univ_nonempty.image f)
 · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
     (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
 · intro a ha
   obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
   exact fun _ _ h=>h i rfl
lemma val_wire_soft [DecidableEq S] (a b:S) (X:Type) [Fintype X] :
   P.val (Layout.wire a b X) (wire X K) =
     soft (W {a,b}) (fun _:X=>0):=by
 have hd:wire X K = ∑ x,fun y=>if y = (x,x) then 1 else 0:=by
   funext ⟨y,z⟩
   simp [wire,ite_and,eq_comm]
 rw [hd]
 apply P.val_label_soft (by simp)
 · exact (Layout.supp_prod _ _).trans (Set.union_subset
     ((Layout.supp_atom _ _).trans (by simp))
     ((Layout.supp_atom _ _).trans (by simp)))
 · intro c hc x y h
   simp only [Finset.mem_insert,Finset.mem_singleton] at hc
   exact hc.elim h.1 h.2
lemma val_shared [DecidableEq S] [Nonempty I]
   (f:I → S) (X:Type) [Finite X] [Nonempty X] :
   P.val (Layout.shared f X) (shared I X K) =
     ↑(W (Finset.univ.image f)*Real.log (Nat.card X)):=by
 let:=Fintype.ofFinite X
 rw [P.val_shared_soft,soft_const,zero_add,Nat.card_eq_fintype_card]
lemma val_wire [DecidableEq S] (a b:S) (X:Type) [Finite X] [Nonempty X] :
   P.val (Layout.wire a b X) (wire X K) =
     ↑(W {a,b} * Real.log (Nat.card X)):=by
 let:=Fintype.ofFinite X
 rw [P.val_wire_soft,soft_const,zero_add,Nat.card_eq_fintype_card]
lemma val_sum_le (hs:s.Nonempty) (hL:L.supp ⊆ s) {T:I → X → K}
   {b:WithBot ℝ} (h : ∀ i,P.val L (T i) ≤ b) :
   P.val L (∑ i,T i) ≤ b + ↑(W s*Real.log (Fintype.card I)) :=
 (P.val_sum_le_soft hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)
end OAI.ERH.Price
section
namespace OAI.ERH
open OAI.Transcendence.Tensor
open scoped Classical
variable {S K X:Type} [Field K] {W:Finset S → ℝ} {v:AbsoluteValue K ℝ}
abbrev Price.toLocalPrice (P:Price W v) : LocalPrice W v where
 toFlexPrice:=P.toFlexPrice
 width_nonneg:=P.width_nonneg
 width_singleton:=P.width_singleton
 val_wire:=by
   intro _ a b Y _ _
   exact P.val_wire a b Y
 val_sum_le hs hL _ _ h:=P.val_sum_le hs hL h
namespace LocalPrice
variable [Finite X] (P:LocalPrice W v) {L:Layout S X} {s:Finset S}
lemma val_add_le (hs:s.Nonempty) (hL:L.supp ⊆ s) (T U:X → K) :
   P.val L (T+U) ≤ max (P.val L T) (P.val L U) + ↑(W s*Real.log 2):=by
 simpa [Fin.sum_univ_succ] using
   P.val_sum_le hs hL (T := ![T,U]) (b:=max (P.val L T) (P.val L U))
     (by intro i; fin_cases i <;> simp)
lemma val_le_of_entry_le (hs:s.Nonempty) (hL:L.supp ⊆ s)
   {T:X → K} {b:WithBot ℝ} (h : ∀ x,logBot (v (T x)) ≤ b) :
   P.val L T ≤ b + ↑(W s*Real.log (Nat.card X)):=by
 let:=Fintype.ofFinite X
 let E (x:X):=T x • fun y=>if y = x then (1:K) else 0
 have hsum:T = ∑ x,E x:=funext fun y=>by simp [E]
 rw [hsum,Nat.card_eq_fintype_card]
 refine P.val_sum_le hs hL (fun x => ?_)
 simpa [E,P.val_smul,P.val_delta] using h x
end LocalPrice
end OAI.ERH
end
namespace OAI.ABC.Cost
open OAI.ERH
open OAI.Transcendence.Tensor Flat.Cap Filter Topology
open Real (log)
open scoped Classical
variable {K X I:Type} [Field K] [Finite X] [Fintype I] [DecidableEq I]
 {v:AbsoluteValue K ℝ} (p:PlanePrice v)
 {L:Layout Plane X} {a b c:Plane}
private lemma switch
   {T U:X → K} {f g h:X → I}
   (hf:L.At a f) (hg:L.At b g) (hh:L.At c h)
   (he : ∀ x,T x ≠ 0 → f x = g x)
   (hU : ∀ x,U x = if f x = h x then T x else 0)
   {J:Finset ℕ} (hJ:J ⊆ Finset.range (Fintype.card I)) (free:ThreeAPFree (J:Set ℕ)) :
   let W:=Fin (3*Fintype.card I)
   p.val L U+p.val (Layout.shared ![a,b,c] J) (shared (Fin 3) J K) ≤
   p.val L T+(p.val (Layout.wire a c W) (wire W K) +
     p.val (Layout.wire b c W) (wire W K)):=by
 intro W
 let e:=Fintype.equivFin I
 have bound (j:J):=Finset.mem_range.mp (hJ j.property)
 let m (x:I) (j:J) : W:=⟨(e x).val+j.val,by have:=bound j; omega⟩
 let n (x:I) (j:J) : W:=⟨(e x).val+2*j.val,by have:=bound j; omega⟩
 have match_iff (x y:I) (j:Fin 3 → J) :
     (m x (j 0) = m y (j 2) ∧ n x (j 1) = n y (j 2)) ↔ x = y ∧ ∀ a b,j a = j b:=by
   constructor
   · simp only [m,n,W,Fin.mk.injEq]
     rintro ⟨hm,hn⟩
     have hj:=free (j 0).property (j 1).property (j 2).property (by omega)
     have all (a) : j a = j 0:=by
       apply Subtype.ext
       rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> omega
     exact ⟨e.injective (Fin.ext (by omega)),fun a b=>(all a).trans (all b).symm⟩
   · rintro ⟨rfl,hj⟩
     rw [hj 0 2,hj 1 2]
     exact ⟨rfl,rfl⟩
 let pull (z:X × (Fin 3 → J)):=(z.1,
   (m (f z.1) (z.2 0),m (h z.1) (z.2 2)),
   (n (g z.1) (z.2 1),n (h z.1) (z.2 2)))
 simp only [← p.val_tmul]
 refine p.val_le_of_pull (f:=pull) ?_ ?_
 · rintro s x y ⟨hxy,hj⟩
   refine ⟨hxy,⟨?_, ?_⟩, ?_, ?_⟩
   · rintro rfl; exact congrArg₂ m (hf _ _ hxy) (hj 0 rfl)
   · rintro rfl; exact congrArg₂ m (hh _ _ hxy) (hj 2 rfl)
   · rintro rfl; exact congrArg₂ n (hg _ _ hxy) (hj 1 rfl)
   · rintro rfl; exact congrArg₂ n (hh _ _ hxy) (hj 2 rfl)
 · rintro ⟨x,j⟩
   by_cases hx:T x = 0
   · simp [pull,hU,hx]
   · simp only [tmul_apply,pull,hU,shared,wire, ← he x hx,
       mul_ite,mul_one,mul_zero, ← ite_and]
     exact if_congr (and_comm.trans ((match_iff _ _ _).symm.trans and_comm)) rfl rfl
variable [Nonempty I]
private lemma switch_estimate
   {T U:X → K} {f g h:X → I}
   (hf:L.At a f) (hg:L.At b g) (hh:L.At c h)
   (he : ∀ x,T x ≠ 0 → f x = g x)
   (hU : ∀ x,U x = if f x = h x then T x else 0) :
   let r:=log (Fintype.card I)
   let w:=Flat.width {a,b,c}
   p.val L U+(↑(w*(r - 4 * √r)) : WithBot ℝ) ≤
   p.val L T+(↑((dist a c+dist b c)*(log 3+r)) : WithBot ℝ):=by
 intro r w
 obtain ⟨J,hJ,card,free⟩:=rothNumberNat_spec (Fintype.card I)
 have bound:(Fintype.card I:ℝ)*Real.exp (-4 * √r) ≤ J.card :=
   card ▸ Behrend.roth_lower_bound
 have hpos:0 < (J.card:ℝ):=lt_of_lt_of_le (by positivity) bound
 have lower:r - 4 * √r ≤ log J.card:=by
   have:=Real.log_le_log (by positivity) bound
   rwa [Real.log_mul (by positivity) (by positivity),Real.log_exp,neg_mul] at this
 have:Nonempty (J:Type) :=
   (Finset.card_pos.mp (by exact_mod_cast hpos)).to_subtype
 refine le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
   (mul_le_mul_of_nonneg_left lower (p.width_nonneg _ (by simp))))) ?_
 have img:Finset.univ.image ![a,b,c] = {a,b,c}:=by simp [Fin.univ_succ]
 have:NeZero (3*Fintype.card I):=⟨by positivity⟩
 have sw:=switch p hf hg hh he hU hJ free
 dsimp only at sw
 rw [p.val_shared,p.val_wire,p.val_wire,img,width_pair,width_pair,
     ← WithBot.coe_add, ← add_mul] at sw
 simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin,
   Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num:(3:ℝ) ≠ 0)
     (by positivity:(Fintype.card I:ℝ) ≠ 0)] using sw
private lemma sublinear {x A B:ℝ} (h : ∀ n:ℕ,n*x ≤ A+B * √(n:ℝ)) :
   x ≤ 0:=by
 have ha:Tendsto (fun n:ℕ=>A/n+B / √(n:ℝ)) atTop (𝓝 0):=by
   simpa using ((tendsto_const_nhds (x:=A)).div_atTop tendsto_natCast_atTop_atTop).add
     ((tendsto_const_nhds (x:=B)).div_atTop
       (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
 refine ge_of_tendsto ha ?_
 filter_upwards [eventually_gt_atTop 0] with n hn
 rw [show B / √(n:ℝ) = B * √n/n by
   rw [div_eq_div_iff (by positivity) (by positivity),
     mul_assoc, ← sq,Real.sq_sqrt (by positivity)],
   ← add_div,le_div_iff₀' (by positivity)]
 exact h n
lemma copy_filter_bound
   {T U:X → K} {f g h:X → I}
   (hf:L.At a f) (hg:L.At b g) (hh:L.At c h)
   (he : ∀ x,T x ≠ 0 → f x = g x)
   (hU : ∀ x,U x = if f x = h x then T x else 0) :
   p.val L U ≤ p.val L T +
     (↑((dist a c+dist b c - dist a b)/2*log (Fintype.card I)) : WithBot ℝ):=by
 by_cases hu:U = 0
 · simp [hu]
 have ht:T ≠ 0:=by
   rintro rfl
   exact hu (funext fun x=>by simp [hU])
 let w:=Flat.width {a,b,c}
 let r:=log (Fintype.card I)
 let d:=dist a c+dist b c
 rw [p.val_eq_real _ ht,p.val_eq_real _ hu, ← WithBot.coe_add,
     WithBot.coe_le_coe,
     show (dist a c+dist b c - dist a b)/2 = d - w by
       dsimp only [d,w]
       rw [width_triangle,perim3,dist_comm c a]; ring,
     ← sub_nonpos]
 refine sublinear (A:=d*log 3) (B:=w*4 * √r) fun n => ?_
 have at_n {a:Plane} {f:X → I} (hf:L.At a f) :
     (L.pow n).At a (fun x=>f ∘ x) :=
   fun _ _ h=>funext fun i=>hf _ _ (h i)
 have he_n (x) (hx:tpow T n x ≠ 0) : f ∘ x = g ∘ x:=by
   simp [tpow,Finset.prod_eq_zero_iff] at hx
   exact funext fun i=>he _ (hx i)
 have hU_n (x) : tpow U n x = if f ∘ x = h ∘ x then tpow T n x else 0:=by
   split
   · rename_i eq
     rw [tpow_apply,tpow_apply]
     exact Finset.prod_congr rfl fun i _ =>
       (hU _).trans (if_pos (congrFun eq i))
   · rename_i ne
     obtain ⟨i,hi⟩:=Function.ne_iff.mp ne
     rw [tpow_apply]
     exact Finset.prod_eq_zero (Finset.mem_univ i) ((hU _).trans (if_neg hi))
 have sw:=switch_estimate p (at_n hf) (at_n hg) (at_n hh) he_n hU_n
 dsimp only at sw
 rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,
     Real.sqrt_mul (Nat.cast_nonneg _),
     p.val_tpow,p.val_tpow,p.val_eq_real _ ht,p.val_eq_real _ hu,
     ← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, ← WithBot.coe_add,
     WithBot.coe_le_coe,nsmul_eq_mul,nsmul_eq_mul] at sw
 linarith only [sw]
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.ERH OAI.Transcendence.Tensor
open scoped Classical
private lemma detector {K X I:Type} [Zero K] [Nonempty I] {L:Layout Plane X}
   {t:I → X → K} {s:Finset Plane} (block:IsBlock s L t) {a:Plane} (ha:a ∈ s) :
   ∃ f,L.At a f ∧ ∀ i x,t i x ≠ 0 → f x = i:=by
 let ok (x:X) (i:I) := ∃ y,L.rel a x y ∧ t i y ≠ 0
 refine ⟨fun x=>Classical.epsilon (ok x), ?_, ?_⟩
 · intro x y h
   refine congrArg _ (funext fun i=>propext (exists_congr fun z=>and_congr_left
     (fun _=>⟨fun hx=>L.trans (L.symm h) hx,fun hy=>L.trans h hy⟩)))
 · intro i x h
   obtain ⟨y,hxy,hy⟩:=Classical.epsilon_spec
     (show ∃ i,ok x i from ⟨i,x,L.refl ..,h⟩)
   exact block a ha _ _ _ _ (L.symm hxy) hy h
lemma bonus_insert {s:Finset Plane} {a b c:Plane} (ha:a ∈ s) (hb:b ∈ s)
   (cap:Flat.width (insert c s) = Flat.width s+(dist a c+dist b c - dist a b)/2) :
   Bonus (insert c s) s:=by
 intro K _ v p I X _ _ _ L t z supp block cost
 let M:=L.prod (Layout.atom c I)
 let T:X × I → K:=(∑ i,t i) ∘ Prod.fst
 let u:=fun i=>tmul (t i) (fun j:I=>if j = i then (1:K) else 0)
 obtain ⟨f,hf,hf'⟩:=detector block ha
 obtain ⟨g,hg,hg'⟩:=detector block hb
 have upper:p.val M (∑ i,u i) ≤ p.val L (∑ i,t i) +
     (↑((dist a c+dist b c - dist a b)/2*Real.log (Fintype.card I)) : WithBot ℝ):=by
   have hd:p.val M T ≤ p.val L (∑ i,t i) :=
     p.val_pull_le _ (fun _ _ _ r=>r.1)
   refine le_trans ?_ (add_le_add hd le_rfl)
   refine copy_filter_bound (f:=f ∘ Prod.fst) (g:=g ∘ Prod.fst) (h:=Prod.snd) p
     (fun _ _ r=>hf _ _ r.1) (fun _ _ r=>hg _ _ r.1) (fun _ _ r=>r.2 rfl) ?_ ?_
   · rintro ⟨x,j⟩ h
     obtain ⟨i,hi⟩ : ∃ i,t i x ≠ 0:=by
       by_contra! hh
       exact h (by simp [T,hh])
     exact (hf' i x hi).trans (hg' i x hi).symm
   · rintro ⟨x,j⟩
     simp only [Finset.sum_apply,u,T,tmul_apply,Function.comp_apply,mul_ite,
       mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
     split
     · rename_i he
       subst j
       refine (Finset.sum_eq_single (f x)
         (fun i _ hi=>Classical.byContradiction fun h=>hi (hf' i x h).symm)
         (by simp)).symm
     · rename_i he
       exact Classical.byContradiction fun h=>he (hf' j x h)
 have suppM:M.supp ⊆ (insert c s:Finset Plane) :=
   (L.supp_prod _).trans (Set.union_subset supp
     ((Layout.supp_atom ..).trans
       (Set.singleton_subset_iff.mpr (Finset.mem_insert_self ..))))
 have direct:IsBlock (insert c s) M u:=by
   intro z hz i j x y r hx hy
   simp [u] at hx hy
   rcases Finset.mem_insert.mp hz with rfl|hz
   · exact hx.1.symm.trans ((r.2 rfl).trans hy.1)
   · exact block _ hz _ _ _ _ r.1 hx.2 hy.2
 have lower :
     (z:WithBot ℝ) + ↑(Flat.width (insert c s)*Real.log (Fintype.card I)) ≤
       p.val M (∑ i,u i):=by
   rw [p.direct (Finset.insert_nonempty ..) suppM direct, ← soft_const]
   apply soft_mono (p.width_nonneg _ (Finset.insert_nonempty ..))
   intro i
   simpa only [M,u,p.val_tmul,p.val_delta,add_zero] using cost i
 rw [cap,add_mul,WithBot.coe_add, ← add_assoc, ← WithBot.coe_add] at lower
 exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (lower.trans upper)
lemma Scene.bonus (s:Scene) : Bonus s.sites {s.A,s.M,s.T}:=by
 have e:s.sites = insert s.L {s.A,s.M,s.T}:=Finset.insert_comm ..
 rw [e]
 refine @bonus_insert {s.A,s.M,s.T} s.A s.M s.L (by simp) (by simp) ?_
 rw [← e]
 exact s.width_increment
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open Real (log)
lemma log_nat_card_prod (X:Type*) (Y:Type*) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
   log (Nat.card (X × Y)) = log (Nat.card X)+log (Nat.card Y):=by
 rw [Nat.card_prod,Nat.cast_mul]
 exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
lemma log_nat_card_fun (X:Type*) (Y:Type*) [Finite X] :
   log (Nat.card (X → Y)) = Nat.card X*log (Nat.card Y):=by
 rw [Nat.card_fun,Nat.cast_pow,Real.log_pow]
lemma log_card_prod (X:Type*) (Y:Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
   log (Fintype.card (X × Y)) = log (Fintype.card X)+log (Fintype.card Y):=by
 simpa only [Nat.card_eq_fintype_card] using log_nat_card_prod X Y
lemma log_card_fun (X:Type*) (Y:Type*) [DecidableEq X] [Fintype X] [Fintype Y] :
   log (Fintype.card (X → Y)) = Fintype.card X*log (Fintype.card Y):=by
 simpa only [Nat.card_eq_fintype_card] using log_nat_card_fun X Y
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH
open Real (log)
private lemma aspect {σ:Scale} {K:Type} [Field K] [NumberField K] {d:Data K σ}
   {p:ℕ} [Fact p.Prime] (r:d.Residue p) :
   log (Nat.card (Fin σ.n → r.V)) ≤
     σ.n*σ.S^5+log (Nat.card (Fin σ.n → r.B)):=by
 rw [log_nat_card_fun,log_nat_card_fun,Nat.card_fin, ← mul_add,
   Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
 exact mul_le_mul_of_nonneg_left r.aspect (by positivity)
def PriceJump:Prop :=
 ∀ {K:Type} [Field K] [NumberField K] {σ:Scale}
   (d:Data K σ) (H:ColdPrice K) (_menu:HeightPrice.Menu H) (_recover:Recovery H)
   (i:Fin σ.N) (_ipos:1 ≤ i.val) (_wins:d.Wins i)
   (_tall:d.Tall (threshold σ)) (_dec:d.Decodable),
   H.real d.layout (algebraMap _ K ∘ d.U i.val)+1/σ.mstar <
     H.real d.layout (algebraMap _ K ∘ d.U (i.val+1))
lemma price_jump_of (stack:BoundSpec) (marked:MarkedBound)
   (test:TestSpec) (activate:Activation) :
   PriceJump:=by
 intro K _ _ σ d H menu recover i ipos wins tall decodes
 by_contra! low
 have fee:=marked d H i tall menu wins low
 obtain ⟨hU,hC⟩:=stack d H decodes
 specialize hU i.val ipos
 specialize hC i
 obtain ⟨p,hp,r,R,b,back,focalSize,tailSize⟩ :=
   d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
     (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
     (focus σ.mstar (d.U i.val) (d.C i))
 have testOK:=test d r R back.mid (le_max_left ..) tailSize i
 refine (Final.mismatch σ hU.upper (aspect r)).not_ge ?_
 refine activate σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
   ⟨d.baseLayout,rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
   back (le_max_right ..) focalSize testOK
 · rw [H.val_eq_real _ hC.ne]
   exact WithBot.coe_le_coe.mpr hC.lower
 · have:=H.width_nonneg _ σ.scene.sites_nonempty
   have:=σ.zeta_pos
   unfold markingCost
   positivity
end OAI.ABC.Cost
namespace OAI.ERH.Price.Height
open OAI.Transcendence Tensor
variable {K:Type} [Field K] [NumberField K]
def ArchOnly (H:ColdPrice K) : Prop :=
 ∀ {X:Type} [Finite X] (L:Layout Plane X) {T:X → K},
   T ≠ 0 → (∀ x,IsIntegral ℤ (T x)) →
     ¬ ∀ n:ℕ, ∃ E Z,tpow T n = E+Z ∧
       (∀ w,archEu w E ≤ Real.exp (-n)) ∧
       H.val (L.pow n) Z ≤ ↑((n:ℝ)*(H.real L T - 1))
end OAI.ERH.Price.Height
namespace OAI.ERH.Price
open OAI.Transcendence Tensor
open NumberField
variable {K X Y I:Type} [Field K]
section
variable (v:InfinitePlace K)
lemma archEu_nonneg (T:X → K) : 0 ≤ archEu v T:=Real.sqrt_nonneg _
@[simp] lemma archEu_zero:archEu v (0:X → K) = 0:=by simp [archEu]
@[simp] lemma archEu_neg (T:X → K) : archEu v (-T) = archEu v T:=by
 simp [archEu,InfinitePlace.coe_apply]
lemma archEu_unit [Unique X] : archEu v (1:X → K) = 1:=by
 simp [archEu,finsum_eq_sum_of_fintype]
lemma archEu_mk [Fintype X] (σ:K →+* ℂ) (T:X → K) :
   archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
 rw [archEu,finsum_eq_sum_of_fintype,EuclideanSpace.norm_eq]
 rfl
lemma archEu_pos [Finite X] {T:X → K} (h:T ≠ 0) : 0 < archEu v T:=by
 let:=Fintype.ofFinite X
 obtain ⟨x,hx⟩:=Function.ne_iff.mp h
 rw [archEu,finsum_eq_sum_of_fintype,Real.sqrt_pos]
 exact Finset.sum_pos' (fun _ _=>sq_nonneg _)
   ⟨x,Finset.mem_univ _,pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩
lemma archEu_sum_le [Finite X] (s:Finset I) (T:I → X → K) :
   archEu v (∑ i ∈ s,T i) ≤ ∑ i ∈ s,archEu v (T i):=by
 let:=Fintype.ofFinite X
 have eq:v.embedding ∘ (∑ i ∈ s,T i) = ∑ i ∈ s,(v.embedding ∘ T i):=by
   ext; simp [Finset.sum_apply]
 rw [← v.mk_embedding]
 simp_rw [archEu_mk,eq,WithLp.toLp_sum]
 exact norm_sum_le _ _
lemma archEu_smul [Finite X] (c:K) (T:X → K) :
   archEu v (c • T) = v c*archEu v T:=by
 let:=Fintype.ofFinite X
 simp only [archEu,finsum_eq_sum_of_fintype,Pi.smul_apply,smul_eq_mul,map_mul,mul_pow]
 rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq]
 exact v.val.nonneg _
lemma archEu_tmul [Finite X] [Finite Y] (T:X → K) (U:Y → K) :
   archEu v (tmul T U) = archEu v T*archEu v U:=by
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite Y
 simp only [archEu,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,
   tmul,map_mul,mul_pow]
 simp_rw [← Finset.mul_sum]
 rw [← Finset.sum_mul,Real.sqrt_mul (by positivity)]
lemma archEu_tpi [Fintype I] {A:I → Type} [∀ i,Finite (A i)] (T : ∀ i,A i → K) :
   archEu v (tpi T) = ∏ i,archEu v (T i):=by
 classical
 let:=fun i=>Fintype.ofFinite (A i)
 simp only [archEu,finsum_eq_sum_of_fintype,tpi,map_prod]
 rw [← Real.sqrt_prod _ (fun _ _=>by positivity),Fintype.prod_sum]
 simp only [Finset.prod_pow]
lemma archEu_tpow [Finite X] (T:X → K) (n:ℕ) :
   archEu v (tpow T n) = archEu v T^n:=by simp [tpow,archEu_tpi]
end
variable [NumberField K]
lemma arch_unit [Unique X] : arch (1:X → K) = 0:=by simp [arch,archEu_unit]
lemma arch_tmul [Finite X] [Finite Y] {T:X → K} {U:Y → K} (hT:T ≠ 0) (hU:U ≠ 0) :
   arch (tmul T U) = arch T+arch U:=by
 unfold arch
 rw [← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun v _ => ?_
 rw [archEu_tmul,Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne',mul_add]
end OAI.ERH.Price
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
def step:ℝ:=(v.resPrime.val:ℝ)^(v.e:ℝ)⁻¹
lemma one_lt_step:1 < v.step :=
 Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
   (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos:0 < v.step:=zero_lt_one.trans v.one_lt_step
lemma step_pow_e:v.step^v.e = v.resPrime.val :=
 Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg:v.step^v.deg = v.asIdeal.absNorm:=by
 rw [deg,pow_mul,step_pow_e,absNorm_eq,Nat.cast_pow]
lemma one_lt_step_nn:(1:ℝ≥0) < ⟨v.step,v.step_pos.le⟩:=v.one_lt_step
def valToReal:ℤᵐ⁰ → ℝ :=
 fun z=>(WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z:ℝ≥0)
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z:=NNReal.coe_nonneg _
lemma valToReal_strictMono:StrictMono v.valToReal :=
 fun _ _ h=>WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b:ℝ≥0} (hb:b ≠ 0) (n:ℤ) :
   (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b:ℝ)^n:=by
 rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp),NNReal.coe_zpow]
 simp [WithZero.exp]
@[simp] lemma valToReal_zero:v.valToReal 0 = 0:=rfl
@[simp] lemma valToReal_exp (n:ℤ) : v.valToReal (exp n) = v.step^n :=
 toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x:K) : v.abv x = v.valToReal (v.valuation K x):=by
 apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
 rw [abv_pow_deg,mathlib,FinitePlace.equivHeightOneSpectrum_symm_apply,
   FinitePlace.norm_embedding']
 generalize v.valuation K x = z
 by_cases hz:z = 0
 · simp [hz,zero_pow v.deg_pos.ne']
 rw [← exp_log hz,toNNReal_exp,valToReal_exp, ← zpow_natCast, ← zpow_mul,mul_comm,
   zpow_mul,zpow_natCast,step_pow_deg,NNReal.coe_natCast]
lemma abv_le_step_zpow_iff (x:K) (n:ℤ) :
   v.abv x ≤ v.step^n ↔ v.valuation K x ≤ exp n:=by
 rw [abv_eq_val, ← valToReal_exp,v.valToReal_strictMono.le_iff_le]
lemma abv_le_iff (x y:K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y:=by
 rw [abv_eq_val,abv_eq_val,v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x:K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1:=by
 simpa using v.abv_le_iff x 1
lemma abv_le_one (x:𝓞 K) : v.abv (x:K) ≤ 1 :=
 (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x:𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal:=by
 rw [← abv_lt_one_iff,not_lt,(v.abv_le_one x).ge_iff_eq]
lemma mem_pow_iff (x:𝓞 K) (n:ℕ) :
   x ∈ v.asIdeal^n ↔ v.abv (x:K) ≤ v.step^(-(n:ℤ)):=by
 rw [abv_le_step_zpow_iff,RingOfIntegers.coe_eq_algebraMap,
   HeightOneSpectrum.valuation_of_algebraMap,v.intValuation_le_pow_iff_mem]
lemma isIntegral_iff (x:K) :
   IsIntegral ℤ x ↔ ∀ v:FinPlace K,v.abv x ≤ 1:=by
 refine ⟨fun h v=>v.abv_le_one ⟨x,h⟩, ?_⟩
 intro h
 have hval : ∀ v:FinPlace K,v.valuation K x ≤ 1:=fun v=>(v.abv_le_one_iff x).mp (h v)
 obtain ⟨y,rfl⟩:=HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
 exact y.property
lemma valuation_resPrime :
   v.valuation K v.resPrime.val = exp (-(v.e:ℤ)):=by
 have hp:=v.resPrime.property.ne_zero
 have he:v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val:𝓞 K)}):=by
   rw [e,Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
     under_int,Ideal.map_span,Set.image_singleton,map_natCast]
   apply Ideal.map_ne_bot_of_ne_bot
   rw [under_int]
   simpa
 rw [← map_natCast (algebraMap (𝓞 K) K),HeightOneSpectrum.valuation_of_algebraMap,
   v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp),he]
lemma abv_resPrime :
   v.abv v.resPrime.val = (v.resPrime.val:ℝ)⁻¹:=by
 rw [abv_eq_val,valuation_resPrime,valToReal_exp,zpow_neg,zpow_natCast,step_pow_e]
end FinPlace
lemma abv_le_one_of_isIntegral {R:Type*} [CommRing R] [Nontrivial R]
   {w:AbsoluteValue R ℝ} (hw:IsNonarchimedean w)
   {x:R} (hx:IsIntegral ℤ x) : w x ≤ 1:=by
 let u:Valuation R ℝ≥0 :=
   { toFun:=fun x=>⟨w x,w.nonneg x⟩
     map_zero':=Subtype.ext (map_zero w)
     map_one':=Subtype.ext (map_one w)
     map_mul':=fun x y=>Subtype.ext (map_mul w x y)
     map_add_le_max':=fun x y=>by
       rcases le_max_iff.mp (hw x y) with h | h
       · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
       · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
 exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace Place
variable (v:Place K)
lemma finite_isInf : {v:Place K | v.IsInf}.Finite:=by
 apply (Set.finite_range (inf (K:=K))).subset
 intro v h
 cases v
 · exact ⟨_,rfl⟩
 · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_iff_fin {P:Place K → Prop} :
   (∀ᶠ v in cofinite,P v) ↔ ∀ᶠ w in cofinite,P (fin w):=by
 rw [eventually_cofinite,eventually_cofinite]
 refine ⟨fun h=>h.preimage (f:=fin) (fun _ _ _ _=>fin.inj),fun h => ?_⟩
 apply (finite_isInf.union (h.image fin)).subset
 intro v hv
 cases v
 · exact Or.inl (isInf_inf _)
 · exact Or.inr ⟨_,hv,rfl⟩
lemma eventually_one {x:K} (hx:x ≠ 0) :
   ∀ᶠ v:Place K in cofinite,v.abv x = 1:=by
 rw [eventually_iff_fin]
 have h : ∀ᶠ w:FinPlace K in cofinite,w.mathlib x = 1:=by
   rw [eventually_cofinite]
   exact ((FinitePlace.hasFiniteMulSupport hx : {w:FinitePlace K | w x ≠ 1}.Finite).preimage
     FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
 filter_upwards [h] with w hw
 apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
 rwa [abv_fin,w.abv_pow_deg,one_pow]
lemma hasFiniteMulSupport {x:K} (hx:x ≠ 0) :
   Function.HasFiniteMulSupport (fun v:Place K=>v.abv x) :=
 eventually_cofinite.mp (eventually_one hx)
lemma eventually_le_one (x:K) :
   ∀ᶠ v:Place K in cofinite,v.abv x ≤ 1:=by
 by_cases hx:x = 0
 · simp [hx]
 exact (eventually_one hx).mono fun _ h=>h.le
lemma eventually_log (x:K) :
   ∀ᶠ v:Place K in cofinite,Real.log (v.abv x) = 0:=by
 by_cases hx:x = 0
 · simp [hx]
 filter_upwards [eventually_one hx] with v hv
 rw [hv,Real.log_one]
lemma hasFiniteSupport_log (x:K) :
   Function.HasFiniteSupport (fun v:Place K=>Real.log (v.abv x)) :=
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
lemma inf_injective:Function.Injective (inf (K:=K)):=fun _ _=>inf.inj
lemma fin_injective:Function.Injective (fin (K:=K)):=fun _ _=>fin.inj
end Place
end
section
variable {K L:Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
lemma finprod_split {M:Type*} [CommMonoid M] {f:Place K → M}
   (hf:Function.HasFiniteMulSupport f) :
   ∏ᶠ v,f v = (∏ w:InfinitePlace K,f (inf w)) * ∏ᶠ w:FinPlace K,f (fin w):=by
 have he:Set.range (inf (K:=K)) ∪ Set.range fin = Set.univ:=by
   apply Set.eq_univ_of_forall
   rintro (_ | _)
   · exact Or.inl ⟨_,rfl⟩
   · exact Or.inr ⟨_,rfl⟩
 have hd:Disjoint (Set.range (inf (K:=K))) (Set.range fin):=by
   rw [Set.disjoint_left]
   rintro _ ⟨w,rfl⟩ ⟨u,h⟩
   cases h
 rw [← finprod_mem_univ f, ← he,finprod_mem_union' hd (hf.inter_of_right _)
   (hf.inter_of_right _),finprod_mem_range inf_injective,finprod_mem_range fin_injective,
   finprod_eq_prod_of_fintype]
lemma finsum_split {M:Type*} [AddCommMonoid M] {f:Place K → M}
   (hf:Function.HasFiniteSupport f) :
   ∑ᶠ v,f v = (∑ w:InfinitePlace K,f (inf w)) + ∑ᶠ w:FinPlace K,f (fin w):=by
 have he:Set.range (inf (K:=K)) ∪ Set.range fin = Set.univ:=by
   apply Set.eq_univ_of_forall
   rintro (_ | _)
   · exact Or.inl ⟨_,rfl⟩
   · exact Or.inr ⟨_,rfl⟩
 have hd:Disjoint (Set.range (inf (K:=K))) (Set.range fin):=by
   rw [Set.disjoint_left]
   rintro _ ⟨w,rfl⟩ ⟨u,h⟩
   cases h
 rw [← finsum_mem_univ f, ← he,finsum_mem_union' hd (hf.inter_of_right _)
   (hf.inter_of_right _),finsum_mem_range inf_injective,finsum_mem_range fin_injective,
   finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x:K} (hx:x ≠ 0) :
   ∏ᶠ v:Place K,v.abv x^v.deg = 1:=by
 have h:Function.HasFiniteMulSupport (fun v:Place K=>v.abv x^v.deg):=by
   refine (hasFiniteMulSupport hx).subset ?_
   exact fun v hv (e:v.abv x = 1)=>hv (by change v.abv x^_ = _; rw [e,one_pow])
 have hf:(∏ᶠ v:FinPlace K,v.mathlib x) = ∏ᶠ v:FinitePlace K,v x :=
   finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f:=fun v=>v x)
 rw [finprod_split h]
 simp_rw [abv_fin,deg_fin,FinPlace.abv_pow_deg]
 rw [hf]
 exact prod_abs_eq_one hx
lemma product_formula (x:K) :
   ∑ᶠ v:Place K,v.weight*Real.log (v.abv x) = 0:=by
 by_cases hx:x = 0
 · simp [hx]
 have h:=congrArg Real.log (finprod_abv_pow_deg hx)
 rw [Real.log_one,Real.log_finprod (fun v=>pow_pos (v.abv.pos hx) _)] at h
 calc
   _ = (∑ᶠ v:Place K,Real.log (v.abv x^v.deg)) *
       (Module.finrank ℚ K:ℝ)⁻¹:=by
         rw [finsum_mul]
         refine finsum_congr fun v => ?_
         rw [weight,Real.log_pow]
         ring
   _ = 0:=by rw [h,zero_mul]
end Place
open Function
section
variable {α β M:Type*} [DecidableEq β] [AddCommMonoid M]
variable (p:α → β) {f:α → M}
lemma hasSum_finsum [TopologicalSpace M] (hf:HasFiniteSupport f) :
   HasSum f (∑ᶠ a,f a):=by
 rw [finsum_eq_sum f hf]
 apply hasSum_sum_of_ne_finset_zero
 intro b h
 exact notMem_support.mp (fun hb=>h ((Set.Finite.mem_toFinset hf).mpr hb))
end
namespace Place
lemma infinite_weight_sum (K:Type*) [Field K] [NumberField K] :
   (∑ w:InfinitePlace K,(inf w).weight) = 1:=by
 have hn:(Module.finrank ℚ K:ℝ) ≠ 0:=by exact_mod_cast Module.finrank_pos.ne'
 simp only [weight,deg_inf, ← Finset.sum_div, ← Nat.cast_sum,InfinitePlace.sum_mult_eq,div_self hn]
lemma weight_none (K:Type*) [Field K] [NumberField K] :
   (∑ᶠ v:Place K,if v.base = none then v.weight else 0) = 1:=by
 have hf:Function.HasFiniteSupport (fun w:Place K=>if w.base = none then w.weight else 0):=by
   apply (Set.finite_range (inf (K:=K))).subset
   rintro (w|v) h
   · exact ⟨w,rfl⟩
   · exact (h (if_neg (not_isInf_fin v))).elim
 rw [finsum_split hf]
 simpa using infinite_weight_sum K
lemma weight_le_one (v:Place K) : v.weight ≤ 1:=by
 cases v with
 | inf w =>
   rw [← infinite_weight_sum K]
   exact Finset.single_le_sum (f:=fun v=>(inf v).weight)
     (fun i _=>(inf i).weight_pos.le) (Finset.mem_univ w)
 | fin w =>
   let p:=w.resPrime.val
   have hp:0 < Real.log (p:ℝ):=Real.log_pos (by exact_mod_cast w.resPrime.property.one_lt)
   let f (v:Place K) : ℝ:=if v.base = none then v.weight else 0
   have hf:Function.HasFiniteSupport f:=by
     apply (Set.finite_range (inf (K:=K))).subset
     rintro (z|u) h
     · exact ⟨z,rfl⟩
     · exact (h (if_neg (not_isInf_fin u))).elim
   let g (v:Place K):=f v*Real.log p - v.weight*Real.log (v.abv p)
   have hg:Function.HasFiniteSupport g :=
     (hf.mul_left (fun _=>Real.log p)).sub ((hasFiniteSupport_log (p:K)).mul_right weight)
   have hn (v:Place K) : 0 ≤ g v:=by
     cases v with
     | inf z =>
       change 0 ≤ (inf z).weight*Real.log p - (inf z).weight*Real.log (z p)
       rw [z.map_natCast,sub_self]
     | fin u =>
       simp only [g,f,base_fin,Option.some_ne_none, ↓reduceIte,zero_mul,zero_sub,
         neg_nonneg,abv_fin]
       exact mul_nonpos_of_nonneg_of_nonpos (fin u).weight_pos.le
         (Real.log_nonpos (u.abv.nonneg _) ((FinPlace.isIntegral_iff _).mp (isIntegral_natCast _) u))
   have hs : ∑ᶠ v,g v = Real.log p:=by
     unfold g
     have hu:Function.HasFiniteSupport (fun v=>f v*Real.log p) :=
       hf.mul_left (fun _=>Real.log p)
     have hv:Function.HasFiniteSupport (fun v:Place K=>v.weight*Real.log (v.abv p)) :=
       (hasFiniteSupport_log (p:K)).mul_right weight
     rw [finsum_sub_distrib hu hv,
       ← finsum_mul,product_formula,show ∑ᶠ v,f v = 1 from weight_none K,one_mul,sub_zero]
   have h:=(single_le_finsum (.fin w) hg hn).trans_eq hs
   have he:g (.fin w) = (fin w).weight*Real.log p:=by
     simp [g,f,p,w.abv_resPrime,Real.log_inv]
   rw [he] at h
   exact (mul_le_mul_iff_left₀ hp).mp (h.trans_eq (one_mul _).symm)
lemma inv_finrank_le_weight (v:Place K) : (Module.finrank ℚ K:ℝ)⁻¹ ≤ v.weight:=by
 rw [weight, ← one_div]
 exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v:Place K) : v.deg ≤ Module.finrank ℚ K:=by
 have hd:0 < (Module.finrank ℚ K:ℝ):=by exact_mod_cast Module.finrank_pos
 exact_mod_cast (div_le_one hd).mp v.weight_le_one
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
lemma arch_eq {v:Place K} (h:IsArch v) (c:ℝ) : arch v c = c:=if_pos h
lemma arch_eq_zero {v:Place K} (h : ¬IsArch v) (c:ℝ) : arch v c = 0:=if_neg h
@[simp] lemma arch_zero (v:Place K) : arch v 0 = 0:=by simp [arch]
lemma arch_add (v:Place K) (a b:ℝ) : arch v (a+b) = arch v a+arch v b:=by
 by_cases h:IsArch v <;> simp [arch,h]
lemma arch_neg (v:Place K) (a:ℝ) : arch v (-a) = - arch v a:=by
 by_cases h:IsArch v <;> simp [arch,h]
lemma arch_sub (v:Place K) (a b:ℝ) : arch v (a - b) = arch v a - arch v b:=by
 rw [sub_eq_add_neg,arch_add,arch_neg, ← sub_eq_add_neg]
lemma arch_const_mul (v:Place K) (a b:ℝ) : arch v (a*b) = a*arch v b:=by
 by_cases h:IsArch v <;> simp [arch,h]
lemma arch_mono (v:Place K) {a b:ℝ} (h:a ≤ b) : arch v a ≤ arch v b:=by
 unfold arch
 split <;> [exact h; exact le_rfl]
lemma arch_nonneg (v:Place K) {a:ℝ} (h:0 ≤ a) : 0 ≤ arch v a :=
 (arch_zero _).symm.trans_le (arch_mono v h)
end
section
variable {K:Type*} [Field K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
open Filter
lemma light_iff_eventually {f:Place K → ℝ} :
   Light f ↔ ∀ᶠ v in cofinite,f v = 0:=Iff.rfl
lemma Light.hasFiniteSupport {f:Place K → ℝ} (hf:Light f) :
   Function.HasFiniteSupport f:=hf
end
end
section
variable {K:Type*} [Field K] [NumberField K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
open Filter
lemma Light.hasSum {f:Place K → ℝ} (hf:Light f) :
   HasSum (fun v=>v.weight*f v) (mean f) :=
 hasSum_finsum (hf.hasFiniteSupport.mul_right _)
lemma light_arch (c:ℝ) : Light fun v:Place K=>arch v c:=Place.finite_isInf.subset fun _ hv =>
 of_not_not fun h=>hv (arch_eq_zero h c)
lemma light_log (x:K) : Light fun v:Place K=>log (abv v x):=Place.hasFiniteSupport_log x
end
end
section
variable {K:Type*} [Field K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
open Filter
lemma Light.mono {f g:Place K → ℝ} (hg:Light g)
 (h : ∀ v, |f v| ≤ |g v|) : Light f:=light_iff_eventually.mpr
 ((light_iff_eventually.mp hg).mono fun v hv =>
   abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv,abs_zero])))
lemma Light.add {f g:Place K → ℝ} (hf:Light f) (hg:Light g) :
 Light fun v=>f v+g v:=hf.hasFiniteSupport.add hg.hasFiniteSupport
lemma Light.const_mul (c:ℝ) {f:Place K → ℝ} (hf:Light f) :
 Light fun v=>c*f v:=hf.hasFiniteSupport.mul_right (fun _=>c)
end
end
section
variable {K:Type*} [Field K] [NumberField K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
open Filter
lemma mean_arch (c:ℝ) : mean (fun v:Place K=>arch v c) = c:=by
 rw [mean_place]
 refine Eq.trans ?_ ((congrArg (· * c) (Place.weight_none K)).trans (one_mul _))
 rw [finsum_mul]
 apply finsum_congr
 intro v
 by_cases h:v.base = none
 · rw [if_pos h,arch_eq h]
 · rw [if_neg h,arch_eq_zero h,mul_zero,zero_mul]
lemma product_formula (x:K) : mean (fun v:Place K=>log (abv v x)) = 0:=Place.product_formula x
lemma mean_mono {f g:Place K → ℝ} (hf:Light f) (hg:Light g)
 (h : ∀ v,f v ≤ g v) : mean f ≤ mean g:=hasSum_le
 (fun v=>mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
lemma mean_add {f g:Place K → ℝ} (hf:Light f) (hg:Light g) :
 mean (fun v=>f v+g v) = mean f+mean g:=by
 simp only [mean_place,mul_add]
 exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
lemma mean_mul (c:ℝ) {f:Place K → ℝ} (_hf:Light f) :
 mean (fun v=>c*f v) = c*mean f:=by
 rw [mean_place,mean_place,mul_finsum]
 exact finsum_congr fun _=>mul_left_comm ..
end
section
variable {f g:Place K → ℝ}
lemma light_zero:Light (fun _:Place K=>0):=by
 simpa using (light_arch (K:=K) 0)
end
end
section
variable {K:Type*} [Field K]
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι:Type*}
section
variable {f g:Place K → ℝ}
lemma Light.abs (hf:Light f) : Light fun v => |f v| :=
 hf.mono (fun _=>(abs_abs _).le)
lemma Light.neg (hf:Light f) : Light fun v => - f v :=
 hf.mono (fun _=>(abs_neg _).le)
lemma Light.sub (hf:Light f) (hg:Light g) : Light fun v=>f v - g v:=by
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
lemma mean_zero:mean (fun _:Place K=>0) = 0:=by simpa using (mean_arch (K:=K) 0)
lemma mean_neg (hf:Light f) : mean (fun v => -f v) = -mean f:=by
 simpa using mean_mul (-1) hf
lemma mean_sub (hf:Light f) (hg:Light g) :
   mean (fun v=>f v - g v) = mean f - mean g:=by
 simp only [sub_eq_add_neg]
 rw [mean_add hf hg.neg,mean_neg hg]
end
structure HasMean (f:Place K → ℝ) (m:ℝ) : Prop where
 light:Light f
 eq:mean f = m
lemma Light.hasMean {f:Place K → ℝ} (hf:Light f) : HasMean f (mean f):=⟨hf,rfl⟩
section
variable {f g:Place K → ℝ} {a b:ℝ}
lemma HasMean.le (hf:HasMean f a) (hg:HasMean g b)
   (h : ∀ v,f v ≤ g v) : a ≤ b:=by
 rw [← hf.eq, ← hg.eq]
 exact mean_mono hf.light hg.light h
lemma hasMean_arch (c:ℝ) : HasMean (fun v:Place K=>arch v c) c :=
 ⟨light_arch c,mean_arch c⟩
lemma hasMean_log (x:K) : HasMean (fun v:Place K=>log (abv v x)) 0 :=
 ⟨light_log _,product_formula _⟩
lemma hasMean_zero:HasMean (fun _:Place K=>0) 0:=⟨light_zero,mean_zero⟩
lemma HasMean.add (hf:HasMean f a) (hg:HasMean g b) :
   HasMean (fun v=>f v+g v) (a+b) :=
 ⟨hf.light.add hg.light,by rw [mean_add hf.light hg.light,hf.eq,hg.eq]⟩
lemma HasMean.sub (hf:HasMean f a) (hg:HasMean g b) :
   HasMean (fun v=>f v - g v) (a - b) :=
 ⟨hf.light.sub hg.light,by rw [mean_sub hf.light hg.light,hf.eq,hg.eq]⟩
lemma HasMean.const_mul (c:ℝ) (hf:HasMean f a) :
   HasMean (fun v=>c*f v) (c*a) :=
 ⟨hf.light.const_mul c,by rw [mean_mul c hf.light,hf.eq]⟩
lemma hasMean_sum {s:Finset ι} {f:ι → Place K → ℝ} {m:ι → ℝ}
   (h : ∀ i ∈ s,HasMean (f i) (m i)) :
   HasMean (fun v => ∑ i ∈ s,f i v) (∑ i ∈ s,m i):=by
 induction s using Finset.induction_on with
 | empty=>simpa using (hasMean_zero (K:=K))
 | insert i s hi ih =>
   simp only [Finset.sum_insert hi]
   exact (h _ (by simp)).add (ih (fun _ hj=>h _ (by simp [hj])))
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
@[simp] lemma isArch_place (w:Place K) : IsArch w ↔ w.IsInf:=Iff.rfl
end
end OAI.Transcendence.Arith.Gauge
section
open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors
namespace OAI.Transcendence.Arith
variable {K:Type*} [Field K] [NumberField K] {ι:Type*}
namespace FinPlace
lemma exists_small_step (v:FinPlace K) {r:ℝ} (hr:0 < r) :
   ∃ n:ℕ,v.step^(-(n:ℤ)) < r:=by
 simp_rw [zpow_neg,zpow_natCast, ← inv_pow]
 exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)
lemma crt {s:Set (FinPlace K)} (hs:s.Finite)
   (a:FinPlace K → 𝓞 K) {ε:FinPlace K → ℝ} (hε : ∀ v ∈ s,0 < ε v) :
   ∃ b:𝓞 K, ∀ v ∈ s,v.abv ((b:K) - a v) < ε v:=by
 choose! n hn using (fun v hv=>exists_small_step v (hε v hv))
 obtain ⟨b,hb⟩:=exists_forall_sub_mem_ideal (s:=hs.toFinset)
   (fun v=>v.asIdeal) n (fun v _=>v.prime)
   (fun _ _ _ _ h e=>h (HeightOneSpectrum.ext e)) (fun v=>a v)
 refine ⟨b,fun v hv => ?_⟩
 exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)
lemma integral_cutoff {s:Set (FinPlace K)} (hs:s.Finite)
   {ε:FinPlace K → ℝ} (hε : ∀ v ∈ s,0 < ε v)
   {R:FinPlace K → ℝ} (hR : ∀ v,0 < R v) (hR' : ∀ᶠ v in cofinite,1 ≤ R v) :
   ∃ b:𝓞 K,(∀ v ∈ s,v.abv ((b:K) - 1) < ε v) ∧
     ∀ v ∉ s,v.abv (b:K) ≤ R v:=by
 let e v:=if v ∈ s then ε v else R v
 obtain ⟨b,hb⟩:=crt (hs.union (eventually_cofinite.mp hR'))
   (fun v=>if v ∈ s then 1 else 0) (ε:=e)
   (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
 refine ⟨b,fun v hv => ?_,fun v hv => ?_⟩
 · simpa [e,hv] using hb v (Or.inl hv)
 · by_cases h:1 ≤ R v
   · exact (v.abv_le_one b).trans h
   simpa [e,hv] using (hb v (Or.inr h)).le
end FinPlace
end OAI.Transcendence.Arith
end
section
open NumberField Function Filter
open scoped Classical
namespace OAI.Transcendence.Arith
variable {K:Type*} [Field K] [NumberField K] {ι:Type*}
namespace Place
variable (v:Place K)
def abvMax (x:ι → K) : ℝ := ⨆ i,v.abv (x i)
variable {x:ι → K}
lemma le_abvMax (hx:(Set.range x).Finite) (i:ι) : v.abv (x i) ≤ v.abvMax x :=
 le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
   rw [Set.range_comp]; exact (hx.image _).bddAbove)) i
lemma abvMax_le {r:ℝ} (hr:0 ≤ r) (h : ∀ i,v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
 Real.iSup_le h hr
lemma eventually_abvMax_le_one (hx:(Set.range x).Finite) :
   ∀ᶠ v:Place K in cofinite,v.abvMax x ≤ 1:=by
 have h : ∀ᶠ v:Place K in cofinite, ∀ z ∈ Set.range x,v.abv z ≤ 1 :=
   hx.eventually_all.mpr (fun z _=>eventually_le_one z)
 exact h.mono (fun v hv=>v.abvMax_le zero_le_one (fun i=>hv _ ⟨i,rfl⟩))
end Place
end OAI.Transcendence.Arith
end
namespace OAI.ERH.Price.Height
open Real Filter NumberField
open OAI.Transcendence.Arith Gauge
variable {K X:Type} [Field K] [NumberField K] [Finite X]
lemma abv_sum_le (v:FinPlace K) {ι:Type} {s:Finset ι} {f:ι → K} {r:ℝ}
   (h : ∀ i ∈ s,v.abv (f i) ≤ exp r) : v.abv (∑ i ∈ s,f i) ≤ exp r:=by
 rcases s.eq_empty_or_nonempty with rfl | hs
 · simpa using (exp_pos r).le
 · obtain ⟨i,hi,h'⟩:=v.isNonarchimedean.finset_image_add_of_nonempty f hs
   exact h'.trans (h i hi)
lemma rescale {U:X → ℚ} (hU:U ≠ 0)
   {r:Place ℚ → ℝ} {μ:ℝ} (hr:HasMean r μ) (hμ:μ < 0)
   (hu : ∀ (v:FinPlace ℚ) (x:X),v.abv (U x) ≤ exp (r (.fin v))) :
   ∃ c:ℚ,c ≠ 0 ∧ (∀ x,IsIntegral ℤ ((c • U) x)) ∧
     ∀ w:InfinitePlace ℚ,w c ≤ exp (-r (.inf w)):=by
 classical
 let:=Fintype.ofFinite X
 obtain ⟨d,h⟩:=IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) U
 have hd:(d.val:ℚ) ≠ 0:=Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property)
 have clear (x:X) : ∃ z:ℤ,(z:ℚ) = (d.val:ℚ)*U x:=by
   obtain ⟨z,hz⟩:=h x
   rw [zsmul_eq_mul] at hz
   exact ⟨z,hz⟩
 choose z hz using clear
 let b:=Finset.univ.gcd z
 have hb:(b:ℚ) ≠ 0:=by
   apply Int.cast_ne_zero.mpr
   intro e
   have zero : ∀ x ∈ (Finset.univ:Finset X),z x = 0:=Finset.gcd_eq_zero_iff.mp e
   apply hU
   funext x
   have hx:=hz x
   rw [zero x (Finset.mem_univ x),Int.cast_zero] at hx
   exact (mul_eq_zero.mp hx.symm).resolve_left hd
 let c:=(d.val:ℚ)/(b:ℚ)
 have hc:c ≠ 0:=div_ne_zero hd hb
 refine ⟨c,hc,?_,?_⟩
 · intro x
   obtain ⟨a,ha⟩ : b ∣ z x:=Finset.gcd_dvd (Finset.mem_univ x)
   rw [Pi.smul_apply,smul_eq_mul,show c = (d.val:ℚ)/(b:ℚ) from rfl,
     div_mul_eq_mul_div,← hz,ha,Int.cast_mul,mul_div_cancel_left₀ _ hb]
   exact isIntegral_intCast _
 obtain ⟨f,hf⟩:=Finset.gcd_eq_sum_mul Finset.univ z
 have inv:c⁻¹ = ∑ x,U x*(f x:ℚ):=by
   unfold c b
   rw [inv_div,div_eq_iff hd,hf,Int.cast_sum,Finset.sum_mul]
   refine Finset.sum_congr rfl fun x _ => ?_
   rw [Int.cast_mul,hz]
   ring
 intro w
 by_contra! bad
 apply hμ.not_ge
 refine (hasMean_log (c⁻¹)).le hr ?_
 rintro (w' | v)
 · rw [Subsingleton.elim w' w]
   change log (w.val (c⁻¹)) ≤ r (.inf w)
   rw [map_inv₀,log_inv]
   have hl : -r (.inf w) ≤ log (w.val c):=(le_log_iff_exp_le (w.val.pos hc)).mpr bad.le
   linarith
 · change log (v.abv (c⁻¹)) ≤ r (.fin v)
   apply (log_le_iff_le_exp (v.abv.pos (inv_ne_zero hc))).mpr
   rw [inv]
   refine abv_sum_le v fun x _ => ?_
   rw [map_mul]
   exact (mul_le_of_le_one_right (v.abv.nonneg _) v.isNonarchimedean.apply_intCast_le_one).trans
     (hu v x)
open scoped Classical in
private lemma cutoff {r:FinPlace K → ℝ} (hr : ∀ᶠ v in cofinite,r v = 0)
   (w:FinPlace K) (z:X → K) :
   ∃ d:K, ∀ v x,v.abv (((if v = w then 1 else 0) - d)*z x) ≤ exp (r v):=by
 let M (v:FinPlace K):=max 1 (v.place.abvMax z)
 let R v:=exp (r v)/M v
 have hM v:0 < M v:=zero_lt_one.trans_le (le_max_left ..)
 have hR v:0 < R v:=div_pos (exp_pos _) (hM v)
 have event : ∀ᶠ v in cofinite,1 ≤ R v:=by
   filter_upwards [hr,Place.eventually_iff_fin.mp
     (Place.eventually_abvMax_le_one (Set.finite_range z))] with v hv hv'
   simp [R,M,hv,hv']
 obtain ⟨d,hone,hoff⟩:=FinPlace.integral_cutoff (Set.finite_singleton w)
   (fun v _=>hR v) hR event
 refine ⟨d,fun v x => ?_⟩
 rw [map_mul]
 have hx:v.abv (z x) ≤ M v :=
   (v.place.le_abvMax (Set.finite_range z) x).trans (le_max_right ..)
 refine (mul_le_mul_of_nonneg_left hx (v.abv.nonneg _)).trans ((le_div_iff₀ (hM v)).mp ?_)
 by_cases hv:v = w
 · rw [if_pos hv, ← neg_sub,map_neg_eq_map]
   exact (hone v hv).le
 · rw [if_neg hv,zero_sub,map_neg_eq_map]
   exact hoff v hv
lemma glue {s:Finset (FinPlace K)} {r:FinPlace K → ℝ} (hr : ∀ v ∉ s,r v = 0)
   {T:X → K} (hi : ∀ x,IsIntegral ℤ (T x)) {Z:s → X → K}
   (h : ∀ (w:s) x,w.val.abv ((T - Z w) x) ≤ exp (r w)) :
   ∃ d:s → K, ∀ v x,v.abv ((T - ∑ w,d w • Z w) x) ≤ exp (r v):=by
 classical
 have he:=s.eventually_cofinite_notMem.mono hr
 choose d hd using fun w:s=>cutoff he w (Z w)
 refine ⟨d,fun v x => ?_⟩
 rw [Pi.sub_apply,Finset.sum_apply]
 simp only [Pi.smul_apply,smul_eq_mul]
 let y := ∑ w:s,(if v = w then (1:K) else 0)*Z w x
 rw [← sub_add_sub_cancel (T x) y]
 refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
 · by_cases hv:v ∈ s
   · have hy:y = Z ⟨v,hv⟩ x:=by
       unfold y
       rw [Finset.sum_eq_single (⟨v,hv⟩ : s)]
       · simp
       · intro w _ hw
         rw [if_neg (fun e=>hw (Subtype.ext e.symm)),zero_mul]
       · simp
     rw [hy]
     exact h ⟨v,hv⟩ x
   · have hy:y = 0:=Finset.sum_eq_zero (fun w _=>by
       rw [if_neg (show v ≠ w from fun e=>hv (e ▸ w.property)),zero_mul])
     rw [hy,sub_zero,hr v hv,exp_zero]
     exact (FinPlace.isIntegral_iff _).mp (hi x) v
 · unfold y
   rw [← Finset.sum_sub_distrib]
   exact abv_sum_le v fun w _=>by rw [← sub_mul]; exact hd w v x
lemma hasMean_of_support (s:Finset (FinPlace K))
   {r:Place K → ℝ} (hr : ∀ v ∉ s,r (.fin v) = 0) :
   HasMean r ((∑ v:s,v.val.place.weight*r (.fin v)) +
     ∑ w:InfinitePlace K,(Place.inf w).weight*r (.inf w)):=by
 have h:Light r:=by
   rw [light_iff_eventually,Place.eventually_iff_fin]
   exact s.eventually_cofinite_notMem.mono hr
 refine ⟨h, ?_⟩
 have hs:Function.HasFiniteSupport fun v=>v.weight*r v :=
   h.hasFiniteSupport.mul_right _
 rw [mean_place,Place.finsum_split hs,add_comm,
   finsum_eq_sum_of_support_subset _ (s:=s), ← Finset.sum_attach]
 · rfl
 · intro v hv
   by_contra hv'
   exact hv (by simp only [hr v hv',mul_zero])
end OAI.ERH.Price.Height
namespace OAI.ERH.Price.Height
open OAI.Transcendence Tensor Arith
open NumberField Real
def toll (s:Finset Plane) : ℝ:=Flat.width s*log 2
variable {K X:Type} [Field K] {n:ℕ}
private def count (f:Fin n → Bool) : ℝ := ∑ i,cond (f i) (1:ℝ) 0
private lemma sum_letters (f:Fin n → Bool) (a d:ℝ) :
   ∑ i,cond (f i) (a+d) a = n*a+count f*d:=by
 have h (b:Bool) : cond b (a+d) a = a+cond b 1 0*d:=by cases b <;> simp
 simp_rw [h]
 simp only [Finset.sum_add_distrib,count,Finset.sum_mul,Finset.sum_const,
   Finset.card_fin,nsmul_eq_mul]
section
variable (E Z:X → K)
private def part (P:(Fin n → Bool) → Prop) [DecidablePred P] :
   (Fin n → X) → K :=
 ∑ f,if P f then tpi (fun i=>cond (f i) Z E) else 0
def low (n:ℕ) (θ:ℝ) : (Fin n → X) → K :=
 part E Z (fun f=>count f < n*θ)
def high (n:ℕ) (θ:ℝ) : (Fin n → X) → K :=
 part E Z (fun f => ¬ count f < n*θ)
lemma tpow_split (n:ℕ) (θ:ℝ) :
   tpow (E+Z) n = low E Z n θ+high E Z n θ:=by
 unfold low high part
 rw [← Finset.sum_add_distrib]
 funext x
 rw [Finset.sum_apply]
 have h (i:Fin n) : (E+Z) (x i) = ∑ b,cond b Z E (x i):=by simp [add_comm]
 simp_rw [tpow_apply,h,Fintype.prod_sum]
 refine Finset.sum_congr rfl fun f _ => ?_
 by_cases hf:count f < n*θ <;> simp [hf]
end
variable {E Z:X → K} {a d:ℝ}
private lemma cost_low {θ:ℝ} {f:Fin n → Bool} (hf:count f < n*θ) (hd:0 ≤ d) :
   n*a+count f*d ≤ n*(a+θ*d):=by
 rw [mul_add, ← mul_assoc]
 exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hf.le hd)
lemma fin_low [NumberField K] (n:ℕ) (θ:ℝ) (v:FinPlace K) (hd:0 ≤ d)
   (hE : ∀ x,v.abv (E x) ≤ exp a)
   (hZ : ∀ x,v.abv (Z x) ≤ exp (a+d)) (x) :
   v.abv (low E Z n θ x) ≤ exp (n*(a+θ*d)):=by
 rw [low,part,Finset.sum_apply]
 refine abv_sum_le v (fun f _ => ?_)
 split
 · rename_i hf
   refine le_trans ?_ (exp_le_exp.mpr (cost_low hf hd))
   rw [← sum_letters,exp_sum,tpi_apply,map_prod]
   refine Finset.prod_le_prod (fun _ _=>v.abv.nonneg _) (fun i _ => ?_)
   cases f i
   · exact hE _
   · exact hZ _
 · simpa using (exp_pos _).le
variable [Finite X]
private lemma arch_part (w:InfinitePlace K)
   (P:(Fin n → Bool) → Prop) [DecidablePred P]
   (hE:archEu w E ≤ exp a) (hZ:archEu w Z ≤ exp (a+d))
   {r:ℝ} (hr : ∀ f,P f → n*a+count f*d ≤ n*r) :
   archEu w (part E Z P) ≤ exp (n*(r+log 2)):=by
 refine (archEu_sum_le w _ _).trans ?_
 refine (Finset.sum_le_card_nsmul _ _ (exp (n*r)) ?_).trans_eq ?_
 · intro f _
   split
   · rename_i hf
     refine le_trans ?_ (exp_le_exp.mpr (hr f hf))
     rw [← sum_letters,exp_sum,archEu_tpi]
     refine Finset.prod_le_prod (fun _ _=>archEu_nonneg ..) (fun i _ => ?_)
     cases f i
     · exact hE
     · exact hZ
   · simpa using (exp_pos _).le
 · rw [add_comm,mul_add,exp_add,exp_nat_mul (log 2),exp_log (by norm_num)]
   simp
lemma arch_low (n:ℕ) (θ:ℝ) (w:InfinitePlace K) (hd:0 ≤ d)
   (hE:archEu w E ≤ exp a) (hZ:archEu w Z ≤ exp (a+d)) :
   archEu w (low E Z n θ) ≤ exp (n*(a+θ*d+log 2)) :=
 arch_part _ _ hE hZ (fun _ hf=>cost_low hf hd)
lemma val_high (n:ℕ) (θ:ℝ) {s:Finset Plane}
   {H:ColdPrice K} {L:Layout Plane X}
   (hs:s.Nonempty) (hL:L.supp ⊆ s)
   {p g:ℝ} (hg:0 ≤ g) (hE:H.val L E ≤ ↑p) (hZ:H.val L Z ≤ ↑(p - g)) :
   H.val (L.pow n) (high E Z n θ) ≤ ↑((n:ℝ)*(p - θ*g+toll s)):=by
 unfold high part
 refine (H.val_sum_le hs ((L.supp_pow n).trans hL)
   (b := ↑((n:ℝ)*(p - θ*g))) ?_).trans_eq ?_
 · intro f
   split
   · rename_i hf
     have h:n*p+count f*(-g) ≤ n*(p - θ*g):=by
       linarith only [mul_le_mul_of_nonneg_right (not_lt.mp hf) hg]
     refine le_trans ?_ (WithBot.coe_le_coe.mpr h)
     rw [← sum_letters,WithBot.coe_sum,Layout.pow,H.val_tpi]
     refine Finset.sum_le_sum (fun i _ => ?_)
     cases f i
     · exact hE
     · exact hZ
   · simp
 · rw [← WithBot.coe_add,WithBot.coe_eq_coe]
   simp [log_pow,toll]
   ring
end OAI.ERH.Price.Height
namespace OAI.ABC.HeightPrice
open Real NumberField
open OAI.Transcendence Tensor Arith Gauge
open OAI.ERH Price Price.Height
section
variable {K X:Type} [Field K] [NumberField K]
def Bound (v:Place K) (T:X → K) (a:ℝ) : Prop :=
 match v with
 | .inf w=>archEu w T ≤ exp a
 | .fin w => ∀ x,w.abv (T x) ≤ exp a
variable {v:Place K} {T U:X → K} {a b:ℝ}
lemma Bound.mono (h:Bound v T a) (hle:a ≤ b) : Bound v T b:=by
 have he:=exp_le_exp.mpr hle
 cases v with
 | inf=>exact le_trans h he
 | fin=>exact fun x=>(h x).trans he
lemma ga_inf (w:InfinitePlace K) (c:ℝ) : Gauge.arch (.inf w:Place K) c = c :=
 arch_eq (Place.isInf_inf w) c
lemma ga_fin (w:FinPlace K) (c:ℝ) : Gauge.arch (.fin w:Place K) c = 0 :=
 arch_eq_zero (Place.not_isInf_fin w) c
lemma Bound.neg (h:Bound v T a) : Bound v (-T) a:=by
 cases v <;> simpa [Bound] using h
section
variable [Finite X]
lemma Bound.add (h:Bound v T a) (h':Bound v U a) :
   Bound v (T+U) (a+Gauge.arch v 1):=by
 cases v with
 | fin v =>
   rw [ga_fin,add_zero]
   exact fun x=>(v.isNonarchimedean ..).trans (max_le (h x) (h' x))
 | inf w =>
   have hh:archEu w (T+U) ≤ archEu w T+archEu w U:=by
     simpa [add_comm] using archEu_sum_le w Finset.univ (fun b:Bool=>cond b T U)
   rw [ga_inf]
   refine hh.trans ((add_le_add h h').trans ?_)
   rw [exp_add, ← mul_two]
   gcongr
   exact (one_add_one_eq_two.symm.le.trans (add_one_le_exp _))
lemma Bound.smul (h:Bound v T a) {c:K} (hc:v.abv c ≤ exp b) :
   Bound v (c • T) (b+a):=by
 cases v with
 | fin v =>
   intro x
   rw [Pi.smul_apply,smul_eq_mul,map_mul,exp_add]
   exact mul_le_mul hc (h x) (v.abv.nonneg _) (exp_pos _).le
 | inf w =>
   simp only [Bound,archEu_smul,exp_add]
   exact mul_le_mul hc h (archEu_nonneg ..) (exp_pos _).le
lemma Bound.pow (h:Bound v T a) (n:ℕ) :
   Bound v (tpow T n) (n*a):=by
 cases v with
 | fin v =>
   intro x
   rw [tpow_apply,map_prod]
   calc
     _ ≤ ∏ _:Fin n,exp a :=
       Finset.prod_le_prod (fun _ _=>v.abv.nonneg _) (fun _ _=>h _)
     _ = _:=by simp [exp_nat_mul]
 | inf w =>
   simp only [Bound,archEu_tpow,exp_nat_mul]
   exact pow_le_pow_left₀ (archEu_nonneg ..) h _
end
lemma bound_inf (T:X → K) (r:InfinitePlace K → ℝ) :
   ∃ C:ℝ,0 ≤ C ∧ ∀ w,Bound (.inf w) T (r w+C):=by
 obtain ⟨c,hc⟩:=(Set.finite_range fun w=>archEu w T - r w).bddAbove
 refine ⟨max c 0,le_max_right ..,fun w=>le_trans ?_ (add_one_le_exp _)⟩
 linarith only [hc (Set.mem_range_self w),le_max_left c 0]
end
section
variable {K X:Type} [Field K]
variable {v:Place K} {T U:X → K} {a b:ℝ}
section
variable [Finite X]
variable {H:ColdPrice K} {s:Finset Plane} {L:Layout Plane X}
variable {h g θ:ℝ}
lemma toll_nonneg (H:ColdPrice K) (hs:s.Nonempty) : 0 ≤ toll s :=
 mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))
lemma fee_smul (H:ColdPrice K) (L:Layout Plane X) {c:K} (hc:c ≠ 0) (T:X → K) :
   H.val L (c • T) = H.val L T:=by
 rw [H.val_smul,trivAV_eq_one hc,logBot_one,zero_add]
lemma fee_smul_le (H:ColdPrice K) (L:Layout Plane X) (c:K) (T:X → K) :
   H.val L (c • T) ≤ H.val L T:=by
 rcases eq_or_ne c 0 with rfl | h
 · simp
 · exact (fee_smul _ _ h T).le
lemma fee_sub (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (hT:H.val L T ≤ ↑h) (hU:H.val L U ≤ ↑h) :
   H.val L (T - U) ≤ ↑(h+toll s):=by
 rw [sub_eq_add_neg, ← neg_one_smul K U,WithBot.coe_add]
 exact (H.toPrice.toLocalPrice.val_add_le hs hL T ((-1:K) • U)).trans (add_le_add (max_le hT ((fee_smul_le H L (-1:K) U).trans hU)) le_rfl)
lemma fee_pow (hp:H.val L T = ↑h) (n:ℕ) :
   H.val (L.pow n) (tpow T n) = ↑((n:ℝ)*h):=by
 rw [H.val_tpow,hp, ← WithBot.coe_nsmul,nsmul_eq_mul]
end
end
section
variable {K X:Type} [Field K] [NumberField K]
variable {v:Place K} {T U:X → K} {a b:ℝ}
section
variable [Finite X]
variable {H:ColdPrice K} {s:Finset Plane} {L:Layout Plane X}
variable {h g θ:ℝ}
def cut (T U:X → K) (n:ℕ) (θ:ℝ) : (Fin n → X) → K :=
 high (T - U) U n θ
end
end
section
variable {K X:Type} [Field K]
variable {v:Place K} {T U:X → K} {a b:ℝ}
section
variable [Finite X]
variable {H:ColdPrice K} {s:Finset Plane} {L:Layout Plane X}
variable {h g θ:ℝ}
lemma cut_fee (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (hp:H.val L T ≤ ↑h) (hc:H.val L U ≤ ↑(h - g))
   (hθ:0 < θ) (hg:2*toll s+1 ≤ θ*g) (n:ℕ) :
   H.val (L.pow n) (cut T U n θ) ≤ ↑((n:ℝ)*h - n):=by
 have hb:=toll_nonneg H hs
 have hgg:0 ≤ g:=nonneg_of_mul_nonneg_right (by linarith only [hg,hb]) hθ
 have hU:H.val L U ≤ ↑h:=hc.trans (WithBot.coe_le_coe.mpr (sub_le_self _ hgg))
 refine (val_high n θ hs hL hgg (fee_sub hs hL hp hU)
   (hc.trans (WithBot.coe_le_coe.mpr ?_))).trans (WithBot.coe_le_coe.mpr ?_)
 · linarith only [hb]
 · linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)]
end
end
section
variable {K X:Type} [Field K] [NumberField K]
variable {v:Place K} {T U:X → K} {a b:ℝ}
section
variable [Finite X]
variable {H:ColdPrice K} {s:Finset Plane} {L:Layout Plane X}
variable {h g θ:ℝ}
def blend (v:Place K) (θ a b:ℝ) : ℝ :=
 (1 - θ)*a+θ*b+Gauge.arch v 2
lemma cut_bound (hE:Bound v (T - U) a) (hT:Bound v T b)
   (hab:a ≤ b) (hθ:θ ≤ 1) (n:ℕ) :
   Bound v (tpow T n - cut T U n θ) (n*blend v θ a b):=by
 have hU:Bound v U (a+(b - a+Gauge.arch v 1)):=by
   rw [show a+_ = b+Gauge.arch v 1 by ring]
   simpa using hT.add (hE.neg.mono hab)
 have he:=tpow_split (T - U) U n θ
 rw [sub_add_cancel] at he
 rw [he,cut,add_sub_cancel_right]
 cases v with
 | fin v =>
   rw [ga_fin,add_zero] at hU
   rw [blend,ga_fin,add_zero,show (1 - θ)*a+θ*b = a+θ*(b - a) by ring]
   exact fin_low n θ v (sub_nonneg.mpr hab) hE hU
 | inf w =>
   rw [ga_inf] at hU
   rw [blend,ga_inf]
   refine (arch_low n θ w (by linarith only [hab] : 0 ≤ b - a+1) hE hU).trans ?_
   apply exp_le_exp.mpr
   apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
   linarith only [hθ,log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)]
end
end
section
variable {K X:Type} [Field K]
variable {v:Place K} {T U:X → K} {a b:ℝ}
section
variable [Finite X]
variable {H:ColdPrice K} {s:Finset Plane} {L:Layout Plane X}
variable {h g θ:ℝ}
lemma fee_lower (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (hp:H.val L T = ↑h) (hc:H.val L U ≤ ↑(h - g)) (hg:toll s < g) :
   ↑(h - toll s) ≤ H.val L (T - U):=by
 have ha : ↑(h - toll s) ≤ max (H.val L (T - U)) (H.val L U):=by
   have h':=H.toPrice.toLocalPrice.val_add_le hs hL (T - U) U
   rw [sub_add_cancel,(show H.toPrice.toLocalPrice.val L T = ↑h from hp)] at h'
   apply WithBot.le_of_add_le_add_right (z := ↑(toll s)) (by simp)
   rw [← WithBot.coe_add,sub_add_cancel]
   exact h'
 exact (le_max_iff.mp ha).resolve_right
   (hc.trans_lt (WithBot.coe_lt_coe.mpr (sub_lt_sub_left hg h))).not_ge
end
end
end OAI.ABC.HeightPrice
namespace OAI.ABC.HeightPrice
open Real NumberField
open OAI.Transcendence Tensor Arith Gauge
open OAI.ERH Price Price.Height
variable {X:Type}
variable [Finite X]
structure Patched (H:ColdPrice ℚ) (L:Layout Plane X)
   (T:X → ℚ) (h g:ℝ) (a:Place ℚ → ℝ) (F A:X → ℚ) : Prop where
 fee:H.val L T = ↑h
 fcheap:H.val L F ≤ ↑(h - g)
 acheap:H.val L A ≤ ↑(h - g)
 fin (v:FinPlace ℚ) : Bound (.fin v) (T - F) (a (.fin v))
 inf (w:InfinitePlace ℚ) : Bound (.inf w) (T - A) (a (.inf w))
variable {H:ColdPrice ℚ} {s:Finset Plane} {L:Layout Plane X} {T F A:X → ℚ}
 {h g θ μ:ℝ} {a b:Place ℚ → ℝ}
private lemma Patched.amplify (p:Patched H L T h g a F A)
   (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (hθ:θ ∈ Set.Ioo 0 1) (hg:2*toll s+1 ≤ θ*g)
   (hb : ∀ v,Bound v T (b v)) (hab : ∀ v,a v ≤ b v) (n:ℕ) :
   Patched H (L.pow n) (tpow T n) (n*h) n
     (fun v=>n*blend v θ (a v) (b v)) (cut T F n θ) (cut T A n θ) where
 fee:=fee_pow p.fee n
 fcheap:=cut_fee hs hL p.fee.le p.fcheap hθ.1 hg n
 acheap:=cut_fee hs hL p.fee.le p.acheap hθ.1 hg n
 fin v:=cut_bound (p.fin v) (hb _) (hab _) hθ.2.le n
 inf w:=cut_bound (p.inf w) (hb _) (hab _) hθ.2.le n
private lemma Patched.endgame (p:Patched H L T h g a F A) (ho:ArchOnly H)
   (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (hθ:θ ∈ Set.Ioo 0 1) (hg:2*toll s+1 ≤ θ*(g - 2*toll s))
   {D:ℝ} (hD:0 ≤ D)
   (hover : ∀ w,Bound (.inf w) (T - F) (a (.inf w)+D))
   (ha:HasMean a μ)
   (hμ:μ+(θ*D+3) < 0) : False:=by
 have ht:toll s < g:=by
   have h0:=toll_nonneg H hs
   have:=pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hg) hθ.1.le
   linarith only [this,h0]
 have hl:=fee_lower hs hL p.fee p.fcheap ht
 have hnz:T - F ≠ 0:=fun he=>by simp [he] at hl
 let extra:=θ*D+3
 obtain ⟨c,hc,hi,hw⟩:=rescale hnz (ha.add (hasMean_arch extra)) hμ (by
   intro v x
   rw [ga_fin,add_zero]
   exact p.fin v x)
 let U:=c • (T - F)
 let Y:=c • (A - F)
 have hu:U ≠ 0:=smul_ne_zero hc hnz
 have hu':h - toll s ≤ H.real L U:=by
   apply WithBot.coe_le_coe.mp
   rw [← H.val_eq_real L hu,show U = c • (T - F) from rfl,fee_smul H L hc]
   exact hl
 have hy:H.val L Y ≤ ↑(H.real L U - (g - 2*toll s)):=by
   rw [show Y = c • (A - F) from rfl,fee_smul H L hc]
   exact (fee_sub hs hL p.acheap p.fcheap).trans (WithBot.coe_le_coe.mpr (by linarith only [hu']))
 apply ho L hu hi
 intro n
 refine ⟨tpow U n - cut U Y n θ,cut U Y n θ,(sub_add_cancel ..).symm,fun w => ?_, ?_⟩
 · have hc':(Place.inf w).abv c ≤ exp (-(a (.inf w)+extra)):=by
     simpa only [ga_inf,Place.abv_inf,InfinitePlace.coe_apply] using hw w
   have hU:Bound (.inf w) U (D - extra) :=
     ((hover w).smul hc').mono (by linarith only)
   have hE:Bound (.inf w) (U - Y) (-extra):=by
     rw [show U - Y = c • (T - A) by
       unfold U Y
       rw [← smul_sub,sub_sub_sub_cancel_right]]
     exact ((p.inf w).smul hc').mono (by linarith only)
   exact (cut_bound hE hU (by linarith only [hD]) hθ.2.le n).mono
     (le_of_eq (by rw [blend,ga_inf]; dsimp only [extra]; ring))
 · rw [mul_sub,mul_one]
   exact cut_fee hs hL (H.val_eq_real L hu).le hy hθ.1 hg n
open Filter Topology
lemma small (hμ:μ < 0) (D:ℝ) :
   ∃ θ ∈ Set.Ioo (0:ℝ) 1,μ+θ*D < 0:=by
 have hc:Continuous (fun t=>μ+t*D):=by fun_prop
 have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ),μ+t*D < 0 :=
   hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa))
 exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and h1).exists
lemma large (hθ:0 < θ) (C:ℝ) :
   ∀ᶠ n:ℕ in atTop,C < n*θ :=
 (tendsto_natCast_atTop_atTop.atTop_mul_const hθ).eventually_gt_atTop _
lemma Patched.obstruction (p:Patched H L T h g a F A) (ho:ArchOnly H)
   (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (hθ:θ ∈ Set.Ioo 0 1) (hg:2*toll s+1 ≤ θ*g)
   (hb : ∀ v,Bound v T (b v)) (hab : ∀ v,a v ≤ b v)
   (ha:HasMean (fun v=>blend v θ (a v) (b v)) μ) (hμ:μ < 0) : False:=by
 obtain ⟨D,hD,hF⟩:=bound_inf (T - F) (fun w=>a (.inf w))
 obtain ⟨θ',hθ',hμ'⟩:=small hμ D
 obtain ⟨n,hn,hg'⟩:=((large (neg_pos.mpr hμ') 3).and
   (large hθ'.1 (2*toll s+1+θ'*(2*toll s)))).exists
 refine (p.amplify hs hL hθ hg hb hab n).endgame ho hs ((L.supp_pow n).trans hL)
   hθ' (by linarith only [hg']) (mul_nonneg (Nat.cast_nonneg n) hD)
   (fun w => ?_) (ha.const_mul n) (by linarith only [hn])
 exact (cut_bound (hF w) ((hb _).mono (le_add_of_nonneg_right hD))
   (by gcongr; exact hab _) hθ.2.le n).mono (le_of_eq (by unfold blend; ring))
end OAI.ABC.HeightPrice
namespace OAI.ABC.HeightPrice
open Real NumberField
open OAI.Transcendence Tensor Arith Gauge
open OAI.ERH Price Price.Height
private lemma glue_inf {X:Type} {T:X → ℚ} {r:InfinitePlace ℚ → ℝ}
   {Y:InfinitePlace ℚ → X → ℚ} (h : ∀ w,Bound (.inf w) (T - Y w) (r w)) :
   ∃ d:InfinitePlace ℚ → ℚ, ∀ w,Bound (.inf w) (T - ∑ i,d i • Y i) (r w+1):=by
 refine ⟨fun _=>1,fun w => ?_⟩
 rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ _) (fun i _ hi =>
   (hi (Subsingleton.elim i w)).elim),one_smul]
 exact (h w).mono (le_add_of_nonneg_right zero_le_one)
section
variable {K X:Type} [Field K]
variable [Finite X] {T:X → K}
variable {s:Finset Plane} {H:ColdPrice K} {L:Layout Plane X}
private lemma combination (hs:s.Nonempty) (hL:L.supp ⊆ s)
   {ι:Type} [Fintype ι] {h g c:ℝ} {Y:ι → X → K}
   (hc:Flat.width s*log (Fintype.card ι) ≤ c)
   (hy : ∀ i,H.val L (Y i) ≤ ↑(h - g)) (d:ι → K) :
   H.val L (∑ i,d i • Y i) ≤ ↑(h - (g - c)):=by
 refine (H.val_sum_le hs hL (fun i=>(fee_smul_le ..).trans (hy i))).trans ?_
 rw [← WithBot.coe_add,WithBot.coe_le_coe]
 linarith only [hc]
end
section
variable {X:Type}
variable [Finite X] {T:X → ℚ}
variable {s:Finset Plane} {H:ColdPrice ℚ} {L:Layout Plane X}
def overhead (s:Finset Plane) (S:Finset (FinPlace ℚ)) : ℝ :=
 max (Flat.width s*log (Fintype.card S))
     (Flat.width s*log (Fintype.card (InfinitePlace ℚ)))
lemma patch (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (S:Finset (FinPlace ℚ)) (hi : ∀ x,IsIntegral ℤ (T x))
   {h g:ℝ} (hp:H.val L T = ↑h)
   {a:Place ℚ → ℝ} (ha : ∀ v ∉ S,a (.fin v) = 0)
   (hz : ∀ v, ∃ Y,H.val L Y ≤ ↑(h - g) ∧ Bound v (T - Y) (a v)) :
   ∃ F A,Patched H L T h (g - overhead s S) (fun v=>a v+Gauge.arch v 1) F A:=by
 choose Y hy hy' using hz
 obtain ⟨d,hd⟩:=glue (r:=fun v=>a (.fin v)) ha hi
   (Z:=fun i:S=>Y (.fin i.val)) (fun i=>hy' (.fin i.val))
 obtain ⟨e,he⟩:=glue_inf (Y:=fun w=>Y (.inf w)) (fun w=>hy' (.inf w))
 refine ⟨_,_,⟨hp,
   combination hs hL (le_max_left ..) (fun i:S=>hy (.fin i.val)) d,
   combination hs hL (le_max_right ..) (fun w=>hy (.inf w)) e,
   fun v => ?_,fun w => ?_⟩⟩
 · rw [ga_fin,add_zero]
   exact hd v
 · rw [ga_inf]
   exact he w
end
end OAI.ABC.HeightPrice
namespace OAI.ABC.HeightPrice
open Real NumberField
open OAI.Transcendence Tensor Arith Gauge
open OAI.ERH Price Price.Height
variable {X:Type}
open Filter
section
variable [Finite X] {T:X → ℚ}
lemma blend_mean {a b:Place ℚ → ℝ} {A B:ℝ}
   (ha:HasMean a A) (hb:HasMean b B) (θ:ℝ) :
   HasMean (fun v=>blend v θ (a v) (b v)) ((1 - θ)*A+θ*B+2) :=
 ((ha.const_mul _).add (hb.const_mul _)).add (hasMean_arch _)
end
section
variable {T:X → ℚ}
private lemma exists_bound {a:Place ℚ → ℝ} (ha:Light a)
   (hi : ∀ x,IsIntegral ℤ (T x)) :
   ∃ b:Place ℚ → ℝ,Light b ∧ (∀ v,Bound v T (b v)) ∧ (∀ v,a v ≤ b v):=by
 obtain ⟨C,hc,ht⟩:=bound_inf T (fun w => |a (.inf w)|)
 refine ⟨fun v => |a v| + Gauge.arch v C,ha.abs.add (light_arch C), ?_, ?_⟩
 · rintro (w | v) <;> dsimp only
   · rw [ga_inf]
     exact ht w
   · rw [ga_fin,add_zero]
     intro x
     exact ((FinPlace.isIntegral_iff _).mp (hi x) v).trans
       (one_le_exp_iff.mpr (abs_nonneg _))
 · intro v
   refine (le_abs_self _).trans (le_add_of_nonneg_right ?_)
   rcases v with w | v
   · rwa [ga_inf]
   · rw [ga_fin]
end
section
variable [Finite X] {T:X → ℚ}
lemma height {H:ColdPrice ℚ} (ho:ArchOnly H)
   {s:Finset Plane} {L:Layout Plane X} (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (hi : ∀ x,IsIntegral ℤ (T x))
   {h:ℝ} (hp:H.val L T = ↑h)
   {a:Place ℚ → ℝ} {μ δ:ℝ} (ha:HasMean a μ) (hμ:μ < 0) (hδ:0 < δ) :
   ∀ᶠ n:ℕ in atTop, ¬ ∀ v, ∃ Y,
     H.val (L.pow n) Y ≤ ↑((n:ℝ)*h - n*δ) ∧
     Bound v (tpow T n - Y) (n*a v):=by
 obtain ⟨b,hb,ht,hab⟩:=exists_bound ha.1 hi
 obtain ⟨θ,hθ,hneg⟩:=small hμ (mean b - μ)
 have hf:=eventually_cofinite.mp (Place.eventually_iff_fin.mp
   (light_iff_eventually.mp ha.1))
 let S:=hf.toFinset
 filter_upwards [large (neg_pos.mpr hneg) 3,
   large (mul_pos hθ.1 hδ) (2*toll s+1+θ*overhead s S)]
   with n hn hg
 intro hlocal
 have hi' : ∀ x,IsIntegral ℤ (tpow T n x):=fun x =>
   IsIntegral.prod _ (fun i _=>hi (x i))
 have ha' : ∀ v ∉ S,n*a (.fin v) = 0:=by
   intro v hv
   rw [show a (.fin v) = 0 by simpa [S] using hv,mul_zero]
 have hL':=(L.supp_pow n).trans hL
 obtain ⟨F,A,p⟩:=patch hs hL' S hi' (fee_pow hp n)
   (a:=fun v=>n*a v) ha' hlocal
 have hm:=blend_mean ((ha.const_mul n).add (hasMean_arch 1))
   ((hb.hasMean.const_mul n).add (hasMean_arch 1)) θ
 refine p.obstruction ho hs hL' hθ (by linarith only [hg]) (fun v => ?_) (fun v => ?_) hm
   (by linarith only [hn])
 · exact ((ht v).pow n).mono (le_add_of_nonneg_right (by unfold Gauge.arch; split <;> norm_num))
 · gcongr
   exact hab _
end
end OAI.ABC.HeightPrice
namespace OAI.ABC.HeightPrice
open Real NumberField
open OAI.Transcendence Tensor Arith Gauge
open OAI.ERH Price Price.Height
variable {X:Type}
variable [Finite X]
private lemma bound_entries {v:Place ℚ} {T:X → ℚ} {a e:ℝ}
   (h : ∀ x,v.abv (T x) ≤ exp a)
   (he:0 ≤ e) (hcard:log (Nat.card X) ≤ e) :
   Bound v T (a+Gauge.arch v e):=by
 cases v with
 | fin v =>
   rw [ga_fin,add_zero]
   exact h
 | inf w =>
   rw [ga_inf]
   have hN:(Nat.card X:ℝ) ≤ (exp e)^2:=by
     rw [← exp_nat_mul]
     exact le_trans (le_exp_log _) (exp_le_exp.mpr (by push_cast; linarith))
   let:=Fintype.ofFinite X
   rw [Bound,archEu,finsum_eq_sum_of_fintype]
   refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
   rw [add_comm,exp_add,mul_pow]
   calc
     _ ≤ ∑ _x:X,(exp a)^2:=Finset.sum_le_sum fun x _ =>
       pow_le_pow_left₀ (w.val.nonneg _) (by
         simpa only [InfinitePlace.coe_apply,Place.abv_inf] using h x) _
     _ = Nat.card X*(exp a)^2:=by simp [Nat.card_eq_fintype_card]
     _ ≤ _:=mul_le_mul_of_nonneg_right hN (sq_nonneg _)
private lemma gap_test {H:ColdPrice ℚ} (ho:ArchOnly H)
   {s:Finset Plane} {L:Layout Plane X} {T:X → ℚ}
   {p g θ:ℝ} {a b:Place ℚ → ℝ} {μ:ℝ}
   (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (hi : ∀ x,IsIntegral ℤ (T x))
   (hb : ∀ v,Bound v T (b v))
   (hy : ∀ v, ∃ Y,H.val L Y ≤ ↑p ∧ Bound v (T - Y) (a v))
   (hθ:θ ∈ Set.Ioc 0 1)
   (hg:2*toll s+1 ≤ θ*g)
   (hm:HasMean (fun v=>blend v θ (a v) (b v)) μ) (hμ:μ < 0) :
   H.val L T ≤ ↑(p+g):=by
 by_contra! hc
 have hT:T ≠ 0:=fun he=>by simp [he] at hc
 have hp:=H.val_eq_real L hT
 rw [hp,WithBot.coe_lt_coe] at hc
 obtain ⟨n,hn⟩:=(height ho hs hL hi hp hm hμ (zero_lt_one' ℝ)).exists
 apply hn
 intro v
 rw [mul_one]
 rcases le_total (a v) (b v) with hv | hv
 · obtain ⟨Y,hcheap,hsmall⟩:=hy v
   refine ⟨cut T Y n θ,cut_fee hs hL hp.le ?_ hθ.1 hg n,
     cut_bound hsmall (hb v) hv hθ.2 n⟩
   exact hcheap.trans (WithBot.coe_le_coe.mpr (by linarith only [hc]))
 · refine ⟨0,by simp, ?_⟩
   rw [sub_zero]
   refine ((hb v).pow n).mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
   unfold blend
   have hc':0 ≤ Gauge.arch v 2:=by unfold Gauge.arch; split <;> norm_num
   linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hθ.2),hc']
lemma menu {H:ColdPrice ℚ} (ho:ArchOnly H) : Menu H:=by
 intro X _ s L T ζ h p a hs hL hz hz' hh hcard ha hmean hT hy
 have he:0 ≤ ζ*h/8:=by linarith only [hh]
 refine gap_test ho hs hL (fun x => ?_) (fun v=>bound_entries (hT v) he hcard)
   (fun v => ?_) ?_ ?_
   (blend_mean (ha.hasMean.add (hasMean_arch (ζ*h/8)))
     ((hasMean_arch (10*h)).add (hasMean_arch (ζ*h/8))) (ζ/100)) ?_
 · exact (FinPlace.isIntegral_iff _).mpr fun v=>by simpa [ga_fin] using hT (.fin v) x
 · obtain ⟨Y,hy₁,hy₂⟩:=hy v
   exact ⟨Y,hy₁,bound_entries hy₂ he hcard⟩
 · constructor <;> linarith only [hz,hz']
 · rw [show ζ/100*((Flat.width s+1)*300/ζ) = 3*(Flat.width s+1) by
     field_simp; ring]
   have hw:=H.width_nonneg s hs
   unfold toll
   linarith only [mul_le_mul_of_nonneg_left
     (log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)) hw,hw]
 · linarith only [mul_le_mul_of_nonneg_left hmean (by linarith only [hz'] : 0 ≤ 1 - ζ/100),
     mul_le_mul_of_nonneg_right hz' (by linarith only [hh] : 0 ≤ ζ*h),hh]
end OAI.ABC.HeightPrice
namespace OAI.ERH
open OAI.Transcendence Tensor Arith
open Filter
def ColdPrice.height
   {K:Type} [Field K] [NumberField K] (H:ColdPrice K) : Prop :=
 ∀ {X:Type} [Finite X] (L:Layout Plane X) {T:X → K},
   T ≠ 0 → (∀ x,IsIntegral ℤ (T x)) →
   ∀ (s:Finset (FinPlace K)) (a:s → ℝ) {δ:ℝ},0 < δ →
   (∃ᶠ n:ℕ in atTop,
     ∀ v:s, ∃ Z,H.val (L.pow n) Z ≤ ↑((n:ℝ)*(H.real L T - δ)) ∧
       ∀ x,v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n*a v)) →
   0 ≤ (∑ v:s,v.val.place.weight*a v)+Price.arch T
end OAI.ERH
namespace OAI.LinearAlgebra
structure Unitriangular (n:ℕ) (R:Type*) [CommRing R] where
 toMatrix:Matrix (Fin n) (Fin n) R
 diag_one : ∀ i,toMatrix i i = 1
 below_diag_zero : ∀ {i j},j < i → toMatrix i j = 0
namespace Unitriangular
variable {R S T:Type*} [CommRing R] [CommRing S] [CommRing T] {m n k:ℕ}
instance:CoeFun (Unitriangular n R) (fun _=>Fin n → Fin n → R):=⟨toMatrix⟩
@[simp] lemma diag_eq (A:Unitriangular n R) (i) : A i i = 1:=A.diag_one i
instance:Mul (Unitriangular n R) where
 mul x y := {
   toMatrix:=x.toMatrix*y.toMatrix
   diag_one i:=by
     rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
     · rw [diag_one,diag_one,one_mul]
     · intro j _ h
       rcases h.lt_or_gt with h|h
       · rw [x.below_diag_zero h,zero_mul]
       · rw [y.below_diag_zero h,mul_zero]
   below_diag_zero {i j} h:=by
     rw [Matrix.mul_apply]
     apply Finset.sum_eq_zero
     intro k _
     rcases lt_or_ge k i with h'|h'
     · rw [x.below_diag_zero h',zero_mul]
     · rw [y.below_diag_zero (h.trans_le h'),mul_zero] }
lemma mul_apply (x y:Unitriangular n R) (i j) :
   (x*y) i j = ∑ k,x i k*y k j:=rfl
end Unitriangular
end OAI.LinearAlgebra
namespace OAI.ABC.Transport
open Matrix
open scoped Kronecker
variable {ι κ τ V B K:Type}
namespace RowCost
variable [Fintype κ] {R:Matrix ι κ ℤ} {h k:ℝ}
lemma submatrix {σ:Type} [Fintype σ] (hR:RowCost R h)
   (f:τ → ι) (g:σ ≃ κ) : RowCost (R.submatrix f g) h:=by
 intro t
 exact le_trans (g.sum_comp (fun j => |(R (f t) j:ℝ)|)).le (hR (f t))
lemma blockDiagonal [Fintype τ] [DecidableEq τ] {Q:τ → Matrix ι κ ℤ}
   (hQ : ∀ t,RowCost (Q t) h) : RowCost (blockDiagonal Q) h:=by
 rintro ⟨i,t⟩
 simpa [Fintype.sum_prod_type,blockDiagonal_apply,apply_ite] using hQ t i
end RowCost
end OAI.ABC.Transport
namespace OAI.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K:Type*} {r s a b:ℝ} {A A' B B':Matrix m n K}
section rank
variable [Field K] [Fintype n]
lemma rank_add_le (A B:Matrix m n K) : (A+B).rank ≤ A.rank+B.rank:=by
 unfold rank
 rw [mulVecLin_add]
 exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
   (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
lemma mono (h:LowRank r A) (hrs:r ≤ s) : LowRank s A:=le_trans h hrs
lemma zero:LowRank 0 (0:Matrix m n K):=by simp [LowRank]
lemma eq_zero (h:LowRank 0 A) : A = 0:=by
 classical
 have he:A.rank = 0:=by simpa [LowRank] using h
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
lemma add (h:LowRank r A) (h':LowRank s B) : LowRank (r+s) (A+B):=by
 have H:=(Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
 rw [Nat.cast_add] at H
 exact H.trans (add_le_add h h')
lemma mul_right [Fintype p] (h:LowRank r A) (B:Matrix n p K) : LowRank r (A*B) :=
 (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
lemma mul_left [Fintype m] (h:LowRank r A) (B:Matrix p m K) : LowRank r (B*A) :=
 (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
lemma submatrix [Fintype q] (h:LowRank r A) (f:p → m) (g:q → n) :
   LowRank r (A.submatrix f g) :=
 (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
lemma finset_sum {T:Finset ι} {A:ι → Matrix m n K} {r:ι → ℝ}
   (h : ∀ i ∈ T,LowRank (r i) (A i)) :
   LowRank (∑ i ∈ T,r i) (∑ i ∈ T,A i):=by
 classical
 induction T using Finset.induction_on with
 | empty=>simp only [Finset.sum_empty]; exact zero
 | insert _ _ hi ih =>
   rw [Finset.sum_insert hi,Finset.sum_insert hi]
   exact (h _ (Finset.mem_insert_self ..)).add
     (ih fun i hi=>h i (Finset.mem_insert_of_mem hi))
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
     LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols):=by
 let restrict:=LinearMap.funLeft K K cols
 constructor
 · intro h
   exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
     LinearIndependent.of_comp (LinearMap.funLeft K K rows)
       (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
 · rintro ⟨hrows,hcols⟩
   have hspan:Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row):=by
     apply Submodule.eq_of_le_of_finrank_eq
     · exact Submodule.span_mono (range_comp_subset_range ..)
     · rw [← M.rank_eq_finrank_span_row,hq]
       simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
   have hrank:(M.submatrix rows cols).rank = (M.submatrix id cols).rank:=by
     rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row]
     have hs:=congrArg (Submodule.map restrict) hspan
     rw [Submodule.map_span,Submodule.map_span, ← range_comp, ← range_comp] at hs
     exact congrArg (fun S:Submodule K (q → K)=>Module.finrank K S) hs
   have hfull:(M.submatrix rows cols).rank = Fintype.card q:=by
     rw [hrank,Matrix.rank_eq_finrank_span_cols]
     exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
   have h:LinearIndependent K (M.submatrix rows cols).row:=by
     apply linearIndependent_iff_card_eq_finrank_span.mpr
     exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
   exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero
lemma exists_independent_rows (M:Matrix m n K) (h:Fintype.card q ≤ M.rank) :
   ∃ f:q ↪ m,LinearIndependent K (M.row ∘ f):=by
 classical
 obtain ⟨ι,s,hs,hs',hi⟩:=exists_linearIndependent' K M.row
 let:=Fintype.ofInjective s hs
 replace h:Fintype.card q ≤ Fintype.card ι:=by
   rw [linearIndependent_iff_card_eq_finrank_span.mp hi,Set.finrank,hs',
     ← M.rank_eq_finrank_span_row]
   exact h
 obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le h
 exact ⟨e.trans ⟨s,hs⟩,hi.comp _ e.injective⟩
lemma exists_independent_cols (M:Matrix m n K) (h:Fintype.card q ≤ M.rank) :
   ∃ f:q ↪ n,LinearIndependent K (M.col ∘ f) :=
 M.transpose.exists_independent_rows (by simpa using h)
lemma exists_submatrix_det_ne_zero [DecidableEq q] (M:Matrix m n K)
   (h:Fintype.card q ≤ M.rank) :
   ∃ (f:q ↪ m) (g:q ↪ n),(M.submatrix f g).det ≠ 0:=by
 obtain ⟨f,hf⟩:=M.exists_independent_rows h
 let N:=M.submatrix f id
 have hN:N.rank = Fintype.card q:=N.rank_eq_finrank_span_row.trans
   (linearIndependent_iff_card_eq_finrank_span.mp hf).symm
 obtain ⟨g,hg⟩:=N.exists_independent_cols hN.ge
 exact ⟨f,g,(N.det_submatrix_ne_zero_iff hN id g).mpr ⟨hf,hg⟩⟩
end
section
variable {m n p q:Type*} [Fintype n] [Fintype q]
lemma le_rank_of_submatrix_det_ne_zero [DecidableEq q] {M:Matrix m n K}
   {f:q → m} {g:q → n} (h:(M.submatrix f g).det ≠ 0) :
   Fintype.card q ≤ M.rank:=by
 rw [← rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))]
 exact M.rank_submatrix_le _ _
end
section
variable {m n p q:Type*} [Fintype m] [Fintype n] [Fintype q]
lemma le_rank_iff_minor (M:Matrix m n K) (r:ℕ) :
   r ≤ M.rank ↔ ∃ (f:Fin r → m) (g:Fin r → n),(M.submatrix f g).det ≠ 0:=by
 constructor
 · intro h
   obtain ⟨f,g,h⟩:=M.exists_submatrix_det_ne_zero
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
def basisMap (f:n → m) : Matrix m n K:=(1:Matrix m m K).submatrix id f
lemma basisMap_apply [DecidableEq m] (f:n → m) (i j) :
   basisMap K f i j = if i = f j then 1 else 0:=by
 simp only [basisMap,submatrix_apply,one_apply,id_eq]
 congr
end
section
variable [Semiring K]
lemma mul_basisMap [Fintype n] (A:Matrix m n K) (f:p → n) :
   A*basisMap K f = A.submatrix id f:=by
 classical
 ext
 simp [mul_apply,basisMap_apply]
lemma basisMap_transpose_mul [Fintype m] (f:p → m) (A:Matrix m n K) :
   (basisMap K f)ᵀ*A = A.submatrix f id:=by
 classical
 ext
 simp [mul_apply,basisMap_apply]
lemma submatrix_eq [Fintype m] [Fintype n] (A:Matrix m n K) (f:p → m) (g:q → n) :
   A.submatrix f g = (basisMap K f)ᵀ*A*basisMap K g:=by
 rw [mul_basisMap,basisMap_transpose_mul]; rfl
variable {f:m → p}
lemma basisMap_left_inv [Fintype p] [DecidableEq m] (hf:Function.Injective f) :
   (basisMap K f)ᵀ*basisMap K f = 1:=by
 classical
 rw [basisMap_transpose_mul]
 ext i j
 simp only [submatrix_apply,id_eq,basisMap_apply,one_apply,hf.eq_iff]
variable [Fintype m]
lemma extend_mul_extend [Fintype p] (hf:Function.Injective f)
   (X:Matrix n m K) (Y:Matrix m q K) :
   X*(basisMap K f)ᵀ*(basisMap K f*Y) = X*Y:=by
 classical
 rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,basisMap_left_inv hf,Matrix.one_mul]
end
end basisMap
lemma range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
   (A:Matrix m n K) (B:Matrix m p K) :
   A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X:Matrix p n K,B*X = A:=by
 constructor
 · intro h
   rw [range_mulVecLin,Submodule.span_le,Set.range_subset_iff] at h
   change ∀ i, ∃ x,B *ᵥ x = A.col i at h
   choose x hx using h
   exact ⟨(Matrix.of x)ᵀ,Matrix.ext fun i j=>congrFun (hx j) i⟩
 · rintro ⟨X,rfl⟩
   rw [mulVecLin_mul]
   exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
lemma exists_factor_cols (g:p → n) (h:A.rank ≤ (A.submatrix id g).rank) :
   ∃ Y:Matrix p n K,A.submatrix id g*Y = A:=by
 rw [← range_le_iff_exists_mul]
 refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
 exact (range_le_iff_exists_mul ..).mpr ⟨_,mul_basisMap A g⟩
section
variable [DecidableEq p]
lemma skeleton (hr:A.rank ≤ Fintype.card p) {f:p → m} {g:p → n}
   (h:(A.submatrix f g).det ≠ 0) :
   A.submatrix id g*(A.submatrix f g)⁻¹*A.submatrix f id = A:=by
 obtain ⟨Y,hY⟩:=exists_factor_cols g
   (hr.trans (le_rank_of_submatrix_det_ne_zero (f:=f) (g:=id) h))
 have e:A.submatrix f id = A.submatrix f g*Y :=
   congrArg (fun M=>M.submatrix f id) hY.symm
 rw [e,Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
   nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mul,hY]
variable [Fintype m]
lemma le_rank_iff_op (A:Matrix m n K) :
   Fintype.card p ≤ A.rank ↔
     ∃ L:Matrix p m K, ∃ R:Matrix n p K,L*A*R = 1:=by
 constructor
 · intro h
   obtain ⟨f,g,hfg⟩:=A.exists_submatrix_det_ne_zero h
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
   ∃ X:Matrix m (Fin A.rank) K, ∃ Y:Matrix (Fin A.rank) n K,X*Y = A:=by
 obtain ⟨f,g,h⟩:=(A.le_rank_iff_minor _).mp le_rfl
 exact ⟨_,_,skeleton (Fintype.card_fin _).ge h⟩
lemma rank_le_iff_factor (A:Matrix m n K) :
   A.rank ≤ Fintype.card p ↔
     ∃ X:Matrix m p K, ∃ Y:Matrix p n K,X*Y = A:=by
 constructor
 · intro h
   obtain ⟨X,Y,e⟩:=factor_rank A
   obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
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
   (blockDiagonal' M).rank = ∑ i,(M i).rank:=by
 calc
   _ = Fintype.card (Σ i,Fin (M i).rank) := ?_
   _ = _:=by simp only [Fintype.card_sigma,Fintype.card_fin]
 apply le_antisymm
 · choose X Y e using (fun i=>factor_rank (M i))
   exact (rank_le_iff_factor _).mpr
     ⟨_,_,(blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
 · choose L R e using (fun i=>op_to_rank (M i))
   refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L,blockDiagonal' R, ?_⟩
   rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
   exact congrArg _ (funext e)
lemma rank_blockDiagonal [Field K] (P:ι → Matrix m n K) :
   (blockDiagonal P).rank = ∑ i,(P i).rank:=by
 rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
 exact rank_submatrix _
   ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
   ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
lemma LowRank.blockDiagonal [Field K] (h : ∀ i,LowRank (r i) (P i)) :
   LowRank (∑ i,r i) (blockDiagonal P):=by
 rw [LowRank,rank_blockDiagonal,Nat.cast_sum]
 exact Finset.sum_le_sum (fun i _=>h i)
end block
end OAI.Transcendence.MatrixApprox
namespace OAI.ABC.Transport
open Fintype
namespace EvenFibers
variable {ι κ τ:Type}
variable [Fintype ι] [Fintype κ] {f:κ → ι}
lemma card_mul (hf:EvenFibers f) (i:ι) :
   card ι*Nat.card {j // f j = i} = card κ:=by
 classical
 rw [← card_congr (Equiv.sigmaFiberEquiv f),card_sigma]
 have h (a:ι) : card {j // f j = a} = Nat.card {j // f j = i}:=by
   rw [← Nat.card_eq_fintype_card]
   exact hf a i
 simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul]
lemma card_fiber (hf:EvenFibers f) (i:ι) :
   Nat.card {j // f j = i} = card κ/card ι:=by
 have:Nonempty ι:=⟨i⟩
 exact Nat.eq_div_of_mul_eq_right card_ne_zero (hf.card_mul i)
lemma exists_prod (hf:EvenFibers f) :
   ∃ e:κ ≃ ι × Fin (card κ/card ι), ∀ j,(e j).1 = f j:=by
 classical
 let e (i:ι) : {j // f j = i} ≃ Fin (card κ/card ι) :=
   equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,hf.card_fiber])
 exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e),fun _=>rfl⟩
end EvenFibers
end OAI.ABC.Transport
namespace OAI.ABC.Rational
variable {Row Col:Type*}
def Saving (s:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
 ∃ d:Fin 3 → ℕ,(∀ i,0 < d i) ∧
   (Pairwise fun i j=>(d i).Coprime (d j)) ∧
   (∀ i r c,(d i:ℤ) ∣ M i r c) ∧
   (∀ r c, |(M 0 r c:ℝ)| ≤ Real.exp ((∑ i,Real.log (d i:ℝ)) - s))
def GoodProbe (saving height:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
 (∀ i r c, |(M i r c:ℝ)| ≤ Real.exp (3*height)) ∧
 Saving saving M ∧
 (∀ i ≠ 0, ∀ r c c',M 0 r c*M i r c' = 0)
end OAI.ABC.Rational
namespace OAI.ABC.Rational
open Real NumberField OAI.Transcendence.Arith
open OAI.Transcendence.Arith.Gauge
variable {K:Type} [Field K] [NumberField K]
private lemma choose_divisor {d:Fin 3 → ℕ}
   (hc:Pairwise fun i j=>(d i).Coprime (d j)) (v:FinPlace K) :
   ∃ i, ∀ j ≠ i,v.abv (d j) = 1:=by
 obtain ⟨i,hi⟩ : ∃ i, ∀ j ≠ i, ¬ v.resPrime.val ∣ d j:=by
   by_cases h : ∃ i,v.resPrime.val ∣ d i
   · obtain ⟨i,hi⟩:=h
     refine ⟨i,fun j hji hj => ?_⟩
     exact Nat.not_coprime_of_dvd_of_dvd v.resPrime.property.one_lt hj hi (hc hji)
   · exact ⟨0,fun j _ hj=>h ⟨j,hj⟩⟩
 refine ⟨i,fun j hji => ?_⟩
 have hn:(d j:𝓞 K) ∉ v.asIdeal:=mt (v.natCast_mem _).mp (hi j hji)
 simpa only [map_natCast] using (v.abv_eq_one_iff _).mpr hn
private lemma inf_abv_int (v:InfinitePlace K) (n:ℤ) :
   (Place.inf v).abv n = |(n:ℝ)| :=
 (v.map_intCast n).trans (Int.norm_eq_abs n)
private lemma fin_abv_le_one (v:FinPlace K) (n:ℤ) : v.abv n ≤ 1:=by
 simpa only [map_intCast] using v.abv_le_one (n:𝓞 K)
section
variable {Row Col:Type} {M:Fin 3 → Matrix Row Col ℤ} {s h:ℝ}
lemma Saving.place (hs:Saving s M) :
   ∃ f:Place K → ℝ,HasMean f (-s) ∧
     ∀ v, ∃ i, ∀ r c,v.abv (M i r c) ≤ exp (f v):=by
 obtain ⟨d, -,hc,hdiv,hbound⟩:=hs
 have hm:HasMean (fun v:Place K => ∑ i,log (v.abv (d i))) 0:=by
   simpa only [Finset.sum_const_zero] using
     hasMean_sum (s:=Finset.univ)
       (f:=fun i (v:Place K)=>log (v.abv (d i)))
       (m:=fun _=>0) (fun i _=>hasMean_log _)
 refine ⟨fun v=>(∑ i,log (v.abv (d i))) - arch v s, ?_, ?_⟩
 · simpa only [zero_sub] using hm.sub (hasMean_arch s)
 intro v
 cases v with
 | inf w =>
   refine ⟨0,fun r c => ?_⟩
   have he (i) : (Place.inf w).abv (d i) = d i:=w.map_natCast _
   simpa only [he,arch_eq (v:=Place.inf w) rfl,inf_abv_int] using hbound r c
 | fin w =>
   obtain ⟨i,hi⟩:=choose_divisor hc w
   refine ⟨i,fun r c => ?_⟩
   dsimp only
   rw [Place.abv_fin,arch_eq_zero (v:=Place.fin w) (Place.not_isInf_fin w),sub_zero,
     Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
   · obtain ⟨k,hk⟩:=hdiv i r c
     refine le_trans ?_ (le_exp_log _)
     rw [hk,Int.cast_mul,Int.cast_natCast,map_mul]
     exact mul_le_of_le_one_right (w.abv.nonneg _) (fin_abv_le_one w k)
   · intro j _ hji
     rw [hi j hji,log_one]
lemma place_upper {b:ℝ} {n:ℤ} (h : |(n:ℝ)| ≤ exp b) (v:Place K) :
   v.abv n ≤ exp (arch v b):=by
 cases v with
 | inf w =>
   rw [inf_abv_int,arch_eq (v:=Place.inf w) rfl]
   exact h
 | fin w =>
   rw [arch_eq_zero (v:=Place.fin w) (Place.not_isInf_fin w),exp_zero]
   exact fin_abv_le_one w _
private lemma GoodProbe.upper (hs:GoodProbe s h M) (v:Place K) (i r c) :
   v.abv (M i r c) ≤ exp (arch v (3*h)) :=
 place_upper (hs.1 i r c) v
end
end OAI.ABC.Rational
namespace OAI.Transcendence.Tensor
variable {S S' X Y Z:Type}
lemma bits_nonneg (X:Type) : 0 ≤ bits X:=by
 unfold bits
 rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
 · simp [h]
 exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
lemma bits_congr (e:X ≃ Y) : bits X = bits Y:=by
 rw [bits,bits,Nat.card_congr e]
lemma bits_eq (X:Type) [Fintype X] :
   bits X = Real.logb 2 (Fintype.card X):=by rw [bits,Nat.card_eq_fintype_card]
lemma bits_le_iff (X:Type) [Fintype X] [Nonempty X] (r:ℝ) :
   bits X ≤ r ↔ (Fintype.card X:ℝ) ≤ (2:ℝ)^r:=by
 rw [bits_eq,Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
lemma rpow_bits (X:Type) [Fintype X] [Nonempty X] :
   (2:ℝ)^(bits X) = Fintype.card X:=by
 rw [bits_eq,Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
lemma card_le_rpow_bits (X:Type) [Fintype X] :
   (Fintype.card X:ℝ) ≤ (2:ℝ)^(bits X):=by
 rcases isEmpty_or_nonempty X with h|h
 · rw [Fintype.card_eq_zero,Nat.cast_zero]
   positivity
 rw [rpow_bits]
lemma bits_subsingleton (X:Type) [Subsingleton X] : bits X = 0:=by
 rcases isEmpty_or_nonempty X with h|h
 · simp [bits,Nat.card_of_isEmpty]
 simp [bits,Nat.card_unique]
@[simp] lemma bits_bool:bits Bool = 1:=by norm_num [bits_eq]
lemma bits_fun (X Y:Type) [Finite X] :
   bits (X → Y) = Nat.card X*bits Y:=by
 rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
lemma bits_prod (X Y:Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
   bits (X × Y) = bits X+bits Y:=by
 rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
   (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
 rfl
namespace Wires
def empty (S:Type) : Wires S where
 E:=Empty
 src:=Empty.elim
 dst:=Empty.elim
 alphabet:=fun _=>Unit
def single (s t:S) (X:Type) [Finite X] [Nonempty X] : Wires S where
 E:=Unit
 src:=fun _=>s
 dst:=fun _=>t
 alphabet:=fun _=>X
 finA:=fun _=>Fintype.ofFinite X
def append (V W:Wires S) : Wires S where
 E:=V.E ⊕ W.E
 src:=Sum.elim V.src W.src
 dst:=Sum.elim V.dst W.dst
 alphabet:=Sum.elim V.alphabet W.alphabet
 finA:=Sum.rec V.finA W.finA
 nonempty:=Sum.rec V.nonempty W.nonempty
lemma cost_append [Dist S] (V W:Wires S) :
   (V.append W).cost = V.cost+W.cost:=by
 exact Fintype.sum_sum_type (fun i:V.E ⊕ W.E =>
   dist ((V.append W).src i) ((V.append W).dst i)*bits ((V.append W).alphabet i))
def join (V W:Wires S) (p:V.Index × W.Index) : (V.append W).Index :=
 Sum.rec p.1 p.2
lemma tensor_join (V W:Wires S) (p:V.Index × W.Index) (K:Type) [CommSemiring K] :
   (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p:=by
 exact Fintype.prod_sum_type (fun i:V.E ⊕ W.E =>
   wire ((V.append W).alphabet i) K (V.join W p i))
lemma local_join (V W:Wires S) :
   (V.layout.prod W.layout).Local (V.append W).layout (V.join W):=by
 intro s x y h i
 cases i with
 | inl i=>exact h.1 i
 | inr i=>exact h.2 i
end Wires
variable [Dist S] {L:Layout S X} {M:Layout S Y}
variable {T T':X → ℂ} {U:Y → ℂ} {p q r d:ℝ}
lemma Wires.supply (W:Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
 ⟨W,le_rfl,W.layout.res_refl _⟩
lemma Supply.mono (h:Supply L T p) (hp:p ≤ q) : Supply L T q:=by
 obtain ⟨W,hw,e⟩:=h
 exact ⟨W,hw.trans hp,e⟩
lemma Supply.res [Finite X] (h:Supply L T p) (hr:L.Res T M U) :
   Supply M U p:=by
 obtain ⟨W,hw,e⟩:=h
 exact ⟨W,hw,e.trans hr⟩
lemma Supply.pull [Finite X] (h:Supply L T p)
   {f:Y → X} (hf:M.Local L f) : Supply M (fun y=>T (f y)) p :=
 h.res (Layout.res_pull T hf)
lemma Supply.tmul (h:Supply L T p) (k:Supply M U q) :
   Supply (L.prod M) (tmul T U) (p+q):=by
 obtain ⟨V,hv,e⟩:=h
 obtain ⟨W,hw,e'⟩:=k
 have z:=(V.append W).supply.pull (V.local_join W)
 rw [funext (fun p=>V.tensor_join W p ℂ),Wires.cost_append] at z
 exact (z.res (e.tmul e')).mono (add_le_add hv hw)
lemma Layout.Pure.supply (h:L.Pure T) : Supply L T 0:=by
 let W:=Wires.empty S
 let a:W.Index:=fun i=>Empty.elim i
 have hc:W.cost = 0:=by
   have:IsEmpty W.E:=show IsEmpty Empty from inferInstance
   simp [Wires.cost]
 have he:W.tensor ℂ a = 1:=by
   have:IsEmpty W.E:=show IsEmpty Empty from inferInstance
   simp [Wires.tensor,tpi]
 have z:=W.supply.res
   (Layout.res_pull_mul _ (L.local_const W.layout a) h)
 simpa only [hc,he,one_mul] using z
lemma supply_wire (s t:S) (X:Type) [Finite X] :
   Supply (Layout.wire s t X) (wire X ℂ) (dist s t*bits X):=by
 rcases isEmpty_or_nonempty X with he | hn
 · rw [bits_subsingleton,mul_zero]
   have e:wire X ℂ = fun _=>1:=funext fun p=>isEmptyElim p.1
   rw [e]
   exact (Layout.pure_const ..).supply
 let W:=Wires.single s t X
 let a (p:X × X) : W.Index:=fun _=>p
 have ha:(Layout.wire s t X).Local W.layout a:=fun _ _ _ h _=>h
 have hc:W.cost = dist s t*bits X:=by
   have hcard : @Fintype.card W.E W.finE = 1 :=
     @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
   simp only [Wires.cost]
   change (∑ _:W.E,dist s t*bits X) = _
   rw [Finset.sum_const,Finset.card_univ,hcard,one_nsmul]
 have he (p) : W.tensor ℂ (a p) = wire X ℂ p:=by
   have hcard : @Fintype.card W.E W.finE = 1 :=
     @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
   change (∏ _:W.E,wire X ℂ p) = _
   rw [Finset.prod_const,Finset.card_univ,hcard,pow_one]
 simpa only [hc,he] using W.supply.pull ha
lemma Supply.mul [Finite X] (h:Supply L T p) (k:Supply L T' q) :
   Supply L (fun x=>T x*T' x) (p+q) :=
 (h.tmul k).pull (L.local_id.prod L.local_id)
lemma supply_prod [Finite X] {I:Type*} {s:Finset I} {T:I → X → ℂ} {p:I → ℝ}
   (h : ∀ i ∈ s,Supply L (T i) (p i)) :
   Supply L (fun x => ∏ i ∈ s,T i x) (∑ i ∈ s,p i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using (L.pure_const (1:ℂ)).supply
 | @insert i s his ih =>
   simp only [Finset.prod_insert his,Finset.sum_insert his]
   exact (h i (by simp)).mul (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
lemma supply_tpi {I:Type} [Fintype I] {X:I → Type} [∀ i,Finite (X i)]
   {L : ∀ i,Layout S (X i)} {T : ∀ i,X i → ℂ} {p:I → ℝ}
   (h : ∀ i,Supply (L i) (T i) (p i)) :
   Supply (Layout.pi L) (tpi T) (∑ i,p i) :=
 supply_prod (fun i _=>(h i).pull (Layout.local_eval L i))
lemma Supply.tpow [Finite X] (h:Supply L T p) (n:ℕ) :
   Supply (L.pow n) (tpow T n) (n*p):=by
 simpa using supply_tpi (fun _:Fin n=>h)
lemma Supply.short (h:Supply L T p) : ShortSupply L T p 0 :=
 ⟨Unit,inferInstance,fun _=>T,by simp,fun _=>h,by simp⟩
namespace ShortSupply
lemma zero (L:Layout S X) (p r:ℝ) : ShortSupply L 0 p r :=
 ⟨Empty,inferInstance,Empty.elim,
   by simp only [Fintype.card_empty,Nat.cast_zero]; positivity,fun i=>i.elim,by simp⟩
lemma mono (h:ShortSupply L T p r) (hp:p ≤ q) (hr:r ≤ d) :
   ShortSupply L T q d:=by
 obtain ⟨I,inst,W,hc,hw,e⟩:=h
 exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
   fun i=>(hw i).mono hp,e⟩
lemma res [Finite X] (h:ShortSupply L T p r) (hr:L.Res T M U) :
   ShortSupply M U p r:=by
 let:=Fintype.ofFinite X
 rw [Layout.res_iff] at hr
 obtain ⟨f,hf,e⟩:=hr
 obtain ⟨I,inst,W,hI,hw,he⟩:=h
 refine ⟨I,inst,fun i y => ∑ x,W i x*f (x,y),hI,
   fun i=>(hw i).res (Layout.res_kernel (W i) hf), ?_⟩
 funext y
 simp only [e,he,Finset.sum_apply,Finset.sum_mul]
 rw [Finset.sum_comm]
lemma pull [Finite X] (h:ShortSupply L T p r)
   {f:Y → X} (hf:M.Local L f) : ShortSupply M (fun y=>T (f y)) p r :=
 h.res (Layout.res_pull T hf)
lemma tmul (h:ShortSupply L T p r) (k:ShortSupply M U q d) :
   ShortSupply (L.prod M) (tmul T U) (p+q) (r+d):=by
 obtain ⟨I,inst,V,hI,hv,rfl⟩:=h
 obtain ⟨J,inst',W,hJ,hw,rfl⟩:=k
 refine ⟨I × J,inferInstance,fun a=>Tensor.tmul (V a.1) (W a.2), ?_,
   fun a=>(hv a.1).tmul (hw a.2), ?_⟩
 · rw [Fintype.card_prod,Nat.cast_mul,Real.rpow_add (by norm_num:(0:ℝ)<2)]
   exact mul_le_mul hI hJ (by positivity) (by positivity)
 · funext a
   simp only [Fintype.sum_prod_type,tmul_apply,Finset.sum_apply]
   rw [Finset.sum_mul]
   simp only [Finset.mul_sum]
lemma mul [Finite X] (h:ShortSupply L T p r) (k:ShortSupply L T' q d) :
   ShortSupply L (fun x=>T x*T' x) (p+q) (r+d) :=
 (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
lemma Supply.tp [Finite X] (h:Supply L T p) : TP L T p :=
 fun ε hε=>Filter.Eventually.of_forall fun n =>
   (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
     (mul_nonneg hε.le (Nat.cast_nonneg n))
lemma Layout.Pure.tp [Finite X] (h:L.Pure T) : TP L T 0:=h.supply.tp
lemma Layout.At.tp [Finite X] {s:S} (h:L.At s T) : TP L T 0:=h.pure.tp
lemma tp_wire (s t:S) (X:Type) [Finite X] :
   TP (Layout.wire s t X) (wire X ℂ) (dist s t*bits X) :=
 (supply_wire ..).tp
namespace TP
lemma mono (h:TP L T p) (hp:p ≤ q) : TP L T q:=by
 intro ε hε
 filter_upwards [h ε hε] with n hn
 exact hn.mono (by gcongr) le_rfl
lemma congr (h:TP L T p) (e : ∀ x,T x = T' x) : TP L T' p:=funext e ▸ h
lemma of_forall_lt (h : ∀ q,p < q → TP L T q) : TP L T p:=by
 intro ε hε
 filter_upwards [h (p+ε/2) (by linarith) _ (half_pos hε)] with n hn
 exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
lemma zero (L:Layout S X) (p:ℝ) : TP L 0 p:=by
 intro ε _
 filter_upwards [Filter.eventually_gt_atTop 0] with n hn
 have e:tpow (0:X → ℂ) n = 0:=by funext x; simp [hn.ne']
 rw [e]
 exact ShortSupply.zero ..
lemma const (L:Layout S X) [Finite X] (c:ℂ) : TP L (fun _=>c) 0 :=
 (L.pure_const c).tp
lemma res [Finite X] (h:TP L T p) (hr:L.Res T M U) : TP M U p:=by
 intro ε hε
 filter_upwards [h ε hε] with n hn
 exact hn.res (hr.tpow n)
lemma pull [Finite X] (h:TP L T p) {f:Y → X} (hf:M.Local L f) :
   TP M (fun y=>T (f y)) p:=h.res (Layout.res_pull T hf)
lemma mul [Finite X] (h:TP L T p) (k:TP L T' q) :
   TP L (fun x=>T x*T' x) (p+q):=by
 intro ε hε
 filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with n hn kn
 have e:tpow (fun x=>T x*T' x) n = fun x=>tpow T n x*tpow T' n x:=by
   funext x; simp [Finset.prod_mul_distrib]
 rw [e]
 exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
lemma tmul [Finite X] [Finite Y] (h:TP L T p) (k:TP M U q) :
   TP (L.prod M) (tmul T U) (p+q) :=
 (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
lemma smul [Finite X] (h:TP L T p) (c:ℂ) : TP L (c • T) p :=
 ((const L c).mul h).mono (zero_add p).le
lemma prod [Finite X] {I:Type*} {s:Finset I} {T:I → X → ℂ} {p:I → ℝ}
   (h : ∀ i ∈ s,TP L (T i) (p i)) :
   TP L (fun x => ∏ i ∈ s,T i x) (∑ i ∈ s,p i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using const L 1
 | @insert i s his ih =>
   simp only [Finset.prod_insert his,Finset.sum_insert his]
   exact (h i (by simp)).mul (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
lemma tpi {I:Type} [Fintype I] {X:I → Type} [∀ i,Finite (X i)]
   {L : ∀ i,Layout S (X i)} {T : ∀ i,X i → ℂ} {p:I → ℝ}
   (h : ∀ i,TP (L i) (T i) (p i)) :
   TP (Layout.pi L) (tpi T) (∑ i,p i) :=
 prod (fun i _=>(h i).pull (Layout.local_eval L i))
lemma tpow [Finite X] (h:TP L T p) (n:ℕ) :
   TP (L.pow n) (tpow T n) (n*p):=by
 simpa using tpi (fun _:Fin n=>h)
lemma contract [Finite X] [Fintype Y] {V:X × Y → ℂ} (h:TP (L.prod M) V p) :
   TP L (fun x => ∑ y,V (x,y)) p :=
 h.res (L.res_contract M V)
end TP
namespace Width
variable {A B:Set S}
lemma mono (h:Width A p) (hp:p ≤ q) : Width A q where
 nonneg:=h.nonneg.trans hp
 tp f hf X:=(h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
lemma subset (h:Width A p) (hB:B ⊆ A) : Width B p where
 nonneg:=h.nonneg
 tp f hf X:=h.tp f (fun i=>hB (hf i)) X
end Width
lemma TP.sum_res [Finite X] [Finite Y] (h:TP L T p)
   {I:Type} [Fintype I] {U:I → Y → ℂ} {w:ℝ}
   (hw:Width (L.supp ∪ M.supp) w)
   (hr : ∀ i,L.Res T M (U i)) :
   TP M (fun y => ∑ i,U i y) (p+w*bits I):=by
 let s:=(L.finite_supp.union M.finite_supp).toFinset
 have he:(s:Set S) = L.supp ∪ M.supp:=by simp [s]
 have hw':=hw.tp (fun i:s=>(i:S))
   (by rw [← he]; exact fun i=>i.property) I
 exact (h.tmul hw').res
   (Layout.res_sum_shared s
     (by rw [he]; exact Set.subset_union_left)
     (by rw [he]; exact Set.subset_union_right) hr)
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor
variable {S X Y I:Type} [Dist S] {L:Layout S X} {T:X → ℂ}
variable {p q r d:ℝ}
namespace ShortSupply
lemma congr (h:ShortSupply L T p r) {U:X → ℂ} (e : ∀ x,T x = U x) :
   ShortSupply L U p r:=funext e ▸ h
lemma prod [Finite X] {I:Type*} {s:Finset I} {T:I → X → ℂ} {p r:I → ℝ}
   (h : ∀ i ∈ s,ShortSupply L (T i) (p i) (r i)) :
   ShortSupply L (fun x => ∏ i ∈ s,T i x) (∑ i ∈ s,p i) (∑ i ∈ s,r i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using (L.pure_const (1:ℂ)).supply.short
 | @insert i s his ih =>
   simp only [Finset.prod_insert his,Finset.sum_insert his]
   exact (h i (by simp)).mul (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
lemma sum [Fintype I] {T:I → X → ℂ}
   (h : ∀ i,ShortSupply L (T i) p r) :
   ShortSupply L (fun x => ∑ i,T i x) p (bits I+r):=by
 unfold ShortSupply at h
 choose J fin U hc hu he using h
 refine ⟨Σ i,J i,inferInstance,fun a=>U a.1 a.2, ?_,fun a=>hu a.1 a.2, ?_⟩
 · rw [Fintype.card_sigma,Nat.cast_sum,Real.rpow_add (by norm_num:(0:ℝ)<2)]
   calc
     _ ≤ ∑ _i:I,(2:ℝ)^r:=Finset.sum_le_sum (fun i _=>hc i)
     _ = (Fintype.card I:ℝ)*_:=by simp
     _ ≤ _:=mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
 · funext x
   simp only [Fintype.sum_sigma,he,Finset.sum_apply]
lemma format [Finite X] (L:Layout S X) (T:X → ℂ) :
   ShortSupply L T 0 (bits X):=by
 classical
 let:=Fintype.ofFinite X
 let U (i x:X):=T i*(if x = i then (1:ℂ) else 0)
 refine ⟨X,inferInstance,U,card_le_rpow_bits _, ?_, ?_⟩
 · exact fun i=>((L.pure_const (T i)).mul
     (Layout.pure_eq L.local_id (L.local_const L i))).supply
 · funext x; simp [U]
lemma pow_add [Finite X] {m n:ℕ}
   (h:ShortSupply (L.pow m) (tpow T m) p r)
   (k:ShortSupply (L.pow n) (tpow T n) q d) :
   ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d):=by
 have hf:(L.pow (m+n)).Local (L.pow m) (fun x i=>x (Fin.castAdd n i)) :=
   fun _ _ _ e i=>e _
 have hg:(L.pow (m+n)).Local (L.pow n) (fun x i=>x (Fin.natAdd m i)) :=
   fun _ _ _ e i=>e _
 exact ((h.pull hf).mul (k.pull hg)).congr
   (fun x=>(Fin.prod_univ_add (fun i=>T (x i))).symm)
lemma pow_mul [Finite X] {m n:ℕ}
   (h:ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
   ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r:=by
 have hf:(L.pow (m*n)).Local ((L.pow n).pow m)
     (fun x i j=>x (finProdFinEquiv (i,j))) :=
   fun _ _ _ e i j=>e _
 refine (h.pull hf).congr (fun x => ?_)
 simpa only [Fintype.prod_prod_type,tpow_apply] using
   (finProdFinEquiv.prod_comp (fun i=>T (x i)))
end ShortSupply
def Rate (L:Layout S X) (T:X → ℂ) (p r:ℝ) : Prop :=
 ∃ c:ℝ, ∀ n:ℕ,ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
lemma Rate.mono (h:Rate L T p r) (hp:p ≤ q) (hr:r ≤ d) :
   Rate L T q d:=by
 obtain ⟨c,h⟩:=h
 exact ⟨c,fun n=>(h n).mono (by gcongr) (by gcongr)⟩
lemma shortSupply_initial [Finite X] (L:Layout S X) (T:X → ℂ)
   (p r:ℝ) (n:ℕ) :
   ∃ c:ℝ,0 ≤ c ∧ ∀ i < n,
     ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c):=by
 induction n with
 | zero=>exact ⟨0,le_rfl,fun i hi=>by omega⟩
 | succ n ih =>
   obtain ⟨c,hc,h⟩:=ih
   let x := - (p*n)
   let y:=bits (Fin n → X) - r*n
   let z:=max c (max x y)
   have hcz:c ≤ z:=le_max_left ..
   refine ⟨z,hc.trans hcz,?_⟩
   intro i hi
   rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
   · exact (h i hi).mono (by gcongr) (by gcongr)
   · have hx:x ≤ z:=le_max_of_le_right (le_max_left ..)
     have hy:y ≤ z:=le_max_of_le_right (le_max_right ..)
     unfold x at hx
     unfold y at hy
     exact (ShortSupply.format ..).mono (by linarith) (by linarith)
lemma TP.rate [Finite X] (h:TP L T p) (ε:ℝ) (hε:0 < ε) :
   Rate L T (p+ε) ε:=by
 obtain ⟨n,hn⟩:=Filter.eventually_atTop.1 (h ε hε)
 obtain ⟨c,hc,h⟩:=shortSupply_initial L T (p+ε) ε n
 refine ⟨c,fun i => ?_⟩
 rcases lt_or_ge i n with hi|hi
 · exact h i hi
 · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
lemma TP.of_rate (h : ∀ ε:ℝ,0 < ε → Rate L T (p+ε) ε) : TP L T p:=by
 intro ε hε
 obtain ⟨c,h⟩:=h _ (half_pos hε)
 filter_upwards [tendsto_natCast_atTop_atTop (R:=ℝ)
     (Filter.eventually_ge_atTop (c/(ε/2)))] with n hn
 have hcn:c ≤ n*(ε/2):=(div_le_iff₀ (half_pos hε)).mp hn
 exact (h n).mono (by linarith) (by linarith)
lemma Rate.of_tpow [Finite X] {m:ℕ} (hm:0 < m)
   (h:Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
   Rate L T p r:=by
 obtain ⟨c,h⟩:=h
 obtain ⟨d,_,k⟩:=shortSupply_initial L T p r m
 refine ⟨c+d,?_⟩
 intro n
 obtain ⟨a,b,hb,rfl⟩ : ∃ a b,b < m ∧ n = a*m+b :=
   ⟨_,_,Nat.mod_lt n hm,(Nat.div_add_mod' n m).symm⟩
 push_cast
 exact ((h a).pow_mul.pow_add (k b hb)).mono
   (le_of_eq (by ring)) (le_of_eq (by ring))
lemma TP.of_tpow [Finite X] {m:ℕ} (hm:0 < m)
   (h:TP (L.pow m) (Tensor.tpow T m) (m*p)) : TP L T p:=by
 refine TP.of_rate (fun ε hε=>Rate.of_tpow hm ?_)
 exact (h.rate (ε*m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
lemma ShortSupply.word [Finite X] [Fintype I]
   {Tp:I → X → ℂ} {p r c:I → ℝ}
   (h : ∀ i (n:ℕ),
     ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n+c i) (r i*n+c i))
   {n:ℕ} (f:Fin n → I) :
   ShortSupply (L.pow n) (tpi fun j=>Tp (f j))
     ((∑ j,p (f j)) + ∑ i,c i) ((∑ j,r (f j)) + ∑ i,c i):=by
 classical
 let V (i:I) (x:Fin n → X) := ∏ j : {j // f j = i},Tp (f j.val) (x j)
 have hi (i:I) :
     ShortSupply (L.pow n) (V i)
       ((∑ j : {j // f j = i},p (f j.val))+c i)
       ((∑ j : {j // f j = i},r (f j.val))+c i):=by
   let m:=Fintype.card {j // f j = i}
   let e:Fin m ≃ {j // f j = i}:=(Fintype.equivFin _).symm
   have ha:(L.pow n).Local (L.pow m) (fun x j=>x (e j)) :=
     fun _ _ _ k j=>k _
   have hz (d:I → ℝ) : ∑ j : {j // f j = i},d (f j.val) = d i*m:=by
     simp [show ∀ j : {j // f j = i},f j.val = i from Subtype.property,m,mul_comm]
   rw [hz,hz]
   exact ((h i m).pull ha).congr (fun x =>
     Fintype.prod_equiv e _ _ (fun j=>by rw [(e j).property]))
 have z:=ShortSupply.prod (s:=Finset.univ) (fun i _=>hi i)
 rw [Finset.sum_add_distrib,Fintype.sum_fiberwise f (fun j=>p (f j)),
     Finset.sum_add_distrib,Fintype.sum_fiberwise f (fun j=>r (f j))] at z
 exact z.congr (fun x=>Fintype.prod_fiberwise f (fun j=>Tp (f j) (x j)))
lemma Rate.sum [Finite X] [Fintype I] {T:I → X → ℂ}
   (h : ∀ i,Rate L (T i) p r) :
   Rate L (fun x => ∑ i,T i x) p (bits I+r):=by
 unfold Rate at h
 obtain ⟨c,h⟩:=Classical.axiomOfChoice h
 refine ⟨∑ i,c i,fun n => ?_⟩
 have hw (f:Fin n → I) :
     ShortSupply (L.pow n) (tpi fun j=>T (f j)) (p*n + ∑ i,c i) (r*n + ∑ i,c i):=by
   simpa [mul_comm] using
     ShortSupply.word (p:=fun _=>p) (r:=fun _=>r) (c:=c) h f
 have hz:=ShortSupply.sum hw
 rw [bits_fun,Nat.card_fin] at hz
 exact (hz.mono le_rfl (le_of_eq (by ring))).congr
   (fun x=>(Fintype.prod_sum (fun j i=>T i (x j))).symm)
lemma tp_of_blocks [Finite X]
   (h : ∀ ε:ℝ,0 < ε →
     ∃ (n:ℕ) (I:Type) (_:Fintype I) (U:I → (Fin n → X) → ℂ),
       0 < n ∧ bits I ≤ ε*n ∧
       (∀ i,TP (L.pow n) (U i) ((p+ε)*n)) ∧
       (∀ x,tpow T n x = ∑ i,U i x)) :
   TP L T p:=by
 refine TP.of_rate (fun ε hε => ?_)
 obtain ⟨n,I,inst,U,hn,hI,hu,e⟩:=h _ (half_pos hε)
 refine Rate.of_tpow hn ?_
 rw [funext e]
 exact (Rate.sum (fun i=>(hu i).rate (ε/2*n) (by positivity))).mono
   (le_of_eq (by ring)) (by linarith)
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor
variable {I:Type} {n:ℕ}
def wordType (f:Fin n → I) (i:I) : Fin (n+1) :=
 ⟨Nat.card {j // f j = i},Nat.lt_succ_of_le (by
   simpa using Nat.card_le_card_of_injective
     (fun j : {j // f j = i}=>j.val) Subtype.val_injective)⟩
lemma perm_of_wordType_eq {f g:Fin n → I} (h:wordType f = wordType g) :
   ∃ e:Equiv.Perm (Fin n), ∀ j,g (e j) = f j:=by
 classical
 have hc (i:I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i}:=by
   simp only [← Nat.card_eq_fintype_card]
   exact congrArg Fin.val (congrFun h i)
 exact ⟨_,Equiv.ofFiberEquiv_map (fun i=>Fintype.equivOfCardEq (hc i))⟩
open Filter in
lemma eventually_poly_le (k:ℕ) {ε:ℝ} (hε:0 < ε) :
   ∀ᶠ n:ℕ in atTop,(↑(n+1:ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n):=by
 let r:=(2:ℝ)^ε
 have hr:1 < r:=Real.one_lt_rpow (by norm_num) hε
 have hr0:0 < r:=zero_lt_one.trans hr
 have he : ∀ᶠ m:ℕ in atTop,(m:ℝ)^k/r^m ≤ 1/r :=
   (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
     (ge_mem_nhds (by positivity))
 filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
 have h:=(div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
 rwa [pow_succ', ← mul_assoc,one_div,inv_mul_cancel₀ hr0.ne',one_mul,
      show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num:(0:ℝ) ≤ 2)] at h
open Filter in
lemma eventually_bits_types (I:Type) [Finite I] {ε:ℝ} (hε:0 < ε) :
   ∀ᶠ n:ℕ in atTop,bits (I → Fin (n+1)) ≤ ε*n:=by
 classical
 let:=Fintype.ofFinite I
 filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
 rw [bits_le_iff,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
 exact hn
lemma bits_wordType_fiber [Fintype I] (f:Fin n → I)
   (ℓ:I → ℝ) (hℓ : ∑ i,(2:ℝ)^(-ℓ i) ≤ 1) :
   bits {g // wordType g = wordType f} ≤ ∑ j,ℓ (f j):=by
 classical
 let len (g:Fin n → I) := ∑ j,ℓ (g j)
 let W (g:Fin n → I):=(2:ℝ)^(-len g)
 have hw : ∑ g,W g ≤ 1:=by
   calc
     _ = ∑ g:Fin n → I, ∏ j,(2:ℝ)^(-ℓ (g j)):=by
       simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num:(0:ℝ)<2),Finset.sum_neg_distrib]
     _ = (∑ i,(2:ℝ)^(-ℓ i))^n:=by
       simpa using (Fintype.prod_sum (fun (_:Fin n) i=>(2:ℝ)^(-ℓ i))).symm
     _ ≤ _:=pow_le_one₀ (Finset.sum_nonneg (fun _ _=>by positivity)) hℓ
 let weight (a:I → Fin (n+1)) := ∑ g : {g // wordType g = a},W g
 have ha:weight (wordType f) ≤ 1:=by
   have hsum : ∑ a,weight a ≤ 1 :=
     (Fintype.sum_fiberwise wordType W).trans_le hw
   have hnon (a) : 0 ≤ weight a :=
     Finset.sum_nonneg (fun _ _=>by unfold W; positivity)
   exact (Finset.single_le_sum (fun a _=>hnon a) (Finset.mem_univ _)).trans hsum
 have eq (g : {g // wordType g = wordType f}) : W g = W f:=by
   obtain ⟨e,he⟩:=perm_of_wordType_eq g.property
   have:len g = len f:=Fintype.sum_equiv e _ _ (fun j=>congrArg ℓ (he j).symm)
   simp only [W,this]
 simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
 dsimp only [W,len] at ha
 rw [Real.rpow_neg (by norm_num:(0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
 have:Nonempty {g // wordType g = wordType f}:=⟨⟨f,rfl⟩⟩
 rw [bits_le_iff]
 simpa using (div_le_iff₀ (by positivity)).mp ha
section
variable {S X:Type} {L:Layout S X}
lemma res_of_wordType_eq [Finite X] {f g:Fin n → I} (h:wordType f = wordType g)
   (L:Layout S X) (T:I → X → ℂ) :
   (L.pow n).Res (tpi fun j=>T (f j)) (L.pow n) (tpi fun j=>T (g j)):=by
 obtain ⟨e,he⟩:=perm_of_wordType_eq h
 have ha:(L.pow n).Local (L.pow n) (fun x j=>x (e j)):=fun _ _ _ h j=>h _
 have eq:(fun x=>tpi (fun j=>T (f j)) (fun j=>x (e j))) =
     tpi (fun j=>T (g j)):=by
   funext x
   exact Fintype.prod_equiv e _ _ (fun j=>by simp only [he])
 rw [← eq]
 exact Layout.res_pull _ ha
end
section
variable {S X:Type} [Dist S] {L:Layout S X}
variable [Finite X] {w p q:ℝ}
lemma tp_sum_length [Fintype I] {T:I → X → ℂ}
   (hw:Width L.supp w)
   (ℓ:I → ℝ) (hℓ : ∑ i,(2:ℝ)^(-ℓ i) ≤ 1)
   (h : ∀ i,TP L (T i) (p - w*ℓ i)) :
   TP L (fun x => ∑ i,T i x) p:=by
 classical
 apply tp_of_blocks
 intro ε hε
 obtain ⟨n,hn,hcard⟩ :=
   ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
 let U (f:Fin n → I):=tpi (fun j=>T (f j))
 let V (a:I → Fin (n+1)) (x:Fin n → X) :=
   ∑ f : {f // wordType f = a},U f x
 refine ⟨n,I → Fin (n+1),inferInstance,V,hn,hcard, ?_, ?_⟩
 · intro a
   rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
   · exact (TP.zero _ _).congr (fun x=>by simp [V])
   obtain ⟨⟨f,rfl⟩⟩:=hne
   have hu:=TP.tpi (fun j=>h (f j))
   have hw':Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
     hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
   have hv:=hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
     res_of_wordType_eq g.property.symm L T)
   refine hv.mono ?_
   simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                  mul_nonneg hε.le (Nat.cast_nonneg n)]
 · intro x
   exact (Fintype.prod_sum (fun j i=>T i (x j))).trans
     (Fintype.sum_fiberwise wordType (fun f=>U f x)).symm
lemma TP.sum [Fintype I] {T:I → X → ℂ}
   (hw:Width L.supp w) (h : ∀ i,TP L (T i) p) :
   TP L (fun x => ∑ i,T i x) (p+w*bits I):=by
 refine tp_sum_length hw (fun _=>bits I) ?_ (fun i=>(h i).mono (by linarith))
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   Real.rpow_neg (by norm_num:(0:ℝ) ≤ 2), ← div_eq_mul_inv]
 exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
end
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor.Flat
open Filter Topology
open scoped Classical
abbrev sh (s:Finset Plane) (I:Type):=Layout.shared (fun x:s=>x.val) I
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
lemma pull {f:Y → X} (hf:M.Local L f) (h : ∀ y,U y = T (f y)) : v.ρ M U ≤ v.ρ L T:=by
 rw [funext h]
 exact v.mono (Layout.res_pull _ hf)
lemma equiv (e:Y ≃ X) (hf:M.Local L e) (h : ∀ y,U y = T (e y)) : v.ρ M U = v.ρ L T :=
 le_antisymm (v.pull hf h) (v.pull hf.symm (fun x=>by rw [h,e.apply_symm_apply]))
lemma mul (L:Layout Plane X) (M:Layout Plane Y) (T U) :
   v.ρ (L.prod M) (tmul T U) = v.ρ L T*v.ρ M U:=by
 let A (i:Bool):=cond i X Y
 have fa (i) : Finite (A i):=by cases i <;> simp only [A,cond] <;> infer_instance
 have ne (i) : Nonempty (A i):=by cases i <;> simp only [A,cond] <;> infer_instance
 let l (i:Bool) : Layout Plane (A i):=Bool.rec M L i
 let t (i:Bool) : A i → ℂ:=Bool.rec U T i
 let e:(∀ i,A i) ≃ X × Y :=
   ⟨fun a=>(a true,a false),fun p i=>Bool.rec p.2 p.1 i,
     fun _=>funext (by rintro (_|_) <;> rfl),fun _=>rfl⟩
 rw [← v.equiv e (M:=Layout.pi l) (U:=tpi t),v.prod]
 · rw [Fintype.prod_bool]
 · exact fun _ _ _ h=>⟨h true,h false⟩
 · intro; rw [tpi_apply,Fintype.prod_bool]; rfl
lemma pow (L:Layout Plane X) (T) (n:ℕ) :
   v.ρ (L.pow n) (tpow T n) = v.ρ L T^n :=
 (v.prod _ _).trans (by simp)
lemma pure_le (h:M.Pure U) (hne:T ≠ 0) : v.ρ M U ≤ v.ρ L T:=by
 obtain ⟨x,hx⟩ : ∃ x,T x ≠ 0:=not_forall.mp (fun h=>hne (funext h))
 simpa only [← mul_assoc,mul_inv_cancel₀ hx,one_mul] using
   v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))
lemma one_le (L:Layout Plane X) (h:T ≠ 0) : 1 ≤ v.ρ L T:=by
 rw [← pow_zero (v.ρ L T), ← v.pow]
 exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x=>by simp)) h
lemma le_one (h:L.Pure T) : v.ρ L T ≤ 1:=by
 rw [← pow_zero (v.ρ L T), ← v.pow]
 apply v.pure_le h
 intro hz
 simpa using congrFun hz (Classical.arbitrary _)
lemma smul_le (L:Layout Plane X) (T) (c:ℂ) : v.ρ L (c • T) ≤ v.ρ L T:=by
 rw [show c • T = fun x=>T x*c from funext (fun x=>mul_comm ..)]
 exact v.mono (Layout.res_mul T (L.pure_const c))
def log (L:Layout Plane X) (T:X → ℂ):=Real.logb 2 (v.ρ L T)
lemma log_nn (L:Layout Plane X) (T:X → ℂ) : 0 ≤ v.log L T:=by
 by_cases h:T = 0
 · simp [log,h,v.zero]
 exact Real.logb_nonneg (by norm_num) (v.one_le L h)
lemma rpow_log (L:Layout Plane X) (h:T ≠ 0) : (2:ℝ)^v.log L T = v.ρ L T :=
 Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))
def shPrice (s:Finset Plane) (I:Type):=v.log (sh s I) (shared _ _ ℂ)
def overhead (s:Finset Plane):=v.shPrice s Bool
lemma overhead_nn (s:Finset Plane) : 0 ≤ v.overhead s:=v.log_nn ..
lemma shared_ne (J I:Type) [Nonempty I] : shared J I ℂ ≠ 0:=fun h=>by
 simpa [shared] using congrFun h (fun _=>Classical.arbitrary I)
lemma sh_pow (s:Finset Plane) (I:Type) [Finite I] [Nonempty I] (n:ℕ) :
   v.shPrice s (Fin n → I) = n*v.shPrice s I:=by
 unfold shPrice log
 rw [← Real.logb_pow, ← v.pow]
 refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t=>congrFun (h j t) i) ?_)
 intro y
 simp [shared,Finset.prod_boole,funext_iff]
 exact if_congr ⟨fun h i a b c d=>h a b c d i,fun h a b c d i=>h i a b c d⟩ rfl rfl
lemma sh_mono (s:Finset Plane) (h:bits X ≤ bits Y) :
   v.shPrice s X ≤ v.shPrice s Y:=by
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite Y
 rw [bits_le_iff,rpow_bits,Nat.cast_le] at h
 obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le h
 refine Real.logb_le_logb_of_le (by norm_num)
   (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
   (v.pull (f:=fun a i=>e (a i)) (fun _ _ _ h i t=>congrArg e (h i t)) ?_)
 simp [shared]
lemma sh_eq (s:Finset Plane) (I:Type) [Finite I] [Nonempty I] :
   v.shPrice s I = v.overhead s*bits I:=by
 by_contra hx
 have hp:=abs_pos.mpr (sub_ne_zero.mpr hx)
 obtain ⟨n,hn⟩:=exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s*bits I|)
 rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n), ← abs_mul] at hn
 let m := ⌊n*bits I⌋₊
 have lo:(m:ℝ) ≤ n*bits I :=
   Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
 have hi:n*bits I ≤ m+1:=(Nat.lt_floor_add_one _).le
 have h1:m*v.overhead s ≤ n*v.shPrice s I:=by
   rw [overhead, ← v.sh_pow, ← v.sh_pow]
   apply v.sh_mono
   simpa [bits_fun]
 have h2:n*v.shPrice s I ≤ ↑(m+1:ℕ)*v.overhead s:=by
   rw [overhead, ← v.sh_pow, ← v.sh_pow]
   apply v.sh_mono
   simpa [bits_fun]
 push_cast at h2
 apply hn.not_ge
 rw [abs_le]
 constructor <;> linarith only [h1,h2,mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
   mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]
lemma sh_eq_exp (s:Finset Plane) (I:Type) [Finite I] [Nonempty I] :
   v.ρ (sh s I) (shared _ _ ℂ) = 2^(v.overhead s*bits I):=by
 rw [← v.sh_eq]
 exact (v.rpow_log _ (shared_ne _ _)).symm
lemma le_of_slow (I:Type) [Finite I] {x y c:ℝ} (hy:0 ≤ y) (hc:0 ≤ c)
   (h : ∀ n:ℕ,x^n ≤ y^n*2^(c*bits (I → Fin (n+1)))) : x ≤ y:=by
 have lim:Tendsto (fun ε:ℝ=>y*(2:ℝ)^(c*ε)) (𝓝[>] 0)
     (𝓝 (y*(2:ℝ)^(c*(0:ℝ)))) :=
   tendsto_const_nhds.mul (tendsto_const_nhds.rpow
     (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
 rw [mul_zero,Real.rpow_zero,mul_one] at lim
 apply ge_of_tendsto lim
 filter_upwards [self_mem_nhdsWithin] with ε hε
 obtain ⟨n,hn,he⟩:=((eventually_gt_atTop 0).and
   (eventually_bits_types I (show 0 < ε from hε))).exists
 refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
 rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num:(0:ℝ) ≤ 2),mul_assoc]
 gcongr
 norm_num
variable {I:Type} [Fintype I] {n:ℕ}
abbrev fiber (f:Fin n → I) := {g // wordType g = wordType f}
abbrev word (t:I → X → ℂ) (f:Fin n → I):=tpi (fun j=>t (f j))
def weight (s:Finset Plane) (L:Layout Plane X) (t:I → X → ℂ) (f:Fin n → I) :=
 v.ρ (L.pow n) (word t f)*2^(v.overhead s*bits (fiber f))
end
section
variable {X Y:Type} [Finite Y] [Nonempty Y]
 {L:Layout Plane X} {M:Layout Plane Y} {T:X → ℂ} {U:Y → ℂ}
variable {I:Type} [Fintype I] {n:ℕ}
lemma pow_words (t:I → X → ℂ) (n:ℕ) :
   tpow (∑ i,t i) n = ∑ f,word t f:=by
 funext x
 simp [word,Fintype.prod_sum]
end
section
variable {X Y:Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
 {L:Layout Plane X} {M:Layout Plane Y} {T:X → ℂ} {U:Y → ℂ}
variable {I:Type} [Fintype I] {n:ℕ}
lemma le_of_weight (hL:L.supp ⊆ s) (t:I → X → ℂ) {B:ℝ} (hB:0 ≤ B)
   (h : ∀ n (f:Fin n → I),v.weight s L t f ≤ B^n) :
   v.ρ L (∑ i,t i) ≤ B:=by
 obtain ⟨c,hc,weak⟩:=v.weak s
 refine le_of_slow I hB hc fun n => ?_
 rw [← v.pow,pow_words, ← Fintype.sum_fiberwise wordType]
 have hL':=(L.supp_pow n).trans hL
 obtain ⟨a,ha⟩:=weak _ hL' (fun a => ∑ f : {f // wordType f = a},word t f.val)
 refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
 rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
 · simpa only [Fintype.sum_empty,v.zero] using pow_nonneg hB n
 obtain ⟨⟨f,rfl⟩⟩:=hne
 have:Nonempty (fiber f):=⟨⟨f,rfl⟩⟩
 refine le_trans ?_ (h n f)
 rw [weight, ← v.sh_eq_exp, ← v.mul]
 apply v.mono
 simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
   (fun g:fiber f=>res_of_wordType_eq g.property.symm L t)
lemma sum [Nonempty I] (hL:L.supp ⊆ s) (t:I → X → ℂ) :
   ∃ i,v.ρ L (∑ i,t i) ≤ v.ρ L (t i)*2^(v.overhead s*bits I):=by
 obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ (fun i=>v.ρ L (t i))
   Finset.univ_nonempty
 refine ⟨i,v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
 rw [weight,mul_pow]
 refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
 · refine (v.prod _ _).trans_le ((Finset.prod_le_prod
     (fun _ _=>v.nonneg ..) (fun j _=>hi (f j) (Finset.mem_univ _))).trans_eq ?_)
   simp
 · rw [← Real.rpow_mul_natCast (by norm_num:(0:ℝ) ≤ 2),mul_assoc]
   apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
   refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
   have:Nonempty (fiber f):=⟨⟨f,rfl⟩⟩
   have h:bits (fiber f) ≤ bits (Fin n → I):=by
     rw [bits_le_iff,rpow_bits,Nat.cast_le]
     exact Fintype.card_subtype_le _
   simpa [bits_fun,mul_comm] using h
def group (L:Layout Plane X) (t:I → X → ℂ) (p:ℝ) (a:I → Fin (n+1)) : ℝ :=
 ∑ f : {f // wordType f = a},v.ρ (L.pow n) (word t f)^p
lemma group_nn (t:I → X → ℂ) (p:ℝ) (a:I → Fin (n+1)) : 0 ≤ v.group L t p a :=
 Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (v.nonneg ..) _)
lemma group_eq (t:I → X → ℂ) (f:Fin n → I) (hd:0 < v.overhead s) :
   v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f^(v.overhead s)⁻¹:=by
 have:Nonempty (fiber f):=⟨⟨f,rfl⟩⟩
 rw [weight,Real.mul_rpow (v.nonneg ..) (by positivity),
   mul_comm (v.overhead s),Real.rpow_mul (by norm_num:(0:ℝ) ≤ 2),
   Real.rpow_rpow_inv (by positivity) hd.ne',rpow_bits,mul_comm, ← nsmul_eq_mul,
   ← Finset.card_univ, ← Finset.sum_const]
 exact Finset.sum_congr rfl (fun g _=>congrArg (· ^ (v.overhead s)⁻¹)
   (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
     (v.mono (res_of_wordType_eq g.property L t))))
lemma pow_sum (t:I → X → ℂ) (p:ℝ) (n:ℕ) :
   (∑ i,v.ρ L (t i)^p)^n = ∑ a:I → Fin (n+1),v.group L t p a:=by
 unfold group
 rw [Fintype.sum_fiberwise wordType (fun f=>v.ρ (L.pow n) (word t f)^p)]
 have h (f:Fin n → I) : ∏ j,v.ρ L (t (f j))^p = v.ρ (L.pow n) (word t f)^p :=
   (Real.finsetProd_rpow _ _ (fun _ _=>v.nonneg ..) p).trans
     (congrArg (· ^ p) (v.prod _ _).symm)
 rw [Finset.sum_congr rfl (fun f _=>(h f).symm), ← Fintype.prod_sum (fun (_:Fin n) i=>v.ρ L (t i)^p)]
 simp
lemma pow_rpow_comm {x:ℝ} (hx:0 ≤ x) (n:ℕ) (p:ℝ) :
   (x^p)^n = (x^n)^p:=by
 rw [← Real.rpow_mul_natCast hx,mul_comm,Real.rpow_natCast_mul hx]
lemma sum_le (hL:L.supp ⊆ s) (t:I → X → ℂ) (hd:0 < v.overhead s) :
   v.ρ L (∑ i,t i)^(v.overhead s)⁻¹ ≤ ∑ i,v.ρ L (t i)^(v.overhead s)⁻¹:=by
 have hh:0 ≤ ∑ i,v.ρ L (t i)^(v.overhead s)⁻¹ :=
   Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (v.nonneg ..) _)
 rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
   Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
 refine v.le_of_weight hL t (by positivity) (fun n f => ?_)
 have hw:0 ≤ v.weight s L t f:=mul_nonneg (v.nonneg ..) (by positivity)
 rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd,v.pow_sum]
 exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
   (fun a _=>v.group_nn (L:=L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le
def Block (s:Finset Plane) (L:Layout Plane X) (t:I → X → ℂ) : Prop :=
 ∀ a ∈ s, ∀ i j x y,L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j
end
section
variable {X Y:Type} [Finite X]
 {L:Layout Plane X} {M:Layout Plane Y} {T:X → ℂ} {U:Y → ℂ}
variable {I:Type} [Fintype I] {n:ℕ}
lemma Block.extract {t:I → X → ℂ} (ht:Block s L t) (hs:s.Nonempty)
   (hL:L.supp ⊆ s) (hM:M.supp ⊆ s)
   {J:Type} (e:J → I) (he:Function.Injective e) (h : ∀ j,L.Res (t (e j)) M U) :
   L.Res (∑ i,t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)):=by
 let:=Fintype.ofFinite X
 simp only [Layout.res_iff] at h ⊢
 choose F hF hU using h
 choose g hg hprod using fun j=>(hF j).factor_nonempty s hs
   ((L.supp_prod M).trans (Set.union_subset hL hM))
 let P (a:s) (x:X) (j:J) := ∃ z,L.rel a x z ∧ t (e j) z ≠ 0
 let k (a:s) (p:X × Y × (s → J)) :=
   if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1,p.2.1) else 0
 refine ⟨fun p => ∏ a,k a p,Layout.pure_prod (fun a _=>Layout.At.pure (s:=a.val) ?_), ?_⟩
 · intro p q r
   dsimp only [k]
   rw [r.2.2 a rfl]
   exact if_congr (exists_congr (fun z=>and_congr_left (fun _ =>
     ⟨L.trans (L.symm r.1),L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1,r.2.1⟩) rfl
 rintro ⟨y,f⟩
 let b:s:=⟨hs.choose,hs.choose_spec⟩
 rw [tmul_apply,hU (f b) y,Finset.sum_mul]
 refine Finset.sum_congr rfl fun x _ => ?_
 have zero (i) (a:s) (hi:i ≠ e (f a)) : t i x * ∏ c,k c (x,y,f) = 0:=by
   refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
   apply Finset.prod_eq_zero (Finset.mem_univ a)
   refine if_neg ?_
   rintro ⟨z,r,hz⟩
   exact hi (ht _ a.property _ _ _ _ r hx hz)
 rw [Finset.sum_apply,Finset.sum_mul,Finset.sum_eq_single (e (f b))
   (fun i _ hi=>zero i b hi) (by simp)]
 unfold shared
 split
 · rename_i hf
   rw [mul_one]
   by_cases hx:t (e (f b)) x = 0
   · simp [hx]
   rw [hprod,Finset.prod_subtype s (p:=(· ∈ s)) (fun _=>Iff.rfl)]
   refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
   dsimp only [k]
   have heq:f a = f b:=hf a b
   rw [if_pos (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x,L.refl _ _,hx⟩)),heq]
 · rename_i hf
   obtain ⟨a,ha⟩ : ∃ a,f b ≠ f a:=not_forall.mp (fun h=>hf (fun i j=>(h i).symm.trans (h j)))
   rw [mul_zero,zero _ a (he.ne ha)]
end
section
variable {X Y:Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
 {L:Layout Plane X} {M:Layout Plane Y} {T:X → ℂ} {U:Y → ℂ}
variable {I:Type} [Fintype I] {n:ℕ}
lemma weight_le {t:I → X → ℂ} (ht:Block s L t) (hs:s.Nonempty)
   (hL:L.supp ⊆ s) (f:Fin n → I) :
   v.weight s L t f ≤ v.ρ L (∑ i,t i)^n:=by
 have:Nonempty (fiber f):=⟨⟨f,rfl⟩⟩
 rw [← v.pow,pow_words,weight, ← v.sh_eq_exp, ← v.mul]
 have hL':=(L.supp_pow n).trans hL
 refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
   (fun g=>res_of_wordType_eq g.property L t))
 intro a ha i j x y r hx hy
 simp only [word,tpi_apply,Ne,Finset.prod_eq_zero_iff,not_exists,Finset.mem_univ,
   true_and] at hx hy
 exact funext (fun k=>ht a ha _ _ _ _ (r k) (hx k) (hy k))
lemma direct {t:I → X → ℂ} (ht:Block s L t) (hs:s.Nonempty)
   (hL:L.supp ⊆ s) (hd:0 < v.overhead s) :
   v.ρ L (∑ i,t i)^(v.overhead s)⁻¹ = ∑ i,v.ρ L (t i)^(v.overhead s)⁻¹:=by
 have hy:0 ≤ v.ρ L (∑ i,t i)^(v.overhead s)⁻¹ :=
   Real.rpow_nonneg (v.nonneg ..) _
 refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
 rw [v.pow_sum,one_mul,rpow_bits,mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
 refine Finset.sum_le_sum (fun a _ => ?_)
 rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f,rfl⟩⟩
 · rw [group,Fintype.sum_empty]
   positivity
 rw [v.group_eq _ _ hd,pow_rpow_comm (v.nonneg ..)]
 exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
   (by positivity)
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
   ∃ f,L.Local M f ∧ ∀ y,U y = ∑ x,T x*(if f x = y then 1 else 0):=by
 obtain ⟨f,hf,e⟩:=h
 exact ⟨f,hf,fun y=>by simpa using (e (fun z=>if z = y then 1 else 0)).symm⟩
lemma res (h:Push L T M U) : L.Res T M U:=by
 obtain ⟨_,hf,e⟩:=h.formula
 rw [Layout.res_iff]
 exact ⟨_,Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M),e⟩
lemma sh_drop (h:t ⊆ s) (ht:t.Nonempty) :
   Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K):=by
 have:=ht.to_subtype
 have:=(ht.mono h).to_subtype
 refine ⟨fun x i=>x ⟨_,h i.property⟩,fun _ _ _ r i e=>r _ e,fun g => ?_⟩
 rw [Layout.sum_shared_mul (fun x:s → I=>g (fun i=>x ⟨_,h i.property⟩)),Layout.sum_shared_mul]
lemma wire_mul (g:I × I → K) : ∑ x,wire I K x*g x = ∑ i,g (i,i):=by
 simp [Fintype.sum_prod_type,wire]
lemma sh_wire (ha:a ∈ s) (hb:b ∈ s) :
   Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K):=by
 have:Nonempty (↥s):=⟨⟨a,ha⟩⟩
 refine ⟨fun x=>(x ⟨_,ha⟩,x ⟨_,hb⟩),fun _ _ _ r=>⟨r ⟨_,ha⟩,r ⟨_,hb⟩⟩,fun g => ?_⟩
 rw [Layout.sum_shared_mul (fun x:s → I=>g (x ⟨_,ha⟩,x ⟨_,hb⟩)),wire_mul]
lemma wire_sh (a b:Plane) :
   Push (Layout.wire a b I) (wire I K) (sh {a,b} I) (shared _ _ K):=by
 refine ⟨fun x i=>if i.val = a then x.1 else x.2, ?_,fun g => ?_⟩
 · intro z x y r i e
   have h:i.val = a ∨ i.val = b:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using i.property
   dsimp only
   split
   · exact r.1 (e.trans ‹_›)
   · exact r.2 (e.trans (h.resolve_left ‹_›))
 · have:Nonempty (↥({a,b} : Finset Plane)):=⟨⟨a,by simp⟩⟩
   rw [wire_mul (fun x=>g (fun i=>if i.val = a then x.1 else x.2)),Layout.sum_shared_mul]
   simp
end Push
end
namespace Profile
variable (v:Profile) {s t:Finset Plane}
lemma overhead_subsingleton (hs:s.card ≤ 1) : v.overhead s = 0:=by
 have:Subsingleton (↥s):=Fintype.card_le_one_iff_subsingleton.mp (by simpa)
 have hp:(sh s Bool).Pure (shared _ _ ℂ) :=
   ((sh s Bool).pure_const 1).congr (fun x=>(if_pos
     (show ∀ i j,x i = x j from fun i j=>congrArg x (Subsingleton.elim _ _))).symm)
 unfold overhead shPrice log
 rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)),Real.logb_one]
lemma wire_eq (a b:Plane) (I:Type) [Finite I] [Nonempty I] :
   v.ρ (Layout.wire a b I) (wire I ℂ) = 2^(v.overhead {a,b} * bits I):=by
 let:=Fintype.ofFinite I
 rw [← v.sh_eq_exp]
 exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)
def Good:Prop := ∀ a b,v.overhead {a,b} ≤ dist a b
def Tight:Prop := ∀ a b,v.overhead {a,b} = dist a b
lemma bound_sum {X I:Type} [Finite X] [Nonempty X] {L:Layout Plane X}
   (hL:L.supp ⊆ s) [Fintype I] {T:I → X → ℂ} {p:ℝ} (h : ∀ i,v.ρ L (T i) ≤ 2^p) :
   v.ρ L (∑ i,T i) ≤ 2^(p+v.overhead s*bits I):=by
 rcases isEmpty_or_nonempty I with he|hne
 · rw [Fintype.sum_empty,v.zero]
   positivity
 rw [Real.rpow_add (by norm_num:(0:ℝ)<2)]
 obtain ⟨i,hi⟩:=v.sum hL T
 exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))
variable {v} {X:Type} [Finite X] [Nonempty X] {L:Layout Plane X} {T:X → ℂ} {p:ℝ}
lemma Tight.good (h:v.Tight) : v.Good:=fun a b=>(h a b).le
lemma Good.supply (hv:v.Good) (h:Supply L T p) : v.ρ L T ≤ 2^p:=by
 obtain ⟨W,hc,hr⟩:=h
 refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
 rw [Wires.layout,Wires.tensor,Wires.cost,v.prod,Real.rpow_sum_of_pos (by norm_num:(0:ℝ)<2)]
 refine Finset.prod_le_prod (fun _ _=>v.nonneg ..) fun i _ => ?_
 rw [v.wire_eq]
 exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
   (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))
lemma le_exp_of_forall {x:ℝ} (h : ∀ ε:ℝ,0 < ε → x ≤ 2^(p+ε)) : x ≤ 2^p:=by
 rcases le_or_gt x 0 with hx|hx
 · exact hx.trans (by positivity)
 simp only [← Real.logb_le_iff_le_rpow (by norm_num:(1:ℝ)<2) hx] at h ⊢
 exact le_of_forall_pos_le_add h
lemma Good.tp (hv:v.Good) (h:TP L T p) : v.ρ L T ≤ 2^p:=by
 let s:=L.finite_supp.toFinset
 have sub:L.supp ⊆ s:=by simp [s]
 have hnn:=v.overhead_nn s
 refine le_exp_of_forall fun ε hε => ?_
 obtain ⟨n,hn,I,_,U,hc,hU,he⟩:=((eventually_gt_atTop 0).and
   (h (ε/(1+v.overhead s)) (by positivity))).exists
 apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
 rw [← v.pow,he]
 rcases isEmpty_or_nonempty I with he|hne
 · rw [Fintype.sum_empty,v.zero]
   positivity
 refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i=>hv.supply (hU i))).trans ?_
 rw [← Real.rpow_mul_natCast (by norm_num:(0:ℝ)≤2)]
 refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
   (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
 field_simp
 ring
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
   v.log (L.map fun i=>a • p i+b • q i) T ≤
     a*v.log (L.map p) T+b*v.log (L.map q) T
variable {X:Type}
lemma logρ_eq (v:Profile) (A:Layout Plane X) (T) :
   Real.log (v.ρ A T) = v.log A T*Real.log 2 :=
 (div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne').symm
lemma Conic.log_smul_direct {v:Profile} (hv:Conic v)
   {S X:Type} [Finite X] [Nonempty X]
   (L:Layout S X) (T:X → ℂ) (p:S → Plane) {a:ℝ} (ha:0 < a) :
   v.log (L.map fun i=>a • p i) T = a*v.log (L.map p) T:=by
 have bound (q:S → Plane) {b:ℝ} (hb:0 ≤ b) :
     v.log (L.map fun i=>b • q i) T ≤ b*v.log (L.map q) T:=by
   simpa only [zero_smul,add_zero,zero_mul] using hv L T q q hb (le_refl 0)
 refine le_antisymm (bound p ha.le) ((le_inv_mul_iff₀ ha).mp ?_)
 simpa only [inv_smul_smul₀ ha.ne'] using
   bound (fun i=>a • p i) (inv_nonneg.mpr ha.le)
end OAI.Transcendence.PeriodRelations.Score
namespace OAI.Transcendence.Schanuel.TensorHeight
open Tensor Tensor.Flat
def HeightObstruction:Prop :=
   ∃ v:Profile,v.Tight ∧ PeriodRelations.Score.Conic v ∧ ThermalPrice.Height v
end OAI.Transcendence.Schanuel.TensorHeight
namespace OAI.Transcendence
variable {K ι:Type*} [Field K]
def zcl (S:Set (ι → K)) : Set (ι → K) :=
 {x | ∀ p:MvPolynomial ι K,(∀ y ∈ S,MvPolynomial.eval y p = 0) →
   MvPolynomial.eval x p = 0}
lemma subset_zcl (S:Set (ι → K)) : S ⊆ zcl S :=
 fun x hx _ hp ↦ hp x hx
lemma mapsTo_zcl_of_polynomial {κ:Type*}
   (f:κ → MvPolynomial ι K) {S:Set (ι → K)} {T:Set (κ → K)}
   (hf:Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
   Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
     (zcl T):=by
 intro x hx p hp
 change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
 rw [MvPolynomial.eval_assoc]
 apply hx
 intro y hy
 rw [← MvPolynomial.eval_assoc]
 exact hp _ (hf hy)
lemma polynomialCurve_zero_mem_zcl [Infinite K]
   (c:ι → Polynomial K) {S:Set (ι → K)}
   (hc : ∀ t:K,t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
   (fun i ↦ (c i).eval 0) ∈ zcl S:=by
 intro p hp
 let f:Polynomial K:=p.eval₂ Polynomial.C c
 have heval (t:K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p:=by
   have hC:(Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K:=by ext; simp
   rw [show f = p.eval₂ Polynomial.C c from rfl,MvPolynomial.polynomial_eval_eval₂,hC,
     MvPolynomial.eval₂_id]
 have hf:f = 0:=by
   apply Polynomial.eq_zero_of_infinite_isRoot
   apply (Set.finite_singleton (0:K)).infinite_compl.mono
   intro t ht
   exact (heval t).trans (hp _ (hc t ht))
 rw [← heval,hf,Polynomial.eval_zero]
end OAI.Transcendence
namespace OAI.Transcendence
section
variable {K:Type*} [Field K]
lemma zcl_submodule {κ:Type*} [Fintype κ] (U:Submodule K (κ → K)) :
   zcl (U:Set (κ → K)) = U:=by
 classical
 apply Set.Subset.antisymm _ (subset_zcl _)
 intro x hx
 apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
 intro f hf
 let e (i:κ) : κ → K:=fun j ↦ if i = j then 1 else 0
 let p:MvPolynomial κ K := ∑ i,MvPolynomial.C (f (e i))*MvPolynomial.X i
 have hp (y:κ → K) : MvPolynomial.eval y p = f y:=by
   have hy : ∑ i,y i • e i = y:=by
     ext j
     simp [e,Finset.sum_apply,Pi.smul_apply,mul_ite]
   simpa [p,mul_comm] using congrArg f hy
 rw [← hp x]
 apply hx p
 intro y hy
 rw [hp]
 exact (Submodule.mem_dualAnnihilator f).mp hf y hy
end
namespace Tensor
variable {ι K:Type} [Field K]
lemma tpow_mem_span_of_zcl [Fintype ι] {S:Set (ι → K)}
   {x:ι → K} (hx:x ∈ zcl S) (n:ℕ) :
   tpow x n ∈ Submodule.span K ((fun y=>tpow y n) '' S):=by
 classical
 let f (w:Fin n → ι) : MvPolynomial ι K := ∏ j,MvPolynomial.X (w j)
 let U:=Submodule.span K ((fun y=>tpow y n) '' S)
 have heval (y:ι → K) (w:Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w:=by
   simp [f,tpow]
 have hm:Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U:Set _):=by
   intro y hy
   simp only [heval]
   exact Submodule.subset_span ⟨y,hy,rfl⟩
 have hh:=mapsTo_zcl_of_polynomial f hm hx
 simp only [zcl_submodule,heval] at hh
 exact hh
end Tensor
end OAI.Transcendence
namespace OAI.Transcendence.Tensor
variable {I K:Type} {n:ℕ}
def IsSymmetric (T:(Fin n → I) → K) : Prop :=
 ∀ (σ:Equiv.Perm (Fin n)) (w:Fin n → I),T (w ∘ σ) = T w
lemma isSymmetric_tpow [CommMonoid K] (x:I → K) (n:ℕ) :
   IsSymmetric (tpow x n) :=
 fun σ w=>Equiv.prod_comp σ (x ∘ w)
lemma IsSymmetric.factor [Nonempty K] {T:(Fin n → I) → K} (hT:IsSymmetric T) :
   ∃ f,T = f ∘ wordType:=by
 apply (Function.factorsThrough_iff T).mp
 intro w w' h
 obtain ⟨σ,hσ⟩:=perm_of_wordType_eq h
 have:w = w' ∘ σ:=(funext hσ).symm
 rw [this]
 exact hT σ w'
section Linear
variable [Field K]
def symmetricSpace (I K:Type) (n:ℕ) [Field K] :
   Submodule K ((Fin n → I) → K) where
 carrier := {T | IsSymmetric T}
 zero_mem' _ _:=rfl
 add_mem' hf hg σ w:=congrArg₂ (· + ·) (hf σ w) (hg σ w)
 smul_mem' c _ hf σ w:=congrArg (c • ·) (hf σ w)
lemma span_le_symmetricSpace {A:Set ((Fin n → I) → K)} (hA : ∀ T ∈ A,IsSymmetric T) :
   Submodule.span K A ≤ symmetricSpace I K n :=
 Submodule.span_le.mpr fun T=>hA T
lemma finrank_symmetricSpace_le [Finite I] :
   Module.finrank K (symmetricSpace I K n) ≤ (n+1)^Nat.card I:=by
 let L:=LinearMap.funLeft K K (@wordType I n)
 have h:symmetricSpace I K n ≤ LinearMap.range L:=by
   intro T hT
   obtain ⟨f,rfl⟩:=IsSymmetric.factor hT
   exact ⟨f,rfl⟩
 apply (Submodule.finrank_mono h).trans
 apply L.finrank_range_le.trans
 classical
 let:=Fintype.ofFinite I
 simp [Nat.card_eq_fintype_card]
lemma compress_span [Finite I] {A:Set ((Fin n → I) → K)}
   (hA : ∀ T ∈ A,IsSymmetric T) {U} (hU:U ∈ Submodule.span K A) :
   ∃ (k:ℕ) (T:Fin k → (Fin n → I) → K) (c:Fin k → K),
     k ≤ (n+1)^Nat.card I ∧ (∀ i,T i ∈ A) ∧ U = ∑ i,c i • T i:=by
 obtain ⟨T,hT,h, -⟩:=Submodule.exists_fun_fin_finrank_span_eq K A
 obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K (v:=T) (x:=U)).mp (h.symm ▸ hU)
 refine ⟨_,T,c, ?_,hT,hc.symm⟩
 exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
end Linear
open Filter
variable [Finite I]
lemma eventually_compress [Field K] {ε:ℝ} (hε:0 < ε) :
   ∀ᶠ n:ℕ in atTop, ∀ (A:Set ((Fin n → I) → K)),
     (∀ T ∈ A,IsSymmetric T) → ∀ U ∈ Submodule.span K A,
     ∃ (k:ℕ) (T:Fin k → (Fin n → I) → K) (c:Fin k → K),
       bits (Fin k) ≤ ε*n ∧ (∀ i,T i ∈ A) ∧ U = ∑ i,c i • T i:=by
 filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
 intro A hA U hU
 obtain ⟨k,T,c,hk,hT,heq⟩:=compress_span hA hU
 refine ⟨k,T,c, ?_,hT,heq⟩
 rcases isEmpty_or_nonempty (Fin k) with h | h
 · rw [bits_subsingleton]
   positivity
 · rw [bits_le_iff,Fintype.card_fin]
   apply le_trans _ hn
   exact_mod_cast hk
variable {S:Type} [Dist S]
lemma TP.of_mem_zcl {L:Layout S I} {p:ℝ}
   {A:Set (I → ℂ)} (hA : ∀ T ∈ A,TP L T p)
   {U} (hU:U ∈ zcl A) :
   TP L U p:=by
 let:=Fintype.ofFinite I
 apply tp_of_blocks
 intro ε hε
 obtain ⟨n,hn,h⟩ :=
   ((eventually_gt_atTop 0).and (eventually_compress (I:=I) (K:=ℂ) hε)).exists
 obtain ⟨k,T,c,hk,hT,heq⟩ :=
   h _ (by rintro _ ⟨x, -,rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
 refine ⟨n,Fin k,inferInstance,fun i=>c i • T i,hn,hk, ?_, ?_⟩
 · intro i
   obtain ⟨x,hx,he⟩:=hT i
   beta_reduce
   rw [← he]
   refine (((hA x hx).tpow n).smul (c i)).mono ?_
   rw [mul_comm]
   gcongr
   exact le_add_of_nonneg_right hε.le
 · intro x
   rw [heq,Finset.sum_apply]
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor
variable {S X Y I J:Type}
variable [PseudoMetricSpace S]
open scoped Classical
lemma TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
   {f:I → S} {g:J → S} {p:ℝ}
   (h:TP (Layout.shared f X) (shared I X ℂ) p) (hs:Set.range g ⊆ Set.range f) :
   TP (Layout.shared g X) (shared J X ℂ) p:=by
 let:=Fintype.ofFinite X
 let:=Fintype.ofFinite I
 choose j hj using fun k=>hs (Set.mem_range_self (f:=g) k)
 let:=Fintype.ofFinite J
 have:Nonempty I:=Nonempty.map j inferInstance
 have hf:((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
     (fun a k=>a.1 (j k)) :=
   fun _ _ _ e k t=>e.1 (j k) (t.trans (hj k).symm)
 apply h.res
 rw [Layout.res_iff]
 refine ⟨_,Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
 intro y
 rw [Layout.sum_shared_mul]
 simpa using Layout.sum_shared_mul
   (fun z:J → X=>if z = y then (1:ℂ) else 0)
lemma TP.shared_of_injective [Finite I] [Finite Y] {f:I → S} {p:ℝ}
   (h:TP (Layout.shared f Y) (shared I Y ℂ) p) (e:X ↪ Y) :
   TP (Layout.shared f X) (shared I X ℂ) p:=by
 have hf:(Layout.shared f X).Local (Layout.shared f Y) (fun a i=>e (a i)) :=
   fun _ _ _ g i t=>congrArg _ (g i t)
 exact (h.pull hf).congr (by intro; simp [shared])
lemma TP.shared_of_block [Finite I] [Finite X] {f:I → S} {p:ℝ} {m:ℕ} (hm:0 < m)
   (h:TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
   TP (Layout.shared f X) (shared I X ℂ) p:=by
 have hf:((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
     (fun a i j=>a j i) :=
   fun _ _ _ g i t=>funext fun j=>g j i t
 refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
 simp only [shared,tpow_apply,funext_iff]
 rw [Finset.prod_boole]
 congr 1
 simp only [Finset.mem_univ,forall_const]
 grind
lemma width_range [Finite I] {f:I → S} {p:ℝ} (hp:0 ≤ p)
   (h : ∀ X:Type, [Finite X] →
     TP (Layout.shared f X) (shared I X ℂ) (p*bits X)) :
   Width (Set.range f) p where
 nonneg:=hp
 tp {J} _ g hg X _:=by
   rcases isEmpty_or_nonempty J with e|e
   · exact ((TP.const _ 1).congr (by simp [shared])).mono
       (mul_nonneg hp (bits_nonneg X))
   · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
lemma TP.initial [Finite X] {L:Layout S X} (T:X → ℂ) (e:X → ℤ)
   (he : ∀ x,T x ≠ 0 → 0 ≤ e x) {p:ℝ}
   (h : ∀ z:ℂ,z ≠ 0 → TP L (fun x=>T x*z^e x) p) :
   TP L (fun x=>if e x = 0 then T x else 0) p:=by
 let A := {u | TP L u p}
 let c (x:X):=Polynomial.C (T x)*Polynomial.X^(e x).toNat
 have H:TP L (fun x=>(c x).eval 0) p:=by
   apply TP.of_mem_zcl (A:=A) (fun _ a=>a) (polynomialCurve_zero_mem_zcl c _)
   intro z hz
   apply (h z hz).congr
   intro x
   simp only [c,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
   by_cases hx:T x = 0
   · simp [hx]
   rw [← zpow_natCast,Int.toNat_of_nonneg (he x hx)]
 refine H.congr (fun x => ?_)
 simp only [c,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
 by_cases hx:T x = 0
 · simp [hx]
 split
 · rename_i h0; simp [h0]
 · have:=he x hx
   rw [zero_pow (by omega),mul_zero]
namespace SharingCycle
variable {n q:ℕ}
abbrev Label (q:ℕ):=Fin q × Fin q
def atTime (x:Label q) (i:ℕ) : ℕ:=x.1.val+i*x.2.val
abbrev Track (n q:ℕ):=Fin ((n+2)*q)
def packet (i:Fin n) (x:Label q) : Track n q :=
 ⟨atTime x (i.val+1),by
   unfold atTime
   calc
     _ < q+(n+1)*q:=Nat.add_lt_add_of_lt_of_le x.1.isLt
       (Nat.mul_le_mul (by omega) x.2.isLt.le)
     _ = _:=by ring⟩
abbrev Scene (n q:ℕ):=Fin (n+1) → Label q
def valid (x:Scene n q) : Prop :=
 (x (Fin.last n)).2 = (x 0).2 ∧
 ∀ i:Fin n,packet i (x i.castSucc) = packet i (x i.succ)
lemma valid.sum {x:Scene n q} (h:valid x) :
   ∑ i,((x i).2.val:ℤ) =
     atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0:ℤ):=by
 let u (i:Fin (n+1)) : ℤ:=atTime (x i) i.val
 let v (i:Fin (n+1)) : ℤ:=atTime (x i) (i.val+1)
 have link (i:Fin n) : v i.castSucc = u i.succ :=
   congrArg (fun a:Track n q=>(a.val:ℤ)) (h.2 i)
 have vel (i:Fin (n+1)) : ((x i).2.val:ℤ) = v i - u i:=by
   unfold v u atTime
   push_cast
   ring
 change _ = v (Fin.last n) - u 0
 simp_rw [vel]
 rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc v,Fin.sum_univ_succ u]
 simp_rw [link]
 ring
def energy (x:Scene n q) : ℤ :=
 (∑ i,((x i).2.val:ℤ)^2) +
   (2*(x 0).2.val*(atTime (x 0) 0:ℤ)+(n+1:ℤ)*((x 0).2.val:ℤ)^2) +
   (-2*(x (Fin.last n)).2.val*(atTime (x (Fin.last n)) (n+1) : ℤ))
lemma valid.energy_eq {x:Scene n q} (h:valid x) :
   energy x = ∑ i,(((x i).2.val:ℤ) - (x 0).2.val)^2:=by
 simp_rw [sub_sq]
 rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,
   ← Finset.sum_mul, ← Finset.mul_sum,h.sum,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 unfold energy
 rw [h.1]
 push_cast
 ring
lemma valid.nonneg {x:Scene n q} (h:valid x) : 0 ≤ energy x:=by
 rw [h.energy_eq]
 exact Finset.sum_nonneg fun _ _=>sq_nonneg _
lemma zero_iff (x:Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j,x i = x j:=by
 constructor
 · rintro ⟨e,h⟩
   have vel (i) : (x i).2 = (x 0).2:=by
     rw [h.energy_eq,Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sq_nonneg _)] at e
     have:=e i (Finset.mem_univ _)
     rw [sq_eq_zero_iff,sub_eq_zero] at this
     exact Fin.ext (by exact_mod_cast this)
   have eq (i:Fin n) : x i.castSucc = x i.succ:=by
     have hs:=congrArg Fin.val (h.2 i)
     simp only [packet,atTime] at hs
     rw [vel i.castSucc,vel i.succ] at hs
     exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
       ((vel _).trans (vel _).symm)
   have eq0 (i) : x 0 = x i :=
     Fin.induction rfl (fun i e=>e.trans (eq i)) i
   exact fun i j=>(eq0 _).symm.trans (eq0 _)
 · intro g
   have h:valid x :=
     ⟨congrArg _ (g ..),fun i=>congrArg _ (g ..)⟩
   refine ⟨?_,h⟩
   rw [h.energy_eq]
   exact Finset.sum_eq_zero fun i _=>by rw [g i 0]; simp
variable (f:Fin (n+1) → S)
lemma site (a:Label q → ℂ) (i:Fin (n+1)) :
   TP (Layout.shared f (Label q)) (fun x=>a (x i)) 0:=by
 apply Layout.At.tp (s:=f i)
 exact fun _ _ h=>congrArg _ (h i rfl)
lemma edge {A:Type} [Finite A] [DecidableEq A] (a:Label q → A) (i j:Fin (n+1)) :
   TP (Layout.shared f (Label q)) (fun x=>if a (x i) = a (x j) then 1 else 0)
     (dist (f i) (f j)*bits A):=by
 have hf:(Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
     (fun x=>(a (x i),a (x j))) :=
   fun _ _ _ h=>⟨fun t=>congrArg a (h i t),fun t=>congrArg a (h j t)⟩
 refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
 by_cases g:a (x i) = a (x j) <;> simp [wire,g]
def path:ℝ := ∑ i:Fin n,dist (f i.castSucc) (f i.succ)
lemma price_mask :
   TP (Layout.shared f (Label q)) (fun x=>if valid x then 1 else 0)
     (dist (f (Fin.last n)) (f 0)*bits (Fin q)+path f*bits (Track n q)):=by
 rw [path,Finset.sum_mul]
 refine ((edge f Prod.snd (Fin.last n) 0).mul
   (TP.prod (fun i _=>edge f (packet i) i.castSucc i.succ))).congr ?_
 intro x
 rw [Finset.prod_boole]
 by_cases e:(x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
lemma price_weight {z:ℂ} (hz:z ≠ 0) :
   TP (Layout.shared f (Label q)) (fun x=>z^energy x) 0:=by
 have core (s:Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
     (fun x=>z ^ ∑ i ∈ s,((x i).2.val:ℤ)^2) 0:=by
   induction s using Finset.induction_on with
   | empty =>
     simp only [Finset.sum_empty,zpow_zero]
     exact TP.const _ _
   | @insert i s hi ih =>
     simp only [Finset.sum_insert hi,zpow_add₀ hz]
     simpa using (site f (fun a=>z^(a.2.val:ℤ)^2) i).mul ih
 have first:=site f (q:=q)
   (fun a=>z^(2*a.2.val*(atTime a 0:ℤ)+(n+1:ℤ)*(a.2.val:ℤ)^2)) 0
 have last:=site f (q:=q)
   (fun a=>z^(-2*a.2.val*(atTime a (n+1) : ℤ))) (Fin.last n)
 simpa only [energy,zpow_add₀ hz,add_zero] using ((core Finset.univ).mul first).mul last
lemma price :
   TP (Layout.shared f (Label q)) (shared _ _ _)
     (dist (f (Fin.last n)) (f 0)*bits (Fin q)+path f*bits (Track n q)):=by
 refine (TP.initial (L:=Layout.shared f (Label q))
   (fun x=>if valid x then 1 else 0) energy ?_ ?_).congr ?_
 · simpa using (fun x h=>valid.nonneg (x:=x) h)
 · intro z hz
   simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
 · intro x
   simp [shared, ← zero_iff,ite_and]
end SharingCycle
variable {n:ℕ}
def semiPerim (f:Fin (n+1) → S) : ℝ :=
 ((∑ i:Fin n,dist (f i.castSucc) (f i.succ))+dist (f (Fin.last n)) (f 0))/2
lemma semiPerim_nonneg (f:Fin (n+1) → S) : 0 ≤ semiPerim f :=
 div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _=>dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
lemma width_polygon (f:Fin (n+1) → S) : Width (Set.range f) (semiPerim f):=by
 refine width_range (semiPerim_nonneg f) ?_
 intro X _
 rcases isEmpty_or_nonempty X with he|hne
 · exact (TP.zero _ _).congr (fun x=>isEmptyElim (x 0))
 refine TP.of_forall_lt ?_
 intro p hp
 let d:=path f*bits (Fin (n+2))
 let e:=p - semiPerim f*bits X
 have he:0 < e:=sub_pos.mpr hp
 obtain ⟨k,hk⟩:=exists_nat_gt (max (d/(2*e)) 0)
 have hk0:0 < k:=Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
 have hd:d ≤ k*(2*e):=(div_le_iff₀ (by positivity:0 < 2*e)).mp
   ((le_max_left (d/(2*e)) _).trans hk.le)
 let q:=Nat.card (Fin k → X)
 have hbits:bits (Fin q) = k*bits X:=by
   rw [← bits_congr (Finite.equivFin (Fin k → X)),bits_fun,Nat.card_fin]
 have htrack:bits (Track n q) = bits (Fin (n+2))+k*bits X:=by
   have hq:0 < q:=Nat.card_pos
   have:NeZero q:=⟨hq.ne'⟩
   exact (bits_congr (finProdFinEquiv.symm)).trans
     ((bits_prod _ _).trans (by rw [hbits]))
 refine TP.shared_of_block (m:=k+k) (by omega) ?_
 have eq:Nat.card (Fin (k+k) → X) = Nat.card (Label q):=by
   simp [Label,q,Nat.card_fun,pow_add]
 obtain ⟨g⟩:=Finite.card_eq.mp eq
 refine ((price f).shared_of_injective g.toEmbedding).mono ?_
 rw [hbits,htrack]
 push_cast
 unfold d e semiPerim path at hd
 unfold path
 linarith only [hd]
lemma width_triangle (a b c:S) :
   Width ({a,b,c} : Set S) (perim3 a b c):=by
 refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
 · simp [Set.insert_subset_iff]
 · simp [semiPerim,perim3,Fin.sum_univ_succ]
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor.Flat
open Filter
open scoped Classical
namespace Cap
lemma tp_zero_sum {X G:Type} [AddCommGroup G] [Fintype G]
   {L:Layout Plane X} {a b c:Plane} {f g h:X → G}
   (ha:L.At a f) (hb:L.At b g) (hc:L.At c h) :
   TP L (fun x=>if f x+g x+h x = 0 then 1 else 0) (perim3 a b c*bits G):=by
 let M:=Layout.triple a b c G
 have sub:M.supp ⊆ ({a,b,c} : Set Plane) :=
   (Layout.supp_prod _ _).trans (Set.union_subset
     ((Layout.supp_atom _ _).trans (by simp))
     ((Layout.supp_prod _ _).trans (Set.union_subset
       ((Layout.supp_atom _ _).trans (by simp))
       ((Layout.supp_atom _ _).trans (by simp)))))
 let t (ψ:AddChar G ℂ) (x:G × G × G):=ψ (x.1+x.2.1+x.2.2)
 have ht (ψ) : TP M (t ψ) 0:=by
   have h₁:M.At a (fun x=>ψ x.1):=fun _ _ r=>congrArg ψ (r.1 rfl)
   have h₂:M.At b (fun x=>ψ x.2.1):=fun _ _ r=>congrArg ψ (r.2.1 rfl)
   have h₃:M.At c (fun x=>ψ x.2.2):=fun _ _ r=>congrArg ψ (r.2.2 rfl)
   exact (((h₁.pure.mul h₂.pure).mul h₃.pure).congr (fun x=>by
     simp only [t,AddChar.map_add_eq_mul])).tp
 have wt:=(TP.sum ((Tensor.width_triangle a b c).subset sub) ht).smul (Fintype.card G:ℂ)⁻¹
 rw [zero_add,show bits (AddChar G ℂ) = bits G by rw [bits_eq,bits_eq,AddChar.card_eq]] at wt
 have hl:L.Local M (fun x=>(f x,g x,h x)) :=
   ha.local_atom.prod (hb.local_atom.prod hc.local_atom)
 refine (wt.pull hl).congr (fun x => ?_)
 simp [t,AddChar.sum_apply_eq_ite]
structure Mask (a b c:Plane) (I:Type) (p:ℝ) where
 test:I → I → I → I → I → Prop
 diag (h u v g) : test h u h v g ↔ g = h ∧ u = v
 tp {X:Type} {L:Layout Plane X} {h₁ u h₂ v g:X → I}
     (hh₁:L.At a h₁) (hu:L.At a u)
     (hh₂:L.At b h₂) (hv:L.At b v)
     (hg:L.At c g) :
   TP L (fun x=>if test (h₁ x) (u x) (h₂ x) (v x) (g x) then 1 else 0) p
namespace Code
abbrev Vec (k m:ℕ):=Fin k → Fin m
abbrev Group' (k m:ℕ) :=
 (Fin k → ZMod (4*m)) × ZMod (k*m^2+1)
variable {k m:ℕ}
def entry (x:Vec k m) (i:Fin k) : ℤ:=x i
lemma bounds (x:Vec k m) (i:Fin k) :
   0 ≤ entry x i ∧ entry x i < m:=by
 unfold entry
 omega
def left (h u:Vec k m) : Group' k m :=
 (fun i => ↑(-entry h i - entry u i),
   ↑(∑ i,(-(entry h i)^2 - 2*entry h i*entry u i) : ℤ))
def right (h v:Vec k m) : Group' k m :=
 (fun i => ↑(entry v i), ↑(∑ i,2*entry h i*entry v i))
def top (g:Vec k m) : Group' k m :=
 (fun i => ↑(entry g i), ↑(∑ i,(entry g i)^2))
lemma diag (h u v g:Vec k m) :
   left h u+right h v+top g = 0 ↔ g = h ∧ u = v:=by
 unfold left right top
 rw [Prod.ext_iff]
 simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
   funext_iff,Pi.add_apply,Pi.zero_apply, ← Int.cast_add,
   ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]
 constructor
 · rintro ⟨lin,quad⟩
   have e (i) : -entry h i - entry u i+entry v i+entry g i = 0:=by
     apply abs_eq_zero.mp
     refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
     have:=bounds h i
     have:=bounds u i
     have:=bounds v i
     have:=bounds g i
     rw [abs_lt]
     omega
   have eq (i) : -(entry h i)^2 - 2*entry h i*entry u i +
       2*entry h i*entry v i+(entry g i)^2 = (entry g i - entry h i)^2:=by
     linear_combination 2*entry h i*e i
   simp only [eq] at quad
   have eq0 : ∑ i,(entry g i - entry h i)^2 = 0:=by
     refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) ?_ quad
     have b (i) : (entry g i - entry h i)^2 ≤ (m:ℤ)^2:=by
       rw [← sq_abs]
       apply pow_le_pow_left₀ (abs_nonneg _)
       have:=bounds g i
       have:=bounds h i
       rw [abs_le]
       omega
     refine (Finset.sum_le_sum (fun i _=>b i)).trans_lt ?_
     simp
   rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>sq_nonneg _)] at eq0
   constructor <;> intro i
   all_goals
     have hg:=eq0 _ (Finset.mem_univ i)
     rw [sq_eq_zero_iff] at hg
     have hl:=e i
     unfold entry at hg hl
     omega
 · rintro ⟨h1,h2⟩
   rw [funext h1,funext h2]
   ring_nf
   simp
lemma exists_mask (a b c:Plane) [NeZero m] {I:Type} (e:I ↪ Vec k m)
   {p:ℝ} (hp:perim3 a b c*bits (Group' k m) ≤ p) :
   Nonempty (Mask a b c I p):=by
 refine ⟨{ test:=fun h u h' v g=>left (e h) (e u)+right (e h') (e v)+top (e g) = 0
           diag:=fun h u v g=>by simp [diag]
           tp := ?_ }⟩
 intro X L h u h' v g hh hu hh' hv hg
 have hl:L.At a (fun x=>left (e (h x)) (e (u x))) :=
   fun x y r=>by dsimp; rw [hh x y r,hu x y r]
 have hr:L.At b (fun x=>right (e (h' x)) (e (v x))) :=
   fun x y r=>by dsimp; rw [hh' x y r,hv x y r]
 exact (tp_zero_sum hl hr (hg.then_apply (fun z=>top (e z)))).mono hp
lemma bits_group [NeZero m] : bits (Group' k m) ≤
   Real.logb 2 (4^k*(k+1:ℝ))+((k:ℝ)+2)*Real.logb 2 m:=by
 have hm:1 ≤ (m:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
 have hmp:(0:ℝ) < m:=by positivity
 rw [bits_eq,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,ZMod.card,
   ← show ↑(k+2:ℕ) = (k:ℝ)+2 by simp, ← Real.logb_pow]
 push_cast
 rw [← Real.logb_mul (by positivity) (by positivity)]
 refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
 rw [pow_add,mul_pow]
 have h:=one_le_pow₀ hm (n:=2)
 refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) ?_
 exact le_of_eq (by ring)
end Code
lemma eventually_mask (a b c:Plane) (I:Type) [Finite I] [Nonempty I]
   {ε:ℝ} (he:0 < ε) :
   ∀ᶠ n:ℕ in atTop,Nonempty (Mask a b c (Fin n → I) ((perim3 a b c*bits I+ε)*n)):=by
 let:=Fintype.ofFinite I
 let d:=Fintype.card I
 have hd:0 < d:=Fintype.card_pos
 let w:=perim3 a b c
 have hw:0 ≤ w:=by unfold w perim3; positivity
 have hb:=bits_nonneg I
 obtain ⟨k,hk⟩:=exists_nat_gt (4*w*bits I/ε)
 have hkp:0 < k:=Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
 let C:=Real.logb 2 (4^k*(k+1:ℝ))
 filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
   (eventually_ge_atTop (2*w*(C+(k+2:ℝ)*bits I)/ε))] with n hn
 let m:=d^(n/k+1)
 have:NeZero m:=⟨(pow_pos hd _).ne'⟩
 obtain ⟨e⟩ : Nonempty ((Fin n → I) ↪ Code.Vec k m):=by
   apply Function.Embedding.nonempty_of_card_le
   unfold Code.Vec
   rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
   unfold m
   rw [← pow_mul,add_mul,one_mul]
   exact Nat.pow_le_pow_right hd (Nat.lt_div_mul_add hkp).le
 apply Code.exists_mask a b c e
 refine (mul_le_mul_of_nonneg_left Code.bits_group hw).trans ?_
 have hm:Real.logb 2 m = (↑(n/k:ℕ)+1)*bits I:=by
   unfold m d
   rw [Nat.cast_pow,Real.logb_pow,bits_eq,Nat.cast_add,Nat.cast_one]
 rw [hm]
 change w*(C+_) ≤ (w*bits I+ε)*n
 have hn' : ↑(n/k:ℕ)*(k:ℝ) ≤ n:=by exact_mod_cast Nat.div_mul_le_self n k
 linarith only [(div_le_iff₀ he).mp hn,
   mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hk).le (Nat.cast_nonneg (n/k)),
   mul_le_mul_of_nonneg_right hn' he.le,
   mul_le_mul_of_nonneg_right hn' (mul_nonneg hw hb)]
end Cap
end OAI.Transcendence.Tensor.Flat
namespace OAI.Transcendence.Tensor
inductive IsTarget : {X:Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
 | wire (a b:Plane) (A:Type) [Finite A] [Nonempty A] :
     IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b*bits A)
 | triple (a b c:Plane) (A:Type) [Finite A] [Nonempty A] :
     IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c*bits A)
 | prod {X Z:Type} {L:Layout Plane X} {M:Layout Plane Z}
     {T:X → ℂ} {U:Z → ℂ} {p q:ℝ}
     (hT:IsTarget L T p) (hU:IsTarget M U q) :
     IsTarget (L.prod M) (tmul T U) (p+q)
 | pi {I:Type} [Fintype I] {X:I → Type} {L : ∀ i,Layout Plane (X i)}
     {T : ∀ i,X i → ℂ} {w:I → ℝ}
     (h : ∀ i,IsTarget (L i) (T i) (w i)) :
     IsTarget (Layout.pi L) (tpi T) (∑ i,w i)
 | reindex {X Z:Type} {L:Layout Plane X} {M:Layout Plane Z}
     {T:X → ℂ} {U:Z → ℂ} {w:ℝ}
     (h:IsTarget L T w) (e:Z ≃ X)
     (he : ∀ s x y,M.rel s x y ↔ L.rel s (e x) (e y))
     (hU : ∀ z,U z = T (e z)) :
     IsTarget M U w
end OAI.Transcendence.Tensor
namespace OAI.Transcendence.Tensor.Flat
open Filter
open scoped Classical
structure Reso where
 X:Type
 [fin:Fintype X]
 [ne:Nonempty X]
 L:Layout Plane X
 T:X → ℂ
instance inst_Reso_fin:type_of% @Reso.fin := @Reso.fin
instance inst_Reso_ne:type_of% @Reso.ne := @Reso.ne
namespace Reso
variable {A B C:Reso} {p q b c:ℝ} {J:Type} [Fintype J] [DecidableEq J]
def mul (A B:Reso) : Reso where
 X:=A.X × B.X
 L:=A.L.prod B.L
 T:=tmul A.T B.T
def pi (f:J → Reso) : Reso where
 X := ∀ i,(f i).X
 L:=Layout.pi (fun i=>(f i).L)
 T:=tpi (fun i=>(f i).T)
abbrev pow (A:Reso) (n:ℕ):=pi fun _:Fin n=>A
def price (v:Profile) (A:Reso):=v.ρ A.L A.T
abbrev ints:=(Int.castRingHom ℂ).range
structure Relay (A B:Reso) (p b:ℝ) where
 k:A.X × B.X → ℂ
 int (z) : k z ∈ ints
 budget:TP (A.L.prod B.L) k p
 amp (x) : ∑ y, ‖k (x,y)‖ ≤ 2^b
 send (y) : ∑ x,A.T x*k (x,y) = B.T y
abbrev Gives (A B:Reso) (p b:ℝ):=Nonempty (Relay A B p b)
namespace Gives
lemma mono (h:A.Gives B p b) (hp:p ≤ q) (hb:b ≤ c) : A.Gives B q c :=
 ⟨⟨_,h.some.int,h.some.budget.mono hp,fun x=>(h.some.amp x).trans
   (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),h.some.send⟩⟩
lemma push (h:Push A.L A.T B.L B.T) : A.Gives B 0 0:=by
 obtain ⟨f,hf,e⟩:=h.formula
 refine ⟨⟨_, ?_,(Layout.pure_eq (hf.comp (A.L.local_fst B.L)) (A.L.local_snd B.L)).tp,
   ?_,fun y=>(e y).symm⟩⟩
 · intro z; split <;> simp
 · intro x; simp [apply_ite norm]
lemma equiv (e:A.X ≃ B.X) (he:A.L.Local B.L e) (eq : ∀ x,A.T x = B.T (e x)) :
   A.Gives B 0 0 ∧ B.Gives A 0 0 :=
 ⟨push ⟨e,he,fun g=>Fintype.sum_equiv e _ _ (fun x=>by rw [eq])⟩,
  push ⟨e.symm,he.symm,fun g=>Fintype.sum_equiv e.symm _ _ (fun y=>by rw [eq (e.symm y),e.apply_symm_apply])⟩⟩
lemma refl (A:Reso) : A.Gives A 0 0:=push ⟨id,A.L.local_id,fun _=>rfl⟩
lemma price_le (h:A.Gives B p b) {v:Profile} (hv:v.Good) :
   B.price v ≤ A.price v*2^p:=by
 obtain ⟨r⟩:=h
 unfold price
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.tp r.budget) (v.nonneg ..))
 rw [← v.mul]
 apply v.mono
 have hs:(B.L.prod A.L).Local (A.L.prod (A.L.prod B.L))
     (fun z=>(z.2,z.2,z.1)):=fun _ _ _ e=>⟨e.2,e.2,e.1⟩
 simpa only [mul_one,tmul_apply,r.send] using Layout.res_pull_contract (tmul A.T r.k) hs
   ((B.L.prod A.L).pure_const 1)
lemma sum_amp (r:Relay A B p b) (f:A.X → ℂ) :
   ∑ y, ‖∑ x,f x*r.k (x,y)‖ ≤ (∑ x, ‖f x‖)*2^b:=by
 refine (Finset.sum_le_sum (fun _ _=>norm_sum_le ..)).trans ?_
 rw [Finset.sum_comm,Finset.sum_mul]
 refine Finset.sum_le_sum (fun x _ => ?_)
 simp only [norm_mul, ← Finset.mul_sum]
 exact mul_le_mul_of_nonneg_left (r.amp x) (norm_nonneg _)
lemma trans (h:A.Gives B p b) (g:B.Gives C q c) :
   A.Gives C (p+q) (b+c):=by
 obtain ⟨r⟩:=h
 obtain ⟨s⟩:=g
 refine ⟨⟨fun z => ∑ y,r.k (z.1,y)*s.k (y,z.2),fun z=>sum_mem fun _ _ =>
   mul_mem (r.int _) (s.int _), ?_,fun x => ?_,fun z => ?_⟩⟩
 · have he:((A.L.prod C.L).prod B.L).Local ((A.L.prod B.L).prod (B.L.prod C.L))
       (fun x=>((x.1.1,x.2),x.2,x.1.2)) :=
     fun _ _ _ e=>⟨⟨e.1.1,e.2⟩,e.2,e.1.2⟩
   exact ((r.budget.tmul s.budget).pull he).contract
 · rw [Real.rpow_add (by norm_num:(0:ℝ)<2)]
   exact (sum_amp s (fun y=>r.k (x,y))).trans
     (mul_le_mul_of_nonneg_right (r.amp x) (by positivity))
 · simp only [Finset.mul_sum]
   rw [Finset.sum_comm]
   simp_rw [← mul_assoc, ← Finset.sum_mul,r.send,s.send]
lemma pre (h:B.Gives C p b) (g:A.Gives B 0 0) : A.Gives C p b:=by
 simpa using g.trans h
lemma post (h:A.Gives B p b) (g:B.Gives C 0 0) : A.Gives C p b:=by
 simpa using h.trans g
lemma mul {D:Reso} (h:A.Gives B p b) (g:C.Gives D q c) :
   (A.mul C).Gives (B.mul D) (p+q) (b+c):=by
 obtain ⟨r⟩:=h
 obtain ⟨s⟩:=g
 have he:((A.L.prod C.L).prod (B.L.prod D.L)).Local ((A.L.prod B.L).prod (C.L.prod D.L))
     (fun x=>((x.1.1,x.2.1),x.1.2,x.2.2)) :=
   fun _ _ _ e=>⟨⟨e.1.1,e.2.1⟩,e.1.2,e.2.2⟩
 unfold Reso.mul
 refine ⟨⟨_,fun _=>mul_mem (r.int _) (s.int _),(r.budget.tmul s.budget).pull he,
   fun x => ?_,fun z => ?_⟩⟩
 · simp only [Fintype.sum_prod_type,norm_mul, ← Finset.mul_sum,
     ← Finset.sum_mul,Real.rpow_add (by norm_num:(0:ℝ)<2)]
   exact mul_le_mul (r.amp _) (s.amp _) (by positivity) (by positivity)
 · simp only [Fintype.sum_prod_type,tmul_apply, ← r.send, ← s.send]
   rw [Finset.sum_mul_sum]
   exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>mul_mul_mul_comm ..
lemma carry (h:A.Gives B p b) (C:Reso) : (A.mul C).Gives (B.mul C) p b:=by
 simpa using h.mul (refl C)
lemma pi {f g:J → Reso} {P S:J → ℝ}
   (h : ∀ i,(f i).Gives (g i) (P i) (S i)) :
   (Reso.pi f).Gives (Reso.pi g) (∑ i,P i) (∑ i,S i):=by
 let r i:=(h i).some
 have he:((Reso.pi f).L.prod (Reso.pi g).L).Local
     (Layout.pi (fun i=>(f i).L.prod (g i).L)) (fun x i=>(x.1 i,x.2 i)) :=
   fun _ _ _ e i=>⟨e.1 i,e.2 i⟩
 unfold Reso.pi at *
 refine ⟨⟨_, ?_,(TP.tpi (fun i=>(r i).budget)).pull he,fun x => ?_,fun z => ?_⟩⟩
 · exact fun _=>prod_mem fun i _=>(r i).int _
 · simp only [tpi_apply,norm_prod,Real.rpow_sum_of_pos (by norm_num:(0:ℝ)<2)]
   rw [← Fintype.prod_sum (fun i y => ‖(r i).k (x i,y)‖)]
   exact Finset.prod_le_prod (fun _ _=>by positivity) fun i _=>(r i).amp _
 · simp only [tpi_apply, ← Finset.prod_mul_distrib]
   rw [← Fintype.prod_sum (fun i x=>(f i).T x*(r i).k (x,z i))]
   exact Finset.prod_congr rfl fun i _=>(r i).send _
lemma pow0 (h:A.Gives B 0 0) (n:ℕ) : (A.pow n).Gives (B.pow n) 0 0:=by
 simpa using pi (fun _:Fin n=>h)
lemma fold_mul (A B:Reso) (n:ℕ) :
   ((A.pow n).mul (B.pow n)).Gives ((A.mul B).pow n) 0 0:=by
 refine (equiv (A:=(A.mul B).pow n) (B:=(A.pow n).mul (B.pow n))
   (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e=>⟨fun i=>(e i).1,fun i=>(e i).2⟩) ?_).2
 exact fun x=>Finset.prod_mul_distrib (s:=Finset.univ)
   (f:=fun i=>A.T (x i).1) (g:=fun i=>B.T (x i).2)
end Gives
def Done (A:Reso) (p:ℝ) : Prop :=
 IsTarget A.L A.T p ∧ ∀ v:Profile,v.Tight → A.price v = 2^p
def Ready (A:Reso) (p b:ℝ) : Prop :=
 ∀ ε:ℝ,0 < ε → ∃ B q,Done B q ∧
   ∀ᶠ n:ℕ in atTop,(A.pow n).Gives (B.pow n) ((q - p+ε)*n) (b*n)
lemma price_mul (A B:Reso) (v:Profile) : (A.mul B).price v = A.price v*B.price v :=
 v.mul A.L B.L A.T B.T
lemma price_pow (A:Reso) (v:Profile) (n:ℕ) : (A.pow n).price v = A.price v^n :=
 v.pow A.L A.T n
lemma Done.mul (h:A.Done p) (g:B.Done q) : (A.mul B).Done (p+q) :=
 ⟨h.1.prod g.1,fun v hv=>by rw [price_mul,h.2 v hv,g.2 v hv,
   Real.rpow_add (by norm_num:(0:ℝ)<2)]⟩
namespace Ready
lemma mono (h:A.Ready p b) (hp:q ≤ p) (hb:b ≤ c) : A.Ready q c:=by
 intro ε he
 obtain ⟨B,r,hr,g⟩:=h ε he
 exact ⟨B,r,hr,g.mono (fun _ hn=>hn.mono (by gcongr) (by gcongr))⟩
lemma closed (h : ∀ ε:ℝ,0 < ε → A.Ready (p-ε) b) : A.Ready p b:=by
 intro ε he
 obtain ⟨B,r,hr,g⟩:=h _ (half_pos he) _ (half_pos he)
 rw [show r - (p - ε/2)+ε/2 = r-p+ε by ring] at g
 exact ⟨B,r,hr,g⟩
lemma of_done (h:A.Gives B 0 0) (g:B.Done p) : A.Ready p 0 :=
 fun _ he=>⟨B,p,g, .of_forall fun n=>(h.pow0 n).mono (by rw [sub_self]; positivity)
   (by simp)⟩
lemma step {r:ℝ} (hc:C.Done r)
   (h : ∀ ε:ℝ,0 < ε → ∀ᶠ n:ℕ in atTop,
     (A.pow n).Gives ((B.pow n).mul (C.pow n)) ((q-p+r+ε)*n) (b*n))
   (g:B.Ready q c) : A.Ready p (b+c):=by
 intro ε he
 obtain ⟨D,d,hd,gd⟩:=g _ (half_pos he)
 refine ⟨_,_,hd.mul hc, ?_⟩
 filter_upwards [h _ (half_pos he),gd] with n s f
 exact ((s.trans (f.carry _)).post (Gives.fold_mul D C n)).mono
   (le_of_eq (by ring)) (le_of_eq (by ring))
end Ready
lemma log_le {v:Profile} (hv:v.Good) {r x y:ℝ} {n:ℕ} (hn:0 < n)
   (h:A.Gives B (r*n) b) (hx:A.price v = 2^(x*n)) (hy:B.price v = 2^(y*n)) :
   y ≤ x+r:=by
 have ht:=h.price_le hv
 rwa [hy,hx, ← Real.rpow_add (by norm_num:(0:ℝ)<2),
   Real.rpow_le_rpow_left_iff (by norm_num:(1:ℝ)<2), ← add_mul,
   mul_le_mul_iff_left₀ (by positivity:(0:ℝ)<n)] at ht
lemma price_pow_eq {v:Profile} (hp:A.price v = 2^p) (n:ℕ) :
   (A.pow n).price v = 2^(p*n):=by
 rw [price_pow,hp,Real.rpow_mul_natCast (by norm_num:(0:ℝ)≤2)]
lemma Ready.lower (h:A.Ready p b) {v:Profile} (hv:v.Tight) (hq:A.price v = 2^q) :
   p ≤ q:=by
 refine le_of_forall_pos_le_add fun ε he => ?_
 obtain ⟨B,r,hr,g⟩:=h ε he
 obtain ⟨n,hn,f⟩:=((eventually_gt_atTop 0).and g).exists
 have hb:=log_le hv.good hn f (price_pow_eq hq n) (price_pow_eq (hr.2 _ hv) n)
 linarith only [hb]
end Reso
open Reso
namespace Cap
def label (s:Finset Plane) (I:Type) [Fintype I] [Nonempty I] : Reso where
 X:=s → I
 L:=sh s I
 T:=shared _ _ _
def edge (a b:Plane) (I:Type) [Fintype I] [Nonempty I] : Reso where
 X:=I × I
 L:=Layout.wire a b I
 T:=wire I ℂ
lemma edge_done (a b:Plane) (I:Type) [Fintype I] [Nonempty I] :
   (edge a b I).Done (dist a b*bits I) :=
 ⟨.wire ..,fun v hv=>by rw [← hv]; exact v.wire_eq ..⟩
variable {s t:Finset Plane} {a b c:Plane} (I:Type) [Fintype I] [Nonempty I]
lemma label_fold (s:Finset Plane) (n:ℕ) :
   let A:=label s (Fin n → I)
   let B:=(label s I).pow n
   A.Gives B 0 0 ∧ B.Gives A 0 0:=by
 refine Gives.equiv (Equiv.piComm _)
   (fun _ _ _ h i j t=>congrFun (h j t) i) ?_
 intro x
 simp [label,pow,Reso.pi,shared,Finset.prod_boole,funext_iff]
 exact if_congr ⟨fun h i a b c d=>h a b c d i,fun h a b c d i=>h i a b c d⟩ rfl rfl
lemma edge_fold (a b:Plane) (n:ℕ) :
   (edge a b (Fin n → I)).Gives ((edge a b I).pow n) 0 0:=by
 refine (Gives.equiv (B:=edge a b (Fin n → I)) (A:=(edge a b I).pow n)
   (Equiv.arrowProdEquivProdArrow ..)
   (fun _ _ _ h=>⟨fun e=>funext fun i=>(h i).1 e,fun e=>funext fun i=>(h i).2 e⟩) ?_).2
 simp [edge,pow,Reso.pi,wire,Finset.prod_boole,funext_iff]
 exact fun _=>if_congr Iff.rfl rfl rfl
variable {I}
lemma graft {A B:Reso} {p:ℝ} (d:B.X → A.X) (hd:B.L.Local A.L d)
   (g:B.X → I) (hin : ∀ y z,d y = d z → g y = g z → y = z) (m:B.X → Prop)
   (hm:TP B.L (fun y=>if m y then 1 else 0) p)
   (h : ∀ y,A.T (d y)*(if m y then 1 else 0) = B.T y) : A.Gives B p (bits I):=by
 refine ⟨⟨fun z=>(if d z.2 = z.1 then 1 else 0)*if m z.2 then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
 · intro z; split <;> split <;> simp
 · rw [← zero_add p]
   exact (Layout.pure_eq (hd.comp (A.L.local_snd B.L)) (A.L.local_fst B.L)).tp.mul
     (hm.pull (A.L.local_snd B.L))
 · intro x
   simp only [apply_ite norm,norm_one,norm_zero,ite_mul,one_mul,zero_mul,
     rpow_bits]
   rw [← Finset.sum_filter, ← Finset.sum_filter,Finset.sum_const,
     nsmul_eq_mul,mul_one,Nat.cast_le, ← Finset.card_univ]
   exact Finset.card_le_card_of_injOn g (fun _ _=>Finset.mem_univ _)
     (fun y hy z hz=>hin y z (((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).trans
       ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2).symm))
 · intro y
   simpa using h y
lemma insert_gives (ha:a ∈ s) (hb:b ∈ s) {p:ℝ}
   (m:Mask a b c I p) :
   (label s I).Gives ((label (insert c s) I).mul (edge a b I)) p (3*bits I):=by
 let t:=insert c s
 let j (x:s) : t:=⟨_,Finset.mem_insert_of_mem x.property⟩
 let ia:s:=⟨a,ha⟩
 let ib:s:=⟨b,hb⟩
 let ic:t:=⟨c,Finset.mem_insert_self ..⟩
 have sites (w:t) : w = ic ∨ ∃ x,w = j x :=
   (Finset.mem_insert.mp w.property).imp Subtype.ext (fun h=>⟨⟨_,h⟩,rfl⟩)
 rw [show 3*bits I = bits (I × I × I) by rw [bits_prod,bits_prod]; ring]
 refine graft (fun z i=>z.1 (j i)) (fun _ _ _ h i=>h.1 (j i))
   (fun z=>(z.1 ic,z.2)) ?_
   (fun z=>m.test (z.1 (j ia)) z.2.1 (z.1 (j ib)) z.2.2 (z.1 ic))
   (m.tp (fun _ _ h=>h.1 (j ia) rfl) (fun _ _ h=>h.2.1 rfl)
     (fun _ _ h=>h.1 (j ib) rfl) (fun _ _ h=>h.2.2 rfl)
     (fun _ _ h=>h.1 ic rfl)) ?_
 · intro y z hd hg
   refine Prod.ext (funext fun w => ?_) ((Prod.mk.inj hg).2)
   rcases sites w with rfl|⟨x,rfl⟩
   · exact (Prod.mk.inj hg).1
   · exact congrFun hd x
 rintro ⟨y,u,v⟩
 simp only [label,Reso.mul,edge,shared,tmul_apply,wire,ite_mul,one_mul,zero_mul, ← ite_and]
 refine if_congr ?_ rfl rfl
 constructor
 · rintro ⟨hy,hm⟩
   rw [hy ib ia,m.diag] at hm
   have e (w) : y w = y (j ia):=by
     rcases sites w with rfl|⟨x,rfl⟩
     · exact hm.1
     · exact hy x ia
   exact ⟨fun x z=>(e x).trans (e z).symm,hm.2⟩
 · rintro ⟨hy,h⟩
   refine ⟨fun _ _=>hy _ _, ?_⟩
   rw [hy (j ib) (j ia),m.diag]
   exact ⟨hy _ _,h⟩
variable (I)
lemma Step.relay (h:Step s t a b c) {ε:ℝ} (he:0 < ε) :
   ∀ᶠ n:ℕ in atTop,
     ((label s I).pow n).Gives (((label t I).pow n).mul ((edge a b I).pow n))
       ((perim3 a b c*bits I+ε)*n) (3*bits I*n):=by
 filter_upwards [eventually_mask a b c I he] with n hm
 have drop:(label (insert c s) (Fin n → I)).Gives (label t (Fin n → I)) 0 0 :=
   Gives.push (Push.sh_drop h.sub h.ne)
 have post:=((label_fold I t n).1.pre drop).mul (edge_fold I a b n)
 rw [add_zero] at post
 have g:=((insert_gives h.left h.right hm.some).pre (label_fold I s n).2).post post
 exact g.mono le_rfl (by simp [bits_fun]; exact le_of_eq (by ring))
variable {k:ℕ}
lemma Chain.ready (h:Chain s t k) {δ r:ℝ}
   (g:(label t I).Ready (width t*bits I - δ) r) :
   (label s I).Ready (width s*bits I - δ) (3*bits I*k+r):=by
 induction h with
 | refl =>
   have:=bits_nonneg I
   exact g.mono le_rfl (le_add_of_nonneg_left (by positivity))
 | @cons s t u a b c n step _ ih =>
   rw [Nat.cast_add,Nat.cast_one,show 3*bits I*(n+1)+r =
     3*bits I+(3*bits I*n+r) by ring]
   refine Ready.step (edge_done a b I) ?_ (ih g)
   intro ε he
   rw [show (width t*bits I - δ) - (width s*bits I - δ)+dist a b*bits I =
     perim3 a b c*bits I by linear_combination bits I*step.exact_gain]
   exact step.relay I he
lemma ready (hs:s.Nonempty) :
   (label s I).Ready (width s*bits I) (10*bits (s → I)):=by
 refine Ready.closed (fun δ hd => ?_)
 have hb:=bits_nonneg I
 let ε:=δ/(1+bits I)
 have he:0 < ε:=by unfold ε; positivity
 have hm:ε*(1+bits I) = δ:=div_mul_cancel₀ _ (by positivity)
 obtain ⟨z,hz,hw⟩:=far hs he
 let t:=insert z s
 let u:=insert (-z) t
 have c1:Chain s t s.card:=chain hs (fun x hx=>(hz x hx).le)
 have c2:Chain t u t.card:=by
   refine chain (Finset.insert_nonempty ..) ?_
   simp [t]
   exact fun x hx=>(hz x hx).le
 have drop:(label u I).Gives (edge (-z) z I) 0 0 :=
   Gives.push (Push.sh_wire (by simp [u]) (by simp [u,t]))
 have last:(label u I).Ready (width u*bits I - δ) 0 :=
   (Ready.of_done drop (edge_done ..)).mono (by
     change width u ≤ _ at hw
     linarith only [he,hm,mul_le_mul_of_nonneg_right hw hb]) le_rfl
 refine (c1.ready I (c2.ready I last)).mono le_rfl ?_
 have ht:(t.card:ℝ) ≤ s.card+1:=by exact_mod_cast Finset.card_insert_le ..
 have hs1:(1:ℝ) ≤ s.card:=by exact_mod_cast hs.card_pos
 simp [bits_fun]
 linarith only [mul_le_mul_of_nonneg_right ht hb,mul_le_mul_of_nonneg_right hs1 hb,hb]
variable {v:Profile}
lemma bool_price (v:Profile) (s:Finset Plane) :
   (label s Bool).price v = 2^v.overhead s :=
 (v.rpow_log _ (Profile.shared_ne _ _)).symm
lemma Step.upper (h:Step s t a b c) (hv:v.Tight) :
   v.overhead t - width t ≤ v.overhead s - width s:=by
 refine le_of_forall_pos_le_add fun ε he => ?_
 obtain ⟨n,hn,f⟩:=((eventually_gt_atTop 0).and (h.relay Bool he)).exists
 rw [bits_bool,mul_one] at f
 have e:(edge a b Bool).price v = 2^dist a b:=by
   rw [(edge_done a b Bool).2 v hv,bits_bool,mul_one]
 have hb:=log_le hv.good hn f (y:=v.overhead t+dist a b)
   (price_pow_eq (bool_price ..) _) (by
     rw [price_mul,price_pow_eq (bool_price ..),price_pow_eq e,add_mul,
       Real.rpow_add (by norm_num:(0:ℝ)<2)])
 linarith only [hb,h.exact_gain]
lemma Chain.upper (h:Chain s t k) (hv:v.Tight) :
   v.overhead t - width t ≤ v.overhead s - width s:=by
 induction h with
 | refl=>exact le_rfl
 | cons step _ ih=>exact ih.trans (step.upper hv)
end Cap
lemma Profile.Tight.overhead {v:Profile} (hv:v.Tight) (s:Finset Plane) :
   v.overhead s = width s:=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · rw [v.overhead_subsingleton (by simp)]
   simp [width]
 have lo:=(Cap.ready Bool hs).lower hv (Cap.bool_price v s)
 rw [bits_bool,mul_one] at lo
 refine le_antisymm ?_ lo
 clear lo
 induction s using Finset.strongInductionOn with
 | _ s ih =>
   obtain ⟨z,hz,hm⟩:=Finset.exists_max_image s norm hs
   rw [← Finset.insert_erase hz]
   rcases (s.erase z).eq_empty_or_nonempty with he|hne
   · have eq:width {z} = 0:=by simpa using Cap.width_pair z z
     rw [he,v.overhead_subsingleton (by simp)]
     simp [eq]
   have hu:=(Cap.chain hne (fun x hx=>hm x (Finset.mem_of_mem_erase hx))).upper hv
   exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))
end OAI.Transcendence.Tensor.Flat
namespace OAI.ERH
open OAI.Transcendence.Tensor
variable {S K A X:Type} [Field K] [Field A] {W:Finset S → ℝ}
   {v:AbsoluteValue A ℝ} {w:AbsoluteValue K ℝ}
def Price.restrict (P:Price W v) (i:K →+* A)
   (h : ∀ x,v (i x) = w x) : Price W w where
 width_nonneg:=P.width_nonneg
 width_singleton:=P.width_singleton
 val L T:=P.val L (i ∘ T)
 ultra x y:=by
   simp only [← h,map_add]
   exact P.ultra _ _
 val_eq_bot:=by simp [P.val_eq_bot,funext_iff]
 val_tmul L M T U:=by
   rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _=>map_mul i _ _,
     P.val_tmul]
 val_smul L c T:=by
   rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _=>map_mul i _ _,
     P.val_smul,h]
 mono_kernel hf hi hTU :=
   P.mono_kernel (hf.hom i) (fun a=>(h _).le.trans (hi a)) (by simp [hTU])
 direct:=by
   intro X I _ _ s L T hs hL hT
   rw [show i ∘ (∑ j,T j) = ∑ j,i ∘ T j from funext (by simp)]
   apply P.direct hs hL
   intro a ha j k x y e hx hy
   exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)
def ColdPrice.restrict (P:ColdPrice A) (i:K →+* A) : ColdPrice K where
 toPrice:=P.toPrice.restrict i (by
   intro x
   by_cases hx:x = 0
   · simp [hx]
   · rw [trivAV_eq_one ((map_ne_zero_iff i i.injective).mpr hx),trivAV_eq_one hx])
 hom L T _ ha:=P.hom L (i ∘ T) ha
end OAI.ERH
namespace OAI.ERH.Price.Height
section
open OAI.Transcendence Tensor Flat PeriodRelations Schanuel
variable (v:Profile) {X I:Type} [Fintype I]
open scoped Classical in
private def fee (L:Layout Plane X) (T:X → ℂ) : WithBot ℝ :=
 if Nonempty X then logBot (v.ρ L T) else ⊥
private lemma fee_empty [IsEmpty X] (L:Layout Plane X) (T) :
   fee v L T = ⊥ := if_neg (not_nonempty_iff.mpr inferInstance)
variable [Finite X]
private lemma fee_zero (L:Layout Plane X) : fee v L 0 = ⊥ := by
 rcases isEmpty_or_nonempty X with h | h
 · exact fee_empty ..
 · rw [fee,if_pos h,v.zero,logBot_zero]
private lemma exp_fee [Nonempty X] (L:Layout Plane X) (T) :
   expBot (fee v L T) = v.ρ L T:=by
 rw [fee,if_pos (by infer_instance),expBot_logBot (v.nonneg ..)]
private lemma fee_eq_log (L:Layout Plane X) {T:X → ℂ} (h:T ≠ 0) :
   fee v L T = Real.log (v.ρ L T):=by
 have:Nonempty X:=(Function.ne_iff.mp h).nonempty
 have hpos:=zero_lt_one.trans_le (v.one_le L h)
 rw [fee,if_pos this,logBot_of_ne_zero hpos.ne']
private def flex:FlexPrice Plane (trivAV ℂ) where
 val:=fee v
 ultra:=trivAV_ultra _
 val_eq_bot:=by
   intro X _ L T
   rcases eq_or_ne T 0 with rfl | h
   · simp [fee_zero]
   · simp [fee_eq_log _ _ h,h]
 val_tmul:=by
   intro X Y _ _ L M T U
   rcases isEmpty_or_nonempty X with hX | hX
   · simp [fee_empty]
   rcases isEmpty_or_nonempty Y with hY | hY
   · simp [fee_empty]
   rw [← expBot_eq_expBot,expBot_add,exp_fee,exp_fee,exp_fee,v.mul]
 val_smul:=by
   intro X _ L c T
   rcases isEmpty_or_nonempty X with hX | hX
   · simp [fee_empty]
   rcases eq_or_ne c 0 with rfl | h
   · simp [fee_zero]
   rw [trivAV_eq_one h,logBot_one,zero_add, ← expBot_eq_expBot,exp_fee,exp_fee]
   refine (v.smul_le ..).antisymm ?_
   simpa [inv_smul_smul₀ h] using v.smul_le L (c • T) c⁻¹
 mono_kernel:=by
   intro X Y _ _ L M T U f hf _ h
   rcases isEmpty_or_nonempty X with hX | hX
   · have hU:U = 0:=funext (by simp [h])
     simp [hU,fee_zero]
   rcases isEmpty_or_nonempty Y with hY | hY
   · simp [fee_empty]
   rw [← expBot_le_expBot,exp_fee,exp_fee]
   exact v.mono ((L.res_iff M ..).mpr ⟨f,hf,h⟩)
private lemma exp_scaleBot {a:ℝ} (ha:0 < a) (x:WithBot ℝ) :
   expBot (scaleBot a x) = expBot x^a:=by
 induction x with
 | bot=>simp [ha.ne']
 | coe x =>
   rw [scaleBot_coe,expBot_coe,expBot_coe, ← Real.exp_mul,mul_comm]
private lemma direct_fee {s:Finset Plane} {L:Layout Plane X} {T:I → X → ℂ}
   (hs:s.Nonempty) (hL:L.supp ⊆ s) (h:Profile.Block s L T) :
   fee v L (∑ i,T i) = soft (v.overhead s) (fun i=>fee v L (T i)):=by
 rcases isEmpty_or_nonempty X with hX | hX
 · simp [fee_empty]
 rcases (v.overhead_nn s).lt_or_eq with hw | hw
 · apply scaleBot_injective (inv_ne_zero hw.ne')
   apply expBot_injective
   rw [expBot_soft hw.ne']
   simpa only [exp_scaleBot (inv_pos.mpr hw),exp_fee] using v.direct h hs hL hw
 rw [← hw,soft_zero]
 apply le_antisymm
 · rcases isEmpty_or_nonempty I with hI | hI
   · simp [fee_zero]
   obtain ⟨i,hi⟩:=v.sum hL T
   refine le_trans ?_ (Finset.le_sup (f:=fun i=>fee v L (T i)) (Finset.mem_univ i))
   rw [← expBot_le_expBot,exp_fee,exp_fee]
   simpa [← hw] using hi
 ·
   refine Finset.sup_le fun i _ => ?_
   rw [← expBot_le_expBot,exp_fee,exp_fee]
   have hm:=v.mono (h.extract hs hL hL (fun _:Unit=>i)
     (Function.injective_of_subsingleton _) (fun _=>L.res_refl _))
   simpa only [v.mul,v.sh_eq_exp, ← hw,zero_mul,Real.rpow_zero,mul_one] using hm
private def cold (ht:v.Tight) (hv:Score.Conic v) : ColdPrice ℂ where
 toFlexPrice:=flex v
 width_nonneg s _:=by rw [← ht.overhead]; exact v.overhead_nn s
 width_singleton x:=by rw [← ht.overhead,v.overhead_subsingleton (by simp)]
 direct hs hL h:=by rw [← ht.overhead]; exact direct_fee _ hs hL h
 hom:=by
   intro X _ L T a ha
   change fee v _ T = scaleBot a (fee v L T)
   rcases eq_or_ne T 0 with rfl | h
   · simp [fee_zero]
   · have:Nonempty X:=(Function.ne_iff.mp h).nonempty
     have he:v.log (L.map (a • ·)) T = a*v.log L T:=by
       simpa only [id_eq,Layout.map_id] using hv.log_smul_direct L T id ha
     rw [fee_eq_log _ _ h,fee_eq_log _ _ h,scaleBot_coe,
       Score.logρ_eq,Score.logρ_eq,he,mul_assoc]
variable (ht:v.Tight) (hv:Score.Conic v)
private lemma archOnly (hf:ThermalPrice.Height v) :
   ArchOnly ((cold v ht hv).restrict (Rat.castHom ℂ)):=by
 intro X _ L T hT hi hall
 let:=Fintype.ofFinite X
 have:Nonempty X:=(Function.ne_iff.mp hT).nonempty
 let H:=(cold v ht hv).restrict (Rat.castHom ℂ)
 have hice:ThermalPrice.ice v L ((Rat.castHom ℂ) ∘ T) = H.real L T:=by
   have h:(Rat.castHom ℂ) ∘ T ≠ 0:=by simpa [funext_iff] using hT
   apply WithBot.coe_eq_coe.mp
   rw [← H.val_eq_real L hT]
   exact (fee_eq_log _ _ h).symm
 have hmean : ∑ _σ:ℚ →+* ℂ,(-1+0:ℝ) < 0 :=
   Finset.sum_neg (by simp) Finset.univ_nonempty
 apply hf L T hT hi (fun _ => -1) 0 1 zero_lt_one hmean
 refine Filter.Eventually.of_forall fun n => ?_
 obtain ⟨E,Z,heq,he,hz⟩:=hall n
 dsimp only
 constructor
 ·
   intro σ
   refine ⟨E, ?_, ?_⟩
   · rw [heq,add_sub_cancel_left,hice, ← exp_fee]
     exact expBot_strictMono.monotone hz
   · simpa only [ThermalPrice.eu,archEu_mk,mul_neg_one] using he (.mk σ)
 ·
   refine ⟨tpow T n, ?_,0,1,odd_one,by simp,fun x => ?_⟩
   · rw [sub_self,show (Rat.castHom ℂ) ∘ (0:(Fin n → X) → ℚ) = 0 from funext (by simp),v.zero]
     positivity
   · simp only [neg_zero,zpow_zero,mul_one,Nat.cast_one]
     exact IsIntegral.prod _ (fun i _=>hi (x i))
lemma exists_of_heightObstruction (hp:TensorHeight.HeightObstruction) :
   ∃ H:ColdPrice ℚ,ArchOnly H:=by
 obtain ⟨v',ht',hv',hf⟩:=hp
 exact ⟨_,archOnly v' ht' hv' hf⟩
end
end OAI.ERH.Price.Height
namespace OAI.ERH.Price.Height
open Real Filter
open OAI.Transcendence Tensor Arith
lemma archOnly_height
   {H:ColdPrice ℚ} (ho:ArchOnly H) : H.height:=by
 classical
 intro X _ L T hT hi s a δ hδ hfreq
 let r:Place ℚ → ℝ
   | .inf w=>log (archEu w T)
   | .fin v=>if hv:v ∈ s then a ⟨v,hv⟩ else 0
 have rin (v:s) : r (.fin v) = a v:=dif_pos v.property
 have rout (v:FinPlace ℚ) (hv:v ∉ s) : r (.fin v) = 0:=dif_neg hv
 have hr:=hasMean_of_support s rout
 simp_rw [rin] at hr
 apply le_of_not_gt
 intro hneg
 let S:=insert 0 L.finite_supp.toFinset
 have hs:S.Nonempty:=Finset.insert_nonempty ..
 have hL:L.supp ⊆ S:=by simp [S]
 have he:=OAI.ABC.HeightPrice.height ho hs hL hi
   (H.val_eq_real L hT) hr hneg hδ
 obtain ⟨n,localBounds,excluded⟩:=(hfreq.and_eventually he).exists
 apply excluded
 rintro (w | v)
 · refine ⟨0,by simp,?_⟩
   rw [sub_zero]
   change archEu w (tpow T n) ≤ exp ((n:ℝ)*log (archEu w T))
   rw [archEu_tpow,exp_nat_mul,exp_log (archEu_pos w hT)]
 · by_cases hv:v ∈ s
   · obtain ⟨Z,hZ,bound⟩:=localBounds ⟨v,hv⟩
     refine ⟨Z,by simpa only [mul_sub] using hZ,?_⟩
     rw [show r (.fin v) = a ⟨v,hv⟩ from rin ⟨v,hv⟩]
     exact bound
   · refine ⟨0,by simp,?_⟩
     rw [sub_zero,rout v hv,mul_zero]
     change ∀ x,v.abv (tpow T n x) ≤ exp 0
     rw [exp_zero]
     exact fun x=>(FinPlace.isIntegral_iff _).mp (IsIntegral.prod _ (fun i _=>hi (x i))) v
end OAI.ERH.Price.Height
namespace OAI.Transcendence.Tensor.WireGeometry
abbrev Distance (I:Type):=I → I → ℝ
variable {I J:Type}
def Between (d:Distance I) (a b z:I) (t:ℝ) : Prop :=
 d a z = t*d a b ∧ d z b = (1-t)*d a b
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
abbrev of [Finite X] (L:Layout S X) (T:X → K) : Raw K S:=⟨X,L,T⟩
def Iso (r s:Raw K S) : Prop :=
 ∃ e:r.X ≃ s.X,r.lay.Local s.lay e ∧ ∀ x,r.val x = s.val (e x)
lemma Iso.refl (r:Raw K S) : Iso r r:=⟨Equiv.refl _,r.lay.local_id,fun _=>rfl⟩
lemma Iso.symm (h:Iso r s) : Iso s r :=
 let ⟨e,he,hv⟩:=h
 ⟨e.symm,he.symm,fun x=>by rw [hv,e.apply_symm_apply]⟩
lemma Iso.trans (h:Iso r s) (g:Iso s t) : Iso r t :=
 let ⟨e,he,hv⟩:=h
 let ⟨f,hf,hw⟩:=g
 ⟨e.trans f,hf.comp he,fun x=>(hv x).trans (hw _)⟩
lemma Iso.zero (h:Iso r s) (z:s.val = 0) : r.val = 0 :=
 let ⟨_,_,hv⟩:=h
 funext fun x=>by rw [hv,z]; rfl
def Rel (r s:Raw K S):=Iso r s ∨ (r.val = 0 ∧ s.val = 0)
lemma Rel.zero (h:Rel r s) (z:s.val = 0) : r.val = 0 :=
 h.elim (fun i=>i.zero z) And.left
lemma Rel.refl (r:Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h:Rel r s) : Rel s r:=h.imp Iso.symm And.symm
lemma Rel.trans (h:Rel r s) (g:Rel s t) : Rel r t:=by
 rcases g with g|⟨z,z'⟩
 · exact h.imp (fun i=>i.trans g) (fun zz=>⟨zz.1,g.symm.zero zz.2⟩)
 · exact .inr ⟨h.zero z,z'⟩
def isoSetoid (K S:Type) [Field K] : Setoid (Raw K S) :=
 ⟨Rel,Rel.refl,Rel.symm,Rel.trans⟩
end Raw
def Obj (K S:Type) [Field K]:=Quotient (Raw.isoSetoid K S)
def Raw.obj (r:Raw K S) : Obj K S:=Quotient.mk _ r
lemma Raw.obj_eq:r.obj = s.obj ↔ Raw.Rel r s :=
 ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩
lemma Obj.induct {motive:Obj K S → Prop} (o:Obj K S) (mk : ∀ r,motive (Raw.obj r)) :
   motive o :=
 Quotient.inductionOn o mk
lemma Obj.exists_rep (o:Obj K S) : ∃ r:Raw K S,r.obj = o :=
 Quotient.mk_surjective o
abbrev Raw.one (K S:Type) [Field K] : Raw K S :=
 .of (.subsingle S Unit) (fun _=>1)
abbrev Raw.prod (r s:Raw K S) : Raw K S :=
 .of (r.lay.prod s.lay) (tmul r.val s.val)
lemma Raw.prod_zero_left (z:r.val = 0) : (r.prod s).val = 0:=by
 funext x
 change r.val x.1*_ = 0
 rw [z]
 exact zero_mul _
lemma Raw.prod_zero_right (z:s.val = 0) : (r.prod s).val = 0:=by
 funext x
 change _*s.val x.2 = 0
 rw [z]
 exact mul_zero _
instance:One (Obj K S):=⟨(Raw.one K S).obj⟩
instance:Mul (Obj K S) where
 mul:=Quotient.lift₂ (fun r s:Raw K S=>(r.prod s).obj) (by
   intro r s r' s' h g
   rw [Raw.obj_eq]
   rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
   · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
     · exact .inl ⟨e.prodCongr f,fun i _ _ h=>⟨he i h.1,hf i h.2⟩,
         fun x=>congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
     · exact .inr ⟨Raw.prod_zero_right a,Raw.prod_zero_right b⟩
   · exact .inr ⟨Raw.prod_zero_left a,Raw.prod_zero_left b⟩)
@[simp] lemma Raw.one_obj:(Raw.one K S).obj = 1:=rfl
@[simp] lemma Raw.prod_obj (r s:Raw K S) : (r.prod s).obj = r.obj*s.obj:=rfl
instance:CommMonoid (Obj K S) where
 one_mul x:=by
   obtain ⟨r,rfl⟩:=x.exists_rep
   rw [← Raw.one_obj, ← Raw.prod_obj,Raw.obj_eq]
   exact .inl ⟨Equiv.uniqueProd r.X Unit,fun _ _ _ h=>h.2,fun x=>one_mul (r.val x.2)⟩
 mul_one x:=by
   obtain ⟨r,rfl⟩:=x.exists_rep
   rw [← Raw.one_obj, ← Raw.prod_obj,Raw.obj_eq]
   exact .inl ⟨Equiv.prodUnique r.X Unit,fun _ _ _ h=>h.1,fun x=>mul_one (r.val x.1)⟩
 mul_comm x y:=by
   obtain ⟨r,rfl⟩:=x.exists_rep
   obtain ⟨s,rfl⟩:=y.exists_rep
   rw [← Raw.prod_obj, ← Raw.prod_obj,Raw.obj_eq]
   exact .inl ⟨Equiv.prodComm r.X s.X,fun _ _ _ h=>⟨h.2,h.1⟩,
     fun x=>mul_comm (r.val x.1) (s.val x.2)⟩
 mul_assoc x y z:=by
   obtain ⟨r,rfl⟩:=x.exists_rep
   obtain ⟨s,rfl⟩:=y.exists_rep
   obtain ⟨t,rfl⟩:=z.exists_rep
   simp only [← Raw.prod_obj,Raw.obj_eq]
   exact .inl ⟨Equiv.prodAssoc r.X s.X t.X,fun _ _ _ h=>⟨h.1.1,h.1.2,h.2⟩,
     fun x=>mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩
namespace Raw
abbrev pi [Fintype I] (R:I → Raw K S) : Raw K S :=
 .of (.pi fun i=>(R i).lay) (tpi fun i=>(R i).val)
@[simp] lemma pi_obj [Fintype I] (R:I → Raw K S) :
   (pi R).obj = ∏ i,(R i).obj:=by
 classical
 induction hn:Fintype.card I using Nat.strong_induction_on generalizing I with
 | h n ih =>
   rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
   · rw [Fintype.prod_empty, ← one_obj,obj_eq]
     exact .inl ⟨Equiv.ofUnique _ _,fun _ _ _ _=>trivial,
       fun x=>Fintype.prod_empty (f:=fun i=>(R i).val (x i))⟩
   · let T (j : {j // j ≠ i}):=R j
     have ht:(pi T).obj = ∏ j : {j // j ≠ i},(R j).obj :=
       ih _ (hn ▸ Fintype.card_subtype_lt (p:=(· ≠ i)) (x:=i) (not_not.mpr rfl)) T rfl
     rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj,obj_eq]
     exact .inl ⟨Equiv.piSplitAt i (fun j=>(R j).X),fun _ _ _ h=>⟨h i,fun _=>h _⟩,
       fun x=>Fintype.prod_eq_mul_prod_subtype_ne (fun j=>(R j).val (x j)) i⟩
abbrev power (r:Raw K S) (n:ℕ):=pi (fun _:Fin n=>r)
@[simp] lemma power_obj (r:Raw K S) (n:ℕ) : (r.power n).obj = r.obj^n:=by
 simp only [power,pi_obj,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
abbrev map (f:S → S') (r:Raw K S) : Raw K S' :=
 .of (r.lay.map f) r.val
lemma map_prod (f:S → S') (r s:Raw K S) :
   map f (r.prod s) = (r.map f).prod (s.map f) :=
 congrArg (fun L=>of L (r.prod s).val) (Layout.map_prod ..)
lemma map_one (f:S → S') : map f (one K S) = one K S':=by
 refine congrArg (fun L=>of L (one K S).val)
   (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
 refine Layout.ext fun _ _ _ => ?_
 simp
lemma Iso.map (h:Iso r s) (f:S → S') : Iso (r.map f) (s.map f) :=
 let ⟨e,he,hv⟩:=h
 ⟨e,he.map f,hv⟩
end Raw
abbrev Raw.zero (K S:Type) [Field K] : Raw K S :=
 .of (.subsingle S Unit) 0
instance:Zero (Obj K S):=⟨(Raw.zero K S).obj⟩
@[simp] lemma Raw.zero_obj:(Raw.zero K S).obj = 0:=rfl
lemma Raw.obj_zero:r.obj = 0 ↔ r.val = 0:=by
 rw [← zero_obj,obj_eq]
 exact ⟨fun h=>h.zero rfl,fun z => .inr ⟨z,rfl⟩⟩
lemma Raw.obj_ne:r.obj ≠ 0 ↔ r.val ≠ 0:=not_congr Raw.obj_zero
lemma Raw.exists_ne (h:r.obj ≠ 0) : ∃ i,r.val i ≠ 0:=by
 by_contra! g
 exact h (obj_zero.mpr (funext g))
lemma Raw.iso_of (h:r.obj = s.obj) (z:r.obj ≠ 0) : r.Iso s :=
 (obj_eq.mp h).resolve_right fun hz=>z (obj_zero.mpr hz.1)
instance:CommMonoidWithZero (Obj K S) where
 zero_mul x:=by
   obtain ⟨r,rfl⟩:=x.exists_rep
   exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
 mul_zero x:=by
   obtain ⟨r,rfl⟩:=x.exists_rep
   exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)
def Obj.map (f:S → S') : Obj K S →*₀ Obj K S' where
 map_zero':=Raw.obj_zero.mpr rfl
 toFun:=Quotient.lift (fun r=>(r.map f).obj)
   (fun r s h=>Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i=>i.map f) id))
 map_one':=congrArg Raw.obj (Raw.map_one f)
 map_mul' x y:=by
   obtain ⟨r,rfl⟩:=x.exists_rep
   obtain ⟨s,rfl⟩:=y.exists_rep
   exact congrArg Raw.obj (Raw.map_prod f r s)
@[simp] lemma Raw.map_obj (f:S → S') (r:Raw K S) :
   (r.map f).obj = Obj.map f r.obj:=rfl
@[simp] lemma Obj.map_eq_zero (f:S → S') (x:Obj K S) : map f x = 0 ↔ x = 0:=by
 obtain ⟨r,rfl⟩:=x.exists_rep
 rw [← Raw.map_obj,Raw.obj_zero,Raw.obj_zero]
namespace Obj
variable {x y z a b:Obj K S}
def supp (x:Obj K S) : Set S:=if x = 0 then ∅ else (Quotient.out x).lay.supp
@[simp] lemma supp_zero:(0:Obj K S).supp = ∅ := if_pos rfl
lemma supp_obj (hr:r.obj ≠ 0) : r.obj.supp = r.lay.supp:=by
 rw [supp,if_neg hr]
 obtain ⟨e,he,_⟩:=Raw.iso_of (Quotient.out_eq r.obj).symm hr
 apply Set.Subset.antisymm
 · rintro i ⟨x,y,h⟩
   refine ⟨e.symm x,e.symm y,fun g=>h ?_⟩
   simpa using he i g
 · rintro i ⟨x,y,h⟩
   refine ⟨e x,e y,fun g=>h ?_⟩
   simpa using he.symm i g
lemma supp_obj_le (r:Raw K S) : r.obj.supp ⊆ r.lay.supp:=by
 by_cases h:r.obj = 0
 · simp [h]
 · exact Set.Subset.rfl.trans (supp_obj h).subset
lemma finite_supp (x:Obj K S) : x.supp.Finite:=by
 obtain ⟨r,rfl⟩:=x.exists_rep
 exact r.lay.finite_supp.subset (supp_obj_le _)
lemma supp_map (f:S → S') (x:Obj K S) : (map f x).supp = f '' x.supp:=by
 by_cases h:x = 0
 · simp [h]
 · obtain ⟨r,rfl⟩:=x.exists_rep
   rw [supp_obj h, ← Raw.map_obj,supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
   exact Layout.supp_map _ _
lemma map_congr {f g:S → S'} (h:Set.EqOn f g x.supp) : map f x = map g x:=by
 by_cases z:x = 0
 · simp [z]
 obtain ⟨r,rfl⟩:=x.exists_rep
 rw [supp_obj z] at h
 exact congrArg (fun L=>(Raw.of L r.val).obj) (r.lay.map_congr h)
end Obj
namespace Raw
variable (K)
abbrev edge (a b:S) (X:Type) [Finite X] : Raw K S :=
 .of (.wire a b X) (wire X K)
@[simp]
lemma edge_ne (a b:S) (X:Type) [Finite X] [Nonempty X] : (edge K a b X).obj ≠ 0:=by
 rw [obj_ne]
 intro h
 have g:=congrFun h (Classical.arbitrary X,Classical.arbitrary X)
 simp [wire] at g
variable (a b:S) [Finite X]
variable [Finite I]
abbrev label (f:I → S) (X:Type) [Finite X] : Raw K S :=
 .of (.shared f X) (shared I X K)
@[simp] lemma label_ne (f:I → S) (X:Type) [Finite X] [Nonempty X] :
   (label K f X).obj ≠ 0:=by
 rw [obj_ne]
 intro h
 have g:=congrFun h (fun _=>Classical.arbitrary X)
 simp [shared] at g
end Raw
variable {L:Type} [Field L]
abbrev Raw.base (f:K →+* L) (r:Raw K S) : Raw L S :=
 .of r.lay (fun i=>f (r.val i))
lemma Raw.base_obj_zero (f:K →+* L) : (r.base f).obj = 0 ↔ r.obj = 0:=by
 rw [obj_zero,obj_zero,funext_iff,funext_iff]
 refine forall_congr' fun i => ?_
 change f (r.val i) = 0 ↔ r.val i = 0
 constructor
 · exact fun h=>of_not_not fun g=>((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
 · rintro h; rw [h,map_zero]
def Obj.base (f:K →+* L) : Obj K S →*₀ Obj L S where
 toFun:=Quotient.lift (fun r=>(r.base f).obj) (by
   intro r s h
   rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
   · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i=>congrArg f (h i)⟩)
   · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
       ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
 map_zero':=(Raw.base_obj_zero (r := .zero K S) f).mpr rfl
 map_one':=show ((Raw.one K S).base f).obj = (Raw.one L S).obj from
   congrArg (fun t=>(Raw.of (.subsingle S Unit) t).obj) (funext fun _=>map_one f)
 map_mul' x y:=by
   obtain ⟨r,rfl⟩:=x.exists_rep
   obtain ⟨s,rfl⟩:=y.exists_rep
   exact congrArg (fun t=>(Raw.of (r.lay.prod s.lay) t).obj)
     (funext fun i=>map_mul f (r.val i.1) (s.val i.2))
@[simp] lemma Raw.base_obj (f:K →+* L) : (r.base f).obj = Obj.base f r.obj:=rfl
end OAI.Transcendence.Schanuel.TensorPrice
namespace OAI.Transcendence.Tensor.Layout
def IRes {K S X Y:Type} [CommRing K] (R:Subring K)
   (L:Layout S X) (T:X → K) (M:Layout S Y) (U:Y → K) : Prop :=
 ∃ f:X × Y → R,(L.prod M).Pure f ∧ ∀ y,U y = ∑ᶠ x,T x*f (x,y)
end OAI.Transcendence.Tensor.Layout
section
variable {X Y I S K:Type} [CommRing K] {R:Subring K}
 [Finite X] [Fintype I]
open OAI.Transcendence.Tensor
variable {s:Finset S} {L:Layout S X} {M:Layout S Y}
lemma OAI.Transcendence.Tensor.Layout.IRes.sum_shared
   {T:X → K} {U:I → Y → K} (hs:s.Nonempty)
   (hL:L.supp ⊆ s) (hM:M.supp ⊆ s)
   (h : ∀ i,L.IRes R T M (U i)) :
   (L.prod (Layout.shared (Subtype.val:s → S) I)).IRes R
     (tmul T (OAI.Transcendence.Tensor.shared s I K)) M (∑ i,U i):=by
 classical
 let:=Fintype.ofFinite X
 have:Nonempty (↥s):=hs.to_subtype
 simp only [Layout.IRes,finsum_eq_sum_of_fintype] at h ⊢
 obtain ⟨f,hf⟩:=Classical.axiomOfChoice h
 obtain ⟨g,hg⟩:=Classical.axiomOfChoice fun i =>
   (hf i).1.factor_nonempty s hs
     ((L.supp_prod M).trans (Set.union_subset hL hM))
 let k (a:s) (p:(X × (s → I)) × Y) :=
   g (p.1.2 a) a (p.1.1,p.2)
 refine ⟨fun p => ∏ a,k a p,
   Layout.pure_prod (fun a _=>Layout.At.pure (s:=a.val) ?_), ?_⟩
 · intro p q e
   dsimp only [k]
   rw [e.1.2 a rfl]
   exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
 intro y
 simp only [Finset.sum_apply,Fintype.sum_prod_type,tmul_apply,
   fun i=>(hf i).2,mul_assoc, ← Finset.mul_sum,Layout.sum_shared_mul]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun x _ => ?_
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [(hg i).2, ← Finset.prod_attach]
 rfl
end
namespace OAI.Transcendence.Tensor.Layout
variable {S X Y Z K:Type} [CommRing K] {R:Subring K}
 {L:Layout S X} {M:Layout S Y} {N:Layout S Z}
 {T:X → K} {U:Y → K} {V:Z → K}
lemma ires_iff [Fintype X] :
   L.IRes R T M U ↔ ∃ f:X × Y → R,
     (L.prod M).Pure f ∧ ∀ y,U y = ∑ x,T x*f (x,y):=by
 simp only [IRes,finsum_eq_sum_of_fintype]
lemma IRes.pull [Finite X] (R:Subring K) (T:X → K)
   {f:Y → X} (hf:M.Local L f) : L.IRes R T M (fun y=>T (f y)):=by
 classical
 let:=Fintype.ofFinite X
 refine ires_iff.mpr ⟨_,pure_eq (L.local_fst M) (hf.comp (L.local_snd M)),fun y => ?_⟩
 simp [apply_ite (fun x:R=>(x:K))]
end OAI.Transcendence.Tensor.Layout
section
open OAI.Transcendence.Tensor
namespace OAI.ERH
variable {S X Y Z K:Type} [Field K] {W:Finset S → ℝ} {v:AbsoluteValue K ℝ}
namespace FlexPrice
lemma val_le_of_ires (p:FlexPrice S v) [Finite X] [Finite Y]
   {R:Subring K} (hR : ∀ a ∈ R,v a ≤ 1)
   {L:Layout S X} {M:Layout S Y} {T:X → K} {U:Y → K}
   (h:L.IRes R T M U) :
   p.val M U ≤ p.val L T:=by
 let:=Fintype.ofFinite X
 obtain ⟨k,hk,he⟩:=Layout.ires_iff.mp h
 exact p.mono_kernel (hk.hom R.subtype) (fun i=>hR _ (k i).property) he
lemma integral_bot (p:FlexPrice S v) : ∀ a ∈ (⊥ : Subring K),v a ≤ 1:=by
 intro a ha
 obtain ⟨n,rfl⟩:=Subring.mem_bot.mp ha
 exact p.ultra.apply_intCast_le_one
end FlexPrice
end OAI.ERH
end
namespace OAI.ERH.FlexPrice
open OAI.Transcendence.Tensor
variable {S K:Type} [Field K] {v:AbsoluteValue K ℝ} (p:FlexPrice S v)
def Crude (s:Finset S) : Prop :=
 ∃ c:ℝ,0 ≤ c ∧
   ∀ {X I:Type} [Finite X] [Fintype I] {L:Layout S X},
     L.supp ⊆ s →
     ∀ (T:I → X → K) {b:WithBot ℝ},(∀ i,p.val L (T i) ≤ b) →
       p.val L (∑ i,T i) ≤ b + ↑(c*Real.log (Fintype.card I))
def Fold (s:Finset S) (w:ℝ) : Prop :=
 ∀ {X I:Type} [Finite X] [Fintype I] {L:Layout S X},
   L.supp ⊆ s →
   ∀ T:I → X → K,p.val L (∑ i,T i) ≤ soft w (fun i=>p.val L (T i))
lemma Fold.crude {p:FlexPrice S v} {s:Finset S} {w:ℝ}
   (h:p.Fold s w) (hw:0 ≤ w) : p.Crude s :=
 ⟨w,hw,fun hL T _ hub=>(h hL T).trans (soft_le_add_log_card hw hub)⟩
section
variable {s:Finset S} {w:ℝ} {X I:Type} [Finite X] [Fintype I]
 {n:ℕ}
private lemma expBot_nsmul (x) (n:ℕ) : expBot (n • x) = expBot x^n:=by
 simpa using expBot_sum (Finset.range n) (fun _=>x)
open scoped Classical in
private lemma le_of_log_types (I:Type) [Fintype I] {x y:WithBot ℝ} {c:ℝ} (hc:0 ≤ c)
   (h : ∀ n:ℕ,n • x ≤ n • y + ↑(c*Real.log (Fintype.card (I → Fin (n+1))))) :
   x ≤ y:=by
 rw [← expBot_le_expBot]
 apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
 intro n
 rw [mul_comm c,Real.rpow_mul (by norm_num:(0:ℝ) ≤ 2),rpow_bits,
   Real.rpow_def_of_pos (by positivity)]
 rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
   ← expBot_add,expBot_le_expBot]
 exact h n
private abbrev word (T:I → X → K) (f:Fin n → I):=tpi (fun j=>T (f j))
end
section
variable {s:Finset S} {w:ℝ} {X I:Type} [Fintype I]
 {n:ℕ}
private lemma pow_expand (T:I → X → K) (n:ℕ) :
   tpow (∑ i,T i) n = ∑ f,word T f:=by
 funext x
 simp [word,Fintype.prod_sum]
end
section
variable {s:Finset S} {w:ℝ} {X I:Type} [Finite X]
 {n:ℕ}
private lemma word_ires (R:Subring K) (L:Layout S X) (T:I → X → K)
   {f g:Fin n → I} (h:wordType f = wordType g) :
   (L.pow n).IRes R (word T f) (L.pow n) (word T g):=by
 obtain ⟨e,he⟩:=perm_of_wordType_eq h
 have hf:(L.pow n).Local (L.pow n) (fun x j=>x (e j)) :=
   fun _ _ _ h j=>h _
 have eq:(fun x=>word T f (fun j=>x (e j))) = word T g:=by
   funext x
   exact Fintype.prod_equiv e _ _ (fun j=>by simp only [he])
 rw [← eq]
 exact Layout.IRes.pull _ _ hf
end
section
variable {s:Finset S} {w:ℝ} {X I:Type} [Finite X] [Fintype I]
 {n:ℕ}
private abbrev Fiber (a:I → Fin (n+1)) := {f // wordType f = a}
private def pot (w:ℝ) (L:Layout S X) (T:I → X → K) (a:I → Fin (n+1)) :=
 soft w fun f:Fiber a=>p.val (L.pow n) (word T f.val)
open scoped Classical in
private lemma soft_expand (w:ℝ) (L:Layout S X) (T:I → X → K) (n:ℕ) :
   n • soft w (fun i=>p.val L (T i)) =
     soft w (fun a:I → Fin (n+1)=>pot p w L T a):=by
 rw [nsmul_soft]
 simp only [pot,word,Layout.pow,p.val_tpi]
 exact soft_fiberwise w wordType _
private lemma pot_eq (w:ℝ) (L:Layout S X) (T:I → X → K)
   {a:I → Fin (n+1)} (f:Fiber a) :
   pot p w L T a = p.val (L.pow n) (word T f.val) +
     ↑(w*Real.log (Fintype.card (Fiber a))):=by
 have:Nonempty (Fiber a):=⟨f⟩
 rw [pot, ← soft_const]
 refine congrArg _ (funext fun g => ?_)
 have h:=f.property.trans g.property.symm
 exact le_antisymm (p.val_le_of_ires p.integral_bot (word_ires _ L T h))
   (p.val_le_of_ires p.integral_bot (word_ires _ L T h.symm))
lemma Crude.fold_of_shared {p:FlexPrice S v} (h:p.Crude s)
   (hs:s.Nonempty) (hw:0 ≤ w)
   (hsh : ∀ (J:Type) [Fintype J] [Nonempty J],
     p.val (Layout.shared (Subtype.val:s → S) J) (shared s J K) ≤
       ↑(w*Real.log (Fintype.card J))) :
   p.Fold s w:=by
 classical
 obtain ⟨c,hc,h⟩:=h
 intro X I _ _ L hL T
 refine le_of_log_types I hc fun n => ?_
 rw [← p.val_tpow,pow_expand, ← Fintype.sum_fiberwise wordType,soft_expand]
 have hLn:=(L.supp_pow n).trans hL
 refine h hLn _ fun a=>le_trans ?_ (le_soft hw _ a)
 rcases isEmpty_or_nonempty (Fiber a) with he | hn
 · rw [Fintype.sum_empty,p.val_zero]
   exact bot_le
 let f:=Classical.choice hn
 rw [pot_eq _ _ _ _ f]
 refine le_trans ?_ (add_le_add le_rfl (hsh (Fiber a)))
 rw [← p.val_tmul]
 exact p.val_le_of_ires p.integral_bot (Layout.IRes.sum_shared hs hLn hLn fun g =>
   word_ires _ L T (f.property.trans g.property.symm))
end
end OAI.ERH.FlexPrice
namespace OAI.ERH.Price
open OAI.Transcendence.Tensor Filter Topology
variable {A:Type} [Field A] {I:Type*} {F:I → Type} [∀ i,Field (F i)]
structure Model (l:Filter I) (φ : ∀ i,A → F i) : Prop where
 zero : ∀ᶠ i in l,φ i 0 = 0
 one : ∀ᶠ i in l,φ i 1 = 1
 add (x y:A) : ∀ᶠ i in l,φ i (x+y) = φ i x+φ i y
 mul (x y:A) : ∀ᶠ i in l,φ i (x*y) = φ i x*φ i y
variable {l:Filter I} {φ : ∀ i,A → F i}
variable {S X Y:Type} {W:Finset S → ℝ}
namespace Model
variable (m:Model l φ)
lemma sum (m:Model l φ) {J:Type*} (s:Finset J) (f:J → A) :
   ∀ᶠ i in l,φ i (∑ j ∈ s,f j) = ∑ j ∈ s,φ i (f j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using m.zero
 | insert a s ha ih =>
   filter_upwards [ih,m.add (f a) (∑ j ∈ s,f j)] with i hi h
   rw [Finset.sum_insert ha,Finset.sum_insert ha,h,hi]
lemma prod (m:Model l φ) {J:Type*} (s:Finset J) (f:J → A) :
   ∀ᶠ i in l,φ i (∏ j ∈ s,f j) = ∏ j ∈ s,φ i (f j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using m.one
 | insert a s ha ih =>
   filter_upwards [ih,m.mul (f a) (∏ j ∈ s,f j)] with i hi h
   rw [Finset.prod_insert ha,Finset.prod_insert ha,h,hi]
lemma comp_zero (m:Model l φ) : ∀ᶠ i in l,φ i ∘ (0:X → A) = 0 :=
 m.zero.mono fun _ h=>funext fun _=>h
lemma pure (m:Model l φ) [Finite X] {L:Layout S X} {T:X → A} (h:L.Pure T) :
   ∀ᶠ i in l,L.Pure (φ i ∘ T):=by
 obtain ⟨s,c,f,hf,h⟩:=h
 have eqn (x:X) : ∀ᶠ i in l,φ i (T x) = φ i c * ∏ a ∈ s,φ i (f a x):=by
   filter_upwards [m.mul c (∏ a ∈ s,f a x),m.prod s (fun a=>f a x)] with i h₁ h₂
   rw [h,h₁,h₂]
 filter_upwards [eventually_all.mpr eqn] with i hi
 exact ⟨s,φ i c,fun a x=>φ i (f a x),
   fun a x y e=>congrArg (φ i) (hf a x y e),hi⟩
lemma transfer (m:Model l φ) [Fintype X] [Finite Y] {T:X → A} {U:Y → A} {f:X × Y → A}
   (h : ∀ y,U y = ∑ x,T x*f (x,y)) :
   ∀ᶠ i in l, ∀ y,φ i (U y) = ∑ x,φ i (T x)*φ i (f (x,y)):=by
 rw [eventually_all]
 intro y
 filter_upwards [m.sum Finset.univ (fun x=>T x*f (x,y)),
   eventually_all.mpr fun x=>m.mul (T x) (f (x,y))] with i h₁ h₂
 simp only [h,h₁,h₂]
end Model
def Tracks (l:Filter I) (φ : ∀ i,A → F i)
   (w : ∀ i,AbsoluteValue (F i) ℝ) (v:AbsoluteValue A ℝ) : Prop :=
 ∀ x, ∀ᶠ i in l,w i (φ i x) = v x
variable {v:AbsoluteValue A ℝ} {w : ∀ i,AbsoluteValue (F i) ℝ}
lemma Tracks.all (h:Tracks l φ w v) [Finite X] (T:X → A) :
   ∀ᶠ i in l, ∀ x,w i (φ i (T x)) = v (T x) :=
 eventually_all.mpr fun x=>h (T x)
namespace Model
def flexPrice [l.NeBot] (m:Model l φ) (tr:Tracks l φ w v)
   (P : ∀ i,FlexPrice S (w i))
   (p : ∀ {X:Type} [Finite X],Layout S X → (X → A) → WithBot ℝ)
   (hp : ∀ {X:Type} [Finite X] (L:Layout S X) (T:X → A),
     Tendsto (fun i=>(P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
   FlexPrice S v where
 val:=p
 ultra x y:=by
   obtain ⟨i,hx,hy,hxy,e⟩:=((tr x).and ((tr y).and ((tr (x+y)).and (m.add x y)))).exists
   rw [← hxy, ← hx, ← hy,e]
   exact (P i).ultra _ _
 val_eq_bot:=by
   intro X _ L T
   constructor
   · intro hb
     funext x
     have h:logBot (v (T x)) ≤ p L T:=by
       refine ge_of_tendsto (hp L T) ?_
       filter_upwards [tr (T x)] with i hi
       rw [← hi]
       exact (P i).entry_le_val L (φ i ∘ T) x
     simpa [hb,logBot] using h
   · rintro rfl
     exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
       (m.comp_zero.mono fun i hi=>(P i).val_eq_bot.mpr hi)
 val_tmul:=by
   intro X Y _ _ L M T U
   refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
   filter_upwards [eventually_all.mpr fun z:X × Y=>m.mul (T z.1) (U z.2)] with i hi
   have he:φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U):=funext hi
   rw [he,(P i).val_tmul]
 val_smul L c T:=by
   refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _) ?_
   filter_upwards [tr c,eventually_all.mpr fun x=>m.mul c (T x)] with i hi h
   have he:φ i ∘ (c • T) = φ i c • (φ i ∘ T):=funext h
   rw [he,(P i).val_smul,hi]
 mono_kernel:=by
   intro X Y _ _ L M T U f hf hv h
   refine le_of_tendsto_of_tendsto (hp M U) (hp L T) ?_
   filter_upwards [m.pure hf,tr.all f,m.transfer h] with i hi htr h'
   exact (P i).mono_kernel hi (fun z=>(htr z).le.trans (hv z)) h'
end Model
end OAI.ERH.Price
namespace OAI.ERH.FlexPrice
open OAI.Transcendence Tensor Schanuel.TensorPrice Set Topology
variable {S K X:Type} [Field K] {v:AbsoluteValue K ℝ}
def pointwise (P:FlexPrice S v) (T:Raw K S) : WithBot ℝ:=P.val T.lay T.val
instance:TopologicalSpace (FlexPrice S v) :=
 .induced pointwise inferInstance
lemma isEmbedding_pointwise:IsEmbedding (pointwise (S:=S) (v:=v)) :=
 ⟨⟨rfl⟩,by
   rintro ⟨f,_⟩ ⟨g,_⟩ h
   suffices @f = @g by cases this; rfl
   funext X _ L T
   exact congrFun h (.of L T)⟩
lemma continuous_val [Finite X] (L:Layout S X) (T:X → K) :
   Continuous (fun P:FlexPrice S v=>P.val L T) :=
 (continuous_apply (.of L T)).comp isEmbedding_pointwise.continuous
lemma continuous_real [Finite X] (L:Layout S X) (T:X → K) :
   Continuous (fun P:FlexPrice S v=>P.real L T):=by
 by_cases h:T = 0
 · exact continuous_const.congr (f:=fun _=>(⊥ : WithBot ℝ).unbotD 0)
     (fun P=>congrArg (WithBot.unbotD 0) (P.val_eq_bot.2 h).symm)
 exact (WithBot.continuousOn_unbotD 0).comp_continuous
   (continuous_val L T) fun P=>mt P.val_eq_bot.1 h
open Filter
lemma isClosedEmbedding_pointwise :
   IsClosedEmbedding (pointwise (S:=S) (v:=v)) where
 toIsEmbedding:=isEmbedding_pointwise
 isClosed_range:=by
   refine isClosed_iff_frequently.mpr fun y hy => ?_
   let l:=comap (pointwise (v:=v)) (𝓝 y)
   have:l.NeBot:=comap_neBot_iff_frequently.2 hy
   have t:Tendsto pointwise l (𝓝 y):=tendsto_comap
   have m:Price.Model l (fun _ => @id K):=by constructor <;> simp
   exact ⟨m.flexPrice (w:=fun _=>v) (fun _ => .of_forall fun _=>rfl) id
     (fun L T=>y (.of L T))
     (fun L T=>tendsto_pi_nhds.mp t (.of L T)),rfl⟩
lemma isCompact_of_bddAbove {C:Set (FlexPrice S v)} (hc:IsClosed C)
   (h : ∀ {X:Type} [Finite X] (L:Layout S X) (T:X → K),
     ∃ z, ∀ p ∈ C,p.val L T ≤ z) :
   IsCompact C:=by
 choose hi bdd using fun T:Raw K S=>h T.lay T.val
 exact (isClosedEmbedding_pointwise.isCompact_preimage
   (isCompact_univ_pi fun T=>isCompact_Icc (a := ⊥) (b:=hi T))).of_isClosed_subset hc
     (fun p hp T _=>⟨bot_le,bdd T p hp⟩)
end OAI.ERH.FlexPrice
namespace OAI.ERH.Envelope
open OAI.Transcendence.Tensor
variable {K S X Y:Type} [Field K] (v:AbsoluteValue K ℝ)
def logSup (T:X → K) : WithBot ℝ := ⨆ x,logBot (v (T x))
section
variable [Finite X] [Finite Y]
lemma entry_le_logSup (T:X → K) (x:X) :
   logBot (v (T x)) ≤ logSup v T :=
 Finite.le_ciSup (fun x=>logBot (v (T x))) x
end
section
variable [Finite Y]
lemma logSup_le {T:X → K} {a:WithBot ℝ}
   (h : ∀ x,logBot (v (T x)) ≤ a) : logSup v T ≤ a :=
 ciSup_le' h
lemma logSup_nonpos {T:X → K} (h : ∀ x,v (T x) ≤ 1) :
   logSup v T ≤ 0 :=
 logSup_le v fun x=>(logBot_mono (v.nonneg _) (h x)).trans_eq logBot_one
end
section
variable [Finite X] [Finite Y]
lemma logSup_eq_bot (T:X → K) : logSup v T = ⊥ ↔ T = 0:=by
 constructor
 · intro h
   funext x
   have:=entry_le_logSup v T x
   rwa [h,le_bot_iff,logBot_eq_bot,v.eq_zero] at this
 · rintro rfl
   exact le_bot_iff.mp <| logSup_le v (by simp)
lemma add_logSup_le {a b:WithBot ℝ} {T:X → K}
   (h : ∀ x,a+logBot (v (T x)) ≤ b) : a+logSup v T ≤ b:=by
 rcases isEmpty_or_nonempty X with he | hn
 · rw [(logSup_eq_bot v T).mpr (Subsingleton.elim ..)]
   simp
 obtain ⟨x,hx⟩:=Finite.exists_max (fun x=>logBot (v (T x)))
 exact (add_le_add le_rfl (logSup_le v hx)).trans (h x)
lemma logSup_tmul (T:X → K) (U:Y → K) :
   logSup v (tmul T U) = logSup v T+logSup v U:=by
 apply le_antisymm
 · refine logSup_le v fun i => ?_
   rw [tmul_apply,map_mul,logBot_mul]
   exact add_le_add (entry_le_logSup ..) (entry_le_logSup ..)
 · refine add_logSup_le v fun y => ?_
   rw [add_comm]
   refine add_logSup_le v fun x => ?_
   rw [add_comm, ← logBot_mul, ← map_mul]
   exact entry_le_logSup v (tmul T U) (x,y)
lemma logSup_smul (c:K) (T:X → K) :
   logSup v (c • T) = logBot (v c)+logSup v T:=by
 apply le_antisymm
 · refine logSup_le v fun x => ?_
   rw [Pi.smul_apply,smul_eq_mul,map_mul,logBot_mul]
   exact add_le_add le_rfl (entry_le_logSup ..)
 · refine add_logSup_le v fun x => ?_
   rw [← logBot_mul, ← map_mul]
   exact entry_le_logSup v (c • T) x
variable {v} (hv:IsNonarchimedean v)
lemma logBot_sum_le (hv:IsNonarchimedean v) {I:Type*} [Fintype I] {t:I → K} {a:WithBot ℝ}
   (h : ∀ i,logBot (v (t i)) ≤ a) : logBot (v (∑ i,t i)) ≤ a:=by
 rcases isEmpty_or_nonempty I with he | hn
 · simp
 obtain ⟨i, -,hi⟩:=hv.finset_image_add_of_nonempty t Finset.univ_nonempty
 exact (logBot_mono (v.nonneg _) hi).trans (h i)
lemma logSup_sum_le (hv:IsNonarchimedean v) {I:Type*} [Fintype I] {T:I → X → K} {a:WithBot ℝ}
   (h : ∀ i,logSup v (T i) ≤ a) : logSup v (∑ i,T i) ≤ a:=by
 refine logSup_le v fun x => ?_
 rw [Finset.sum_apply]
 exact logBot_sum_le hv fun i=>(entry_le_logSup ..).trans (h i)
def cost (H:FlexPrice S (trivAV K)) : FlexPrice S v where
 ultra:=hv
 val L T:=H.val L T+logSup v T
 val_eq_bot:=by simp [H.val_eq_bot,logSup_eq_bot]
 val_tmul L M T U:=by
   rw [H.val_tmul,logSup_tmul,add_add_add_comm]
 val_smul L c T:=by
   rw [H.val_smul,logSup_smul]
   by_cases hc:c = 0
   · simp [hc]
   · rw [trivAV_eq_one hc,logBot_one,zero_add,add_left_comm]
 mono_kernel hk hi h:=by
   refine add_le_add (H.mono_kernel hk (fun _=>trivAV_le_one _) h) ?_
   refine logSup_le v fun y => ?_
   rw [h]
   refine logBot_sum_le hv fun x => ?_
   rw [map_mul]
   exact (logBot_mono (mul_nonneg (v.nonneg _) (v.nonneg _))
     (mul_le_of_le_one_right (v.nonneg _) (hi _))).trans (entry_le_logSup ..)
end
end OAI.ERH.Envelope
namespace OAI.ERH.Envelope
variable {A B:Type*} [AddCommMonoid A] [AddCommMonoid B]
def offers (f:A → ℝ) (x:A) : Set ℝ :=
 {r | ∃ (I:Type) (_:Fintype I) (y:I → A), ∑ i,y i = x ∧
   r = ∑ i,f (y i)}
def hull (f:A → ℝ) (x:A):=sInf (offers f x)
lemma single_mem_offers (f:A → ℝ) (x:A) : f x ∈ offers f x :=
 ⟨Unit,inferInstance,fun _=>x,by rw [Fintype.sum_unique],by rw [Fintype.sum_unique]⟩
lemma offers_nonempty (f:A → ℝ) (x:A) : (offers f x).Nonempty :=
 ⟨_,single_mem_offers ..⟩
variable {f:A → ℝ} {g:B → ℝ} (hf : ∀ x,0 ≤ f x)
lemma offers_lower (hf : ∀ x,0 ≤ f x) (x:A) : 0 ∈ lowerBounds (offers f x):=by
 rintro _ ⟨I,_,y,_,rfl⟩
 exact Finset.sum_nonneg fun _ _=>hf _
lemma hull_glb (hf : ∀ x,0 ≤ f x) (x:A) : IsGLB (offers f x) (hull f x) :=
 isGLB_csInf (offers_nonempty ..) ⟨_,offers_lower hf _⟩
lemma hull_nonneg (hf : ∀ x,0 ≤ f x) (x:A) : 0 ≤ hull f x:=(hull_glb hf _).2 (offers_lower hf _)
lemma hull_le (hf : ∀ x,0 ≤ f x) (x:A) : hull f x ≤ f x:=(hull_glb hf _).1 (single_mem_offers ..)
lemma hull_zero (hf : ∀ x,0 ≤ f x) : hull f 0 = 0:=by
 refine le_antisymm ((hull_glb hf _).1 ?_) (hull_nonneg hf _)
 exact ⟨Empty,inferInstance,0,by simp,by simp⟩
lemma hull_add_le (hf : ∀ x,0 ≤ f x) (x y:A) :
   hull f (x+y) ≤ hull f x+hull f y:=by
 apply ((hull_glb hf _).add (hull_glb hf _)).2
 rintro _ ⟨_,⟨I,_,z,rfl,rfl⟩,_,⟨J,_,u,rfl,rfl⟩,rfl⟩
 exact (hull_glb hf _).1 ⟨I ⊕ J,inferInstance,Sum.elim z u,by simp,by simp⟩
lemma hull_sum_le (hf : ∀ x,0 ≤ f x) {I:Type*} (s:Finset I) (x:I → A) :
   hull f (∑ i ∈ s,x i) ≤ ∑ i ∈ s,hull f (x i) :=
 Finset.apply_prod_le_sum_apply (α:=Multiplicative A) (f:=fun i => .ofAdd (x i)) s
   (fun x=>hull f x.toAdd) (hull_zero hf).le (fun _ _=>hull_add_le hf ..)
lemma hull_map_le_mul (hf : ∀ x,0 ≤ f x) (hg : ∀ y,0 ≤ g y) (e:A →+ B) {r:ℝ}
   (hr:0 ≤ r) (h : ∀ x,g (e x) ≤ r*f x) (x:A) :
   hull g (e x) ≤ r*hull f x:=by
 apply ((hull_glb hf _).mul_left hr).2
 rintro _ ⟨_,⟨I,_,y,rfl,rfl⟩,rfl⟩
 dsimp only
 rw [map_sum,Finset.mul_sum]
 exact (hull_sum_le hg ..).trans <| Finset.sum_le_sum fun _ _ =>
   (hull_le hg _).trans (h _)
lemma hull_map_le (hf : ∀ x,0 ≤ f x) (hg : ∀ y,0 ≤ g y) (e:A →+ B)
   (h : ∀ x,g (e x) ≤ f x) (x:A) :
   hull g (e x) ≤ hull f x:=by
 rw [← one_mul (hull f x)]
 exact hull_map_le_mul hf hg e zero_le_one (by simpa) x
end OAI.ERH.Envelope
namespace OAI.Transcendence.Schanuel.ThermalPrice
open Filter Topology
structure Extract (X:Type*) where
 ok:(X → ℝ) → Prop
 e:X
 act:X → X → X
 nonneg {p} : ok p → ∀ y,0 ≤ p y
 smul {p} : ok p → ∀ c:ℝ,0 ≤ c → ok (c • p)
 add {p q} : ok p → ok q → ok (p+q)
 shift {p} : ok p → ∀ x,ok (p ∘ act x)
 unit {p} : ok p → ∀ x,p (act x e) = p x
 commute {p} : ok p → ∀ x y z,p (act x (act y z)) = p (act y (act x z))
 bound (x) : ∃ C, ∀ p,ok p → p x ≤ C*p e
 closed:IsClosed {p | ok p}
namespace Extract
variable {X:Type*} (E:Extract X)
def slice:Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}
lemma compact:IsCompact E.slice:=by
 choose C h using E.bound
 have K:=isCompact_univ_pi (fun x=>isCompact_Icc (a:=(0:ℝ)) (b:=C x))
 refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
 intro p hp x _
 exact ⟨E.nonneg hp.1 x,by simpa [hp.2] using h x p hp.1⟩
def half (x:X) (a b:ℝ) : Set (X → ℝ) :=
 {p | ∀ z,a*p z ≤ b*p (E.act x z)}
def split (x:X) (a:ℝ):=E.half x a 1 ∪ E.half x (-a) (-1)
lemma closed_half (x:X) (a b:ℝ) : IsClosed (E.half x a b):=by
 unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z=>isClosed_le (by fun_prop) (by fun_prop)
lemma closed_split (x:X) (a:ℝ) : IsClosed (E.split x a) :=
 (E.closed_half ..).union (E.closed_half ..)
def keeps (p q:X → ℝ) : Prop := ∀ x a b,p ∈ E.half x a b → q ∈ E.half x a b
lemma keeps_smul {p q:X → ℝ} (h:E.keeps p q) (c:ℝ) (hc:0 ≤ c) : E.keeps p (c • q):=by
 intro x a b hp z
 simp only [Pi.smul_apply,smul_eq_mul]
 rw [mul_left_comm,mul_left_comm b]
 exact mul_le_mul_of_nonneg_left (h x a b hp z) hc
lemma keeps_add {p q r:X → ℝ} (h:E.keeps p q) (g:E.keeps p r) : E.keeps p (q+r):=by
 intro x a b hp z
 rw [Pi.add_apply,Pi.add_apply,mul_add,mul_add]
 exact add_le_add (h x a b hp z) (g x a b hp z)
lemma keeps_shift {p q:X → ℝ} (hq:E.ok q) (h:E.keeps p q) (y:X) :
   E.keeps p (q ∘ E.act y):=by
 intro x a b hp z
 rw [Function.comp_apply,Function.comp_apply,E.commute hq y x]
 exact h x a b hp _
def growth (p:X → ℝ) (x:X) (b:ℝ) : Prop :=
 ∃ᶠ n in atTop,b^n ≤ p ((E.act x)^[n] E.e)
lemma step {p} (hp:p ∈ E.slice) (x:X) {b:ℝ} (hb:0 < b) :
   ∃ q ∈ E.slice,E.keeps p q ∧ q ∈ E.split x b ∧
     (E.growth p x b → q ∈ E.half x b 1):=by
 let f (n:ℕ) (y:X):=p ((E.act x)^[n] y)/b^n
 have f0:f 0 = p:=by ext; simp [f]
 have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x):=by
   ext; simp only [f,Function.iterate_succ_apply,pow_succ,Pi.smul_apply,
     Function.comp_apply,smul_eq_mul,div_mul_eq_div_div, ← div_eq_inv_mul]
 have fo (n) : E.ok (f n) ∧ E.keeps p (f n):=by
   induction n with
   | zero=>rw [f0]; exact ⟨hp.1,fun _ _ _=>id⟩
   | succ n ih =>
     rw [fs]
     exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
       E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
 have fn n:=E.nonneg (fo n).1
 let t (n:ℕ) := ∑ i ∈ Finset.range (n+1),f i
 have t0:t 0 = p:=by simp [t,f0]
 have ts (n) : t (n+1) = t n+f (n+1):=Finset.sum_range_succ _ _
 have t1 (n) : 1 ≤ t n E.e:=by
   induction n with
   | zero=>rw [t0,hp.2]
   | succ n ih=>rw [ts,Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
 have toK (n) : E.ok (t n) ∧ E.keeps p (t n):=by
   induction n with
   | zero=>rw [t0]; exact ⟨hp.1,fun _ _ _=>id⟩
   | succ n ih =>
     rw [ts]
     exact ⟨E.add ih.1 (fo _).1,E.keeps_add ih.2 (fo _).2⟩
 have tel (n) (y) : t n (E.act x y) = b*(t n y+f (n+1) y - p y):=by
   have fact (m) : f m (E.act x y) = b*f (m+1) y:=by
     simp [fs,mul_inv_cancel_left₀ hb.ne']
   induction n with
   | zero=>simpa [t0,f0] using fact 0
   | succ n ih =>
     rw [ts,Pi.add_apply,Pi.add_apply,ih,fact]
     ring
 let g (n):=(t n E.e)⁻¹ • t n
 have tp (n):=zero_lt_one.trans_le (t1 n)
 have gm n:g n ∈ E.slice :=
   ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le,inv_mul_cancel₀ (tp n).ne'⟩
 have gk n:=E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le
 let u:=Ultrafilter.of (atTop:Filter ℕ)
 have ul:(u:Filter ℕ) ≤ atTop:=Ultrafilter.of_le _
 obtain ⟨q,hq,hq'⟩:=E.compact.ultrafilter_le_nhds (u.map g)
   (le_principal_iff.mpr (show ∀ᶠ n:ℕ in u,g n ∈ E.slice from .of_forall gm))
 have tend:Tendsto g u (𝓝 q):=hq'
 have tq:=tendsto_pi_nhds.mp tend
 refine ⟨q,hq,fun x a c h=>(E.closed_half ..).mem_of_tendsto tend
   (.of_forall fun n=>gk n x a c h), ?_⟩
 by_cases hs:Summable (fun n=>f n E.e)
 · have hng : ¬E.growth p x b:=by
     intro hg
     obtain ⟨n,hl,hr⟩:=(hg.and_eventually
       (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
     exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
   refine ⟨Or.inr ?_,fun h=>(hng h).elim⟩
   intro y
   rw [neg_mul,neg_mul,one_mul,neg_le_neg_iff, ← add_zero (q y)]
   obtain ⟨C,hC⟩:=E.bound y
   have fz:Tendsto (fun n=>f (n+1) y) u (𝓝 0):=by
     refine squeeze_zero (fun n=>fn _ _) (fun n=>hC _ (fo _).1) ?_
     simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
   refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
   simp only [g,Pi.smul_apply,smul_eq_mul]
   rw [tel,mul_left_comm]
   gcongr
   rw [mul_sub,mul_add]
   exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
     (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
 · suffices h:q ∈ E.half x b 1 from ⟨Or.inl h,fun _=>h⟩
   have ts':Tendsto (fun n=>t n E.e) u atTop:=by
     simp only [t,Finset.sum_apply]
     exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n=>fn n E.e)).mp hs).comp
       ((tendsto_add_atTop_nat 1).mono_left ul)
   intro y
   rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
   refine le_of_tendsto_of_tendsto (((tq y).sub
     (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
   simp only [g,Pi.smul_apply,smul_eq_mul,Pi.inv_apply]
   rw [tel, ← mul_sub,mul_left_comm b]
   gcongr
   · exact (inv_pos.mpr (tp n)).le
   · exact le_add_of_nonneg_right (fn _ _)
lemma split_to_mul {q} (hq:q ∈ E.slice)
   (h : ∀ x b,0 < b → q ∈ E.split x b) (x y:X) : q (E.act x y) = q x*q y:=by
 have qn:=E.nonneg hq.1
 apply le_antisymm
 · refine le_of_tendsto_of_tendsto tendsto_const_nhds
     ((tendsto_id'.mpr (nhdsWithin_le_nhds (s:=Set.Ioi (q x)))).mul_const _) ?_
   filter_upwards [self_mem_nhdsWithin] with b (hb:q x < b)
   rcases h x b ((qn _).trans_lt hb) with inc|dec
   · have:=inc E.e
     rw [E.unit hq.1,hq.2,one_mul,mul_one] at this
     exact (hb.not_ge this).elim
   · simpa using dec y
 · rcases (qn x).eq_or_lt with hx | hx
   · simpa [← hx] using qn (E.act x y)
   refine le_of_tendsto_of_tendsto
     ((tendsto_id'.mpr (nhdsWithin_le_nhds (s:=Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
   filter_upwards [Ioo_mem_nhdsLT hx] with b hb
   rcases h x b hb.1 with inc|dec
   · simpa using inc y
   · have:=dec E.e
     rw [E.unit hq.1,hq.2,neg_one_mul,mul_one,neg_le_neg_iff] at this
     exact (hb.2.not_ge this).elim
lemma find {p} (hp:p ∈ E.slice) (x:X) :
   ∃ q ∈ E.slice,(∀ y z,q (E.act y z) = q y*q z) ∧
     ∀ b,q x < b → ∀ᶠ n in atTop,p ((E.act x)^[n] E.e) < b^n:=by
 classical
 let B := {r:ℝ // 0 < r ∧ E.growth p x r}
 let target := ⋂ b:B,E.half x b.1 1
 have nt:(E.slice ∩ target).Nonempty:=by
   refine E.compact.inter_iInter_nonempty _ (fun _=>E.closed_half ..) (fun s => ?_)
   rcases s.eq_empty_or_nonempty with rfl|hne
   · exact ⟨p,hp,by simp⟩
   let b:=s.max' hne
   obtain ⟨q,hq,_,_,h⟩:=E.step hp x b.property.1
   refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
   exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
     (E.nonneg hq.1 _)).trans (h b.property.2 z)
 have ct:IsCompact (E.slice ∩ target) :=
   E.compact.inter_right (isClosed_iInter fun _=>E.closed_half ..)
 refine Exists.elim (ct.inter_iInter_nonempty
   (fun a:X × {r:ℝ // 0 < r}=>E.split a.1 a.2.1) (fun _=>E.closed_split ..) ?_) ?_
 swap
 · rintro q ⟨⟨hq,ht⟩,hs⟩
   refine ⟨q,hq,E.split_to_mul hq (fun y a ha=>Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
   intro b hb
   by_contra! hg
   have:=Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
   change b*_ ≤ _ at this
   rw [hq.2,E.unit hq.1,mul_one,one_mul] at this
   exact hb.not_ge this
 · intro s
   induction s using Finset.induction with
   | empty=>simpa using nt
   | @insert a s _ ih =>
     obtain ⟨q',⟨hq',ht'⟩,hs'⟩:=ih
     obtain ⟨q,hq,hk,hs,_⟩:=E.step hq' a.1 a.2.2
     refine ⟨q,⟨hq,Set.mem_iInter.mpr fun b=>hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
       Set.mem_iInter₂.mpr fun z hz => ?_⟩
     rcases Finset.mem_insert.mp hz with rfl|hz
     · exact hs
     · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)
end Extract
end OAI.Transcendence.Schanuel.ThermalPrice
namespace OAI.ERH.Envelope
open Filter OAI.Transcendence.Schanuel.ThermalPrice
variable {M:Type*} [CommMonoid M] {p q:M → ℝ}
def OrbitCone (p q:M → ℝ) : Prop :=
 ∀ {I:Type} [Fintype I] (a:ℝ) (b:I → ℝ) (x:M) (y:I → M),
   (∀ t,a*p (x*t) ≤ ∑ i,b i*p (y i*t)) →
     a*q x ≤ ∑ i,b i*q (y i)
namespace OrbitCone
lemma coeff_le (h:OrbitCone p q) {a b:ℝ} {x y:M}
   (hh : ∀ t,a*p (x*t) ≤ b*p (y*t)) :
   a*q x ≤ b*q y:=by
 simpa using h a (fun _:Unit=>b) x (fun _=>y) (by simpa using hh)
lemma le_mul (h:OrbitCone p q) {b:ℝ} {x y:M}
   (hh : ∀ t,p (x*t) ≤ b*p (y*t)) :
   q x ≤ b*q y:=by
 rw [← one_mul (q x)]
 apply h.coeff_le
 simpa using hh
lemma le (h:OrbitCone p q) {x y:M}
   (hh : ∀ t,p (x*t) ≤ p (y*t)) : q x ≤ q y:=by
 rw [← one_mul (q y)]
 apply h.le_mul
 simpa using hh
lemma bound (h:OrbitCone p q) (hq:q 1 = 1) {x:M} {b:ℝ}
   (hh : ∀ t,p (x*t) ≤ b*p t) : q x ≤ b:=by
 rw [← mul_one b, ← hq]
 apply h.le_mul
 simpa using hh
lemma le_sum (h:OrbitCone p q) {I:Type} [Fintype I] {x:M} {y:I → M}
   (hh : ∀ t,p (x*t) ≤ ∑ i,p (y i*t)) :
   q x ≤ ∑ i,q (y i):=by
 simpa using h 1 (fun _=>1) x y (by simpa using hh)
lemma nonneg (h:OrbitCone p q) (hp : ∀ x,0 ≤ p x) (x:M) : 0 ≤ q x:=by
 rw [← one_mul (q x), ← zero_mul (q x)]
 exact h.coeff_le fun _=>by rw [zero_mul,one_mul]; apply hp
lemma refl (p:M → ℝ) : OrbitCone p p:=by
 intro I _ a b x y h
 simpa using h 1
lemma extract (hn : ∀ x,0 ≤ p x) (hu:p 1 = 1)
   (hb : ∀ x, ∃ C, ∀ t,p (x*t) ≤ C*p t) (x:M) :
   ∃ q:M →* ℝ,OrbitCone p q ∧
     ∀ b,q x < b → ∀ᶠ n:ℕ in atTop,p (x^n) < b^n:=by
 let E:Extract M := {
   ok:=OrbitCone p
   e:=1
   act:=(· * ·)
   nonneg h:=h.nonneg hn
   smul h c hc I _ a b x y hh:=by
     simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c, ← Finset.mul_sum]
     exact mul_le_mul_of_nonneg_left (h a b x y hh) hc
   add h h' I _ a b x y hh:=by
     simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
     exact add_le_add (h a b x y hh) (h' a b x y hh)
   shift h z I _ a b x y hh :=
     h a b (z*x) (fun i=>z*y i) fun t=>by
       simpa only [mul_assoc,mul_left_comm z] using hh (z*t)
   unit _ _:=congrArg _ (mul_one _)
   commute _ _ _ _:=congrArg _ (mul_left_comm ..)
   bound z:=by
     obtain ⟨C,h⟩:=hb z
     exact ⟨C,fun q hq=>hq.le_mul (by simpa using h)⟩
   closed:=by
     simp only [OrbitCone,Set.ofPred_forall]
     repeat' refine isClosed_iInter fun _ => ?_
     exact isClosed_le (by fun_prop) (by fun_prop)
 }
 obtain ⟨q,⟨hq,h1⟩,hm,hg⟩:=E.find (p:=p) ⟨refl p,hu⟩ x
 refine ⟨⟨⟨q,h1⟩,hm⟩,hq,fun b h => ?_⟩
 simpa [E] using hg b h
end OrbitCone
end OAI.ERH.Envelope
namespace OAI.ERH.Envelope
open OAI.Transcendence Tensor Schanuel.TensorPrice Filter
private def expW (w:ℝ) (x:WithBot ℝ):=expBot (scaleBot w⁻¹ x)
private lemma expW_add (w x y) :
   expW w (x+y) = expW w x*expW w y:=by
 simp only [expW,scaleBot_add,expBot_add]
private lemma expW_zero (w) : expW w 0 = 1:=by simp [expW]
private lemma expW_bot (w) : expW w ⊥ = 0:=by simp [expW]
private lemma expW_nsmul (w) (n:ℕ) (x) : expW w (n • x) = expW w x^n:=by
 induction n with
 | zero=>rw [zero_smul,expW_zero,pow_zero]
 | succ n ih=>rw [succ_nsmul,expW_add,ih,pow_succ]
private lemma expW_soft {w} (hw:0 < w) {I:Type} [Fintype I] (f:I → WithBot ℝ) :
   expW w (soft w f) = ∑ i,expW w (f i) :=
 expBot_soft hw.ne' _
private lemma expW_nonneg (w x) : 0 ≤ expW w x:=expBot_nonneg _
private lemma expW_strictMono {w:ℝ} (hw:0 < w) : StrictMono (expW w) :=
 expBot_strictMono.comp (scaleBot_strictMono (inv_pos.mpr hw))
variable {K S X Y:Type} [Field K] {v:AbsoluteValue K ℝ}
 (p:FlexPrice S v)
private abbrev chip [Finite X] (L:Layout S X) (T:X → K) :=
 (Raw.of L T).obj
private lemma mul_chip [Finite X] [Finite Y] (L:Layout S X) (M:Layout S Y)
   (T:X → K) (U:Y → K) :
   chip L T*chip M U = chip (L.prod M) (tmul T U):=rfl
private def rate (w:ℝ) [Finite X] (L:Layout S X) : (X → K) → ℝ :=
 hull (fun T=>expW w (p.val L T))
private lemma rate_nonneg (w) [Finite X] (L:Layout S X) (T) :
   0 ≤ rate p w L T :=
 hull_nonneg (fun _=>expW_nonneg ..) _
private lemma rate_zero (w) [Finite X] (L:Layout S X) :
   rate p w L 0 = 0 :=
 hull_zero (fun _=>expW_nonneg ..)
variable {w:ℝ} (hw:0 < w)
private lemma rate_map (hw:0 < w) [Finite X] [Finite Y] {L:Layout S X} {M:Layout S Y} (e:(X → K) →+ (Y → K))
   (h : ∀ T,p.val M (e T) ≤ p.val L T) (T:X → K) :
   rate p w M (e T) ≤ rate p w L T :=
 hull_map_le (fun _=>expW_nonneg ..) (fun _=>expW_nonneg ..) e
   (fun _=>(expW_strictMono hw).monotone (h _)) T
private lemma rate_map_mul (hw:0 < w) [Finite X] [Finite Y] {L:Layout S X} {M:Layout S Y} (e:(X → K) →+ (Y → K)) {a:WithBot ℝ}
   (h : ∀ T,p.val M (e T) ≤ a+p.val L T) (T:X → K) :
   rate p w M (e T) ≤ expW w a*rate p w L T :=
 hull_map_le_mul (fun _=>expW_nonneg ..) (fun _=>expW_nonneg ..) e (expW_nonneg ..)
   (fun _=>((expW_strictMono hw).monotone (h _)).trans_eq (expW_add ..)) T
private lemma rate_pull (hw:0 < w) [Finite X] [Finite Y] {L:Layout S X} {M:Layout S Y} {f:Y → X} (hf:M.Local L f) (T:X → K) :
   rate p w M (T ∘ f) ≤ rate p w L T :=
 rate_map p hw ⟨⟨fun T=>T ∘ f,rfl⟩,fun _ _=>rfl⟩
   (fun T=>p.val_pull_le T hf) T
private lemma rate_tmul (hw:0 < w) [Finite X] [Finite Y] (L:Layout S X) (M:Layout S Y) (T U) :
   rate p w (L.prod M) (tmul T U) ≤ expW w (p.val L T)*rate p w M U :=
 rate_map_mul p hw
   ⟨⟨tmul T,funext fun _=>mul_zero _⟩,fun _ _=>funext fun _=>mul_add ..⟩
   (fun U=>(p.val_tmul L M T U).le) U
private lemma rate_smul (hw:0 < w) [Finite X] (L:Layout S X) (c:K) (T:X → K) :
   rate p w L (c • T) = expW w (logBot (v c))*rate p w L T:=by
 have h (d:K) (U:X → K) :
     rate p w L (d • U) ≤ expW w (logBot (v d))*rate p w L U :=
   rate_map_mul p hw ⟨⟨(d • ·),smul_zero _⟩,smul_add _⟩
     (fun U=>(p.val_smul L d U).le) U
 by_cases hc:c = 0
 · simp [hc,rate_zero,expW_bot]
 apply le_antisymm (h ..)
 have hh:=mul_le_mul_of_nonneg_left (h c⁻¹ (c • T)) (expW_nonneg w (logBot (v c)))
 rwa [inv_smul_smul₀ hc, ← mul_assoc, ← expW_add, ← logBot_mul, ← map_mul,
   mul_inv_cancel₀ hc,map_one,logBot_one,expW_zero,one_mul] at hh
private lemma rate_le_rel (hw:0 < w) {r s:Raw K S} (h:r.Rel s) :
   rate p w r.lay r.val ≤ rate p w s.lay s.val:=by
 rcases h with ⟨e,he,h⟩ | ⟨hr, -⟩
 · rw [funext h]
   exact rate_pull p hw he _
 · rw [hr,rate_zero]
   exact rate_nonneg ..
private def envelope:Obj K S → ℝ :=
 Quotient.lift (fun r=>rate p w r.lay r.val) fun _ _ h =>
   le_antisymm (rate_le_rel p hw h) (rate_le_rel p hw (Raw.Rel.symm h))
private lemma envelope_chip [Finite X] (L:Layout S X) (T) :
   envelope p hw (chip L T) = rate p w L T:=rfl
private lemma envelope_nonneg (x) : 0 ≤ envelope p hw x:=by
 induction x using Obj.induct
 exact rate_nonneg ..
private lemma envelope_one:envelope p hw 1 = 1:=by
 let L:=Layout.subsingle S Unit
 let T:Unit → K:=fun _=>1
 change hull (fun U=>expW w (p.val L U)) T = 1
 apply le_antisymm
 · exact (hull_le (fun _=>expW_nonneg ..) _).trans_eq (by rw [p.val_one,expW_zero])
 apply (hull_glb (fun _=>expW_nonneg ..) _).2
 rintro _ ⟨I,_,U,h,rfl⟩
 have he:=congrFun h ()
 rw [Finset.sum_apply] at he
 rcases isEmpty_or_nonempty I with he' | hn
 · simp [T] at he
 obtain ⟨i, -,hi⟩:=p.ultra.finset_image_add_of_nonempty
   (fun i=>U i ()) Finset.univ_nonempty
 rw [he,show T () = 1 from rfl,map_one] at hi
 refine le_trans ?_ (Finset.single_le_sum (fun _ _=>expW_nonneg ..) (Finset.mem_univ i))
 rw [← expW_zero w]
 exact (expW_strictMono hw).monotone
   ((logBot_one.symm.trans_le (logBot_mono zero_le_one hi)).trans (p.entry_le_val ..))
private lemma envelope_bound [Finite X] (L:Layout S X) (T) (t:Obj K S) :
   envelope p hw (chip L T*t) ≤ expW w (p.val L T)*envelope p hw t:=by
 induction t using Obj.induct
 exact rate_tmul p hw ..
section
variable {p} {hw} {q:Obj K S →* ℝ} (hq:OrbitCone (envelope p hw) q)
private lemma q_nonneg {hw:0 < w} {q:Obj K S →* ℝ} (hq:OrbitCone (envelope p hw) q) (x) : 0 ≤ q x :=
 hq.nonneg (envelope_nonneg p hw) _
private lemma q_upper {hw:0 < w} {q:Obj K S →* ℝ} (hq:OrbitCone (envelope p hw) q) [Finite X] (L:Layout S X) (T) :
   q (chip L T) ≤ expW w (p.val L T) :=
 hq.bound (map_one q) (envelope_bound p hw L T)
private lemma q_eq_zero {hw:0 < w} {q:Obj K S →* ℝ} (hq:OrbitCone (envelope p hw) q) [Finite X] (L:Layout S X) (T) :
   q (chip L T) = 0 ↔ T = 0:=by
 constructor
 · intro h
   funext x
   have lower:expW w (logBot (v (T x)))*q 1 ≤ 1*q (chip L T):=by
     apply hq.coeff_le
     rintro t
     obtain ⟨@⟨Y,_,M,U⟩,rfl⟩:=t.exists_rep
     rw [one_mul,one_mul]
     change _*rate p w M U ≤ rate p w (L.prod M) (tmul T U)
     rw [← rate_smul p hw]
     exact rate_pull p hw ((M.local_const L x).prod M.local_id) (tmul T U)
   rw [map_one,mul_one,h,one_mul, ← expW_bot w,(expW_strictMono hw).le_iff_le,
     le_bot_iff,logBot_eq_bot,v.eq_zero] at lower
   exact lower
 · rintro rfl
   exact le_antisymm (by simpa [expW_bot] using q_upper hq L 0) (q_nonneg hq _)
private lemma q_smul {hw:0 < w} {q:Obj K S →* ℝ} (hq:OrbitCone (envelope p hw) q) [Finite X] (L:Layout S X) (c:K) (T) :
   q (chip L (c • T)) = expW w (logBot (v c))*q (chip L T):=by
 have he (t) : envelope p hw (chip L (c • T)*t) =
     expW w (logBot (v c))*envelope p hw (chip L T*t):=by
   obtain ⟨@⟨Y,_,M,U⟩,rfl⟩:=t.exists_rep
   change rate p w (L.prod M) (tmul (c • T) U) = _*rate p w (L.prod M) (tmul T U)
   rw [show tmul (c • T) U = c • tmul T U from funext fun _=>mul_assoc ..,rate_smul p hw]
 apply le_antisymm (hq.le_mul fun t=>(he t).le)
 rw [← one_mul (q (chip L (c • T)))]
 exact hq.coeff_le fun t=>by rw [one_mul,he]
private lemma q_sum {hw:0 < w} {q:Obj K S →* ℝ} (hq:OrbitCone (envelope p hw) q) [Finite X] (L:Layout S X) {I:Type} [Fintype I] (T:I → X → K) :
   q (chip L (∑ i,T i)) ≤ ∑ i,q (chip L (T i)):=by
 apply hq.le_sum
 intro t
 obtain ⟨@⟨Y,_,M,U⟩,rfl⟩:=t.exists_rep
 change rate p w (L.prod M) (tmul (∑ i,T i) U) ≤ ∑ i,rate p w (L.prod M) (tmul (T i) U)
 rw [show tmul (∑ i,T i) U = ∑ i,tmul (T i) U by ext; simp [Finset.sum_mul]]
 exact hull_sum_le (fun _=>expW_nonneg ..) ..
private lemma q_mono {hw:0 < w} {q:Obj K S →* ℝ} (hq:OrbitCone (envelope p hw) q) [Fintype X] [Finite Y] {L:Layout S X} {M:Layout S Y} {T U}
   {f:X × Y → K} (hf:(L.prod M).Pure f) (hi : ∀ i,v (f i) ≤ 1)
   (h : ∀ y,U y = ∑ x,T x*f (x,y)) :
   q (chip M U) ≤ q (chip L T):=by
 apply hq.le
 intro t
 obtain ⟨@⟨Z,_,N,V⟩,rfl⟩:=t.exists_rep
 change rate p w (M.prod N) (tmul U V) ≤ rate p w (L.prod N) (tmul T V)
 let e:(X × Z → K) →+ (Y × Z → K) := {
   toFun A yz := ∑ x,A (x,yz.2)*f (x,yz.1)
   map_zero':=by ext; simp
   map_add':=by intros; ext; simp [add_mul,Finset.sum_add_distrib]
 }
 rw [show tmul U V = e (tmul T V) from funext fun (y,z)=>by
   rw [tmul_apply,h,Finset.sum_mul]
   exact Finset.sum_congr rfl fun _ _=>mul_right_comm ..]
 apply rate_map p hw e
 intro A
 have hl:((M.prod N).prod L).Local (L.prod M) (fun t=>(t.2,t.1.1)) :=
   fun _ _ _ h=>⟨h.2,h.1.1⟩
 exact p.val_le_of_pull_contract L (fun t=>(t.2,t.1.2)) _
   (fun _ _ _ h=>⟨h.2,h.1.2⟩) (hf.pull hl) (fun _=>hi _) (fun _=>rfl)
private def minorant:FlexPrice S v where
 val L T:=scaleBot w (logBot (q (chip L T)))
 ultra:=p.ultra
 val_eq_bot:=by intros; rw [scaleBot_eq_bot,logBot_eq_bot,q_eq_zero hq]
 val_tmul L M T U:=by rw [← mul_chip,map_mul,logBot_mul,scaleBot_add]
 val_smul L c T:=by
   rw [q_smul hq,logBot_mul,scaleBot_add,expW,logBot_expBot,
     scaleBot_scaleBot,mul_inv_cancel₀ hw.ne',scaleBot_one]
 mono_kernel hf hi h:=scaleBot_mono hw.le (logBot_mono (q_nonneg hq _) (q_mono hq hf hi h))
private lemma expW_minorant {hw:0 < w} {q:Obj K S →* ℝ} (hq:OrbitCone (envelope p hw) q) [Finite X] (L:Layout S X) (T) :
   expW w ((minorant hq).val L T) = q (chip L T):=by
 simp only [minorant,expW,scaleBot_scaleBot,inv_mul_cancel₀ hw.ne',
   scaleBot_one,expBot_logBot (q_nonneg hq _)]
end
lemma exists_minorant (hw:0 < w) [Finite X] (L:Layout S X) (T:X → K) :
   ∃ m:FlexPrice S v,
     (∀ {Y:Type} [Finite Y] (M:Layout S Y) (U),m.val M U ≤ p.val M U) ∧
     (∀ {Y I:Type} [Finite Y] [Fintype I] (M:Layout S Y) (U:I → Y → K),
       m.val M (∑ i,U i) ≤ soft w (fun i=>m.val M (U i))) ∧
     ∀ b:WithBot ℝ,m.val L T < b → ∀ᶠ n:ℕ in atTop,
       ∃ (I:Type) (_:Fintype I) (U:I → (Fin n → X) → K),
         ∑ i,U i = tpow T n ∧ soft w (fun i=>p.val (L.pow n) (U i)) < n • b:=by
 have hbound : ∀ x, ∃ C, ∀ t,envelope p hw (x*t) ≤ C*envelope p hw t:=by
   intro x
   induction x using Obj.induct with
   | mk r=>exact ⟨_,envelope_bound p hw r.lay r.val⟩
 obtain ⟨q,hq,hg⟩:=OrbitCone.extract (envelope_nonneg p hw) (envelope_one ..)
   hbound (chip L T)
 refine ⟨minorant hq,fun M U => ?_,fun M U => ?_,fun b hb => ?_⟩
 · rw [← (expW_strictMono hw).le_iff_le,expW_minorant]
   exact q_upper hq ..
 · rw [← (expW_strictMono hw).le_iff_le,expW_soft hw]
   simp only [expW_minorant]
   exact q_sum hq ..
 rw [← (expW_strictMono hw).lt_iff_lt,expW_minorant] at hb
 filter_upwards [hg _ hb] with n hn
 have he:chip (L.pow n) (tpow T n) = chip L T^n:=(Raw.of L T).power_obj n
 rw [← expW_nsmul, ← he,envelope_chip,rate,hull] at hn
 obtain ⟨_,⟨I,_,U,hU,rfl⟩,h⟩:=exists_lt_of_csInf_lt (offers_nonempty ..) hn
 refine ⟨I,inferInstance,U,hU, ?_⟩
 rwa [← (expW_strictMono hw).lt_iff_lt,expW_soft hw]
end OAI.ERH.Envelope
namespace OAI.ERH.Envelope
open OAI.Transcendence.Tensor Flat Filter
variable {K:Type} [Field K] (H:ColdPrice K) {v:AbsoluteValue K ℝ}
def BelowCost (p:FlexPrice Plane v) : Prop :=
 ∀ {X:Type} [Finite X] (L:Layout Plane X) (T:X → K),
   p.val L T ≤ H.val L T+logSup v T
def Admissible (p:FlexPrice Plane v) : Prop :=
 BelowCost H p ∧ ∀ s:Finset Plane,s.Nonempty → p.Fold s (width s)
abbrev Points (v:AbsoluteValue K ℝ) := {p:FlexPrice Plane v // Admissible H p}
instance:CompactSpace (Points H v):=by
 refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove ?_
   (fun L T=>⟨_,fun p hp=>hp.1 L T⟩)
 change IsClosed {p:FlexPrice Plane v | Admissible H p}
 simp only [Admissible,BelowCost,FlexPrice.Fold,Set.ofPred_and,Set.ofPred_forall]
 refine IsClosed.inter ?_ (isClosed_iInter fun s=>isClosed_iInter fun hs => ?_)
 · repeat' refine isClosed_iInter fun _ => ?_
   exact isClosed_le (FlexPrice.continuous_val ..) continuous_const
 · repeat' refine isClosed_iInter fun _ => ?_
   exact isClosed_le (FlexPrice.continuous_val ..)
     ((continuous_soft (H.width_nonneg s hs)).comp (continuous_pi fun _ =>
       FlexPrice.continuous_val ..))
variable {p:FlexPrice Plane v} {s:Finset Plane} {w:ℝ}
 {X:Type} [Finite X]
lemma upper {H:ColdPrice K} (hp:BelowCost H p)
   (L:Layout Plane X) {T:X → K} (h : ∀ x,v (T x) ≤ 1) :
   p.val L T ≤ H.val L T :=
 (hp L T).trans (add_le_of_nonpos_right (logSup_nonpos v h))
lemma cold_shared (hs:s.Nonempty) (I:Type) [Fintype I] [Nonempty I] :
   H.val (Layout.shared (Subtype.val:s → Plane) I) (shared s I K) =
     ↑(width s*Real.log (Fintype.card I)):=by
 have:=hs.to_subtype
 rw [H.val_shared,Nat.card_eq_fintype_card]
 simp
lemma admissible_of_crude {H:ColdPrice K} (hp:BelowCost H p)
   (hc : ∀ s:Finset Plane,s.Nonempty → p.Crude s) :
   Admissible H p:=by
 refine ⟨hp,fun s hs=>(hc s hs).fold_of_shared hs (H.width_nonneg _ hs) ?_⟩
 intro I _ _
 rw [← cold_shared H hs I]
 exact upper hp _ (fun _=>by unfold shared; split <;> simp)
private lemma cold_fold (hs:s.Nonempty) (hw:width s ≤ w) :
   H.Fold s w:=by
 have h:H.Fold s (width s):=fun hL T=>H.val_sum_le_soft hs hL T
 have hn:=H.width_nonneg s hs
 apply (h.crude hn).fold_of_shared hs (hn.trans hw)
 intro I _ _
 rw [cold_shared H hs I]
 exact WithBot.coe_le_coe.mpr <| mul_le_mul_of_nonneg_right hw
   (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α:=I)))
lemma split (hv:IsNonarchimedean v) (hs:s.Nonempty)
   {L:Layout Plane X} (hL:L.supp ⊆ s) (hw:width s ≤ w)
   {I:Type} [Fintype I] (U:I → X → K) {a b:ℝ}
   (h:soft w (fun i=>H.val L (U i)+logSup v (U i)) ≤ ↑(a+b)) :
   ∃ Z,H.val L Z ≤ ↑a ∧ logSup v ((∑ i,U i) - Z) ≤ ↑b:=by
 let C:I → X → K:=fun i=>if ↑b ≤ logSup v (U i) then U i else 0
 refine ⟨∑ i,C i, ?_, ?_⟩
 · rw [WithBot.coe_add] at h
   apply WithBot.le_of_add_le_add_right (WithBot.coe_ne_bot (a:=b))
   refine le_trans (add_le_add (cold_fold H hs hw hL C) le_rfl) ?_
   rw [← soft_add_const]
   refine le_trans (soft_mono ((H.width_nonneg _ hs).trans hw) ?_) h
   intro i
   dsimp only [C]
   split
   · exact add_le_add le_rfl ‹_›
   · simp
 · rw [← Finset.sum_sub_distrib]
   refine logSup_sum_le hv fun i => ?_
   dsimp only [C]
   split
   · rw [sub_self,(logSup_eq_bot ..).mpr rfl]; exact bot_le
   · rw [sub_zero]; exact le_of_not_ge ‹_›
lemma exists_approx (hv:IsNonarchimedean v) (L:Layout Plane X)
   {T:X → K} (hT:T ≠ 0) :
   ∃ p:Points H v, ∀ δ:ℝ,0 < δ → ∀ᶠ n:ℕ in atTop,
     ∃ Z,H.val (L.pow n) Z ≤ ↑(n*(H.real L T - δ)) ∧
       logSup v (tpow T n - Z) ≤ ↑(n*(p.val.real L T - H.real L T+2*δ)):=by
 let s:=insert 0 L.finite_supp.toFinset
 have hs:s.Nonempty:=Finset.insert_nonempty ..
 have hL:L.supp ⊆ s:=fun _ hx =>
   Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
 obtain ⟨w,hw⟩:=exists_gt (width s)
 have hpos:=(H.width_nonneg _ hs).trans_lt hw
 obtain ⟨p,hp,hf,hg⟩:=exists_minorant (cost hv H.toFlexPrice) hpos L T
 have hadm:Admissible H p:=by
   refine admissible_of_crude hp fun s' _ => ?_
   have hfold:p.Fold s' w:=fun _ U=>hf _ U
   exact hfold.crude hpos.le
 refine ⟨⟨p,hadm⟩,fun δ hδ => ?_⟩
 have hb:p.val L T < ↑(p.real L T+δ):=by
   rw [p.val_eq_real L hT,WithBot.coe_lt_coe]
   exact lt_add_of_pos_right _ hδ
 filter_upwards [hg _ hb] with n hn
 obtain ⟨I,_,U,he,hU⟩:=hn
 rw [← he]
 apply split H hv hs ((L.supp_pow n).trans hL) hw.le
 refine hU.le.trans_eq ?_
 rw [← WithBot.coe_nsmul,nsmul_eq_mul]
 congr 1
 ring
end OAI.ERH.Envelope
namespace OAI.ERH.Envelope
open OAI.Transcendence Tensor Arith
open Filter Topology
structure Setting (K:Type) [Field K] [NumberField K] where
 H:ColdPrice K
 height:H.height
 s:Finset (FinPlace K)
 t:ℝ
 pos:0 < t
variable {K:Type} [Field K] [NumberField K]
namespace Setting
variable (C:Setting K)
section
variable (v:C.s)
lemma ultra_aux:IsNonarchimedean (fun x=>v.val.abv x^C.t):=by
 intro x y
 rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
 · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
 · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
def av:AbsoluteValue K ℝ where
 toFun x:=v.val.abv x^C.t
 map_mul' x y:=by rw [map_mul,Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
 nonneg' x:=Real.rpow_nonneg (v.val.abv.nonneg _) _
 eq_zero' x:=by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _),C.pos.ne']
 add_le' _ _:=(C.ultra_aux v).add_le (fun _=>Real.rpow_nonneg (v.val.abv.nonneg _) _)
lemma av_apply (x:K) : C.av v x = v.val.abv x^C.t:=rfl
lemma ultra:IsNonarchimedean (C.av v):=C.ultra_aux v
private lemma av_bound {x:K} {b:ℝ} (h:logBot (C.av v x) ≤ ↑b) :
   v.val.abv x ≤ Real.exp (b/C.t):=by
 rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
   ← Real.exp_mul,div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
 rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le,logBot_exp]
end
abbrev Space:=(v:C.s) → Points C.H (C.av v)
variable {X Y:Type} [Finite X] [Finite Y]
def gap (L:Layout Plane X) (T:X → K) (v:C.s) (p:C.Space) :=
 (p v).val.real L T - C.H.real L T
def balance (L:Layout Plane X) (T:X → K) (p:C.Space) :=
 ∑ v:C.s,v.val.place.weight*C.gap L T v p
def score (L:Layout Plane X) (T:X → K) (p:C.Space) :=
 C.balance L T p+C.t*Price.arch T
lemma continuous_balance (L:Layout Plane X) (T) : Continuous (C.balance L T):=by
 unfold balance gap
 apply continuous_finsetSum
 intro v _
 exact continuous_const.mul (((FlexPrice.continuous_real L T).comp
   (continuous_subtype_val.comp (continuous_apply v))).sub continuous_const)
lemma continuous_score (L:Layout Plane X) (T) : Continuous (C.score L T) :=
 (C.continuous_balance ..).add continuous_const
lemma score_tmul (L:Layout Plane X) (M:Layout Plane Y)
   {T:X → K} {U:Y → K} (hT:T ≠ 0) (hU:U ≠ 0) :
   C.score (L.prod M) (tmul T U) = C.score L T+C.score M U:=by
 funext p
 have add (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p+C.gap M U v p:=by
   unfold gap
   rw [(p v).val.real_tmul L M hT hU,C.H.real_tmul L M hT hU,add_sub_add_comm]
 simp only [Pi.add_apply,score,balance,add,Price.arch_tmul hT hU,
   mul_add,Finset.sum_add_distrib]
 exact add_add_add_comm ..
def scores:AddSubmonoid (C.Space → ℝ) where
 carrier := {f | ∃ (X:Type) (_:Finite X) (L:Layout Plane X) (T:X → K),
   T ≠ 0 ∧ (∀ x,IsIntegral ℤ (T x)) ∧ C.score L T = f}
 add_mem':=by
   rintro _ _ ⟨X,_,L,T,hT,ht,rfl⟩ ⟨Y,_,M,U,hU,hu,rfl⟩
   exact ⟨_,inferInstance,L.prod M,tmul T U,tmul_ne_zero hT hU,
     fun _=>(ht _).mul (hu _),C.score_tmul L M hT hU⟩
 zero_mem':=by
   refine ⟨Unit,inferInstance, .subsingle _ _,1,one_ne_zero,fun _=>isIntegral_one, ?_⟩
   funext p
   rw [score,Price.arch_unit,mul_zero,add_zero]
   refine Finset.sum_eq_zero fun v _ => ?_
   rw [gap,FlexPrice.real,FlexPrice.real,show (1:Unit → K) = fun _=>1 from rfl,
     (p v).val.val_one,C.H.val_one,sub_self,mul_zero]
lemma score_mem (L:Layout Plane X) {T:X → K} (hT:T ≠ 0)
   (ht : ∀ x,IsIntegral ℤ (T x)) :
   C.score L T ∈ C.scores:=⟨_,inferInstance,L,T,hT,ht,rfl⟩
lemma win {f:C.Space → ℝ} (hf:f ∈ C.scores) : ∃ p,0 ≤ f p:=by
 obtain ⟨X,_,L,T,hT,ht,rfl⟩:=hf
 choose p hp using fun v=>exists_approx C.H (C.ultra v) L hT
 refine ⟨p, ?_⟩
 let g:=C.gap L T
 let a (δ:ℝ) (v:C.s):=(g v p+2*δ)/C.t
 let b (δ:ℝ):=(∑ v:C.s,v.val.place.weight*a δ v)+Price.arch T
 have eq:C.score L T p = C.t*b 0:=by
   unfold score balance b
   rw [mul_add,Finset.mul_sum]
   congr 1
   refine Finset.sum_congr rfl fun v _ => ?_
   dsimp only [a,g]
   rw [mul_zero,add_zero,mul_left_comm,mul_div_cancel₀ _ C.pos.ne']
 rw [eq]
 have cb:Continuous b:=by unfold b a; fun_prop
 refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s:=Set.Ioi 0)) ?_)
 filter_upwards [self_mem_nhdsWithin] with δ (hδ:0 < δ)
 apply C.height L hT ht C.s (a δ) hδ
 refine Eventually.frequently (eventually_all.mpr fun v => ?_)
 filter_upwards [hp v δ hδ] with n hn
 obtain ⟨Z,hZ,he⟩:=hn
 refine ⟨Z,hZ,fun x => ?_⟩
 dsimp only [a]
 rw [← mul_div_assoc]
 exact C.av_bound v ((entry_le_logSup ..).trans he)
end Setting
end OAI.ERH.Envelope
namespace OAI.ERH.LocalPrice.Joint
open Function Filter Topology
open scoped Classical
variable {S M:Type} {d:S → S → ℝ} {a b x:S} {t:ℝ}
def Between (d:S → S → ℝ) (a b x:S) (t:ℝ) :=
 d a x = t*d a b ∧ d x b = (1 - t)*d a b
def Pull (d:S → S → ℝ) (i:M) (a b:S) (c:ℝ) (f g:(M → S) → ℝ) :=
 ∀ z t,t ∈ Set.Icc (0:ℝ) 1 → Between d a b (z i) t →
   g z ≤ f z ∧ g z ≤ f (update z i b)+(1 - t)*c
def Splits (d:S → S → ℝ) (F:((M → S) → ℝ) → Prop) :=
 ∀ ⦃f⦄,F f → ∀ (i:M) (a b:S) (z:M → S) (c:ℝ) ⦃ε:ℝ⦄,0 < ε →
   ∃ g,F g ∧ f z ≤ g z+ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)
lemma Between.swap (dsymm : ∀ x y,d x y = d y x) (h:Between d a b x t) :
   Between d b a x (1 - t):=by
 rw [Between,dsymm b x,dsymm x a,dsymm b a,sub_sub_cancel]
 exact ⟨h.2,h.1⟩
variable {F:((M → S) → ℝ) → Prop} {f g:(M → S) → ℝ} {i:M} {z:M → S}
variable (splitter:Splits d F) (dself : ∀ x,d x x = 0) (dsymm : ∀ x y,d x y = d y x)
lemma single (splitter:Splits d F) (dsymm : ∀ x y,d x y = d y x) (hf:F f) (ht:t ∈ Set.Icc (0:ℝ) 1) (hz:Between d a b (z i) t) :
   f z ≤ (1 - t)*f (update z i a)+t*f (update z i b):=by
 refine le_of_forall_pos_le_add fun ε hε => ?_
 obtain ⟨g,_,h,hp|hp⟩ :=
   splitter hf i a b z (f (update z i a) - f (update z i b)) hε
 · linarith only [h,(hp z t ht hz).2]
 · have ht':1 - t ∈ Set.Icc (0:ℝ) 1 :=
     ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
   linarith only [h,(hp z _ ht' (hz.swap dsymm)).2]
lemma Pull.start (dself : ∀ x,d x x = 0) {c:ℝ} (h:Pull d i a b c f g) (hz:z i = a) :
   g z ≤ f z ∧ g z ≤ f (update z i b)+c:=by
 simpa only [sub_zero,one_mul] using
   h z 0 (Set.left_mem_Icc.mpr zero_le_one) (by simp [Between,hz,dself])
lemma Pull.stop (dself : ∀ x,d x x = 0) {c:ℝ} (h:Pull d i a b c f g) (hz:z i = b) :
   g z ≤ f z :=
 (h z 1 (Set.right_mem_Icc.mpr zero_le_one) (by simp [Between,hz,dself])).1
lemma couple (splitter:Splits d F) (dself : ∀ x,d x x = 0) (hf:F f) (i:M) (p q z:M → S) {ε:ℝ} (hε:0 < ε) :
   ∃ g,F g ∧ f z ≤ g z+ε ∧
     g p ≤ f p ∧ g q ≤ f q ∧
     g (update q i (p i))+g (update p i (q i)) ≤
       (f p+f q+f (update q i (p i))+f (update p i (q i)))/2:=by
 have e₁:=update_self i (p i) q
 have e₂:=update_self i (q i) p
 obtain ⟨g,hg,h,hp|hp⟩:=splitter hf i (p i) (q i) z
   ((f p - f (update p i (q i))+f (update q i (p i)) - f q)/2) hε
 · refine ⟨_,hg,h,(hp.start dself rfl).1,hp.stop dself rfl, ?_⟩
   have h₁:=(hp.start dself e₁).2
   rw [update_idem,update_eq_self] at h₁
   linarith only [h₁,hp.stop dself e₂]
 · refine ⟨_,hg,h,hp.stop dself rfl,(hp.start dself rfl).1, ?_⟩
   have h₂:=(hp.start dself e₂).2
   rw [update_idem,update_eq_self] at h₂
   linarith only [h₂,hp.stop dself e₁]
lemma Splits.joint (splitter:Splits d F) (dself : ∀ x,d x x = 0) (dsymm : ∀ x y,d x y = d y x) (s:Finset M) (ht:t ∈ Set.Icc (0:ℝ) 1)
   {p q z:M → S}
   (hz : ∀ i,Between d (p i) (q i) (z i) t)
   (hstatic : ∀ i ∉ s,p i = z i ∧ q i = z i)
   (hf:F f) :
   f z ≤ (1 - t)*f p+t*f q:=by
 induction s using Finset.induction_on generalizing p q z f with
 | empty =>
   have hp:p = z:=funext fun i=>(hstatic i (by simp)).1
   have hq:q = z:=funext fun i=>(hstatic i (by simp)).2
   rw [hp,hq]
   exact le_of_eq (by ring)
 | @insert i s _ ih =>
   let u:=fun n:ℕ=>(1 - t)*t*(1/2:ℝ)^n
   let avg:=fun (r:ℝ) (f:(M → S) → ℝ) =>
     (1 - t - r)*f p+(t - r)*f q+r*(f (update q i (p i))+f (update p i (q i)))
   suffices h : ∀ n,f z ≤ avg (u n) f by
     have hu:Tendsto u atTop (𝓝 0):=by
       simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
         (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul ((1 - t)*t)
     have hc:Continuous (fun r=>avg r f):=by unfold avg; fun_prop
     simpa [avg] using ge_of_tendsto (hc.continuousAt.tendsto.comp hu) (Eventually.of_forall h)
   have ht':=sub_nonneg.mpr ht.2
   intro n
   induction n generalizing f with
   | zero =>
     have rest (a:S) :
         f (update z i a) ≤ (1 - t)*f (update p i a)+t*f (update q i a):=by
       refine ih ?_ ?_ hf
       · intro j
         by_cases h:j = i
         · simp [Between,h,dself]
         · simpa only [update_of_ne h] using hz j
       · intro j hj
         by_cases h:j = i
         · simp [h]
         · simpa only [update_of_ne h] using hstatic j (by simp [h,hj])
     have rp:=rest (p i)
     have rq:=rest (q i)
     rw [update_eq_self] at rp rq
     unfold avg u
     linarith only [single splitter dsymm hf ht (hz i),
       mul_le_mul_of_nonneg_left rp ht',mul_le_mul_of_nonneg_left rq ht.1]
   | succ n hn =>
     have h0:0 ≤ u n:=mul_nonneg (mul_nonneg ht' ht.1) (by positivity)
     have hu:u n ≤ (1 - t)*t:=mul_le_of_le_one_right (mul_nonneg ht' ht.1)
       (pow_le_one₀ (by norm_num) (by norm_num))
     have hl:0 ≤ 1 - t - u n :=
       sub_nonneg.mpr (hu.trans (mul_le_of_le_one_right ht' ht.2))
     have hr:0 ≤ t - u n:=by linarith only [hu,sq_nonneg t]
     refine le_of_forall_pos_le_add fun ε hε => ?_
     obtain ⟨g,hg,h,hp,hq,hc⟩:=couple splitter dself hf i p q z hε
     rw [show u (n+1) = u n*(1/2) by simp only [u,pow_succ,mul_assoc]]
     have hi:=hn hg
     unfold avg at hi ⊢
     linarith only [h,hi,mul_le_mul_of_nonneg_left hp hl,mul_le_mul_of_nonneg_left hq hr,
       mul_le_mul_of_nonneg_left hc h0]
end OAI.ERH.LocalPrice.Joint
namespace OAI.Transcendence.Tensor.Layout
lemma exists_split {S X:Type} [Finite X] [Nonempty X] (L:Layout S X) (i:S) :
   ∃ (A Y:Type) (_:Finite A) (_:Finite Y) (_:Nonempty A)
     (R:Layout S Y) (e:X ≃ A × Y),Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
     L = ((atom i A).prod R).comap e:=by
 classical
 let R:=pi fun j : {j // j ≠ i}=>atom j.val (L.Leg j)
 let e:=L.legEquiv.trans (Equiv.piSplitAt i _)
 refine ⟨_,_,inferInstance, ?_,inferInstance,R,e,rfl, ?_, ?_⟩
 · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
 · rintro ⟨x,y,h⟩
   exact h fun j hij=>(j.property hij.symm).elim
 · apply (local_equiv_iff _).mp
   exact Local.prod (L.at_coord i).local_atom (local_pi fun j=>(L.at_coord j).local_atom)
lemma map_const {S I X:Type} (L:Layout S X) (a:I) :
   L.map (fun _=>a) = atom a X:=by
 refine Layout.ext fun b x y => ?_
 exact ⟨fun h e=>L.separate fun s=>h s e.symm,
   fun h _ e=>by rw [h e.symm]; exact L.refl _ _⟩
end OAI.Transcendence.Tensor.Layout
namespace OAI.ERH.LocalPrice
open OAI.Transcendence.Tensor
open Layout (atom)
variable {S I K X Y:Type} [Field K] [Finite X] [Finite Y]
 {W:Finset S → ℝ} {v:AbsoluteValue K ℝ} (p:LocalPrice W v)
private lemma via_wire (L:Layout S Y) (T:X × Y → K) (a b:S) :
   p.val ((atom b X).prod L) T ≤
     p.val ((atom a X).prod L) T+p.val (Layout.wire a b X) (wire X K):=by
 classical
 cases nonempty_fintype X
 rw [← p.val_tmul]
 exact p.val_le_of_pull_contract (atom a X)
   (fun q=>((q.2,q.1.2),(q.2,q.1.1))) (fun _=>1)
   (fun _ _ _ h=>⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩) (Layout.pure_const ..) (by simp)
   (fun _=>by simp [wire])
lemma real_on_comap (L:Layout S X) (e:Y ≃ X) (T:Y → K) :
   p.real (L.comap e) T = p.real L (T ∘ e.symm):=by
 simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e
private lemma log_card_nonneg (X:Type) : 0 ≤ Real.log (Nat.card X):=by
 by_cases h:Nat.card X = 0
 · simp [h]
 exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
section general
variable [DecidableEq S]
lemma move_leg_left (L:Layout S Y) (T:X × Y → K) (a b:S) :
   |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
     W {a,b} * Real.log (Nat.card X):=by
 by_cases hT:T = 0
 · rw [hT,p.real_zero,p.real_zero,sub_self,abs_zero]
   exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
 have:Nonempty X:=⟨(Function.ne_iff.mp hT).choose.1⟩
 have h (c d:S) :
     p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
     W {c,d} * Real.log (Nat.card X):=by
   rw [sub_le_iff_le_add', ← WithBot.coe_le_coe,WithBot.coe_add, ← p.val_eq_real _ hT,
     ← p.val_eq_real _ hT, ← p.val_wire]
   exact p.via_wire L T c d
 exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h ..,h ..⟩
lemma move_leg (L:Layout S X) (T:X × Y → K) (a b:S) :
   |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
     W {a,b} * Real.log (Nat.card Y):=by
 have h c:L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..):=by
   refine Layout.ext fun _ _ _ => ?_; exact and_comm
 rw [h,p.real_on_comap,h,p.real_on_comap]
 exact p.move_leg_left ..
end general
end OAI.ERH.LocalPrice
namespace OAI.ERH.LocalPrice.Joint
section Signs
variable (K:Type*) [CommRing K] {Q:ℕ}
def sign (i:Fin Q) (S:Finset (Fin Q)) : K :=
 (-1)^(S.filter (· < i)).card
@[simp] lemma sign_sq (i:Fin Q) (S:Finset (Fin Q)) :
   sign K i S*sign K i S = 1:=by
 simp [sign, ← mul_pow]
@[simp] lemma sign_erase_self (i:Fin Q) (S:Finset (Fin Q)) :
   sign K i (S.erase i) = sign K i S:=by
 simp [sign,Finset.filter_erase]
@[simp] lemma sign_insert_self (i:Fin Q) (S:Finset (Fin Q)) :
   sign K i (insert i S) = sign K i S:=by
 simp [sign,Finset.filter_insert]
lemma sign_insert (i j:Fin Q) (S:Finset (Fin Q)) (hi:i ∉ S) :
   sign K j (insert i S) = if i < j then -sign K j S else sign K j S:=by
 by_cases h:i < j <;> simp [sign,Finset.filter_insert,h,hi,pow_succ]
lemma sign_cancel {i j:Fin Q} {S:Finset (Fin Q)} (hij:i ≠ j)
   (hi:i ∉ S) (hj:j ∈ S) :
   sign K i S*sign K j (insert i S)+sign K j S*sign K i (S.erase j) = 0:=by
 have he:=sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
 rw [Finset.insert_erase hj] at he
 rw [sign_insert K i j S hi]
 rcases lt_or_gt_of_ne hij with h | h
 · simp only [h,not_lt_of_gt h,ite_true,ite_false] at he ⊢
   rw [he]
   ring
 · simp only [h,not_lt_of_gt h,ite_true,ite_false] at he ⊢
   rw [he]
   ring
end Signs
open scoped BigOperators
abbrev Level (Q b:ℕ) := {S:Finset (Fin Q) // S.card = b}
lemma card_level (Q b:ℕ) : Fintype.card (Level Q b) = Q.choose b:=by
 simp [Level,Fintype.card_finset_len]
variable (K:Type*) [CommRing K] {Q b:ℕ}
def create (i:Fin Q) : Matrix (Level Q (b+1)) (Level Q b) K :=
 fun U S=>if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0
def contract (j:Fin Q) : Matrix (Level Q b) (Level Q (b+1)) K :=
 fun R S=>if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0
private lemma contract_create_entry (i j:Fin Q) (R S:Level Q b) :
   (contract (b:=b) K j*create (b:=b) K i) R S =
     if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
       sign K i S.val*sign K j (insert i S.val) else 0:=by
 rw [Matrix.mul_apply]
 by_cases hi:i ∈ S.val
 · simp [create,hi]
 let U:Level Q (b+1):=⟨insert i S.val,by simp [hi,S.property]⟩
 rw [Finset.sum_eq_single U]
 · dsimp [U,create,contract]
   split_ifs <;> simp_all [mul_comm]
 · intro V _ hV
   have hne:V.val ≠ insert i S.val:=fun h=>hV (Subtype.ext h)
   simp [create,hne]
 · simp
private lemma create_contract_entry (i j:Fin Q) (R S:Level Q (b+1)) :
   (create (b:=b) K i*contract (b:=b) K j) R S =
     if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
       sign K j S.val*sign K i (S.val.erase j) else 0:=by
 rw [Matrix.mul_apply]
 by_cases hj:j ∈ S.val
 · let U:Level Q b:=⟨S.val.erase j,by rw [Finset.card_erase_of_mem hj,S.property]; rfl⟩
   rw [Finset.sum_eq_single U]
   · dsimp [U,create,contract]
     split_ifs <;> simp_all [mul_comm]
   · intro V _ hV
     have hne:V.val ≠ S.val.erase j:=fun h=>hV (Subtype.ext h)
     simp [contract,hne]
   · simp
 · simp [contract,hj]
lemma anticommutator (i j:Fin Q) :
   contract K j*create K i+create K i*contract K j =
     (if i = j then 1 else 0:Matrix (Level Q (b+1)) (Level Q (b+1)) K):=by
 ext R S
 erw [Matrix.add_apply,contract_create_entry,create_contract_entry]
 by_cases hij:i = j
 · subst j
   by_cases hi:i ∈ S.val
   · simp [hi,Finset.insert_erase hi,Matrix.one_apply,
       Subtype.ext_iff]
   · simp [hi,Finset.erase_insert hi,Matrix.one_apply,
       Subtype.ext_iff]
 · have hji:=Ne.symm hij
   by_cases hi:i ∈ S.val <;> by_cases hj:j ∈ S.val
   all_goals simp [hij,hji,hi,hj,Finset.erase_insert_of_ne hij]
   by_cases he:R.val = insert i (S.val.erase j)
   · simpa [he] using sign_cancel K hij hi hj
   · simp [he]
lemma nonempty_Level (h:b ≤ Q) : Nonempty (Level Q b) :=
 Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)
open Real in
lemma exists_level (Q:ℕ) (hq:0 < Q) {d c:ℝ}
   (h : |c| < d*log Q) :
   ∃ b,b+2 ≤ Q ∧
     d*(log (Nat.card (Level Q (b+2))) - log (Nat.card (Level Q (b+1)))) ≤ c ∧
     d*(log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b+1)))) ≤ -c:=by
 obtain ⟨k,hk,hm⟩:=Finset.exists_max_image (Finset.range (Q+1))
   (fun k=>d*log (Q.choose k) - c*k) (by simp)
 rw [Finset.mem_range] at hk
 have h₁:k ≠ 0:=by
   rintro rfl
   have:=hm 1 (by simp [hq])
   simp only [Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,Nat.cast_zero,
     mul_one,log_one,mul_zero,sub_zero] at this
   exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
 have h₂:k ≠ Q:=by
   intro hkQ
   subst k
   have:=hm (Q - 1) (by rw [Finset.mem_range]; omega)
   rw [Nat.choose_symm (by omega:1 ≤ Q),Nat.choose_one_right,Nat.choose_self,
     Nat.cast_sub (by omega:1 ≤ Q),Nat.cast_one,log_one] at this
   linarith only [this,(abs_lt.mp h).1]
 obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h₁
 have u:=hm (b+2) (by rw [Finset.mem_range]; omega)
 have l:=hm b (by rw [Finset.mem_range]; omega)
 push_cast at u l
 refine ⟨b,by omega, ?_, ?_⟩
 · simp only [Nat.card_eq_fintype_card,card_level]
   linarith only [u]
 · simp only [Nat.card_eq_fintype_card,card_level]
   linarith only [l]
end OAI.ERH.LocalPrice.Joint
namespace OAI.ERH.LocalPrice.Joint
open OAI.Transcendence.Tensor Real
variable {A Y R K:Type} [Field K] [Fintype A]
def HasCut (v:AbsoluteValue K ℝ) (T:A × Y → K)
   (U:(A × Y) × (R × R) → K) (d c:ℝ) : Prop :=
 ∃ (B:Type) (_:Fintype B) (_:Nonempty B) (f g:A → R → B → K),
   (∀ i s k,v (f i s k) ≤ 1) ∧ (∀ j t k,v (g j t k) ≤ 1) ∧
   d*(log (Nat.card B) - log (Nat.card R)) ≤ c ∧
   ∀ i y s t,U ((i,y),s,t) = ∑ j,T (j,y)*(∑ k,f i s k*g j t k)
def flipWire {X:Type} (U:X × (R × R) → K) : X × (R × R) → K :=
 fun z=>U (z.1,z.2.swap)
variable (v:AbsoluteValue K ℝ)
lemma v_create {Q b:ℕ} (i:Fin Q) (u:Level Q (b+1)) (s:Level Q b) :
   v (create K i u s) ≤ 1:=by
 unfold create
 split <;> simp [sign]
lemma v_contract {Q b:ℕ} (j:Fin Q) (u:Level Q b) (s:Level Q (b+1)) :
   v (contract K j u s) ≤ 1:=by
 unfold contract
 split <;> simp [sign]
lemma cut [Nonempty A] (T:A × Y → K) {d c:ℝ}
   (h : |c| < d*log (Nat.card A)) :
   ∃ (R:Type) (_:Fintype R) (_:Nonempty R)
     (U V:(A × Y) × (R × R) → K),
     U+flipWire V = tmul T (wire R K) ∧
     HasCut v T U d c ∧ HasCut v T V d (-c):=by
 classical
 rw [Nat.card_eq_fintype_card] at h
 let Q:=Fintype.card A
 let e:=Fintype.equivFin A
 obtain ⟨b,hb,h₁,h₂⟩:=exists_level Q Fintype.card_pos h
 let R:=Level Q (b+1)
 let U:(A × Y) × (R × R) → K:=fun ((i,y),s,t) =>
   ∑ j,T (j,y)*(contract (b:=b+1) K (e j)*create (b:=b+1) K (e i)) t s
 let V:(A × Y) × (R × R) → K:=fun ((i,y),s,t) =>
   ∑ j,T (j,y)*(create (b:=b) K (e i)*contract (b:=b) K (e j)) s t
 refine ⟨R,inferInstance,nonempty_Level (by omega),U,V, ?_, ?_, ?_⟩
 · funext ⟨⟨i,y⟩,s,t⟩
   dsimp [flipWire,U,V]
   simp only [← Finset.sum_add_distrib, ← mul_add]
   rw [Finset.sum_eq_single i]
   · erw [← Matrix.add_apply,anticommutator]
     simp [Matrix.one_apply,wire,eq_comm]
   · intro j _ hj
     erw [← Matrix.add_apply,anticommutator]
     simp [Ne.symm hj]
   · simp
 · refine ⟨Level Q (b+2),inferInstance,nonempty_Level hb,
     (fun i s k=>create K (e i) k s),(fun j t k=>contract K (e j) t k),
     (fun _ _ _=>v_create ..),(fun _ _ _=>v_contract ..),h₁, ?_⟩
   intro i y s t
   refine Finset.sum_congr rfl fun j _=>congrArg (T (j,y) * ·) ?_
   rw [Matrix.mul_apply]
   exact Finset.sum_congr rfl fun k _=>mul_comm _ _
 · exact ⟨Level Q b,inferInstance,nonempty_Level (by omega),
     (fun i s k=>create K (e i) s k),(fun j t k=>contract K (e j) k t),
     (fun _ _ _=>v_create ..),(fun _ _ _=>v_contract ..),h₂,fun _ _ _ _=>rfl⟩
end OAI.ERH.LocalPrice.Joint
namespace OAI.ERH.LocalPrice.Joint
open OAI.Transcendence.Tensor Real
open Layout (atom)
open scoped Classical
variable {S K A B R Y:Type} [Field K] {W:Finset S → ℝ} {v:AbsoluteValue K ℝ}
 (p:LocalPrice W v)
section
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
 {T:A × Y → K} {U:(A × Y) × (R × R) → K}
lemma diagram (L:Layout S Y) (x z:S) {f g:A → R → B → K}
   (hf : ∀ i s k,v (f i s k) ≤ 1) (hg : ∀ j t k,v (g j t k) ≤ 1)
   (h : ∀ i y s t,U ((i,y),s,t) = ∑ j,T (j,y)*(∑ k,f i s k*g j t k)) :
   p.val (((atom x A).prod L).prod (Layout.wire x z R)) U ≤
     p.val ((atom z A).prod L) T+p.val (Layout.wire x z B) (wire B K):=by
 rw [← p.val_tmul]
 refine p.val_le_of_pull_contract ((atom z A).prod (Layout.wire x z B))
   (fun q=>((q.2.1,q.1.1.2),q.2.2))
   (fun q=>f q.1.1.1 q.1.2.1 q.2.2.1*g q.2.1 q.1.2.2 q.2.2.2)
   (fun _ _ _ h=>⟨⟨h.2.1,h.1.1.2⟩,h.2.2⟩)
   (Layout.Pure.mul (Layout.At.pure (s:=x) ?_) (Layout.At.pure (s:=z) ?_)) ?_ ?_
 · intro q q' e; dsimp only
   rw [e.1.1.1 rfl,e.1.2.1 rfl,e.2.2.1 rfl]
 · intro q q' e; dsimp only
   rw [e.2.1 rfl,e.1.2.2 rfl,e.2.2.2 rfl]
 · intro q
   rw [map_mul]
   exact (mul_le_of_le_one_left (v.nonneg _) (hf ..)).trans (hg ..)
 · rintro ⟨⟨i,y⟩,s,t⟩
   simp [h,Fintype.sum_prod_type,wire,Finset.mul_sum]
variable {X:Type} [Finite X]
lemma val_flipWire (L:Layout S X) (a b:S) (V:X × R × R → K) :
   p.val (L.prod (Layout.wire a b R)) (flipWire V) =
     p.val (L.prod (Layout.wire b a R)) V :=
 p.val_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
   (fun _ _ _ h=>⟨h.1,h.2.2,h.2.1⟩) (fun _=>rfl)
lemma real_flipWire (L:Layout S X) (a b:S) (V:X × R × R → K) :
   p.real (L.prod (Layout.wire a b R)) (flipWire V) =
     p.real (L.prod (Layout.wire b a R)) V:=by
 simp only [FlexPrice.real,val_flipWire]
private lemma self (p:LocalPrice W v) [DecidableEq S] (a:S) : W {a,a} = 0:=by simpa using p.width_singleton a
section
variable [DecidableEq S]
lemma move_wire (L:Layout S X) (V:X × R × R → K) (a b x z:S) :
   p.real (L.prod (Layout.wire a b R)) V ≤
     p.real (L.prod (Layout.wire x z R)) V+(W {a,x} + W {z,b})*log (Nat.card R):=by
 have h (x z b:S) (V:X × R × R → K) :
     p.real (L.prod (Layout.wire x b R)) V - p.real (L.prod (Layout.wire x z R)) V
     ≤ W {b,z} * log (Nat.card R):=by
   have ha c:L.prod (Layout.wire x c R) =
       ((L.prod (atom x R)).prod (atom c R)).comap (Equiv.prodAssoc ..).symm:=by
     refine Layout.ext fun _ _ _ => ?_; exact and_assoc.symm
   rw [ha,ha,p.real_on_comap,p.real_on_comap]
   exact (le_abs_self _).trans (p.move_leg ..)
 have h':=h b x a (flipWire V)
 rw [real_flipWire,real_flipWire] at h'
 rw [Finset.pair_comm z b]
 linarith only [h',h x z b V]
variable {a b:S} {c:ℝ}
lemma HasCut.pull (L:Layout S Y) (hT:T ≠ 0) (hU:U ≠ 0)
   (hc:HasCut v T U (W {a,b}) c) {x:S} {t:ℝ} (ht:t ≤ 1)
   (hx:Between (fun a b=>W {a,b}) a b x t) :
   let bill:=p.real (((atom x A).prod L).prod (Layout.wire a b R)) U
     - W {a,b} * log (Nat.card R)
   bill ≤ p.real ((atom x A).prod L) T ∧
     bill ≤ p.real ((atom b A).prod L) T+(1-t)*c:=by
 obtain ⟨B,_,_,f,g,hf,hg,hB,h⟩:=hc
 have key (z:S) :
     p.real (((atom x A).prod L).prod (Layout.wire a b R)) U ≤
       p.real ((atom z A).prod L) T+W {x,z} * log (Nat.card B)
         + (W {a,x} + W {z,b})*log (Nat.card R):=by
   refine (move_wire p _ U a b x z).trans (add_le_add ?_ le_rfl)
   rw [← WithBot.coe_le_coe,WithBot.coe_add, ← p.val_eq_real _ hU,
     ← p.val_eq_real _ hT, ← p.val_wire]
   exact diagram p _ _ _ hf hg h
 dsimp only
 dsimp [Between] at hx
 constructor
 · have:=key x
   rw [self p,hx.1,hx.2] at this
   linarith only [this]
 · have:=key b
   rw [hx.1,hx.2,self p] at this
   linarith only [this,mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht)]
variable {M:Type}
open Function
def placed (L:Layout (S ⊕ M) X) (z:M → S) :=
 L.map (Sum.elim id z)
def Billable (f:(M → S) → ℝ) : Prop :=
 ∃ (X:Type) (_:Finite X) (L:Layout (S ⊕ M) X) (T:X → K) (k r:ℝ),
   0 < k ∧ ∀ z,p.val (placed L z) T = ↑(k*f z+r)
end
end
section
variable [Fintype A] [Fintype B] [Finite R]
 {T:A × Y → K} {U:(A × Y) × (R × R) → K}
variable {X:Type} [Finite X]
section
variable {a b:S} {c:ℝ}
variable {M:Type}
open Function
variable {f:(M → S) → ℝ} {i:M} {L:Layout (S ⊕ M) Y}
 {k r ε:ℝ} {z₀:M → S}
lemma placed_update (hi:Sum.inr i ∉ L.supp) (z:M → S) (b:S) :
   placed L (update z i b) = placed L z:=by
 refine L.map_congr ?_
 rintro (x|j) hj
 · rfl
 · exact update_of_ne (fun (h:j = i)=>hi (h ▸ hj)) ..
end
end
section
variable [Fintype A] [Fintype B] [Finite R] [Finite Y]
 {T:A × Y → K} {U:(A × Y) × (R × R) → K}
variable {X:Type} [Finite X]
section
variable [DecidableEq S]
variable {a b:S} {c:ℝ}
variable {M:Type}
open Function
variable {f:(M → S) → ℝ} {i:M} {L:Layout (S ⊕ M) Y}
 {k r ε:ℝ} {z₀:M → S}
lemma HasCut.expensive (hk:0 < k) (hT:T ≠ 0) (hi:Sum.inr i ∉ L.supp)
   (hf : ∀ z,p.real ((atom (z i) A).prod (placed L z)) T = k*f z+r)
   (hc:HasCut v T U (W {a,b}) (k*c))
   (he : ↑(k*(f z₀ - ε)+r+W {a,b} * log (Nat.card R)) ≤
     p.val (((atom (z₀ i) A).prod (placed L z₀)).prod (Layout.wire a b R)) U) :
   ∃ g,Billable p g ∧ f z₀ ≤ g z₀+ε ∧ Pull (fun x y=>W {x,y}) i a b c f g:=by
 have hU:U ≠ 0:=fun h=>(WithBot.bot_lt_coe _).not_ge
   (he.trans_eq (p.val_eq_bot.mpr h))
 let L' (z:M → S):=((atom (z i) A).prod (placed L z)).prod (Layout.wire a b R)
 let r':=r+W {a,b} * log (Nat.card R)
 let g z:=(p.real (L' z) U - r')/k
 have hg z:p.real (L' z) U = k*g z+r' :=
   (sub_eq_iff_eq_add).mp (mul_div_cancel₀ _ hk.ne').symm
 refine ⟨g, ?_, ?_, ?_⟩
 · refine ⟨_,inferInstance,
     ((atom (.inr i) A).prod L).prod (Layout.wire (.inl a) (.inl b) R),
     U,k,r',hk,fun z => ?_⟩
   simp only [placed,Layout.wire,Layout.map_prod,Layout.map_atom]
   change p.val (L' z) U = _
   rw [p.val_eq_real _ hU,hg]
 · rw [p.val_eq_real _ hU,WithBot.coe_le_coe] at he
   apply (mul_le_mul_iff_right₀ hk).mp
   have:=hg z₀
   unfold L' r' at this
   linarith only [he,this]
 · intro z t ht hbt
   have h₁:=hc.pull p (placed L z) hT hU ht.2 hbt
   have h₂:=hf (update z i b)
   rw [placed_update hi,update_self] at h₂
   dsimp only at h₁
   rw [hf,h₂] at h₁
   have:=hg z
   unfold L' r' at this
   constructor <;> apply (mul_le_mul_iff_right₀ hk).mp <;> linarith only [h₁.1,h₁.2,this]
lemma pull_self (hk:0 < k) (hi:Sum.inr i ∉ L.supp)
   (hf : ∀ z,p.real ((atom (z i) A).prod (placed L z)) T = k*f z+r)
   (hc:W {a,b} * log (Nat.card A) ≤ k*c) :
   Pull (fun x y=>W {x,y}) i a b c f f:=by
 intro z t ht hx
 dsimp [Between] at hx
 refine ⟨le_rfl,(mul_le_mul_iff_right₀ hk).mp ?_⟩
 have h₁:=(abs_sub_le_iff.mp (p.move_leg_left (placed L z) T (z i) b)).1
 have h₂:=hf (update z i b)
 rw [placed_update hi,update_self] at h₂
 rw [hf,h₂,hx.2] at h₁
 linarith only [h₁,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2)]
lemma split_step [Nonempty A]
   (hb:Billable p f) (hε:0 < ε)
   (hk:0 < k) (hi:Sum.inr i ∉ L.supp)
   (hf : ∀ z,p.val ((atom (z i) A).prod (placed L z)) T = ↑(k*f z+r))
   (s:Finset S) (ha:a ∈ s) (hb':b ∈ s)
   (hs:((atom (z₀ i) A).prod (placed L z₀)).supp ⊆ s)
   (hl:W s*log 2 ≤ k*ε) (c:ℝ) :
   ∃ g,Billable p g ∧ f z₀ ≤ g z₀+ε ∧
     (Pull (fun x y=>W {x,y}) i a b c f g ∨ Pull (fun x y=>W {x,y}) i b a (-c) f g):=by
 have hT:T ≠ 0:=fun h=>WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
 have hr z:p.real ((atom (z i) A).prod (placed L z)) T = k*f z+r:=by
   rw [← WithBot.coe_eq_coe, ← p.val_eq_real _ hT,hf]
 rcases le_or_gt (W {a,b} * log (Nat.card A)) (k*c) with hc | hc
 · exact ⟨f,hb,le_add_of_nonneg_right hε.le,Or.inl (pull_self p hk hi hr hc)⟩
 rcases le_or_gt (W {b,a} * log (Nat.card A)) (k*(-c)) with hc' | hc'
 · exact ⟨f,hb,le_add_of_nonneg_right hε.le,Or.inr (pull_self p hk hi hr hc')⟩
 rw [Finset.pair_comm,mul_neg,neg_lt] at hc'
 obtain ⟨R,_,_,U,V,he,hU,hV⟩:=cut v T (abs_lt.mpr ⟨hc',hc⟩)
 have hw:(Layout.wire a b R).supp ⊆ s :=
   (Layout.supp_prod ..).trans (Set.union_subset
     ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
     ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb')))
 have h₁:=p.val_add_le ⟨a,ha⟩ ((Layout.supp_prod ..).trans (Set.union_subset hs hw))
     U (flipWire V)
 rw [he,p.val_tmul,hf,p.val_wire, ← WithBot.coe_add,val_flipWire] at h₁
 have h₂:=WithBot.coe_le_coe.mpr (show
     (k*(f z₀ - ε)+r+W {a,b} * log (Nat.card R))+W s*log 2 ≤
     k*f z₀+r+W {a,b} * log (Nat.card R) from by linarith only [hl])
 rw [WithBot.coe_add] at h₂
 rcases le_max_iff.mp (WithBot.le_of_add_le_add_right WithBot.coe_ne_bot (h₂.trans h₁))
   with h₃ | h₃
 · obtain ⟨g,hg,he,hp⟩:=hU.expensive p hk hT hi hr h₃
   exact ⟨_,hg,he,Or.inl hp⟩
 · rw [Finset.pair_comm a b] at h₃ hV
   rw [← mul_neg] at hV
   obtain ⟨g,hg,he,hp⟩:=hV.expensive p hk hT hi hr h₃
   exact ⟨_,hg,he,Or.inr hp⟩
lemma splits:Splits (fun a b=>W {a,b}) (Billable (M:=M) p):=by
 intro f hb i a b z₀ c ε hε
 obtain ⟨X,_,L,T,k,r,hk,hf⟩:=id hb
 have:Nonempty X:=by
   have hT:T ≠ 0:=fun h=>WithBot.coe_ne_bot ((hf z₀).symm.trans (p.val_eq_bot.mpr h))
   exact ⟨(Function.ne_iff.mp hT).choose⟩
 let s:=insert a (insert b (placed L z₀).finite_supp.toFinset)
 have ha:a ∈ s:=by simp [s]
 have hs:=p.width_nonneg s ⟨a,ha⟩
 obtain ⟨n,hn⟩:=exists_nat_gt (W s*log 2/(k*ε))
 have hn₀:(0:ℝ) < n:=lt_of_le_of_lt (by positivity) hn
 have hl:W s*log 2 ≤ (n*k)*ε:=by
   rw [mul_assoc]
   exact ((div_lt_iff₀ (by positivity)).mp hn).le
 obtain ⟨A,Y,_,_,_,L',e,_,hi,hL⟩:=(L.pow n).exists_split (.inr i)
 have he z:(placed L z).pow n =
     ((atom (z i) A).prod (placed L' z)).comap e:=by
   calc
     _ = placed (L.pow n) z:=(Layout.map_pi ..).symm
     _ = _:=by rw [hL]; simp [placed]
 cases nonempty_fintype A
 apply split_step p (T:=tpow T n ∘ e.symm) (r:=n*r) hb hε (mul_pos hn₀ hk) hi
   _ s ha (by simp [s]) _ hl
 · intro z
   rw [← p.val_comap _ _ e, ← he,Function.comp_assoc,Equiv.symm_comp_self,
     Function.comp_id,p.val_tpow,hf, ← WithBot.coe_nsmul,nsmul_eq_mul,mul_add, ← mul_assoc]
 · rw [← Layout.supp_comap _ e, ← he]
   intro x hx
   have:=(placed L z₀).supp_pow n hx
   simp [s,this]
end
end
end OAI.ERH.LocalPrice.Joint
namespace OAI.ERH.LocalPrice
open OAI.Transcendence.Tensor Joint
variable {S M K X:Type} [DecidableEq S] [Field K] [Finite X] {W:Finset S → ℝ}
 {v:AbsoluteValue K ℝ} (p:LocalPrice W v)
lemma real_between (L:Layout M X) (T:X → K) (a b z:M → S)
   {t:ℝ} (ht:t ∈ Set.Icc (0:ℝ) 1)
   (h : ∀ i ∈ L.supp,W {a i,z i} = t*W {a i,b i} ∧ W {z i,b i} = (1-t)*W {a i,b i}) :
   p.real (L.map z) T ≤ (1-t)*p.real (L.map a) T+t*p.real (L.map b) T:=by
 classical
 by_cases hT:T = 0
 · simp [hT]
 have hb:Billable p (fun x=>p.real (L.map x) T):=by
   refine ⟨X,inferInstance,L.map Sum.inr,T,1,0,one_pos,fun x => ?_⟩
   rw [one_mul,add_zero,placed, ← Layout.map_comp]
   exact p.val_eq_real _ hT
 let modify (x:M → S) (i:M):=if i ∈ L.supp then x i else z i
 have he x:L.map (modify x) = L.map x:=L.map_congr (fun i hi=>if_pos hi)
 rw [← he a, ← he b]
 refine (splits p).joint (self p) (fun _ _=>congrArg W (Finset.pair_comm ..))
   L.finite_supp.toFinset ht ?_ ?_ hb
 · intro i
   by_cases hi:i ∈ L.supp
   · simpa [Between,modify,hi] using h i hi
   · simp [Between,modify,hi,p.width_singleton]
 · intro i hi
   simp only [Set.Finite.mem_toFinset] at hi
   simp [modify,hi]
end OAI.ERH.LocalPrice
namespace OAI.ERH.LocalPrice
open OAI.Transcendence.Tensor Filter Topology
variable {K M X:Type} [Field K] [Finite X] {v:AbsoluteValue K ℝ}
 (p:LocalPrice Flat.width v)
lemma convexOn_real (L:Layout M X) (T:X → K) :
   ConvexOn ℝ Set.univ (fun z=>p.real (L.map z) T):=by
 classical
 refine ⟨convex_univ, ?_⟩
 rintro h - k - a b ha hb hab
 obtain rfl:a = 1 - b:=by linarith
 refine p.real_between L T h k _ ⟨hb,by linarith⟩ ?_
 intro i _
 simp only [Flat.Cap.width_pair,dist_eq_norm,Pi.add_apply,Pi.smul_apply]
 rw [show h i - ((1 - b) • h i+b • k i) = b • (h i - k i) by module,
   show (1 - b) • h i+b • k i - k i = (1 - b) • (h i - k i) by module,
   norm_smul,Real.norm_of_nonneg hb,norm_smul,Real.norm_of_nonneg ha]
 exact ⟨rfl,rfl⟩
end OAI.ERH.LocalPrice
namespace OAI.ERH.ColdPrice
open OAI.Transcendence.Tensor
variable {K X:Type} [Field K] [Finite X] (H:ColdPrice K)
lemma translation_le (L:Layout Plane X) (T:X → K) (z:Plane) :
   H.real (L.map (· + z)) T ≤ H.real L T:=by
 by_cases hT:T = 0
 · simp [hT]
 obtain ⟨x,hx⟩:=Function.ne_iff.mp hT
 change T x ≠ 0 at hx
 have hz:H.real (Layout.atom z X) T = 0:=by
   rw [← WithBot.coe_eq_coe, ← H.val_eq_real _ hT,H.val_atom _ T x
     (fun y=>(trivAV_le_one _).trans_eq (trivAV_eq_one hx).symm),
     trivAV_eq_one hx,logBot_one,WithBot.coe_zero]
 have h2:0 < (2:ℝ)⁻¹:=by norm_num
 have hs:H.real ((L.map (· + z)).map ((2:ℝ)⁻¹ • ·)) T =
     (2:ℝ)⁻¹ * H.real (L.map (· + z)) T:=by
   rw [← WithBot.coe_eq_coe, ← H.val_eq_real _ hT,H.hom _ _ h2,
     H.val_eq_real _ hT,scaleBot_coe]
 have h:=(H.toPrice.toLocalPrice.convexOn_real L T).2
   (Set.mem_univ id) (Set.mem_univ (fun _=>z)) h2.le h2.le (by norm_num)
 dsimp only [smul_eq_mul] at h
 rw [show (2:ℝ)⁻¹ • (id:Plane → Plane)+(2:ℝ)⁻¹ • (fun _=>z) =
     (((2:ℝ)⁻¹ • ·):Plane → Plane) ∘ (· + z) by
       funext x; simp only [Pi.add_apply,Pi.smul_apply,id_eq,Function.comp_apply,smul_add],
   Layout.map_comp,hs,Layout.map_id,Layout.map_const,hz] at h
 linarith only [h]
lemma translation (L:Layout Plane X) (T:X → K) (z:Plane) :
   H.real (L.map (· + z)) T = H.real L T:=by
 apply le_antisymm (H.translation_le L T z)
 have:=H.translation_le (L.map (· + z)) T (-z)
 rwa [← Layout.map_comp,show (· + -z) ∘ (· + z) = id by ext; simp,Layout.map_id] at this
lemma val_translation (L:Layout Plane X) (T:X → K) (z:Plane) :
   H.val (L.map (· + z)) T = H.val L T:=by
 by_cases h:T = 0
 · simp [h]
 rw [H.val_eq_real _ h,H.val_eq_real _ h,H.translation]
end OAI.ERH.ColdPrice
namespace OAI.Transcendence.Schanuel.ThermalPrice
structure ScoreSystem (A:Type*) [AddCommMonoid A] (X:Type*) where
 shift:A → X → X
 base (x) : shift 0 x = x
 compose (a b x) : shift (a+b) x = shift a (shift b x)
 score:AddSubmonoid (X → ℝ)
 stable {f} : f ∈ score → ∀ a,f ∘ shift a ∈ score
 win {f} : f ∈ score → ∃ x,0 ≤ f x
namespace ScoreSystem
variable {A:Type*} [AddCommMonoid A] {X:Type*} (E:ScoreSystem A X)
def ScoreApprox (f:X → ℝ) : Prop :=
 ∀ ε:ℝ,0 < ε →
   ∃ (I:Type) (_:Fintype I) (_:Nonempty I) (a:I → A), ∃ g ∈ E.score,
     ∀ x,g x ≤ ∑ i,(f (E.shift (a i) x)+ε)
lemma score_approx {f} (h:f ∈ E.score) : E.ScoreApprox f:=by
 intro ε he
 exact ⟨Unit,inferInstance,inferInstance,fun _=>0,f,h,fun x=>by simp [E.base,he.le]⟩
lemma add {f g} (hf:E.ScoreApprox f) (hg:E.ScoreApprox g) : E.ScoreApprox (f+g):=by
 intro ε he
 obtain ⟨I,_,_,a,F,hF,fF⟩:=hf _ (half_pos he)
 obtain ⟨J,_,_,b,G,hG,gG⟩:=hg _ (half_pos he)
 refine ⟨I × J,inferInstance,inferInstance,fun p=>a p.1+b p.2,
   (∑ j,F ∘ E.shift (b j)) + ∑ i,G ∘ E.shift (a i),
   E.score.add_mem (E.score.sum_mem fun _ _=>E.stable hF _)
     (E.score.sum_mem fun _ _=>E.stable hG _),fun x => ?_⟩
 simp only [Pi.add_apply,Finset.sum_apply,Function.comp_apply]
 refine (add_le_add (Finset.sum_le_sum fun _ _=>fF _) (Finset.sum_le_sum fun _ _=>gG _)).trans ?_
 rw [Finset.sum_comm,Fintype.sum_prod_type, ← Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun i _ => ?_
 rw [← Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun j _ => ?_
 rw [← E.compose, ← E.compose,add_comm (b j) (a i)]
 exact le_of_eq (by ring)
variable [TopologicalSpace X] [CompactSpace X]
lemma pick {f} (cf:Continuous f) (hf:E.ScoreApprox f) : ∃ x,0 ≤ f x:=by
 obtain ⟨y,_⟩:=E.win E.score.zero_mem
 obtain ⟨x,_,hx⟩:=isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
 refine ⟨x, ?_⟩
 by_contra! h
 obtain ⟨I,_,_,a,g,hg,hgf⟩:=hf (-f x/2) (by linarith)
 obtain ⟨z,hz⟩:=E.win hg
 apply not_lt_of_ge (hz.trans (hgf z))
 refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
 have:f (E.shift (a i) z) ≤ f x:=hx trivial
 linarith
def penalties (E:ScoreSystem A X) : AddSubmonoid (X → ℝ) where
 carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ ∀ x,g x ≤ 0}
 zero_mem':=⟨E.score_approx E.score.zero_mem,continuous_const,fun _=>le_rfl⟩
 add_mem' hf hg:=⟨E.add hf.1 hg.1,hf.2.1.add hg.2.1,
   fun x=>add_nonpos (hf.2.2 x) (hg.2.2 x)⟩
lemma saturate {f} (cf:Continuous f) (hf:E.ScoreApprox f) :
   ∃ x,0 ≤ f x ∧ ∀ g ∈ E.penalties,g x = 0:=by
 let t (p:E.penalties) : Set X := {x | 0 ≤ f x+p.1 x}
 have htc (p) : IsClosed (t p):=isClosed_le continuous_const (cf.add p.property.2.1)
 have hd:Directed (· ⊇ ·) t:=by
   intro p q
   refine ⟨p+q, ?_, ?_⟩ <;> intro x h <;>
     change 0 ≤ f x+(p.1 x+q.1 x) at h <;> change 0 ≤ f x+_ <;>
     linarith [p.property.2.2 x,q.property.2.2 x]
 obtain ⟨x,hx⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
   (fun p=>E.pick (cf.add p.property.2.1) (E.add hf p.property.1))
   (fun p=>(htc p).isCompact) htc
 have h (g) (hg:g ∈ E.penalties) : 0 ≤ f x+g x:=Set.mem_iInter.mp hx ⟨g,hg⟩
 refine ⟨x,by simpa using h _ E.penalties.zero_mem,fun g hg => ?_⟩
 by_contra! he
 obtain ⟨n,hn⟩:=exists_nat_gt (f x / -g x)
 rw [div_lt_iff₀ (neg_pos.mpr ((hg.2.2 x).lt_of_ne he))] at hn
 have:=h _ (E.penalties.nsmul_mem hg n)
 rw [Pi.smul_apply,nsmul_eq_mul] at this
 linarith
end ScoreSystem
end OAI.Transcendence.Schanuel.ThermalPrice
section
open OAI.Transcendence Tensor
namespace OAI.ERH
variable {K:Type} [Field K]
lemma wire_ne_zero (X:Type) [Finite X] [Nonempty X] :
   wire X K ≠ 0 :=
 Schanuel.TensorPrice.Raw.obj_ne.mp (Schanuel.TensorPrice.Raw.edge_ne K () () X)
namespace FlexPrice
variable {S R:Type} {v:AbsoluteValue K ℝ} (p:FlexPrice S v)
def onSites (f:R → S) : FlexPrice R v where
 val L T:=p.val (L.map f) T
 ultra:=p.ultra
 val_eq_bot:=p.val_eq_bot
 val_tmul L M T U:=by rw [Layout.map_prod,p.val_tmul]
 val_smul L c T:=p.val_smul ..
 mono_kernel hk hi he:=p.mono_kernel (by rw [← Layout.map_prod]; exact hk.map f) hi he
lemma wire_triangle (a b c:S) (X:Type) [Finite X] [Nonempty X] :
   p.real (Layout.wire a c X) (wire X K) ≤
     p.real (Layout.wire a b X) (wire X K)+p.real (Layout.wire b c X) (wire X K):=by
 classical
 let:=Fintype.ofFinite X
 rw [← WithBot.coe_le_coe,WithBot.coe_add]
 simp only [← p.val_eq_real _ (wire_ne_zero X), ← p.val_tmul]
 exact p.val_le_of_pull_contract (Layout.atom b X)
   (fun ((x,z),y)=>((x,y),(y,z))) (fun _=>1)
   (fun _ _ _ h=>⟨⟨h.1.1,h.2⟩,h.2,h.1.2⟩) (Layout.pure_const ..)
   (by simp) (by simp [wire])
end FlexPrice
namespace Envelope
variable {v:AbsoluteValue K ℝ} {H:ColdPrice K}
private lemma admissible_shift {p:FlexPrice Plane v} (hp:Admissible H p)
   (z:Plane) : Admissible H (p.onSites (· + z)):=by
 apply admissible_of_crude
 · intro X _ L T
   rw [← H.val_translation L T z]
   exact hp.1 (L.map _) T
 · intro s hs
   let t:=s.image (· + z)
   have ht:t.Nonempty:=hs.image _
   apply FlexPrice.Fold.crude _ (H.width_nonneg t ht)
   intro X I _ _ L hL T
   have hl:(L.map (· + z)).supp ⊆ t:=by
     rw [Layout.supp_map]
     exact fun _ ⟨_,hx,he⟩=>Finset.mem_image.mpr ⟨_,hL hx,he⟩
   exact hp.2 t ht hl T
def WireTight (H:ColdPrice K) (p:FlexPrice Plane v) : Prop :=
 ∀ (a b:Plane) (X:Type) [Finite X] [Nonempty X],
   p.val (Layout.wire a b X) (wire X K) = H.val (Layout.wire a b X) (wire X K)
lemma val_wire (H:ColdPrice K) (a b:Plane) (X:Type) [Finite X] [Nonempty X] :
   H.val (Layout.wire a b X) (wire X K) = ↑(dist a b*Real.log (Nat.card X)):=by
 rw [H.val_wire,Flat.Cap.width_pair]
namespace Setting
open Schanuel.ThermalPrice
variable [NumberField K] (C:Setting K) {X:Type} [Finite X]
private def shift (z:Plane) (p:C.Space) : C.Space :=
 fun v=>⟨(p v).val.onSites (· + z),admissible_shift (p v).property z⟩
private lemma balance_shift (L:Layout Plane X) (T:X → K) (p:C.Space) (z:Plane) :
   C.balance L T (C.shift z p) = C.balance (L.map (· + z)) T p:=by
 unfold balance gap
 rw [C.H.translation]
 rfl
private def scoreSystem:ScoreSystem Plane C.Space where
 shift:=C.shift
 base p:=by
   funext v
   apply Subtype.ext
   apply FlexPrice.isEmbedding_pointwise.injective
   funext T
   simp [shift,FlexPrice.pointwise,FlexPrice.onSites,show (fun x:Plane=>x) = id from rfl,
     Layout.map_id]
 compose a b p:=by
   funext v
   apply Subtype.ext
   apply FlexPrice.isEmbedding_pointwise.injective
   funext T
   simp [shift,FlexPrice.pointwise,FlexPrice.onSites, ← Layout.map_comp,
     Function.comp_def,add_assoc]
 score:=C.scores
 stable hf z:=by
   obtain ⟨X,_,L,T,hT,ht,rfl⟩:=hf
   refine ⟨X,inferInstance,L.map (· + z),T,hT,ht, ?_⟩
   funext p
   rw [Function.comp_apply,score,score,C.balance_shift]
 win:=C.win
variable (X) [Nonempty X]
private lemma wire_nonpos (a b:Plane) (p:C.Space) (v:C.s) :
   C.gap (Layout.wire a b X) (wire X K) v p ≤ 0:=by
 unfold gap
 rw [sub_nonpos, ← WithBot.coe_le_coe, ← (p v).val.val_eq_real _ (wire_ne_zero X),
   ← C.H.val_eq_real _ (wire_ne_zero X)]
 exact upper (p v).property.1 _ fun _=>by unfold wire; split <;> simp
private abbrev wireBal (a b:Plane):=C.balance (Layout.wire a b X) (wire X K)
private lemma wireBal_nonpos (a b:Plane) (p:C.Space) : C.wireBal X a b p ≤ 0 :=
 Finset.sum_nonpos fun _ _=>mul_nonpos_of_nonneg_of_nonpos
   (Arith.Place.weight_pos _).le (C.wire_nonpos ..)
private lemma wire_triangle {a b c:Plane} (h:dist a c = dist a b+dist b c)
   (p:C.Space) :
   C.wireBal X a c p ≤ C.wireBal X a b p+C.wireBal X b c p:=by
 have he (x y:Plane) : C.H.real (Layout.wire x y X) (wire X K) =
     dist x y*Real.log (Nat.card X):=by rw [FlexPrice.real,val_wire]; rfl
 unfold wireBal balance
 rw [← Finset.sum_add_distrib]
 refine Finset.sum_le_sum fun v _ => ?_
 rw [← mul_add]
 apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
 unfold gap
 rw [he,he,he,h,add_mul, ← add_sub_add_comm]
 exact sub_le_sub ((p v).val.wire_triangle ..) le_rfl
private lemma wire_chain (a d:Plane) (p:C.Space) (n:ℕ) :
   C.wireBal X a (a+n • d) p ≤
     ∑ i:Fin n,C.wireBal X a (a+d) (C.shift (i.val • d) p):=by
 induction n with
 | zero=>rw [Fintype.sum_empty]; exact C.wireBal_nonpos ..
 | succ n ih =>
   have he:a+d+n • d = a+(n+1) • d:=by rw [succ_nsmul']; abel
   have h:dist a (a+(n+1) • d) =
       dist a (a+n • d)+dist (a+n • d) (a+(n+1) • d):=by
     have hnorm (m:ℕ) : ‖m • d‖ = m * ‖d‖ := by
       simpa only [Nat.cast_smul_eq_nsmul] using norm_smul_of_nonneg (Nat.cast_nonneg m) d
     rw [dist_self_add_right,dist_self_add_right, ← he,dist_add_right,dist_self_add_right,
       hnorm,hnorm]
     push_cast
     rw [add_mul,one_mul]
   rw [Fin.sum_univ_castSucc]
   refine (C.wire_triangle X h p).trans (add_le_add ih (le_of_eq ?_))
   unfold wireBal
   rw [C.balance_shift]
   simp [Layout.wire,he]
private lemma wire_penalty (a b:Plane) :
   C.wireBal X a b ∈ C.scoreSystem.penalties:=by
 refine ⟨?_,C.continuous_balance ..,C.wireBal_nonpos X a b⟩
 obtain ⟨d,rfl⟩ : ∃ d,b = a+d:=⟨_,(add_sub_cancel a b).symm⟩
 intro ε hε
 obtain ⟨n,hn,h⟩:=exists_nat_gt (max 0 (C.t*Price.arch (wire X K)/ε))
   |>.imp (fun _ hn=>max_lt_iff.mp hn)
 have:NeZero n:=⟨(show 0 < n from by exact_mod_cast hn).ne'⟩
 refine ⟨Fin n,inferInstance,inferInstance,(fun i=>i.val • d),_,
   C.score_mem (Layout.wire a (a+n • d) X) (wire_ne_zero X) ?_,fun p => ?_⟩
 · intro x
   unfold wire
   split
   · exact isIntegral_one
   · exact isIntegral_zero
 · rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   exact add_le_add (C.wire_chain X a d p n) ((div_lt_iff₀ hε).mp h).le
lemma exists_wire_tight {Y:Type} [Finite Y] (L:Layout Plane Y)
   {T:Y → K} (hT:T ≠ 0) (ht : ∀ y,IsIntegral ℤ (T y)) :
   ∃ p:C.Space,0 ≤ C.score L T p ∧ ∀ v,WireTight C.H (p v).val:=by
 obtain ⟨p,hp,sat⟩:=C.scoreSystem.saturate (C.continuous_score L T)
   (C.scoreSystem.score_approx (C.score_mem L hT ht))
 refine ⟨p,hp,fun v a b J _ _ => ?_⟩
 rw [(p v).val.val_eq_real _ (wire_ne_zero J),C.H.val_eq_real _ (wire_ne_zero J),
   WithBot.coe_eq_coe]
 have h:=sat _ (C.wire_penalty J a b)
 unfold wireBal balance at h
 rw [Finset.sum_eq_zero_iff_of_nonpos (fun w _ =>
   mul_nonpos_of_nonneg_of_nonpos w.val.place.weight_pos.le (C.wire_nonpos ..))] at h
 exact sub_eq_zero.mp ((mul_eq_zero.mp (h v (Finset.mem_univ _))).resolve_left
   v.val.place.weight_pos.ne')
end Setting
end Envelope
end OAI.ERH
end
namespace OAI.ERH.Envelope
open OAI.Transcendence.Tensor
private def localPrice {v:AbsoluteValue ℚ ℝ} {H:ColdPrice ℚ} (p:Points H v) (hw:WireTight H p.val) :
   LocalPrice Flat.width v where
 toFlexPrice:=p.val
 width_nonneg:=H.width_nonneg
 width_singleton:=H.width_singleton
 val_wire:=by
   intro _ a b Y _ _
   exact (hw a b Y).trans (H.val_wire a b Y)
 val_sum_le hs hL _ _ h :=
   (p.property.2 _ hs hL _).trans (soft_le_add_log_card (H.width_nonneg _ hs) h)
private def Setting.samples (C:Setting ℚ)
   (p:C.Space) (hw : ∀ v,WireTight C.H (p v).val) (v:C.s) :
   C.H.Sample (RingHom.id ℚ) C.t v where
 av:=C.av v
 price:=localPrice (p v) (hw v)
 av_map:=C.av_apply v
 upper L _ h:=upper (p v).property.1 L h
lemma thermalize (H:ColdPrice ℚ) (height:H.height) :
   H.ProductFormulaAt (RingHom.id ℚ):=by
 intro X _ L T hT h s t ht
 let C:Setting ℚ:=⟨H,height,s,t,ht⟩
 obtain ⟨p,hp,hw⟩:=C.exists_wire_tight L hT h
 exact ⟨C.samples p hw,hp⟩
end OAI.ERH.Envelope
namespace OAI.ERH.ColdPrice
open OAI.Transcendence Tensor Arith
variable {K A X:Type} [Field K] [NumberField K] [Field A] [Finite X]
lemma ProductFormulaAt.sample_nonempty {H:ColdPrice A} {i:K →+* A}
   (h:H.ProductFormulaAt i) {t:ℝ} (ht:0 < t) (v:FinPlace K) :
   Nonempty (H.Sample i t v):=by
 classical
 obtain ⟨P,_⟩:=h (Layout.atom 0 Unit) (T:=fun _=>1)
   (fun e=>one_ne_zero (congrFun e ())) (fun _=>isIntegral_one) {v} ht
 exact ⟨P ⟨v,Finset.mem_singleton_self v⟩⟩
end OAI.ERH.ColdPrice
namespace OAI.ABC.Cost.UpperPrice
open OAI.Transcendence.Tensor
variable {F X Y:Type} [Field F]
variable {R:UpperPrice F}
variable {L:Layout Plane X} {M:Layout Plane Y}
variable {T T':X → F} {U:Y → F} {b c:ℝ}
namespace Cheap
section
variable [Finite X] [Finite Y] (h:R.Cheap L T b)
lemma mono (h:R.Cheap L T b) (bc:b ≤ c) : R.Cheap L T c :=
 R.mono' h bc
lemma res (h:R.Cheap L T b) (hr:L.Res T M U) : R.Cheap M U b :=
 R.res' h hr
lemma tmul (h:R.Cheap L T b) (h':R.Cheap M U c) :
   R.Cheap (L.prod M) (tmul T U) (b+c) :=
 R.tmul' h h'
lemma tpow (h:R.Cheap L T b) (n:ℕ) :
   R.Cheap (L.pow n) (tpow T n) (n*b):=by
 simpa using R.tpi (fun (_:Fin n)=>h)
lemma neg (h:R.Cheap L T b) : R.Cheap L (-T) b:=by
 apply h.res
 change L.Res T L (fun x => -T x)
 simpa using Layout.res_mul T (L.pure_const (-1))
lemma pull (h:R.Cheap L T b) {f:Y → X} (hf:M.Local L f) :
   R.Cheap M (fun y=>T (f y)) b :=
 h.res (Layout.res_pull T hf)
lemma of_pull (h:R.Cheap L T b) (f:Y → X) (hf:M.Local L f) (he : ∀ y,U y = T (f y)) :
   R.Cheap M U b :=
 funext he ▸ h.pull hf
lemma of_pull_contract (h:R.Cheap L T b) {Z:Type} [Fintype Z] (N:Layout Plane Z)
   (f:Y × Z → X) (g:Y × Z → F)
   (hf:(M.prod N).Local L f) (hg:(M.prod N).Pure g)
   (he : ∀ y,U y = ∑ z,T (f (y,z))*g (y,z)) :
   R.Cheap M U b :=
 funext he ▸ h.res (Layout.res_pull_contract T hf hg)
variable {s:Finset Plane}
lemma add (h:R.Cheap L T b) {s:Finset Plane} (h':R.Cheap L T' c) (hs:s.Nonempty) (hL:L.supp ⊆ s) :
   R.Cheap L (T+T') (max b c+Flat.width s*Real.log 2):=by
 have hi : ∀ i,R.Cheap L (![T,T'] i) (max b c):=by
   intro i
   fin_cases i
   · exact h.mono (le_max_left ..)
   · exact h'.mono (le_max_right ..)
 simpa [Fin.sum_univ_two] using R.sum hs hL hi
lemma sub (h:R.Cheap L T b) {s:Finset Plane} (h':R.Cheap L T' c) (hs:s.Nonempty) (hL:L.supp ⊆ s) :
   R.Cheap L (T - T') (max b c+Flat.width s*Real.log 2):=by
 rw [sub_eq_add_neg]
 exact h.add h'.neg hs hL
end
end Cheap
end OAI.ABC.Cost.UpperPrice
namespace OAI.ABC.Cost
open OAI.ERH OAI.Transcendence.Tensor
variable {F:Type} [Field F]
lemma price_val_wire {v:AbsoluteValue F ℝ} (P:LocalPrice Flat.width v)
   (a b:Plane) (X:Type) [Finite X] [Nonempty X] :
   P.val (Layout.wire a b X) (wire X F) =
     ↑(dist a b*Real.log (Nat.card X)):=by
 classical
 rw [P.val_wire,Flat.Cap.width_pair]
lemma price_val_wire_le {v:AbsoluteValue F ℝ} (P:LocalPrice Flat.width v)
   (a b:Plane) (X:Type) [Finite X] :
   P.val (Layout.wire a b X) (wire X F) ≤
     ↑(dist a b*Real.log (Nat.card X)):=by
 rcases isEmpty_or_nonempty X with h | h
 · rw [show wire X F = 0 from Subsingleton.elim ..,P.val_zero]
   exact bot_le
 · exact (price_val_wire ..).le
end OAI.ABC.Cost
namespace OAI.ABC.Cost.Lift
open NumberField OAI.Transcendence Arith Tensor
open OAI.ERH
variable {X Y:Type}
section
variable {R F:Type} [CommRing R] [CommRing F] (f:R →+* F)
lemma comp_tmul (T:X → R) (U:Y → R) :
   f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
 funext fun _=>map_mul ..
lemma comp_tpi {I:Type} [Fintype I] {X:I → Type} (T : ∀ i,X i → R) :
   f ∘ tpi T = tpi (fun i=>f ∘ T i) :=
 funext fun _=>map_prod ..
lemma comp_wire :
   f ∘ wire X R = wire X F:=by
 funext x
 simp [wire]
lemma comp_sum {I:Type} [Fintype I] (T:I → X → R) :
   f ∘ (∑ i,T i) = ∑ i,f ∘ T i:=by
 funext x
 simp
variable {f}
lemma lift_pure (surj:Function.Surjective f)
   {S:Type} {L:Layout S X} {T:X → F} (h:L.Pure T) :
   ∃ U:X → R,L.Pure U ∧ f ∘ U = T:=by
 choose g hg using surj
 obtain ⟨s,c,a,ha,e⟩:=h
 refine ⟨fun x=>g c * ∏ i ∈ s,g (a i x),
   ⟨s,g c,fun i=>g ∘ a i,fun i=>(ha i).then_apply g,fun _=>rfl⟩, ?_⟩
 ext
 simp [e,hg]
end
variable {K F:Type} [Field K] [NumberField K] [Field F]
variable {H:ColdPrice K} {t:ℝ} {v:FinPlace K} {red:𝓞 K →+* F}
variable (P:H.Sample (RingHom.id K) t v) (surj:Function.Surjective red)
lemma av_le_one (x:𝓞 K) : P.av ((algebraMap (𝓞 K) K) x) ≤ 1 :=
 abv_le_one_of_isIntegral P.price.ultra x.property
def upperPrice:UpperPrice F where
 Cheap {X} _ L T c := ∃ U,red ∘ U = T ∧ P.price.val L ((algebraMap (𝓞 K) K) ∘ U) ≤ ↑c
 mono' h hb:=by
   obtain ⟨T,rfl,hT⟩:=h
   exact ⟨T,rfl,hT.trans (WithBot.coe_le_coe.mpr hb)⟩
 zero L b:=⟨0,by simp,by simp⟩
 tmul' h h':=by
   obtain ⟨T,rfl,hT⟩:=h
   obtain ⟨U,rfl,hU⟩:=h'
   refine ⟨tmul T U,comp_tmul .., ?_⟩
   rw [comp_tmul,P.price.val_tmul,WithBot.coe_add]
   exact add_le_add hT hU
 tpi h:=by
   choose T he hT using h
   cases funext he
   refine ⟨tpi T,comp_tpi .., ?_⟩
   rw [comp_tpi,P.price.val_tpi,WithBot.coe_sum]
   exact Finset.sum_le_sum (fun i _=>hT i)
 sum hs hL _ h:=by
   choose T he hT using h
   cases funext he
   refine ⟨_,comp_sum red T, ?_⟩
   rw [comp_sum,WithBot.coe_add]
   exact P.price.val_sum_le hs hL hT
 wire a b X:=by
   refine ⟨wire _ _,comp_wire .., ?_⟩
   rw [comp_wire]
   exact price_val_wire_le ..
 res':=by
   intro X Y _ _ L M _ _ _ h hr
   obtain ⟨T,rfl,hT⟩:=h
   let:=Fintype.ofFinite X
   obtain ⟨_,hp,e⟩:=(Layout.res_iff ..).mp hr
   obtain ⟨g,hg,rfl⟩:=lift_pure surj hp
   refine ⟨fun y => ∑ x,T x*g (x,y), ?_,le_trans ?_ hT⟩
   · ext; simp [e]
   · exact P.price.mono_kernel (hg.hom (algebraMap (𝓞 K) K)) (fun _=>av_le_one P _) (by simp)
variable {w:ℝ} {n:ℕ}
variable (unit : ∀ x,red x ≠ 0 → P.av ((algebraMap (𝓞 K) K) x) = 1)
variable (small : ∀ x,red x = 0 → logBot (P.av ((algebraMap (𝓞 K) K) x)) ≤ ↑(-(w*Real.log n)))
section Comparison
lemma val_nonneg (unit : ∀ x,red x ≠ 0 → P.av ((algebraMap (𝓞 K) K) x) = 1) [Finite X] (L:Layout Plane X) {T:X → 𝓞 K} (h:red ∘ T ≠ 0) :
   0 ≤ P.price.val L ((algebraMap (𝓞 K) K) ∘ T):=by
 obtain ⟨x,hx⟩:=Function.ne_iff.mp h
 refine le_trans ?_ (P.price.entry_le_val L ((algebraMap (𝓞 K) K) ∘ T) x)
 rw [Function.comp_apply,unit _ hx,logBot_one]
lemma val_sub_nonpos (small : ∀ x,red x = 0 → logBot (P.av ((algebraMap (𝓞 K) K) x)) ≤ ↑(-(w*Real.log n))) [Finite X] {L:Layout Plane X} {s:Finset Plane} (hs:s.Nonempty) (hL:L.supp ⊆ s)
   (hw:Flat.width s ≤ w) (hn:Nat.card X ≤ n)
   {T U:X → 𝓞 K} (he:red ∘ T = red ∘ U) :
   P.price.val L (((algebraMap (𝓞 K) K) ∘ T) - ((algebraMap (𝓞 K) K) ∘ U)) ≤ 0:=by
 have logle:Real.log (Nat.card X) ≤ Real.log n:=by
   by_cases hz:Nat.card X = 0
   · rw [hz,Nat.cast_zero,Real.log_zero]; exact Real.log_natCast_nonneg _
   exact Real.log_le_log (by positivity) (by exact_mod_cast hn)
 refine le_trans (P.price.val_le_of_entry_le (b := ↑(-(w*Real.log n))) hs hL ?_) ?_
 · intro x
   rw [Pi.sub_apply,Function.comp_apply,Function.comp_apply, ← map_sub]
   exact small _ (by rw [map_sub,sub_eq_zero]; exact congrFun he x)
 rw [← WithBot.coe_add, ← WithBot.coe_zero,WithBot.coe_le_coe,add_comm,
   ← sub_eq_add_neg,sub_nonpos]
 exact mul_le_mul hw logle (Real.log_natCast_nonneg _) ((P.price.width_nonneg _ hs).trans hw)
lemma val_lift_le (unit : ∀ x,red x ≠ 0 → P.av ((algebraMap (𝓞 K) K) x) = 1) (small : ∀ x,red x = 0 → logBot (P.av ((algebraMap (𝓞 K) K) x)) ≤ ↑(-(w*Real.log n))) [Finite X] {L:Layout Plane X} {s:Finset Plane} {c:ℝ} {T:X → 𝓞 K} (h:red ∘ T ≠ 0)
   (hc:(upperPrice P surj).Cheap L (red ∘ T) c)
   (hs:s.Nonempty) (hL:L.supp ⊆ s) (hw:Flat.width s ≤ w) (hn:Nat.card X ≤ n) :
   P.price.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ ↑(c+Flat.width s*Real.log 2):=by
 obtain ⟨U,he,hU⟩:=hc
 have hu:=val_nonneg P unit L (he.symm ▸ h:red ∘ U ≠ 0)
 have herr:=(val_sub_nonpos P small hs hL hw hn he.symm).trans hu
 have hadd:=P.price.val_add_le hs hL (((algebraMap (𝓞 K) K) ∘ T) - ((algebraMap (𝓞 K) K) ∘ U)) ((algebraMap (𝓞 K) K) ∘ U)
 rw [sub_add_cancel,max_eq_right herr] at hadd
 rw [WithBot.coe_add]
 exact hadd.trans (add_le_add hU le_rfl)
end Comparison
lemma hasMid (unit : ∀ x,red x ≠ 0 → P.av ((algebraMap (𝓞 K) K) x) = 1) (small : ∀ x,red x = 0 → logBot (P.av ((algebraMap (𝓞 K) K) x)) ≤ ↑(-(w*Real.log n))) : (upperPrice P surj).HasMid w n:=by
 intro X I _ L a b U u v ha hb s hs hL hw hn
 rcases eq_or_ne U 0 with rfl | h
 · exact (upperPrice P surj).zero ..
 obtain ⟨T,rfl,ha⟩:=ha
 have hb':=val_lift_le P surj unit small h hb hs hL hw hn
 refine ⟨T,rfl, ?_⟩
 by_cases hz:(algebraMap (𝓞 K) K) ∘ T = 0
 · simp [hz]
 rw [P.price.val_eq_real _ hz,WithBot.coe_le_coe] at ha hb' ⊢
 have h2:0 ≤ (2:ℝ)⁻¹:=by norm_num
 refine le_trans ((P.price.convexOn_real L ((algebraMap (𝓞 K) K) ∘ T)).2
   (Set.mem_univ a) (Set.mem_univ b) h2 h2 (by norm_num)) ?_
 dsimp only [smul_eq_mul]
 linarith only [ha,hb']
lemma exists_recovers (surj:Function.Surjective red) {w:ℝ} {n:ℕ} (unit : ∀ x,red x ≠ 0 → P.av ((algebraMap (𝓞 K) K) x) = 1) (small : ∀ x,red x = 0 → logBot (P.av ((algebraMap (𝓞 K) K) x)) ≤ ↑(-(w*Real.log n))) [Finite X] {L:Layout Plane X} {T:X → 𝓞 K}
   (hnz:(algebraMap (𝓞 K) K) ∘ T ≠ 0 → red ∘ T ≠ 0)
   (close:H.val L ((algebraMap (𝓞 K) K) ∘ T) ≤ P.price.val L ((algebraMap (𝓞 K) K) ∘ T)+1) :
   ∃ R:UpperPrice F,R.Recovers w n H red L T:=by
 refine ⟨upperPrice P surj,hasMid P surj unit small, ?_, ?_⟩
 · intro Y _ M U _ h
   exact ⟨U,rfl,(P.upper M (fun _=>av_le_one P _)).trans h⟩
 intro Y _ _ a b c hc s hs hL ha hb hw hn
 by_cases hz:(algebraMap (𝓞 K) K) ∘ T = 0
 · simp [hz]
 have hnzw:tmul (red ∘ T) (wire Y F) ≠ 0:=by
   refine tmul_ne_zero (hnz hz) ?_
   exact Function.ne_iff.mpr ⟨(Classical.ofNonempty,Classical.ofNonempty),by simp [wire]⟩
 have hsupp:(L.prod (Layout.wire a b Y)).supp ⊆ s :=
   (Layout.supp_prod ..).trans (Set.union_subset hL <|
     (Layout.supp_prod ..).trans <| Set.union_subset
       ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
       ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb)))
 rw [← comp_wire red, ← comp_tmul] at hc hnzw
 have h:=val_lift_le P surj unit small hnzw hc hs hsupp hw
   (by simpa [Nat.card_prod,sq] using hn)
 rw [comp_tmul,comp_wire,P.price.val_tmul,price_val_wire] at h
 refine le_trans (add_le_add close le_rfl) ?_
 rw [add_right_comm,WithBot.coe_add,WithBot.coe_one]
 exact add_le_add h le_rfl
end OAI.ABC.Cost.Lift
namespace OAI.ABC.Cost
open NumberField Filter OAI.Transcendence Arith Tensor
open OAI.ERH
variable {K X:Type} [Field K] [NumberField K]
variable (H:ColdPrice K) (h:H.ProductFormulaAt (RingHom.id K))
lemma eventually_close (h:H.ProductFormulaAt (RingHom.id K)) [Finite X] (L:Layout Plane X) {T:X → K}
   (hi : ∀ x,IsIntegral ℤ (T x)) {t:ℝ} (ht:0 < t) :
   ∀ᶠ v in cofinite, ∃ P:H.Sample (RingHom.id K) t v,
     H.val L T ≤ P.price.val L T+1:=by
 rcases eq_or_ne T 0 with rfl | hT
 · exact .of_forall fun v=>⟨(h.sample_nonempty ht v).some,by simp⟩
 rw [eventually_cofinite]
 by_contra bad
 let δ:ℝ:=(Module.finrank ℚ K:ℝ)⁻¹
 have hδ:0 < δ:=inv_pos.mpr (by exact_mod_cast Module.finrank_pos)
 obtain ⟨m,hm⟩:=exists_nat_gt (t*Price.arch T/δ)
 obtain ⟨s,hs,e⟩:=Set.Infinite.exists_subset_card_eq bad m
 obtain ⟨P,hP⟩:=h L hT hi s ht
 refine hP.not_gt (lt_of_le_of_lt
   (add_le_add (Finset.sum_le_sum (g:=fun _ => -δ) ?_) le_rfl) ?_)
 · intro v _
   have gap:(P v).price.real L T - H.real L T ≤ -1:=by
     by_contra! hg
     refine hs v.property ⟨P v, ?_⟩
     rw [H.val_eq_real _ hT,(P v).price.val_eq_real _ hT,
       ← WithBot.coe_one, ← WithBot.coe_add,WithBot.coe_le_coe]
     linarith only [hg]
   refine le_trans (mul_le_mul_of_nonneg_left gap v.val.place.weight_pos.le) ?_
   simpa using neg_le_neg v.val.place.inv_finrank_le_weight
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,e,nsmul_eq_mul]
 linarith only [(div_lt_iff₀ hδ).mp hm]
lemma log_av_le {v:FinPlace K} {t w:ℝ} {D:ℕ}
   (P:H.Sample (RingHom.id K) t v)
   (ht:0 < t) (hbig:w*D*v.e ≤ t)
   (x:𝓞 K) (hx:x ∈ v.asIdeal) :
   logBot (P.av (algebraMap _ K x)) ≤ ↑(-(w*Real.log ((v.resPrime.val^D:ℕ) : ℝ))):=by
 have bound:v.abv (x:K) ≤ v.step⁻¹:=by
   simpa using (v.mem_pow_iff x 1).mp (by rwa [pow_one])
 change logBot (P.av ((RingHom.id K) (x:K))) ≤ _
 rw [P.av_map]
 refine le_trans (logBot_mono (Real.rpow_nonneg (v.abv.nonneg _) _)
   (Real.rpow_le_rpow (v.abv.nonneg _) bound ht.le)) ?_
 have pos:=inv_pos.mpr v.step_pos
 rw [logBot_of_ne_zero (Real.rpow_pos_of_pos pos _).ne',WithBot.coe_le_coe,
   Real.log_rpow pos,Real.log_inv,mul_neg,neg_le_neg_iff,Nat.cast_pow,Real.log_pow,
   ← v.step_pow_e,Real.log_pow, ← mul_assoc, ← mul_assoc]
 exact mul_le_mul_of_nonneg_right hbig (Real.log_nonneg v.one_lt_step.le)
lemma eventually_unit_entry (T:X → 𝓞 K) :
   ∀ᶠ v:FinPlace K in cofinite,
     algebraMap _ K ∘ T ≠ 0 → ∃ x,T x ∉ v.asIdeal:=by
 rcases eq_or_ne (algebraMap _ K ∘ T) 0 with hz | hn
 · simp [hz]
 obtain ⟨x,hx⟩:=Function.ne_iff.mp hn
 filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_one hx)] with v hv _
 exact ⟨x,(v.abv_eq_one_iff _).mp hv⟩
lemma eventually_recovers (h:H.ProductFormulaAt (RingHom.id K)) [Finite X]
   (L:Layout Plane X) (T:X → 𝓞 K) (w:ℝ) (D:ℕ) :
   ∀ᶠ v:FinPlace K in cofinite, ∀ {F:Type} [Field F] (red:𝓞 K →+* F),
     RingHom.ker red = v.asIdeal → Function.Surjective red →
     ∃ R:UpperPrice F,R.Recovers w (v.resPrime.val^D) H red L T:=by
 let t:ℝ:=max (w*D) 1*Module.finrank ℚ K
 have hmax:=zero_lt_one.trans_le (le_max_right (w*D) 1)
 have ht:0 < t:=mul_pos hmax (by exact_mod_cast Module.finrank_pos)
 have hi : ∀ x,IsIntegral ℤ ((algebraMap _ K ∘ T) x):=fun x=>(T x).property
 filter_upwards [eventually_close H h L hi ht,eventually_unit_entry T]
   with v hP hnz F _ red ker surj
 obtain ⟨P,hP⟩:=hP
 have kernel (x) : red x = 0 ↔ x ∈ v.asIdeal:=by rw [← ker]; rfl
 refine Lift.exists_recovers P surj ?_ ?_ ?_ hP
 · intro x hx
   have hv:=(v.abv_eq_one_iff x).mpr ((kernel x).not.mp hx)
   change P.av ((RingHom.id K) (x:K)) = 1
   rw [P.av_map,hv,Real.one_rpow]
 · intro x hx
   refine log_av_le H P ht ?_ x ((kernel x).mp hx)
   have he:v.e ≤ Module.finrank ℚ K :=
     (Nat.le_mul_of_pos_right _ v.f_pos).trans v.place.deg_le_finrank
   exact mul_le_mul (le_max_left ..) (by exact_mod_cast he) (by positivity) hmax.le
 · intro hz
   obtain ⟨x,hx⟩:=hnz hz
   exact Function.ne_iff.mpr ⟨x,(kernel _).not.mpr hx⟩
lemma recovery_of_productFormulaAt (h:H.ProductFormulaAt (RingHom.id K)) : Recovery H:=by
 intro X _ L T w D
 have hcoe:=(eventually_recovers H h L T w D).filter_mono
   (comap_cofinite_le fun v=>v.resPrime.val)
 rw [← Nat.cofinite_eq_atTop]
 filter_upwards [eventually_comap.mp hcoe] with p hp _ red
 have prime:p.Prime:=Fact.out
 have pmem:(p:𝓞 K) ∈ RingHom.ker red:=by simp
 have nb:RingHom.ker red ≠ ⊥ := by
   intro h
   rw [h,Ideal.mem_bot] at pmem
   exact prime.ne_zero (by exact_mod_cast pmem)
 let v:FinPlace K:=⟨_,RingHom.ker_isPrime red,nb⟩
 have res:=(v.prime_mem_iff _ prime).mp pmem
 simpa only [res] using hp v res red rfl (ZMod.ringHom_surjective red)
end OAI.ABC.Cost
namespace OAI.ABC.Cost.StackBound
open OAI.Transcendence.Tensor OAI.ERH
open scoped Classical
variable {K α D V δ R:Type}
abbrev Shape (α D V δ R:Type):=(α × D × V × δ) × R
abbrev layout (A L M T:Plane) (α D V δ R:Type) :
   Layout Plane (Shape α D V δ R) :=
 ((Layout.atom A α).prod
   ((.atom L D:Layout Plane D).prod
     ((Layout.atom M V).prod (.atom T δ)))).prod (.atom T R)
def fee (A L M T:Plane) (α D δ:Type) : ℝ :=
 dist A L*Real.log (Nat.card α) +
 dist L M*Real.log (Nat.card D) +
 dist M T*Real.log (Nat.card δ)
def benchmark (A L M T:Plane) (α D δ R:Type) : ℝ :=
 fee A L M T α D δ+dist M T*Real.log (Nat.card R)
def Copied [Zero K] (z:Shape α D V δ R → K) (mask:D → α) : Prop :=
 ∀ a x v b i,z ((a,x,v,b),i) ≠ 0 → a = mask x
def Balanced (mask:D → α) : Prop :=
 ∃ (I:Type) (_:Finite I) (_:Nonempty I) (e:D ≃ α × I), ∀ x,(e x).1 = mask x
variable [Field K]
def HasLeftInv [Fintype R] (p:Matrix R D K) : Prop :=
 ∃ q:Matrix D R K,q*p = 1
variable {E C:Type}
structure Block [Fintype E] [Fintype R]
   (z:Shape α D V δ R → K) (mask:D → α) (out:E → δ)
   (e:Matrix E D K) (p:Matrix R C K) (idx:E → C → V) : Prop where
 entry : ∀ a x y c b i,z ((a,x,idx y c,b),i) =
   if a = mask x ∧ b = out y then e y x*p i c else 0
 bal_in:Balanced mask
 bal_out:Balanced out
 card_eq:Nat.card D = Nat.card E
 full_transport:HasLeftInv e
 full_probe:HasLeftInv p
structure Mirror (A L M T L' M' L₀ M₀:Plane) : Prop where
 al:dist A L' = dist A L
 lm:dist L' M' = dist L M
 mt:dist M' T = dist M T
 l_mid:L₀ = (1/2:ℝ) • L+(1/2:ℝ) • L'
 m_mid:M₀ = (1/2:ℝ) • M+(1/2:ℝ) • M'
 path:dist A T = dist A L₀+dist L₀ M₀+dist M₀ T
def Spec:Prop :=
 ∀ {K α D V δ R:Type} [Field K]
   [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V]
   [Finite δ] [Nonempty δ] [Fintype R] [Nonempty R]
   (P:PlanePrice (trivAV K)) (A L M T:Plane)
   (z:Shape α D V δ R → K) (mask:D → α),
   Copied z mask →
   P.val (layout A L M T α D V δ R) z ≤ ↑(benchmark A L M T α D δ R) ∧
   ∀ {E C:Type} [Fintype E] [Finite C] [Nonempty C]
     {out:E → δ} {e:Matrix E D K} {p:Matrix R C K} {idx:E → C → V}
     {L' M' L₀ M₀:Plane},
     Mirror A L M T L' M' L₀ M₀ → Block z mask out e p idx →
     (↑(benchmark A L M T α D δ R -
       2*(fee A L M T α D δ - fee A L₀ M₀ T α D δ +
         dist M T*(Real.log (Nat.card R) - Real.log (Nat.card C)))) : WithBot ℝ) ≤
     P.val (layout A L M T α D V δ R) z
end OAI.ABC.Cost.StackBound
namespace OAI.ABC.Cost.StackBound
open OAI.Transcendence.Tensor OAI.ERH
open scoped Classical
variable {K α D V δ R C E:Type} [Field K] (P:PlanePrice (trivAV K))
 (A L M T:Plane)
private lemma val_wire_dist (A T:Plane) (X:Type) [Finite X] [Nonempty X] :
   P.val (Layout.wire A T X) (wire X K) = ↑(dist A T*Real.log (Nat.card X)):=by
 rw [P.val_wire,Flat.Cap.width_pair]
private lemma upper [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V]
   [Finite δ] [Nonempty δ] [Finite R] [Nonempty R]
   (z:Shape α D V δ R → K) (mask:D → α) (hc:Copied z mask) :
   P.val (layout A L M T α D V δ R) z ≤ ↑(benchmark A L M T α D δ R):=by
 unfold benchmark fee
 rw [WithBot.coe_add,WithBot.coe_add,WithBot.coe_add,
   ← val_wire_dist P, ← val_wire_dist P, ← val_wire_dist P, ← val_wire_dist P,
   ← P.val_tmul, ← P.val_tmul, ← P.val_tmul]
 let:=Fintype.ofFinite (D × δ × R)
 refine P.val_le_of_pull_contract (.atom M (D × δ × R))
   (fun (((a,x,_,b),i),y,c,j)=>((((a,mask x),(x,y)),(c,b)),(j,i)))
   (fun (((_,_,v,_),_),y,c,j)=>z ((mask y,y,v,c),j))
   ?_ (Layout.At.pure (s:=M) ?_) (fun _=>trivAV_le_one _) ?_
 · rintro s p q ⟨⟨⟨ha,hx, -,hb⟩,hi⟩,hs⟩
   exact ⟨⟨⟨⟨ha,fun h=>congrArg mask (hx h)⟩,
       hx,fun h=>congrArg Prod.fst (hs h)⟩,
       (fun h=>congrArg (fun a:D × δ × R=>a.2.1) (hs h)),hb⟩,
       (fun h=>congrArg (fun a:D × δ × R=>a.2.2) (hs h)),hi⟩
 · intro p q hpq
   change z ((mask p.2.1,p.2.1,p.1.1.2.2.1,p.2.2.1),p.2.2.2)
     = z ((mask q.2.1,q.2.1,q.1.1.2.2.1,q.2.2.1),q.2.2.2)
   rw [hpq.1.1.2.2.1 rfl,hpq.2 rfl]
 · rintro ⟨⟨a,x,v,b⟩,i⟩
   rw [Finset.sum_eq_single (x,b,i)]
   · by_cases h:a = mask x
     · simp [wire,h]
     · simp [wire,h]
       exact not_not.mp fun hz=>h (hc _ _ _ _ _ hz)
   · rintro ⟨y,c,j⟩ - h
     simp only [ne_eq,Prod.mk.injEq,not_and] at h
     by_cases hxy:y = x
     · by_cases hbc:c = b
       · simp [wire,h hxy hbc]
       · simp [wire,hbc]
     · simp [wire,Ne.symm hxy]
   · simp
private abbrev carrierLayout {S:Type} (A L M T:S) (α D E δ:Type) :
   Layout S (α × D × E × δ) :=
 (Layout.atom A α).prod ((Layout.atom L D).prod ((Layout.atom M E).prod (.atom T δ)))
private def carrier (mask:D → α) (out:E → δ) (e:Matrix E D K)
   (x:α × D × E × δ) : K :=
 if x.1 = mask x.2.1 ∧ x.2.2.2 = out x.2.2.1 then e x.2.2.1 x.2.1 else 0
private lemma extract [Finite α] [Finite D] [Finite V] [Finite δ]
   [Fintype R] [Fintype E] [Finite C] [Nonempty C]
   {z:Shape α D V δ R → K} {mask:D → α} {out:E → δ}
   {e:Matrix E D K} {p:Matrix R C K} {idx:E → C → V}
   (h:Block z mask out e p idx) :
   P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
     ↑(dist M T*Real.log (Nat.card C)) ≤
   P.val (layout A L M T α D V δ R) z:=by
 rw [← val_wire_dist P, ← P.val_tmul]
 obtain ⟨q,hq⟩:=h.full_probe
 refine P.val_le_of_pull_contract (.atom T R)
   (fun (((a,x,y,b),c,_),i)=>((a,x,idx y c,b),i))
   (fun ((_,_,c'),i)=>q c' i)
   ?_ (Layout.At.pure (s:=T) ?_) (fun _=>trivAV_le_one _) ?_
 · rintro s u v ⟨⟨⟨ha,hx,hy,hb⟩,hc, -⟩,hi⟩
   exact ⟨⟨ha,hx,(fun hs=>congrArg₂ idx (hy hs) (hc hs)),hb⟩,hi⟩
 · intro u v huv
   exact congrArg₂ q (huv.1.2.2 rfl) (huv.2 rfl)
 · rintro ⟨⟨a,x,y,b⟩,c,c'⟩
   simp only [tmul_apply,carrier,wire,h.entry]
   split
   · rw [eq_comm (a:=c), ← Matrix.one_apply, ← hq,Matrix.mul_apply,Finset.mul_sum]
     exact Finset.sum_congr rfl fun _ _=>by ring
   · simp
private lemma retrieve [Finite α] [Fintype D] [Fintype E] [Finite δ]
   (mask:D → α) (out:E → δ) (e:Matrix E D K)
   {I J:Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
   (eqi:D ≃ α × I) (eqj:E ≃ δ × J)
   (hi : ∀ x,(eqi x).1 = mask x) (hj : ∀ y,(eqj y).1 = out y) :
   P.val ((Layout.atom A D).prod (.atom T E)) (fun (x,y)=>e y x) ≤
     P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
     ↑(dist A L*Real.log (Nat.card I)) +
     ↑(dist M T*Real.log (Nat.card J)):=by
 rw [← val_wire_dist P, ← val_wire_dist P, ← P.val_tmul, ← P.val_tmul]
 refine P.val_le_of_pull_contract ((Layout.atom L D).prod (.atom M E))
   (fun ((x,y),u,v) =>
    (((mask x,u,v,out y),(eqi x).2,(eqi u).2),(eqj v).2,(eqj y).2))
   (fun _=>1)
   ?_ (Layout.pure_const ..) (fun _=>trivAV_le_one _) ?_
 · rintro s z z' ⟨⟨hx,hy⟩,hu,hv⟩
   exact ⟨⟨⟨(fun h=>congrArg mask (hx h)),hu,hv,(fun h=>congrArg out (hy h))⟩,
     (fun h=>congrArg (fun u=>(eqi u).2) (hx h)),
     (fun h=>congrArg (fun u=>(eqi u).2) (hu h))⟩,
     (fun h=>congrArg (fun v=>(eqj v).2) (hv h)),
     (fun h=>congrArg (fun v=>(eqj v).2) (hy h))⟩
 · rintro ⟨x,y⟩
   rw [Finset.sum_eq_single (x,y)]
   · simp [carrier,wire]
   · rintro ⟨u,v⟩ - h
     simp only [tmul_apply,carrier,wire, ← hi, ← hj,mul_one]
     split
     · rename_i h₀
       split
       · rename_i h₁
         split
         · rename_i h₂
           exact (h (Prod.ext
             (eqi.injective (Prod.ext h₀.1 h₁)).symm
             (eqj.injective (Prod.ext h₀.2.symm h₂)))).elim
         · rw [mul_zero]
       · rw [mul_zero,zero_mul]
     · rw [zero_mul,zero_mul]
   · simp
private lemma val_inj [Finite D] [Nonempty D] [Fintype E]
   {e:Matrix E D K} (he:HasLeftInv e) :
   ↑(dist A T*Real.log (Nat.card D)) ≤
   P.val ((Layout.atom A D).prod (.atom T E)) (fun (x,y)=>e y x):=by
 obtain ⟨q,hq⟩:=he
 rw [← val_wire_dist P]
 refine P.val_le_of_pull_contract (.atom T E)
   (fun ((x,_),i)=>(x,i))
   (fun ((_,y),i)=>q y i)
   (fun _ _ _ h=>⟨h.1.1,h.2⟩)
   (Layout.At.pure (s:=T) (fun _ _ h=>congrArg₂ q (h.1.2 rfl) (h.2 rfl)))
   (fun _=>trivAV_le_one _) ?_
 rintro ⟨x,y⟩
 simp only [wire]
 rw [eq_comm (a:=x), ← Matrix.one_apply, ← hq,Matrix.mul_apply]
 exact Finset.sum_congr rfl fun _ _=>mul_comm ..
private lemma flat [Finite α] [Nonempty α] [Finite D] [Nonempty D]
   [Fintype E] [Finite δ] [Nonempty δ]
   (path:dist A T = dist A L+dist L M+dist M T)
   {mask:D → α} {out:E → δ} {e:Matrix E D K}
   (hmask:Balanced mask) (hout:Balanced out)
   (hcard:Nat.card D = Nat.card E) (he:HasLeftInv e) :
   ↑(fee A L M T α D δ) ≤
   P.val (carrierLayout A L M T α D E δ) (carrier mask out e):=by
 obtain ⟨I,_,_,eqi,hi⟩:=hmask
 obtain ⟨J,_,_,eqj,hj⟩:=hout
 let:=Fintype.ofFinite D
 have h:=(val_inj P A T he).trans
   (retrieve P A L M T mask out e eqi eqj hi hj)
 suffices hlog:fee A L M T α D δ+dist A L*Real.log (Nat.card I) +
     dist M T*Real.log (Nat.card J) = dist A T*Real.log (Nat.card D) by
   rw [← hlog,WithBot.coe_add,WithBot.coe_add] at h
   simpa only [WithBot.add_le_add_iff_right (WithBot.coe_ne_bot)] using h
 unfold fee
 rw [path,add_mul,add_mul]
 have li:Real.log (Nat.card D) = Real.log (Nat.card α)+Real.log (Nat.card I):=by
   rw [Nat.card_congr eqi,Nat.card_prod,Nat.cast_mul,
     Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
 have lj:Real.log (Nat.card D) = Real.log (Nat.card δ)+Real.log (Nat.card J):=by
   rw [hcard,Nat.card_congr eqj,Nat.card_prod,Nat.cast_mul,
     Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
 linear_combination -dist A L*li - dist M T*lj
private lemma convex
   [Finite α] [Finite D] [Finite E] [Finite δ]
   {A L M T L' M' L₀ M₀:Plane} (hm:Mirror A L M T L' M' L₀ M₀)
   (W:α × D × E × δ → K) :
   P.real (carrierLayout A L₀ M₀ T α D E δ) W ≤
   (1/2)*P.real (carrierLayout A L M T α D E δ) W +
   (1/2)*P.real (carrierLayout A L' M' T α D E δ) W:=by
 have h:=(P.toLocalPrice.convexOn_real (carrierLayout (0:Fin 4) 1 2 3 α D E δ) W).2
   (Set.mem_univ ![A,L,M,T]) (Set.mem_univ ![A,L',M',T])
   (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
 have hid (x:Plane) : (1/2:ℝ) • x+(1/2:ℝ) • x = x:=by
   rw [← add_smul]; norm_num
 simpa [-one_div,carrierLayout,Layout.map_prod,Layout.map_atom,hid,hm.l_mid,hm.m_mid]
   using h
lemma stackBound:Spec:=by
 intro K α D V δ R _ _ _ _ _ _ _ _ _ _ P A L M T z mask hc
 refine ⟨upper P A L M T z mask hc, ?_⟩
 intro E C _ _ _ out e p idx L' M' L₀ M₀ hm hb
 have flat0:=flat P A L₀ M₀ T hm.path hb.bal_in hb.bal_out hb.card_eq hb.full_transport
 have hne:carrier mask out e ≠ 0:=by
   intro h
   rw [h,P.val_zero] at flat0
   exact WithBot.coe_ne_bot (bot_unique flat0)
 rw [P.val_eq_real _ hne,WithBot.coe_le_coe] at flat0
 have reflUpper:=(extract P A L' M' T hb).trans (upper P A L' M' T z mask hc)
 have heq:benchmark A L' M' T α D δ R = benchmark A L M T α D δ R:=by
   rw [benchmark,fee,hm.al,hm.lm,hm.mt]; rfl
 rw [P.val_eq_real _ hne, ← WithBot.coe_add,WithBot.coe_le_coe,heq,hm.mt] at reflUpper
 refine le_trans ?_ (extract P A L M T hb)
 rw [P.val_eq_real _ hne, ← WithBot.coe_add,WithBot.coe_le_coe]
 unfold benchmark at *
 linarith only [flat0,convex P hm (carrier mask out e),reflUpper]
end OAI.ABC.Cost.StackBound
section
open NumberField OAI.ERH
open OAI.Transcendence.MatrixApprox
namespace OAI.ABC.Cost.StackBound
private lemma mirror (s:Scene) :
   Mirror s.A s.L s.M s.T s.flip.L s.flip.M s.L0 s.M0 where
 al:=s.dist_flip_AL
 lm:=by rw [s.flip.dist_LM,s.dist_LM]
 mt:=s.dist_flip_MT
 l_mid:=s.mid_L.symm
 m_mid:=s.mid_M.symm
 path:=by
   rw [s.dist_AT,s.dist_AL0,s.dist_M0T,show dist s.L0 s.M0 = 1 from s.flat.dist_LM]
   ring
private lemma loss {S:ℝ} (hS:10^10 ≤ S) (hS1:1 ≤ S)
   (s:Scene) (hs:s = Scene.ofScale S hS1)
   (α D δ:Type) {l n:ℝ} (hn:0 ≤ n)
   (ha:Real.log (Nat.card α) ≤ n*S^200)
   (hd:Real.log (Nat.card δ) ≤ n*(S^20*S^200))
   (hl:l ≤ n) :
   2*(fee s.A s.L s.M s.T α D δ - fee s.A s.L0 s.M0 s.T α D δ +
     dist s.M s.T*l) ≤ 3*n*S^120:=by
 have ht:s.t = 1/S^40:=hs ▸ rfl
 have hg:s.g = S^20:=hs ▸ rfl
 have hscale:s.t^2*(n*S^200) = n*S^120:=by rw [ht]; field_simp
 have hpos:0 ≤ n*S^200:=mul_nonneg hn (pow_nonneg (zero_le_one.trans hS1) _)
 have hin:(dist s.A s.L - 1)*Real.log (Nat.card α) ≤ n*S^120/2:=by
   calc
     _ ≤ (dist s.A s.L - 1)*(n*S^200) :=
       mul_le_mul_of_nonneg_left ha s.al.1
     _ ≤ s.t^2/2*(n*S^200) :=
       mul_le_mul_of_nonneg_right s.al.2 hpos
     _ = n*S^120/2:=by rw [← hscale]; ring
 have hout:(dist s.M s.T - s.g)*Real.log (Nat.card δ) ≤ n*S^120/2:=by
   calc
     _ ≤ (dist s.M s.T - s.g)*(n*(S^20*S^200)) :=
       mul_le_mul_of_nonneg_left hd s.mt.1
     _ = (dist s.M s.T - s.g)*s.g*(n*S^200):=by rw [hg]; ring
     _ ≤ s.t^2/2*(n*S^200) :=
       mul_le_mul_of_nonneg_right s.mt' hpos
     _ = n*S^120/2:=by rw [← hscale]; ring
 have hdist:dist s.M s.T ≤ S^120/2:=by
   have haux:dist s.M s.T - s.g ≤ 1:=by
     calc
       _ ≤ (dist s.M s.T - s.g)*s.g:=le_mul_of_one_le_right s.mt.1 s.gone
       _ ≤ s.t^2/2:=s.mt'
       _ ≤ 1:=by nlinarith only [s.th.1,s.th.2]
   rw [hg] at haux
   calc
     _ ≤ S^20+1:=sub_le_iff_le_add'.mp haux
     _ ≤ S^21/2:=by
       linarith only [one_le_pow₀ (n:=20) hS1,
         mul_le_mul_of_nonneg_right (show 4 ≤ S by linarith only [hS])
           (show 0 ≤ S^20 by positivity)]
     _ ≤ S^120/2:=by gcongr; norm_num
 rw [fee,fee,s.dist_AL0,s.dist_LM,
   show dist s.L0 s.M0 = 1 from s.flat.dist_LM,s.dist_M0T]
 linarith only [hin,hout,mul_le_mul_of_nonneg_left hl
   (show 0 ≤ dist s.M s.T from dist_nonneg),mul_le_mul_of_nonneg_right hdist hn]
private lemma balanced_pi {I D A:Type} [Finite I] [Fintype D] [Fintype A] [Nonempty D]
   {m:D → A} (hm:Transport.EvenFibers m) : Balanced (fun x:I → D=>m ∘ x):=by
 obtain ⟨e,he⟩:=hm.exists_prod
 exact ⟨I → Fin (Fintype.card D/Fintype.card A),inferInstance,
   ⟨fun _=>(e (Classical.arbitrary D)).2⟩,
   (Equiv.piCongrRight (fun _=>e)).trans (.arrowProdEquivProdArrow _ _ _),
   fun _=>funext (fun _=>he _)⟩
private lemma log_card {n:ℕ} {A:Type} [Fintype A] {b:ℝ}
   (h:Real.log (Fintype.card A) ≤ b) :
   Real.log (Nat.card (Fin n → A)) ≤ n*b:=by
 rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,Nat.cast_pow,Real.log_pow]
 gcongr
section
variable {K:Type} [Field K] [NumberField K] {σ:Scale}
private def transport (d:Data K σ) (i:Fin σ.N) : Matrix d.DN d.DN K :=
 piKronecker fun j=>(d.R i j).map (Int.castRingHom K)
private lemma transport_inv (d:Data K σ) (i:Fin σ.N) :
   ∃ q:Matrix d.DN d.DN K,q*transport d i = (1:Matrix d.DN d.DN K):=by
 apply IsUnit.exists_left_inv
 apply isUnit_piKronecker
 intro j
 rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
 change ((Int.castRingHom K).mapMatrix _).det ≠ 0
 rw [← RingHom.map_det,Int.coe_castRingHom]
 exact Int.cast_ne_zero.mpr <| d.det_ne i j
end
section
variable {K:Type} [Field K] {σ:Scale}
private lemma drop_dec {R C:Type} [Fintype R] [DecidableEq C]
   {p:Matrix R C K} (h : ∃ q:Matrix C R K,q*p = 1) :
   HasLeftInv p:=by
 obtain ⟨q,hq⟩:=h
 refine ⟨q, ?_⟩
 rw [hq]
 congr
 funext _ _; apply Subsingleton.elim
end
section
variable {K:Type} [Field K] [NumberField K] {σ:Scale}
private lemma block (d:Data K σ)
   (z:d.Blocks) (i:Fin σ.N) (l:d.Alt)
   (hp : ∃ q:Matrix d.Col d.Row K,q*(z i l).map (algebraMap (𝓞 K) K) = 1) :
   Block (algebraMap (𝓞 K) K ∘ d.stack z)
     (fun x:d.DN=>d.minus ∘ x) (fun y:d.DN=>d.plus ∘ y)
     (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
     (fun y c=>(i,l,y,c)) where
 entry _ _ _ _ _ _:=by
   rw [d.map_stack_apply]
   split <;> rfl
 bal_in:=balanced_pi d.even_minus
 bal_out:=balanced_pi d.even_plus
 card_eq:=rfl
 full_transport:=drop_dec (transport_inv d i)
 full_probe:=drop_dec hp
private lemma copied (d:Data K σ) (z:d.Blocks) :
   Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x:d.DN=>d.minus ∘ x):=by
 rintro a x ⟨i,l,y,c⟩ b r
 rw [d.map_stack_apply]
 split
 · rename_i h; exact fun _=>h.1
 · exact fun h=>(h rfl).elim
private lemma bench_eq (d:Data K σ) :
   benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P:=by
 simp only [benchmark,fee,Data.P,Nat.card_eq_fintype_card]
private lemma fee_loss (d:Data K σ) :
   let g A L M T:=fee A L M T d.MinusN d.DN d.PlusN
   let s:=σ.scene
   2*(g s.A s.L s.M s.T - g s.A s.L0 s.M0 s.T +
     dist s.M s.T*(Real.log (Nat.card d.Row) - Real.log (Nat.card d.Col))) ≤
     3*σ.n*σ.S^120:=by
 have hS1:1 ≤ σ.S:=le_trans (by norm_num) σ.hS
 apply loss σ.hS hS1 σ.scene rfl
 · positivity
 · exact log_card d.size_minus
 · exact log_card d.size_plus
 · simp only [Nat.card_eq_fintype_card]
   exact sub_le_iff_le_add.mpr d.aspect
private lemma inRange (d:Data K σ) (H:ColdPrice K)
   (z:d.Blocks) (i:Fin σ.N) (l:d.Alt)
   (hp : ∃ q:Matrix d.Col d.Row K,q*(z i l).map (algebraMap (𝓞 K) K) = 1) :
   d.InRange H (d.stack z):=by
 obtain ⟨up,lo⟩:=stackBound H.toPrice
   σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
 specialize lo (mirror σ.scene) (block d z i l hp)
 rw [bench_eq d] at up lo
 have hne:algebraMap (𝓞 K) K ∘ d.stack z ≠ 0:=by
   intro h
   rw [h,H.val_zero] at lo
   exact WithBot.coe_ne_bot (bot_unique lo)
 rw [H.val_eq_real _ hne,WithBot.coe_le_coe] at up lo
 exact ⟨hne,le_trans (sub_le_sub_left (fee_loss d) _) lo,up⟩
end
end OAI.ABC.Cost.StackBound
namespace OAI.ABC.Cost
lemma boundSpec:BoundSpec:=by
 intro K _ _ σ d H dec
 constructor
 · intro j hj
   have hN:0 < σ.N:=Nat.ceil_pos.mpr (Real.exp_pos _)
   let i:Fin σ.N:=⟨0,hN⟩
   obtain ⟨l,hl⟩:=d.another
   apply StackBound.inRange d H (d.old j) i l
   rw [Data.old,if_pos (show i.val < j from hj)]
   exact d.left_inv_diff dec i l hl
 · intro i
   apply StackBound.inRange d H (d.spike i (d.probe i d.first)) i d.first
   rw [Data.spike,if_pos ⟨rfl,rfl⟩]
   exact d.left_inv_first dec i
end OAI.ABC.Cost
end
namespace OAI.ABC.Cost
namespace MarkedBound
open OAI.Transcendence.Tensor OAI.ERH
open OAI.Transcendence.Arith NumberField
open Real (exp log)
open Fintype (card)
open Data
variable {σ:Scale} {K:Type} [Field K] [NumberField K] (d:Data K σ)
def distinguished (i:Fin σ.N) (a:d.Alt) : d.X → K :=
 (algebraMap (𝓞 K) K) ∘ d.stack (d.spike i (d.probe i a))
lemma price_difference (i:Fin σ.N) (a:d.Alt)
   (H:ColdPrice K) (m:ℕ) :
   H.val (wave d.layout σ.scene.M m)
       (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first - distinguished d i a)) ≤
     ↑((m:ℝ)*H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val+1))):=by
 let tag (b:Bool) (j:Fin σ.N) (l:d.Alt) : d.Alt :=
   if b then
     if j = i ∧ l = d.first then a else d.first
   else if j.val < i.val then l else d.first
 have old_tag (j:Fin σ.N) (l:d.Alt) :
     d.old (i.val+1) j (tag false j l) = d.old i.val j l:=by
   simp only [old,tag,Bool.false_eq_true, ↓reduceIte]
   by_cases hj:j.val < i.val
   · rw [if_pos (Nat.lt_succ_of_lt hj),if_pos hj,if_pos hj]
   · rw [if_neg hj,if_neg hj,sub_self,ite_self]
 have new_tag (j:Fin σ.N) (l:d.Alt) :
     d.old (i.val+1) j (tag true j l) =
       d.spike i (d.probe i d.first) j l - d.spike i (d.probe i a) j l:=by
   by_cases h:j = i ∧ l = d.first
   · rcases h with ⟨rfl,rfl⟩
     simp [old,spike,tag]
   · simp [old,spike,tag,h]
 apply markedTensor_price_le (f:=fun
   (b,((α,x,(j,l,y,c),δ),r)) ↦ ((α,x,(j,tag b j l,y,c),δ),r))
 ·
   rintro s ⟨b,⟨_,_,m₁,_⟩,_⟩ ⟨b',⟨_,_,m₂,_⟩,_⟩
     ⟨hb,⟨hα,hx,hm,hδ⟩,hr⟩
   refine ⟨⟨hα,hx,fun e => ?_,hδ⟩,hr⟩
   obtain rfl:b = b':=hb e
   obtain rfl:m₁ = m₂:=hm e
   rfl
 · rintro ⟨⟨α,x,⟨j,l,y,c⟩,δ⟩,r⟩
   rw [U,U,map_stack_apply,map_stack_apply,old_tag]
 · rintro ⟨⟨α,x,⟨j,l,y,c⟩,δ⟩,r⟩
   rw [Pi.sub_apply,distinguished,distinguished,U,
     map_stack_apply,map_stack_apply,map_stack_apply,new_tag]
   split
   · rw [Matrix.sub_apply,map_sub,mul_sub]
   · exact sub_self _
lemma diff_abv (p:LooseProbeData K σ) (i:Fin σ.N) (a:p.Alt)
   (v:Place K) (r:p.Row) (c:p.Col) :
   v.abv ((p.probe i p.first r c:K) - p.probe i a r c) ≤
     exp (Gauge.arch v (3*p.h i)):=by
 rcases eq_or_ne a p.first with rfl | hne
 · rw [sub_self,map_zero]
   exact (Real.exp_pos _).le
 rcases eq_or_ne (p.probe i p.first r c) 0 with he | he
 · simpa only [he,map_zero,zero_sub,v.abv.map_neg] using p.upper i a v r c
 rw [p.disjoint i a hne r c he c]
 simpa using p.upper i p.first v r c
lemma abv_intCast_le {x:ℤ} {r:ℝ}
   (v:Place K) (hx : |(x:ℝ)| ≤ exp r) :
   v.abv x ≤ exp (Gauge.arch v r):=by
 cases v with
 | inf v =>
   rw [Gauge.arch_eq (by simp)]
   change v x ≤ _
   rwa [v.map_intCast,Int.norm_eq_abs]
 | fin v =>
   have hv : ¬ (Place.fin v).IsInf:=by simp
   rw [Gauge.arch_eq_zero hv,Real.exp_zero]
   exact (Place.isNonarchimedean _ hv).apply_intCast_le_one
lemma transport_abv (v:Place K) (i:Fin σ.N) (y x:d.DN) :
   v.abv (∏ j,(d.R i j (y j) (x j) : K)) ≤
     exp (Gauge.arch v (σ.zeta*d.h i/4)):=by
 rw [map_prod]
 refine (Finset.prod_le_prod (fun _ _=>v.abv.nonneg _) (fun j _ =>
   abv_intCast_le v (d.small i j (y j) (x j)))).trans_eq ?_
 rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
   ← Real.exp_nat_mul, ← Gauge.arch_const_mul]
 have hn:(σ.n:ℝ) ≠ 0:=(Nat.cast_pos (α:=ℝ)).mpr σ.n_pos |>.ne'
 congr 2
 field_simp
lemma stack_abv (v:Place K) (z:d.Blocks) (cost:ℝ)
   (h : ∀ i a r c,v.abv ((algebraMap (𝓞 K) K) (z i a r c)) ≤
     exp (cost - Gauge.arch v (σ.zeta*d.h i/4)))
   (x:d.X) :
   v.abv (((algebraMap (𝓞 K) K) ∘ d.stack z) x) ≤ exp cost:=by
 obtain ⟨⟨α,x,⟨i,a,y,c⟩,δ⟩,r⟩:=x
 rw [map_stack_apply]
 split
 · rw [map_mul]
   refine (mul_le_mul (transport_abv d v i y x) (h i a r c) (v.abv.nonneg _)
     (Real.exp_pos _).le).trans_eq ?_
   rw [← Real.exp_add,add_sub_cancel]
 · simpa using (Real.exp_pos cost).le
lemma distinguished_abv (v:Place K) (i:Fin σ.N) (a:d.Alt) (g:ℝ)
   (h : ∀ r c,v.abv (d.probe i a r c:K) ≤ exp g) :
   ∀ x,v.abv (distinguished d i a x) ≤ exp (g+Gauge.arch v (σ.zeta*d.h i/4)):=by
 apply stack_abv d
 intro j l r c
 rw [spike]
 split
 · rename_i he
   obtain rfl:=he.1
   rw [add_sub_cancel_right]
   exact h r c
 · simp only [Matrix.zero_apply,map_zero]
   exact (Real.exp_pos _).le
lemma U_abv (v:Place K) (n:ℕ) (b:ℝ)
   (budget : ∀ j:Fin σ.N,j.val < n → 4*d.h j ≤ b) :
   ∀ x,v.abv (((algebraMap (𝓞 K) K) ∘ d.U n) x) ≤ exp (Gauge.arch v b):=by
 apply stack_abv d
 intro j a r c
 rw [old]
 split
 · rename_i hj
   rw [Matrix.sub_apply,map_sub]
   refine (diff_abv d.toLooseProbeData j a v r c).trans ?_
   rw [Real.exp_le_exp, ← Gauge.arch_sub]
   apply Gauge.arch_mono v
   have:σ.zeta*d.h j ≤ 1*d.h j :=
     mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos j).le
   linarith only [budget j hj,this,d.h_pos j]
 · simp only [Matrix.zero_apply,map_zero]
   exact (Real.exp_pos _).le
lemma old_abv (v:Place K) (i:Fin σ.N) (win:d.Wins i) (m:ℕ)
   (hm:1 ≤ m) (hm':m ≤ σ.mstar) :
   ∀ x,v.abv (((algebraMap (𝓞 K) K) ∘ d.U i.val) x) ≤
     exp (Gauge.arch v (σ.zeta*d.h i/4/m)):=by
 have hm0:(0:ℝ) < m:=Nat.cast_pos.mpr hm
 apply U_abv
 intro j hj
 rw [le_div_iff₀ hm0]
 have:16*(m:ℝ) ≤ σ.zeta*σ.separation:=by
   rw [Scale.separation,mul_add,mul_one,mul_div_cancel₀ _ σ.zeta_pos.ne']
   linarith only [show (m:ℝ) ≤ σ.mstar by exact_mod_cast hm',hm0,σ.zeta_pos]
 linarith only [mul_le_mul_of_nonneg_right this (d.h_pos j).le,
   mul_le_mul_of_nonneg_left (win.sep j hj) σ.zeta_pos.le]
lemma markedTensor_cost (v:Place K) (i:Fin σ.N) (win:d.Wins i) (m:ℕ)
   (hm:1 ≤ m) (hm':m ≤ σ.mstar)
   (a:d.Alt) (g:ℝ) (h : ∀ r c,v.abv (d.probe i a r c:K) ≤ exp g)
   (x:Fin m × (Fin m → d.X)) :
   v.abv (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i a) x) ≤
     exp (g+Gauge.arch v (σ.zeta*d.h i/2)):=by
 refine (markedTensor_abv m ?_ (old_abv d v i win m hm hm')
   (distinguished_abv d v i a g h) x).trans_eq ?_
 · exact Gauge.arch_nonneg v (by have:=σ.zeta_pos; have:=d.h_pos i; positivity)
 rw [add_assoc, ← Gauge.arch_const_mul,mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',
   ← Gauge.arch_add]
 congr 3
 ring
lemma size_bound (ht:d.Tall (threshold σ)) (i:Fin σ.N)
   (m:ℕ) (hm:1 ≤ m) (hm':m ≤ σ.mstar) :
   16+8*log (Nat.card (Fin m × (Fin m → d.X))) ≤ σ.zeta*d.h i:=by
 have:NeZero m:=⟨(show 0 < m from hm).ne'⟩
 have hn:(1:ℝ) ≤ 2*σ.n:=by
   have:(1:ℝ) ≤ σ.n:=by exact_mod_cast σ.hn
   linarith
 let R:=log (card d.Row)+log (card d.Col)+log (card d.D)
 have hR:0 ≤ R:=add_nonneg
   (add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
   (Real.log_natCast_nonneg _)
 have hX:log (card d.X) ≤ intercept σ+2*σ.n*R:=by
   unfold X Base MLeg MinusN PlusN DN
   simp only [log_card_prod,log_card_fun,Fintype.card_fin]
   have hmns:=mul_le_mul_of_nonneg_left d.size_minus (Nat.cast_nonneg (α:=ℝ) σ.n)
   have hpls:=mul_le_mul_of_nonneg_left d.size_plus (Nat.cast_nonneg (α:=ℝ) σ.n)
   have halt:=Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) d.halt
   have hdim:=mul_le_mul_of_nonneg_right hn (add_nonneg
     (Real.log_natCast_nonneg (card d.Row)) (Real.log_natCast_nonneg (card d.Col)))
   unfold intercept R
   linear_combination hmns+hpls+halt+hdim
 rw [Nat.card_eq_fintype_card,log_card_prod,log_card_fun,Fintype.card_fin]
 have hint:0 ≤ intercept σ:=by
   have:=σ.B_pos
   have:=σ.cmask_pos
   have:=Real.log_natCast_nonneg σ.N
   have:=Real.log_nonneg σ.S_gt_one.le
   unfold intercept
   positivity
 calc
   _ ≤ 16+8*(log σ.mstar+σ.mstar*(intercept σ+2*σ.n*R)):=by
     gcongr
   _ ≤ (16+8*(log σ.mstar+σ.mstar*(intercept σ+2*σ.n)))*(1+R):=by
     have hac:0 ≤ 16+8*(log σ.mstar+σ.mstar*intercept σ):=by
       have:=Real.log_natCast_nonneg σ.mstar
       positivity
     have hacR:=mul_nonneg hac hR
     have hnn:0 ≤ 8*(σ.mstar:ℝ)*(2*σ.n):=by positivity
     linear_combination hacR+hnn
   _ ≤ _:=by
     have h:=mul_le_mul_of_nonneg_left (ht i) σ.zeta_pos.le
     rw [← mul_assoc,threshold,mul_div_cancel₀ _ σ.zeta_pos.ne'] at h
     simpa only [R,add_assoc] using h
lemma price_first (i:Fin σ.N) (win:d.Wins i) (H:ColdPrice K) (ht:d.Tall (threshold σ))
   (menu:HeightPrice.Menu H) (m:ℕ) (hm:1 ≤ m) (hm':m ≤ σ.mstar) :
   H.val (wave d.layout σ.scene.M m)
       (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first)) ≤
     ↑((m:ℝ)*H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val+1)) +
       (Flat.width σ.scene.sites+1)*300/σ.zeta):=by
 obtain ⟨f,light,mean,small⟩:=win.saving
 have size:=size_bound d ht i m hm hm'
 refine menu (h:=d.h i) σ.scene.sites_nonempty
   (wave_supp m d.layout_supp σ.scene.M_mem)
   σ.zeta_pos σ.zeta_le_one ?_ ?_
   (light.add (Gauge.light_arch (σ.zeta*d.h i/2))) ?_ ?_ ?_
 · exact le_trans (le_add_of_nonneg_right
     (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) size
 · rw [le_div_iff₀ (by norm_num),mul_comm]
   exact le_trans (le_add_of_nonneg_left (by norm_num)) size
 · rw [Gauge.mean_add light (Gauge.light_arch _),Gauge.mean_arch]
   linarith only [mean]
 · intro v x
   refine (markedTensor_cost d v i win m hm hm' _ _ (d.upper i d.first v) x).trans ?_
   rw [Real.exp_le_exp, ← Gauge.arch_add]
   apply Gauge.arch_mono
   linarith only [d.h_pos i,mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos i).le]
 · intro v
   obtain ⟨a,ha⟩:=small v
   refine ⟨_,price_difference d i a H m,fun x => ?_⟩
   rw [markedTensor_sub,sub_sub_cancel]
   exact markedTensor_cost d v i win m hm hm' a (f v) ha x
end MarkedBound
open MarkedBound
lemma markedBound:MarkedBound:=by
 intro σ K _ _ d H i ht menu win low m hm hm'
 refine (price_first d i win H ht menu m hm hm').trans ?_
 rw [WithBot.coe_le_coe,markingCost, ← add_assoc]
 apply add_le_add_left
 refine (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)).trans ?_
 rw [mul_add, ← mul_div_assoc,mul_one]
 gcongr
 exact (div_le_one (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.cast_le.mpr hm')
end OAI.ABC.Cost
namespace OAI.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K:Type*}
section pi
variable {ι:Type*} [Fintype ι] {m n:ι → Type*}
variable {A B : ∀ i,Matrix (m i) (n i) K} {r a:ι → ℝ}
section rank
variable [Field K] [DecidableEq ι] [∀ i,Fintype (m i)] [∀ i,Fintype (n i)]
lemma rank_piKronecker (A : ∀ i,Matrix (m i) (n i) K) :
   (piKronecker A).rank = ∏ i,(A i).rank:=by
 calc
   _ = Fintype.card (∀ i,Fin (A i).rank) := ?_
   _ = _:=by simp only [Fintype.card_pi,Fintype.card_fin]
 apply le_antisymm
 · choose X Y e using (fun i=>factor_rank (A i))
   exact (rank_le_iff_factor _).mpr
     ⟨_,_,(piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
 · choose L R e using (fun i=>op_to_rank (A i))
   refine (le_rank_iff_op _).mpr ⟨piKronecker L,piKronecker R, ?_⟩
   rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
   exact congrArg _ (funext e)
lemma LowRank.piKronecker (h : ∀ i,LowRank (r i) (A i)) :
   LowRank (∏ i,r i) (piKronecker A):=by
 rw [LowRank,rank_piKronecker,Nat.cast_prod]
 exact Finset.prod_le_prod (fun _ _=>Nat.cast_nonneg _) (fun i _=>h i)
end rank
end pi
end OAI.Transcendence.MatrixApprox
namespace OAI.ABC.Cost
open Finset OAI.Transcendence.MatrixApprox
open Real (exp)
variable {I X Y F:Type} [Field F] {n:ℕ}
private lemma vcat_sum {K:Type} (s:Finset K) (A:I → K → Matrix Y X F) :
   vcat (fun i => ∑ k ∈ s,A i k) = ∑ k ∈ s,vcat (fun i=>A i k):=by
 ext
 simp only [vcat,Matrix.of_apply,Matrix.sum_apply]
variable [Fintype X]
private lemma rank_sum_sets {s:Finset (Finset (Fin n))}
   {A:Finset (Fin n) → Matrix Y X F} {r:ℝ} (hr:0 ≤ r)
   (h : ∀ K ∈ s,LowRank r (A K)) :
   LowRank (2^n*r) (∑ K ∈ s,A K):=by
 apply (LowRank.finset_sum (r:=fun _=>r) h).mono
 rw [sum_const,nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right ?_ hr
 exact_mod_cast (show s.card ≤ 2^n from by simpa using s.card_le_univ)
variable [Fintype Y]
private lemma rank_vcat [Fintype I] {A:I → Matrix Y X F} {r:ℝ}
   (h : ∀ i,LowRank r (A i)) :
   LowRank (Fintype.card I*r) (vcat A):=by
 classical
 let D:Matrix (X × I) X F := .of fun p x=>if p.1 = x then 1 else 0
 have hv:vcat A = (Matrix.blockDiagonal A*D).submatrix Prod.swap id:=by
   ext ⟨i,y⟩ x
   simp [vcat,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,D]
 rw [hv]
 simpa only [sum_const,card_univ,nsmul_eq_mul] using
   ((LowRank.blockDiagonal (r:=fun _=>r) h).mul_right D).submatrix Prod.swap id
private lemma rank_prod {r d:ℝ} (hd:d ≤ 0)
   {J:Finset (Fin n)} (hJ:r ≤ J.card) {A:Fin n → Matrix Y X F}
   (h : ∀ j ∈ J,LowRank (exp d*Fintype.card X) (A j)) :
   LowRank (exp (r*d)*(Fintype.card X:ℝ)^n) (piKronecker A):=by
 have ha (j:Fin n) :
     LowRank ((if j ∈ J then exp d else 1)*Fintype.card X) (A j):=by
   split
   · exact h j ‹_›
   · rw [one_mul]; exact LowRank.width _
 apply (LowRank.piKronecker ha).mono
 rw [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,prod_const,card_univ,
   Fintype.card_fin, ← Real.exp_nat_mul]
 exact mul_le_mul_of_nonneg_right
   (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hJ hd)) (by positivity)
variable [Fintype I] {r d d':ℝ}
private lemma rank_vcat_prod (hd:d ≤ 0)
   {J:Finset (Fin n)} (hJ:r ≤ J.card) {A:I → Fin n → Matrix Y X F}
   (h : ∀ j ∈ J,LowRank (exp d*Fintype.card X) (vcat (fun i=>A i j))) :
   LowRank (exp (r*d)*(Fintype.card X:ℝ)^n)
     (vcat (fun i=>piKronecker (A i))):=by
 have eqn:vcat (fun i=>piKronecker (A i)) =
     (piKronecker (fun j=>vcat (fun i=>A i j))).submatrix (fun p j=>(p.1,p.2 j)) id :=
   rfl
 rw [eqn]
 exact (rank_prod hd hJ h).submatrix _ _
private lemma rank_piece (hd:d ≤ 0) (hd':d' ≤ 0)
   (hcost:Fintype.card I*exp (r*d') ≤ exp (r*d))
   {J:Finset (Fin n)} (hJ:2*r ≤ J.card)
   (C T:I → Fin n → Matrix Y X F)
   (hC : ∀ j ∈ J,LowRank (exp d*Fintype.card X) (vcat (fun i=>C i j)))
   (hT : ∀ i j,LowRank (exp d'*Fintype.card X) (T i j)) (K:Finset (Fin n)) :
   LowRank (exp (r*d)*(Fintype.card X:ℝ)^n)
     (vcat (fun i=>piKronecker (K.piecewise (T i) (C i)))):=by
 by_cases hK:r ≤ K.card
 ·
   have each (i:I) : LowRank (exp (r*d')*(Fintype.card X:ℝ)^n)
       (piKronecker (K.piecewise (T i) (C i))):=by
     apply rank_prod hd' hK
     intro j hj
     simpa [hj] using hT i j
   apply (rank_vcat each).mono
   rw [← mul_assoc]
   exact mul_le_mul_of_nonneg_right hcost (by positivity)
 ·
   have large:r ≤ (J \ K).card:=by
     have:(J.card:ℝ) ≤ (J \ K).card+(K.card:ℝ):=by
       exact_mod_cast (J.card_sdiff_add_card_inter K).symm.le.trans
         (Nat.add_le_add (le_refl _) (card_le_card inter_subset_right))
     linarith only [hJ,this,hK]
   apply rank_vcat_prod hd large
   intro j hj
   simpa [(mem_sdiff.mp hj).2] using hC j (mem_sdiff.mp hj).1
private lemma rank_outer (hd:d ≤ 0) (hd':d' ≤ 0)
   (hcost:Fintype.card I*exp (r*d') ≤ exp (r*d))
   {J:Finset (Fin n)} (hJ:2*r ≤ J.card)
   (Δ G:I → Fin n → Matrix Y X F)
   (hsplit : ∀ j, ∃ E E':I → Matrix Y X F,(∀ i,Δ i j = E i+E' i) ∧
     LowRank (exp d*Fintype.card X) (vcat E) ∧
     ∀ i,LowRank (exp d'*Fintype.card X) (E' i)) :
   LowRank (2^n*(exp (r*d)*(Fintype.card X:ℝ)^n))
     (vcat (fun i=>piKronecker (J.piecewise (Δ i) (G i)))):=by
 choose E E' hΔ hE hE' using hsplit
 let C i:=J.piecewise (fun j=>E j i) (G i)
 let T i:=J.piecewise (fun j=>E' j i) 0
 have hC (j) (hj:j ∈ J) :
     LowRank (exp d*Fintype.card X) (vcat (fun i=>C i j)):=by
   simpa [C,hj] using hE j
 have hT (i j) : LowRank (exp d'*Fintype.card X) (T i j):=by
   by_cases hj:j ∈ J
   · simpa [T,hj] using hE' j i
   · simp only [T,piecewise_eq_of_notMem J _ _ hj,Pi.zero_apply]
     exact LowRank.zero.mono (by positivity)
 have eqn (i) : piKronecker (J.piecewise (Δ i) (G i)) =
     ∑ K:Finset (Fin n),piKronecker (K.piecewise (T i) (C i)):=by
   have:J.piecewise (Δ i) (G i) = T i+C i:=by
     funext j
     by_cases hj:j ∈ J <;> simp [hj,C,T,hΔ,add_comm]
   rw [this]
   exact piKroneckerMulti.map_add_univ (T i) (C i)
 rw [funext eqn,vcat_sum]
 exact rank_sum_sets (by positivity)
   (fun K _=>rank_piece hd hd' hcost hJ C T hC hT K)
lemma HasSplit.rank_stack_tail {β lam κ B:ℝ} (P Q:I → Fin n → Matrix Y X F)
   (hsplit:HasSplit lam κ B (fun i j=>P i j - Q i j))
   (hd : -lam*B ≤ 0) (hd' : -κ*B ≤ 0) (hr:2*r ≤ β*n)
   (hcost:Fintype.card I*exp (r*(-κ*B)) ≤ exp (r*(-lam*B))) :
   LowRank (exp (2*n+r*(-lam*B))*(Fintype.card X:ℝ)^n)
     (vcat (fun i=>tail β (P i) (Q i))):=by
 unfold tail
 rw [vcat_sum]
 refine (rank_sum_sets ?_ (fun J hj =>
   rank_outer hd hd' hcost (hr.trans (mem_filter.mp hj).2.le)
     (fun i=>P i - Q i) Q hsplit)).mono ?_
 · positivity
 · rw [← mul_assoc, ← mul_assoc,Real.exp_add]
   have h2:(2:ℝ)^n ≤ exp n:=by
     simpa [← Real.exp_nat_mul] using
       (pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 2)
         (by linarith only [Real.add_one_le_exp 1] : (2:ℝ) ≤ exp 1) n)
   rw [two_mul (n:ℝ),Real.exp_add]
   gcongr
end OAI.ABC.Cost
namespace OAI.ABC.Cost
section
variable {A L M T F:Type}
def hcut (Z:A × L × M × T → F) : Matrix (M × T) (A × L) F :=
 Matrix.of fun mt al=>Z (al.1,al.2,mt.1,mt.2)
def vcut (Z:A × L × M × T → F) : Matrix (L × M) (A × T) F :=
 Matrix.of fun lm at'=>Z (at'.1,lm.1,lm.2,at'.2)
end
open OAI.Transcendence.MatrixApprox
open Fintype (card)
open Real (exp)
variable {I D b V A C F:Type} [Field F] {n:ℕ}
variable (β:ℝ) (m:D → A) (l:D → C) (R:I → Fin n → Matrix D D F)
   (f:A → Matrix V b F) (g:I → Fin n → C → Matrix V b F)
   [Fintype I] [Fintype D] [Fintype b] [Fintype V]
lemma rank_hcut_tail {lam κ B r:ℝ}
   (hd : -lam*B ≤ 0) (hd' : -κ*B ≤ 0) (hr:2*r ≤ β*n)
   (hcost:card I*exp (r*(-κ*B)) ≤ exp (r*(-lam*B)))
   (hsplit:HasSplit lam κ B
     (fun i j=>Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j))) :
   LowRank (exp (2*n+r*(-lam*B))*(card (D × b) : ℝ)^n)
     (hcut (tailTensor β m l R f g)):=by
 let P (i:I) (j:Fin n) : Matrix (D × V) (D × b) F :=
   .of fun (y,v) (x,a)=>R i j y x*f (m x) v a
 let Q (i:I) (j:Fin n) : Matrix (D × V) (D × b) F :=
   .of fun (y,v) (x,a)=>R i j y x*g i j (l y) v a
 have hpq (i:I) (j:Fin n) :
     Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j) = P i j - Q i j:=by
   ext
   exact mul_sub ..
 simp only [hpq] at hsplit
 have stack:=hsplit.rank_stack_tail P Q hd hd' hr hcost
 have eqn:hcut (tailTensor β m l R f g) =
     (vcat (fun i=>tail β (P i) (Q i))).submatrix
       (fun ((i,y),v)=>(i,fun j=>(y j,v j)))
       (fun (a,x) j=>(x j,a j)):=by
   ext ⟨⟨i,y⟩,v⟩ ⟨a,x⟩
   simp only [hcut,tailTensor,Matrix.of_apply,Matrix.submatrix_apply,vcat,tail,
     Matrix.sum_apply,Finset.mul_sum,piKronecker_apply, ← Finset.prod_mul_distrib]
   refine Finset.sum_congr rfl (fun J _=>Finset.prod_congr rfl fun j _ => ?_)
   by_cases hj:j ∈ J <;> simp [hj,P,Q,mul_sub]
 rw [eqn]
 exact stack.submatrix _ _
private lemma rank_of_rows {S T U:Type} [Fintype S] [Fintype T] [Fintype U]
   {Z:Matrix S T F} (r:S → F) (s:S → U) (Y:Matrix U T F)
   (h : ∀ x y,Z x y = r x*Y (s x) y) : LowRank (card U) Z:=by
 classical
 have:Z = Matrix.diagonal r*Y.submatrix s id:=by
   ext x y
   simpa using h x y
 rw [this]
 exact ((LowRank.height Y).submatrix s id).mul_left _
lemma rank_vcut_tail [Fintype A] [Fintype C] :
   LowRank (card (I × (Fin n → A) × (Fin n → C)))
     (vcut (tailTensor β m l R f g)) :=
 rank_of_rows
   (fun (x,i,y) => ∏ j,R i j (y j) (x j))
   (fun (x,i,y)=>(i,m ∘ x,l ∘ y))
   (.of fun (i,α,δ) (a,v)=>tail β (f ∘ α) (fun j=>g i j (δ j)) v a)
   (fun _ _=>rfl)
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.ERH OAI.Transcendence Tensor
section
variable {F X Y X' Y':Type} [Field F] [Fintype X] [Fintype Y]
lemma res_matrix {S:Type} (a b:S)
   (A:Matrix X Y F) (B:Matrix X' Y' F)
   (L:Matrix X' X F) (M:Matrix Y Y' F) (h:L*A*M = B) :
   ((Layout.atom a X).prod (Layout.atom b Y)).Res (fun p=>A p.1 p.2)
     ((Layout.atom a X').prod (Layout.atom b Y')) (fun p=>B p.1 p.2):=by
 subst B
 rw [Layout.res_iff]
 refine ⟨fun p=>L p.2.1 p.1.1*M p.1.2 p.2.2,Layout.Pure.mul ?_ ?_, ?_⟩
 · refine Layout.At.pure (s:=a) ?_
   intro p q h
   dsimp only
   rw [h.1.1 rfl,h.2.1 rfl]
 · refine Layout.At.pure (s:=b) ?_
   intro p q h
   dsimp only
   rw [h.1.2 rfl,h.2.2 rfl]
 · intro p
   rw [Matrix.mul_assoc,Fintype.sum_prod_type]
   simp only [Matrix.mul_apply,Finset.mul_sum]
   exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>mul_left_comm ..))
private lemma one_wire (n:ℕ) :
   (fun p:Fin n × Fin n=>(1:Matrix (Fin n) (Fin n) F) p.1 p.2)
     = wire _ F:=by
 ext p
 rw [Matrix.one_apply,wire]
 split_ifs <;> rfl
lemma UpperPrice.matrix (R:UpperPrice F) (a b:Plane) (T:Matrix X Y F) :
   R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
     (fun p=>T p.1 p.2) (dist a b*Real.log T.rank):=by
 obtain ⟨L,M,he⟩:=MatrixApprox.factor_rank T
 have h:=R.wire a b (Fin T.rank)
 rw [← one_wire,Nat.card_eq_fintype_card,Fintype.card_fin] at h
 exact h.res (res_matrix a b 1 T L M (by rw [Matrix.mul_one,he]))
end
section
variable {F X Y X' Y':Type} [Field F] [Fintype Y]
lemma eq_zero_of_rank_eq_zero {T:Matrix X Y F} (h:T.rank = 0) : T = 0:=by
 exact MatrixApprox.LowRank.eq_zero (by simp [MatrixApprox.LowRank,h])
end
section
variable {F X Y X' Y':Type} [Field F] [Fintype X] [Fintype Y]
lemma UpperPrice.matrix_of_rank_le (R:UpperPrice F) (a b:Plane)
   {T:Matrix X Y F} {r:ℝ} (h:T.rank ≤ Real.exp r) :
   R.Cheap ((Layout.atom a X).prod (Layout.atom b Y))
     (fun p=>T p.1 p.2) (dist a b*r):=by
 by_cases hz:T.rank = 0
 · rw [eq_zero_of_rank_eq_zero hz]
   exact R.zero ..
 refine (R.matrix a b T).mono (mul_le_mul_of_nonneg_left ?_ dist_nonneg)
 exact (Real.log_le_iff_le_exp (by positivity)).mpr h
end
end OAI.ABC.Cost
namespace OAI.ABC.Cost.UpperPrice
open OAI.Transcendence.Tensor
open Scene (pt)
open Real (exp log)
variable {A L M T F:Type}
private abbrev quad {S:Type} (a l m t:S) : Layout S (A × L × M × T) :=
 (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))
private lemma map_quad {S S':Type} (f:S → S') (a l m t:S) :
   (quad a l m t:Layout S (A × L × M × T)).map f =
     quad (f a) (f l) (f m) (f t):=by
 simp only [quad,Layout.map_prod,Layout.map_atom]
variable [Field F] [Fintype A] [Fintype L] [Fintype M] [Fintype T]
variable (R:UpperPrice F)
private lemma cheap_horizontal (x y:Plane) {Z:A × L × M × T → F} {h:ℝ}
   (hh:(hcut Z).rank ≤ exp h) :
   R.Cheap (quad x x y y) Z (dist y x*h):=by
 refine (R.matrix_of_rank_le y x hh).of_pull
   (fun (a,l,m,t)=>((m,t),(a,l))) ?_ (fun _=>rfl)
 intro _ _ _ r
 exact ⟨fun e=>Prod.ext (r.2.2.1 e) (r.2.2.2 e),fun e=>Prod.ext (r.1 e) (r.2.1 e)⟩
private lemma cheap_vertical (x y:Plane) {Z:A × L × M × T → F} {v:ℝ}
   (hv:(vcut Z).rank ≤ exp v) :
   R.Cheap (quad x y y x) Z (dist y x*v):=by
 refine (R.matrix_of_rank_le y x hv).of_pull
   (fun (a,l,m,t)=>((l,m),(a,t))) ?_ (fun _=>rfl)
 intro _ _ _ r
 exact ⟨fun e=>Prod.ext (r.2.1 e) (r.2.2.1 e),fun e=>Prod.ext (r.1 e) (r.2.2.2 e)⟩
private lemma cheap_mid (s:Scene) (ht:0 ≤ s.t) {w:ℝ} {n:ℕ}
   (mid:R.HasMid w n) (hw:2 ≤ w) (hn:Nat.card (A × L × M × T) ≤ n)
   {Z:A × L × M × T → F} {h v:ℝ}
   (hh:(hcut Z).rank ≤ exp h) (hv:(vcut Z).rank ≤ exp v) :
   R.Cheap (quad s.L0 s.L s.M s.M0) Z (h+s.t*v+log 2):=by
 let layout:Layout (ℝ × ℝ) (A × L × M × T) :=
   quad (0,0) (0,s.t) (1,s.t) (1,0)
 let horizontal:ℝ × ℝ → Plane:=fun z=>pt (2*z.1) 0
 let vertical:ℝ × ℝ → Plane:=fun z=>pt 0 (2*z.2)
 have dx:dist (pt 2 0) (pt 0 0) = 2:=by
   rw [dist_comm,Scene.dist_pt]
   simp
 have dy:dist (pt 0 (2*s.t)) (pt 0 0) = 2*s.t:=by
   rw [dist_comm,Scene.dist_pt]
   simpa using Real.sqrt_sq (by positivity:0 ≤ 2*s.t)
 have horiz_layout:layout.map horizontal =
     quad (pt 0 0) (pt 0 0) (pt 2 0) (pt 2 0):=by
   simp only [layout,map_quad,horizontal,mul_zero,mul_one]
 have horiz:R.Cheap (layout.map horizontal) Z (2*h):=by
   simpa only [horiz_layout,dx] using cheap_horizontal R (pt 0 0) (pt 2 0) hh
 have vert:R.Cheap (layout.map vertical) Z (2*s.t*v):=by
   simpa only [layout,map_quad,vertical,mul_zero,dy] using
     cheap_vertical R (pt 0 0) (pt 0 (2*s.t)) hv
 let sites:Finset Plane := {pt 2 0,pt 0 0}
 have supp:(layout.map horizontal).supp ⊆ (sites:Set Plane):=by
   rw [horiz_layout]
   unfold quad
   repeat' first
     | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
     | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
   all_goals simp [sites]
 have width:Flat.width sites = 2:=(Flat.Cap.width_pair ..).trans dx
 have middle:=mid vert horiz (by simp [sites]) supp (width.le.trans hw) hn
 have point (x y:ℝ) :
     ((2:ℝ)⁻¹ • vertical+(2:ℝ)⁻¹ • horizontal) (x,y) = pt x y:=by
   ext i
   fin_cases i <;> simp [horizontal,vertical,Scene.pt]
 rw [width] at middle
 simp only [layout,map_quad,point] at middle
 exact middle.mono (by linarith only)
private lemma move {a l m t:Plane} (a' t':Plane) {Z:A × L × M × T → F} {b:ℝ}
   (hc:R.Cheap (quad a l m t) Z b) :
   R.Cheap (quad a' l m t') Z
     (b+(dist a a'*log (Nat.card A)+dist t t'*log (Nat.card T))):=by
 refine (hc.tmul ((R.wire a a' A).tmul (R.wire t t' T))).of_pull_contract
   ((Layout.atom a A).prod (.atom t T))
   (fun ((i',x,y,j'),(i,j))=>((i,x,y,j),(i,i'),(j,j'))) (fun _=>1)
   ?_ (Layout.pure_const ..) ?_
 · intro _ _ _ h
   exact ⟨⟨h.2.1,h.1.2.1,h.1.2.2.1,h.2.2⟩,⟨h.2.1,h.1.1⟩,h.2.2,h.1.2.2.2⟩
 · rintro ⟨i,x,y,j⟩
   classical
   simp [Fintype.sum_prod_type,OAI.Transcendence.Tensor.wire]
lemma cheap_rectangle (s:Scene) (ht:0 ≤ s.t) {w:ℝ} {n:ℕ}
   (mid:R.HasMid w n) (hw:2 ≤ w) (hn:Nat.card (A × L × M × T) ≤ n)
   {Z:A × L × M × T → F} {h v:ℝ}
   (hh:(hcut Z).rank ≤ exp h) (hv:(vcut Z).rank ≤ exp v) :
   R.Cheap
     ((Layout.atom s.A A).prod
       ((Layout.atom s.L L).prod ((Layout.atom s.M M).prod (.atom s.T T))))
     Z (h+s.t*v+log 2+(log (Fintype.card A)+s.g*log (Fintype.card T))):=by
 have hc:=cheap_mid R s ht mid hw hn hh hv
 simpa only [dist_comm s.L0 s.A,s.dist_AL0,s.dist_M0T,one_mul,
   Nat.card_eq_fintype_card] using move R s.A s.T hc
end OAI.ABC.Cost.UpperPrice
namespace OAI.ABC.Cost
open Fintype (card)
open Real (log exp)
variable (σ:Scale)
private def thresh:=σ.beta*σ.n/2
private def labelCost:=1001*σ.n*σ.B
private def adjust:=2*σ.n+thresh σ*(-σ.lam*σ.B)
private def vertical:=labelCost σ+(σ.n*σ.B+σ.n*(σ.cmask*σ.B))
private lemma common_rate :
   thresh σ*(-σ.lam*σ.B) = σ.n*(-(σ.S^185)/2):=by
 have hs:=σ.S_pos
 unfold thresh Scale.beta Scale.lam Scale.B
 field_simp
private lemma rate_with_labels :
   labelCost σ+thresh σ*(-σ.kappa*σ.B) ≤ thresh σ*(-σ.lam*σ.B):=by
 have hs:=σ.one_le_S
 have spos:0 < σ.S:=zero_lt_one.trans_le hs
 have left :
     labelCost σ+thresh σ*(-σ.kappa*σ.B) =
     σ.n*(1001*σ.S^200 - σ.S^201/2):=by
   unfold labelCost thresh Scale.beta Scale.kappa Scale.B
   field_simp
   ring
 rw [left,common_rate]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 have mono:σ.S^185 ≤ σ.S^200:=pow_le_pow_right₀ hs (by norm_num)
 linarith only [mono,pow_nonneg spos.le 200,
   mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]
private lemma net_rate :
   3 - σ.S^185/2+(1002*σ.S^160+σ.S^180)+σ.S^25 ≤ -(σ.S^180):=by
 have hs:=σ.one_le_S
 have mono (i j:ℕ) (h:i ≤ j) : σ.S^i ≤ σ.S^j:=pow_le_pow_right₀ hs h
 linarith only [mono 0 180 (by norm_num),mono 25 180 (by norm_num),
   mono 160 180 (by norm_num),mono 181 185 (by norm_num),
   mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]
private lemma net :
   adjust σ+σ.scene.t*vertical σ+log 2+σ.scene.g*(σ.n*σ.S^5)
   ≤ -(σ.n*σ.S^180):=by
 have short_side :
     σ.scene.t*vertical σ = σ.n*(1002*σ.S^160+σ.S^180):=by
   have hs:=σ.S_pos
   change (1/σ.S^40)*vertical σ = _
   unfold vertical labelCost Scale.B Scale.cmask
   field_simp
   ring
 rw [adjust,common_rate,short_side,show σ.scene.g = σ.S^20 from rfl]
 have hn:(1:ℝ) ≤ σ.n:=by exact_mod_cast σ.hn
 linarith only [hn,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2),
   mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]
private lemma budget (x:ℝ) {b v:ℝ} (haspect:v ≤ σ.n*σ.S^5+b) :
   adjust σ+(x+b)+σ.scene.t*vertical σ+log 2+(b+σ.scene.g*v) ≤
     dist σ.scene.L σ.scene.M*x+dist σ.scene.A σ.scene.T*b - σ.n*σ.S^180:=by
 rw [σ.scene.dist_LM,σ.scene.dist_AT]
 linarith only [net σ,mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]
variable {σ} {K:Type} [Field K] [NumberField K] (d:Data K σ)
   {p:ℕ} [Fact p.Prime] (r:d.Residue p)
private abbrev stack :=
 tailTensor σ.beta d.minus d.plus (fun i j=>Transport.red p (d.R i j))
   r.Fminus r.Fplus
private lemma horizontal_rank (hN:σ.N ≤ exp (labelCost σ)) :
   (hcut (stack d r)).rank ≤
     exp (adjust σ+(log (card d.DN)+log (card (Fin σ.n → r.B)))):=by
 have hlabels:card (Fin σ.N)*exp (thresh σ*(-σ.kappa*σ.B)) ≤
     exp (thresh σ*(-σ.lam*σ.B)):=by
   refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
     (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
   rw [← Real.exp_add]
   exact Real.exp_le_exp.mpr (rate_with_labels σ)
 have hlam : -σ.lam*σ.B ≤ 0 :=
   mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
 have hkappa : -σ.kappa*σ.B ≤ 0 :=
   mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
 have hthresh:2*thresh σ ≤ σ.beta*σ.n:=by rw [thresh]; exact le_of_eq (by ring)
 have rank_bound:=rank_hcut_tail σ.beta d.minus d.plus
   (fun i j=>Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
 rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity),Real.exp_log (by positivity)]
 simpa only [stack,adjust,OAI.Transcendence.MatrixApprox.LowRank,Data.DN,
   Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,mul_pow]
   using rank_bound
private lemma vertical_rank (hN:σ.N ≤ exp (labelCost σ)) :
   (vcut (stack d r)).rank ≤ exp (vertical σ):=by
 unfold stack
 refine le_trans (rank_vcut_tail ..) ?_
 simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,
   Nat.cast_pow,vertical,Real.exp_add,Real.exp_nat_mul]
 gcongr
 · exact Real.le_exp_of_log_le d.size_minus
 · exact Real.le_exp_of_log_le d.size_plus
private lemma residue_aspect :
   log (card (Fin σ.n → r.V)) ≤ σ.n*σ.S^5+log (card (Fin σ.n → r.B)):=by
 simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow, ← mul_add]
 exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)
lemma tailSpec:TailSpec:=by
 intro K _ _ σ d p _ r R w n mid hw hn
 have ht:0 ≤ σ.scene.t :=
   one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
 have hN:σ.N ≤ exp (labelCost σ):=Real.le_exp_of_log_le σ.log_N_le
 exact (R.cheap_rectangle σ.scene ht mid hw hn
   (horizontal_rank d r hN) (vertical_rank d r hN)).mono
   (budget σ _ (residue_aspect d r))
end OAI.ABC.Cost
section
open OAI.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
namespace OAI.ABC.Cost.Restore
variable {F:Type} [Field F]
variable {n:ℕ} {B V H d:Type}
private lemma sum_left {I:Type} (s:Finset I) (A:I → Matrix V B F) (P:Matrix H d F) :
   (∑ i ∈ s,A i) ⊗ₖ P = ∑ i ∈ s,A i ⊗ₖ P :=
 map_sum ((kroneckerBilinear (R:=F)).flip P) A s
private lemma split_tail (minus plus:Fin n → Matrix V B F) (β:ℝ) :
   piKronecker minus =
   (∑ J:Finset (Fin n) with (J.card:ℝ) ≤ β*n,
     piKronecker (J.piecewise (minus - plus) plus))+tail β minus plus:=by
 rw [add_comm]
 have h:=Finset.sum_filter_add_sum_filter_not Finset.univ
   (fun J:Finset (Fin n)=>β*n < J.card)
   (fun J=>piKronecker (J.piecewise (minus - plus) plus))
 simp only [not_lt] at h
 refine Eq.trans ?_ h.symm
 simpa only [piKroneckerMulti_apply,sub_add_cancel] using
   piKroneckerMulti.map_add_univ (minus - plus) plus
variable [Fintype V] [Fintype H]
def Robust (β:ℝ)
   (D:Matrix ((Fin n → B) × H) ((Fin n → V) × H) F) (π:Matrix B V F)
   (plus:Fin n → Matrix V B F) (P Q:Matrix H d F) : Prop :=
 ∀ (g:Fin n → Matrix V B F) (J:Finset (Fin n)),(J.card:ℝ) ≤ β*n →
   (∀ j ∉ J,g j = plus j) →
   D*(piKronecker g ⊗ₖ P) = piKronecker (fun j=>π*g j) ⊗ₖ Q
lemma decode_minus [DecidableEq B]
   {β:ℝ} (hβ:0 ≤ β)
   {D:Matrix ((Fin n → B) × H) ((Fin n → V) × H) F} {π:Matrix B V F}
   {minus plus:Fin n → Matrix V B F} (hm : ∀ j,π*minus j = 1)
   (hp : ∀ j,π*plus j = 1) {P Q:Matrix H d F}
   (rob:Robust β D π plus P Q) :
   D*(piKronecker minus ⊗ₖ P) = (1 ⊗ₖ Q)+D*(tail β minus plus ⊗ₖ P):=by
 have he:((∅ : Finset (Fin n)).card:ℝ) ≤ β*n:=by
   simpa using mul_nonneg hβ (Nat.cast_nonneg n)
 rw [split_tail minus plus β,add_kronecker,Matrix.mul_add,add_left_inj,sum_left,
   Matrix.mul_sum]
 refine (Finset.sum_eq_single_of_mem ∅
   (Finset.mem_filter.2 ⟨Finset.mem_univ _,he⟩) ?_).trans ?_
 · intro J hJ hne
   rw [rob _ J (Finset.mem_filter.1 hJ).2
     (fun _ hj=>Finset.piecewise_eq_of_notMem _ _ _ hj)]
   obtain ⟨j,hj⟩:=Finset.nonempty_iff_ne_empty.mpr hne
   rw [piKronecker_eq_zero _ (i:=j),zero_kronecker]
   rw [Finset.piecewise_eq_of_mem _ _ _ hj,Pi.sub_apply,Matrix.mul_sub,hm,hp,sub_self]
 · rw [Finset.piecewise_empty,rob _ ∅ he (fun _ _=>rfl),funext hp,piKronecker_one]
variable {β:ℝ} {π:Matrix B V F}
lemma Robust.zero (D:Matrix ((Fin n → B) × H) ((Fin n → V) × H) F)
   (plus:Fin n → Matrix V B F) :
   Robust β D π plus (0:Matrix H d F) 0:=by
 intro g J _ _
 rw [kronecker_zero,Matrix.mul_zero,kronecker_zero]
lemma restoring_decoder [Fintype B] [Fintype d] [DecidableEq d]
   {I J C:Type} {S:I → J → Matrix H d F} {first:J}
   {g:I → Fin n → C → Matrix V B F}
   (h:Decoder.HasDecode β S first π g)
   (target:I) (δ:Fin n → C) :
   ∃ D:Matrix ((Fin n → B) × H) ((Fin n → V) × H) F,
     (∀ i j,Robust β D π (fun k=>g i k (δ k)) (S i first - S i j) 0) ∧
     Robust β D π (fun k=>g target k (δ k)) (S target first) (S target first):=by
 classical
 obtain ⟨dec,hd⟩:=h target δ
 refine ⟨(1 ⊗ₖ S target first)*dec, ?_, ?_⟩
 · intro i j P E hE hP
   erw [Matrix.mul_assoc,(hd i P E hE hP).1 j,Matrix.mul_zero,kronecker_zero]
 · intro P E hE hP
   erw [Matrix.mul_assoc,(hd target P E hE hP).2 rfl, ← mul_kronecker_mul,
     Matrix.one_mul,Matrix.mul_one]
end OAI.ABC.Cost.Restore
end
namespace OAI.ABC.Cost.Restore
open OAI.Transcendence.Tensor
open Matrix
open scoped Kronecker Classical
abbrev quad {S:Type} (A L M T:S) (α X Y δ:Type) : Layout S (α × X × Y × δ) :=
 (Layout.atom A α).prod ((Layout.atom L X).prod ((Layout.atom M Y).prod (.atom T δ)))
variable {F:Type} [CommSemiring F]
 {I J X Y α δ B V H d:Type} [Fintype V] [Fintype H]
 (m:X → α) (l:Y → δ)
 (U:B × X × (I × Y) × V → F)
 (P:I → J → Matrix H d F)
 (D:δ → Matrix (B × H) (V × H) F)
def route:((α × X × (I × J × Y × d) × δ) × H) × B × B → F :=
 fun (((a,x,(i,j,y,k),e),r),p,q) =>
   if a = m x ∧ e = l y then
     (D e*((of fun v p=>U (p,x,(i,y),v)) ⊗ₖ P i j)) (q,r) (p,k)
   else 0
variable {S:Type} (A L M T:S)
lemma route_res [Finite B] [Finite X] [Finite I] [Finite Y] [Finite α] [Finite δ] :
   ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
     (.wire M T δ)).prod (.wire M T H)).Res
     (tmul (tmul (tmul U (wire α F)) (wire δ F)) (wire H F))
     (((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
       (.wire A T B))
     (route m l U P D):=by
 let Aux:=((((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
   (.wire A T B)).prod ((Layout.atom T (V × H)).prod (.atom M H)))
 let pull:((((α × X × (I × J × Y × d) × δ) × H) × B × B) × (V × H) × H) → _ :=
   fun ((((a,x,(i,_,y,_),e),_),p,_),(v,t),u) =>
     ((((p,x,(i,y),v),(a,m x)),(l y,e)),(u,t))
 have hpull:Aux.Local
     ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
       (.wire M T δ)).prod (.wire M T H)) pull:=by
   rintro s _ _ ⟨⟨⟨⟨ha,hx,hy,he⟩,_⟩,hp,_⟩,hvt,hu⟩
   exact ⟨⟨⟨⟨hp,hx,fun h=>congrArg (fun z=>(z.1,z.2.2.1)) (hy h),
       fun h=>congrArg (fun z:V × H=>z.1) (hvt h)⟩,ha,fun h=>congrArg m (hx h)⟩,
     fun h=>congrArg (fun z=>l z.2.2.1) (hy h),he⟩,
     hu,fun h=>congrArg (fun z:V × H=>z.2) (hvt h)⟩
 have decode:Aux.At T
     (fun z=>D z.1.1.1.2.2.2 (z.1.2.2,z.1.1.2) z.2.1):=by
   rintro _ _ ⟨⟨⟨⟨_,_,_,he⟩,hr⟩,_,hq⟩,hvt,_⟩
   dsimp only
   rw [he rfl,hr rfl,hq rfl,hvt rfl]
 have probe:Aux.At M
     (fun z=>let w:=z.1.1.1.2.2.1; P w.1 w.2.1 z.2.2 w.2.2.2):=by
   rintro _ _ ⟨⟨⟨⟨_,_,hy,_⟩,_⟩,_⟩,_,hu⟩
   dsimp only
   rw [hy rfl,hu rfl]
 refine Eq.mp (congrArg _ ?_)
   (Layout.res_pull_contract _ hpull (decode.pure.mul probe.pure))
 funext ⟨⟨⟨a,x,⟨i,j,y,k⟩,e⟩,r⟩,p,q⟩
 rw [Fintype.sum_prod_type]
 simp only [pull,tmul_apply,wire,route]
 by_cases ha:a = m x
 · by_cases he:l y = e
   · rw [if_pos ⟨ha,he.symm⟩,Matrix.mul_apply]
     refine Finset.sum_congr rfl fun vt _ => ?_
     rw [Finset.sum_eq_single_of_mem vt.2 (Finset.mem_univ _)
       (by intro u _ hne; rw [if_neg hne,mul_zero,zero_mul])]
     rw [if_pos ha,if_pos he,if_pos rfl,mul_one,mul_one,mul_one]
     exact mul_left_comm _ _ _
   · simp [he,Ne.symm he]
 · simp [ha]
end OAI.ABC.Cost.Restore
namespace OAI.ABC.Cost.Restore
open OAI.Transcendence.Tensor OAI.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker Classical
variable {F:Type} [Field F] {n:ℕ}
variable {I J X α δ B V H d:Type}
def IsStack (m:X → α) (l:X → δ) (R:I → Fin n → Matrix X X F)
   (P:I → J → Matrix H d F) (U:((Fin n → α) × (Fin n → X) × (I × J × (Fin n → X) × d) × (Fin n → δ)) × H → F) : Prop :=
 ∀ a x i j y k e r,U ((a,x,(i,j,y,k),e),r) =
   if a = m ∘ x ∧ e = l ∘ y then
     (∏ t,R i t (y t) (x t))*P i j r k
   else 0
lemma IsStack.zero (m:X → α) (l:X → δ) (R:I → Fin n → Matrix X X F) :
   IsStack m l R (fun _ (_:J)=>(0:Matrix H d F)) 0:=by
 simp [IsStack]
def feed (f:α → Matrix V B F) (z:((Fin n → α) × (Fin n → X) × (I × J × (Fin n → X) × d) × (Fin n → δ)) × H) (p:(Fin n → B)) (v:(Fin n → V)) : F :=
 piKronecker (f ∘ z.1.1) v p
def readKernel (D:((Fin n → δ) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) F)) (z:((Fin n → α) × (Fin n → X) × (I × J × (Fin n → X) × d) × (Fin n → δ)) × H) (q:(Fin n → B)) (v:(Fin n → V)) (r:H) : F :=
 D z.1.2.2.2 (q,z.2) (v,r)
variable [Fintype V] [Fintype H] [DecidableEq B]
variable {m:X → α} {l:X → δ} {R:I → Fin n → Matrix X X F}
 {P Q:I → J → Matrix H d F}
 {f:α → Matrix V B F} {g:I → Fin n → δ → Matrix V B F}
 {β:ℝ} {π:Matrix B V F}
 {D:(Fin n → δ) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) F}
lemma test_error {U U':((Fin n → α) × (Fin n → X) × (I × J × (Fin n → X) × d) × (Fin n → δ)) × H → F} (hU:IsStack m l R P U) (hU':IsStack m l R Q U')
   (hβ:0 ≤ β) (hf : ∀ a,π*f a = 1) (hg : ∀ i t c,π*g i t c = 1)
   (hd : ∀ e i j,Robust β (D e) π (fun t=>g i t (e t)) (P i j) (Q i j)) :
   act (feed f) (readKernel D) U - tmul U' (wire (Fin n → B) F) =
     route (fun x=>m ∘ x) (fun y=>l ∘ y) (tailTensor β m l R f g) P D:=by
 funext ⟨⟨⟨a,x,⟨i,j,y,k⟩,e⟩,r⟩,p,q⟩
 simp only [Pi.sub_apply,act,feed,readKernel,tmul_apply,route,wire,hU _ _ _ _ _ _ _ _,
   hU' _ _ _ _ _ _ _ _]
 by_cases h:a = m ∘ x ∧ e = l ∘ y
 · simp only [if_pos h]
   let c := ∏ t,R i t (y t) (x t)
   have slice:(of fun v p=>tailTensor β m l R f g (p,x,(i,y),v)) =
       c • tail β (f ∘ a) (fun t=>g i t (e t)):=by
     rw [h.1,h.2]
     rfl
   rw [slice,smul_kronecker,Matrix.mul_smul,Matrix.smul_apply,
     eq_sub_of_add_eq' (decode_minus (minus:=f ∘ a) hβ
       (fun _=>hf _) (fun _=>hg ..) (hd e i j)).symm]
   rw [smul_eq_mul,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_prod_type,
     mul_sub,Finset.mul_sum]
   refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => ?_) ?_
   · rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun _ _ => ?_
     rw [mul_left_comm c,kroneckerMap_apply,mul_left_comm c]
   · rw [kroneckerMap_apply,Matrix.one_apply]
     by_cases hpq:p = q
     · rw [if_pos hpq,if_pos hpq.symm,mul_one,one_mul]
     · rw [if_neg hpq,if_neg (Ne.symm hpq),mul_zero,zero_mul,mul_zero]
 · simp [if_neg h]
end OAI.ABC.Cost.Restore
namespace OAI.ABC.Cost
open Restore NumberField OAI.Transcendence.Tensor
section
variable {K:Type} [Field K] [NumberField K] {σ:Scale} (d:Data K σ)
 {p:ℕ} [Fact p.Prime] (r:d.Residue p)
private lemma isStack (z:d.Blocks) :
   IsStack d.minus d.plus (fun i t=>Transport.red p (d.R i t))
     (fun i j=>(z i j).map r.red) (r.red ∘ d.stack z):=by
 intro a x i j y k e h
 rw [d.map_stack_apply]
 split_ifs <;> rfl
private lemma cheap_error (h:TailSpec) (R:UpperPrice (ZMod p))
   {w:ℝ} {n:ℕ} (mid:R.HasMid w n) (hw:2 ≤ w)
   (hn:Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n)
   {P Q:Fin σ.N → d.Alt → Matrix d.Row d.Col (ZMod p)}
   {U U':d.X → ZMod p}
   (hU:IsStack d.minus d.plus (fun i t=>Transport.red p (d.R i t)) P U)
   (hU':IsStack d.minus d.plus (fun i t=>Transport.red p (d.R i t)) Q U')
   (D:d.PlusN → Matrix ((Fin σ.n → r.B) × d.Row) ((Fin σ.n → r.V) × d.Row) (ZMod p))
   (hd : ∀ e i j,Robust σ.beta (D e) r.π (fun t=>r.Fplus i t (e t)) (P i j) (Q i j)) :
   R.Cheap (d.layout.prod (.wire σ.scene.A σ.scene.T (Fin σ.n → r.B)))
     (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin σ.n → r.B) (ZMod p)))
     (d.P+dist σ.scene.A σ.scene.T*Real.log (Nat.card (Fin σ.n → r.B)) -
       σ.n*σ.S^180):=by
 have hβ:0 ≤ σ.beta:=by unfold Scale.beta; positivity
 rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
 have ht:=h d r R mid hw hn
 have ht1:=R.tmul' ht (R.wire σ.scene.A σ.scene.L d.MinusN)
 have ht2:=R.tmul' ht1 (R.wire σ.scene.M σ.scene.T d.PlusN)
 have ht3:=R.tmul' ht2 (R.wire σ.scene.M σ.scene.T d.Row)
 refine R.mono' (R.res' ht3 (route_res ..)) ?_
 simp only [Nat.card_eq_fintype_card,Data.P]
 exact le_of_eq (by abel)
end
lemma testSpec (h:TailSpec) : TestSpec:=by
 intro K _ _ σ d p _ r R w n mid hw hn target
 choose D hD using restoring_decoder r.decode target
 refine ⟨feed r.Fminus,readKernel D, ?_, ?_, ?_, ?_⟩
 · intro x y hxy
   funext p v
   unfold feed
   rw [hxy.1.1 rfl]
 · intro x y hxy
   funext q v u
   unfold readKernel
   rw [hxy.1.2.2.2 rfl,hxy.2 rfl]
 · have z:tmul (0:d.X → ZMod p) (wire (Fin σ.n → r.B) (ZMod p)) = 0:=by
     funext x
     simp
   rw [← sub_zero (act _ _ _), ← z]
   refine cheap_error d r h R mid hw hn (isStack d r (d.old target.val))
     (IsStack.zero _ _ _) D ?_
   intro e i j
   unfold Data.old
   split
   · rw [Matrix.map_sub (hf:=r.red.map_sub)]
     exact (hD e).1 i j
   · rw [Matrix.map_zero (h:=r.red.map_zero)]
     exact Robust.zero _ _
 · have hc:=isStack d r (d.spike target (d.probe target d.first))
   refine cheap_error d r h R mid hw hn hc hc D ?_
   intro e i j
   unfold Data.spike
   split
   · next h=>rw [h.1]; exact (hD e).2
   · rw [Matrix.map_zero (h:=r.red.map_zero)]
     exact Robust.zero _ _
end OAI.ABC.Cost
namespace OAI.ABC.Cost.Focus
open OAI.Transcendence.Tensor
variable {S X B K:Type} {n:ℕ}
abbrev Output (n:ℕ) (X B:Type) :=
 FocusIdx (n+1) X × B × B
abbrev scene (L:Layout S X) (M A T:S) (n:ℕ) (B:Type) :=
 (focal L M A T (n+1)).prod (Layout.wire A T B)
section
variable [CommRing K]
def word (U C:X → K) (k i:Fin (n+1)) :=
 if i = k then C else U
def rest (U C:X → K) (k j:Fin (n+1)) (x:Fin (n+1) → X) : K :=
 ∏ i,word U C k (j.succAbove i) (x (j.succAbove i))
lemma markedTensor_split (U C:X → K) (k j:Fin (n+1)) (x:Fin (n+1) → X) :
   markedTensor (n+1) U C (k,x) = word U C k j (x j)*rest U C k j x :=
 Fin.prod_univ_succAbove (fun i=>word U C k i (x i)) j
lemma rest_hit (U C:X → K) (j:Fin (n+1)) (x:Fin (n+1) → X) :
   rest U C j j x = tpow U n (x ∘ j.succAbove):=by
 simp [rest,word,Fin.succAbove_ne]
def relabel [NeZero n] (j:Fin (n+1)) : Fin (n+1) → Fin n :=
 j.insertNth 0 id
lemma rest_miss [NeZero n] (U C:X → K) (k j:Fin (n+1))
   (x:Fin (n+1) → X) (h:k ≠ j) :
   rest U C k j x = markedTensor n U C (relabel j k,x ∘ j.succAbove):=by
 cases k using j.succAboveCases
 · exact (h rfl).elim
 · simp [rest,word,markedTensor,relabel]
section
variable (U C:X → K) (test:(X → K) → X × B × B → K)
def actual:Output n X B → K
 | (((k,x),a,t),bb) =>
   if a = t then test (word U C k a) (x a,bb)*rest U C k a x else 0
def term (j:Fin (n+1)) (hit:Bool) (bad:X × B × B → K) :
   Output n X B → K
 | (((k,x),a,t),bb) =>
   if a = j ∧ t = j ∧ decide (k = j) = hit then
     bad (x j,bb)*rest U C k j x
   else 0
def flaw (p:Fin (n+1) × Bool) : Output n X B → K :=
 term U C p.1 p.2
   (if p.2 then test C - tmul C (wire B K) else test U)
lemma sum_flaw :
   (∑ p:Fin (n+1) × Bool,flaw U C test p) =
     actual U C test - tmul (focus (n+1) U C) (wire B K):=by
 funext ⟨⟨⟨k,x⟩,a,t⟩,bb⟩
 rw [Finset.sum_apply,Fintype.sum_eq_single (a,decide (k = a))]
 · simp only [flaw,term,Pi.sub_apply,actual,tmul_apply,focus]
   rcases eq_or_ne k a with rfl | h
   · rw [markedTensor_split U C k k]
     by_cases h:t = k
     · simp [word,h]
       rw [sub_mul,mul_right_comm _ (wire B K bb)]
     · simp [h,Ne.symm h]
   · simp [h,Ne.symm h,word,eq_comm]
 · rintro ⟨j,hit⟩ ne
   simp only [flaw,term]
   refine if_neg ?_
   rintro ⟨rfl,_,eq⟩
   exact ne (Prod.ext rfl eq.symm)
end
section
variable (L:Layout S X) (M A T:S)
def mask (j:Fin (n+1)) (hit:Bool) : Output n X B → K
 | (((k,_),a,t),_) =>
   (if a = j then 1 else 0) *
   (if t = j then 1 else 0) *
   (if decide (k = j) = hit then 1 else 0)
lemma mask_pure (j:Fin (n+1)) (hit:Bool) :
   (scene L M A T n B).Pure (mask (K:=K) j hit):=by
 let layout:=scene L M A T n B
 have hA:layout.At A (fun y=>if y.1.2.1 = j then 1 else (0:K)) :=
   fun y z h=>by dsimp only; rw [h.1.2.1 rfl]
 have hT:layout.At T (fun y=>if y.1.2.2 = j then 1 else (0:K)) :=
   fun y z h=>by dsimp only; rw [h.1.2.2 rfl]
 have hM:layout.At M
     (fun y=>if decide (y.1.1.1 = j) = hit then 1 else (0:K)) :=
   fun y z h=>by dsimp only; rw [h.1.1.1 rfl]
 exact (hA.pure.mul hT.pure).mul hM.pure
variable [Finite X] [Finite B]
variable (U C:X → K)
lemma res_term
   (j:Fin (n+1)) (hit:Bool) (bad:X × B × B → K)
   {Z:Type} [Finite Z] {N:Layout S Z} {r:Z → K}
   (readout:Fin (n+1) × (Fin (n+1) → X) → Z)
   (hl:(wave L M (n+1)).Local N readout)
   (hr : ∀ k x,decide (k = j) = hit → rest U C k j x = r (readout (k,x))) :
   ((L.prod (Layout.wire A T B)).prod N).Res (tmul bad r)
     (scene L M A T n B) (term U C j hit bad):=by
 let f:Output n X B → (X × B × B) × Z :=
   fun (((k,x),_,_),bb)=>((x j,bb),readout (k,x))
 have loc:(scene L M A T n B).Local ((L.prod (Layout.wire A T B)).prod N) f :=
   fun s _ _ h=>⟨⟨h.1.1.2 j,h.2⟩,hl s h.1.1⟩
 have eq:term U C j hit bad = fun y=>tmul bad r (f y)*mask j hit y:=by
   funext ⟨⟨⟨k,x⟩,a,t⟩,bb⟩
   by_cases h:decide (k = j) = hit
   · by_cases ht:t = j <;> simp [term,f,mask,h,hr k x h,ht]
   · simp [term,mask,h]
 rw [eq]
 exact Layout.res_pull_mul _ loc (mask_pure ..)
variable (test:(X → K) → X × B × B → K)
lemma res_hit (j:Fin (n+1)) :
   ((L.prod (Layout.wire A T B)).prod (L.pow n)).Res
     (tmul (test C - tmul C (wire B K)) (tpow U n))
     (scene L M A T n B) (flaw U C test (j,true)):=by
 apply res_term L M A T U C j true _ (fun z=>z.2 ∘ j.succAbove)
 · exact fun s _ _ h i=>h.2 _
 · intro k x e; have:=of_decide_eq_true e
   subst k
   exact rest_hit ..
lemma res_miss [NeZero n] (j:Fin (n+1)) :
   ((L.prod (Layout.wire A T B)).prod (wave L M n)).Res
     (tmul (test U) (markedTensor n U C))
     (scene L M A T n B) (flaw U C test (j,false)):=by
 apply res_term L M A T U C j false _
   (fun z=>(relabel j z.1,z.2 ∘ j.succAbove))
 · intro s y z h
   exact ⟨fun e=>congrArg (relabel j) (h.1 e),fun _=>h.2 _⟩
 · exact fun k x e=>rest_miss U C k j x (of_decide_eq_false e)
end
section
variable {H V:Type}
def replace (x:Fin (n+1) → X × H) (t:Fin (n+1)) (h:H)
   (i:Fin (n+1)) : X × H :=
 ((x i).1,if i = t then h else (x i).2)
lemma replace_local {D:Layout S X} {T:S}
   {x x':Fin (n+1) → X × H} {t t':Fin (n+1)} {h h':H} {s:S}
   (hx:((D.prod (Layout.atom T H)).pow (n+1)).rel s x x')
   (ht:s = T → t = t') (hh:s = T → h = h') :
   ((D.prod (Layout.atom T H)).pow (n+1)).rel s (replace x t h) (replace x' t' h'):=by
 intro i
 refine ⟨(hx i).1,fun e => ?_⟩
 simp only [replace,ht e,hh e,(hx i).2 e]
lemma rest_replace (U C:X × H → K) (k j:Fin (n+1))
   (x:Fin (n+1) → X × H) (h:H) :
   rest U C k j (replace x j h) = rest U C k j x:=by
 simp [rest,replace,Fin.succAbove_ne]
variable (f:X × H → B → V → K) (g:X × H → B → V → H → K)
def feed :
   Output n (X × H) B × ((V × V) × H) →
     FocusIdx (n+1) (X × H) × V × V
 | ((((k,x),a,t),_),(vv,h))=>(((k,replace x t h),a,t),vv)
def factorA:Output n (X × H) B × ((V × V) × H) → K
 | ((((_,x),a,_),bb),(vv,_))=>f (x a) bb.1 vv.1
def factorT:Output n (X × H) B × ((V × V) × H) → K
 | ((((_,x),_,t),bb),(vv,h))=>g (x t) bb.2 vv.2 h
variable {L:Layout S (X × H)} {A M T:S}
def jointly (L:Layout S (X × H)) (M A T:S) (n:ℕ) (B V:Type) :=
 (scene L M A T n B).prod ((Layout.wire A T V).prod (Layout.atom T H))
lemma feed_local (D:Layout S X) :
   let L:=D.prod (Layout.atom T H)
   (jointly L M A T n B V).Local (scene L M A T n V) feed:=by
 intro L s z z' hz
 have hc:=hz.1.1.1
 have hp:=hz.1.1.2
 exact ⟨⟨⟨hc.1,replace_local hc.2 hp.2 hz.2.2⟩,hp⟩,hz.2.1⟩
end
end
section
variable {H V:Type}
variable (f:X × H → B → V → K) (g:X × H → B → V → H → K)
variable {L:Layout S (X × H)} {A M T:S}
lemma factorA_at (hf:L.At A f) :
   (jointly L M A T n B V).At A (factorA f):=by
 rintro ⟨⟨⟨⟨k,x⟩,a,t⟩,bb⟩,vv,h⟩ ⟨⟨⟨⟨k',x'⟩,a',t'⟩,bb'⟩,vv',h'⟩ hz
 have ef:f (x a) = f (x' a'):=by
   have ea:a = a':=hz.1.1.2.1 rfl
   rw [ea]
   exact hf _ _ (hz.1.1.1.2 _)
 simp only [factorA]
 exact congr (congr ef (hz.1.2.1 rfl)) (hz.2.1.1 rfl)
lemma factorT_at (hg:L.At T g) :
   (jointly L M A T n B V).At T (factorT g):=by
 rintro ⟨⟨⟨⟨k,x⟩,a,t⟩,bb⟩,vv,h⟩ ⟨⟨⟨⟨k',x'⟩,a',t'⟩,bb'⟩,vv',h'⟩ hz
 have eg:g (x t) = g (x' t'):=by
   have et:t = t':=hz.1.1.2.2 rfl
   rw [et]
   exact hg _ _ (hz.1.1.1.2 _)
 simp only [factorT]
 exact congr (congr (congr eg (hz.1.2.2 rfl)) (hz.2.1.2 rfl)) (hz.2.2 rfl)
end
section
variable [CommRing K]
section
variable {H V:Type}
variable (f:X × H → B → V → K) (g:X × H → B → V → H → K)
variable {L:Layout S (X × H)} {A M T:S}
variable [Fintype V] [Fintype H]
lemma actual_eq (U C:X × H → K) (y:Output n (X × H) B) :
   actual U C (act f g) y =
     ∑ z,tmul (tmul (markedTensor (n+1) U C) (wire (Fin (n+1)) K)) (wire V K) (feed (y,z)) *
       (factorA f (y,z)*factorT g (y,z)):=by
 rcases y with ⟨⟨⟨k,x⟩,a,t⟩,bb⟩
 simp only [actual,Fintype.sum_prod_type,tmul_apply,feed,wire,factorA,factorT]
 rcases eq_or_ne a t with rfl | ne
 · simp [act,Finset.sum_mul]
   refine Finset.sum_congr rfl fun v _ => ?_
   rw [Finset.sum_comm]
   refine Finset.sum_congr rfl fun h _ => ?_
   rw [Fintype.sum_eq_single v]
   · rw [if_pos rfl,markedTensor_split U C k a,rest_replace]
     simp only [replace, ↓reduceIte]
     ac_rfl
   · exact fun _ ne=>if_neg (Ne.symm ne)
 · simp [ne]
lemma res_actual [Finite X]
   (shape : ∃ D:Layout S X,L = D.prod (Layout.atom T H))
   (hf:L.At A f) (hg:L.At T g)
   (U C:X × H → K) :
   (scene L M A T n V).Res
     (tmul (tmul (markedTensor (n+1) U C) (wire (Fin (n+1)) K)) (wire V K))
     (scene L M A T n B) (actual U C (act f g)):=by
 obtain ⟨D,rfl⟩:=shape
 rw [funext (actual_eq f g U C)]
 exact Layout.res_pull_contract _ (feed_local D)
   ((factorA_at f hf).pure.mul (factorT_at g hg).pure)
end
end
end OAI.ABC.Cost.Focus
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH
section
namespace Focus
variable {K X:Type} [Field K] {n:ℕ} {A M T:Plane}
 {L:Layout Plane X}
def block (U C:X → K) (j:Fin n) (y:FocusIdx n X) : K :=
 if y.1.1 = j then focus n U C y else 0
lemma blocks (U C:X → K) :
   focus n U C = ∑ j,block U C j:=by
 funext y
 simp [Finset.sum_apply,block]
lemma block_ne {U C:X → K} {j:Fin n} {y:FocusIdx n X}
   (h:block U C j y ≠ 0) :
   y.1.1 = j ∧ y.2.1 = j ∧ y.2.2 = j:=by
 rw [block,focus] at h
 split at h
 · rename_i e; subst j
   split at h
   · exact ⟨rfl,by assumption⟩
   · exact (h rfl).elim
 · exact (h rfl).elim
lemma isBlock (U C:X → K) :
   IsBlock {A,M,T} (focal L M A T n) (block U C):=by
 intro a ha i j y z hyz hy hz
 rcases block_ne hy with ⟨my,ay,ty⟩
 rcases block_ne hz with ⟨mz,az,tz⟩
 simp only [Finset.mem_insert,Finset.mem_singleton] at ha
 rcases ha with rfl | rfl | rfl
 · rw [← ay, ← az]; exact hyz.2.1 rfl
 · rw [← my, ← mz]; exact hyz.1.1 rfl
 · rw [← ty, ← tz]; exact hyz.2.2 rfl
def atTag (j:Fin (n+1)) (z:(Fin n → X) × X) : FocusIdx (n+1) X :=
 ((j,j.insertNth z.2 z.1),j,j)
lemma atTag_local (j:Fin (n+1)) :
   ((L.pow n).prod L).Local (focal L M A T (n+1)) (atTag j):=by
 intro a z z' h
 refine ⟨⟨fun _=>rfl, ?_⟩,fun _=>rfl,fun _=>rfl⟩
 intro i
 cases i using j.succAboveCases
 · simpa only [atTag,Fin.insertNth_apply_same] using h.2
 · rename_i t
   simpa only [atTag,Fin.insertNth_apply_succAbove] using h.1 t
lemma atTag_get (U C:X → K) (j:Fin (n+1)) (z:(Fin n → X) × X) :
   tmul (tpow U n) C z = block U C j (atTag j z):=by
 simp only [tmul_apply,block,atTag,focus, ↓reduceIte,and_self,markedTensor]
 rw [Fin.prod_univ_succAbove _ j]
 simp [Fin.succAbove_ne,mul_comm]
end Focus
open Focus
lemma focus_lower
   {K X:Type} [Field K] [Finite X] {v:AbsoluteValue K ℝ}
   (P:PlanePrice v)
   {A M T:Plane} {s:Finset Plane} (hb:Bonus s {A,M,T})
   (n:ℕ) {L:Layout Plane X} (hs:(focal L M A T (n+1)).supp ⊆ s)
   {U C:X → K} {u c:ℝ} (hu:P.val L U = ↑u) (hc:(↑c:WithBot ℝ) ≤ P.val L C) :
   ((n*u+c+Flat.width {A,M,T} * Real.log (n+1) : ℝ) : WithBot ℝ) ≤
     P.val (focal L M A T (n+1)) (focus (n+1) U C):=by
 have gain (j:Fin (n+1)) :
     ((n*u+c:ℝ) : WithBot ℝ) ≤
       P.val (focal L M A T (n+1)) (block U C j):=by
   apply le_trans _ (P.val_le_of_pull (atTag_local j) (atTag_get U C j))
   rw [P.val_tmul,P.val_tpow,hu,WithBot.coe_add, ← nsmul_eq_mul,WithBot.coe_nsmul]
   exact add_le_add le_rfl hc
 rw [blocks]
 simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hb P hs (isBlock U C) gain
end
end OAI.ABC.Cost
namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH NumberField
namespace Focus
variable {k:Type} [Field k]
variable {R:UpperPrice k} {n:ℕ} {s:Finset Plane} {A M T:Plane} {u fee err:ℝ}
lemma error [NeZero n]
   {X B:Type} [Finite X] [Finite B]
   {L:Layout Plane X} {U C:X → k}
   {test:(X → k) → X × B × B → k}
   (hs:s.Nonempty) (hsupp:(scene L M A T n B).supp ⊆ s)
   (hu:R.Cheap L U u) (hf:0 ≤ fee)
   (hn:R.Cheap (wave L M n) (markedTensor n U C) (n*u+fee))
   (ha:R.Cheap (L.prod (Layout.wire A T B)) (test U) err)
   (hb:R.Cheap (L.prod (Layout.wire A T B))
     (test C - tmul C (wire B k)) err) :
   R.Cheap (scene L M A T n B)
     (actual U C test - tmul (focus (n+1) U C) (wire B k))
     ((n*u+fee)+(err+Flat.width s*(Real.log (n+1)+Real.log 2))):=by
 have terms (p:Fin (n+1) × Bool) :
     R.Cheap (scene L M A T n B) (flaw U C test p) ((n*u+fee)+err):=by
   rw [add_comm _ err]
   rcases p with ⟨j,_ | _⟩
   · exact (ha.tmul hn).res (res_miss ..)
   · have power:=(hu.tpow n).mono (le_add_of_nonneg_right hf)
     exact (hb.tmul power).res (res_hit ..)
 have allTerms:=R.sum hs hsupp terms
 rw [sum_flaw,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
   Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
   Real.log_mul (by positivity) (by norm_num)] at allTerms
 rwa [← add_assoc]
lemma upper [NeZero n]
   {X H B V:Type} [Finite X] [Fintype H] [Finite B] [Fintype V]
   {L:Layout Plane (X × H)} {U C:X × H → k}
   (hs:s.Nonempty) (hsupp:(scene L M A T n B).supp ⊆ s)
   (shape : ∃ D:Layout Plane X,L = D.prod (Layout.atom T H))
   (hu:R.Cheap L U u) (hfee:0 ≤ fee)
   (hn:R.Cheap (wave L M n) (markedTensor n U C) (n*u+fee))
   (hn':R.Cheap (wave L M (n+1)) (markedTensor (n+1) U C) (((n+1:ℕ) : ℝ)*u+fee))
   (htest:HasTest R A T B V L U C err) :
   R.Cheap (scene L M A T n B)
     (tmul (focus (n+1) U C) (wire B k))
     ((n*u+fee)+max
       (u+dist A T*Real.log (n+1)+dist A T*Real.log (Nat.card V))
       (err+Flat.width s*(Real.log (n+1)+Real.log 2)) +
       Flat.width s*Real.log 2):=by
 obtain ⟨f,g,hf,hg,huErr,hcErr⟩:=htest
 have tags:=R.wire A T (Fin (n+1))
 rw [Nat.card_eq_fintype_card,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at tags
 have hactual:=((hn'.tmul tags).tmul (R.wire A T V)).res
   (res_actual f g shape hf hg U C)
 have reorg (x y:ℝ) :
     ((n+1:ℕ) : ℝ)*u+fee+x+y = (n*u+fee)+(u+x+y):=by
   push_cast; ring
 rw [reorg] at hactual
 have herror:=error hs hsupp hu hfee hn huErr hcErr
 have both:=hactual.sub herror hs hsupp
 rwa [sub_sub_cancel, ← add_max] at both
end Focus
lemma activation:Activation:=by
 intro K k _ _ _ X H B V _ _ _ _ _ A M T s m L U C P R red u c fee err w d
   hm hA hM hT hbonus hshape hL hU hC hfee hMarked hRec hw hd htest
 obtain (_ | n):=m
 · omega
 have:NeZero n:=⟨by omega⟩
 have hs:s.Nonempty:=⟨_,hA⟩
 have hfocus:=focal_supp (n+1) hL hM hA hT
 have hsupp:(Focus.scene L M A T n B).supp ⊆ s :=
   (Layout.supp_prod ..).trans (Set.union_subset hfocus (FocusIdx.wire_supp hA hT))
 have coupons (i:ℕ) (hi:1 ≤ i) (hi':i ≤ n+1) :
     R.Cheap (wave L M i) (markedTensor i (red ∘ U) (red ∘ C)) (i*u+fee):=by
   rw [← markedTensor_map]
   apply hRec.reduce
   rw [markedTensor_map]
   exact hMarked i hi hi'
 have upper:=Focus.upper hs hsupp hshape (hRec.reduce hU.le) hfee
   (coupons n (by omega) (by omega))
   (coupons (n+1) (by omega) le_rfl) htest
 rw [← focus_map] at upper
 have back:=hRec.recover upper hs hfocus hA hT hw hd
 rw [focus_map] at back
 have lower:=focus_lower P.toPrice hbonus n hfocus hU hC
 have both:=(add_le_add lower le_rfl).trans back
 rw [← WithBot.coe_add,WithBot.coe_le_coe] at both
 rw [Nat.cast_add,Nat.cast_one]
 linear_combination both
end OAI.ABC.Cost
namespace OAI.ABC.Cost
lemma price_jump:PriceJump :=
 price_jump_of boundSpec markedBound (testSpec tailSpec) activation
end OAI.ABC.Cost
end

open OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1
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

open OAI.ABC OAI.ABC.Cost OAI.ERH Price Price.Height Schanuel Filter NumberField Real

private lemma obstruction (h:heightProfiles.choose.Nonempty) : TensorHeight.HeightObstruction := by
  obtain ⟨v,h⟩ := h
  obtain ⟨hp,ht⟩ := (heightProfiles.choose_spec v).mp h
  obtain ⟨h,tight,conic⟩ := (planeProfiles.choose_spec v).mp hp
  obtain ⟨hn,hz,hm,hp,hw⟩ := ((profiles Plane).choose_spec v).mp h
  let P : Flat.Profile := {
    ρ := fun {X} L => v X L.rel
    nonneg := fun {X} _ _ L => hn L.rel (validLayout L)
    zero := fun {X} _ _ L => hz L.rel (validLayout L)
    mono := fun {X Y} _ _ _ _ {L M T U} h =>
      hm L.rel (validLayout L) M.rel (validLayout M) T U ((resIff L M T U).mpr h)
    prod := fun {I} _ {X} _ _ L T => hp (fun i => (L i).rel) (fun i => validLayout (L i)) T
    weak := by
      intro s
      obtain ⟨c,hc,g⟩ := hw s
      exact ⟨c,hc,fun {X} _ _ L => g L.rel (validLayout L)⟩
  }
  refine ⟨P,?_,?_,?_⟩
  · intro a b
    refine Eq.trans ?_ (tight a b)
    dsimp only [Flat.Profile.overhead,Flat.Profile.shPrice,Flat.Profile.log,P]
    congr 2
    funext x
    simp only [shared]
    split <;> simp_all only
  · intro S X _ _ L
    exact conic L.rel (validLayout L)
  · intro X _ _ L
    exact ht L.rel (validLayout L)

private lemma impossible (h:heightProfiles.choose.Nonempty) {σ:Scale}
    (z:Cost.Data ℚ σ) (win:∀ i,z.Wins i)
    (tall:z.Tall (threshold σ)) (dec:z.Decodable) : False := by
  obtain ⟨H,ha⟩ := exists_of_heightObstruction (obstruction h)
  have recovery : Recovery H := recovery_of_productFormulaAt H (Envelope.thermalize H (archOnly_height ha))
  obtain ⟨hu,_⟩ := boundSpec z H dec
  let f := fun j => H.real z.layout (algebraMap (𝓞 ℚ) ℚ ∘ z.U j)
  have bound:f σ.N - f 1 ≤ 3*σ.n*σ.S^120 := by
    unfold f
    linear_combination (hu _ σ.N_pos).upper+(hu 1 zero_lt_one).lower
  obtain ⟨i,hi,step⟩ := Cost.small_step (σ := σ) f bound
  refine (price_jump z H (HeightPrice.menu ha) recovery i hi (win i) tall dec).not_ge (step.trans ?_)
  have hm:(0:ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  gcongr
  exact le_mul_of_one_le_left hm.le (by norm_num)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1.H3 := by
  classical
  rintro hh ⟨S,n,hS,hn,all⟩
  let σ : Scale := ⟨S,hS,n,hn⟩
  obtain ⟨R,C,D,U,W,fR,fC,fD,fU,fW,dC,dD,nR,nC,nD,nU,nW,h,M,a,b,L,hp,sep,asp,
    good,ea,eb,su,sw,det,small,tall,e,cert⟩ :=
      ((attainable S n).choose_spec _).mp (all (threshold σ))
  have hm (i:Fin σ.N) : Rational.GoodProbe (σ.zeta*h i) (h i) (M i) :=
    ((probeSet _ _).choose_spec _).mp (good i)
  let d:ProbeData ℚ σ := {
    Row := R
    Col := C
    Alt := Fin 3
    first := 0
    another := ⟨1,by decide⟩
    halt := le_trans (by norm_num) σ.hS
    h := h
    h_pos := hp
    h_sep := sep
    probe := fun i l => (M i l).map Int.cast
    upper := by
      intro i l v r c
      simpa only [Matrix.map_apply,map_intCast] using Rational.place_upper ((hm i).1 l r c) v
    saving := by
      intro i
      obtain ⟨f,hf,g⟩ := (hm i).2.1.place (K := ℚ)
      refine ⟨f,hf.light, ?_, ?_⟩
      · rw [hf.eq,neg_mul]
      · simpa only [Matrix.map_apply,map_intCast] using g
    disjoint := by
      intro i l hl r c h' c'
      apply (mul_eq_zero.mp ?_).resolve_left h'
      rw [Matrix.map_apply,Matrix.map_apply, ← Int.cast_mul,
        (hm i).2.2 l hl r c c',Int.cast_zero]
    aspect := asp }
  let Z:Cost.Data ℚ σ := {
    toLooseProbeData := d.toLooseProbeData
    D := D
    Minus := U
    Plus := W
    minus := a
    plus := b
    even_minus := ea
    even_plus := eb
    size_minus := su
    size_plus := sw
    R := L
    det_ne := det
    small := small }
  apply impossible hh Z d.wins tall
  refine ⟨e,cert.mono ?_⟩
  intro p hp
  obtain ⟨inst,V,B,fV,fB,dV,dB,nV,nB,prj,x,y,card,aspect,hx,hy,split,decode⟩ :=
    ((residueSet S a b L M e).choose_spec p).mp hp
  let red:𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  have hprobe:(fun i l => (Z.probe i l).map red) =
      fun i l => (M i l).map Int.cast := by
    funext i l r c
    exact map_intCast red _
  let z:Z.Residue p := {
    red := red
    V := V
    B := B
    aspect := aspect
    «π» := prj
    Fminus := x
    Fplus := y
    proj_minus := hx
    proj_plus := hy
    split := split
    decode := by rw [hprobe]; exact decode }
  exact ⟨inst,z,card⟩
