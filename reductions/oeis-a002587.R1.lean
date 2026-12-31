import OMAStatements.S_oeis_a002587
import Mathlib

-- Credit: @kent234535
/-!
OEIS A002587: Quadratic lower bound infinitely often for the largest prime factor of `2^n + 1`
(`oeis-a002587`).
Adapted under Apache License 2.0 from:
- OpenAI, openai/math (https://github.com/openai/math, commits 2c4c41bc and 25d68c07, Apache-2.0)
- @jsbls (`proofs/FermatCatalanConjecture.fermat_catalan.lean`, Apache-2.0)
- `reductions/ABC.abc.variants.lt_constant_mul.R3*.lean` (Apache-2.0)
See LICENSE for Apache License 2.0.
-/

noncomputable section

namespace OAI.ABC

public structure Scale where
  S:ℝ
  hS:10^10 ≤ S
  n:ℕ
  hn:1 ≤ n

namespace Scale
variable (σ:Scale)

public def Cstar:ℝ := σ.S^2

public def rho:ℝ := 1/σ.S^3

public def zeta:ℝ := 1/σ.S

public def B:ℝ := σ.S^200

public def mstar:ℕ := ⌈Real.exp (100*σ.n*σ.B)⌉₊

public def separation:ℝ := 1+64*σ.mstar/σ.zeta

public def N:ℕ := ⌈Real.exp (1000*σ.n*σ.B)⌉₊

public def gamma:ℝ := 1/σ.S^3

public def a:ℝ := 1/σ.S^7

public def beta:ℝ := 1/σ.S^10

public def lam:ℝ := 1/σ.S^5

public def kappa:ℝ := σ.S^11

public def cmask:ℝ := σ.S^20

end Scale

end OAI.ABC

/- Adapted from OpenAI, openai/math 2c4c41bc, the price argument for ABC, Apache 2.0. -/

section
open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.Transcendence.Arith
section
variable (K:Type*) [Field K] [NumberField K]

public abbrev FinPlace := HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v:InfinitePlace K)
| fin (v:FinPlace K)
variable {K}
section
variable {L:Type*} [Field L] [NumberField L]

namespace FinPlace
variable (v:FinPlace K)

public def resPrime:Nat.Primes :=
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

public abbrev place:Place K := .fin v

public def e:ℕ := v.asIdeal.ramificationIdx ℤ

public def f:ℕ := v.asIdeal.inertiaDeg ℤ

public def deg:ℕ := v.e*v.f

lemma e_pos:0 < v.e := by
  let:AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..

lemma f_pos:0 < v.f := by
  let:AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos:0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

public def mathlib:FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq:Ideal.absNorm v.asIdeal = v.resPrime.val^v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x^(v.deg:ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

public def abv:AbsoluteValue K ℝ where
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

public def abv:AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

public def deg:ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

public def base:Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

public def IsInf:Prop := v.base = none

public def weight:ℝ := v.deg/(Module.finrank ℚ K:ℝ)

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

public structure Layout (S X:Type) where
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

public def atom (s:S) (X:Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl,fun h e => (h e).symm,fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_,fun _ e => congrArg f e.symm⟩
@[simp]
lemma rel_atom (s t:S) (x y:X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl

public def subsingle (S X:Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩,id,fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x,fun _ => ⟨⟩⟩

public def prod (L:Layout S X) (M:Layout S Y) : Layout S (X × Y) where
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

public def pi {A:I → Type} (L : ∀ i,Layout S (A i)) : Layout S (∀ i,A i) where
  rel s a b := ∀ i,(L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x,fun s i => hx i s⟩

public def comap (L:Layout S X) (e:Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a),fun h => L.symm h,fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x,by simpa only [Equiv.apply_symm_apply]⟩

public def map (L:Layout S X) (f:S → S') : Layout S' X where
  rel t x y := ∀ s,f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y,fun t s e => e ▸ hy s⟩

public abbrev pow (L:Layout S X) (n:ℕ) : Layout S (Fin n → X) := pi (fun _ => L)

public abbrev wire (s t:S) (X:Type) := (atom s X).prod (atom t X)

public abbrev triple (s t u:S) (X:Type) := (atom s X).prod (wire t u X)

public abbrev shared (f:I → S) (X:Type) := pi (fun i => atom (f i) X)
variable (L:Layout S X) (M:Layout S Y)
@[simp]
lemma rel_prod (s:S) (a b:X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl
@[simp]
lemma rel_pi {A:I → Type} (Ls : ∀ i,Layout S (A i)) (s:S) (a b : ∀ i,A i) :
    (pi Ls).rel s a b ↔ ∀ i,(Ls i).rel s (a i) (b i) := Iff.rfl
@[simp]
lemma rel_comap (e:Y ≃ X) (s:S) (a b:Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl
@[simp]
lemma rel_map (f:S → S') (t:S') (x y:X) :
    (L.map f).rel t x y ↔ ∀ s,f s = t → L.rel s x y := Iff.rfl

public def supp:Set S := {s | ∃ x y, ¬ L.rel s x y}

lemma rel_of_notMem {s:S} (h:s ∉ L.supp) (x y:X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩

public def At (s:S) (f:X → K) : Prop :=
  ∀ x y,L.rel s x y → f x = f y

public def Local (f:X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄,L.rel s x y → M.rel s (f x) (f y)

public def Pure [CommMonoid K] (T:X → K) : Prop :=
  ∃ (s:Finset S) (c:K) (f:S → X → K),
    (∀ i,L.At i (f i)) ∧ ∀ x,T x = c * ∏ i ∈ s,f i x

public def Res (L:Layout S X) [CommSemiring K] (T:X → K)
    (M:Layout S Y) (U:Y → K) : Prop :=
  ∃ f:X × Y → K,(L.prod M).Pure f ∧ ∀ y,U y = ∑ᶠ x,T x*f (x,y)

lemma res_iff [Fintype X] [CommSemiring K] (T:X → K) (U:Y → K) :
    L.Res T M U ↔ ∃ f:X × Y → K,(L.prod M).Pure f ∧ ∀ y,U y = ∑ x,T x*f (x,y) := by
  simp only [Res,finsum_eq_sum_of_fintype]

end Layout

public def tmul [Mul K] (T:X → K) (U:Y → K) : X × Y → K :=
  fun p => T p.1*U p.2

public def tpi [Fintype I] {A:I → Type} [CommMonoid K]
    (T : ∀ i,A i → K) : (∀ i,A i) → K :=
  fun x => ∏ i,T i (x i)

public abbrev tpow [CommMonoid K] (T:X → K) (n:ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)

@[simp] lemma tmul_apply [Mul K] (T:X → K) (U:Y → K) (p:X × Y) :
    tmul T U p = T p.1*U p.2 := rfl

@[simp] lemma tpi_apply [Fintype I] {A:I → Type} [CommMonoid K]
    (T : ∀ i,A i → K) (x : ∀ i,A i) :
    tpi T x = ∏ i,T i (x i) := rfl

lemma tpow_apply [CommMonoid K] (T:X → K) (n:ℕ) (x:Fin n → X) :
    tpow T n x = ∏ i,T (x i) := rfl
open Classical

public def wire (X K:Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0

public def triple (X K:Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0

public def shared (I X K:Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j,p i = p j then 1 else 0

end OAI.Transcendence.Tensor

namespace OAI.Transcendence.Tensor

public abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {S X:Type}

public def bits (X:Type) : ℝ := Real.logb 2 (Nat.card X)

public def perim3 [Dist S] (a b c:S) := (dist a b+dist b c+dist c a)/2

public structure Wires (S:Type) where
  E:Type
  [finE:Fintype E]
  src:E → S
  dst:E → S
  alphabet:E → Type
  [finA : ∀ i,Fintype (alphabet i)]
  [nonempty : ∀ i,Nonempty (alphabet i)]
public instance inst_Wires_finE:type_of% @Wires.finE := @Wires.finE
public instance inst_Wires_finA:type_of% @Wires.finA := @Wires.finA
public instance inst_Wires_nonempty:type_of% @Wires.nonempty := @Wires.nonempty

namespace Wires
variable (W:Wires S)

public abbrev Index := ∀ i,W.alphabet i × W.alphabet i

public def layout:Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)

public def tensor (K:Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K

public def cost [Dist S] : ℝ :=
  ∑ i,dist (W.src i) (W.dst i)*bits (W.alphabet i)

end Wires
variable [Dist S]

public def Supply (L:Layout S X) (T:X → ℂ) (p:ℝ) : Prop :=
  ∃ W:Wires S,W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T

public def ShortSupply (L:Layout S X) (T:X → ℂ) (p r:ℝ) : Prop :=
  ∃ (I:Type) (_:Fintype I) (U:I → X → ℂ),
    (Fintype.card I:ℝ) ≤ (2:ℝ)^r ∧ (∀ i,Supply L (U i) p) ∧ T = ∑ i,U i

public def TP (L:Layout S X) (T:X → ℂ) (p:ℝ) : Prop :=
  ∀ ε:ℝ,0 < ε → ∀ᶠ n:ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p+ε)*n) (ε*n)

public structure Width (A:Set S) (w:ℝ) : Prop where
  nonneg:0 ≤ w
  tp {I:Type} [Finite I] (f:I → S) (hf : ∀ i,f i ∈ A)
    (X:Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w*bits X)

end OAI.Transcendence.Tensor

namespace OAI.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

public def width (S:Finset Plane) : ℝ :=
  if h:S.Nonempty then Real.sqrt (2*Real.pi) *
    (∫ g,S.sup' h (fun x => ⟪g,x⟫) ∂stdGaussian Plane)
  else 0

end OAI.Transcendence.Tensor.Flat

namespace OAI.ERH
open OAI.Transcendence.Tensor
open scoped Classical

public def logBot (x:ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x

public def expBot (x:WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x

public def scaleBot (a:ℝ) (x:WithBot ℝ) : WithBot ℝ := x.map (a * ·)

public def soft {I:Type*} [Fintype I] (w:ℝ) (c:I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i,expBot (scaleBot w⁻¹ (c i))))

public def IsBlock {S X K:Type} [Zero K] {I:Type*} (s:Finset S)
    (L:Layout S X) (T:I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y,L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j

public structure FlexPrice (S:Type) {K:Type} [Field K] (v:AbsoluteValue K ℝ) where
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

public structure LocalPrice {S K:Type} [Field K] (W:Finset S → ℝ) (v:AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s:Finset S) (hs:s.Nonempty) : 0 ≤ W s
  width_singleton (a:S) : W {a} = 0
  val_wire [DecidableEq S] (a b:S) (X:Type) [Finite X] [Nonempty X] :
    val (Layout.wire a b X) (wire X K) = ↑(W {a,b} * Real.log (Nat.card X))
  val_sum_le {X I:Type} [Finite X] [Fintype I] {s:Finset S} {L:Layout S X}
      (hs:s.Nonempty) (hL:L.supp ⊆ s) {T:I → X → K}
      {b:WithBot ℝ} (h : ∀ i,val L (T i) ≤ b) :
    val L (∑ i,T i) ≤ b + ↑(W s*Real.log (Fintype.card I))

public structure Price {S K:Type} [Field K] (W:Finset S → ℝ) (v:AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s:Finset S) (hs:s.Nonempty) : 0 ≤ W s
  width_singleton (a:S) : W {a} = 0
  direct {X I:Type} [Finite X] [Fintype I] {s:Finset S} {L:Layout S X}
      {T:I → X → K} (hs:s.Nonempty) (hL:L.supp ⊆ s) (hT:IsBlock s L T) :
    val L (∑ i,T i) = soft (W s) (fun i => val L (T i))

public def FlexPrice.real {S K X:Type} [Field K] {v:AbsoluteValue K ℝ}
    (P:FlexPrice S v) [Finite X] (L:Layout S X) (T:X → K) : ℝ :=
  (P.val L T).unbotD 0

public abbrev PlanePrice {K:Type} [Field K] (v:AbsoluteValue K ℝ) := Price Flat.width v

public def trivAV (K:Type) [Field K] : AbsoluteValue K ℝ := .trivial

public structure ColdPrice (K:Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X:Type} [Finite X] (L:Layout Plane X) (T) {a:ℝ} (ha:0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)

end OAI.ERH

namespace OAI.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {K:Type*} [Field K] [NumberField K]
public def abv (v:Place K) : AbsoluteValue K ℝ := v.abv
public def IsArch (v:Place K) : Prop := v.IsInf
public def mean (f:Place K → ℝ) : ℝ := ∑ᶠ v,v.weight*f v
variable {V W:Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

public abbrev Light (f:Place K → ℝ) : Prop := Function.HasFiniteSupport f

public def arch (v:Place K) (c:ℝ) : ℝ := if IsArch v then c else 0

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

public structure LooseProbeData (K:Type) [Field K] [NumberField K] (σ:Scale)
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
public instance inst_LooseProbeData_rowFin:type_of% @LooseProbeData.rowFin := @LooseProbeData.rowFin
public instance inst_LooseProbeData_colFin:type_of% @LooseProbeData.colFin := @LooseProbeData.colFin
public instance inst_LooseProbeData_altFin:type_of% @LooseProbeData.altFin := @LooseProbeData.altFin
public instance inst_LooseProbeData_rowDec:type_of% @LooseProbeData.rowDec := @LooseProbeData.rowDec
public instance inst_LooseProbeData_colDec:type_of% @LooseProbeData.colDec := @LooseProbeData.colDec
public instance inst_LooseProbeData_altDec:type_of% @LooseProbeData.altDec := @LooseProbeData.altDec
public instance inst_LooseProbeData_rowNe:type_of% @LooseProbeData.rowNe := @LooseProbeData.rowNe
public instance inst_LooseProbeData_colNe:type_of% @LooseProbeData.colNe := @LooseProbeData.colNe
public instance inst_LooseProbeData_altNe:type_of% @LooseProbeData.altNe := @LooseProbeData.altNe
variable {K:Type} [Field K] [NumberField K] {σ:Scale} {L L':Type}

public def LooseProbeData.Saves (d:LooseProbeData K σ L) (i:L) : Prop :=
  ∃ f:Place K → ℝ,Gauge.Light f ∧
    Gauge.mean f ≤ -σ.zeta*d.h i ∧
    ∀ v, ∃ l, ∀ r c,v.abv (d.probe i l r c:K) ≤ Real.exp (f v)

public structure LooseProbeData.Wins (d:LooseProbeData K σ) (i:Fin σ.N) : Prop where
  sep : ∀ j,j < i → σ.separation*d.h j ≤ d.h i
  saving:d.Saves i

public structure ProbeData (K:Type) [Field K] [NumberField K] (σ:Scale) extends
    LooseProbeData K σ where
  h_sep : ∀ i j,i < j → σ.separation*h i ≤ h j
  saving : ∀ i,toLooseProbeData.Saves i

lemma ProbeData.wins (d:ProbeData K σ) (i:Fin σ.N) : d.Wins i where
  sep j := d.h_sep j i
  saving := d.saving i

end OAI.ABC

namespace OAI.Transcendence.MatrixApprox
variable {m n K:Type*}

public def LowRank [Fintype n] [Field K] (r:ℝ) (A:Matrix m n K) : Prop :=
  (A.rank:ℝ) ≤ r

variable {ι:Type*} [Fintype ι] {μ ν:ι → Type*} [CommMonoid K]

public def piKronecker (A : ∀ i,Matrix (μ i) (ν i) K) : Matrix (∀ i,μ i) (∀ i,ν i) K :=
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

public def HasDecode (β:ℝ) (S:L → A → Matrix R D k) (first:A)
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

public def discrepancy [Ring K] (x y:ι → Matrix V B K) (R:Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i,v) (j,b) => R i j*(x j v b - y i v b)

public def red (p:ℕ) (R:Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))

public def RowCost [Fintype κ] (R:Matrix ι κ ℤ) (h:ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j:ℝ)| ≤ Real.exp h

public def Match [Fintype ι] (x y:ι → G) (ℓ:ℝ) : Prop :=
  ∃ e:Equiv.Perm ι,(Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ*Fintype.card ι

public def EvenFibers (f:κ → ι) : Prop :=
  ∀ a b,Nat.card {j // f j = a} = Nat.card {j // f j = b}

end OAI.ABC.Transport

namespace OAI.ABC.Cost
open OAI.Transcendence.MatrixApprox (LowRank)
variable {I X Y F:Type} {n:ℕ}

public def vcat (A:I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x

public def HasSplit [Field F] [Fintype X]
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

public structure Data (K:Type) [Field K] [NumberField K]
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
public instance inst_finD:type_of% @finD := @finD
public instance inst_decD:type_of% @decD := @decD
public instance inst_inhD:type_of% @inhD := @inhD
public instance inst_finMinus:type_of% @finMinus := @finMinus
public instance inst_decMinus:type_of% @decMinus := @decMinus
public instance inst_inhMinus:type_of% @inhMinus := @inhMinus
public instance inst_finPlus:type_of% @finPlus := @finPlus
public instance inst_decPlus:type_of% @decPlus := @decPlus
public instance inst_inhPlus:type_of% @inhPlus := @inhPlus
variable {K:Type} [Field K] [NumberField K] {σ:Scale}

public structure Residue (d:Data K σ) (p:ℕ) [Fact p.Prime] where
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
public instance inst_Residue_finV:type_of% @Residue.finV := @Residue.finV
public instance inst_Residue_finB:type_of% @Residue.finB := @Residue.finB
public instance inst_Residue_decV:type_of% @Residue.decV := @Residue.decV
public instance inst_Residue_decB:type_of% @Residue.decB := @Residue.decB
public instance inst_Residue_inhV:type_of% @Residue.inhV := @Residue.inhV
public instance inst_Residue_inhB:type_of% @Residue.inhB := @Residue.inhB
variable (d:Data K σ)

public def Decodable:Prop :=
  ∃ e:ℕ, ∃ᶠ p:ℕ in atTop, ∃ (_:Fact p.Prime) (r:d.Residue p),card r.V ≤ p^e

public def Tall (h₀:ℝ) : Prop :=
  ∀ i,h₀*(1+log (card d.Row)+log (card d.Col)+log (card d.D)) ≤ d.h i

end Data

end OAI.ABC.Cost

namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor

public structure Scene where
  g:ℝ
  t:ℝ
  gone:1 ≤ g
  th:t ∈ Set.Icc (-1) 1

namespace Scene

public def pt (x y:ℝ) : Plane := !₂[x,y]
variable (s:Scene)

public def A (_s:Scene) : Plane := pt (-1) 0

public def L:Plane := pt 0 s.t

public def M:Plane := pt 1 s.t

public def T:Plane := pt (1+s.g) 0

public def sites:Finset Plane := {s.A,s.L,s.M,s.T}

@[simp] lemma A_mem:s.A ∈ s.sites := by simp [sites]
@[simp] lemma L_mem:s.L ∈ s.sites := by simp [sites]
@[simp] lemma M_mem:s.M ∈ s.sites := by simp [sites]
@[simp] lemma T_mem:s.T ∈ s.sites := by simp [sites]
lemma sites_nonempty:s.sites.Nonempty := ⟨_,s.A_mem⟩

public def L0 (_s:Scene) : Plane := pt 0 0

public def M0 (_s:Scene) : Plane := pt 1 0

public def flat:Scene := ⟨s.g,0,s.gone,by constructor <;> norm_num⟩

public def flip:Scene := ⟨s.g, -s.t,s.gone,by
  constructor <;> linarith only [s.th.1,s.th.2]⟩

lemma mid_L :
    (1/2:ℝ) • s.L+(1/2:ℝ) • s.flip.L = s.flat.L := by
  ext i
  fin_cases i <;> simp [L,pt,flat,flip]

lemma mid_M :
    (1/2:ℝ) • s.M+(1/2:ℝ) • s.flip.M = s.flat.M := by
  ext i
  fin_cases i <;> norm_num [M,pt,flat,flip]

lemma dist_pt (x y x' y':ℝ) :
    dist (pt x y) (pt x' y') = Real.sqrt ((x' - x)^2+(y' - y)^2) := by
  rw [dist_comm,EuclideanSpace.dist_eq]
  simp [pt,Fin.sum_univ_two,Real.dist_eq]

lemma dist_AT:dist s.A s.T = 2+s.g := by
  rw [A,T,dist_pt,sub_self,pow_two (0:ℝ),zero_mul,add_zero,
      show 1+s.g - -1 = 2+s.g by ring]
  exact Real.sqrt_sq (by linarith only [s.gone])

lemma dist_LM:dist s.L s.M = 1 := by
  rw [L,M,dist_pt]
  simp

lemma dist_AL0:dist s.A s.L0 = 1 := by
  rw [A,L0,dist_pt]
  simp

lemma dist_M0T:dist s.M0 s.T = s.g := by
  rw [M0,T,dist_pt]
  simp [Real.sqrt_sq (show 0 ≤ s.g from zero_le_one.trans s.gone)]

lemma dist_AL:dist s.A s.L = Real.sqrt (1+s.t^2) := by
  rw [A,L,dist_pt]
  simp

lemma dist_MT:dist s.M s.T = Real.sqrt (s.g^2+s.t^2) := by
  rw [M,T,dist_pt]
  simp

lemma dist_AM:dist s.A s.M = Real.sqrt (4+s.t^2) := by
  rw [A,M,dist_pt]
  norm_num

lemma dist_flip_AL:dist s.flip.A s.flip.L = dist s.A s.L := by
  rw [dist_AL,dist_AL]
  simp [flip]

lemma dist_flip_MT:dist s.flip.M s.flip.T = dist s.M s.T := by
  rw [dist_MT,dist_MT]
  simp [flip]

lemma gap {a b:ℝ} (ha:0 < a) :
    Real.sqrt (a^2+b^2) - a ∈ Set.Icc 0 (b^2/(2*a)) := by
  constructor
  · rw [sub_nonneg]
    exact (Real.sqrt_sq ha.le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · refine (le_div_iff₀ (by positivity:0 < 2*a)).mpr ?_
    linarith only [sq_nonneg (Real.sqrt (a^2+b^2) - a),
      Real.sq_sqrt (show 0 ≤ a^2+b^2 by positivity)]

lemma al:dist s.A s.L - 1 ∈ Set.Icc 0 (s.t^2/2) := by
  rw [dist_AL]
  simpa using gap (b := s.t) zero_lt_one

lemma mt:dist s.M s.T - s.g ∈ Set.Icc 0 (s.t^2/(2*s.g)) := by
  rw [dist_MT]
  exact gap (zero_lt_one.trans_le s.gone)

lemma mt':(dist s.M s.T - s.g)*s.g ≤ s.t^2/2 := by
  have := s.mt.2
  rw [← div_div,le_div_iff₀ (zero_lt_one.trans_le s.gone)] at this
  exact this

lemma am:2+s.t^2/5 ≤ dist s.A s.M := by
  rw [dist_AM]
  refine Real.le_sqrt_of_sq_le ?_
  have h:s.t^2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr s.th.1) (sub_nonneg.mpr s.th.2)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s.t),sq_nonneg s.t]

public def ofScale (S:ℝ) (hS:1 ≤ S) : Scene :=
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

lemma supp_atom (s:S) (X:Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  change t = s
  exact Classical.byContradiction fun h' => h fun e => (h' e).elim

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
lemma supp_comap (e:Y ≃ X) : (L.comap e).supp = L.supp := by
  ext s
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨_,_,h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x,e.symm y,by simpa⟩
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
@[simp]
lemma map_comap (f:S → S') (e:Y ≃ X) :
    (L.comap e).map f = (L.map f).comap e := by
  refine Layout.ext fun _ _ _ => ?_; exact Iff.rfl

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

lemma local_eval (i:I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i

lemma local_comap (e:Y ≃ X) : (L.comap e).Local L e := fun _ _ _ => id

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

lemma Local.prod {f:X → Y} {g:X → Z} (hf:L.Local M f) (hg:L.Local N g) :
    L.Local (M.prod N) (fun x => (f x,g x)) :=
  fun s _ _ e => ⟨hf s e,hg s e⟩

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

lemma local_equiv_iff (e:X ≃ Y) : L.Local M e ↔ L = M.comap e := by
  constructor
  · intro h
    refine Layout.ext fun s x y => ?_
    exact (h.rel_iff e.injective s x y).symm
  · rintro rfl
    exact M.local_comap e

end

public def setoid (s:S) : Setoid X := ⟨_,L.equivalence s⟩

public abbrev Leg (s:S) := Quotient (L.setoid s)

public def coord (s:S) (x:X) : L.Leg s := Quotient.mk _ x
@[simp]
lemma coord_eq_iff (s:S) (x y:X) : L.coord s x = L.coord s y ↔ L.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound _ (L.setoid s) x y⟩

lemma coord_surjective (s:S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective

lemma at_coord (s:S) : L.At s (L.coord s) := fun x y => (L.coord_eq_iff s x y).mpr

lemma coord_out (s:S) (x:L.Leg s) : L.coord s x.out = x :=
  Quotient.out_eq _

public instance [Nonempty X] (s:S) : Nonempty (L.Leg s) :=
  ⟨L.coord s (Classical.arbitrary X)⟩

public def legEquiv [Nonempty X] : X ≃ ∀ s,L.Leg s :=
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

public def legEquivOn [Nonempty X] (B:Set S) (hB:L.supp ⊆ B) :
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

namespace OAI.ABC

public def Scale.scene (σ:Scale) : Cost.Scene :=
  .ofScale σ.S (le_trans (by norm_num:(1:ℝ) ≤ 10^10) σ.hS)

namespace Cost.Data
open NumberField OAI.Transcendence.Tensor
open Fintype (card)
open Real (log)
variable {K:Type} [Field K] [NumberField K] {σ:Scale} (d:Data K σ)

public abbrev MinusN := Fin σ.n → d.Minus

public abbrev PlusN := Fin σ.n → d.Plus

public abbrev DN := Fin σ.n → d.D

public abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col

public abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN

public abbrev X := d.Base × d.Row

public def baseLayout:Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))

public def layout:Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)

public abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)

public def stack (z:d.Blocks) : d.X → 𝓞 K :=
  fun ((a,x,(i,l,y,c),b),r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j,(d.R i j (y j) (x j) : 𝓞 K))*z i l r c
    else 0

public def old (j:ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0

public def spike (target:Fin σ.N) (z:Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0

public def U (j:ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)

public def C (target:Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))

public def P:ℝ :=
  dist σ.scene.A σ.scene.L*log (card d.MinusN) +
  dist σ.scene.L σ.scene.M*log (card d.DN) +
  dist σ.scene.M σ.scene.T*log (card d.PlusN) +
  dist σ.scene.M σ.scene.T*log (card d.Row)

lemma layout_supp:d.layout.supp ⊆ σ.scene.sites := by
  unfold layout baseLayout
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

lemma stack_apply (z:d.Blocks) (a x i l y c b r) :
    d.stack z ((a,x,(i,l,y,c),b),r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j,(d.R i j (y j) (x j) : 𝓞 K))*z i l r c
      else 0 := rfl

lemma map_stack_apply {A:Type} [CommRing A] (f:𝓞 K →+* A)
    (z:d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a,x,(i,l,y,c),b),r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j,(d.R i j (y j) (x j) : A))*f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply,stack_apply,apply_ite f,map_mul,map_prod,
    map_intCast,map_zero]

end Cost.Data

end OAI.ABC

namespace OAI.ABC.Cost
open NumberField OAI.ERH

namespace Data
variable {K:Type} [Field K] [NumberField K] {σ:Scale}

public structure InRange (d:Data K σ) (H:ColdPrice K) (z:d.X → 𝓞 K) : Prop where
  ne:algebraMap (𝓞 K) K ∘ z ≠ 0
  lower:d.P - 3*σ.n*σ.S^120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper:H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P

end Data

public def BoundSpec:Prop :=
  ∀ {K:Type} [Field K] [NumberField K] {σ:Scale}
    (d:Data K σ) (H:ColdPrice K),d.Decodable →
    (∀ j,0 < j → d.InRange H (d.U j)) ∧
    ∀ i,d.InRange H (d.C i)

end OAI.ABC.Cost

namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor
variable {S X R R':Type}

public def wave (L:Layout S X) (M:S) (m:ℕ) : Layout S (Fin m × (Fin m → X)) :=
  (Layout.atom M _).prod (L.pow m)

public def markedTensor [CommMonoid R] (m:ℕ) (U C:X → R)
    (z:Fin m × (Fin m → X)) : R :=
  ∏ j,(if j = z.1 then C else U) (z.2 j)

lemma wave_supp {L:Layout S X} {M:S} (m:ℕ) {s:Set S}
    (hL:L.supp ⊆ s) (hM:M ∈ s) : (wave L M m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hM))
    ((L.supp_pow _).trans hL))

lemma markedTensor_eq_mul_prod_erase [CommMonoid R] (m:ℕ) (U C:X → R)
    (k:Fin m) (x:Fin m → X) :
    markedTensor m U C (k,x) = C (x k) * ∏ j ∈ Finset.univ.erase k,U (x j) := by
  unfold markedTensor
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [↓reduceIte]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [if_neg (Finset.mem_erase.mp hj).1])

lemma markedTensor_map [CommMonoid R] [CommMonoid R'] {F:Type*} [FunLike F R R']
    [MonoidHomClass F R R'] (f:F) (m:ℕ) (U C:X → R) :
    f ∘ markedTensor m U C = markedTensor m (f ∘ U) (f ∘ C) := by
  funext ⟨k,x⟩
  simp only [Function.comp_apply,markedTensor_eq_mul_prod_erase,map_mul,map_prod]

lemma markedTensor_sub [CommRing R] (m:ℕ) (U C C':X → R) :
    markedTensor m U (C - C') = markedTensor m U C - markedTensor m U C' := by
  funext ⟨k,x⟩
  simp only [Pi.sub_apply,markedTensor_eq_mul_prod_erase,sub_mul]

end OAI.ABC.Cost

namespace OAI.ERH
open OAI.Transcendence Tensor Arith
open NumberField
variable {K:Type} [Field K] [NumberField K]

namespace Price

public def archEu {X:Type} (v:InfinitePlace K) (T:X → K) : ℝ :=
  Real.sqrt (∑ᶠ x,v (T x)^2)

public def arch {X:Type} (T:X → K) : ℝ :=
  ∑ v,(Place.inf v).weight*Real.log (archEu v T)

end Price
variable {A:Type} [Field A]

namespace ColdPrice

public structure Sample (H:ColdPrice A) (i:K →+* A) (t:ℝ) (v:FinPlace K) where
  av:AbsoluteValue A ℝ
  price:LocalPrice Flat.width av
  av_map (x:K) : av (i x) = v.abv x^t
  upper {X:Type} [Finite X] (L:Layout Plane X) {T:X → A} (h : ∀ x,av (T x) ≤ 1) :
    price.val L T ≤ H.val L T

public def ProductFormulaAt (H:ColdPrice A) (i:K →+* A) : Prop :=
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

public def Menu (H:ColdPrice K) : Prop :=
  ∀ {X:Type} [Finite X] {s:Finset Plane} {L:Layout Plane X} {T:X → K}
    {ζ h p:ℝ} {a:Place K → ℝ},
    s.Nonempty → L.supp ⊆ s →
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ*h → log (Nat.card X) ≤ ζ*h/8 →
    Gauge.Light a →
    Gauge.mean a ≤ -ζ*h/2 →
    (∀ (v:Place K) x,v.abv (T x) ≤ exp (Gauge.arch v (10*h))) →
    (∀ (v:Place K), ∃ Y,H.val L Y ≤ ↑p ∧ ∀ x,v.abv ((T - Y) x) ≤ exp (a v)) →
    H.val L T ≤ ↑(p+(Flat.width s+1)*300/ζ)

public def HasPrice:Prop :=
    ∃ H:ColdPrice ℚ,Menu H ∧ H.ProductFormulaAt (RingHom.id ℚ)

end OAI.ABC.HeightPrice

namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH
open Real (log)

public def markingCost (σ:Scale) : ℝ :=
  1+(Flat.width σ.scene.sites+1)*300/σ.zeta

public def intercept (σ:Scale) : ℝ :=
  σ.n*σ.B+log σ.N+log σ.S+σ.n*(σ.cmask*σ.B)

public def threshold (σ:Scale) : ℝ :=
  (16+8*(log σ.mstar+σ.mstar*(intercept σ+2*σ.n)))/σ.zeta

public def MarkedBound:Prop :=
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

public def piKVec [CommMonoid R] (v : ∀ i,μ i → R) (x : ∀ i,μ i) : R :=
  ∏ i,v i (x i)

section
variable [CommMonoid R]

lemma piKVec_apply (v : ∀ i,μ i → R) (x : ∀ i,μ i) :
    piKVec v x = ∏ i,v i (x i) := rfl

variable [DecidableEq ι]

lemma piKronecker_split (A : ∀ i,Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i

lemma piKronecker_update (A : ∀ i,Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i,update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]

end

section
variable [CommMonoidWithZero R]

lemma piKronecker_eq_zero (A : ∀ i,Matrix (μ i) (ν i) R) {i} (h:A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)

@[simp] lemma piKronecker_one [∀ i,DecidableEq (μ i)] :
    piKronecker (fun i => (1:Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply,Matrix.one_apply,Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]

end

section
variable [CommSemiring R]

public def piKroneckerMulti:MultilinearMap R (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i,μ i) (∀ i,ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _

lemma piKroneckerMulti_apply (A : ∀ i,Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl
variable [DecidableEq ι]

lemma piKVec_dotProduct [∀ i,Fintype (μ i)] (v w : ∀ i,μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i,v i ⬝ᵥ w i := by
  simp only [dotProduct,Fintype.prod_sum,Finset.prod_mul_distrib,piKVec_apply]

lemma piKronecker_mul [∀ i,Fintype (ν i)] (A : ∀ i,Matrix (μ i) (ν i) R)
    (B : ∀ i,Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i*B i) = piKronecker A*piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm
variable [∀ i,Fintype (μ i)] [∀ i,DecidableEq (μ i)]

public def piKroneckerHom:(∀ i,Matrix (μ i) (μ i) R) →*
    Matrix (∀ i,μ i) (∀ i,μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul

lemma isUnit_piKronecker {A : ∀ i,Matrix (μ i) (μ i) R} (hA : ∀ i,IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom

end

end OAI.Transcendence.MatrixApprox

namespace OAI.ABC.Cost
open OAI.Transcendence.MatrixApprox (piKronecker)
variable {I D b V A C F:Type} [Field F] {n:ℕ}

public def tail (β:ℝ) (f g:Fin n → Matrix V b F) :
    Matrix (Fin n → V) (Fin n → b) F :=
  ∑ J:Finset (Fin n) with β*n < J.card,
    piKronecker (J.piecewise (f - g) g)

public abbrev TailIdx (n:ℕ) (I D b V:Type) :=
  (Fin n → b) × (Fin n → D) × (I × (Fin n → D)) × (Fin n → V)

public def tailTensor (β:ℝ) (m:D → A) (l:D → C) (R:I → Fin n → Matrix D D F)
    (f:A → Matrix V b F) (g:I → Fin n → C → Matrix V b F) :
    TailIdx n I D b V → F :=
  fun (a,x,(i,y),v) =>
    (∏ j,R i j (y j) (x j)) *
      tail β (fun j => f (m (x j))) (fun j => g i j (l (y j))) v a

end OAI.ABC.Cost

namespace OAI.ABC.Cost
open OAI.ERH OAI.Transcendence.Tensor

public structure UpperPrice (F:Type) [Field F] where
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

public def HasMid (w:ℝ) (n:ℕ) : Prop :=
  ∀ {X I:Type} [Finite X] {L:Layout I X} {a b:I → Plane} {T:X → F} {u v:ℝ},
    R.Cheap (L.map a) T u → R.Cheap (L.map b) T v →
    ∀ {s:Finset Plane},s.Nonempty → (L.map b).supp ⊆ s →
    Flat.width s ≤ w → Nat.card X ≤ n →
    R.Cheap (L.map ((2:ℝ)⁻¹ • a+(2:ℝ)⁻¹ • b)) T
      ((u+v+Flat.width s*Real.log 2)/2)
open NumberField

public structure Recovers (w:ℝ) (n:ℕ) {K:Type} [Field K] [NumberField K]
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

public def Recovery {K:Type} [Field K] [NumberField K] (H:ColdPrice K) : Prop :=
  ∀ {X:Type} [Finite X] (L:Layout Plane X) (T:X → 𝓞 K) (w:ℝ) (D:ℕ),
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] (red:𝓞 K →+* ZMod p),
      ∃ R:UpperPrice (ZMod p),R.Recovers w (p^D) H red L T

end OAI.ABC.Cost

namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor NumberField
open Fintype (card)
open Real (log)

public def TailSpec:Prop :=
  ∀ {K:Type} [Field K] [NumberField K] {σ:Scale} (d:Data K σ)
    {p:ℕ} [Fact p.Prime] (r:d.Residue p)
    (R:UpperPrice (ZMod p)) {w:ℝ} {n:ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M*log (card d.DN) +
        dist σ.scene.A σ.scene.T*log (card (Fin σ.n → r.B)) - σ.n*σ.S^180)

end OAI.ABC.Cost

namespace OAI.ABC.Cost
variable {X H B V K:Type} [Fintype H] [Fintype V] [CommSemiring K]

public def act (f:X × H → B → V → K) (g:X × H → B → V → H → K)
    (Z:X × H → K) : (X × H) × B × B → K :=
  fun y => ∑ w, ∑ h,g y.1 y.2.2 w h*(f y.1 y.2.1 w*Z (y.1.1,h))

end OAI.ABC.Cost

namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor
variable {S X R:Type}

public abbrev FocusIdx (m:ℕ) (X:Type) :=
  (Fin m × (Fin m → X)) × Fin m × Fin m

public def focal (L:Layout S X) (M A T:S) (m:ℕ) : Layout S (FocusIdx m X) :=
  (wave L M m).prod (Layout.wire A T _)

public def focus [CommMonoidWithZero R] (m:ℕ) (U C:X → R)
    (y:FocusIdx m X) : R :=
  if y.2.1 = y.1.1 ∧ y.2.2 = y.1.1 then markedTensor m U C y.1 else 0

lemma focus_map [CommMonoidWithZero R] {R':Type} [CommMonoidWithZero R']
    {F:Type*} [FunLike F R R'] [MonoidWithZeroHomClass F R R']
    (f:F) (m:ℕ) (U C:X → R) :
    f ∘ focus m U C = focus m (f ∘ U) (f ∘ C) := by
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

public def Bonus (s cs:Finset Plane) : Prop :=
  ∀ ⦃K:Type⦄ [Field K] {v:AbsoluteValue K ℝ} (p:PlanePrice v)
    {I X:Type} [Fintype I] [Nonempty I] [Finite X]
    {L:Layout Plane X} {t:I → X → K} {b:ℝ},
    L.supp ⊆ s → IsBlock cs L t →
    (∀ i,(b:WithBot ℝ) ≤ p.val L (t i)) →
    ((b+Flat.width cs*Real.log (Fintype.card I) : ℝ) : WithBot ℝ) ≤ p.val L (∑ i,t i)

end OAI.ABC.Cost

namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH NumberField

public def HasTest {k:Type} [Field k] {X H:Type} [Finite X] [Fintype H]
    (R:UpperPrice k) (A T:Plane) (B V:Type) [Finite B] [Fintype V]
    (L:Layout Plane (X × H)) (U C:X × H → k) (err:ℝ) : Prop :=
  ∃ (f:X × H → B → V → k) (g:X × H → B → V → H → k),
    L.At A f ∧ L.At T g ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g U) err ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g C - tmul C (wire B k)) err

public def Activation:Prop :=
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

public def TestSpec:Prop :=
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
    ∃ C:Matrix J I K,C*S.map i = 1 := by
  obtain ⟨T,hT⟩ : ∃ T:Matrix J I R,T.map q = B :=
    ⟨B.map (fun a => (hq a).choose),Matrix.ext fun _ _ => (hq _).choose_spec⟩
  have hn:(T*S).det ≠ 0 := by
    intro hz
    have hd:((T*S).map q).det = 0 :=
      (q.map_det _).symm.trans (by rw [hz,map_zero])
    rw [Matrix.map_mul,hT,h,Matrix.det_one] at hd
    exact one_ne_zero hd
  have hu:IsUnit ((T*S).map i).det := by
    rw [show ((T*S).map i).det = _ from (i.map_det _).symm,isUnit_iff_ne_zero]
    exact (map_ne_zero_iff i hi).mpr hn
  refine ⟨((T*S).map i)⁻¹*T.map i, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.map_mul,Matrix.nonsing_inv_mul _ hu]

lemma leftInverse_of_kronecker [Semiring R] [Fintype U] [Fintype I]
    [DecidableEq V] [DecidableEq J] [Nonempty V]
    {P:Matrix U V R} {S:Matrix I J R} {B:Matrix (V × J) (U × I) R}
    (h:B*(P ⊗ₖ S) = 1) :
    ∃ C:Matrix J I R,C*S = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨Matrix.of (fun j i => ∑ u,B (v,j) (u,i)*P u v), ?_⟩
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  have e := congrArg (fun M => M (v,j) (v,k)) h
  simpa only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,
    Matrix.one_apply,Prod.mk.injEq,true_and, ← mul_assoc] using e

lemma leftInverse_sub [Ring R] [Fintype I] [DecidableEq J]
    {S T:Matrix I J R} (hST : ∀ i,(∀ j,S i j = 0) ∨ (∀ j,T i j = 0))
    {B:Matrix J I R} (h:B*S = 1) :
    ∃ C:Matrix J I R,C*(S - T) = 1 := by
  classical
  refine ⟨Matrix.of (fun j i => if ∀ k,T i k = 0 then B j i else 0), ?_⟩
  rw [← h]
  ext j k
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.of_apply,Matrix.sub_apply]
  split
  · next ht => rw [ht,sub_zero]
  · next ht => rw [zero_mul,((hST i).resolve_right ht),mul_zero]

end OAI.ABC.Cost

namespace OAI.ABC.Cost.Data
open NumberField OAI.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker
variable {K:Type} [Field K] [NumberField K] {σ:Scale}

namespace Residue
variable {d:Data K σ} {p:ℕ} [Fact p.Prime] (r:d.Residue p)

lemma card_B_le:card r.B ≤ card r.V := by
  obtain ⟨a⟩ := (inferInstance:Nonempty d.Minus)
  calc
    _ = (r.π*r.Fminus a).rank := by rw [r.proj_minus,Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _

lemma left_inv_first_red (i:Fin σ.N) :
    ∃ B:Matrix d.Col d.Row (ZMod p),B*(d.probe i d.first).map r.red = 1 := by
  obtain ⟨m⟩ := (inferInstance:Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D,hD⟩ := r.decode i m
  have hsmall:((∅ : Finset (Fin σ.n)).card:ℝ) ≤ σ.beta*σ.n := by
    simp only [Finset.card_empty,Nat.cast_zero]
    have:0 ≤ σ.S := le_trans (by norm_num:(0:ℝ) ≤ 10^10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus,piKronecker_one,Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h

end Residue
variable (d:Data K σ)

lemma left_inv_first (h:d.Decodable) (i:Fin σ.N) :
    ∃ B:Matrix d.Col d.Row K,
      B*(d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨p,hp,r, -⟩ := hf.exists
  obtain ⟨_,hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB

lemma left_inv_diff (h:d.Decodable) (i:Fin σ.N) (l:d.Alt) (hl:l ≠ d.first) :
    ∃ B:Matrix d.Col d.Row K,
      B*(d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨B,hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c,d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz,map_zero,implies_true])
  · obtain ⟨c,hc⟩ := not_forall.mp hz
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
      Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ b := by
  obtain ⟨e,he⟩ := hd
  let c := σ.N*(Nat.card d.D^σ.n)^2
  obtain ⟨p,⟨hp,r,hr⟩,recov,hx,hc⟩ :=
    (he.and_eventually ((hH L F w (1+e*σ.n*2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  obtain ⟨R,hR⟩ := recov r.red
  have hv:Nat.card r.V ≤ p^e := by rwa [Nat.card_eq_fintype_card]
  have hb:Nat.card r.B ≤ p^e := by
    rw [Nat.card_eq_fintype_card]
    exact r.card_B_le.trans hr
  refine ⟨p,hp,r,R,_,hR, ?_, ?_⟩
  · simpa only [Nat.card_fun,Nat.card_fin,pow_add,pow_one,pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb σ.n) 2)
  · calc
      _ = c*(Nat.card r.B^σ.n*Nat.card r.V^σ.n) := by
        simp only [TailIdx,Nat.card_prod,Nat.card_fun,Nat.card_fin,c,pow_two]
        ac_rfl
      _ ≤ p*((p^e)^σ.n*(p^e)^σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add,pow_one,pow_mul,pow_two]

end OAI.ABC.Cost.Data

namespace OAI.Transcendence
open MeasureTheory ProbabilityTheory Real Set

lemma normalized_integral_abs_gaussianReal :
    √(2*π)*(∫ x:ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have hpos:(∫ x:ℝ in Ioi 0,x*exp (-(1/2)*x^2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have hfull:(∫ x:ℝ, |x| * exp (-(1/2)*x^2)) = 2 := by
    have h := integral_comp_abs (f := fun x:ℝ ↦ x*exp (-(1/2)*x^2))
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

public abbrev μ := stdGaussian Plane

lemma integ (x:Plane) : Integrable (fun g => ⟪x,g⟫) μ :=
  IsGaussian.integrable_dual μ (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x:Plane) :
    μ.map (fun g => ⟪x,g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map,variance_dual_stdGaussian,integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian Plane)
      (InnerProductSpace.toDual ℝ _ x))

lemma abs_projection (x:Plane) :
    √(2*Real.pi)*(∫ g, |⟪x,g⟫| ∂μ) = 2 * ‖x‖ := by
  have h:μ.map (fun g => ⟪x,g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x,g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop),h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul,abs_norm,integral_const_mul]
  rw [mul_left_comm,normalized_integral_abs_gaussianReal,mul_comm]

lemma projection_ae {x:Plane} (hx:x ≠ 0) : ∀ᵐ g ∂μ, ⟪x,g⟫ ≠ 0 := by
  have h:(‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x,g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal,ae_iff]
  simp
variable {s:Finset Plane}

public def support (s:Finset Plane) (g:Plane) :=
  if h:s.Nonempty then s.sup' h (fun x => ⟪x,g⟫) else 0

lemma width_eq (s:Finset Plane) :
    width s = √(2*Real.pi) * ∫ g,support s g ∂μ := by
  by_cases h:s.Nonempty
  · simp only [width,support,dif_pos h]
    exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun g =>
      congrArg _ (funext (fun x => real_inner_comm ..))))
  · simp [width,support,h]

lemma support_one (x g:Plane) : support {x} g = ⟪x,g⟫ := by simp [support]

lemma ins (hs:s.Nonempty) (x g:Plane) :
    support (insert x s) g = max ⟪x,g⟫ (support s g) := by
  rw [support,dif_pos (Finset.insert_nonempty ..),Finset.sup'_insert hs,
    support,dif_pos hs]

lemma le_support {x:Plane} (hx:x ∈ s) (g:Plane) : ⟪x,g⟫ ≤ support s g := by
  rw [support,dif_pos ⟨x,hx⟩]
  exact Finset.le_sup' (fun x => ⟪x,g⟫) hx

lemma integrable (s:Finset Plane) : Integrable (support s) μ := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert,funext (ins hs x)]
    exact (integ x).sup ih

lemma range_three (a b c:ℝ) :
    max a (max b c)+max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|)/2 := by
  grind [abs_eq_max_neg]

lemma width_triangle (a b c:Plane) :
    width {a,b,c} = perim3 a b c := by
  let s:Finset Plane := {a,b,c}
  have eq (g:Plane) : support s g+support s (-g) =
      (|⟪a-b,g⟫| + |⟪b-c,g⟫| + |⟪c-a,g⟫|)/2 := by
    simp [s,ins (Finset.insert_nonempty ..),ins (Finset.singleton_nonempty _),
      support_one,inner_sub_left,range_three]
  have hμ:MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop,stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn:Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm:(∫ g,support s (-g) ∂μ) = ∫ g,support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]),hμ.map_eq]
  have heq := integral_congr_ae (μ := μ) (.of_forall eq)
  have hab:Integrable (fun g => |⟪a-b,g⟫| + |⟪b-c,g⟫|) μ :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn,hm,integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq
  have hlin := congrArg (√(2*Real.pi) * ·) heq
  change width s = _
  rw [width_eq,perim3,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  linarith only [hlin,abs_projection (a-b),abs_projection (b-c),abs_projection (c-a)]

lemma width_pair (a b:Plane) : width {a,b} = dist a b := by
  simpa [perim3,dist_comm b a] using width_triangle a b b

lemma far (hs:s.Nonempty) {ε:ℝ} (he:0 < ε) :
    ∃ z:Plane,(∀ x ∈ s, ‖x‖ < ‖z‖) ∧
      width (insert (-z) (insert z s)) ≤ dist (-z) z+ε := by
  obtain ⟨u,hu⟩ := exists_ne (0:Plane)
  let z (r:ℝ) := r • u
  let D (r:ℝ) (g:Plane) :=
    support (insert (-(z r)) (insert (z r) s)) g - support {-(z r),z r} g
  have hd (r:ℝ) (g:Plane) :
      D r g = max 0 (support s g - |r * ⟪u,g⟫|) := by
    unfold D
    rw [ins (Finset.insert_nonempty ..),ins hs,ins (Finset.singleton_nonempty _),
      support_one,inner_neg_left,real_inner_smul_left]
    grind [abs_eq_max_neg]
  have lim:Tendsto (fun r => ∫ g,D r g ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _g:Plane,(0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_filter_of_dominated_convergence (fun g => |support s g|) ?_ ?_
      (integrable s).abs ?_
    · exact .of_forall (fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable)
    · refine .of_forall fun r => .of_forall fun g => ?_
      rw [hd,Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self _))
    · filter_upwards [projection_ae hu] with g hg
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (support s g / |⟪u,g⟫|)] with r hr
      rw [hd,abs_mul,max_eq_left]
      exact sub_nonpos.mpr ((div_le_iff₀ (abs_pos.mpr hg)).mp (hr.trans (le_abs_self _)))
  have ev := lim.const_mul (√(2*Real.pi))
  rw [mul_zero] at ev
  obtain ⟨r,hsmall,hr⟩ := ((ev.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (s.sup' hs norm / ‖u‖))).exists
  refine ⟨z r,fun x hx => (Finset.le_sup' norm hx).trans_lt ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hu)).mp (hr.trans_le (le_abs_self _))
  rw [← width_pair,width_eq,width_eq, ← sub_le_iff_le_add', ← mul_sub,
    ← integral_sub (integrable _) (integrable _)]
  exact hsmall

public structure Frame (s:Finset Plane) where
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

public def orth (z:Plane) : Plane := !₂[-(z 1),z 0]

lemma projection (v g z:Plane) :
    ⟪v,g⟫ * ‖z‖^2 = ⟪z,g⟫ * ⟪v,z⟫ + ⟪orth z,g⟫ * ⟪v,orth z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply,orth,Fin.sum_univ_two,Real.inner_apply]
  simp
  ring

lemma frame {z:Plane} (hs:s.Nonempty) (hz:z ∉ s)
    (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) : ∃ k:Frame s,k.start < 0 ∧ k.x 0 = z := by
  let h (v:Plane) := ⟪v-z,z⟫
  let j (v:Plane) := ⟪v-z,orth z⟫
  have hn (v) (hv:v ∈ s) : h v < 0 := by
    have hne:v-z ≠ 0 := fun g => hz (sub_eq_zero.mp g ▸ hv)
    have hpos:0 < ‖v-z‖^2 := by positivity
    unfold h
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real] at hpos
    linarith only [hpos,pow_le_pow_left₀ (norm_nonneg v) (hm _ hv) 2]
  obtain ⟨u,hu,hslope⟩ := Finset.exists_min_image s (fun v => j v / -h v) hs
  let m := j u / -h u
  let y (v) := j v - m*(-h v)
  have hu0:y u = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ (neg_ne_zero.mpr (hn u hu).ne)).symm
  obtain ⟨a,ha,ha'⟩ := Finset.exists_max_image (s.filter (fun v => y v = 0)) h
    ⟨u,Finset.mem_filter.mpr ⟨hu,hu0⟩⟩
  obtain ⟨has,hya⟩ := Finset.mem_filter.mp ha
  have nz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro e; simpa [h,e] using hn a has)
  let x (t:ℝ) := (t/h a) • (a-z)+z
  have hx (t) : h (x t) = t := by
    unfold h x
    rw [add_sub_cancel_right,real_inner_smul_left]
    exact div_mul_cancel₀ _ (hn a has).ne
  have x0:x 0 = z := by simp [x]
  refine ⟨⟨h,y, ?_,x,hx, ?_,h a, ?_, ?_, ?_⟩,hn a has,x0⟩
  · intro g
    refine ⟨(⟪z,g⟫ - m * ⟪orth z,g⟫) / ‖z‖^2, ⟪orth z,g⟫ / ‖z‖^2, ⟪z,g⟫,fun v => ?_⟩
    unfold y j h
    have e := projection (v-z) g z
    rw [inner_sub_left] at e
    field_simp
    linarith only [e]
  · intro t
    have eq:y (x t) = t/h a*y a := by
      unfold y j h x
      rw [add_sub_cancel_right,real_inner_smul_left,real_inner_smul_left]
      ring
    rw [eq,hya,mul_zero]
  · simpa [x,(hn a has).ne]
  · exact fun v hv => sub_nonneg.mpr ((le_div_iff₀ (neg_pos.mpr (hn _ hv))).mp (hslope _ hv))
  · exact fun v hv e => ha' v (Finset.mem_filter.mpr ⟨hv,e⟩)

namespace Frame
variable (k:Frame s)

public def slope (b:Plane) (t:ℝ) := (k.h b - t)/k.y b

public def win (b:Plane) : Set ℝ :=
  {t | ∀ c ∈ s,0 < k.y c → 0 < k.y b ∧ k.slope c t ≤ k.slope b t}

lemma closed_win (b:Plane) : IsClosed (k.win b) := by
  unfold win
  simp only [Set.ofPred_forall]
  refine isClosed_iInter (fun c => isClosed_iInter (fun _ => isClosed_iInter (fun _ => ?_)))
  by_cases h:0 < k.y b
  · simp only [h,true_and]
    unfold slope
    exact isClosed_le (by fun_prop) (by fun_prop)
  · simp [h]

lemma cover (t:ℝ) : ∃ b ∈ s,t ∈ k.win b := by
  by_cases h:(s.filter (fun b => 0 < k.y b)).Nonempty
  · obtain ⟨b,hb,hw⟩ := Finset.exists_max_image _ (fun b => k.slope b t) h
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hb
    exact ⟨b,hs,fun c hc hg => ⟨hp,hw _ (Finset.mem_filter.mpr ⟨hc,hg⟩)⟩⟩
  · exact ⟨_,k.contact,fun c hc hg => (h ⟨c,Finset.mem_filter.mpr ⟨hc,hg⟩⟩).elim⟩

lemma max_diff {a b c m:ℝ} (hm:b ≤ m) (hc:a ≤ max c m)
    (h:a < c → b < c → m ≤ max a b) :
    max c m - max a m = max a (max b c) - max a b := by grind

lemma increment {t u:ℝ} (ht:k.start ≤ t) (hu:t < u)
    {b:Plane} (hb:b ∈ s) (htb:t ∈ k.win b) (hub:u ∈ k.win b) (g:Plane) :
    support (insert (k.x u) s) g - support (insert (k.x t) s) g =
      support {k.x t,b,k.x u} g - support {k.x t,b} g := by
  have hs:s.Nonempty := ⟨_,hb⟩
  obtain ⟨r,q,p,hg⟩ := k.repr g
  have he (z) : ⟪k.x z,g⟫ = r*z+p := by rw [hg,k.hx,k.yx,mul_zero,add_zero]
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
  have hr:0 ≤ r := by
    rw [he,he] at htu
    by_contra! hr
    linarith only [htu,mul_le_mul_of_nonpos_left hu.le hr.le]
  rw [support,dif_pos hs]
  refine Finset.sup'_le _ _ (fun c hc => ?_)
  rcases (k.above c hc).eq_or_lt with hz|hp
  · refine le_max_of_le_left ?_
    rw [he,hg, ← hz]
    linarith only [mul_le_mul_of_nonneg_left ((k.nearest _ hc hz.symm).trans ht) hr]
  have hb' := (htb _ hc hp).1
  have proj {z:ℝ} (hz:z ∈ k.win b) :
      (⟪c,g⟫ - ⟪k.x z,g⟫)*k.y b ≤ (⟪b,g⟫ - ⟪k.x z,g⟫)*k.y c := by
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

public structure Step (s t:Finset Plane) (a b c:Plane) : Prop where
  left:a ∈ s
  right:b ∈ s
  fresh:c ∉ s
  ne:t.Nonempty
  sub:t ⊆ insert c s
  exact_gain:width t - width s = perim3 a b c - dist a b
public inductive Chain:Finset Plane → Finset Plane → ℕ → Prop where
  | refl (s n) : Chain s s n
  | cons {s t u a b c n} : Step s t a b c → Chain t u n → Chain s u (n+1)

namespace Frame
variable (k:Frame s)

public def stage (t:ℝ) := insert (k.x t) s

lemma step {t u:ℝ} (ht:k.start ≤ t) (hu:t < u)
    {b:Plane} (hb:b ∈ s) (htb:t ∈ k.win b) (hub:u ∈ k.win b) :
    Step (k.stage t) (k.stage u) (k.x t) b (k.x u) where
  left := Finset.mem_insert_self ..
  right := Finset.mem_insert_of_mem hb
  fresh := by
    intro h
    rcases Finset.mem_insert.mp h with he|hm
    · exact hu.ne' (by simpa only [k.hx] using congrArg k.h he)
    · have hn := k.nearest _ hm (k.yx _)
      rw [k.hx] at hn
      exact hu.not_ge (hn.trans ht)
  ne := Finset.insert_nonempty ..
  sub := Finset.insert_subset_insert _ (Finset.subset_insert ..)
  exact_gain := by
    rw [← width_triangle, ← width_pair]
    simp only [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (k.increment ht hu hb htb hub)))

lemma chain {t r:ℝ} (ht:k.start ≤ t) (hr:t ≤ r)
    {F:Finset Plane} (hf:F ⊆ s)
    (hc : ∀ z ∈ Set.Ioc t r, ∃ b ∈ F,z ∈ k.win b) :
    Chain (k.stage t) (k.stage r) F.card := by
  induction F using Finset.strongInductionOn generalizing t with
  | _ F ih =>
    rcases hr.eq_or_lt with rfl|hlt
    · exact .refl ..
    have hfreq : ∃ᶠ z in 𝓝[>] t, ∃ b:F,z ∈ k.win b :=
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt)).frequently.mono fun z hz => by
        obtain ⟨b,hb,hz⟩ := hc z hz
        exact ⟨⟨b,hb⟩,hz⟩
    obtain ⟨⟨b,hb⟩,hfreq'⟩ := frequently_exists.mp hfreq
    have htb:t ∈ k.win b :=
      (k.closed_win b).mem_of_frequently_of_tendsto (f := id) hfreq'
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    obtain ⟨u,⟨hu,hub⟩,hmax⟩ := (isCompact_Icc.inter_right (k.closed_win b)).exists_isGreatest
      ⟨t,⟨le_rfl,hr⟩,htb⟩
    obtain ⟨z,hz,hzr⟩ := (hfreq'.and_eventually
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hlt))).exists
    have htu := hzr.1.trans_le (hmax ⟨⟨hzr.1.le,hzr.2⟩,hz⟩)
    rw [← Finset.card_erase_add_one hb]
    refine .cons (k.step ht htu (hf hb) htb hub)
      (ih _ (Finset.erase_ssubset hb) (ht.trans hu.1) hu.2
        ((Finset.erase_subset ..).trans hf) ?_)
    rintro y ⟨hy,hy'⟩
    obtain ⟨c,hc,hcy⟩ := hc y ⟨htu.trans hy,hy'⟩
    refine ⟨c,Finset.mem_erase.mpr ⟨?_,hc⟩,hcy⟩
    rintro rfl
    exact hy.not_ge (hmax ⟨⟨(htu.trans hy).le,hy'⟩,hcy⟩)

end Frame

lemma chain {z:Plane} (hs:s.Nonempty) (hm : ∀ v ∈ s, ‖v‖ ≤ ‖z‖) :
    Chain s (insert z s) s.card := by
  by_cases hz:z ∈ s
  · rw [Finset.insert_eq_of_mem hz]
    exact .refl ..
  obtain ⟨k,hk,e⟩ := frame hs hz hm
  simpa only [Frame.stage,Finset.insert_eq_of_mem k.contact,e] using
    k.chain le_rfl hk.le (F := s) (by rfl) (fun u _ => k.cover u)

end Cap

end OAI.Transcendence.Tensor.Flat

namespace OAI.ABC.Cost.Scene
open OAI.Transcendence.Tensor MeasureTheory Flat Cap
open scoped RealInnerProductSpace
variable (s:Scene)

private lemma support_identity (v:Plane) :
    Cap.support s.sites v+Cap.support {s.A,s.M} v =
    Cap.support {s.A,s.M,s.T} v+Cap.support {s.A,s.M,s.L} v := by
  rw [show s.sites = {s.L,s.T,s.A,s.M} by ext; simp [sites]; tauto]
  rw [show ({s.A,s.M,s.T} : Finset Plane) = {s.T,s.A,s.M} by ext; simp; tauto]
  rw [show ({s.A,s.M,s.L} : Finset Plane) = {s.L,s.A,s.M} by ext; simp; tauto]
  rw [ins (Finset.insert_nonempty ..),ins (Finset.insert_nonempty ..),
      ins (Finset.insert_nonempty ..)]
  rcases le_total 0 (v 0) with hv|hv
  · have hl : ⟪s.L,v⟫ ≤ Cap.support {s.A,s.M} v := by
      refine le_trans ?_ (le_support (show s.M ∈ ({s.A,s.M} : Finset Plane) by simp) v)
      simp [L,M,pt,PiLp.inner_apply,Fin.sum_univ_two,hv]
    rw [max_eq_right (hl.trans (le_max_right ..)),max_eq_right hl]
  · have ht : ⟪s.T,v⟫ ≤ Cap.support {s.A,s.M} v := by
      refine le_trans ?_ (le_support (show s.A ∈ ({s.A,s.M} : Finset Plane) by simp) v)
      simp [T,A,pt,PiLp.inner_apply,Fin.sum_univ_two]
      linarith only [hv,mul_nonpos_of_nonpos_of_nonneg hv (zero_le_one.trans s.gone)]
    rw [max_eq_right ht,add_comm]

private lemma width_identity :
    width s.sites+dist s.A s.M =
    width {s.A,s.M,s.T} + width {s.A,s.M,s.L} := by
  rw [← width_pair,width_eq,width_eq,width_eq,width_eq, ← mul_add, ← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
  exact congrArg _ (integral_congr_ae (.of_forall (support_identity s)))

lemma width_increment :
    width s.sites = width {s.A,s.M,s.T} +
      (dist s.A s.L+dist s.M s.L - dist s.A s.M)/2 := by
  linarith only [s.width_identity,dist_comm s.L s.A,
    show width {s.A,s.M,s.L} = (dist s.A s.M+dist s.M s.L+dist s.L s.A)/2
      from width_triangle ..]

lemma width_eq_perimeter :
    width s.sites = (dist s.A s.L+1+dist s.M s.T+dist s.A s.T)/2 := by
  rw [width_increment,width_triangle,perim3,dist_comm s.M s.L,
      dist_comm s.T s.A,dist_LM]
  ring

lemma width_upper:width s.sites ≤ dist s.A s.T+s.t^2 := by
  rw [width_eq_perimeter,dist_AT]
  linarith only [s.al.2,s.mt',sq_nonneg s.t,
    mul_le_mul_of_nonneg_left s.gone s.mt.1]

lemma width_lower :
    dist s.A s.T+s.t^2/10 ≤ width {s.A,s.M,s.T} := by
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

lemma pure_tpi {A:I → Type} [Fintype I] {D : ∀ i,Layout S (A i)}
    {T : ∀ i,A i → K} (h : ∀ i,(D i).Pure (T i)) : (pi D).Pure (tpi T) :=
  pure_prod (fun i _ => (h i).pull (local_eval D i))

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

lemma res_contract [Finite X] [Fintype Y] (L:Layout S X) (M:Layout S Y)
    (T:X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y,T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1:K))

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

lemma res_tpi [Fintype I] {X Y:I → Type} [∀ i,Finite (X i)]
    {L : ∀ i,Layout S (X i)} {M : ∀ i,Layout S (Y i)}
    {T : ∀ i,X i → K} {U : ∀ i,Y i → K}
    (h : ∀ i,(L i).Res (T i) (M i) (U i)) :
    (pi L).Res (tpi T) (pi M) (tpi U) := by
  classical
  let (i:I) := Fintype.ofFinite (X i)
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i:I) (p:(∀ j,X j) × (∀ j,Y j)) := (p.1 i,p.2 i)
  have ha (i:I) : ((pi L).prod (pi M)).Local ((L i).prod (M i)) (a i) :=
    fun _ _ _ h => ⟨h.1 i,h.2 i⟩
  refine ⟨fun p => ∏ i,f i (a i p),pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro y
  simp only [tpi_apply,fun i => (hf i).2,Fintype.prod_sum,Finset.prod_mul_distrib,a]

lemma Res.tpow [Finite X] (h:L.Res T M U) (n:ℕ) :
    (L.pow n).Res (tpow T n) (M.pow n) (tpow U n) :=
  res_tpi (fun _ => h)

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

namespace OAI.ERH
open OAI.Transcendence.Tensor
open scoped Classical
variable {S K X Y Z:Type} [Field K] {v:AbsoluteValue K ℝ}

lemma trivAV_apply (x:K) : trivAV K x = if x = 0 then 0 else 1 := rfl

lemma trivAV_eq_one {x:K} (hx:x ≠ 0) : trivAV K x = 1 := if_neg hx

lemma trivAV_le_one (x:K) : trivAV K x ≤ 1 := by
  simp only [trivAV_apply]; split <;> simp

lemma trivAV_ultra (K:Type) [Field K] : IsNonarchimedean (trivAV K) := by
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
lemma real_zero (L:Layout S X) : P.real L 0 = 0 := by simp [real]

lemma val_eq_real (L:Layout S X) {T:X → K} (hT:T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h:P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e:P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_real (L:Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]

lemma val_le_of_pull_mul {L:Layout S X} {M:Layout S Y} {T:X → K} {U:Y → K}
    {f:Y → X} {g:Y → K}
    (hf:M.Local L f) (hg:M.Pure g) (hi : ∀ y,v (g y) ≤ 1)
    (h : ∀ y,U y = T (f y)*g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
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
  P.val_le_of_pull hf fun _ => rfl

lemma val_equiv {L:Layout S X} {M:Layout S Y} {T:X → K} {U:Y → K} (e:X ≃ Y)
    (he:L.Local M e) (h : ∀ x,T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he h)
    (P.val_le_of_pull he.symm fun y => by rw [h,e.apply_symm_apply])

lemma val_comap (L:Layout S X) (T) (e:Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)

lemma real_comap (L:Layout S X) (T) (e:Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real,val_comap]; rfl

end

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L:Layout S X} {M:Layout S Y} {T:X → K} {U:Y → K} {f:X → Y}
    (hf:L.Local M f) (h : ∀ y,U y = ∑ x,if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])

lemma val_contract_le [Finite X] [Fintype Y]
    (L:Layout S X) (M:Layout S Y) (T:X × Y → K) :
    P.val L (fun x => ∑ y,T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type,Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp

lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L:Layout S X} {M:Layout S Y} (N:Layout S Z) {T:X → K} {U:Y → K}
    (f:Y × Z → X) (g:Y × Z → K)
    (hf:(M.prod N).Local L f) (hg:(M.prod N).Pure g) (hi : ∀ i,v (g i) ≤ 1)
    (h : ∀ y,U y = ∑ z,T (f (y,z))*g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i)*g i)).trans
    (P.val_le_of_pull_mul hf hg hi fun _ => rfl)

section
variable [Finite X]

lemma val_one (L:Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T:X → K := fun _ => 1
  change P.val L T = 0
  have hT:T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h:P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul,P.val_eq_real L hT, ← WithBot.coe_add,WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT,add_eq_left.mp h]
  rfl

lemma val_const (L:Layout S X) (c:K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _:X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
    P.val_smul,P.val_one,add_zero]

lemma entry_le_val (L:Layout S X) (T:X → K) (x:X) :
    logBot (v (T x)) ≤ P.val L T := by
  have:Nonempty X := ⟨x⟩
  rw [← P.val_const L]
  exact P.val_pull_le T (L.local_const L x)

lemma val_pure {L:Layout S X} {T:X → K} (hT:L.Pure T)
    (x:X) (hx : ∀ y,v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (P.entry_le_val ..)
  have:Nonempty X := ⟨x⟩
  by_cases hz:T x = 0
  · have he:T = 0 := funext fun y =>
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
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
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
    P.val (Layout.pi L) (tpi T) = ∑ i,P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i,fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L:Layout S X) (T) (n:ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow,tpow,val_tpi]

end FlexPrice

lemma tmul_ne_zero {T:X → K} {U:Y → K} (hT:T ≠ 0) (hU:U ≠ 0) :
    tmul T U ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hU
  exact Function.ne_iff.mpr ⟨(x,y),mul_ne_zero hx hy⟩

namespace FlexPrice
variable (P:FlexPrice S v)

lemma real_tmul [Finite X] [Finite Y] (L:Layout S X) (M:Layout S Y)
    {T U} (hT:T ≠ 0) (hU:U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T+P.real M U := by
  have h := P.val_tmul L M T U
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
      k*f (i.val+1) ≤ k*f i.val+1 := by
  have hnx:(1:ℝ) < N := lt_of_lt_of_le
    ((lt_add_of_pos_left _ (by linarith:0 < 1000*x)).trans_le (Real.add_one_le_exp _))
    hN
  have hn:1 < N := by exact_mod_cast hnx
  have hxp:1 ≤ exp (100*x) := Real.one_le_exp (by linarith)
  have h:(∑ i ∈ Ico 1 N,2*exp (100*x)*(f (i+1) - f i)) ≤
      ∑ _i ∈ Ico 1 N,(1:ℝ) := by
    rw [← mul_sum,sum_Ico_sub _ hn.le,sum_const,Nat.card_Ico,nsmul_eq_mul,
      mul_one,Nat.cast_sub hn.le,Nat.cast_one]
    calc
      _ ≤ 2*exp (100*x)*(100*x) := by gcongr
      _ = (200*x+1)*exp (100*x) - exp (100*x) := by ring
      _ ≤ exp (900*x)*exp (100*x) - 1 := by
        gcongr
        exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_add,show 900*x+100*x = 1000*x by ring]
        gcongr
  obtain ⟨i,hi,hstep⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hn) h
  obtain ⟨hip,hin⟩ := mem_Ico.mp hi
  refine ⟨⟨i,hin⟩,hip,fun k hk hku => ?_⟩
  rw [← sub_le_iff_le_add', ← mul_sub]
  rcases le_total 0 (f (i+1) - f i) with hpos|hneg
  · exact (mul_le_mul_of_nonneg_right hku hpos).trans hstep
  · exact (mul_nonpos_of_nonneg_of_nonpos hk hneg).trans zero_le_one
variable {K X:Type} [Field K]

lemma markedTensor_abv {v:AbsoluteValue K ℝ} (m:ℕ) {U C:X → K} {e c:ℝ}
    (he:0 ≤ e) (hU : ∀ x,v (U x) ≤ exp e)
    (hC : ∀ x,v (C x) ≤ exp c) (z:Fin m × (Fin m → X)) :
    v (markedTensor m U C z) ≤ exp (c+m*e) := by
  rcases z with ⟨k,x⟩
  rw [markedTensor_eq_mul_prod_erase,map_mul,map_prod,Real.exp_add]
  refine mul_le_mul (hC _) ?_ (prod_nonneg fun _ _ => v.nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ∏ _j ∈ univ.erase k,exp e :=
      prod_le_prod (fun _ _ => v.nonneg _) (fun _ _ => hU _)
    _ = exp ((univ.erase k).card*e) := by rw [prod_const,Real.exp_nat_mul]
    _ ≤ _ := by
      gcongr
      exact (card_erase_le ..).trans_eq (by simp)

lemma markedTensor_price_le [Finite X]
    (H:ColdPrice K) (m:ℕ) (L:Layout Plane X) (M:Plane)
    (T U C:X → K) (f:Bool × X → X)
    (hf:((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x,U x = T (f (false,x)))
    (hC : ∀ x,C x = T (f (true,x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ ↑((m:ℝ)*H.real L T) := by
  calc
    _ ≤ H.val (L.pow m) (tpow T m) := by
      refine H.val_le_of_pull (f := fun (k,x) j => f (decide (j = k),x j)) ?_ ?_
      · rintro a ⟨k,x⟩ ⟨k',x'⟩ ⟨hk,hx⟩ j
        exact hf a ⟨fun e => congrArg (fun i => decide (j = i)) (hk e),hx j⟩
      · rintro ⟨k,x⟩
        exact prod_congr rfl (fun j _ => by
          by_cases hj:j = k <;> simp [hj,hU,hC])
    _ = m • H.val L T := H.val_tpow L T m
    _ ≤ _ := by
      rw [← nsmul_eq_mul,WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (H.val_le_real L T) m

end OAI.ABC.Cost

namespace OAI.ABC.Scale
variable (σ:Scale)

lemma S_pos:0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS

lemma S_gt_one:1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS

lemma n_pos:0 < σ.n := σ.hn

lemma rho_pos:0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)

lemma zeta_pos:0 < σ.zeta := one_div_pos.mpr σ.S_pos

lemma zeta_lt_one:σ.zeta < 1 := (div_lt_one σ.S_pos).mpr σ.S_gt_one

lemma zeta_le_one:σ.zeta ≤ 1 := σ.zeta_lt_one.le

lemma B_pos:0 < σ.B := pow_pos σ.S_pos _

lemma mstar_pos:0 < σ.mstar := Nat.ceil_pos.mpr (Real.exp_pos _)

lemma N_pos:0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)

public instance:NeZero σ.n := ⟨σ.n_pos.ne'⟩

public instance:NeZero σ.mstar := ⟨σ.mstar_pos.ne'⟩

public instance:NeZero σ.N := ⟨σ.N_pos.ne'⟩

lemma gamma_pos:0 < σ.gamma := σ.rho_pos

lemma a_pos:0 < σ.a := one_div_pos.mpr (pow_pos σ.S_pos _)

lemma lam_pos:0 < σ.lam := one_div_pos.mpr (pow_pos σ.S_pos _)

lemma kappa_pos:0 < σ.kappa := pow_pos σ.S_pos _

lemma cmask_pos:0 < σ.cmask := pow_pos σ.S_pos _

lemma mstar_gt_one:1 < σ.mstar := by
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
    log ⌈exp x⌉₊ ≤ 1+x := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.exp_pos x))),
    Real.exp_add]
  refine (ceil_exp_le hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le)
  exact le_trans (by norm_num) (Real.add_one_le_exp 1)

section
variable (σ:Scale)

lemma one_le_S:1 ≤ σ.S := σ.S_gt_one.le

lemma one_le_B:1 ≤ σ.B := one_le_pow₀ σ.one_le_S

lemma one_le_nB:1 ≤ σ.n*σ.B :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) σ.one_le_B

lemma mstar_le:σ.mstar ≤ 2*exp (100*σ.n*σ.B) :=
  ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)

lemma le_log_mstar:100*σ.n*σ.B ≤ log σ.mstar :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.le_ceil _)

lemma log_mstar_le:log σ.mstar ≤ 101*σ.n*σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

lemma log_N_le:log σ.N ≤ 1001*σ.n*σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

end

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

namespace OAI.ABC.Cost.Final
open OAI.Transcendence.Tensor Real
variable (σ:Scale)

private lemma one:1 ≤ ((σ.n:ℝ)*σ.S^120) :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) (one_le_pow₀ σ.one_le_S)

private lemma span:(dist σ.scene.A σ.scene.T)+2 ≤ σ.S^21 := by
  rw [Scene.dist_AT]
  calc
    _ ≤ 5*σ.scene.g := by linarith only [σ.scene.gone]
    _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)

lemma width:(Flat.width σ.scene.sites)+1 ≤ σ.S^21 := by
  have:σ.scene.t^2 ≤ 1 := by
    nlinarith only [σ.scene.th.1,σ.scene.th.2]
  linear_combination σ.scene.width_upper+this+span σ

private lemma fee:markingCost σ ≤ 2*((σ.n:ℝ)*σ.S^120) := by
  have := σ.one_le_S
  rw [markingCost,Scale.zeta,one_div,div_inv_eq_mul,two_mul]
  refine add_le_add (one σ) ?_
  calc
    _ ≤ σ.S^21*300*σ.S := by gcongr; exact width σ
    _ = 300*σ.S^22 := by ring
    _ ≤ σ.S^120 := σ.mul_power_le (by norm_num) (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)

private lemma bit:(Flat.width σ.scene.sites)*log 2 ≤ ((σ.n:ℝ)*σ.S^120) := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S^21*1 := mul_le_mul
      (by linarith only [width σ])
      (by linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
      (log_nonneg (by norm_num)) (by positivity)
    _ ≤ σ.S^120 := by rw [mul_one]; gcongr; decide
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)

private lemma premium:(dist σ.scene.A σ.scene.T)*(σ.n*σ.S^5) ≤ ((σ.n:ℝ)*σ.S^120) := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S^21*(σ.n*σ.S^5) := by gcongr; linarith only [span σ]
    _ = σ.n*σ.S^26 := by ring
    _ ≤ ((σ.n:ℝ)*σ.S^120) := by gcongr; decide

private lemma rate:σ.scene.t^2*σ.B = σ.S^120 := by
  have := σ.S_pos
  change (1/σ.S^40)^2*σ.S^200 = _
  field_simp

private lemma gain :
    (dist σ.scene.A σ.scene.T)*log σ.mstar+10*((σ.n:ℝ)*σ.S^120) ≤ Flat.width {σ.scene.A,σ.scene.M,σ.scene.T} * log σ.mstar := by
  have:0 ≤ log σ.mstar := log_natCast_nonneg _
  linear_combination
    log σ.mstar*σ.scene.width_lower +
    (σ.scene.t^2/10)*σ.le_log_mstar -
    10*(σ.n:ℝ)*rate σ

private lemma full:(Flat.width σ.scene.sites)*log σ.mstar ≤ (dist σ.scene.A σ.scene.T)*log σ.mstar+σ.n*σ.S^180 := by
  have:0 ≤ log σ.mstar := log_natCast_nonneg _
  have small:101*σ.S^120 ≤ σ.S^180 := σ.mul_power_le (by norm_num) (by decide)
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
        Flat.width {σ.scene.A,σ.scene.M,σ.scene.T} * log σ.mstar+(dist σ.scene.A σ.scene.T)*b := by
  have upper :
      max
        (u+(dist σ.scene.A σ.scene.T)*log σ.mstar+(dist σ.scene.A σ.scene.T)*v)
        (P+(dist σ.scene.A σ.scene.T)*b - σ.n*σ.S^180+(Flat.width σ.scene.sites)*(log σ.mstar+log 2)) ≤
      P+(dist σ.scene.A σ.scene.T)*b+(dist σ.scene.A σ.scene.T)*log σ.mstar+((σ.n:ℝ)*σ.S^120) :=
    max_le
      (by linear_combination hu+(dist σ.scene.A σ.scene.T)*hv+premium σ)
      (by linear_combination full σ+bit σ)
  have gap:0 < ((σ.n:ℝ)*σ.S^120) := zero_lt_one.trans_le (one σ)
  linear_combination fee σ+upper+2*bit σ+one σ+gap+gain σ

end OAI.ABC.Cost.Final

namespace OAI.ABC.Cost

lemma small_step {σ:Scale} (f:ℕ → ℝ)
    (bd:f σ.N - f 1 ≤ 3*σ.n*σ.S^120) :
    ∃ i:Fin σ.N,1 ≤ i.val ∧ f (i.val+1) ≤ f i.val+1/(2*σ.mstar) := by
  have hs := σ.one_le_S
  have hm:(0:ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  obtain ⟨i,hi,step⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _) (fun j => 2*f j) (by
      calc
        _ ≤ 6*σ.n*σ.S^120 := by linear_combination 2*bd
        _ ≤ 100*(σ.n*σ.B) := by rw [← mul_assoc]; unfold Scale.B; gcongr <;> norm_num)
  specialize step σ.mstar hm.le (by rw [← mul_assoc]; exact σ.mstar_le)
  refine ⟨i,hi, ?_⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linear_combination step

end OAI.ABC.Cost

namespace OAI.ERH
open Function

@[simp] lemma expBot_bot:expBot ⊥ = 0 := rfl
@[simp] lemma expBot_coe (x:ℝ) : expBot x = Real.exp x := rfl
@[simp] lemma expBot_zero:expBot 0 = 1 := Real.exp_zero
lemma expBot_add (x y:WithBot ℝ) : expBot (x+y) = expBot x*expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add,Real.exp_add]

lemma expBot_sum {ι:Type*} (s:Finset ι) (f:ι → WithBot ℝ) :
    expBot (∑ i ∈ s,f i) = ∏ i ∈ s,expBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [expBot_add]

lemma expBot_strictMono:StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

lemma expBot_injective:Injective expBot := expBot_strictMono.injective
variable {x y:WithBot ℝ}

@[simp] lemma expBot_le_expBot:expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le
@[simp] lemma expBot_eq_expBot:expBot x = expBot y ↔ x = y := expBot_injective.eq_iff
@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr (show ⊥ ≤ x from bot_le)

@[simp] lemma expBot_eq_zero:expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot,expBot_eq_expBot]
variable {a b:ℝ}

@[simp] lemma logBot_zero:logBot 0 = ⊥ := by simp [logBot]
lemma logBot_of_ne_zero (ha:a ≠ 0) : logBot a = Real.log a := if_neg ha

@[simp] lemma logBot_eq_bot:logBot a = ⊥ ↔ a = 0 := by simp [logBot]
@[simp] lemma logBot_one:logBot 1 = 0 := by simp [logBot]
@[simp] lemma logBot_exp (a:ℝ) : logBot (Real.exp a) = a := by simp [logBot]
@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp
lemma expBot_logBot (ha:0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne',expBot_coe,Real.exp_log h]

lemma logBot_le_logBot (ha:0 ≤ a) (hb:0 ≤ b) : logBot a ≤ logBot b ↔ a ≤ b := by
  rw [← expBot_le_expBot,expBot_logBot ha,expBot_logBot hb]

lemma logBot_mono (ha:0 ≤ a) (hab:a ≤ b) : logBot a ≤ logBot b :=
  (logBot_le_logBot ha (ha.trans hab)).mpr hab

lemma logBot_mul (a b:ℝ) : logBot (a*b) = logBot a+logBot b := by
  by_cases ha:a = 0
  · simp [ha]
  by_cases hb:b = 0
  · simp [hb]
  simp [logBot,ha,hb,Real.log_mul ha hb]

@[simp] lemma scaleBot_bot (a) : scaleBot a ⊥ = ⊥ := rfl
@[local simp] lemma scaleBot_coe (a b:ℝ) : scaleBot a b = ↑(a*b) := rfl

@[simp] lemma scaleBot_eq_bot:scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [-WithBot.coe_mul]

@[simp] lemma scaleBot_one (x) : scaleBot 1 x = x := by induction x <;> simp
@[simp] lemma scaleBot_zero (a) : scaleBot a 0 = 0 := by simpa using scaleBot_coe a 0
lemma scaleBot_add (a x y) : scaleBot a (x+y) = scaleBot a x+scaleBot a y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, -WithBot.coe_mul,mul_add]

lemma scaleBot_scaleBot (a b x) : scaleBot a (scaleBot b x) = scaleBot (a*b) x := by
  induction x <;> simp [-WithBot.coe_mul,mul_assoc]

lemma scaleBot_sum {ι:Type*} (s:Finset ι) (a) (f:ι → WithBot ℝ) :
    scaleBot a (∑ i ∈ s,f i) = ∑ i ∈ s,scaleBot a (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [scaleBot_add]

lemma scaleBot_injective (ha:a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)

lemma scaleBot_mono (ha:0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [-WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha

lemma scaleBot_strictMono (ha:0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')

lemma scaleBot_le_scaleBot (ha:0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le
variable {I J:Type*} [Fintype I] [Fintype J] {w:ℝ}

lemma soft_zero (c:I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := if_pos rfl

lemma expBot_soft (hw:w ≠ 0) (c:I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i,expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft,if_neg hw,scaleBot_scaleBot,inv_mul_cancel₀ hw,scaleBot_one,expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)

@[simp] lemma soft_eq_bot {c:I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i,c i = ⊥ := by
  by_cases h:w = 0
  · simp [h,soft_zero,Finset.sup_eq_bot_iff]
  rw [soft,if_neg h,scaleBot_eq_bot,logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp

@[simp] lemma soft_bot (w:ℝ) : soft w (fun _:I => ⊥) = ⊥ := by simp
@[simp] lemma soft_empty [IsEmpty I] (w:ℝ) (c:I → WithBot ℝ) : soft w c = ⊥ := by simp
lemma soft_equiv (w:ℝ) (e:I ≃ J) (c:J → WithBot ℝ) :
    soft w (fun i => c (e i)) = soft w c := by
  by_cases h:w = 0
  · rw [h,soft_zero,soft_zero]
    simpa [Function.comp_def] using (Finset.sup_map Finset.univ e.toEmbedding c).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h,expBot_soft h]
  exact e.sum_comp (fun i => expBot (scaleBot w⁻¹ (c i)))

lemma soft_add_const (w:ℝ) (c:I → WithBot ℝ) (x:WithBot ℝ) :
    soft w (fun i => c i+x) = soft w c+x := by
  by_cases h:w = 0
  · rw [h,soft_zero,soft_zero]
    exact (Finset.apply_sup_eq_sup_comp (· + x)
      (show Monotone (· + x) from fun _ _ h => add_le_add_left h x).map_sup (by simp)).symm
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h,scaleBot_add,expBot_add,expBot_soft h]
  simp_rw [scaleBot_add,expBot_add,Finset.sum_mul]

lemma soft_const [Nonempty I] (w:ℝ) (x:WithBot ℝ) :
    soft w (fun _:I => x) = x + ↑(w*Real.log (Fintype.card I)) := by
  by_cases h:w = 0
  · rw [h,soft_zero,Finset.sup_const Finset.univ_nonempty,zero_mul,WithBot.coe_zero,add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h,Finset.sum_const,Finset.card_univ,scaleBot_add,expBot_add,
      scaleBot_coe,inv_mul_cancel_left₀ h,expBot_coe,Real.exp_log (by positivity),
      nsmul_eq_mul,mul_comm]

lemma soft_mono (hw:0 ≤ w) {c d:I → WithBot ℝ} (h : ∀ i,c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz,soft_zero,soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot,expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))

lemma le_soft (hw:0 ≤ w) (c:I → WithBot ℝ) (i:I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz,soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot,expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)

lemma soft_le_add_log_card (hw:0 ≤ w) {c:I → WithBot ℝ} (h : ∀ i,c i ≤ x) :
    soft w c ≤ x + ↑(w*Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h
variable {K:I → Type*} [∀ i,Fintype (K i)]

lemma soft_sigma (w:ℝ) (c:(Σ i,K i) → WithBot ℝ) :
    soft w c = soft w (fun i => soft w (fun j => c ⟨i,j⟩)) := by
  by_cases h:w = 0
  · simp only [h,soft_zero]
    simpa using Finset.sup_sigma Finset.univ (fun _ => Finset.univ) c
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h]
  exact Fintype.sum_sigma _

lemma soft_fiberwise [DecidableEq J] (w:ℝ) (f:I → J) (c:I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // f i = j} => c i)) := by
  rw [← soft_equiv w (Equiv.sigmaFiberEquiv f) c,soft_sigma]
  rfl

lemma sum_soft [DecidableEq I] (w:ℝ) (c : ∀ i:I,K i → WithBot ℝ) :
    ∑ i,soft w (c i) = soft w (fun f : ∀ i,K i => ∑ i,c i (f i)) := by
  by_cases h:w = 0
  ·
    simp only [h,soft_zero]
    apply le_antisymm
    · by_cases hn : ∀ i,Nonempty (K i)
      · choose f _ hf using fun i => Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (c i)
        simp_rw [hf]
        exact Finset.le_sup (f := fun f : ∀ i,K i => ∑ i,c i (f i)) (Finset.mem_univ f)
      · obtain ⟨i,hi⟩ := not_forall.mp hn
        have := not_nonempty_iff.mp hi
        exact le_trans (le_of_eq (WithBot.sum_eq_bot_iff.mpr ⟨i,Finset.mem_univ _,by simp⟩))
          bot_le
    · exact Finset.sup_le fun f _ =>
        Finset.sum_le_sum fun i _ => Finset.le_sup (Finset.mem_univ (f i))
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  simp_rw [expBot_soft h,scaleBot_sum,expBot_sum,expBot_soft h]
  exact Fintype.prod_sum _

lemma nsmul_soft (n:ℕ) (w:ℝ) (c:I → WithBot ℝ) :
    n • soft w c = soft w (fun f:Fin n → I => ∑ i,c (f i)) := by
  simpa using sum_soft w (fun _:Fin n => c)

private noncomputable def expIso:WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x,expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot

lemma continuous_expBot:Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous

lemma continuous_logBot:Continuous logBot := by
  have habs:Continuous (fun x:ℝ => (⟨|x|,abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]

lemma continuous_scaleBot (ha:0 < a) : Continuous (scaleBot a) := by
  let e:WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot,inv_mul_cancel₀ ha.ne',scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot,mul_inv_cancel₀ ha.ne',scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous
scoped instance:ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h:Continuous (fun p:WithBot ℝ × WithBot ℝ => logBot (expBot p.1*expBot p.2)) := by
      exact continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h

lemma continuous_soft (hw:0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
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
    P.val (L.prod M) (∑ i,tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul,P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2

lemma val_sum_le_soft (hs:s.Nonempty) (hL:L.supp ⊆ s) (T:I → X → K) :
    P.val L (∑ i,T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val:s → S) I
  let f (i:I) : s → I := fun _ => i
  have hM:M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← P.direct_tags hs hL hM (f := f) (fun a ha i j h => h ⟨a,ha⟩ rfl) T]
  refine (P.val_contract_le L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply,tmul_apply]
  rw [Finset.sum_comm]
  simp

lemma val_label_soft [DecidableEq X] (hs:s.Nonempty) (hL:L.supp ⊆ s)
    {f:I → X} (hf : ∀ a ∈ s, ∀ i j,L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i,fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _:I => 0) := by
  rw [P.direct hs hL]
  · simp [P.val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]

lemma val_shared_soft [DecidableEq S] [Nonempty I]
    (f:I → S) (X:Type) [Fintype X] :
    P.val (Layout.shared f X) (shared I X K) =
      soft (W (Finset.univ.image f)) (fun _:X => 0) := by
  let g (x:X) : I → X := fun _ => x
  have hd:shared I X K = ∑ x,fun y => if y = g x then 1 else 0 := by
    funext y
    rw [Finset.sum_apply]
    let i:I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have:(∀ i j,y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
    · exact fun x _ hx => if_neg (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  apply P.val_label_soft (Finset.univ_nonempty.image f)
  · exact (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact fun _ _ h => h i rfl

lemma val_wire_soft [DecidableEq S] (a b:S) (X:Type) [Fintype X] :
    P.val (Layout.wire a b X) (wire X K) =
      soft (W {a,b}) (fun _:X => 0) := by
  have hd:wire X K = ∑ x,fun y => if y = (x,x) then 1 else 0 := by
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
      ↑(W (Finset.univ.image f)*Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.val_shared_soft,soft_const,zero_add,Nat.card_eq_fintype_card]

lemma val_wire [DecidableEq S] (a b:S) (X:Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a,b} * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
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

public abbrev Price.toLocalPrice (P:Price W v) : LocalPrice W v where
  toFlexPrice := P.toFlexPrice
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val_wire := by
    intro _ a b Y _ _
    exact P.val_wire a b Y
  val_sum_le hs hL _ _ h := P.val_sum_le hs hL h

namespace LocalPrice

variable [Finite X] (P:LocalPrice W v) {L:Layout S X} {s:Finset S}

lemma val_add_le (hs:s.Nonempty) (hL:L.supp ⊆ s) (T U:X → K) :
    P.val L (T+U) ≤ max (P.val L T) (P.val L U) + ↑(W s*Real.log 2) := by
  simpa [Fin.sum_univ_succ] using
    P.val_sum_le hs hL (T := ![T,U]) (b := max (P.val L T) (P.val L U))
      (by intro i; fin_cases i <;> simp)

lemma val_le_of_entry_le (hs:s.Nonempty) (hL:L.supp ⊆ s)
    {T:X → K} {b:WithBot ℝ} (h : ∀ x,logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s*Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  let E (x:X) := T x • fun y => if y = x then (1:K) else 0
  have hsum:T = ∑ x,E x := funext fun y => by simp [E]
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
    let W := Fin (3*Fintype.card I)
    p.val L U+p.val (Layout.shared ![a,b,c] J) (shared (Fin 3) J K) ≤
    p.val L T+(p.val (Layout.wire a c W) (wire W K) +
      p.val (Layout.wire b c W) (wire W K)) := by
  intro W
  let e := Fintype.equivFin I
  have bound (j:J) := Finset.mem_range.mp (hJ j.property)
  let m (x:I) (j:J) : W := ⟨(e x).val+j.val,by have := bound j; omega⟩
  let n (x:I) (j:J) : W := ⟨(e x).val+2*j.val,by have := bound j; omega⟩
  have match_iff (x y:I) (j:Fin 3 → J) :
      (m x (j 0) = m y (j 2) ∧ n x (j 1) = n y (j 2)) ↔ x = y ∧ ∀ a b,j a = j b := by
    constructor
    · simp only [m,n,W,Fin.mk.injEq]
      rintro ⟨hm,hn⟩
      have hj := free (j 0).property (j 1).property (j 2).property (by omega)
      have all (a) : j a = j 0 := by
        apply Subtype.ext
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> omega
      exact ⟨e.injective (Fin.ext (by omega)),fun a b => (all a).trans (all b).symm⟩
    · rintro ⟨rfl,hj⟩
      rw [hj 0 2,hj 1 2]
      exact ⟨rfl,rfl⟩
  let pull (z:X × (Fin 3 → J)) := (z.1,
    (m (f z.1) (z.2 0),m (h z.1) (z.2 2)),
    (n (g z.1) (z.2 1),n (h z.1) (z.2 2)))
  simp only [← p.val_tmul]
  refine p.val_le_of_pull (f := pull) ?_ ?_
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
    let r := log (Fintype.card I)
    let w := Flat.width {a,b,c}
    p.val L U+(↑(w*(r - 4 * √r)) : WithBot ℝ) ≤
    p.val L T+(↑((dist a c+dist b c)*(log 3+r)) : WithBot ℝ) := by
  intro r w
  obtain ⟨J,hJ,card,free⟩ := rothNumberNat_spec (Fintype.card I)
  have bound:(Fintype.card I:ℝ)*Real.exp (-4 * √r) ≤ J.card :=
    card ▸ Behrend.roth_lower_bound
  have hpos:0 < (J.card:ℝ) := lt_of_lt_of_le (by positivity) bound
  have lower:r - 4 * √r ≤ log J.card := by
    have := Real.log_le_log (by positivity) bound
    rwa [Real.log_mul (by positivity) (by positivity),Real.log_exp,neg_mul] at this
  have:Nonempty (J:Type) :=
    (Finset.card_pos.mp (by exact_mod_cast hpos)).to_subtype
  refine le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_left lower (p.width_nonneg _ (by simp))))) ?_
  have img:Finset.univ.image ![a,b,c] = {a,b,c} := by simp [Fin.univ_succ]
  have:NeZero (3*Fintype.card I) := ⟨by positivity⟩
  have sw := switch p hf hg hh he hU hJ free
  dsimp only at sw
  rw [p.val_shared,p.val_wire,p.val_wire,img,width_pair,width_pair,
      ← WithBot.coe_add, ← add_mul] at sw
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num:(3:ℝ) ≠ 0)
      (by positivity:(Fintype.card I:ℝ) ≠ 0)] using sw

private lemma sublinear {x A B:ℝ} (h : ∀ n:ℕ,n*x ≤ A+B * √(n:ℝ)) :
    x ≤ 0 := by
  have ha:Tendsto (fun n:ℕ => A/n+B / √(n:ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := A)).div_atTop tendsto_natCast_atTop_atTop).add
      ((tendsto_const_nhds (x := B)).div_atTop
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
      (↑((dist a c+dist b c - dist a b)/2*log (Fintype.card I)) : WithBot ℝ) := by
  by_cases hu:U = 0
  · simp [hu]
  have ht:T ≠ 0 := by
    rintro rfl
    exact hu (funext fun x => by simp [hU])
  let w := Flat.width {a,b,c}
  let r := log (Fintype.card I)
  let d := dist a c+dist b c
  rw [p.val_eq_real _ ht,p.val_eq_real _ hu, ← WithBot.coe_add,
      WithBot.coe_le_coe,
      show (dist a c+dist b c - dist a b)/2 = d - w by
        dsimp only [d,w]
        rw [width_triangle,perim3,dist_comm c a]; ring,
      ← sub_nonpos]
  refine sublinear (A := d*log 3) (B := w*4 * √r) fun n => ?_
  have at_n {a:Plane} {f:X → I} (hf:L.At a f) :
      (L.pow n).At a (fun x => f ∘ x) :=
    fun _ _ h => funext fun i => hf _ _ (h i)
  have he_n (x) (hx:tpow T n x ≠ 0) : f ∘ x = g ∘ x := by
    simp [tpow,Finset.prod_eq_zero_iff] at hx
    exact funext fun i => he _ (hx i)
  have hU_n (x) : tpow U n x = if f ∘ x = h ∘ x then tpow T n x else 0 := by
    split
    · rename_i eq
      rw [tpow_apply,tpow_apply]
      exact Finset.prod_congr rfl fun i _ =>
        (hU _).trans (if_pos (congrFun eq i))
    · rename_i ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      rw [tpow_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hU _).trans (if_neg hi))
  have sw := switch_estimate p (at_n hf) (at_n hg) (at_n hh) he_n hU_n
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
    ∃ f,L.At a f ∧ ∀ i x,t i x ≠ 0 → f x = i := by
  let ok (x:X) (i:I) := ∃ y,L.rel a x y ∧ t i y ≠ 0
  refine ⟨fun x => Classical.epsilon (ok x), ?_, ?_⟩
  · intro x y h
    refine congrArg _ (funext fun i => propext (exists_congr fun z => and_congr_left
      (fun _ => ⟨fun hx => L.trans (L.symm h) hx,fun hy => L.trans h hy⟩)))
  · intro i x h
    obtain ⟨y,hxy,hy⟩ := Classical.epsilon_spec
      (show ∃ i,ok x i from ⟨i,x,L.refl ..,h⟩)
    exact block a ha _ _ _ _ (L.symm hxy) hy h

lemma bonus_insert {s:Finset Plane} {a b c:Plane} (ha:a ∈ s) (hb:b ∈ s)
    (cap:Flat.width (insert c s) = Flat.width s+(dist a c+dist b c - dist a b)/2) :
    Bonus (insert c s) s := by
  intro K _ v p I X _ _ _ L t z supp block cost
  let M := L.prod (Layout.atom c I)
  let T:X × I → K := (∑ i,t i) ∘ Prod.fst
  let u := fun i => tmul (t i) (fun j:I => if j = i then (1:K) else 0)
  obtain ⟨f,hf,hf'⟩ := detector block ha
  obtain ⟨g,hg,hg'⟩ := detector block hb
  have upper:p.val M (∑ i,u i) ≤ p.val L (∑ i,t i) +
      (↑((dist a c+dist b c - dist a b)/2*Real.log (Fintype.card I)) : WithBot ℝ) := by
    have hd:p.val M T ≤ p.val L (∑ i,t i) :=
      p.val_pull_le _ (fun _ _ _ r => r.1)
    refine le_trans ?_ (add_le_add hd le_rfl)
    refine copy_filter_bound (f := f ∘ Prod.fst) (g := g ∘ Prod.fst) (h := Prod.snd) p
      (fun _ _ r => hf _ _ r.1) (fun _ _ r => hg _ _ r.1) (fun _ _ r => r.2 rfl) ?_ ?_
    · rintro ⟨x,j⟩ h
      obtain ⟨i,hi⟩ : ∃ i,t i x ≠ 0 := by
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
          (fun i _ hi => Classical.byContradiction fun h => hi (hf' i x h).symm)
          (by simp)).symm
      · rename_i he
        exact Classical.byContradiction fun h => he (hf' j x h)
  have suppM:M.supp ⊆ (insert c s:Finset Plane) :=
    (L.supp_prod _).trans (Set.union_subset supp
      ((Layout.supp_atom ..).trans
        (Set.singleton_subset_iff.mpr (Finset.mem_insert_self ..))))
  have direct:IsBlock (insert c s) M u := by
    intro z hz i j x y r hx hy
    simp [u] at hx hy
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx.1.symm.trans ((r.2 rfl).trans hy.1)
    · exact block _ hz _ _ _ _ r.1 hx.2 hy.2
  have lower :
      (z:WithBot ℝ) + ↑(Flat.width (insert c s)*Real.log (Fintype.card I)) ≤
        p.val M (∑ i,u i) := by
    rw [p.direct (Finset.insert_nonempty ..) suppM direct, ← soft_const]
    apply soft_mono (p.width_nonneg _ (Finset.insert_nonempty ..))
    intro i
    simpa only [M,u,p.val_tmul,p.val_delta,add_zero] using cost i
  rw [cap,add_mul,WithBot.coe_add, ← add_assoc, ← WithBot.coe_add] at lower
  exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (lower.trans upper)

lemma Scene.bonus (s:Scene) : Bonus s.sites {s.A,s.M,s.T} := by
  have e:s.sites = insert s.L {s.A,s.M,s.T} := Finset.insert_comm ..
  rw [e]
  refine @bonus_insert {s.A,s.M,s.T} s.A s.M s.L (by simp) (by simp) ?_
  rw [← e]
  exact s.width_increment

end OAI.ABC.Cost

namespace OAI.ABC.Cost
open Real (log)

lemma log_nat_card_prod (X:Type*) (Y:Type*) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    log (Nat.card (X × Y)) = log (Nat.card X)+log (Nat.card Y) := by
  rw [Nat.card_prod,Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

lemma log_nat_card_fun (X:Type*) (Y:Type*) [Finite X] :
    log (Nat.card (X → Y)) = Nat.card X*log (Nat.card Y) := by
  rw [Nat.card_fun,Nat.cast_pow,Real.log_pow]

lemma log_card_prod (X:Type*) (Y:Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    log (Fintype.card (X × Y)) = log (Fintype.card X)+log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_prod X Y

lemma log_card_fun (X:Type*) (Y:Type*) [DecidableEq X] [Fintype X] [Fintype Y] :
    log (Fintype.card (X → Y)) = Fintype.card X*log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_fun X Y

end OAI.ABC.Cost

namespace OAI.ABC.Cost
open OAI.Transcendence.Tensor OAI.ERH
open Real (log)

private lemma aspect {σ:Scale} {K:Type} [Field K] [NumberField K] {d:Data K σ}
    {p:ℕ} [Fact p.Prime] (r:d.Residue p) :
    log (Nat.card (Fin σ.n → r.V)) ≤
      σ.n*σ.S^5+log (Nat.card (Fin σ.n → r.B)) := by
  rw [log_nat_card_fun,log_nat_card_fun,Nat.card_fin, ← mul_add,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_left r.aspect (by positivity)

public def PriceJump:Prop :=
  ∀ {K:Type} [Field K] [NumberField K] {σ:Scale}
    (d:Data K σ) (H:ColdPrice K) (_menu:HeightPrice.Menu H) (_recover:Recovery H)
    (i:Fin σ.N) (_ipos:1 ≤ i.val) (_wins:d.Wins i)
    (_tall:d.Tall (threshold σ)) (_dec:d.Decodable),
    H.real d.layout (algebraMap _ K ∘ d.U i.val)+1/σ.mstar <
      H.real d.layout (algebraMap _ K ∘ d.U (i.val+1))

lemma price_jump_of (stack:BoundSpec) (marked:MarkedBound)
    (test:TestSpec) (activate:Activation) :
    PriceJump := by
  intro K _ _ σ d H menu recover i ipos wins tall decodes
  by_contra! low
  have fee := marked d H i tall menu wins low
  obtain ⟨hU,hC⟩ := stack d H decodes
  specialize hU i.val ipos
  specialize hC i
  obtain ⟨p,hp,r,R,b,back,focalSize,tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  have testOK := test d r R back.mid (le_max_left ..) tailSize i
  refine (Final.mismatch σ hU.upper (aspect r)).not_ge ?_
  refine activate σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout,rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity

end OAI.ABC.Cost

/- Adapted from OpenAI, openai/math 2c4c41bc, the price argument for ABC, Apache 2.0. -/

namespace OAI.ERH.Price.Height
open OAI.Transcendence Tensor
variable {K:Type} [Field K] [NumberField K]

public def ArchOnly (H:ColdPrice K) : Prop :=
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

lemma archEu_nonneg (T:X → K) : 0 ≤ archEu v T := Real.sqrt_nonneg _

@[simp] lemma archEu_zero:archEu v (0:X → K) = 0 := by simp [archEu]
@[simp] lemma archEu_neg (T:X → K) : archEu v (-T) = archEu v T := by
  simp [archEu,InfinitePlace.coe_apply]

lemma archEu_unit [Unique X] : archEu v (1:X → K) = 1 := by
  simp [archEu,finsum_eq_sum_of_fintype]

lemma archEu_mk [Fintype X] (σ:K →+* ℂ) (T:X → K) :
    archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
  rw [archEu,finsum_eq_sum_of_fintype,EuclideanSpace.norm_eq]
  rfl

lemma archEu_pos [Finite X] {T:X → K} (h:T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  rw [archEu,finsum_eq_sum_of_fintype,Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x,Finset.mem_univ _,pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩

lemma archEu_sum_le [Finite X] (s:Finset I) (T:I → X → K) :
    archEu v (∑ i ∈ s,T i) ≤ ∑ i ∈ s,archEu v (T i) := by
  let := Fintype.ofFinite X
  have eq:v.embedding ∘ (∑ i ∈ s,T i) = ∑ i ∈ s,(v.embedding ∘ T i) := by
    ext; simp [Finset.sum_apply]
  rw [← v.mk_embedding]
  simp_rw [archEu_mk,eq,WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma archEu_smul [Finite X] (c:K) (T:X → K) :
    archEu v (c • T) = v c*archEu v T := by
  let := Fintype.ofFinite X
  simp only [archEu,finsum_eq_sum_of_fintype,Pi.smul_apply,smul_eq_mul,map_mul,mul_pow]
  rw [← Finset.mul_sum,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq]
  exact v.val.nonneg _

lemma archEu_tmul [Finite X] [Finite Y] (T:X → K) (U:Y → K) :
    archEu v (tmul T U) = archEu v T*archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,
    tmul,map_mul,mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,Real.sqrt_mul (by positivity)]

lemma archEu_tpi [Fintype I] {A:I → Type} [∀ i,Finite (A i)] (T : ∀ i,A i → K) :
    archEu v (tpi T) = ∏ i,archEu v (T i) := by
  classical
  let := fun i => Fintype.ofFinite (A i)
  simp only [archEu,finsum_eq_sum_of_fintype,tpi,map_prod]
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity),Fintype.prod_sum]
  simp only [Finset.prod_pow]

lemma archEu_tpow [Finite X] (T:X → K) (n:ℕ) :
    archEu v (tpow T n) = archEu v T^n := by simp [tpow,archEu_tpi]

end
variable [NumberField K]

lemma arch_unit [Unique X] : arch (1:X → K) = 0 := by simp [arch,archEu_unit]

lemma arch_tmul [Finite X] [Finite Y] {T:X → K} {U:Y → K} (hT:T ≠ 0) (hU:U ≠ 0) :
    arch (tmul T U) = arch T+arch U := by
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

public def step:ℝ := (v.resPrime.val:ℝ)^(v.e:ℝ)⁻¹

lemma one_lt_step:1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))

lemma step_pos:0 < v.step := zero_lt_one.trans v.one_lt_step

lemma step_pow_e:v.step^v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'

lemma step_pow_deg:v.step^v.deg = v.asIdeal.absNorm := by
  rw [deg,pow_mul,step_pow_e,absNorm_eq,Nat.cast_pow]

lemma one_lt_step_nn:(1:ℝ≥0) < ⟨v.step,v.step_pos.le⟩ := v.one_lt_step

public def valToReal:ℤᵐ⁰ → ℝ :=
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

lemma abv_le_step_zpow_iff (x:K) (n:ℤ) :
    v.abv x ≤ v.step^n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp,v.valToReal_strictMono.le_iff_le]

lemma abv_le_iff (x y:K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val,abv_eq_val,v.valToReal_strictMono.le_iff_le]

lemma abv_le_one_iff (x:K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1

lemma abv_le_one (x:𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)

lemma abv_eq_one_iff (x:𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff,not_lt,(v.abv_le_one x).ge_iff_eq]

lemma mem_pow_iff (x:𝓞 K) (n:ℕ) :
    x ∈ v.asIdeal^n ↔ v.abv (x:K) ≤ v.step^(-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff,RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,v.intValuation_le_pow_iff_mem]

lemma isIntegral_iff (x:K) :
    IsIntegral ℤ x ↔ ∀ v:FinPlace K,v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v:FinPlace K,v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y,rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e:ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he:v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val:𝓞 K)}) := by
    rw [e,Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int,Ideal.map_span,Set.image_singleton,map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K),HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp),he]

lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val:ℝ)⁻¹ := by
  rw [abv_eq_val,valuation_resPrime,valToReal_exp,zpow_neg,zpow_natCast,step_pow_e]

end FinPlace

lemma abv_le_one_of_isIntegral {R:Type*} [CommRing R] [Nontrivial R]
    {w:AbsoluteValue R ℝ} (hw:IsNonarchimedean w)
    {x:R} (hx:IsIntegral ℤ x) : w x ≤ 1 := by
  let u:Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x,w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top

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

lemma eventually_le_one (x:K) :
    ∀ᶠ v:Place K in cofinite,v.abv x ≤ 1 := by
  by_cases hx:x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le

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

section
variable {α β M:Type*} [DecidableEq β] [AddCommMonoid M]
variable (p:α → β) {f:α → M}

lemma hasSum_finsum [TopologicalSpace M] (hf:HasFiniteSupport f) :
    HasSum f (∑ᶠ a,f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))

end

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

lemma weight_le_one (v:Place K) : v.weight ≤ 1 := by
  cases v with
  | inf w =>
    rw [← infinite_weight_sum K]
    exact Finset.single_le_sum (f := fun v => (inf v).weight)
      (fun i _ => (inf i).weight_pos.le) (Finset.mem_univ w)
  | fin w =>
    let p := w.resPrime.val
    have hp:0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast w.resPrime.property.one_lt)
    let f (v:Place K) : ℝ := if v.base = none then v.weight else 0
    have hf:Function.HasFiniteSupport f := by
      apply (Set.finite_range (inf (K := K))).subset
      rintro (z|u) h
      · exact ⟨z,rfl⟩
      · exact (h (if_neg (not_isInf_fin u))).elim
    let g (v:Place K) := f v*Real.log p - v.weight*Real.log (v.abv p)
    have hg:Function.HasFiniteSupport g :=
      (hf.mul_left (fun _ => Real.log p)).sub ((hasFiniteSupport_log (p:K)).mul_right weight)
    have hn (v:Place K) : 0 ≤ g v := by
      cases v with
      | inf z =>
        change 0 ≤ (inf z).weight*Real.log p - (inf z).weight*Real.log (z p)
        rw [z.map_natCast,sub_self]
      | fin u =>
        simp only [g,f,base_fin,Option.some_ne_none, ↓reduceIte,zero_mul,zero_sub,
          neg_nonneg,abv_fin]
        exact mul_nonpos_of_nonneg_of_nonpos (fin u).weight_pos.le
          (Real.log_nonpos (u.abv.nonneg _) ((FinPlace.isIntegral_iff _).mp (isIntegral_natCast _) u))
    have hs : ∑ᶠ v,g v = Real.log p := by
      unfold g
      have hu:Function.HasFiniteSupport (fun v => f v*Real.log p) :=
        hf.mul_left (fun _ => Real.log p)
      have hv:Function.HasFiniteSupport (fun v:Place K => v.weight*Real.log (v.abv p)) :=
        (hasFiniteSupport_log (p:K)).mul_right weight
      rw [finsum_sub_distrib hu hv,
        ← finsum_mul,product_formula,show ∑ᶠ v,f v = 1 from weight_none K,one_mul,sub_zero]
    have h := (single_le_finsum (.fin w) hg hn).trans_eq hs
    have he:g (.fin w) = (fin w).weight*Real.log p := by
      simp [g,f,p,w.abv_resPrime,Real.log_inv]
    rw [he] at h
    exact (mul_le_mul_iff_left₀ hp).mp (h.trans_eq (one_mul _).symm)
lemma inv_finrank_le_weight (v:Place K) : (Module.finrank ℚ K:ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)

lemma deg_le_finrank (v:Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd:0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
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

lemma arch_eq {v:Place K} (h:IsArch v) (c:ℝ) : arch v c = c := if_pos h

lemma arch_eq_zero {v:Place K} (h : ¬IsArch v) (c:ℝ) : arch v c = 0 := if_neg h

@[simp] lemma arch_zero (v:Place K) : arch v 0 = 0 := by simp [arch]
lemma arch_add (v:Place K) (a b:ℝ) : arch v (a+b) = arch v a+arch v b := by
  by_cases h:IsArch v <;> simp [arch,h]

lemma arch_neg (v:Place K) (a:ℝ) : arch v (-a) = - arch v a := by
  by_cases h:IsArch v <;> simp [arch,h]

lemma arch_sub (v:Place K) (a b:ℝ) : arch v (a - b) = arch v a - arch v b := by
  rw [sub_eq_add_neg,arch_add,arch_neg, ← sub_eq_add_neg]

lemma arch_const_mul (v:Place K) (a b:ℝ) : arch v (a*b) = a*arch v b := by
  by_cases h:IsArch v <;> simp [arch,h]

lemma arch_mono (v:Place K) {a b:ℝ} (h:a ≤ b) : arch v a ≤ arch v b := by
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
lemma Light.hasSum {f:Place K → ℝ} (hf:Light f) :
    HasSum (fun v => v.weight*f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)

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

lemma Light.const_mul (c:ℝ) {f:Place K → ℝ} (hf:Light f) :
  Light fun v => c*f v := hf.hasFiniteSupport.mul_right (fun _ => c)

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

lemma mean_mono {f g:Place K → ℝ} (hf:Light f) (hg:Light g)
  (h : ∀ v,f v ≤ g v) : mean f ≤ mean g := hasSum_le
  (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum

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
lemma Light.abs (hf:Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)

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

public structure HasMean (f:Place K → ℝ) (m:ℝ) : Prop where
  light:Light f
  eq:mean f = m

lemma Light.hasMean {f:Place K → ℝ} (hf:Light f) : HasMean f (mean f) := ⟨hf,rfl⟩

section
variable {f g:Place K → ℝ} {a b:ℝ}

lemma HasMean.le (hf:HasMean f a) (hg:HasMean g b)
    (h : ∀ v,f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h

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

lemma HasMean.const_mul (c:ℝ) (hf:HasMean f a) :
    HasMean (fun v => c*f v) (c*a) :=
  ⟨hf.light.const_mul c,by rw [mean_mul c hf.light,hf.eq]⟩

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

section
open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.Transcendence.Arith
variable {K:Type*} [Field K] [NumberField K] {ι:Type*}

namespace FinPlace

lemma exists_small_step (v:FinPlace K) {r:ℝ} (hr:0 < r) :
    ∃ n:ℕ,v.step^(-(n:ℤ)) < r := by
  simp_rw [zpow_neg,zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)

lemma crt {s:Set (FinPlace K)} (hs:s.Finite)
    (a:FinPlace K → 𝓞 K) {ε:FinPlace K → ℝ} (hε : ∀ v ∈ s,0 < ε v) :
    ∃ b:𝓞 K, ∀ v ∈ s,v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b,fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)

lemma integral_cutoff {s:Set (FinPlace K)} (hs:s.Finite)
    {ε:FinPlace K → ℝ} (hε : ∀ v ∈ s,0 < ε v)
    {R:FinPlace K → ℝ} (hR : ∀ v,0 < R v) (hR' : ∀ᶠ v in cofinite,1 ≤ R v) :
    ∃ b:𝓞 K,(∀ v ∈ s,v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s,v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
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

public def abvMax (x:ι → K) : ℝ := ⨆ i,v.abv (x i)

variable {x:ι → K}

lemma le_abvMax (hx:(Set.range x).Finite) (i:ι) : v.abv (x i) ≤ v.abvMax x :=
  le_ciSup (show BddAbove (Set.range (v.abv ∘ x)) from (by
    rw [Set.range_comp]; exact (hx.image _).bddAbove)) i

lemma abvMax_le {r:ℝ} (hr:0 ≤ r) (h : ∀ i,v.abv (x i) ≤ r) : v.abvMax x ≤ r :=
  Real.iSup_le h hr

lemma eventually_abvMax_le_one (hx:(Set.range x).Finite) :
    ∀ᶠ v:Place K in cofinite,v.abvMax x ≤ 1 := by
  have h : ∀ᶠ v:Place K in cofinite, ∀ z ∈ Set.range x,v.abv z ≤ 1 :=
    hx.eventually_all.mpr (fun z _ => eventually_le_one z)
  exact h.mono (fun v hv => v.abvMax_le zero_le_one (fun i => hv _ ⟨i,rfl⟩))

end Place

end OAI.Transcendence.Arith
end

namespace OAI.ERH.Price.Height
open Real Filter NumberField
open OAI.Transcendence.Arith Gauge
variable {K X:Type} [Field K] [NumberField K] [Finite X]

lemma abv_sum_le (v:FinPlace K) {ι:Type} {s:Finset ι} {f:ι → K} {r:ℝ}
    (h : ∀ i ∈ s,v.abv (f i) ≤ exp r) : v.abv (∑ i ∈ s,f i) ≤ exp r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (exp_pos r).le
  · obtain ⟨i,hi,h'⟩ := v.isNonarchimedean.finset_image_add_of_nonempty f hs
    exact h'.trans (h i hi)

lemma rescale {U:X → ℚ} (hU:U ≠ 0)
    {r:Place ℚ → ℝ} {μ:ℝ} (hr:HasMean r μ) (hμ:μ < 0)
    (hu : ∀ (v:FinPlace ℚ) (x:X),v.abv (U x) ≤ exp (r (.fin v))) :
    ∃ c:ℚ,c ≠ 0 ∧ (∀ x,IsIntegral ℤ ((c • U) x)) ∧
      ∀ w:InfinitePlace ℚ,w c ≤ exp (-r (.inf w)) := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) U
  have hd:(d.val:ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property)
  have clear (x:X) : ∃ z:ℤ,(z:ℚ) = (d.val:ℚ)*U x := by
    obtain ⟨z,hz⟩ := h x
    rw [zsmul_eq_mul] at hz
    exact ⟨z,hz⟩
  choose z hz using clear
  let b := Finset.univ.gcd z
  have hb:(b:ℚ) ≠ 0 := by
    apply Int.cast_ne_zero.mpr
    intro e
    have zero : ∀ x ∈ (Finset.univ:Finset X),z x = 0 := Finset.gcd_eq_zero_iff.mp e
    apply hU
    funext x
    have hx := hz x
    rw [zero x (Finset.mem_univ x),Int.cast_zero] at hx
    exact (mul_eq_zero.mp hx.symm).resolve_left hd
  let c := (d.val:ℚ)/(b:ℚ)
  have hc:c ≠ 0 := div_ne_zero hd hb
  refine ⟨c,hc,?_,?_⟩
  · intro x
    obtain ⟨a,ha⟩ : b ∣ z x := Finset.gcd_dvd (Finset.mem_univ x)
    rw [Pi.smul_apply,smul_eq_mul,show c = (d.val:ℚ)/(b:ℚ) from rfl,
      div_mul_eq_mul_div,← hz,ha,Int.cast_mul,mul_div_cancel_left₀ _ hb]
    exact isIntegral_intCast _
  obtain ⟨f,hf⟩ := Finset.gcd_eq_sum_mul Finset.univ z
  have inv:c⁻¹ = ∑ x,U x*(f x:ℚ) := by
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
    have hl : -r (.inf w) ≤ log (w.val c) := (le_log_iff_exp_le (w.val.pos hc)).mpr bad.le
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
    ∃ d:K, ∀ v x,v.abv (((if v = w then 1 else 0) - d)*z x) ≤ exp (r v) := by
  let M (v:FinPlace K) := max 1 (v.place.abvMax z)
  let R v := exp (r v)/M v
  have hM v:0 < M v := zero_lt_one.trans_le (le_max_left ..)
  have hR v:0 < R v := div_pos (exp_pos _) (hM v)
  have event : ∀ᶠ v in cofinite,1 ≤ R v := by
    filter_upwards [hr,Place.eventually_iff_fin.mp
      (Place.eventually_abvMax_le_one (Set.finite_range z))] with v hv hv'
    simp [R,M,hv,hv']
  obtain ⟨d,hone,hoff⟩ := FinPlace.integral_cutoff (Set.finite_singleton w)
    (fun v _ => hR v) hR event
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
    ∃ d:s → K, ∀ v x,v.abv ((T - ∑ w,d w • Z w) x) ≤ exp (r v) := by
  classical
  have he := s.eventually_cofinite_notMem.mono hr
  choose d hd using fun w:s => cutoff he w (Z w)
  refine ⟨d,fun v x => ?_⟩
  rw [Pi.sub_apply,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  let y := ∑ w:s,(if v = w then (1:K) else 0)*Z w x
  rw [← sub_add_sub_cancel (T x) y]
  refine (v.isNonarchimedean ..).trans (max_le ?_ ?_)
  · by_cases hv:v ∈ s
    · have hy:y = Z ⟨v,hv⟩ x := by
        unfold y
        rw [Finset.sum_eq_single (⟨v,hv⟩ : s)]
        · simp
        · intro w _ hw
          rw [if_neg (fun e => hw (Subtype.ext e.symm)),zero_mul]
        · simp
      rw [hy]
      exact h ⟨v,hv⟩ x
    · have hy:y = 0 := Finset.sum_eq_zero (fun w _ => by
        rw [if_neg (show v ≠ w from fun e => hv (e ▸ w.property)),zero_mul])
      rw [hy,sub_zero,hr v hv,exp_zero]
      exact (FinPlace.isIntegral_iff _).mp (hi x) v
  · unfold y
    rw [← Finset.sum_sub_distrib]
    exact abv_sum_le v fun w _ => by rw [← sub_mul]; exact hd w v x

lemma hasMean_of_support (s:Finset (FinPlace K))
    {r:Place K → ℝ} (hr : ∀ v ∉ s,r (.fin v) = 0) :
    HasMean r ((∑ v:s,v.val.place.weight*r (.fin v)) +
      ∑ w:InfinitePlace K,(Place.inf w).weight*r (.inf w)) := by
  have h:Light r := by
    rw [light_iff_eventually,Place.eventually_iff_fin]
    exact s.eventually_cofinite_notMem.mono hr
  refine ⟨h, ?_⟩
  have hs:Function.HasFiniteSupport fun v => v.weight*r v :=
    h.hasFiniteSupport.mul_right _
  rw [mean_place,Place.finsum_split hs,add_comm,
    finsum_eq_sum_of_support_subset _ (s := s), ← Finset.sum_attach]
  · rfl
  · intro v hv
    by_contra hv'
    exact hv (by simp only [hr v hv',mul_zero])

end OAI.ERH.Price.Height

namespace OAI.ERH.Price.Height
open OAI.Transcendence Tensor Arith
open NumberField Real

public def toll (s:Finset Plane) : ℝ := Flat.width s*log 2
variable {K X:Type} [Field K] {n:ℕ}

private def count (f:Fin n → Bool) : ℝ := ∑ i,cond (f i) (1:ℝ) 0

private lemma sum_letters (f:Fin n → Bool) (a d:ℝ) :
    ∑ i,cond (f i) (a+d) a = n*a+count f*d := by
  have h (b:Bool) : cond b (a+d) a = a+cond b 1 0*d := by cases b <;> simp
  simp_rw [h]
  simp only [Finset.sum_add_distrib,count,Finset.sum_mul,Finset.sum_const,
    Finset.card_fin,nsmul_eq_mul]

section
variable (E Z:X → K)

private def part (P:(Fin n → Bool) → Prop) [DecidablePred P] :
    (Fin n → X) → K :=
  ∑ f,if P f then tpi (fun i => cond (f i) Z E) else 0

public def low (n:ℕ) (θ:ℝ) : (Fin n → X) → K :=
  part E Z (fun f => count f < n*θ)

public def high (n:ℕ) (θ:ℝ) : (Fin n → X) → K :=
  part E Z (fun f => ¬ count f < n*θ)

lemma tpow_split (n:ℕ) (θ:ℝ) :
    tpow (E+Z) n = low E Z n θ+high E Z n θ := by
  unfold low high part
  rw [← Finset.sum_add_distrib]
  funext x
  rw [Finset.sum_apply]
  have h (i:Fin n) : (E+Z) (x i) = ∑ b,cond b Z E (x i) := by simp [add_comm]
  simp_rw [tpow_apply,h,Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf:count f < n*θ <;> simp [hf]

end
variable {E Z:X → K} {a d:ℝ}

private lemma cost_low {θ:ℝ} {f:Fin n → Bool} (hf:count f < n*θ) (hd:0 ≤ d) :
    n*a+count f*d ≤ n*(a+θ*d) := by
  rw [mul_add, ← mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hf.le hd)

lemma fin_low [NumberField K] (n:ℕ) (θ:ℝ) (v:FinPlace K) (hd:0 ≤ d)
    (hE : ∀ x,v.abv (E x) ≤ exp a)
    (hZ : ∀ x,v.abv (Z x) ≤ exp (a+d)) (x) :
    v.abv (low E Z n θ x) ≤ exp (n*(a+θ*d)) := by
  rw [low,part,Finset.sum_apply]
  refine abv_sum_le v (fun f _ => ?_)
  split
  · rename_i hf
    refine le_trans ?_ (exp_le_exp.mpr (cost_low hf hd))
    rw [← sum_letters,exp_sum,tpi_apply,map_prod]
    refine Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun i _ => ?_)
    cases f i
    · exact hE _
    · exact hZ _
  · simpa using (exp_pos _).le
variable [Finite X]

private lemma arch_part (w:InfinitePlace K)
    (P:(Fin n → Bool) → Prop) [DecidablePred P]
    (hE:archEu w E ≤ exp a) (hZ:archEu w Z ≤ exp (a+d))
    {r:ℝ} (hr : ∀ f,P f → n*a+count f*d ≤ n*r) :
    archEu w (part E Z P) ≤ exp (n*(r+log 2)) := by
  refine (archEu_sum_le w _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (exp (n*r)) ?_).trans_eq ?_
  · intro f _
    split
    · rename_i hf
      refine le_trans ?_ (exp_le_exp.mpr (hr f hf))
      rw [← sum_letters,exp_sum,archEu_tpi]
      refine Finset.prod_le_prod (fun _ _ => archEu_nonneg ..) (fun i _ => ?_)
      cases f i
      · exact hE
      · exact hZ
    · simpa using (exp_pos _).le
  · rw [add_comm,mul_add,exp_add,exp_nat_mul (log 2),exp_log (by norm_num)]
    simp

lemma arch_low (n:ℕ) (θ:ℝ) (w:InfinitePlace K) (hd:0 ≤ d)
    (hE:archEu w E ≤ exp a) (hZ:archEu w Z ≤ exp (a+d)) :
    archEu w (low E Z n θ) ≤ exp (n*(a+θ*d+log 2)) :=
  arch_part _ _ hE hZ (fun _ hf => cost_low hf hd)

lemma val_high (n:ℕ) (θ:ℝ) {s:Finset Plane}
    {H:ColdPrice K} {L:Layout Plane X}
    (hs:s.Nonempty) (hL:L.supp ⊆ s)
    {p g:ℝ} (hg:0 ≤ g) (hE:H.val L E ≤ ↑p) (hZ:H.val L Z ≤ ↑(p - g)) :
    H.val (L.pow n) (high E Z n θ) ≤ ↑((n:ℝ)*(p - θ*g+toll s)) := by
  unfold high part
  refine (H.val_sum_le hs ((L.supp_pow n).trans hL)
    (b := ↑((n:ℝ)*(p - θ*g))) ?_).trans_eq ?_
  · intro f
    split
    · rename_i hf
      have h:n*p+count f*(-g) ≤ n*(p - θ*g) := by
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

public def Bound (v:Place K) (T:X → K) (a:ℝ) : Prop :=
  match v with
  | .inf w => archEu w T ≤ exp a
  | .fin w => ∀ x,w.abv (T x) ≤ exp a
variable {v:Place K} {T U:X → K} {a b:ℝ}

lemma Bound.mono (h:Bound v T a) (hle:a ≤ b) : Bound v T b := by
  have he := exp_le_exp.mpr hle
  cases v with
  | inf => exact le_trans h he
  | fin => exact fun x => (h x).trans he

lemma ga_inf (w:InfinitePlace K) (c:ℝ) : Gauge.arch (.inf w:Place K) c = c :=
  arch_eq (Place.isInf_inf w) c

lemma ga_fin (w:FinPlace K) (c:ℝ) : Gauge.arch (.fin w:Place K) c = 0 :=
  arch_eq_zero (Place.not_isInf_fin w) c

lemma Bound.neg (h:Bound v T a) : Bound v (-T) a := by
  cases v <;> simpa [Bound] using h
section
variable [Finite X]

lemma Bound.add (h:Bound v T a) (h':Bound v U a) :
    Bound v (T+U) (a+Gauge.arch v 1) := by
  cases v with
  | fin v =>
    rw [ga_fin,add_zero]
    exact fun x => (v.isNonarchimedean ..).trans (max_le (h x) (h' x))
  | inf w =>
    have hh:archEu w (T+U) ≤ archEu w T+archEu w U := by
      simpa [add_comm] using archEu_sum_le w Finset.univ (fun b:Bool => cond b T U)
    rw [ga_inf]
    refine hh.trans ((add_le_add h h').trans ?_)
    rw [exp_add, ← mul_two]
    gcongr
    exact (one_add_one_eq_two.symm.le.trans (add_one_le_exp _))

lemma Bound.smul (h:Bound v T a) {c:K} (hc:v.abv c ≤ exp b) :
    Bound v (c • T) (b+a) := by
  cases v with
  | fin v =>
    intro x
    rw [Pi.smul_apply,smul_eq_mul,map_mul,exp_add]
    exact mul_le_mul hc (h x) (v.abv.nonneg _) (exp_pos _).le
  | inf w =>
    simp only [Bound,archEu_smul,exp_add]
    exact mul_le_mul hc h (archEu_nonneg ..) (exp_pos _).le

lemma Bound.pow (h:Bound v T a) (n:ℕ) :
    Bound v (tpow T n) (n*a) := by
  cases v with
  | fin v =>
    intro x
    rw [tpow_apply,map_prod]
    calc
      _ ≤ ∏ _:Fin n,exp a :=
        Finset.prod_le_prod (fun _ _ => v.abv.nonneg _) (fun _ _ => h _)
      _ = _ := by simp [exp_nat_mul]
  | inf w =>
    simp only [Bound,archEu_tpow,exp_nat_mul]
    exact pow_le_pow_left₀ (archEu_nonneg ..) h _
end
lemma bound_inf (T:X → K) (r:InfinitePlace K → ℝ) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ w,Bound (.inf w) T (r w+C) := by
  obtain ⟨c,hc⟩ := (Set.finite_range fun w => archEu w T - r w).bddAbove
  refine ⟨max c 0,le_max_right ..,fun w => le_trans ?_ (add_one_le_exp _)⟩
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
    H.val L (c • T) = H.val L T := by
  rw [H.val_smul,trivAV_eq_one hc,logBot_one,zero_add]

lemma fee_smul_le (H:ColdPrice K) (L:Layout Plane X) (c:K) (T:X → K) :
    H.val L (c • T) ≤ H.val L T := by
  rcases eq_or_ne c 0 with rfl | h
  · simp
  · exact (fee_smul _ _ h T).le

lemma fee_sub (hs:s.Nonempty) (hL:L.supp ⊆ s)
    (hT:H.val L T ≤ ↑h) (hU:H.val L U ≤ ↑h) :
    H.val L (T - U) ≤ ↑(h+toll s) := by
  rw [sub_eq_add_neg, ← neg_one_smul K U,WithBot.coe_add]
  exact (H.toPrice.toLocalPrice.val_add_le hs hL T ((-1:K) • U)).trans (add_le_add (max_le hT ((fee_smul_le H L (-1:K) U).trans hU)) le_rfl)

lemma fee_pow (hp:H.val L T = ↑h) (n:ℕ) :
    H.val (L.pow n) (tpow T n) = ↑((n:ℝ)*h) := by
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
public def cut (T U:X → K) (n:ℕ) (θ:ℝ) : (Fin n → X) → K :=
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
    H.val (L.pow n) (cut T U n θ) ≤ ↑((n:ℝ)*h - n) := by
  have hb := toll_nonneg H hs
  have hgg:0 ≤ g := nonneg_of_mul_nonneg_right (by linarith only [hg,hb]) hθ
  have hU:H.val L U ≤ ↑h := hc.trans (WithBot.coe_le_coe.mpr (sub_le_self _ hgg))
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
public def blend (v:Place K) (θ a b:ℝ) : ℝ :=
  (1 - θ)*a+θ*b+Gauge.arch v 2

lemma cut_bound (hE:Bound v (T - U) a) (hT:Bound v T b)
    (hab:a ≤ b) (hθ:θ ≤ 1) (n:ℕ) :
    Bound v (tpow T n - cut T U n θ) (n*blend v θ a b) := by
  have hU:Bound v U (a+(b - a+Gauge.arch v 1)) := by
    rw [show a+_ = b+Gauge.arch v 1 by ring]
    simpa using hT.add (hE.neg.mono hab)
  have he := tpow_split (T - U) U n θ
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
    ↑(h - toll s) ≤ H.val L (T - U) := by
  have ha : ↑(h - toll s) ≤ max (H.val L (T - U)) (H.val L U) := by
    have h' := H.toPrice.toLocalPrice.val_add_le hs hL (T - U) U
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

public structure Patched (H:ColdPrice ℚ) (L:Layout Plane X)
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
      (fun v => n*blend v θ (a v) (b v)) (cut T F n θ) (cut T A n θ) where
  fee := fee_pow p.fee n
  fcheap := cut_fee hs hL p.fee.le p.fcheap hθ.1 hg n
  acheap := cut_fee hs hL p.fee.le p.acheap hθ.1 hg n
  fin v := cut_bound (p.fin v) (hb _) (hab _) hθ.2.le n
  inf w := cut_bound (p.inf w) (hb _) (hab _) hθ.2.le n

private lemma Patched.endgame (p:Patched H L T h g a F A) (ho:ArchOnly H)
    (hs:s.Nonempty) (hL:L.supp ⊆ s)
    (hθ:θ ∈ Set.Ioo 0 1) (hg:2*toll s+1 ≤ θ*(g - 2*toll s))
    {D:ℝ} (hD:0 ≤ D)
    (hover : ∀ w,Bound (.inf w) (T - F) (a (.inf w)+D))
    (ha:HasMean a μ)
    (hμ:μ+(θ*D+3) < 0) : False := by
  have ht:toll s < g := by
    have h0 := toll_nonneg H hs
    have := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hg) hθ.1.le
    linarith only [this,h0]
  have hl := fee_lower hs hL p.fee p.fcheap ht
  have hnz:T - F ≠ 0 := fun he => by simp [he] at hl
  let extra := θ*D+3
  obtain ⟨c,hc,hi,hw⟩ := rescale hnz (ha.add (hasMean_arch extra)) hμ (by
    intro v x
    rw [ga_fin,add_zero]
    exact p.fin v x)
  let U := c • (T - F)
  let Y := c • (A - F)
  have hu:U ≠ 0 := smul_ne_zero hc hnz
  have hu':h - toll s ≤ H.real L U := by
    apply WithBot.coe_le_coe.mp
    rw [← H.val_eq_real L hu,show U = c • (T - F) from rfl,fee_smul H L hc]
    exact hl
  have hy:H.val L Y ≤ ↑(H.real L U - (g - 2*toll s)) := by
    rw [show Y = c • (A - F) from rfl,fee_smul H L hc]
    exact (fee_sub hs hL p.acheap p.fcheap).trans (WithBot.coe_le_coe.mpr (by linarith only [hu']))
  apply ho L hu hi
  intro n
  refine ⟨tpow U n - cut U Y n θ,cut U Y n θ,(sub_add_cancel ..).symm,fun w => ?_, ?_⟩
  · have hc':(Place.inf w).abv c ≤ exp (-(a (.inf w)+extra)) := by
      simpa only [ga_inf,Place.abv_inf,InfinitePlace.coe_apply] using hw w
    have hU:Bound (.inf w) U (D - extra) :=
      ((hover w).smul hc').mono (by linarith only)
    have hE:Bound (.inf w) (U - Y) (-extra) := by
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
    ∃ θ ∈ Set.Ioo (0:ℝ) 1,μ+θ*D < 0 := by
  have hc:Continuous (fun t => μ+t*D) := by fun_prop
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
    (ha:HasMean (fun v => blend v θ (a v) (b v)) μ) (hμ:μ < 0) : False := by
  obtain ⟨D,hD,hF⟩ := bound_inf (T - F) (fun w => a (.inf w))
  obtain ⟨θ',hθ',hμ'⟩ := small hμ D
  obtain ⟨n,hn,hg'⟩ := ((large (neg_pos.mpr hμ') 3).and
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
    ∃ d:InfinitePlace ℚ → ℚ, ∀ w,Bound (.inf w) (T - ∑ i,d i • Y i) (r w+1) := by
  refine ⟨fun _ => 1,fun w => ?_⟩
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
    H.val L (∑ i,d i • Y i) ≤ ↑(h - (g - c)) := by
  refine (H.val_sum_le hs hL (fun i => (fee_smul_le ..).trans (hy i))).trans ?_
  rw [← WithBot.coe_add,WithBot.coe_le_coe]
  linarith only [hc]

end
section
variable {X:Type}
variable [Finite X] {T:X → ℚ}
variable {s:Finset Plane} {H:ColdPrice ℚ} {L:Layout Plane X}
public def overhead (s:Finset Plane) (S:Finset (FinPlace ℚ)) : ℝ :=
  max (Flat.width s*log (Fintype.card S))
      (Flat.width s*log (Fintype.card (InfinitePlace ℚ)))

lemma patch (hs:s.Nonempty) (hL:L.supp ⊆ s)
    (S:Finset (FinPlace ℚ)) (hi : ∀ x,IsIntegral ℤ (T x))
    {h g:ℝ} (hp:H.val L T = ↑h)
    {a:Place ℚ → ℝ} (ha : ∀ v ∉ S,a (.fin v) = 0)
    (hz : ∀ v, ∃ Y,H.val L Y ≤ ↑(h - g) ∧ Bound v (T - Y) (a v)) :
    ∃ F A,Patched H L T h (g - overhead s S) (fun v => a v+Gauge.arch v 1) F A := by
  choose Y hy hy' using hz
  obtain ⟨d,hd⟩ := glue (r := fun v => a (.fin v)) ha hi
    (Z := fun i:S => Y (.fin i.val)) (fun i => hy' (.fin i.val))
  obtain ⟨e,he⟩ := glue_inf (Y := fun w => Y (.inf w)) (fun w => hy' (.inf w))
  refine ⟨_,_,⟨hp,
    combination hs hL (le_max_left ..) (fun i:S => hy (.fin i.val)) d,
    combination hs hL (le_max_right ..) (fun w => hy (.inf w)) e,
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
    HasMean (fun v => blend v θ (a v) (b v)) ((1 - θ)*A+θ*B+2) :=
  ((ha.const_mul _).add (hb.const_mul _)).add (hasMean_arch _)
end
section
variable {T:X → ℚ}
private lemma exists_bound {a:Place ℚ → ℝ} (ha:Light a)
    (hi : ∀ x,IsIntegral ℤ (T x)) :
    ∃ b:Place ℚ → ℝ,Light b ∧ (∀ v,Bound v T (b v)) ∧ (∀ v,a v ≤ b v) := by
  obtain ⟨C,hc,ht⟩ := bound_inf T (fun w => |a (.inf w)|)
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
      Bound v (tpow T n - Y) (n*a v) := by
  obtain ⟨b,hb,ht,hab⟩ := exists_bound ha.1 hi
  obtain ⟨θ,hθ,hneg⟩ := small hμ (mean b - μ)
  have hf := eventually_cofinite.mp (Place.eventually_iff_fin.mp
    (light_iff_eventually.mp ha.1))
  let S := hf.toFinset
  filter_upwards [large (neg_pos.mpr hneg) 3,
    large (mul_pos hθ.1 hδ) (2*toll s+1+θ*overhead s S)]
    with n hn hg
  intro hlocal
  have hi' : ∀ x,IsIntegral ℤ (tpow T n x) := fun x =>
    IsIntegral.prod _ (fun i _ => hi (x i))
  have ha' : ∀ v ∉ S,n*a (.fin v) = 0 := by
    intro v hv
    rw [show a (.fin v) = 0 by simpa [S] using hv,mul_zero]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨F,A,p⟩ := patch hs hL' S hi' (fee_pow hp n)
    (a := fun v => n*a v) ha' hlocal
  have hm := blend_mean ((ha.const_mul n).add (hasMean_arch 1))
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
    Bound v T (a+Gauge.arch v e) := by
  cases v with
  | fin v =>
    rw [ga_fin,add_zero]
    exact h
  | inf w =>
    rw [ga_inf]
    have hN:(Nat.card X:ℝ) ≤ (exp e)^2 := by
      rw [← exp_nat_mul]
      exact le_trans (le_exp_log _) (exp_le_exp.mpr (by push_cast; linarith))
    let := Fintype.ofFinite X
    rw [Bound,archEu,finsum_eq_sum_of_fintype]
    refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
    rw [add_comm,exp_add,mul_pow]
    calc
      _ ≤ ∑ _x:X,(exp a)^2 := Finset.sum_le_sum fun x _ =>
        pow_le_pow_left₀ (w.val.nonneg _) (by
          simpa only [InfinitePlace.coe_apply,Place.abv_inf] using h x) _
      _ = Nat.card X*(exp a)^2 := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (sq_nonneg _)

private lemma gap_test {H:ColdPrice ℚ} (ho:ArchOnly H)
    {s:Finset Plane} {L:Layout Plane X} {T:X → ℚ}
    {p g θ:ℝ} {a b:Place ℚ → ℝ} {μ:ℝ}
    (hs:s.Nonempty) (hL:L.supp ⊆ s)
    (hi : ∀ x,IsIntegral ℤ (T x))
    (hb : ∀ v,Bound v T (b v))
    (hy : ∀ v, ∃ Y,H.val L Y ≤ ↑p ∧ Bound v (T - Y) (a v))
    (hθ:θ ∈ Set.Ioc 0 1)
    (hg:2*toll s+1 ≤ θ*g)
    (hm:HasMean (fun v => blend v θ (a v) (b v)) μ) (hμ:μ < 0) :
    H.val L T ≤ ↑(p+g) := by
  by_contra! hc
  have hT:T ≠ 0 := fun he => by simp [he] at hc
  have hp := H.val_eq_real L hT
  rw [hp,WithBot.coe_lt_coe] at hc
  obtain ⟨n,hn⟩ := (height ho hs hL hi hp hm hμ (zero_lt_one' ℝ)).exists
  apply hn
  intro v
  rw [mul_one]
  rcases le_total (a v) (b v) with hv | hv
  · obtain ⟨Y,hcheap,hsmall⟩ := hy v
    refine ⟨cut T Y n θ,cut_fee hs hL hp.le ?_ hθ.1 hg n,
      cut_bound hsmall (hb v) hv hθ.2 n⟩
    exact hcheap.trans (WithBot.coe_le_coe.mpr (by linarith only [hc]))
  · refine ⟨0,by simp, ?_⟩
    rw [sub_zero]
    refine ((hb v).pow n).mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    unfold blend
    have hc':0 ≤ Gauge.arch v 2 := by unfold Gauge.arch; split <;> norm_num
    linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hθ.2),hc']

lemma menu {H:ColdPrice ℚ} (ho:ArchOnly H) : Menu H := by
  intro X _ s L T ζ h p a hs hL hz hz' hh hcard ha hmean hT hy
  have he:0 ≤ ζ*h/8 := by linarith only [hh]
  refine gap_test ho hs hL (fun x => ?_) (fun v => bound_entries (hT v) he hcard)
    (fun v => ?_) ?_ ?_
    (blend_mean (ha.hasMean.add (hasMean_arch (ζ*h/8)))
      ((hasMean_arch (10*h)).add (hasMean_arch (ζ*h/8))) (ζ/100)) ?_
  · exact (FinPlace.isIntegral_iff _).mpr fun v => by simpa [ga_fin] using hT (.fin v) x
  · obtain ⟨Y,hy₁,hy₂⟩ := hy v
    exact ⟨Y,hy₁,bound_entries hy₂ he hcard⟩
  · constructor <;> linarith only [hz,hz']
  · rw [show ζ/100*((Flat.width s+1)*300/ζ) = 3*(Flat.width s+1) by
      field_simp; ring]
    have hw := H.width_nonneg s hs
    unfold toll
    linarith only [mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 2)) hw,hw]
  · linarith only [mul_le_mul_of_nonneg_left hmean (by linarith only [hz'] : 0 ≤ 1 - ζ/100),
      mul_le_mul_of_nonneg_right hz' (by linarith only [hh] : 0 ≤ ζ*h),hh]

end OAI.ABC.HeightPrice

namespace OAI.ERH
open OAI.Transcendence Tensor Arith
open Filter

public def ColdPrice.height
    {K:Type} [Field K] [NumberField K] (H:ColdPrice K) : Prop :=
  ∀ {X:Type} [Finite X] (L:Layout Plane X) {T:X → K},
    T ≠ 0 → (∀ x,IsIntegral ℤ (T x)) →
    ∀ (s:Finset (FinPlace K)) (a:s → ℝ) {δ:ℝ},0 < δ →
    (∃ᶠ n:ℕ in atTop,
      ∀ v:s, ∃ Z,H.val (L.pow n) Z ≤ ↑((n:ℝ)*(H.real L T - δ)) ∧
        ∀ x,v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n*a v)) →
    0 ≤ (∑ v:s,v.val.place.weight*a v)+Price.arch T

end OAI.ERH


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

variable [Fintype p]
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
public def basisMap (f:n → m) : Matrix m n K := (1:Matrix m m K).submatrix id f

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
variable {r:ℝ}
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

end

section OeisA002587R1BridgeSec

namespace OMA.OeisA002587R1Bridge

private lemma le_largestPrimeFactor {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p) (hdvd : p ∣ m) :
    p ≤ OMA.S_oeis_a002587.largestPrimeFactor m := by
  refine le_csSup ?_ ⟨hp, hdvd⟩
  refine ⟨m, ?_⟩
  rintro q ⟨_, hq⟩
  exact Nat.le_of_dvd hm hq

/-- Elementary Chebyshev/Erdős bound: the product of all primes `≤ n` is at most `4 ^ n`. -/
private lemma prod_primes_le_four_pow :
    ∀ n : ℕ, ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n 3 with hlt | hge
    · interval_cases n
      · simp
      · decide
      · decide
    · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm2 : 2 ≤ m := by omega
        have hn_not_prime : ¬ Nat.Prime n := by
          intro hp
          have h2 : 2 ∣ n := ⟨m, by omega⟩
          have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
          omega
        have hsub : (Finset.Icc 1 n).filter Nat.Prime = (Finset.Icc 1 (n - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            have hne : p ≠ n := fun h => hn_not_prime (h ▸ hp)
            omega
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsub]
        calc ∏ p ∈ (Finset.Icc 1 (n - 1)).filter Nat.Prime, p
            ≤ 4 ^ (n - 1) := ih (n - 1) (by omega)
          _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      · have hm1 : 1 ≤ m := by omega
        have hsplit : (Finset.Icc 1 n).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
            (Finset.Ioc (m + 1) n).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          by_cases hp : Nat.Prime p
          · simp only [hp, and_true]; omega
          · simp only [hp, and_false, or_self]
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) n).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
          omega
        rw [hsplit, Finset.prod_union hdisj]
        have hleft : ∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p ≤ 4 ^ (m + 1) :=
          ih (m + 1) (by omega)
        have hdvd_choose :
            ∏ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p ∣ Nat.choose n m := by
          refine Finset.prod_primes_dvd (Nat.choose n m)
            (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
          intro p hp
          obtain ⟨hmem, hprime⟩ := Finset.mem_filter.mp hp
          obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
          have hfact : Nat.choose n m * (m.factorial * (n - m).factorial) = n.factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
            linarith
          have hp_n : p ∣ n.factorial := hprime.dvd_factorial.mpr hle
          rw [← hfact] at hp_n
          rcases hprime.dvd_mul.mp hp_n with hch | hden
          · exact hch
          · exfalso
            rcases hprime.dvd_mul.mp hden with h1 | h2
            · have := hprime.dvd_factorial.mp h1; omega
            · have := hprime.dvd_factorial.mp h2; omega
        have hchoose_pos : 0 < Nat.choose n m := Nat.choose_pos (by omega)
        have hright_le_choose :
            ∏ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p ≤ Nat.choose n m :=
          Nat.le_of_dvd hchoose_pos hdvd_choose
        have hchoose_sym : Nat.choose n m = Nat.choose n (m + 1) := by
          have hnm : n - m = m + 1 := by omega
          rw [← hnm, Nat.choose_symm (by omega)]
        have hsum_le : Nat.choose n m + Nat.choose n (m + 1) ≤ 2 ^ n := by
          have hsum := Nat.sum_range_choose n
          have hsub2 : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_range]
            omega
          have hle2 := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose n k) hsub2
          rw [Finset.sum_pair (by omega), hsum] at hle2
          exact hle2
        have hchoose_le : Nat.choose n m ≤ 4 ^ m := by
          have h2n : 2 ^ n = 2 * 4 ^ m := by
            rw [hm, pow_succ, pow_mul]; norm_num; ring
          omega
        calc (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) n).filter Nat.Prime, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hleft (hright_le_choose.trans hchoose_le)
          _ = 4 ^ n := by rw [← pow_add]; congr 1; omega

/-- Trivial divisor count bound `n.divisors.card ≤ 2 * (Nat.sqrt n + 1)`. -/
private lemma divisors_card_le_two_sqrt (n : ℕ) (hn : 1 ≤ n) :
    n.divisors.card ≤ 2 * (Nat.sqrt n + 1) := by
  let s := Nat.sqrt n
  let small := n.divisors.filter (fun d => d ≤ s)
  let large := n.divisors.filter (fun d => s < d)
  have hcard : n.divisors.card = small.card + large.card := by
    have hunion : n.divisors = small ∪ large := by
      ext d
      simp only [small, large, Finset.mem_union, Finset.mem_filter]
      by_cases hd : d ∈ n.divisors
      · simp only [hd, true_and, true_iff]; omega
      · simp only [hd, false_and, or_self]
    have hdisj : Disjoint small large := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [small, large, Finset.mem_filter] at h1 h2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsmall : small.card ≤ s + 1 := by
    have hsub : small ⊆ Finset.Icc 0 s := fun d hd => by
      simp only [small, Finset.mem_filter] at hd
      simp [Finset.mem_Icc, hd.2]
    calc small.card ≤ (Finset.Icc 0 s).card := Finset.card_le_card hsub
      _ = s + 1 := by simp
  have hlarge : large.card ≤ s + 1 := by
    have hinj : Set.InjOn (fun d => n / d) (large : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : a ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
      have hb' : b ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hb).1).1
      have ha0 : a ≠ 0 := by
        intro h; rw [h] at ha'; exact (by omega : n ≠ 0) (zero_dvd_iff.mp ha')
      have hdiv_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha') (by omega)
      have h1 : a * (n / a) = n := Nat.mul_div_cancel' ha'
      have h2 : b * (n / b) = n := Nat.mul_div_cancel' hb'
      rw [← hab] at h2
      exact Nat.eq_of_mul_eq_mul_right hdiv_pos (h1.trans h2.symm)
    have himg : large.image (fun d => n / d) ⊆ Finset.Icc 0 s := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hd_gt : s < d := (Finset.mem_filter.mp hd).2
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hy_le : n / d ≤ s := by
        by_contra hgt
        push Not at hgt
        have h1 : (s + 1) * (s + 1) ≤ d * (n / d) := Nat.mul_le_mul hd_gt hgt
        have h2 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
        omega
      simp [Finset.mem_Icc, hy_le]
    calc large.card = (large.image (fun d => n / d)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 0 s).card := Finset.card_le_card himg
      _ = s + 1 := by simp
  omega

/-- Telescoping bound: `∑ j ∈ Finset.Icc 1 M, 1 / ((2*j+1 : ℝ)^2) ≤ 1 / 4`. -/
private lemma sum_inv_odd_sq_le (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 4 := by
  have hterm : ∀ j ∈ Finset.Icc 1 M,
      (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / 4 : ℝ) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hj1r : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have h2j1 : (0 : ℝ) < (2 * (j : ℝ) + 1) ^ 2 := by positivity
    push_cast
    rw [div_sub_div _ _ hjr.ne' hj1r.ne', mul_div_assoc', div_le_div_iff₀ h2j1 (by positivity)]
    nlinarith
  calc ∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.Icc 1 M, (1 / 4 : ℝ) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (1 / 4 : ℝ) * ∑ j ∈ Finset.Icc 1 M, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
    _ = (1 / 4 : ℝ) * (1 / (1 : ℝ) - 1 / ((M + 1 : ℕ) : ℝ)) := by
        congr 1
        have hIcc : Finset.Icc 1 M = (Finset.range M).map ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
          · rintro ⟨y, hy, rfl⟩; omega
        rw [hIcc, Finset.sum_map]
        have htel := Finset.sum_range_sub' (f := fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) M
        simpa [Nat.cast_add, Nat.cast_one] using htel
    _ ≤ 1 / 4 := by
        have hpos : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
        linarith

/-- If `q` is a prime dividing `2^n + 1` with `orderOf (2 : ZMod q) ≠ 2 * n`, then there exists
an odd divisor `k ∣ n` with `3 ≤ k` such that `q ∣ 2^(n / k) + 1`. -/
private lemma imprimitive_dvd_sub {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q)
    (hdvd : q ∣ 2 ^ n + 1) (hne : orderOf (2 : ZMod q) ≠ 2 * n) :
    ∃ k ∈ n.divisors.filter (fun k => 3 ≤ k ∧ k % 2 = 1), q ∣ 2 ^ (n / k) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right heven).mp hdvd
    omega
  have h2n_zero : ((2 ^ n + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have h2n_eq : (2 : ZMod q) ^ n = -1 := by
    push_cast at h2n_zero
    exact eq_neg_of_add_eq_zero_left h2n_zero
  have h2_2n : (2 : ZMod q) ^ (2 * n) = 1 := by
    rw [mul_comm, pow_mul, h2n_eq]; norm_num
  set d := orderOf (2 : ZMod q)
  have hd_dvd : d ∣ 2 * n := orderOf_dvd_of_pow_eq_one h2_2n
  have hd_not_dvd_n : ¬ (d ∣ n) := by
    intro hdn
    have h1 : (2 : ZMod q) ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp hdn
    rw [h2n_eq] at h1
    have h2z : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -h1
      norm_num at this
      exact this
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
    exact hq_ne2 this
  rcases hd_dvd with ⟨k, hk_eq⟩
  have hk_ne0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk_eq; omega
  have hk_ne1 : k ≠ 1 := by intro h; rw [h, mul_one] at hk_eq; exact hne hk_eq.symm
  have hk_odd : k % 2 = 1 := by
    by_contra hnot
    have hk_even : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hk_even with ⟨k', rfl⟩
    have hn_eq : n = d * k' := by
      have h2 : 2 * n = 2 * (d * k') := by linarith
      omega
    exact hd_not_dvd_n ⟨k', hn_eq⟩
  have hk_ge3 : 3 ≤ k := by omega
  have hd_even : 2 ∣ d := by
    have h2dk : 2 ∣ d * k := ⟨n, hk_eq.symm⟩
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2dk with h | h
    · exact h
    · omega
  rcases hd_even with ⟨e, he_eq⟩
  have hn_ek : n = e * k := by
    have h2 : 2 * n = 2 * (e * k) := by rw [hk_eq, he_eq]; ring
    omega
  have hk_dvd_n : k ∣ n := ⟨e, by rw [hn_ek, mul_comm]⟩
  have hnk_eq : n / k = e := by
    rw [hn_ek, Nat.mul_div_cancel _ (by omega)]
  have he_pos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, zero_mul] at hn_ek
    omega
  have h2e_sq : ((2 : ZMod q) ^ e) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← he_eq]
    exact pow_orderOf_eq_one (2 : ZMod q)
  have h2e_ne1 : (2 : ZMod q) ^ e ≠ 1 := by
    intro h1
    have hde : d ∣ e := orderOf_dvd_of_pow_eq_one h1
    have hle : d ≤ e := Nat.le_of_dvd he_pos hde
    omega
  have h2e_neg : (2 : ZMod q) ^ e + 1 = 0 := by
    have hmul : ((2 : ZMod q) ^ e - 1) * ((2 : ZMod q) ^ e + 1) = 0 := by
      linear_combination h2e_sq
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) h2e_ne1
    · exact h2
  refine ⟨k, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk_dvd_n, by omega⟩, hk_ge3, hk_odd⟩, ?_⟩
  rw [hnk_eq]
  exact (ZMod.natCast_eq_zero_iff (2 ^ e + 1) q).mp (by push_cast; exact h2e_neg)

private lemma sum_Icc_one_real (L : ℕ) :
    ((∑ m ∈ Finset.Icc 1 L, m : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
  have hnat : 2 * ∑ m ∈ Finset.Icc 1 L, m = L * (L + 1) := by
    have hIcc : Finset.Icc 1 L = (Finset.range L).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
    rw [hIcc, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have htri := Finset.sum_range_id_mul_two L
    cases L with
    | zero => simp
    | succ l =>
      simp only [Nat.add_sub_cancel] at htri
      nlinarith
  have hr : (2 : ℝ) * ((∑ m ∈ Finset.Icc 1 L, m : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) + 1) := by
    exact_mod_cast hnat
  linarith

private lemma imprimitive_exp_bound (M : ℕ) (hM20000 : 20000 ≤ M) :
    11 * (∑ n ∈ Finset.Ioc M (2 * M),
      ∑ k ∈ n.divisors.filter (fun k => 3 ≤ k ∧ k % 2 = 1), (n / k + 1)) ≤ 7 * M ^ 2 := by
  let I : Finset ℕ := Finset.Ioc M (2 * M)
  have hI_card : I.card = M := by simp [I]; omega
  let oddDiv : ℕ → Finset ℕ := fun n => n.divisors.filter (fun k => 3 ≤ k ∧ k % 2 = 1)
  let E : ℕ := ∑ n ∈ I, ∑ k ∈ oddDiv n, (n / k + 1)
  change 11 * E ≤ 7 * M ^ 2
  have hE_split : E = (∑ n ∈ I, ∑ k ∈ oddDiv n, (n / k)) + (∑ n ∈ I, (oddDiv n).card) := by
    dsimp [E]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard_sum : ∑ n ∈ I, (oddDiv n).card ≤ M * (2 * (Nat.sqrt (2 * M) + 1)) := by
    calc ∑ n ∈ I, (oddDiv n).card
        ≤ ∑ _n ∈ I, 2 * (Nat.sqrt (2 * M) + 1) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
          have hn2M : n ≤ 2 * M := (Finset.mem_Ioc.mp hn).2
          calc (oddDiv n).card ≤ n.divisors.card := Finset.card_filter_le _ _
            _ ≤ 2 * (Nat.sqrt n + 1) := divisors_card_le_two_sqrt n hn1
            _ ≤ 2 * (Nat.sqrt (2 * M) + 1) := by
                have := Nat.sqrt_le_sqrt hn2M; omega
      _ = M * (2 * (Nat.sqrt (2 * M) + 1)) := by rw [Finset.sum_const, hI_card, smul_eq_mul]
  let J := Finset.Icc 1 M
  have hswap : (∑ n ∈ I, ∑ k ∈ oddDiv n, (n / k) : ℕ) ≤
      ∑ j ∈ J, ∑ m ∈ Finset.Icc 1 (2 * M / (2 * j + 1)), m := by
    have hinner : ∑ n ∈ I, ∑ k ∈ oddDiv n, (n / k) =
        ∑ j ∈ J, ∑ n ∈ I.filter (fun n => (2 * j + 1) ∣ n), (n / (2 * j + 1)) := by
      have h1 : ∀ n ∈ I, ∑ k ∈ oddDiv n, (n / k) =
          ∑ j ∈ J, if (2 * j + 1) ∣ n then n / (2 * j + 1) else 0 := by
        intro n hn
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hn2M : n ≤ 2 * M := (Finset.mem_Ioc.mp hn).2
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun k => k / 2) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [oddDiv, Finset.mem_filter, Nat.mem_divisors] at hk
          have hk_le : k ≤ n := Nat.le_of_dvd (by omega) hk.1.1
          have hk_eq : 2 * (k / 2) + 1 = k := by omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          simpa [hk_eq] using hk.1.1
        · intro k1 hk1 k2 hk2 heq
          dsimp only at heq
          have h1' := (Finset.mem_filter.mp hk1).2
          have h2' := (Finset.mem_filter.mp hk2).2
          omega
        · intro j hj
          have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
          have hj_dvd : (2 * j + 1) ∣ n := (Finset.mem_filter.mp hj).2
          refine ⟨2 * j + 1, ?_, by change (2 * j + 1) / 2 = j; omega⟩
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hj_dvd, by omega⟩, by omega, by omega⟩
        · intro k hk
          have hk' := (Finset.mem_filter.mp hk).2
          have hk_eq : 2 * (k / 2) + 1 = k := by omega
          rw [hk_eq]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
    rw [hinner]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    let k := 2 * j + 1
    have hinj : Set.InjOn (fun n => n / k) (I.filter (fun n => k ∣ n) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha_d : k ∣ a := (Finset.mem_filter.mp ha).2
      have hb_d : k ∣ b := (Finset.mem_filter.mp hb).2
      calc a = k * (a / k) := (Nat.mul_div_cancel' ha_d).symm
        _ = k * (b / k) := by rw [hab]
        _ = b := Nat.mul_div_cancel' hb_d
    have hsub : (I.filter (fun n => k ∣ n)).image (fun n => n / k) ⊆ Finset.Icc 1 (2 * M / k) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hnI := (Finset.mem_filter.mp hn).1
      have hnk := (Finset.mem_filter.mp hn).2
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hnI).1; omega
      have hn_le : n ≤ 2 * M := (Finset.mem_Ioc.mp hnI).2
      refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hnk) (by omega),
        Nat.div_le_div_right hn_le⟩
    calc ∑ n ∈ I.filter (fun n => k ∣ n), (n / k)
        = ∑ m ∈ (I.filter (fun n => k ∣ n)).image (fun n => n / k), m := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ m ∈ Finset.Icc 1 (2 * M / k), m := Finset.sum_le_sum_of_subset hsub
  have hlin_sum : ∑ j ∈ J, (2 * M / (2 * j + 1)) ≤ 4 * M * (Nat.sqrt (2 * M) + 1) := by
    have hdiv_count : ∀ j ∈ J, 2 * M / (2 * j + 1) =
        ((Finset.Icc 1 (2 * M)).filter (fun n => (2 * j + 1) ∣ n)).card := by
      intro j _
      let k := 2 * j + 1
      have hk_pos : 0 < k := by dsimp [k]; omega
      have hbij : (Finset.Icc 1 (2 * M)).filter (fun n => k ∣ n) =
          (Finset.Icc 1 (2 * M / k)).image (fun m => k * m) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
          refine ⟨m, ⟨?_, ?_⟩, rfl⟩
          · by_contra hm0; push Not at hm0; interval_cases m; simp at h1
          · exact (Nat.le_div_iff_mul_le hk_pos).mpr (by linarith)
        · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
          refine ⟨⟨Nat.mul_pos hk_pos (by omega), ?_⟩, ⟨m, rfl⟩⟩
          have := (Nat.le_div_iff_mul_le hk_pos).mp h2
          linarith
      change 2 * M / k = ((Finset.Icc 1 (2 * M)).filter (fun n => k ∣ n)).card
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hk_pos h)]
      simp
    have h1 : ∑ j ∈ J, (2 * M / (2 * j + 1)) ≤ ∑ n ∈ Finset.Icc 1 (2 * M), n.divisors.card := by
      calc ∑ j ∈ J, (2 * M / (2 * j + 1))
          = ∑ j ∈ J, ((Finset.Icc 1 (2 * M)).filter (fun n => (2 * j + 1) ∣ n)).card :=
            Finset.sum_congr rfl hdiv_count
        _ = ∑ j ∈ J, ∑ n ∈ Finset.Icc 1 (2 * M), if (2 * j + 1) ∣ n then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_filter]
        _ = ∑ n ∈ Finset.Icc 1 (2 * M), ∑ j ∈ J, if (2 * j + 1) ∣ n then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ n ∈ Finset.Icc 1 (2 * M), n.divisors.card := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            rw [← Finset.card_filter]
            have himg : (J.filter (fun j => (2 * j + 1) ∣ n)).image (fun j => 2 * j + 1) ⊆ n.divisors := by
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
              exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hj).2, by omega⟩
            calc (J.filter (fun j => (2 * j + 1) ∣ n)).card
                = ((J.filter (fun j => (2 * j + 1) ∣ n)).image (fun j => 2 * j + 1)).card :=
                  (Finset.card_image_of_injective _ (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)).symm
              _ ≤ n.divisors.card := Finset.card_le_card himg
    have h2 : ∑ n ∈ Finset.Icc 1 (2 * M), n.divisors.card ≤ 4 * M * (Nat.sqrt (2 * M) + 1) := by
      calc ∑ n ∈ Finset.Icc 1 (2 * M), n.divisors.card
          ≤ ∑ _n ∈ Finset.Icc 1 (2 * M), (2 * (Nat.sqrt (2 * M) + 1)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have h1 := (Finset.mem_Icc.mp hn).1
            have h2 := (Finset.mem_Icc.mp hn).2
            exact (divisors_card_le_two_sqrt n h1).trans (by
              have := Nat.sqrt_le_sqrt h2; omega)
        _ = (2 * M) * (2 * (Nat.sqrt (2 * M) + 1)) := by simp
        _ = 4 * M * (Nat.sqrt (2 * M) + 1) := by ring
    exact h1.trans h2
  have hpart1_r : ((∑ n ∈ I, ∑ k ∈ oddDiv n, (n / k) : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) * ((Nat.sqrt (2 * M) + 1 : ℕ) : ℝ) := by
    have h1 : ((∑ n ∈ I, ∑ k ∈ oddDiv n, (n / k) : ℕ) : ℝ) ≤
        ∑ j ∈ J, ((∑ m ∈ Finset.Icc 1 (2 * M / (2 * j + 1)), m : ℕ) : ℝ) := by
      exact_mod_cast hswap
    have h2 : ∑ j ∈ J, ((∑ m ∈ Finset.Icc 1 (2 * M / (2 * j + 1)), m : ℕ) : ℝ) ≤
        ∑ j ∈ J, (2 * (M : ℝ) ^ 2 * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
          ((2 * M / (2 * j + 1) : ℕ) : ℝ) / 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [sum_Icc_one_real]
      have hL_le : ((2 * M / (2 * j + 1) : ℕ) : ℝ) ≤ (2 * (M : ℝ)) / ((2 * j + 1 : ℕ) : ℝ) := by
        have hkpos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hkpos]
        have : (2 * M / (2 * j + 1)) * (2 * j + 1) ≤ 2 * M := Nat.div_mul_le_self _ _
        exact_mod_cast this
      have hL_sq : ((2 * M / (2 * j + 1) : ℕ) : ℝ) ^ 2 ≤
          4 * (M : ℝ) ^ 2 * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
        have hnonneg : (0 : ℝ) ≤ ((2 * M / (2 * j + 1) : ℕ) : ℝ) := by positivity
        calc ((2 * M / (2 * j + 1) : ℕ) : ℝ) ^ 2
            ≤ ((2 * (M : ℝ)) / ((2 * j + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
          _ = 4 * (M : ℝ) ^ 2 * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by ring
      nlinarith
    have hsum_inv := sum_inv_odd_sq_le M
    have hlin_r : ((∑ j ∈ J, (2 * M / (2 * j + 1)) : ℕ) : ℝ) ≤
        4 * (M : ℝ) * ((Nat.sqrt (2 * M) + 1 : ℕ) : ℝ) := by exact_mod_cast hlin_sum
    calc ((∑ n ∈ I, ∑ k ∈ oddDiv n, (n / k) : ℕ) : ℝ)
        ≤ ∑ j ∈ J, (2 * (M : ℝ) ^ 2 * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
            ((2 * M / (2 * j + 1) : ℕ) : ℝ) / 2) := h1.trans h2
      _ = 2 * (M : ℝ) ^ 2 * (∑ j ∈ J, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
            ((∑ j ∈ J, (2 * M / (2 * j + 1)) : ℕ) : ℝ) / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Nat.cast_sum]
      _ ≤ 2 * (M : ℝ) ^ 2 * (1 / 4) + (4 * (M : ℝ) * ((Nat.sqrt (2 * M) + 1 : ℕ) : ℝ)) / 2 := by
          gcongr
      _ = (1 / 2 : ℝ) * (M : ℝ) ^ 2 + 2 * (M : ℝ) * ((Nat.sqrt (2 * M) + 1 : ℕ) : ℝ) := by ring
  have hsqrt_le : 44 * (Nat.sqrt (2 * M) + 1) ≤ M := by
    have hs : Nat.sqrt (2 * M) * Nat.sqrt (2 * M) ≤ 2 * M := Nat.sqrt_le (2 * M)
    nlinarith
  have hE_r : ((11 * E : ℕ) : ℝ) ≤ ((7 * M ^ 2 : ℕ) : ℝ) := by
    have hsplit_r : (E : ℝ) = ((∑ n ∈ I, ∑ k ∈ oddDiv n, (n / k) : ℕ) : ℝ) +
        ((∑ n ∈ I, (oddDiv n).card : ℕ) : ℝ) := by exact_mod_cast hE_split
    have hcard_r : ((∑ n ∈ I, (oddDiv n).card : ℕ) : ℝ) ≤
        2 * (M : ℝ) * ((Nat.sqrt (2 * M) + 1 : ℕ) : ℝ) := by
      have : ((∑ n ∈ I, (oddDiv n).card : ℕ) : ℝ) ≤
          (M : ℝ) * (2 * ((Nat.sqrt (2 * M) + 1 : ℕ) : ℝ)) := by exact_mod_cast hcard_sum
      linarith
    have hsqrt_r : (44 : ℝ) * ((Nat.sqrt (2 * M) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hsqrt_le
    push_cast
    nlinarith
  exact_mod_cast hE_r

theorem oeis_a002587_of_abc
    (habc : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
        (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) :
    type_of% @OMA.S_oeis_a002587.main := by
  obtain ⟨K, hK, hbound⟩ := habc (1 / 10 : ℝ) (by norm_num)
  refine ⟨1 / 20, by norm_num, fun N => ?_⟩
  by_contra hnone
  push Not at hnone
  let C0 : ℝ := K ^ 10 * (2 : ℝ) ^ 11
  have hC0_pos : 0 < C0 := by positivity
  let M : ℕ := max (max N 20000) (⌈C0⌉₊ + 1)
  have hMN : N ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM20000 : 20000 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMC0 : C0 ≤ (2 : ℝ) ^ M := by
    have h1 : C0 ≤ (⌈C0⌉₊ : ℝ) := Nat.le_ceil C0
    have h2 : ⌈C0⌉₊ ≤ M := le_trans (by omega) (le_max_right _ _)
    have h3 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
    have h12 : (⌈C0⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
    linarith
  let I : Finset ℕ := Finset.Ioc M (2 * M)
  have hI_card : I.card = M := by simp [I]; omega
  let X : ℕ := M ^ 2 / 5
  let A : ℕ → Finset ℕ := fun n =>
    (2 ^ n + 1).primeFactors.filter (fun q => orderOf (2 : ZMod q) = 2 * n)
  let B : ℕ → Finset ℕ := fun n =>
    (2 ^ n + 1).primeFactors.filter (fun q => orderOf (2 : ZMod q) ≠ 2 * n)
  let R : ℕ → ℕ := fun n => ∏ q ∈ (2 ^ n + 1).primeFactors, q
  have hR_split : ∀ n, R n = (∏ q ∈ A n, q) * (∏ q ∈ B n, q) := fun n => by
    simpa [R, A, B] using (Finset.prod_filter_mul_prod_filter_not
      (2 ^ n + 1).primeFactors (fun q => orderOf (2 : ZMod q) = 2 * n) id).symm
  have hstep_abc : ∀ n ∈ I, (2 : ℝ) ^ (10 * n) ≤ C0 * (R n : ℝ) ^ 11 := by
    intro n hn
    have habc_n := hbound 1 (2 ^ n) (2 ^ n + 1) (by omega) (by positivity) (by positivity)
      (by omega) (Nat.coprime_one_left _)
    have hrad_le : ((1 * 2 ^ n * (2 ^ n + 1)).primeFactors.prod id) ≤ 2 * R n := by
      have hne1 : 2 ^ n ≠ 0 := by positivity
      have hne2 : 2 ^ n + 1 ≠ 0 := by positivity
      rw [one_mul, Nat.primeFactors_mul hne1 hne2, Nat.primeFactors_pow _ (by
        have := (Finset.mem_Ioc.mp hn).1; omega), Nat.Prime.primeFactors Nat.prime_two]
      have hsub : ({2} ∪ (2 ^ n + 1).primeFactors).prod id ≤
          ({2} : Finset ℕ).prod id * ((2 ^ n + 1).primeFactors).prod id := by
        by_cases h2m : 2 ∈ (2 ^ n + 1).primeFactors
        · rw [Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr h2m)]
          simp only [Finset.prod_singleton, id_eq]
          exact Nat.le_mul_of_pos_left _ (by norm_num)
        · rw [Finset.prod_union (Finset.disjoint_singleton_left.mpr h2m)]
      simpa [R] using hsub
    have hrad_le_r : (((1 * 2 ^ n * (2 ^ n + 1)).primeFactors.prod id : ℕ) : ℝ) ≤ 2 * (R n : ℝ) := by
      exact_mod_cast hrad_le
    have h2n_le : ((2 : ℝ) ^ n) ≤ K * (2 * (R n : ℝ)) ^ (1 + 1 / 10 : ℝ) := by
      have hlt : (2 : ℝ) ^ n ≤ ((2 ^ n + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc (2 : ℝ) ^ n ≤ ((2 ^ n + 1 : ℕ) : ℝ) := hlt
        _ ≤ K * (((1 * 2 ^ n * (2 ^ n + 1)).primeFactors.prod id : ℕ) : ℝ) ^ (1 + 1 / 10 : ℝ) := habc_n
        _ ≤ K * (2 * (R n : ℝ)) ^ (1 + 1 / 10 : ℝ) := by gcongr
    have hpow10 := pow_le_pow_left₀ (by positivity) h2n_le 10
    have hrpow10 : ((2 * (R n : ℝ)) ^ (1 + 1 / 10 : ℝ)) ^ 10 = (2 * (R n : ℝ)) ^ (11 : ℕ) := by
      rw [← Real.rpow_natCast ((2 * (R n : ℝ)) ^ (1 + 1 / 10 : ℝ)) 10,
          ← Real.rpow_mul (by positivity)]
      norm_num
    calc (2 : ℝ) ^ (10 * n) = ((2 : ℝ) ^ n) ^ 10 := by rw [← pow_mul, mul_comm]
      _ ≤ (K * (2 * (R n : ℝ)) ^ (1 + 1 / 10 : ℝ)) ^ 10 := hpow10
      _ = K ^ 10 * ((2 * (R n : ℝ)) ^ (1 + 1 / 10 : ℝ)) ^ 10 := mul_pow _ _ _
      _ = K ^ 10 * (2 * (R n : ℝ)) ^ 11 := by rw [hrpow10]
      _ = C0 * (R n : ℝ) ^ 11 := by dsimp [C0]; rw [mul_pow]; ring
  have hprod_abc : (2 : ℝ) ^ (10 * ∑ n ∈ I, n) ≤ C0 ^ M * ((∏ n ∈ I, R n : ℕ) : ℝ) ^ 11 := by
    have h1 := Finset.prod_le_prod (s := I)
      (f := fun n => (2 : ℝ) ^ (10 * n)) (g := fun n => C0 * (R n : ℝ) ^ 11)
      (fun _ _ => by positivity) hstep_abc
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib, Finset.prod_const, hI_card,
        Finset.prod_pow, ← Nat.cast_prod] at h1
    simpa [Finset.mul_sum] using h1
  have hsum_I : 15 * M ^ 2 ≤ 10 * ∑ n ∈ I, n := by
    have hI_eq : ∑ n ∈ I, n = ∑ k ∈ Finset.range M, (M + 1 + k) := by
      have hmap : I = (Finset.range M).map (addLeftEmbedding (M + 1)) := by
        ext x
        simp only [I, Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨x - (M + 1), by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hmap, Finset.sum_map]
      rfl
    rw [hI_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have htri : 2 * ∑ k ∈ Finset.range M, k = M * (M - 1) := by
      simpa [mul_comm] using Finset.sum_range_id_mul_two M
    have h2 : 2 * (M * (M + 1) + ∑ k ∈ Finset.range M, k) = 3 * M ^ 2 + M := by
      have : M * (M - 1) + M = M * M := by
        cases M with
        | zero => omega
        | succ m => simp; ring
      nlinarith
    omega
  have hLHS_ge : (2 : ℝ) ^ (15 * M ^ 2) ≤ (2 : ℝ) ^ (10 * ∑ n ∈ I, n) :=
    pow_le_pow_right₀ (by norm_num) hsum_I
  have hA_disj : Set.PairwiseDisjoint (I : Set ℕ) A := by
    intro n1 _ n2 _ hne
    change Disjoint (A n1) (A n2)
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have e1 := (Finset.mem_filter.mp hq1).2
    have e2 := (Finset.mem_filter.mp hq2).2
    omega
  have hA_sub : I.biUnion A ⊆ (Finset.Icc 1 X).filter Nat.Prime := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨n, hn, hqA⟩
    have hq_mem : q ∈ (2 ^ n + 1).primeFactors := (Finset.mem_filter.mp hqA).1
    have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ 2 ^ n + 1 := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_le_lpf : q ≤ OMA.S_oeis_a002587.largestPrimeFactor (2 ^ n + 1) :=
      le_largestPrimeFactor (by positivity) hq_prime hq_dvd
    have hn_ge_N : N ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hn_le_2M : n ≤ 2 * M := (Finset.mem_Ioc.mp hn).2
    have hlt := hnone n hn_ge_N
    have hq_lt : (q : ℝ) < (1 / 20 : ℝ) * (n : ℝ) ^ 2 :=
      lt_of_le_of_lt (by exact_mod_cast hq_le_lpf) hlt
    have hn_r : (n : ℝ) ≤ (2 * M : ℝ) := by exact_mod_cast hn_le_2M
    have hq_lt2 : (q : ℝ) < (1 / 5 : ℝ) * (M : ℝ) ^ 2 := by
      have : (n : ℝ) ^ 2 ≤ (2 * M : ℝ) ^ 2 := by nlinarith
      linarith
    have h5q : 5 * q ≤ M ^ 2 := by
      have h5qr : (5 * q : ℝ) < (M ^ 2 : ℝ) := by linarith
      have : 5 * q < M ^ 2 := by exact_mod_cast h5qr
      omega
    have hq_le_X : q ≤ X := by dsimp [X]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.one_le, hq_le_X⟩, hq_prime⟩
  have hprim_le : ∏ n ∈ I, ∏ q ∈ A n, q ≤ 2 ^ (2 * X) := by
    rw [← Finset.prod_biUnion hA_disj]
    have hle1 : ∏ q ∈ I.biUnion A, q ≤ ∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime, p :=
      Finset.prod_le_prod_of_subset_of_one_le' hA_sub (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
    have hle2 : ∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime, p ≤ 4 ^ X := prod_primes_le_four_pow X
    have h4eq : 4 ^ X = 2 ^ (2 * X) := by rw [pow_mul]; norm_num
    omega
  let oddDiv : ℕ → Finset ℕ := fun n => n.divisors.filter (fun k => 3 ≤ k ∧ k % 2 = 1)
  have hB_le : ∀ n ∈ I, ∏ q ∈ B n, q ≤ 2 ^ (∑ k ∈ oddDiv n, (n / k + 1)) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    let big := ∏ k ∈ oddDiv n, (2 ^ (n / k) + 1)
    have hdvd_big : ∏ q ∈ B n, q ∣ big := by
      refine Finset.prod_primes_dvd big
        (fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).prime) ?_
      intro q hq
      have hq_pf := (Finset.mem_filter.mp hq).1
      have hq_ne := (Finset.mem_filter.mp hq).2
      obtain ⟨k, hk, hqk⟩ := imprimitive_dvd_sub hn1
        (Nat.prime_of_mem_primeFactors hq_pf) (Nat.dvd_of_mem_primeFactors hq_pf) hq_ne
      exact hqk.trans (Finset.dvd_prod_of_mem _ hk)
    have hbig_pos : 0 < big := Finset.prod_pos fun _ _ => by positivity
    have h1 : ∏ q ∈ B n, q ≤ big := Nat.le_of_dvd hbig_pos hdvd_big
    have h2 : big ≤ ∏ k ∈ oddDiv n, 2 ^ (n / k + 1) := by
      refine Finset.prod_le_prod' fun k _ => ?_
      have : 1 ≤ 2 ^ (n / k) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [Finset.prod_pow_eq_pow_sum] at h2
    exact h1.trans h2
  let E : ℕ := ∑ n ∈ I, ∑ k ∈ oddDiv n, (n / k + 1)
  have himprim_le : ∏ n ∈ I, ∏ q ∈ B n, q ≤ 2 ^ E := by
    calc ∏ n ∈ I, ∏ q ∈ B n, q
        ≤ ∏ n ∈ I, 2 ^ (∑ k ∈ oddDiv n, (n / k + 1)) := Finset.prod_le_prod' hB_le
      _ = 2 ^ E := Finset.prod_pow_eq_pow_sum I _ 2
  have hE_bound : 11 * E ≤ 7 * M ^ 2 := imprimitive_exp_bound M hM20000
  have hprod_R_le : ∏ n ∈ I, R n ≤ 2 ^ (2 * X + E) := by
    calc ∏ n ∈ I, R n
        = (∏ n ∈ I, ∏ q ∈ A n, q) * (∏ n ∈ I, ∏ q ∈ B n, q) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun n _ => hR_split n
      _ ≤ 2 ^ (2 * X) * 2 ^ E := Nat.mul_le_mul hprim_le himprim_le
      _ = 2 ^ (2 * X + E) := (pow_add 2 (2 * X) E).symm
  have hRHS_le : C0 ^ M * ((∏ n ∈ I, R n : ℕ) : ℝ) ^ 11 ≤ (2 : ℝ) ^ (13 * M ^ 2) := by
    have h1 : C0 ^ M ≤ (2 : ℝ) ^ (M ^ 2) := by
      calc C0 ^ M ≤ ((2 : ℝ) ^ M) ^ M := pow_le_pow_left₀ hC0_pos.le hMC0 M
        _ = (2 : ℝ) ^ (M ^ 2) := by rw [← pow_mul, sq]
    have h2 : ((∏ n ∈ I, R n : ℕ) : ℝ) ^ 11 ≤ (2 : ℝ) ^ (11 * (2 * X + E)) := by
      have hR_r : ((∏ n ∈ I, R n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * X + E) := by exact_mod_cast hprod_R_le
      calc ((∏ n ∈ I, R n : ℕ) : ℝ) ^ 11
          ≤ ((2 : ℝ) ^ (2 * X + E)) ^ 11 := pow_le_pow_left₀ (by positivity) hR_r 11
        _ = (2 : ℝ) ^ (11 * (2 * X + E)) := by rw [← pow_mul, mul_comm]
    have hexp : M ^ 2 + 11 * (2 * X + E) ≤ 13 * M ^ 2 := by
      have hX : 5 * X ≤ M ^ 2 := Nat.mul_div_le (M ^ 2) 5
      omega
    calc C0 ^ M * ((∏ n ∈ I, R n : ℕ) : ℝ) ^ 11
        ≤ (2 : ℝ) ^ (M ^ 2) * (2 : ℝ) ^ (11 * (2 * X + E)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (M ^ 2 + 11 * (2 * X + E)) := (pow_add 2 _ _).symm
      _ ≤ (2 : ℝ) ^ (13 * M ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
  have hcontra : (2 : ℝ) ^ (15 * M ^ 2) ≤ (2 : ℝ) ^ (13 * M ^ 2) :=
    hLHS_ge.trans (hprod_abc.trans hRHS_le)
  have hlt_exp : 13 * M ^ 2 < 15 * M ^ 2 := by nlinarith
  have hlt_pow : (2 : ℝ) ^ (13 * M ^ 2) < (2 : ℝ) ^ (15 * M ^ 2) :=
    pow_lt_pow_right₀ (by norm_num) hlt_exp
  linarith

end OMA.OeisA002587R1Bridge

end OeisA002587R1BridgeSec

namespace OMA.R_oeis_a002587_R1

/-- Existence of a cold height price on `ℚ` together with the ABC stack bound and price jump. -/
def H1 : Prop :=
  (∃ H : OAI.ERH.ColdPrice ℚ, OAI.ABC.HeightPrice.Menu H ∧ OAI.ABC.Cost.Recovery H) ∧
  OAI.ABC.Cost.BoundSpec ∧
  OAI.ABC.Cost.PriceJump

/-- The ABC conjecture (weak-inequality form) deduced from the rational height-price estimate. -/
def H2 : Prop :=
  ((∃ H : OAI.ERH.ColdPrice ℚ, OAI.ABC.HeightPrice.Menu H ∧ OAI.ABC.Cost.Recovery H) ∧
   OAI.ABC.Cost.BoundSpec ∧
   OAI.ABC.Cost.PriceJump) →
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

/-- Combining the rational height-price estimate (`H1`), the ABC deduction (`H2`), and an
elementary primitive/imprimitive prime-factor accounting over dyadic intervals closes
`oeis-a002587` (`P(2^n + 1) ≥ n^2 / 20` infinitely often). -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002587.main := by
  intro h1 h2
  exact OMA.OeisA002587R1Bridge.oeis_a002587_of_abc (h2 h1)

end OMA.R_oeis_a002587_R1
