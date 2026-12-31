import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-!
由矩形并集的距离能量界导出双向边集。基于 Liam Price 的 Planar89，Apache-2.0。
https://github.com/Leeham06972452/erdos-89
-/
section
open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate
def Erdos89.ListBound : Prop :=
  let L (n:ℕ):=log (2*(n:ℝ));let y (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (t:ℝ):=let d:ℝ:=Module.finrank ℚ K;let H:=exp (3*t);(∀ z∈K,conj z∈K)∧(∃ z∈K,conj z≠z)∧d≤ t^3∧2≤ P.card∧exp (1000000000000*t)≤ L P.card∧(distinctDistances P:ℝ)*√(L P.card)/P.card≤1∧log |(discr K:ℝ)|≤ H∧(∀ x∈P,∃ m:ℕ,0< m∧(m:ℝ)≤ exp H∧IsIntegral ℤ ((m:ℂ)*x))∧∀ x∈P,∃ z:K,(z:ℂ)=x∧∀ σ:K→+*ℂ,‖σ z‖≤ exp (H+L P.card/d);∀ b:ℝ,0< b→∃ d:ℝ,0< d∧∀ᶠ t:ℝ in atTop,∀(P:Finset ℂ)(K:Subfield ℂ)[NumberField K],y P K t→ let R:=ℝ;let S:=ℂ × ℂ;let D:=Finset ℂ;let T:=Finset S;let e:=exp;let n:R:=P.card;let L:=IsDedekindDomain.HeightOneSpectrum (𝓞 K);let p (i:L):R:=ringChar (IsLocalRing.ResidueField (i.valuation K).valuationSubring);let u (z:ℂ):K:=if h:z∈K then ⟨z,h⟩ else 0;let f (s:S) (i:L):=i.valuation K (u (1*s.2+0)-u (1*s.1+0));∀ E⊆P.offDiag,∀ w:R,0< w→ let g (w r:R):=∀ U⊆P,∀ A⊆E,let m:R:=U.card;(A⊆U ×ˢ U→(A.card:R)≤ w*m*(m+n/r))∧((∀ s∈A,s.1∈U∨s.2∈U)→(A.card:R)≤2*w*n*(m+n/r));g (2*w) (e (e (100*t)/3))→ g (2*e 13*e (20*t)*w) (e (e (110*t)))→∀ I:Finset L,(I.card:R)≤ e (e (200*t))→(∀ i∈I,p i≤ e (e (100*t)))→(∀ i∈I,((E.image fun s=> f s i).card:R)≤ e (120*t))→∃ A⊆E,((E\A).card:R)≤ e (-d*t)*w*n^2∧∀ B⊆A,∀ x:R,(∀ s∈B,dist s.1 s.2=x)→((B.image fun s (i:I)=> f s i).card:R)≤ e (e (b*t))
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
variable {α β: Type*} [DecidableEq β]
-- Comparisons
def comparisons (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2
lemma mem_comparisons {S : Finset α} {f : α → β} {z : α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2 := by
  simp only [comparisons, mem_filter, mem_product, and_assoc]
lemma comparisons_fiber (S : Finset α) (f : α → β) (b : β) :
    ((comparisons S f).filter fun z => f z.1 = b) =
      (S.filter (fun x => f x = b)) ×ˢ (S.filter (fun x => f x = b)) := by
  ext z
  simp only [mem_filter,mem_comparisons,mem_product]
  exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩ => ⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
    fun ⟨⟨hx,h⟩,hy,h'⟩ => ⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
lemma comparisons_card {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    (comparisons S f).card = ∑ b ∈ B, (S.filter fun x => f x = b).card ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := B)
    (s := comparisons S f) (fun z hz => h z.1 (mem_comparisons.mp hz).1)]
  exact sum_congr rfl fun b _ => by rw [comparisons_fiber, card_product, sq]
lemma comparisons_cs {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    S.card ^ 2 ≤ B.card * (comparisons S f).card := by
  rw [comparisons_card h, card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) h]
  exact sq_sum_le_card_mul_sum_sq
section Distances
variable {X: Type*} [MetricSpace X]
def lengthOf (p : X × X) : ℝ := dist p.1 p.2
end Distances
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89
-- Motions
abbrev Segment := ℂ × ℂ
abbrev Comparison := Segment × Segment
def vec (p : Segment) : ℂ := p.2 - p.1
@[simp] theorem norm_vec (p : Segment) : ‖vec p‖ = lengthOf p :=
  (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
lemma vec_ne_zero {P : Finset ℂ} {p : Segment} (hp : p ∈ P.offDiag) : vec p ≠ 0 :=
  sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm
structure Motion where
  u : ℂ
  v : ℂ
  deriving DecidableEq
namespace Motion
def act (g : Motion) (z : ℂ) : ℂ := g.u * z + g.v
def ofPair (z : Comparison) : Motion :=
  ⟨vec z.2 / vec z.1, z.2.1 - (vec z.2 / vec z.1) * z.1.1⟩
lemma unit {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    ‖(ofPair z).u‖ = 1 := by
  obtain ⟨h₁,h₂,e⟩ := mem_comparisons.mp h
  have hp : lengthOf z.1 ≠ 0 := by rw [← norm_vec]; exact norm_ne_zero_iff.mpr (vec_ne_zero h₁)
  change ‖vec z.2 / vec z.1‖ = 1
  rw [norm_div, norm_vec, norm_vec, ← e, div_self hp]
end Motion
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
-- Sparse
def matchesOf (E : Finset Segment) (g : Motion) := E.filter fun a => g.act a.1 = a.2
def pop (E : Finset Segment) (g : Motion) : ℝ := (matchesOf E g).card
def SparseCount (C : ℝ) : Prop :=
  ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P, ∀ (G : Finset Motion) (t N : ℝ),
    2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.u‖ = 1) → (∀ g ∈ G, t ≤ pop E g) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card
lemma sparse_of_pairs (h :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) : ∃ C : ℝ, 1 ≤ C ∧ SparseCount C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro P E hE G t N ht hn hp he hu hg
  let f (g : Motion) := (g.u,g.v)
  have inj : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ e
    cases (Prod.mk.inj e).1
    cases (Prod.mk.inj e).2
    rfl
  rw [← card_image_of_injective G inj]
  apply h P E hE _ t N ht hn hp he
  · intro g hmem
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hmem
    exact hu a ha
  intro g hmem
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hmem
  exact hg a ha
end Erdos89.Motion
end
end
section
noncomputable section
open Filter Finset Real NumberField
open scoped Classical ComplexConjugate nonZeroDivisors
namespace Erdos89
-- Boxes
def L (n : ℕ) : ℝ := Real.log (2 * (n : ℝ))
def ratio (P : Finset ℂ) : ℝ :=
  (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
structure StableField where
  K : Subfield ℂ
  [nf : NumberField K]
  stable : ∀ z ∈ K, conj z ∈ K
instance (F : StableField) : NumberField F.K := F.nf
def StableField.degree (F : StableField) : ℕ := Module.finrank ℚ F.K
structure Realization (P : Finset ℂ) (F : StableField) where
  u : ℂ
  v : ℂ
  hu : u ≠ 0
  image : ∀ z ∈ P, u * z + v ∈ F.K
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i: Bool} {x: ℂ}
-- StripCut
def twist (i : Bool) (x : ℂ) := if i then conj x else x
end Erdos89.Spin
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
-- MotionCosts
abbrev all (P : Finset ℂ) := comparisons P.offDiag lengthOf
end Erdos89.Motion
end
end
section
noncomputable section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace Erdos89
-- Asymptotics
lemma L_pos {n : ℕ} (hn : 1 ≤ n) : 0 < L n := by
  apply Real.log_pos
  have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
variable {α β: Type*} [DecidableEq β]
-- LabelWeights
def freq (A : Finset α) (f : α → β) (y : β) : ℝ := (A.filter fun x => f x = y).card
lemma freq_sum {A : Finset α} {B : Finset β} {f : α → β}
    (h : ∀ x ∈ A, f x ∈ B) : ∑ y ∈ B, freq A f y = (A.card:ℝ) := by
  unfold freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise h]
end Erdos89
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {x y: ℂ}
namespace Beat
variable {α β: Type*} {A: Finset α} {T: Finset β}
-- RoundTone
lemma norm_sum_sq (A : Finset α) (f : α → ℂ) :
    ((‖∑ x ∈ A, f x‖^2:ℝ):ℂ) = ∑ x ∈ A, ∑ y ∈ A, f x * conj (f y) := by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
lemma gram_sum (A : Finset α) (T : Finset β) (f : β → α → ℂ) (d : α → ℂ) :
    ((∑ i ∈ T, ‖∑ x ∈ A, d x * f i x‖^2:ℝ):ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, d x * conj (d y) * (∑ i ∈ T, f i x * conj (f i y)) := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_sum_sq]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y hy => by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [map_mul]; ring
end Beat
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {s: ℝ} {x y: ℂ}
section Image
variable {α β: Type*} [DecidableEq β] {T: Finset α} {f: α → β} {b c: ℝ}
-- MotionMean
lemma occupancy (hf : ((T.image f).card:ℝ) ≤ b) (hc : 0 ≤ c)
    (h : ∀ x ∈ T, ((T.filter fun y => f y = f x).card:ℝ) ≤ c) :
    (T.card:ℝ) ≤ b*c := by
  have he := card_eq_sum_card_fiberwise (s:=T) (t:=T.image f) (f:=f)
    (fun x hx => mem_image_of_mem _ hx)
  rw [he,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hf hc)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h x hx
end Image
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {a: ℝ} {x y: ℂ}
variable {g h: Motion}
variable {M: ℝ}
section Generic
variable {α β γ: Type*} [DecidableEq β] [DecidableEq γ] {T: Finset α} {f: α → β} {d M: ℝ}
-- RegularStamps
lemma count_by {I : Finset β} (h : ∀ x ∈ T, f x ∈ I) (hi : (I.card:ℝ) ≤ d)
    (hm : 0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → (B.card:ℝ) ≤ M) :
    (T.card:ℝ) ≤ d*M := by
  have he : T.image f ⊆ I := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact h x hx
  exact occupancy ((Nat.cast_le.mpr (card_le_card he)).trans hi) hm fun x _ =>
    ht _ (filter_subset ..) (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
lemma image_by (g : α → γ) (h : ((T.image f).card:ℝ) ≤ d) (hm : 0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → ((B.image g).card:ℝ) ≤ M) :
    ((T.image g).card:ℝ) ≤ d*M := by
  obtain ⟨U,hu,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=g) (T : Set α) (T.image g)
    (fun _ h => by simpa using h)
  rw [← he,card_image_iff.mpr hi]
  refine count_by (f:=f) (fun x hx => mem_image_of_mem _ (hu hx)) h hm fun B hb hs => ?_
  rw [← card_image_iff.mpr (hi.mono hb)]
  exact ht _ (fun _ h => hu (hb h)) hs
end Generic
end Erdos89.Spatial
end
end
section
noncomputable section
open Real
namespace Erdos89
-- Cap
structure Cap (x a : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ exp a
namespace Cap
variable {x y a b: ℝ}
lemma mono (h : Cap x a) (ha : a ≤ b) : Cap x b := ⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
abbrev _root_.pCa := @Erdos89.Cap.mono
lemma lt (h : Cap x a) (ha : a < b) : x < exp b := h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc := @Erdos89.Cap.lt
lemma out (h : Cap x a) (ha : a ≤ b) : x ≤ exp b := (h.mono ha).le
abbrev _root_.pCb := @Erdos89.Cap.out
lemma unit (x : ℝ) : Cap (exp x) x := ⟨(exp_pos x).le,le_rfl⟩
abbrev _root_.pCe := @Erdos89.Cap.unit
lemma one : Cap 1 0 := ⟨zero_le_one,by simp⟩
abbrev _root_.pCd := @Erdos89.Cap.one
lemma small (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap x 100 := by
  refine ⟨hx,hx'.trans ?_⟩
  calc
    (10:ℝ)^24 ≤ 2^100 := by norm_num
    _ ≤ exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9]) _
    _ = exp 100 := by rw [← Real.exp_nat_mul];norm_num
abbrev _root_.pCm := @Erdos89.Cap.small
lemma mul (hx : Cap x a) (hy : Cap y b) : Cap (x*y) (a+b) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg, (mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
    (exp_add _ _).symm⟩
abbrev _root_.pCj := @Erdos89.Cap.mul
lemma pow (hx : Cap x a) (n : ℕ) : Cap (x^n) (n*a) :=
  ⟨pow_nonneg hx.nonneg _, (pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
abbrev _root_.pCi := @Erdos89.Cap.pow
lemma neg (a : ℝ) : Cap (exp a)⁻¹ (-a) := by rw [← exp_neg];exact unit _
abbrev _root_.pCf := @Erdos89.Cap.neg
lemma div (hx : Cap x a) (b : ℝ) : Cap (x / exp b) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul (neg b)
abbrev _root_.pCg := @Erdos89.Cap.div
lemma div_pow (hx : Cap x a) (b : ℝ) (n : ℕ) : Cap (x / exp b ^ n) (a-n*b) := by
  rw [← Real.exp_nat_mul]
  exact hx.div _
abbrev _root_.pCh := @Erdos89.Cap.div_pow
lemma sqrt (hx : Cap x a) : Cap (√x) (a/2) :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk := @Erdos89.Cap.sqrt
lemma add (hx : Cap x a) (hy : Cap y b) : Cap (x+y) (max a b+1) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  apply (add_le_add (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
  rw [← mul_two,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
abbrev _root_.pCl := @Erdos89.Cap.add
end Cap
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
-- Progression
def interval (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem interval_card (m : ℕ) : (interval m).card = 2*m+1 := by
  rw [interval,Int.card_Icc]
  omega
end Erdos89.Additive
end
end
section
noncomputable section
open Finset NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace Erdos89
-- Balancing
lemma StableField.degree_pos (F : StableField) : 0 < F.degree := Module.finrank_pos
section
variable {K: Type} [Field K] [NumberField K]
lemma radius_product (R : (K →+* ℂ) → ℝ)
    (paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) :
    ∏ w : InfinitePlace K, R w.embedding ^ w.mult = ∏ σ, R σ := by
  have he (σ : K →+* ℂ) : R (InfinitePlace.mk σ).embedding = R σ := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
        with h|h
    · rw [h]
    · exact paired _ _ fun z => congrArg (fun f => f z) h.symm
  have hm : ∀ σ ∈ (univ : Finset (K →+* ℂ)), InfinitePlace.mk σ ∈ univ :=
    fun _ _ => mem_univ _
  simpa only [prod_const,InfinitePlace.card_filter_mk_eq,he] using
    prod_fiberwise_of_maps_to' hm (fun w => R w.embedding)
end
end Erdos89
end
end
section
noncomputable section
open Finset Filter NumberField
open scoped Classical nonZeroDivisors
namespace Erdos89
-- Integral
def StableField.evalC (F : StableField) : 𝓞 F.K →+* ℂ :=
  F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma StableField.evalC_injective (F : StableField) : Function.Injective F.evalC :=
  F.K.subtype.injective.comp NumberField.RingOfIntegers.coe_injective
end Erdos89
end
end
section
noncomputable section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
variable {K: Type} [Field K] [NumberField K]
-- Packing
def emb (σ : K →+* ℂ) : 𝓞 K →+* ℂ := σ.comp (algebraMap (𝓞 K) K)
lemma finite_box (K : Type) [Field K] [NumberField K] (R : ℝ) :
    {x : 𝓞 K | ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R}.Finite := by
  refine Set.Finite.of_injOn (f := algebraMap (𝓞 K) K) ?_
    RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ R)
  exact fun x hx => ⟨RingOfIntegers.isIntegral_coe x,hx⟩
def box (K : Type) [Field K] [NumberField K] (R : ℝ) : Finset (𝓞 K) :=
  (finite_box K R).toFinset
@[simp] theorem mem_box {R : ℝ} {x : 𝓞 K} :
    x ∈ box K R ↔ ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R :=
  Set.Finite.mem_toFinset _
lemma sub_box {x y : 𝓞 K} {R S : ℝ} (hx : x ∈ box K R) (hy : y ∈ box K S) :
    x-y ∈ box K (R+S) := by
  refine mem_box.mpr fun σ => ?_
  rw [map_sub]
  exact (norm_sub_le ..).trans (add_le_add (mem_box.mp hx σ) (mem_box.mp hy σ))
lemma reduction_injective {A : Finset (𝓞 K)} {R : ℝ} (h : A ⊆ box K R)
    {m : ℕ} (hm : 2*R < (m : ℝ)) :
    Set.InjOn (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 K)})) (A : Set (𝓞 K)) := by
  intro x hx y hy e
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  by_cases h0 : v = 0
  · exact sub_eq_zero.mp (by simpa [h0] using hv)
  obtain ⟨σ,hσ⟩ : ∃ σ : K →+* ℂ, 1 ≤ ‖emb σ v‖ := exists_conjugate_one_le_norm h0
  have hxy := mem_box.mp (sub_box (h hx) (h hy)) σ
  rw [hv,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hxy
  have := le_mul_of_one_le_right (Nat.cast_nonneg m : (0:ℝ) ≤ m) hσ
  linarith
lemma card_box_nat {R : ℝ} (K : Type) [Field K] [NumberField K]
    {m : ℕ} (hm : 2*R < (m : ℝ)) (hpos : m ≠ 0) :
    (box K R).card ≤ m ^ Module.finrank ℚ K := by
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have hc : Nat.card (𝓞 K ⧸ I) = m ^ Module.finrank ℚ K := by
    change Ideal.absNorm I = _
    unfold I
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero _ hpos)
  have hi := reduction_injective (K := K) (A := box K R) (Subset.refl _) hm
  have hcard := Nat.card_le_card_of_injective
    (fun x : ↥(box K R) => Ideal.Quotient.mk I x) (fun x y he =>
      Subtype.ext (hi x.property y.property he))
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
  exact hcard
lemma card_box (K : Type) [Field K] [NumberField K] {R : ℝ} (hr : 0 ≤ R) :
    ((box K R).card : ℝ) ≤ (2*R+1)^Module.finrank ℚ K := by
  have hm : 2*R < (↑(⌊2*R⌋₊ + 1) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
  apply le_trans (Nat.cast_le.mpr (card_box_nat K hm (Nat.succ_ne_zero _)))
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0 ≤ 2*R by positivity)]) _
end Erdos89.Lattice
end
end
section
noncomputable section
open Finset NumberField IsDedekindDomain
open scoped Classical
namespace Erdos89.Lattice
variable {K: Type} [Field K] [NumberField K]
-- SmallReps
abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
end Erdos89.Lattice
end
end
section
noncomputable section
open Finset NumberField IsDedekindDomain Filter
open scoped Classical nonZeroDivisors Topology
namespace Erdos89.Lattice
-- IdealCount
abbrev NZ (K : Type) [Field K] [NumberField K] := ↥(Ideal (𝓞 K))⁰
variable {K: Type} [Field K] [NumberField K]
def sizeI (I : NZ K) : ℝ := Ideal.absNorm (I : Ideal (𝓞 K))
lemma one_le_sizeI (I : NZ K) : 1 ≤ sizeI I := by
  unfold sizeI
  exact_mod_cast (show 1 ≤ Ideal.absNorm I.val from Ideal.absNorm_pos_of_nonZeroDivisors I)
lemma sizeI_pos (I : NZ K) : 0 < sizeI I := one_pos.trans_le (one_le_sizeI I)
@[simp] theorem sizeI_one (K : Type) [Field K] [NumberField K] :
    sizeI (1 : NZ K) = 1 := by simp [sizeI]
lemma sizeI_mul (I J : NZ K) : sizeI (I*J) = sizeI I * sizeI J := by
  simp only [sizeI,Submonoid.coe_mul,map_mul,Nat.cast_mul]
lemma finite_ideals (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {I : NZ K | sizeI I ≤ X}.Finite := by
  apply (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌈X⌉₊).subset
  intro I hI
  exact Nat.cast_le (α := ℝ) |>.mp ((show sizeI I ≤ X from hI).trans (Nat.le_ceil _))
def primeSize (p : Place K) : ℝ := Ideal.absNorm p.asIdeal
lemma one_lt_primeSize (p : Place K) : 1 < primeSize p := by
  unfold primeSize
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
lemma two_le_primeSize (p : Place K) : 2 ≤ primeSize p := by
  unfold primeSize
  exact_mod_cast (show 2 ≤ Ideal.absNorm p.asIdeal from
    NumberField.HeightOneSpectrum.one_lt_absNorm p)
lemma primeSize_pos (p : Place K) : 0 < primeSize p := one_pos.trans (one_lt_primeSize p)
def primeNZ (p : Place K) : NZ K := ⟨p.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩
end Erdos89.Lattice
end
end
section
noncomputable section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
variable {K: Type} [Field K] [NumberField K]
-- PrimeLog
lemma primeNZ_inj : Function.Injective (@primeNZ K _ _) := by
  intro p q h
  exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
lemma finite_places (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {p : Place K | primeSize p ≤ X}.Finite :=
  (finite_ideals K X).preimage primeNZ_inj.injOn
def places (K : Type) [Field K] [NumberField K] (X : ℝ) := (finite_places K X).toFinset
@[simp] theorem mem_places {X : ℝ} {p : Place K} : p ∈ places K X ↔ primeSize p ≤ X :=
  Set.Finite.mem_toFinset _
lemma sum_log_primes_dvd (I : NZ K) (B : Finset (Place K)) :
    (∑ p ∈ B with p.asIdeal ∣ I.val, Real.log (primeSize p)) ≤ Real.log (sizeI I) := by
  let S := B.filter (fun p => p.asIdeal ∣ I.val)
  have hd : (∏ p ∈ S, p.asIdeal) ∣ I.val :=
    prod_dvd_of_coprime (fun p _ q _ hpq => p.isCoprime_of_ne q hpq)
      (fun _ h => (mem_filter.mp h).2)
  have he := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (map_dvd Ideal.absNorm hd)
  have hh : (∏ p ∈ S, primeSize p) ≤ sizeI I := by
    rw [map_prod] at he
    unfold primeSize sizeI
    exact_mod_cast he
  rw [← Real.log_prod (fun p _ => (primeSize_pos p).ne')]
  exact Real.log_le_log (prod_pos fun p _ => primeSize_pos p) hh
end Erdos89.Lattice
end
end
section
noncomputable section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
variable {K: Type} [Field K] [NumberField K]
-- Exchange
structure Exchange (K : Type) [Field K] [NumberField K] where
  act : Place K → Place K
  inv : Function.Involutive act
  size : ∀ p, primeSize (act p) = primeSize p
open Filter
end Erdos89.Lattice
end
end
section
noncomputable section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
variable {K: Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
-- Principal
def principal (v : 𝓞 K) : Ideal (𝓞 K) := Ideal.span {v}
omit [NumberField K] in
@[simp] theorem principal_ne {v : 𝓞 K} : principal v ≠ 0 ↔ v ≠ 0 :=
  not_congr Ideal.span_singleton_eq_bot
lemma integral_norm (v : 𝓞 K) :
    (Ideal.absNorm (principal v) : ℝ) = ∏ σ : K →+* ℂ, ‖emb σ v‖ := by
  have he : (Algebra.norm ℚ) (v:K) = algebraMap ℤ ℚ ((Algebra.norm ℤ) v) :=
    Algebra.norm_localization (Rₘ := ℚ) (Sₘ := K) ℤ ℤ⁰ v
  rw [principal,Ideal.absNorm_span_singleton,← radius_product]
  · have h : ∀ w : InfinitePlace K, ‖emb w.embedding v‖ = w v :=
      fun w => InfinitePlace.norm_embedding_eq w _
    simp_rw [h]
    rw [InfinitePlace.prod_eq_abs_norm,he]
    simp
  · intro σ τ h
    change ‖σ v‖ = ‖τ v‖
    rw [h]
    simp
lemma principal_bound {R : ℝ} {v : 𝓞 K} (h : v ∈ box K R) :
    (Ideal.absNorm (principal v) : ℝ) ≤ R ^ Module.finrank ℚ K := by
  rw [integral_norm]
  apply (prod_le_prod (fun σ _ => norm_nonneg _) (fun σ _ => mem_box.mp h σ)).trans_eq
  rw [prod_const,card_univ,Embeddings.card]
end Erdos89.Lattice
end
end
section
noncomputable section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
variable {K: Type} [Field K] [NumberField K]
-- Conjugation
lemma map_size (f : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.map f I) = Ideal.absNorm I :=
  Nat.card_congr (Ideal.quotientEquiv I (Ideal.map f I) f rfl).symm.toEquiv
def mapped (f : 𝓞 K ≃+* 𝓞 K) (p : Place K) : Place K where
  asIdeal := Ideal.map f p.asIdeal
  isPrime := by
    have := p.isPrime
    exact Ideal.map_isPrime_of_equiv f
  ne_bot := fun h => p.ne_bot ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)
lemma mapped_twice {f : 𝓞 K ≃+* 𝓞 K} (hf : Function.Involutive f) :
    Function.Involutive (mapped f) := by
  have h : f.toRingHom.comp f.toRingHom = RingHom.id _ := RingHom.ext fun x => hf x
  intro p
  apply IsDedekindDomain.HeightOneSpectrum.ext
  change Ideal.map f.toRingHom (Ideal.map f.toRingHom p.asIdeal) = _
  rw [Ideal.map_map,h,Ideal.map_id]
def ord (p : Place K) (I : Ideal (𝓞 K)) := multiplicity p.asIdeal I
lemma ord_ge (p : Place K) {I : Ideal (𝓞 K)} (hi : I ≠ 0) {m : ℕ} :
    m ≤ ord p I ↔ p.asIdeal ^ m ∣ I :=
  (FiniteMultiplicity.of_prime_left p.prime hi).pow_dvd_iff_le_multiplicity.symm
lemma ord_mul (p : Place K) {I J : Ideal (𝓞 K)} (hi : I ≠ 0) (hj : J ≠ 0) :
    ord p (I*J) = ord p I + ord p J :=
  multiplicity_mul p.prime (FiniteMultiplicity.of_prime_left p.prime (mul_ne_zero hi hj))
lemma ord_span_map (f : 𝓞 K ≃+* 𝓞 K) (p : Place K) {v : 𝓞 K} (hv : v ≠ 0) :
    ord (mapped f p) (principal (f v)) = ord p (principal v) := by
  have hfv := f.map_ne_zero_iff.mpr hv
  have h (m : ℕ) : m ≤ ord (mapped f p) (principal (f v)) ↔ m ≤ ord p (principal v) := by
    rw [ord_ge _ (principal_ne.mpr hfv),ord_ge _ (principal_ne.mpr hv),
      principal,principal,Ideal.dvd_span_singleton,Ideal.dvd_span_singleton]
    change f v ∈ Ideal.map f p.asIdeal ^ m ↔ _
    rw [← Ideal.map_pow,Ideal.mem_map_iff_of_surjective f f.surjective]
    simp only [f.injective.eq_iff,exists_eq_right]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
end Erdos89.Lattice
open Erdos89.Lattice
namespace Erdos89.StableField
variable (F: StableField)
def conjHom : F.K →+* F.K := (starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
  (fun z => F.stable z z.property)
lemma conjHom_inv : Function.Involutive F.conjHom := by
  intro z
  exact Subtype.ext (Complex.conj_conj (z : ℂ))
def flip : 𝓞 F.K ≃+* 𝓞 F.K := RingOfIntegers.mapRingEquiv
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective)
@[simp] theorem eval_flip (v : 𝓞 F.K) : F.evalC (F.flip v) = starRingEnd ℂ (F.evalC v) := rfl
lemma flip_inv : Function.Involutive F.flip := by
  intro v
  apply F.evalC_injective
  rw [eval_flip,eval_flip,Complex.conj_conj]
def mirror : Exchange F.K where
  act := mapped F.flip
  inv := mapped_twice F.flip_inv
  size p := congrArg Nat.cast (map_size F.flip p.asIdeal)
end Erdos89.StableField
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {v: Place 𝕜} {x: 𝕜}
-- LocalDigits
abbrev val (v : Place 𝕜) := v.valuation 𝕜
abbrev O (v : Place 𝕜) := (val v).valuationSubring
abbrev Res (v : Place 𝕜) := IsLocalRing.ResidueField (O v)
lemma integer (v : Place 𝕜) (x : 𝓞 𝕜) : val v (algebraMap _ 𝕜 x) ≤ 1 :=
  (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)
def inc (v : Place 𝕜) : 𝓞 𝕜 →+* O v :=
  (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x => integer v x)
lemma residue_eq {a b : O v} :
    IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ val v ((a:𝕜)-b) < 1 := by
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
  rfl
def reduce (v : Place 𝕜) : (𝓞 𝕜 ⧸ v.asIdeal) →+* Res v :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue (O v)).comp (inc v)) (by
    intro a ha
    rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
      Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
    exact (v.valuation_lt_one_iff_mem a).mpr ha)
lemma onto (v : Place 𝕜) : Function.Surjective (reduce v) := by
  intro r
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective r
  have ha : val v a ≤ 1 := a.property
  obtain ⟨x,hx⟩ := v.exists_valuation_sub_lt_of_integer ha 1
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  change IsLocalRing.residue _ (inc v x) = IsLocalRing.residue _ a
  rw [residue_eq]
  exact hx
lemma card_res (v : Place 𝕜) : Nat.card (Res v) = Ideal.absNorm v.asIdeal := by
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective, onto v⟩).symm
instance resFinite (v : Place 𝕜) : Finite (Res v) :=
  Nat.finite_of_card_ne_zero (by rw [card_res]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
abbrev prime (v : Place 𝕜) := ringChar (Res v)
lemma natPrime (v : Place 𝕜) : Nat.Prime (prime v) :=
  CharP.char_is_prime (Res v) _
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {v: Place 𝕜} {x y u: 𝕜}
open Spin
variable {P: Finset ℂ} {F: StableField} {b: Bool} {x y: ℂ} {z: Comparison}
-- PairReading
structure Axis (P : Finset ℂ) (F : StableField) (b : Bool) where
  atPt : ℂ → F.K
  ratio : ℂ
  nz : ratio ≠ 0
  sub : ∀ x ∈ P, ∀ y ∈ P, ((atPt x - atPt y : F.K) : ℂ) = ratio * twist b (x-y)
def asField (F : StableField) (z : ℂ) : F.K := if h : z ∈ F.K then ⟨z,h⟩ else 0
lemma asField_coe (h : x ∈ F.K) : ((asField F x : F.K) : ℂ) = x := by
  rw [asField,dif_pos h]
namespace Axis
variable (X: Axis P F b)
def original (a : Realization P F) (b : Bool) : Axis P F b where
  atPt x := asField F (twist b (a.u*x+a.v))
  ratio := twist b a.u
  nz := by cases b <;> simp [twist,a.hu]
  sub := by
    intro x hx y hy
    have hh (t) (ht : t ∈ P) : twist b (a.u*t+a.v) ∈ F.K := by
      cases b
      · exact a.image t ht
      · exact F.stable _ (a.image t ht)
    change (asField F _ : ℂ) - (asField F _ : ℂ) = _
    rw [asField_coe (hh _ hx),asField_coe (hh _ hy)]
    cases b <;> simp [twist] <;> ring
def delta (s : Segment) := X.atPt s.2 - X.atPt s.1
end Axis
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Spin Motion
open scoped ComplexConjugate
variable {A: Finset ℂ} {h: Motion}
-- ListCharge
lemma sum_cover {α β : Type*} {A : Finset α} {I : Finset β} (q : α → β → Prop)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h : ∀ a ∈ A, ∃ i ∈ I, q a i) :
    ∑ a ∈ A, p a ≤ ∑ i ∈ I, ∑ a ∈ A.filter (fun a => q a i), p a := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨i,hi,he⟩ := h _ ha
  refine le_trans (le_of_eq (if_pos he).symm) (single_le_sum (f:=fun x => if q a x then p a else 0) ?_ hi)
  exact fun _ _ => by split <;> simp [hp]
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
variable {t: ℝ} {n p: ℕ} {S: Finset ℕ}
-- Agreements
lemma logs_divisors (h : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ S with p ∣ n+1, log (p:ℝ) ≤ log ((n:ℝ)+1) := by
  have hs : S.filter (fun p => p ∣ n+1) ⊆ (n+1).primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h _ hp,hd,by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · exact fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
  · have h' : ∀ p ∈ (n+1).primeFactors, 0 < (p:ℝ) :=
      fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    rw [← log_prod (fun p hp => (h' p hp).ne')]
    apply log_le_log (prod_pos h')
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (n+1))
lemma count_logs (h : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ S, (↑(n/p):ℝ) * log p ≤ (n:ℝ)*log n := by
  calc
    _ = ∑ p ∈ S, ∑ a ∈ range n, if p ∣ a+1 then log p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
    _ ≤ ∑ _ ∈ range n, log (n:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun a ha => ?_
      rw [← sum_filter]
      exact (logs_divisors h a).trans (log_le_log (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ha)))
    _ = _ := by simp
lemma division_half (hp : 0 < p) (hn : p ≤ n) :
    (n:ℝ)*(p:ℝ)⁻¹ ≤ 2*(↑(n/p):ℝ) := by
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hp' := Nat.div_pos hn hp
  have hh : n < p*(n/p)+p := by
    have hv := Nat.div_add_mod n p
    have := Nat.mod_lt n hp
    omega
  have hu : p ≤ p*(n/p) := Nat.le_mul_of_pos_right p hp'
  have h : n ≤ 2*(n/p)*p := by rw [mul_assoc,mul_comm (n/p)]; omega
  exact_mod_cast h
set_option maxHeartbeats 1600000 in
lemma interval_reciprocal (h : ∀ p ∈ S, Nat.Prime p) (ht : 1 ≤ t)
    (hs : ∀ p ∈ S, t ≤ (p:ℝ) ∧ (p:ℝ) ≤ t^2) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 4 := by
  rcases S.eq_empty_or_nonempty with h0|⟨p,hp⟩
  · simp [h0]
  have hp' := h p hp
  have ht' : 1 < t := by
    by_contra! h'
    have hh := le_antisymm h' ht
    have hq := (hs p hp).2
    rw [hh,one_pow] at hq
    exact hp'.one_lt.not_ge (by exact_mod_cast hq)
  let n := ⌊t^2⌋₊
  have hn (q) (hq : q ∈ S) : q ≤ n := Nat.le_floor (hs q hq).2
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hp'.pos.trans_le (hn p hp))
  have hl := Real.log_pos ht'
  apply le_of_mul_le_mul_left _ (mul_pos hn' hl)
  rw [mul_sum]
  have hu (p) (hp : p ∈ S) :
      n*log t*(p:ℝ)⁻¹ ≤ 2*((↑(n/p):ℝ)*log p) := by
    rw [mul_right_comm,← mul_assoc]
    exact mul_le_mul (division_half (h p hp).pos (hn _ hp))
      (log_le_log (by positivity) (hs p hp).1) hl.le (by positivity)
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum]
  have hu := log_le_log hn' (Nat.floor_le (sq_nonneg t))
  rw [log_pow] at hu
  push_cast at hu
  linarith [count_logs h n,mul_le_mul_of_nonneg_left hu hn'.le]
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
variable {d: ℝ} {p: ℕ}
variable {ι: Type*} [DecidableEq ι] {I: Finset ι} {f: ι → ℕ}
def Multiplicity (I : Finset ι) (f : ι → ℕ) (d : ℝ) :=
  ∀ p, ((I.filter fun i => f i = p).card:ℝ) ≤ d
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
variable {d t: ℝ} {p: ℕ}
variable {ι: Type*} [DecidableEq ι] {I: Finset ι} {f: ι → ℕ}
lemma Multiplicity.weight (hm : Multiplicity I f d) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (hf : ∀ i ∈ I, Nat.Prime (f i))
    (h : ∀ i ∈ I, t ≤ (f i:ℝ) ∧ (f i:ℝ) ≤ t^2) :
    ∑ i ∈ I, (f i:ℝ)⁻¹ ≤ 4*d := by
  have hq : ∑ p ∈ I.image f, (p:ℝ)⁻¹ ≤ 4 := by
    apply interval_reciprocal _ ht
    · rintro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact h i hi
    · rintro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact hf i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq hd)
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi),sum_mul]
  refine sum_le_sum fun p _ => ?_
  calc
    _ = (I.filter fun i => f i = p).card*(p:ℝ)⁻¹ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm p) (by positivity)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Spin Motion
open scoped ComplexConjugate
variable {D: Finset ℂ} {h: Motion}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {x: ℂ}
variable {ι: Type} [DecidableEq ι] {I: Finset ι} {i: ι}
variable {D: Finset Segment}
lemma card_cover {α β : Type*} {D : Finset α} {I : Finset β} (q : α → β → Prop)
    (h : ∀ x ∈ D, ∃ i ∈ I, q x i) :
    (D.card:ℝ) ≤ ∑ i ∈ I, ((D.filter fun x => q x i).card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_cover q (p:=fun _ => 1) (fun _ => zero_le_one) h
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Spin Motion
open scoped ComplexConjugate
variable {D A: Finset ℂ} {h: Motion}
open FinitePlace Erdos89.Lattice
variable {x: ℂ}
variable {ι: Type} [DecidableEq ι] {I: Finset ι} {i: ι}
variable {D: Finset Segment} {X: ℝ}
lemma by_options {α β : Type*} {D : Finset α} {I : Finset β} (q : α → β → Prop)
    (h : ∀ x ∈ D, ∃ i ∈ I, q x i)
    (hc : ∀ i ∈ I, ∀ A ⊆ D, (∀ x ∈ A, q x i) → (A.card:ℝ) ≤ X) :
    (D.card:ℝ) ≤ I.card*X := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (card_cover q h).trans (sum_le_sum fun i hi =>
    hc i hi _ (filter_subset _ _) (fun _ h' => (mem_filter.mp h').2))
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Spin Motion
open scoped ComplexConjugate
variable {D A: Finset ℂ} {h: Motion}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {x y: ℂ}
variable {s: Segment} {D: Finset Segment}
-- ShortSubsets
lemma card_or {α : Type*} {D : Finset α} (p q : α → Prop)
    (h : ∀ s ∈ D, p s ∨ q s) {x y : ℝ}
    (h₁ : ∀ A ⊆ D, (∀ s ∈ A, p s) → (A.card:ℝ) ≤ x)
    (h₂ : ∀ A ⊆ D, (∀ s ∈ A, q s) → (A.card:ℝ) ≤ y) :
    (D.card:ℝ) ≤ x+y := by
  have hh : (D.card:ℝ) = ((D.filter p).card:ℝ) + (D.filter (fun s => ¬p s)).card := by
    rw [← Nat.cast_add,card_filter_add_card_filter_not]
  rw [hh]
  exact add_le_add (h₁ _ (filter_subset ..) fun _ hs => (mem_filter.mp hs).2)
    (h₂ _ (filter_subset ..) fun _ hs => (h _ (mem_filter.mp hs).1).resolve_left (mem_filter.mp hs).2)
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Spin Motion
open scoped ComplexConjugate
variable {D: Finset ℂ}
open FinitePlace Erdos89.Lattice
variable {x: ℂ}
variable {s: Segment} {D: Finset Segment} {X: ℝ}
variable {S: Finset Segment} {ρ: Type*} [DecidableEq ρ] {f: Segment → ρ}
-- LargeOrders
def PerLength (D : Finset Segment) (f : Segment → ρ) (X : ℝ) :=
  ∀ S ⊆ D, ∀ x : ℝ, (∀ s ∈ S, lengthOf s = x) → ((S.image f).card:ℝ) ≤ X
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Spin Motion
open scoped ComplexConjugate
variable {P D B: Finset ℂ} {g h: Motion}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {b: Bool} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {I K: Finset ι} {i: ι}
variable {s: Segment} {D: Finset Segment}
variable {ρ: Type*} [DecidableEq ρ] {f: Segment → ρ}
lemma image_refine {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {D : Finset α}
    {f : α → β} {g : α → γ} (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y → g x = g y) :
    (D.image g).card ≤ (D.image f).card := by
  have hs : Set.SurjOn g ↑D ↑(D.image g) := by rw [coe_image]; exact Set.surjOn_image ..
  obtain ⟨B,hb,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hj : Set.InjOn f ↑B := fun _ hx _ hy hh => hi hx hy (h _ (hb hx) _ (hb hy) hh)
  rw [← he,card_image_of_injOn hi,← card_image_of_injOn hj]
  exact card_le_card (image_subset_image hb)
def valuations (Y : Axis P F b) (ps : ι → Place F.K) (I : Finset ι) (s : Segment) :=
  fun i : I => val (ps i) (Y.delta s)
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Small
open Erdos89.Lattice Motion FinitePlace
variable {P: Finset ℂ} {F: StableField} {Y Z u v: ℝ} {b: Bool} {X: Axis P F b} {x: ℂ}
-- FreePartners
lemma loss_trans {α : Type} [DecidableEq α] {X Y Z : Finset α}
    (hx : ((X \ Y).card:ℝ) ≤ u) (hy : ((Y \ Z).card:ℝ) ≤ v) :
    ((X \ Z).card:ℝ) ≤ u+v := by
  have h : X \ Z ⊆ (X \ Y) ∪ (Y \ Z) := by
    intro x hx
    simp only [mem_union,mem_sdiff] at *
    tauto
  exact (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le _ _))).trans
    (by rw [Nat.cast_add]; exact add_le_add hx hy)
end Erdos89.Small
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Small
open Erdos89.Lattice Motion FinitePlace
variable {P U: Finset ℂ} {R w: ℝ} {D E: Finset Segment}
-- ListPatterns
def SquareLaw (P : Finset ℂ) (E : Finset Segment) (w R : ℝ) :=
  ∀ U ⊆ P, ∀ D ⊆ E, D ⊆ U ×ˢ U →
    (D.card:ℝ) ≤ w*U.card*(U.card+P.card/R)
end Erdos89.Small
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Small
open Erdos89.Lattice Motion FinitePlace
variable {P U: Finset ℂ} {w: ℝ} {D E: Finset Segment} {s: Segment}
variable {r: ℝ}
structure PairUpper (P : Finset ℂ) (E : Finset Segment) (w r : ℝ) : Prop where
  weight : 0 ≤ w
  positive : 0 < r
  off : E ⊆ P.offDiag
  square : SquareLaw P E w r
  row : ∀ U ⊆ P, ∀ D ⊆ E, (∀ s ∈ D, s.1 ∈ U ∨ s.2 ∈ U) →
    (D.card:ℝ) ≤ 2*w*P.card*(U.card + P.card/r)
end Erdos89.Small
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Small
open Erdos89.Lattice Motion FinitePlace
variable {P: Finset ℂ} {F: StableField} {K: ℝ} {b: Bool} {p: Place F.K} {X: Axis P F b} {x: ℂ} {D: Finset Segment} {A: Finset Comparison} {ι: Type} [DecidableEq ι] {I: Finset ι} {i: ι}
variable {d t: ℝ}
lemma small_size {f : ι → ℕ} (h : Classes.Multiplicity I f d) (hd : 0 ≤ d)
    (hf : ∀ i ∈ I, (f i:ℝ) ≤ t) (ht : 0 ≤ t) :
    (I.card:ℝ) ≤ (t+1)*d := by
  apply Classes.by_options (I:=range (⌊t⌋₊+1)) (X:=d)
    (fun i p => f i = p) (D:=I) ?_ ?_ |>.trans
  · rw [card_range,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le ht) _) hd
  · exact fun i hi => ⟨f i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hf i hi))),rfl⟩
  · exact fun p _ A ha hA => (Nat.cast_le.mpr (card_le_card
      (show A ⊆ I.filter (fun x => f x = p) from fun _ hx => mem_filter.mpr
        ⟨ha hx,hA _ hx⟩))).trans (h p)
end Erdos89.Small
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion FinitePlace
variable {A: Finset Comparison} {x: ℂ} {u: ℝ} {ι: Type} [DecidableEq ι] {i: ι}
open NumberField IsDedekindDomain
-- OrderLayers
lemma labels_lower {α β : Type*} [DecidableEq β] {A : Finset α} {J : Finset β} {f : α → β}
    (h : ∀ i ∈ J, u ≤ freq A f i) : J.card*u ≤ (A.card:ℝ) := by
  have he : J ⊆ J ∪ A.image f := subset_union_left
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg he
    (fun _ _ _ => Nat.cast_nonneg _)).trans_eq (freq_sum (fun x hx =>
      mem_union_right _ (mem_image_of_mem _ hx))))
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion FinitePlace
variable {D: Finset Segment} {A: Finset Comparison} {C B u v: ℝ}
open NumberField IsDedekindDomain
lemma loss_inter {α : Type} [DecidableEq α] {A B C D : Finset α}
    (ha : ((A \ B).card:ℝ) ≤ u) (hb : B ⊆ C) (hc : ((C \ D).card:ℝ) ≤ v) :
    ((A \ (B ∩ D)).card:ℝ) ≤ u+v := by
  apply Small.loss_trans ha
  rw [sdiff_inter_self_left]
  exact (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff hb (Subset.refl _)))).trans hc
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion FinitePlace
variable {p: Segment} {r: ℤ} {ι: Type} [DecidableEq ι] {I O: Finset ι}
open NumberField IsDedekindDomain
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜]
lemma prime_le_norm (p : Place 𝕜) : prime p ≤ Ideal.absNorm p.asIdeal := by
  let _ : Fact (prime p).Prime := ⟨natPrime p⟩
  let f := ZMod.castHom (dvd_refl (prime p)) (Res p)
  have h := Nat.card_le_card_of_injective f f.injective
  rwa [FinitePlace.card_res, Nat.card_eq_fintype_card, ZMod.card] at h
lemma dvd_char (p : Place 𝕜) :
    p.asIdeal ∣ Ideal.span {(prime p : 𝓞 𝕜)} := by
  let _ : p.asIdeal.IsMaximal := p.isMaximal
  let _ := Ideal.Quotient.field p.asIdeal
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  apply (reduce p).injective
  rw [map_natCast, map_natCast, map_zero, CharP.cast_eq_zero (Res p)]
lemma norm_le_prime_pow (p : Place 𝕜) :
    Ideal.absNorm p.asIdeal ≤ prime p ^ Module.finrank ℚ 𝕜 := by
  have h := map_dvd Ideal.absNorm (dvd_char p)
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at h
  exact Nat.le_of_dvd (pow_pos (natPrime p).pos _) h
lemma multiplicity (I : Finset (Place 𝕜)) :
    Classes.Multiplicity I prime (Module.finrank ℚ 𝕜) := by
  intro l
  let O := I.filter fun p => prime p = l
  change (O.card : ℝ) ≤ _
  rw [Nat.cast_le]
  by_cases h : O.Nonempty
  · obtain ⟨p,hp⟩ := h
    have hl : Nat.Prime l := (mem_filter.mp hp).2 ▸ natPrime p
    have hd : (∏ q ∈ O, q.asIdeal) ∣ Ideal.span {(l : 𝓞 𝕜)} :=
      prod_dvd_of_coprime (fun q _ r _ hqr => q.isCoprime_of_ne r hqr)
        (fun q hq => by rw [← (mem_filter.mp hq).2]; exact dvd_char q)
    have he := map_dvd Ideal.absNorm hd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at he
    apply (Nat.pow_le_pow_iff_right hl.one_lt).mp
    apply le_trans _ (Nat.le_of_dvd (pow_pos hl.pos _) he)
    rw [← prod_const]
    exact prod_le_prod' fun q hq => (mem_filter.mp hq).2 ▸ prime_le_norm q
  · simp [not_nonempty_iff_eq_empty.mp h]
end Erdos89.Levels
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g: ℝ → ℝ} {a b c: ℝ}
-- UniformPlaces
def Rate (f : ℝ → ℝ) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
lemma grows (ha : 0 < a) (t : ℝ) :
    ∀ᶠ x in atTop, t ≤ exp (a*x) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
set_option maxHeartbeats 1600000 in
lemma Rate.lt (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x < exp (b*x) := by
  obtain ⟨c,ha,hc⟩ := exists_between hb
  filter_upwards [h c ha, eventually_gt_atTop 0] with x hx hx'
  exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
abbrev _root_.pRb := @Erdos89.Growth.Rate.lt
set_option maxHeartbeats 1600000 in
lemma Rate.le (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x) := (h.lt hb).mono fun _ h => h.le
abbrev _root_.pRa := @Erdos89.Growth.Rate.le
set_option maxHeartbeats 1600000 in
lemma Rate.const (t : ℝ) : Rate (fun _ => t) 0 := fun _ h => grows h |t|
abbrev _root_.pRc := @Erdos89.Growth.Rate.const
set_option maxHeartbeats 1600000 in
lemma Rate.self : Rate (fun x => x) 0 := by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht : b/2*x ≤ exp (b/2*x) := by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)
abbrev _root_.pRd := @Erdos89.Growth.Rate.self
set_option maxHeartbeats 1600000 in
lemma Rate.power (a : ℝ) : Rate (fun x => exp (a*x)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
abbrev _root_.pRe := @Erdos89.Growth.Rate.power
set_option maxHeartbeats 1600000 in
lemma Rate.mul (h : Rate f a) (k : Rate g b) : Rate (fun x => f x * g x) (a+b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
abbrev _root_.pRh := @Erdos89.Growth.Rate.mul
set_option maxHeartbeats 1600000 in
lemma Rate.div (h : Rate f a) (b : ℝ) : Rate (fun x => f x / exp (b*x)) (a-b) := by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
abbrev _root_.pRg := @Erdos89.Growth.Rate.div
set_option maxHeartbeats 1600000 in
lemma Rate.pow (h : Rate f a) (n : ℕ) : Rate (fun x => f x ^ n) (n*a) := by
  induction n with
  | zero => simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h
abbrev _root_.pRf := @Erdos89.Growth.Rate.pow
set_option maxHeartbeats 1600000 in
lemma Rate.add (h : Rate f a) (k : Rate g b) : Rate (fun x => f x + g x) (max a b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between hc
  filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
    grows (sub_pos.mpr hv) 2] with x hx hy hz
  calc
    _ ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ exp (u*x) + exp (u*x) := add_le_add hx hy
    _ ≤ exp (c*x) := by
      rw [← two_mul,show c*x = (c-u)*x+u*x by ring,exp_add]
      exact mul_le_mul_of_nonneg_right hz (exp_pos _).le
abbrev _root_.pRi := @Erdos89.Growth.Rate.add
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f: ℝ → ℝ} {a b: ℝ}
set_option maxHeartbeats 1600000 in
lemma Rate.subpower (h : Rate f a) (hb : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)) := by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b := b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)
lemma pow_scale_le (x y : ℝ) (n : ℕ) : exp x ^ n ≤ exp y ↔ (n:ℝ)*x ≤ y := by
  rw [← exp_nat_mul, exp_le_exp]
set_option maxHeartbeats 1600000 in
lemma double (ha : a < b) (n : ℕ) :
    ∀ᶠ x in atTop, exp (exp (a*x)) ^ n ≤ exp (exp (b*x)) := by
  simp_rw [pow_scale_le]
  exact ((Rate.const n).mul (Rate.power a)).le (by simpa using ha)
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {a b: ℝ}
open Erdos89.Lattice FinitePlace Motion NumberField
variable {x C δ: ℝ} {n: ℕ}
def big (δ x : ℝ) := exp (exp (δ*x))
set_option maxHeartbeats 1600000 in
lemma big_ge (hd : 0 < δ) (C : ℝ) : ∀ᶠ x in atTop, C ≤ big δ x :=
  (Rate.const C).subpower hd
set_option maxHeartbeats 1600000 in
lemma big_bound (ha : 0 < δ) (b : ℝ) :
    ∀ᶠ x in atTop, exp (b*x) ≤ big δ x := (Rate.power b).subpower ha
lemma big_pow (ha : a < b) (n : ℕ) :
    ∀ᶠ x in atTop, big a x ^ n ≤ big b x := double ha n
lemma big_mono (hx : 0 ≤ x) (ha : a ≤ b) : big a x ≤ big b x :=
  exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx))
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {ι: Type} [Fintype ι] [DecidableEq ι] {M: ι → ℕ}
-- FractionalModel
def sides (M : ι → ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun i => interval (M i)
lemma card_sides (M : ι → ℕ) : (sides M).card = ∏ i, (2*M i+1) := by
  simp [sides,Fintype.card_piFinset]
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {x z: ℂ} {H K: ℝ} {F: StableField}
open Polynomial
-- ScaleTuple
def Capped (F : StableField) (x : ℂ) (H : ℝ) :=
  ∃ z : F.K, (z:ℂ) = x ∧ ∀ σ : F.K →+* ℂ, ‖σ z‖ ≤ H
lemma Capped.mem (h : Capped F x H) : x ∈ F.K := by
  obtain ⟨z,rfl,_⟩ := h
  exact z.property
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {x z: ℂ} {H J K: ℝ} {n: ℕ} {F: StableField}
open Polynomial
lemma Capped.scale (h : Capped F x H) (n : ℕ) :
    Capped F ((n:ℂ)*x) (n*H) := by
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨(n:F.K)*z,by simp,fun σ => ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hz σ) (by positivity)
lemma Capped.mono (h : Capped F x H) (he : H ≤ J) : Capped F x J := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨_,rfl,fun σ => (hz σ).trans he⟩
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {x y: ℂ} {H J: ℝ} {k: ℕ} {F: StableField}
-- IntegralImage
lemma Capped.add (h : Capped F x H) (k : Capped F y J) : Capped F (x+y) (H+J) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a+b,rfl,fun σ => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (ha σ) (hb σ))
lemma Capped.sub (h : Capped F x H) (k : Capped F y J) : Capped F (x-y) (H+J) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a-b,rfl,fun σ => ?_⟩
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (ha σ) (hb σ))
def Whole (F : StableField) (x : ℂ) (H : ℝ) : Prop :=
  IsIntegral ℤ x ∧ Capped F x H
lemma Whole.sub (h : Whole F x H) (k : Whole F y J) : Whole F (x-y) (H+J) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩
lemma Whole.mono (h : Whole F x H) (he : H ≤ J) : Whole F x J :=
  ⟨h.1,h.2.mono he⟩
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P: Finset ℂ} {x y: ℂ} {H J: ℝ} {n: ℕ} {F: StableField}
open Growth
variable {a b: ℝ}
-- WideField
lemma Whole.add (h : Whole F x H) (h' : Whole F y J) : Whole F (x+y) (H+J) :=
  ⟨h.1.add h'.1,h.2.add h'.2⟩
lemma Whole.nsmul (h : ∀ x ∈ P, Whole F x H) (hy : y ∈ n • P) :
    Whole F y (n*H) := by
  induction n generalizing y with
  | zero =>
    rw [zero_smul,Finset.mem_zero] at hy
    subst y
    exact ⟨isIntegral_zero,0,by simp,fun σ => by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih ha).add (h b hb)
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y z: ℂ} {H K: ℝ} {F: StableField}
variable {u v: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
-- OrderEstimate
def inc (F : StableField) : 𝓞 F.K →+* ℂ := F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
lemma whole_box (F : StableField) (u : ℂ) (H : ℝ) :
    Whole F u H ↔ ∃ v ∈ Lattice.box F.K H, inc F v = u := by
  have he (x : F.K) : IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x :=
    isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
  constructor
  · rintro ⟨hi,x,rfl,hx⟩
    exact ⟨⟨x,(he x).mp hi⟩,Lattice.mem_box.mpr hx,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(he _).mpr v.property,v,rfl,Lattice.mem_box.mp hv⟩
def pick (F : StableField) (x : ℂ) : F.K := if hx : x ∈ F.K then ⟨x,hx⟩ else 0
lemma pick_spec (hx : x ∈ F.K) : (pick F x:ℂ) = x := by simp [pick,hx]
@[simp] theorem pick_coe (x : F.K) : pick F (x:ℂ) = x := by simp [pick,x.property]
lemma pick_sub (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x-y) = pick F x - pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.sub_mem hx hy),Subfield.coe_sub,pick_spec hx,pick_spec hy]
lemma pick_mul (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x*y) = pick F x * pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.mul_mem hx hy),Subfield.coe_mul,pick_spec hx,pick_spec hy]
lemma pick_ne (hx : x ∈ F.K) (hz : x ≠ 0) : pick F x ≠ 0 := by
  intro he
  exact hz ((pick_spec hx).symm.trans (by rw [he]; rfl))
lemma picked (h : Capped F x H) (σ : F.K →+* ℂ) : ‖σ (pick F x)‖ ≤ H := by
  obtain ⟨z,rfl,hz⟩ := h
  simpa using hz σ
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x: ℂ} {K: ℝ} {m: ℕ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀] {σ: F.K →+* ℂ}
lemma norm_pos {x : 𝓞 L₀} (hx : x ≠ 0) : 0 < Ideal.absNorm (principal x) :=
  Nat.pos_of_ne_zero fun h => (principal_ne.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)
lemma whole_const (F : StableField) (m : ℕ) : Whole F (m:ℂ) m :=
  ⟨isIntegral_natCast _,(m:F.K),by simp,fun σ => by simp⟩
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {U: Finset ℂ} {x p: ℂ} {R K: ℝ} {F: StableField}
variable {u v: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
open IsDedekindDomain FinitePlace
def rates (F : StableField) (x : ℂ) (p : Place F.K) := val p (pick F x)
def logs (F : StableField) (x : ℂ) (σ : F.K →+* ℂ) := log ‖σ (pick F x)‖
def flags (F : StableField) (x : ℂ) (σ : F.K →+* ℂ) := ⌊logs F x σ⌋
lemma log_ratio (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0)
    (he : flags F u = flags F v) (σ : F.K →+* ℂ) :
    ‖σ (pick F u / pick F v)‖ ≤ exp 1 := by
  have ht := congrFun he σ
  have h : logs F u σ ≤ 1 + logs F v σ := by
    unfold flags at ht
    linarith [Int.floor_le (logs F v σ),Int.lt_floor_add_one (logs F u σ),congrArg (Int.cast (R:=ℝ)) ht]
  have hp : 0 < ‖σ (pick F u)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hu hu'))
  have hq : 0 < ‖σ (pick F v)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hv hv'))
  rw [map_div₀,norm_div,div_le_iff₀ hq,← log_le_log_iff hp (by positivity),log_mul (by positivity) hq.ne',log_exp]
  exact h
set_option maxHeartbeats 1600000 in
lemma order_flag_size (hh : ∀ u ∈ U, u ∈ F.K ∧ u ≠ 0)
    (hr : ∀ u ∈ U, ∀ v ∈ U, rates F u = rates F v)
    (hf : ∀ u ∈ U, ∀ v ∈ U, flags F u = flags F v) :
    (U.card:ℝ) ≤ (2*exp 1+1)^F.degree := by
  obtain rfl|⟨v,hv⟩ := U.eq_empty_or_nonempty
  · simp only [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hm,hz⟩ := hh _ hv
  have hs : U ⊆ (Lattice.box F.K (exp 1)).image (fun x => inc F x * v) := by
    intro u hu
    obtain ⟨hn,hq⟩ := hh _ hu
    have ht (p : Place F.K) : val p (pick F u / pick F v) ≤ 1 := by
      have he : val p (pick F u) = val p (pick F v) := congrFun (hr _ hu _ hv) p
      rw [map_div₀,he,div_self (show val p (pick F v) ≠ 0 by
        exact (map_ne_zero _).mpr (pick_ne hm hz))]
    obtain ⟨x,hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F.K) _ _ ht
    refine mem_image.mpr ⟨x,Lattice.mem_box.mpr fun σ => ?_,?_⟩
    · change ‖σ (algebraMap _ F.K x)‖ ≤ _
      rw [hx]
      exact log_ratio hn hm hq hz (hf _ hu _ hv) σ
    change (↑(algebraMap _ F.K x):ℂ)*v = u
    rw [hx,Subfield.coe_div,pick_spec hn,pick_spec hm,div_mul_cancel₀ _ hz]
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (Lattice.card_box _ (exp_pos _).le)
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {K: ℝ} {F: StableField}
variable {v: ℂ} {a: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
-- GeneratedField
abbrev Idx (F : StableField) := Fin F.degree
structure Frame (F : StableField) (a : ℝ) where
  v : Idx F → 𝓞 F.K
  basis : Module.Basis (Idx F) ℚ F.K
  agrees : ∀ i, (v i:F.K) = basis i
  size : ∀ i, v i ∈ Lattice.box F.K (exp a)
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
lemma trace_cast (x : 𝓞 L₀) : (Algebra.trace ℤ (𝓞 L₀) x:ℚ) = Algebra.trace ℚ L₀ (x:L₀) :=
  (Algebra.trace_localization (Rₘ := ℚ) (Sₘ := L₀) ℤ ℤ⁰ x).symm
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
open Erdos89.FinitePlace
namespace PrimeCount
variable {I₀: Finset (Place L₀)}
-- RosterPayment
lemma support_product {I : Ideal (𝓞 L₀)}
    (h : ∀ p ∈ I₀, p.asIdeal ∣ I) :
    ∏ p ∈ I₀, Ideal.absNorm p.asIdeal ∣ Ideal.absNorm I := by
  rw [← map_prod]
  apply map_dvd
  exact prod_dvd_of_coprime (fun p _ q _ he => p.isCoprime_of_ne q he) h
end PrimeCount
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {K: ℝ} {F: StableField}
variable {u: ℂ} {e h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
open Erdos89.FinitePlace PrimeCount
lemma nz_of_unit (h : ‖u‖ = 1) : u ≠ 0 := fun e => by simp [e] at h
lemma rates_ne (h : u ∈ F.K) (hu : u ≠ 0) (p : Place F.K) :
    rates F u p ≠ 0 := (val p).ne_zero_iff.mpr (pick_ne h hu)
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {c: Comparison}
variable {u: ℂ}
-- SignificantSet
def rotation (c : Comparison) := (ofPair c).u
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x: ℂ} {c: Comparison}
variable {a b h: ℝ} {i j: ℕ}
open Growth
-- GroupingBox
set_option maxHeartbeats 1600000 in
lemma uniform_param {α : Type*} {P₀ : ℝ → α → Prop}
    (size : α → ℝ) (hsize : ∀ i, 0 ≤ size i) (ha : 0 < a)
    (h : ∀ f : ℝ → α, Rate (fun x => size (f x)) a → ∀ᶠ x in atTop, P₀ x (f x)) :
    ∀ᶠ x in atTop, ∀ i, size i ≤ exp (a*x) → P₀ x i := by
  rcases isEmpty_or_nonempty α with he|hc
  · exact Eventually.of_forall fun _ i => isEmptyElim i
  let c := Classical.choice hc
  have ht (x : ℝ) : ∃ i, (size i ≤ exp (a*x) ∨ i = c) ∧
      (P₀ x i → ∀ j, size j ≤ exp (a*x) → P₀ x j) := by
    by_cases hc : ∀ j, size j ≤ exp (a*x) → P₀ x j
    · exact ⟨c,Or.inr rfl,fun _ => hc⟩
    push Not at hc
    obtain ⟨j,hj,hk⟩ := hc
    exact ⟨j,Or.inl hj,fun h => (hk h).elim⟩
  choose f hf hg using ht
  have hr : Rate (fun x => size (f x)) a := by
    intro b hb
    filter_upwards [grows (ha.trans hb) (size c), eventually_ge_atTop 0] with x hx hx'
    rw [abs_of_nonneg (hsize _)]
    rcases hf x with h|h
    · exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx'))
    · rwa [h]
  exact (h f hr).mono fun x hx => hg x hx
lemma uniform_nat {P₀ : ℝ → ℕ → Prop} (ha : 0 < a)
    (h : ∀ f : ℝ → ℕ, Rate (fun x => (f x:ℝ)) a → ∀ᶠ x in atTop, P₀ x (f x)) :
    ∀ᶠ x in atTop, ∀ i : ℕ, (i:ℝ) ≤ exp (a*x) → P₀ x i :=
  uniform_param _ (fun _ => Nat.cast_nonneg _) ha h
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {H K: ℝ} {n: ℕ}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
-- UniformMertens
lemma rank_bound (hn : 0 < n) (hh : log n ≤ H) :
    (rankOfDiscrBdd n:ℝ) ≤ 2*(H+3) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hH := (log_nonneg hn').trans hh
  have hl : (1:ℝ)/2 ≤ log (3*π/4) :=
    (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
      (log_le_log (by norm_num) (by linarith [pi_gt_three]))
  have hp : 0 < log (3*π/4) := by linarith
  have hq : 0 ≤ log (9/4*(n:ℝ)) := log_nonneg (by linarith)
  rw [rankOfDiscrBdd,Nat.cast_max,Nat.cast_one]
  apply max_le (by linarith)
  refine (Nat.floor_le (div_nonneg hq hp.le)).trans ((div_le_iff₀ hp).mpr ?_)
  rw [log_mul (by norm_num) (by positivity)]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/4)]
lemma hermite_bound (hn : 0 < n) (hh : log n ≤ H) :
    (boundOfDiscBdd n:ℝ)+1 ≤ exp (3*H+10) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hH := (log_nonneg hn').trans hh
  have he : (n:ℝ) ≤ exp H := (log_le_iff_le_exp (by positivity)).mp hh
  have hs : √(n:ℝ) ≤ exp H := le_trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩) he
  have hp : (2:ℝ)^rankOfDiscrBdd n ≤ exp (2*(H+3)) := by
    refine (pow_le_pow_left₀ (by norm_num)
      (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) _).trans ?_
    rw [← exp_nat_mul, mul_one,exp_le_exp]
    exact rank_bound hn hh
  have h := mul_le_mul hs hp (by positivity) (exp_pos _).le
  rw [← exp_add] at h
  unfold boundOfDiscBdd
  push_cast
  rw [show 3*H+10=H+2*(H+3)+4 by ring,exp_add]
  nlinarith [add_one_le_exp 4,one_le_exp (by positivity : 0 ≤ H+2*(H+3))]
lemma discr_log_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ log |(NumberField.discr K:ℝ)| := by
  apply log_nonneg
  exact_mod_cast (Int.one_le_abs (discr_ne_zero K))
end PrimeMass
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {B: Finset ℂ} {H K: ℝ} {n: ℕ} {F: StableField}
variable {v: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
set_option maxHeartbeats 1600000 in
lemma generator (F : StableField) {B : ℝ≥0} (hB : minkowskiBound F.K 1 < B) :
    ∃ v : 𝓞 F.K, ℚ⟮(v:F.K)⟯ = ⊤ ∧ ∀ σ, ‖emb σ v‖ ≤ (B:ℝ)+1 := by
  rcases (InfinitePlace.mk F.K.subtype).isReal_or_isComplex with hr|hc
  · have hl : (1:ℝ≥0∞) ≤ convexBodyLTFactor F.K :=
      by exact_mod_cast one_le_convexBodyLTFactor F.K
    obtain ⟨v,hv,he⟩ := exists_primitive_element_lt_of_isReal F.K hr (B := B)
      (hB.trans_le (le_mul_of_one_le_left (by simp) hl))
    refine ⟨v,hv,?_⟩
    intro σ
    refine (he (InfinitePlace.mk σ)).le.trans ?_
    push_cast
    exact max_le (by linarith) (by simp)
  have hl : (1:ℝ≥0∞) ≤ convexBodyLT'Factor F.K :=
    by exact_mod_cast one_le_convexBodyLT'Factor F.K
  obtain ⟨v,hv,he⟩ := exists_primitive_element_lt_of_isComplex F.K hc (B := B)
    (hB.trans_le (le_mul_of_one_le_left (by simp) hl))
  refine ⟨v,hv,?_⟩
  intro σ
  exact (he (InfinitePlace.mk σ)).le.trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [B.coe_nonneg]⟩)
lemma generator_bound (h : log |(NumberField.discr F.K:ℝ)| ≤ H) :
    ∃ v : 𝓞 F.K, ℚ⟮(v:F.K)⟯ = ⊤ ∧ ∀ σ, ‖emb σ v‖ ≤ exp (3*H+10) := by
  let n := (NumberField.discr F.K).natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (discr_ne_zero _)
  have he : (n:ℝ) = |(NumberField.discr F.K:ℝ)| := by
    rw [← Int.cast_natCast, show (n:ℤ) = |NumberField.discr F.K| by exact Int.natCast_natAbs _, Int.cast_abs]
  have hh : |NumberField.discr F.K| ≤ (n:ℤ) := by rw [Int.natCast_natAbs]
  obtain ⟨v,hv,hg⟩ := generator F (minkowskiBound_lt_boundOfDiscBdd hh)
  exact ⟨v,hv,fun σ => (hg σ).trans (hermite_bound hn (he.symm ▸ h))⟩
end PrimeMass
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {g: Motion} {x p: ℂ} {H K: ℝ} {m: ℕ} {F: StableField}
variable {v: ℂ} {a e h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
def height (F : StableField) (H : ℝ) := F.degree*(3*H+10)
set_option maxHeartbeats 1600000 in
lemma frame (h : log |(NumberField.discr F.K:ℝ)| ≤ H) :
    Nonempty (Frame F (height F H)) := by
  obtain ⟨v,hv,hg⟩ := generator_bound h
  have hi : IsIntegral ℚ (v:F.K) := Algebra.IsIntegral.isIntegral _
  have he : Algebra.adjoin ℚ {(v:F.K)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
      hv,IntermediateField.top_toSubalgebra]
  let p := PowerBasis.ofAdjoinEqTop hi he
  let e : Fin p.dim ≃ Idx F := finCongr p.finrank.symm
  have hH := (discr_log_nonneg _).trans h
  refine ⟨⟨fun i => v^(e.symm i).val, p.basis.reindex e,?_,?_⟩⟩
  · intro i
    rw [Module.Basis.reindex_apply,p.basis_eq_pow,show p.gen = (v:F.K) from
      PowerBasis.ofAdjoinEqTop_gen hi he]
    simp
  intro i
  apply mem_box.mpr
  intro σ
  rw [map_pow,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hg σ) _).trans ?_
  rw [← exp_nat_mul,height,exp_le_exp]
  have ht : (e.symm i).val ≤ F.degree := (e.symm i).isLt.le.trans_eq p.finrank.symm
  gcongr
variable (B₀: Frame F a)
def sumDigit (f : Idx F → Fin m) : 𝓞 F.K :=
  ∑ i, ((f i).val:𝓞 F.K) * B₀.v i
lemma digit_cast (f : Idx F → Fin m) :
    (sumDigit B₀ f:F.K) = ∑ i, ((f i).val:ℚ) • B₀.basis i := by
  have he (i) : (algebraMap (𝓞 F.K) F.K) (B₀.v i) = B₀.basis i := B₀.agrees _
  change algebraMap (𝓞 F.K) F.K (∑ i, _) = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_natCast,he, Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
lemma digit_inj (m : ℕ) : Function.Injective (sumDigit B₀ (m := m)) := by
  intro f g h
  have he := congrArg (fun x : 𝓞 F.K => (x:F.K)) h
  change (sumDigit B₀ f:F.K) = sumDigit B₀ g at he
  rw [digit_cast,digit_cast] at he
  have hi := Fintype.linearIndependent_iffₛ.mp B₀.basis.linearIndependent _ _ he
  ext i
  exact_mod_cast hi i
end PrimeMass
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y: ℂ} {X K: ℝ} {m: ℕ} {F: StableField}
variable {a h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {v₀: 𝓞 F.K}
variable (B₀: Frame F a)
def cube (m : ℕ) := (univ : Finset (Idx F → Fin m)).image (sumDigit B₀)
lemma card_cube (m : ℕ) : (cube B₀ m).card = m^F.degree := by
  rw [cube,card_image_of_injective _ (digit_inj B₀ m),card_univ,Fintype.card_fun]
  simp [Idx]
lemma cube_mem (hx : v₀ ∈ cube B₀ m) :
    v₀ ∈ Lattice.box F.K (F.degree*m*exp a) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hx
  apply mem_box.mpr
  intro σ
  rw [sumDigit,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Idx F, (m:ℝ)*exp a := by
      refine sum_le_sum fun i _ => ?_
      rw [map_mul,map_natCast,norm_mul, Complex.norm_natCast]
      exact mul_le_mul (Nat.cast_le.mpr (f i).isLt.le) (mem_box.mp (B₀.size i) σ)
        (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; simp [Idx,mul_assoc]
def allowance (F : StableField) (a : ℝ) := F.degree*(F.degree+2+a)
set_option maxHeartbeats 1600000 in
lemma cube_diff {x y : 𝓞 F.K} (hx : x ∈ cube B₀ m) (hy : y ∈ cube B₀ m)
    (hm : (m:ℝ) ≤ exp (X/F.degree)+1) (hX : 0 ≤ X) :
    (Ideal.absNorm (principal (x-y)):ℝ) ≤ exp (X + allowance F a) := by
  have he : 1 ≤ exp (X/F.degree) := one_le_exp (by positivity)
  have hf : (F.degree:ℝ) ≤ exp (F.degree:ℝ) := by linarith [add_one_le_exp (F.degree:ℝ)]
  have hn : 2*F.degree*m ≤ exp (F.degree:ℝ) * exp 2 * exp (X/F.degree) := by
    calc
      _ ≤ 2*exp (F.degree:ℝ) * (2*exp (X/F.degree)) := by gcongr; linarith
      _ = exp (F.degree:ℝ)*(2*2)*exp (X/F.degree) := by ring
      _ ≤ _ := by gcongr; rw [show (2:ℝ) = 1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp 1]
  have ht : x-y ∈ Lattice.box F.K (exp (X/F.degree+(F.degree+2+a))) := by
    apply mem_box.mpr
    intro σ
    rw [map_sub]
    have hb := (norm_sub_le (emb σ x) (emb σ y)).trans
      (add_le_add (mem_box.mp (cube_mem B₀ hx) σ) (mem_box.mp (cube_mem B₀ hy) σ))
    simp only [exp_add]
    exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hn (exp_pos a).le])
  have hp : (F.degree:ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
  have h := principal_bound ht
  rw [← exp_nat_mul, ← StableField.degree,mul_add,mul_div_cancel₀ _ hp] at h
  exact h
end PrimeMass
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {B: Finset ℂ} {S: Finset Comparison} {x y p t: ℂ} {X K: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀: Finset (Place F.K)}
variable {S₀: Finset (𝓞 F.K)}
def hits (S₀ : Finset (𝓞 F.K)) (p : Place F.K) :=
  S₀.offDiag.filter fun t => t.1 - t.2 ∈ p.asIdeal
lemma lower_nat (S₀ : Finset (𝓞 F.K)) (p : Place F.K) :
    S₀.card^2 ≤ Ideal.absNorm p.asIdeal * ((hits S₀ p).card + S₀.card) := by
  let := Fintype.ofFinite (𝓞 F.K ⧸ p.asIdeal)
  let f := Ideal.Quotient.mk p.asIdeal
  have h := comparisons_cs (S := S₀) (f := f) (B := univ) (fun x _ => mem_univ _)
  rw [card_univ, ← Nat.card_eq_fintype_card] at h
  rw [Ideal.absNorm_apply]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  have he : comparisons S₀ f ⊆ hits S₀ p ∪ S₀.diag := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    by_cases h : t.1 = t.2
    · exact mem_union_right _ (mem_diag.mpr ⟨h₁,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨h₁,h₂,h⟩,Ideal.Quotient.eq.mp he⟩)
  simpa only [diag_card] using (card_le_card he).trans (card_union_le _ _)
set_option maxHeartbeats 1600000 in
lemma total_log (S₀ : Finset (𝓞 F.K)) (I₀ : Finset (Place F.K))
    (hs : ∀ x ∈ S₀, ∀ y ∈ S₀, (Ideal.absNorm (principal (x-y)):ℝ) ≤ exp X)
    (hp : 0 ≤ X) :
    ∑ p ∈ I₀, log (primeSize p)*(hits S₀ p).card ≤ X*S₀.card^2 := by
  simp only [hits, ← nsmul_eq_mul', ← sum_const, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ S₀.offDiag, X := by
      refine sum_le_sum fun t ht => ?_
      rw [← sum_filter,← log_prod (fun p _ => (primeSize_pos p).ne')]
      apply (log_le_iff_le_exp (prod_pos fun p _ => primeSize_pos p)).mpr
      obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp ht
      refine le_trans ?_ (hs _ h₁ _ h₂)
      simp only [primeSize, ← Nat.cast_prod]
      apply Nat.cast_le.mpr
      apply Nat.le_of_dvd (norm_pos (sub_ne_zero.mpr hne))
      exact PrimeCount.support_product fun p h =>
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (mem_filter.mp h).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul,mul_comm X]
      gcongr
      rw [offDiag_card]
      rw [sq]
      exact_mod_cast (Nat.sub_le (S₀.card*S₀.card) S₀.card)
end PrimeMass
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y p: ℂ} {X Y K: ℝ} {m: ℕ} {F: StableField}
variable {a h T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀: Finset (Place F.K)} {p₀: Place F.K}
variable {S₀: Finset (𝓞 F.K)}
lemma collision_bound (h : primeSize p₀ * (1+T) ≤ S₀.card) (hT : 0 ≤ T) :
    (log (primeSize p₀) / primeSize p₀) * (S₀.card^2*T) ≤
      log (primeSize p₀) * (hits S₀ p₀).card * (1+T) := by
  have hs : (S₀.card:ℝ)^2 ≤ primeSize p₀ * ((hits S₀ p₀).card + S₀.card) := by
    unfold primeSize
    exact_mod_cast lower_nat S₀ p₀
  rw [div_mul_eq_mul_div,div_le_iff₀ (primeSize_pos _)]
  have hl := Real.log_pos (one_lt_primeSize p₀)
  have hd : (S₀.card:ℝ)^2*T ≤ (hits S₀ p₀).card*(1+T)*primeSize p₀ := by
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+T by positivity),
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) S₀.card)]
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left hd hl.le
def logs (I₀ : Finset (Place F.K)) := ∑ p ∈ I₀, log (primeSize p)/primeSize p
set_option maxHeartbeats 1600000 in
lemma weighted (B₀ : Frame F a) (hY : 1 ≤ Y) (ha : 0 ≤ a)
    (h : ∀ p ∈ I₀, log (primeSize p) ≤ Y) :
    logs I₀ * √Y ≤ (Y+√Y+allowance F a)*(1+√Y) := by
  let X := Y + √Y
  have hX : 0 ≤ X := by unfold X; positivity
  let m := ⌈exp (X/F.degree)⌉₊
  let S₀ := cube B₀ m
  have hn : exp X ≤ S₀.card := by
    dsimp [S₀]
    rw [card_cube,Nat.cast_pow]
    have hd : (F.degree:ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
    have hb := pow_le_pow_left₀ (exp_pos (X/F.degree)).le
      (Nat.le_ceil (exp (X/F.degree))) F.degree
    rwa [← exp_nat_mul, mul_div_cancel₀ _ hd] at hb
  have hl : 0 < (S₀.card:ℝ) := (exp_pos _).trans_le hn
  have hm : (m:ℝ) ≤ exp (X/F.degree)+1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
  have he := total_log S₀ I₀ (fun x hx y hy => cube_diff B₀ hx hy hm hX)
    (by unfold allowance; positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  rw [mul_right_comm (logs _),mul_assoc (logs _),mul_right_comm _ (1+√Y)]
  unfold logs
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1+√Y))
  rw [sum_mul]
  refine sum_le_sum fun p hp => collision_bound (le_trans ?_ hn) (sqrt_nonneg _)
  rw [show X = Y+√Y from rfl,exp_add]
  exact mul_le_mul ((log_le_iff_le_exp (primeSize_pos _)).mp (h _ hp))
    (by linarith [add_one_le_exp (√Y)]) (by positivity) (exp_pos _).le
end PrimeMass
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y p: ℂ} {Y K: ℝ} {F: StableField}
variable {a b h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀: Finset (Place F.K)}
lemma logs_bound (B₀ : Frame F a) (ha : 0 ≤ a) (hZ : 1 ≤ Z) (hz : allowance F a ≤ Z)
    (hY : Z ≤ Y) (h : ∀ p ∈ I₀, log (primeSize p) ≤ Y) :
    logs I₀ ≤ Y + 2*√Y + 3*Z := by
  have hy := hZ.trans hY
  have hs := Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ Y by simpa)
  have he := weighted B₀ hy ha h
  apply le_of_mul_le_mul_right _ (show 0 < √Y by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hz (show 0 ≤ 1+√Y by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ Z by positivity),
    mul_le_mul_of_nonneg_right hZ (Real.sqrt_nonneg Y),Real.sq_sqrt (show 0 ≤ Y by positivity)]
lemma transfer_sqrt (hb : 0 < b) (hy : b ≤ Y) :
    √b*(1/b - 1/Y) ≤ 2*(1/√b - 1/√Y) := by
  have hY := hb.trans_le hy
  have h₁ := Real.sqrt_pos_of_pos hb
  have h₂ := Real.sqrt_pos_of_pos hY
  have hg : ∀ x y : ℝ, 0 < x → 0 < y →
      x*(1/x^2 - 1/y^2) ≤ 2*(1/x - 1/y) := by
    intro x y hx hy
    field_simp
    nlinarith [sq_nonneg (x-y)]
  simpa only [Real.sq_sqrt hb.le,Real.sq_sqrt hY.le] using hg _ _ h₁ h₂
def gain (Z Y : ℝ) :=
  log (Y/Z) + 4*(1/√Z - 1/√Y) + 3*Z*(1/Z - 1/Y)
lemma transfer (hZ : 0 < Z) (hb : Z ≤ b) (hy : b ≤ Y)
    (hK : K ≤ b + 2*√b + 3*Z) : K/b + gain Z b ≤ K/Y + gain Z Y := by
  have hp := hZ.trans_le hb
  have hY := hp.trans_le hy
  have he : b*(1/b - 1/Y) ≤ log Y - log b := by
    have ht := log_le_sub_one_of_pos (div_pos hp hY)
    rw [log_div hp.ne' hY.ne'] at ht
    rw [mul_sub,mul_one_div_cancel hp.ne',mul_one_div]
    linarith only [ht]
  have hg := mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr (one_div_le_one_div_of_le hp hy))
  unfold gain
  rw [log_div hp.ne' hZ.ne', log_div hY.ne' hZ.ne', div_eq_mul_one_div K,
    div_eq_mul_one_div K Y]
  linarith only [hg, transfer_sqrt hp hy, he]
end PrimeMass
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {S: Finset Comparison} {p: ℂ} {H Y K: ℝ} {F: StableField}
variable {a h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀: Finset (Place F.K)}
set_option maxHeartbeats 1600000 in
lemma partial_sum (B₀ : Frame F a) (ha : 0 ≤ a) (hZ : 1 ≤ Z) (hz : allowance F a ≤ Z)
    (hY : Z ≤ Y) (h : ∀ p ∈ I₀, Z ≤ log (primeSize p) ∧ log (primeSize p) ≤ Y) :
    ∑ p ∈ I₀, 1 / primeSize p ≤ logs I₀/Y + gain Z Y := by
  have h₀ : 0 < Z := by positivity
  induction I₀ using Finset.strongInductionOn generalizing Y with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨p,hp,hm⟩ := exists_max_image S (fun p => log (primeSize p)) he
      obtain ⟨hl,hu⟩ := h p hp
      have hi := ih _ (erase_ssubset hp) hl (fun q hq => by
        have hq' := (mem_erase.mp hq).2
        exact ⟨(h _ hq').1,hm _ hq'⟩)
      refine le_trans ?_ (transfer h₀ hl hu (logs_bound B₀ ha hZ hz hl hm))
      have hd : logs S = logs (S.erase p) + log (primeSize p)/primeSize p :=
        (sum_erase_add S (fun q => log (primeSize q)/primeSize q) hp).symm
      rw [← sum_erase_add S _ hp,hd,add_div,div_right_comm _ (primeSize p),
        div_self (h₀.trans_le hl).ne']
      linarith
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, logs, sum_empty, zero_div,zero_add,
      ← show gain Z Z = 0 by simp [gain,h₀.ne']]
    simpa only [zero_div,zero_add] using
      transfer h₀ (le_refl Z) hY (K := 0) (by positivity)
def threshold (F : StableField) (H : ℝ) := allowance F (height F H)
set_option maxHeartbeats 1600000 in
lemma mertens (hd : log |(NumberField.discr F.K:ℝ)| ≤ H)
    (hZ : 1 ≤ Z) (hz : threshold F H ≤ Z) (hY : Z ≤ Y)
    (h : ∀ p ∈ I₀, Z ≤ log (primeSize p) ∧ log (primeSize p) ≤ Y) :
    ∑ p ∈ I₀, 1 / primeSize p ≤ log (Y/Z) + 13 := by
  obtain ⟨B₀⟩ := frame hd
  have hH := (discr_log_nonneg _).trans hd
  have ha : 0 ≤ height F H := by unfold height; positivity
  refine (partial_sum B₀ ha hZ hz hY h).trans ?_
  have h₁ : 0 < Z := by positivity
  have h₂ := h₁.trans_le hY
  have hs := Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ Z by simpa)
  have he : logs I₀/Y ≤ 6 := by
    rw [div_le_iff₀ h₂]
    have ht := logs_bound B₀ ha hZ hz hY (fun p hp => (h _ hp).2)
    have hg := hs.trans (Real.sqrt_le_sqrt hY)
    nlinarith only [ht,hY,hg,Real.sq_sqrt h₂.le]
  have hf : 1 / √Z ≤ 1 := (div_le_iff₀ (by positivity : 0 < √Z)).mpr (by simpa)
  unfold gain
  rw [mul_sub (3*Z),mul_assoc (3:ℝ),mul_one_div_cancel h₁.ne']
  linarith only [he,hf,show 0 ≤ 3*Z*(1/Y) by positivity,show 0 ≤ 1/√Y by positivity]
end PrimeMass
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
variable (F)
-- InvariantIdeal
def bar : F.K ≃ₐ[ℚ] F.K :=
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective).toRatAlgEquiv
def Nonreal := bar F ≠ 1
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
lemma norm_nonzero {I : Ideal (𝓞 L₀)} (h : I ≠ 0) : Ideal.absNorm I ≠ 0 :=
  mt Ideal.absNorm_eq_zero_iff.mp h
end Descent
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {R K: ℝ} {ι: Type} [Fintype ι] [DecidableEq ι] {M: ι → ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J': Ideal (𝓞 L₀)}
-- ScaleWeight
def logN (I : Ideal (𝓞 L₀)) := log (Ideal.absNorm I)
def delta (K : Type) [Field K] [NumberField K] := log |(NumberField.discr K:ℝ)|
def deg (K : Type) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K
lemma exp_logN (hi : I ≠ 0) : exp (logN I) = Ideal.absNorm I :=
  exp_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))
lemma logN_nonneg (hi : I ≠ 0) : 0 ≤ logN I :=
  log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))
lemma logN_mul (hi : I ≠ 0) (hj : J' ≠ 0) : logN (I*J') = logN I + logN J' := by
  apply exp_injective
  rw [exp_logN (mul_ne_zero hi hj),exp_add,exp_logN hi,exp_logN hj,map_mul,Nat.cast_mul]
lemma exp_delta (K : Type) [Field K] [NumberField K] : exp (delta K) = |(NumberField.discr K:ℝ)| :=
  exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))
lemma deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := by
  unfold deg
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
def frac (hi : I ≠ 0) : (FractionalIdeal (𝓞 L₀)⁰ L₀)ˣ :=
  Units.mk0 I (FractionalIdeal.coeIdeal_ne_zero.mpr hi)
set_option maxHeartbeats 1600000 in
lemma minkowski_log (hi : I ≠ 0) :
    (minkowskiBound L₀ (frac hi)).toReal < exp (logN I + delta L₀ / 2 + 2*deg L₀) := by
  have hv := covolume_idealLattice L₀ (frac hi)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice _ _),
    MeasureTheory.measureReal_def] at hv
  have hf : FractionalIdeal.absNorm (frac hi).val = (Ideal.absNorm I:ℚ) :=
    FractionalIdeal.coeIdeal_absNorm _
  rw [hf,Rat.cast_natCast] at hv
  rw [minkowskiBound, ENNReal.toReal_mul, ENNReal.toReal_pow, mixedEmbedding.finrank,
    ENNReal.toReal_ofNat,hv,exp_add,exp_add,exp_logN hi,exp_half,exp_delta]
  have h1 := Nat.pos_of_ne_zero (norm_nonzero hi)
  have h2 := abs_pos.mpr (Int.cast_ne_zero (α := ℝ) |>.mpr (discr_ne_zero L₀))
  refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hp := deg_pos L₀
  have he : (2:ℝ)^Module.finrank ℚ L₀ ≤ exp (deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1] :
      (2:ℝ) ≤ exp 1) _).trans_eq ?_
    rw [← exp_nat_mul,mul_one]; rfl
  exact he.trans_lt (exp_lt_exp.mpr (by linarith))
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {g: Motion} {y: ℂ}
variable {u w: ℂ} {e h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I: Ideal (𝓞 L₀)}
set_option maxHeartbeats 1600000 in
lemma small_point (hi : I ≠ 0) (f : InfinitePlace L₀ → ℝ)
    (hs : logN I + delta L₀/2 + 2*deg L₀ ≤ ∑ w, (w.mult:ℝ) * f w) :
    ∃ y ∈ I, y ≠ 0 ∧ ∀ w : InfinitePlace L₀, w (y:L₀) ≤ exp (f w) := by
  let g (w : InfinitePlace L₀) : ℝ≥0 := ⟨exp (f w),(exp_pos _).le⟩
  have hv : minkowskiBound L₀ (frac hi) < MeasureTheory.volume (convexBodyLT L₀ g) := by
    rw [convexBodyLT_volume]
    have he : (1:ℝ≥0∞) ≤ convexBodyLTFactor L₀ := by
      exact_mod_cast one_le_convexBodyLTFactor L₀
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (by simp) he)
    rw [← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top _ _).ne ENNReal.coe_ne_top,
      ENNReal.coe_toReal,NNReal.coe_prod]
    refine (minkowski_log hi).trans_le ((exp_le_exp.mpr hs).trans_eq ?_)
    rw [exp_sum]
    exact prod_congr rfl fun w _ => by rw [exp_nat_mul,NNReal.coe_pow]; rfl
  obtain ⟨u,hu,h₀,h⟩ := exists_ne_zero_mem_ideal_lt L₀ (frac hi) hv
  obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L₀)⁰ (I := I)).mp hu
  exact ⟨y,hy,fun e => h₀ (by rw [e,map_zero]),fun w => (h w).le⟩
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {K: ℝ} {F: StableField}
variable {e: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀] {σ: F.K →+* ℂ}
namespace Descent
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {v₁: 𝓞 L₀}
lemma ell_pos (σ : L₀ →+* ℂ) (hv : v₁ ≠ 0) : 0 < ‖emb σ v₁‖ :=
  norm_pos_iff.mpr (fun e => hv ((σ.injective.comp (IsFractionRing.injective (𝓞 L₀) L₀))
    (e.trans (map_zero (emb σ)).symm)))
end Descent
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
variable {v₀: 𝓞 F.K}
-- SpinningRepresentative
lemma flip_ne (hz : v₀ ≠ 0) : F.flip v₀ ≠ 0 := F.flip.map_ne_zero_iff.mpr hz
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {z: ℂ} {K: ℝ} {F: StableField}
variable {u: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
def Spins (z : 𝓞 F.K) (u : ℂ) : Prop := F.evalC z = u * F.evalC (F.flip z)
end Descent
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {g: Motion} {x: ℂ} {c: Comparison} {N: ℝ} {ι: Type} [Fintype ι] [DecidableEq ι]
variable {v w γ: ℂ} {h: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
namespace Packing
variable {M₀: Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀: Finset M₀} {b₀: Module.Basis ι ℤ M₀}
-- ScaledDifference
def generated (S₀ : Finset M₀) := Submodule.span ℤ (S₀ : Set M₀)
def toGenerated (S₀ : Finset M₀) (x : S₀) : generated S₀ :=
  ⟨x.val,Submodule.subset_span x.property⟩
lemma spans (S₀ : Finset M₀) :
    Submodule.span ℤ (Set.range (toGenerated S₀)) = ⊤ := by
  apply Submodule.map_injective_of_injective (generated S₀).subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_span,← Set.range_comp]
  change Submodule.span ℤ (Set.range (Subtype.val : S₀ → M₀)) = _
  rw [Subtype.range_val]
  rfl
set_option maxHeartbeats 1600000 in
lemma exists_tuple (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀) :
    ∃ v : ι → S₀, b₀.det (fun i => (v i).val) ≠ 0 := by
  by_contra! h
  let N := generated S₀
  have he : Module.finrank ℤ N = Fintype.card ι := hg.trans (Module.finrank_eq_card_basis b₀)
  let bN := (Module.finBasis ℤ N).reindex (Fintype.equivFinOfCardEq he.symm).symm
  let c := b₀.det.toMultilinearMap.compLinearMap (M₁ := fun _ => N) (fun _ => N.subtype)
  have hz : c = 0 := MultilinearMap.ext_of_span_eq_top
    (γ := fun _ : ι => S₀) (g := fun {_} => toGenerated S₀) (fun _ => spans S₀) h
  have hf := congrArg (fun f : MultilinearMap ℤ (fun _ : ι => N) ℤ => f bN) hz
  change b₀.det (Subtype.val ∘ bN) = 0 at hf
  let := N.finiteQuotientOfFreeOfRankEq hg
  have hn : 0 < Nat.card (M₀ ⧸ N) := Nat.card_pos
  rw [← Submodule.natAbs_det_basis_change b₀ N bN,hf] at hn
  exact (lt_irrefl _ hn)
lemma max_tuple (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀) :
    ∃ v : ι → M₀, (∀ i, v i ∈ S₀) ∧ b₀.det v ≠ 0 ∧
      ∀ i, ∀ x ∈ S₀, |b₀.det (Function.update v i x)| ≤ |b₀.det v| := by
  obtain ⟨v,hv⟩ := exists_tuple b₀ hg
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset (ι → S₀))
    (fun v => |b₀.det (fun i => (v i).val)|) ⟨v,mem_univ _⟩
  refine ⟨fun i => (w i).val,fun i => (w i).property,abs_pos.mp ?_,fun i x hx => ?_⟩
  · exact (abs_pos.mpr hv).trans_le (hw v (mem_univ _))
  have he : Function.update (fun i => (w i).val) i x =
      fun j => (Function.update w i ⟨x,hx⟩ j).val := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [he]
  exact hw _ (mem_univ _)
end Packing
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x: ℂ} {c: Comparison} {K: ℝ} {F: StableField} {ι: Type} [Fintype ι] [DecidableEq ι]
variable {v: ℂ} {a h: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
variable {v₀: 𝓞 F.K}
namespace Packing
variable {M₀: Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀: Finset M₀} {b₀: Module.Basis ι ℤ M₀} {x₀ y₀: M₀} {v₀: ι → M₀}
lemma coord (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) (a : ι → ℤ) (i : ι) :
    b₀.det (Function.update v i (∑ j, a j • v j)) = a i * b₀.det v := by
  rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i _ (by simp),
    AlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul]
  intro j _ h
  rw [AlternatingMap.map_update_smul,
    b₀.det.map_eq_zero_of_eq _ (i := j) (j := i) (by simp [h]) h,smul_zero]
lemma independent (hb : b₀.det v₀ ≠ 0) : LinearIndependent ℤ v₀ := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  have he := coord b₀ v₀ a i
  rw [ha,AlternatingMap.map_update_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hb
def triple (v : ι → M₀) (i : ι) := (3:ℤ) • v i
lemma triple_det (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) :
    b₀.det (triple v) = 3^Fintype.card ι * b₀.det v := by
  unfold triple
  rw [AlternatingMap.map_smul_univ _ (fun _ => (3:ℤ)),
    prod_const,card_univ,smul_eq_mul]
lemma separated (hb : b₀.det v₀ ≠ 0)
    (h : ∀ i, ∀ x ∈ S₀, |b₀.det (Function.update v₀ i x)| ≤ |b₀.det v₀|)
    (hx : x₀ ∈ S₀) (hy : y₀ ∈ S₀)
    (hd : x₀-y₀ ∈ Submodule.span ℤ (Set.range (triple v₀))) :
    x₀ = y₀ := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hd
  simp only [triple,smul_smul] at hc
  have hz (i : ι) : c i = 0 := by
    have he := coord b₀ v₀ (fun j => c j*3) i
    rw [hc,AlternatingMap.map_update_sub] at he
    have hu := (abs_sub _ _).trans (add_le_add (h i x₀ hx) (h i y₀ hy))
    rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 3)] at hu
    by_contra hn
    nlinarith [Int.one_le_abs hn,Int.one_le_abs hb]
  apply sub_eq_zero.mp
  simpa [hz] using hc.symm
end Packing
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y: ℂ} {H N K: ℝ} {F: StableField} {ι: Type} [Fintype ι] [DecidableEq ι]
variable {v: ℂ} {h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
variable {v₀: 𝓞 F.K}
namespace Packing
variable {M₀: Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀: Finset M₀} {A₀: Submodule ℤ M₀} {b₀: Module.Basis ι ℤ M₀} {v₀: ι → M₀}
set_option maxHeartbeats 1600000 in
lemma count_rel {N : Submodule ℤ M₀} (hl : N ≤ A₀) (hn : N.toAddSubgroup.index ≠ 0)
    (ha : ∀ x ∈ S₀, x ∈ A₀) (he : ∀ x ∈ S₀, ∀ y ∈ S₀, x-y ∈ N → x = y) :
    S₀.card * A₀.toAddSubgroup.index ≤ N.toAddSubgroup.index := by
  let K := A₀.toAddSubgroup
  let H := N.toAddSubgroup
  have eq := AddSubgroup.relIndex_mul_index (show H ≤ K from hl)
  have ht : H.relIndex K ≠ 0 := left_ne_zero_of_mul (eq.symm ▸ hn : H.relIndex K * K.index ≠ 0)
  let := Nat.finite_of_card_ne_zero (α := K ⧸ H.addSubgroupOf K) ht
  let f (x : S₀) : K := ⟨x.val,ha _ x.property⟩
  have hi : Function.Injective (fun x : S₀ => (↑(f x) : K ⧸ H.addSubgroupOf K)) := by
    intro x y hh
    exact Subtype.ext (he _ x.property _ y.property (QuotientAddGroup.eq_iff_sub_mem.mp hh))
  have hu : S₀.card ≤ H.relIndex K := by
    have H₁ := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_eq_fintype_card (α := S₀),Fintype.card_coe] at H₁
    exact H₁
  exact (Nat.mul_le_mul_right _ hu).trans_eq eq
lemma index_value (h : b₀.det v₀ ≠ 0) :
    (Submodule.span ℤ (Set.range v₀)).toAddSubgroup.index = (b₀.det v₀).natAbs := by
  have he := Submodule.natAbs_det_basis_change b₀ _ (Module.Basis.span (independent h))
  have hh : Subtype.val ∘ (Module.Basis.span (independent h)) = v₀ := by
    funext i
    rw [Function.comp_apply,Module.Basis.span_apply]
  rw [hh] at he
  exact he.symm
lemma pack_full (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀)
    (ha : ∀ x ∈ S₀, x ∈ A₀) :
    ∃ v : ι → M₀, (∀ i, v i ∈ S₀) ∧
      S₀.card * A₀.toAddSubgroup.index ≤ 3^Fintype.card ι * (b₀.det v).natAbs := by
  obtain ⟨v,hv,hb,h⟩ := max_tuple b₀ hg
  have : b₀.det (triple v) ≠ 0 := by rw [triple_det]; exact mul_ne_zero (by positivity) hb
  have hn : Submodule.span ℤ (Set.range (triple v)) ≤ A₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact A₀.smul_mem _ (ha _ (hv i))
  have hi := index_value this
  have he := count_rel hn (by rw [hi]; exact Int.natAbs_ne_zero.mpr this) ha
    (fun _ hx _ hy => separated hb h hx hy)
  rw [hi,triple_det,Int.natAbs_mul,Int.natAbs_pow] at he
  exact ⟨v,hv,he⟩
end Packing
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y z: ℂ} {H K: ℝ} {m: ℕ}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
namespace Packing
variable {M₀: Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀: Finset M₀} {A₀: Submodule ℤ M₀}
set_option maxHeartbeats 1600000 in
lemma pack_thin (hm : 1 ≤ m) (hg : Module.finrank ℤ (generated S₀) < Module.finrank ℤ M₀)
    (ha : ∀ x ∈ S₀, x ∈ A₀)
    (he : ∀ x ∈ S₀, ∀ y ∈ S₀, ∀ z ∈ A₀, x-y = m • z → x = y) :
    S₀.card ≤ m^(Module.finrank ℤ M₀-1) := by
  let H := generated S₀
  have hl : H ≤ A₀ := Submodule.span_le.mpr (fun x hx => ha _ hx)
  let K : AddSubgroup H := (nsmulAddMonoidHom m).range
  have hk : K.index = m ^ Module.finrank ℤ H := AddSubgroup.index_range_nsmul _ _
  have hn : K.index ≠ 0 := hk.symm ▸ pow_ne_zero _ (Nat.ne_of_gt hm)
  let := Nat.finite_of_card_ne_zero (α := H ⧸ K) hn
  have hi : Function.Injective (fun x : S₀ => (↑(toGenerated S₀ x) : H ⧸ K)) := by
    intro x y h
    obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    apply Subtype.ext
    apply he _ x.property _ y.property z.val (hl z.property)
    exact congrArg Subtype.val hz.symm
  have he' := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := S₀),Fintype.card_coe] at he'
  exact (show S₀.card ≤ K.index from he').trans (hk.le.trans
    (Nat.pow_le_pow_right hm (Nat.le_sub_one_of_lt hg)))
end Packing
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {K: ℝ} {F: StableField} {ι: Type} [Fintype ι] [DecidableEq ι]
variable {v: ℂ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀] {σ: F.K →+* ℂ}
namespace Descent
open scoped IntermediateField
namespace Packing
abbrev Id (K : Type) [Field K] := K →+* ℂ
def fullBasis (K : Type) [Field K] [NumberField K] :
    Module.Basis (Id K) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis (RingOfIntegers.basis K),
      RingOfIntegers.rank,Embeddings.card]))
def cols (v : Id L₀ → 𝓞 L₀) : Matrix (Id L₀) (Id L₀) ℂ :=
  Matrix.of fun i σ => emb σ (v i)
lemma discr_cast (v : ι → 𝓞 L₀) :
    (Algebra.discr ℤ v:ℚ) = Algebra.discr ℚ (fun i => (v i:L₀)) := by
  have he : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ (fun i => (v i:L₀)) := by
    ext i j
    change (Algebra.trace ℤ (𝓞 L₀) (v i * v j):ℚ) = _
    rw [trace_cast,Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    rfl
  rw [Algebra.discr,Algebra.discr,← he,← RingHom.map_det]
  rfl
lemma det_eq (v : Id L₀ → 𝓞 L₀) :
    ‖(cols v).det‖ = ((fullBasis L₀).det v).natAbs * exp (delta L₀/2) := by
  have ht := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
    (fun i => (v i:L₀)) (RingHom.equivRatAlgHom L₀ ℂ)
  have hc := Algebra.discr_of_matrix_vecMul (fullBasis L₀) ((fullBasis L₀).toMatrix v)
  rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,← Module.Basis.det_apply] at hc
  rw [← discr_cast,hc] at ht
  have hh : (cols v).det^2 = (((fullBasis L₀).det v:ℂ)^2 * (NumberField.discr L₀:ℂ)) := by
    simp only [map_intCast,map_mul,map_pow,Int.cast_mul,Int.cast_pow] at ht
    exact ht.symm
  rw [← sq_eq_sq₀ (by positivity) (by positivity), ← norm_pow,hh,
    norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
    mul_pow,exp_half,Real.sq_sqrt (exp_pos _).le,exp_delta]
  simp
end Packing
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x: ℂ} {X K: ℝ} {F: StableField}
variable {v: ℂ} {h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀] {σ: F.K →+* ℂ}
namespace Descent
open scoped IntermediateField
namespace Packing
variable {S₀: Finset (𝓞 L₀)} {I: Ideal (𝓞 L₀)} {f: Id L₀ → ℝ}
set_option maxHeartbeats 1600000 in
lemma det_bound {v : Id L₀ → 𝓞 L₀} (h : ∀ i σ, ‖emb σ (v i)‖ ≤ exp (f σ)) :
    ‖(cols v).det‖ ≤ exp (deg L₀^2 + ∑ σ, f σ) := by
  rw [Matrix.det_apply',exp_add,exp_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Id L₀), ∏ σ, exp (f σ) := by
      refine sum_le_sum fun σ _ => ?_
      have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [norm_mul,hs,one_mul,norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => h _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Embeddings.card]
      gcongr
      refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
      rw [Nat.cast_pow]
      have hp : deg L₀ ≤ exp (deg L₀) := by linarith [add_one_le_exp (deg L₀)]
      exact (pow_le_pow_left₀ (deg_pos L₀).le hp _).trans_eq (by rw [← exp_nat_mul,sq]; rfl)
def Contained (I : Ideal (𝓞 L₀)) (S₀ : Finset (𝓞 L₀)) (f : Id L₀ → ℝ) :=
  ∀ x ∈ S₀, x ∈ I ∧ ∀ σ, ‖emb σ x‖ ≤ exp (f σ)
set_option maxHeartbeats 1600000 in
lemma box_full (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (h : Module.finrank ℤ (generated S₀) = Module.finrank ℤ (𝓞 L₀)) :
    (S₀.card:ℝ) ≤ exp (X + deg L₀^2 + 2*deg L₀ - delta L₀/2) := by
  obtain ⟨v,hv,hc⟩ := pack_full (fullBasis L₀) h (A₀ := I.restrictScalars ℤ)
    (fun x hx => (hs _ hx).1)
  rw [Embeddings.card] at hc
  have hp : (S₀.card:ℝ) * Ideal.absNorm I ≤
      3^Module.finrank ℚ L₀ * ((fullBasis L₀).det v).natAbs := by
    rw [Ideal.absNorm_apply]
    exact_mod_cast hc
  have hb := det_bound (v := v) (fun i σ => (hs _ (hv i)).2 σ)
  have h3 : (3:ℝ)^Module.finrank ℚ L₀ ≤ exp (2*deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (show (3:ℝ) ≤ exp 2 by
      linarith [add_one_le_exp 2]) _).trans_eq ?_
    rw [← exp_nat_mul,mul_comm]; rfl
  apply le_of_mul_le_mul_right _ (exp_pos (logN I))
  apply le_of_mul_le_mul_right _ (exp_pos (delta L₀/2))
  calc
    _ ≤ 3^Module.finrank ℚ L₀ * ‖(cols v).det‖ := by
      rw [det_eq,← mul_assoc,exp_logN hi]
      exact mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ ≤ exp (2*deg L₀) * exp (deg L₀^2 + ∑ σ, f σ) :=
      mul_le_mul h3 hb (norm_nonneg _) (exp_pos _).le
    _ ≤ _ := by simp only [← exp_add,exp_le_exp]; linarith
end Packing
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y z: ℂ} {s: Segment} {X K: ℝ} {m: ℕ} {F: StableField}
variable {v: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀] {σ: F.K →+* ℂ}
namespace Descent
open scoped IntermediateField
namespace Packing
variable {S₀: Finset (𝓞 L₀)} {I: Ideal (𝓞 L₀)} {f: Id L₀ → ℝ}
lemma norm_ideal {v : 𝓞 L₀} (hv : v ≠ 0) (hi : v ∈ I) :
    (Ideal.absNorm I:ℝ) ≤ ∏ σ : Id L₀, ‖emb σ v‖ := by
  rw [← integral_norm]
  apply Nat.cast_le.mpr
  exact Nat.le_of_dvd (Rotation.norm_pos hv) (map_dvd _ (Ideal.dvd_span_singleton.mpr hi))
set_option maxHeartbeats 1600000 in
lemma scaled_diff (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (hm : 3*exp (X/deg L₀) ≤ m) (x : 𝓞 L₀) (h₁ : x ∈ S₀) (y : 𝓞 L₀) (h₂ : y ∈ S₀)
    (z : 𝓞 L₀) (hz : z ∈ I) (he : x-y = m • z) : x = y := by
  by_contra hne
  have hz' : z ≠ 0 := by rintro rfl; exact hne (sub_eq_zero.mp (by simpa using he))
  have hu (σ : Id L₀) : exp (X/deg L₀) * ‖emb σ z‖ < exp (f σ) := by
    have ht := (norm_sub_le (emb σ x) (emb σ y)).trans
      (add_le_add ((hs _ h₁).2 σ) ((hs _ h₂).2 σ))
    rw [← map_sub,he,nsmul_eq_mul,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hm (norm_nonneg (emb σ z)),exp_pos (f σ)]
  have ht := prod_lt_prod_of_nonempty (s := univ)
    (fun σ _ => mul_pos (exp_pos (X/deg L₀)) (ell_pos σ hz')) (fun σ _ => hu σ) univ_nonempty
  rw [prod_mul_distrib, prod_const,card_univ,Embeddings.card,← exp_nat_mul,← exp_sum,
    show (Module.finrank ℚ L₀:ℝ) = deg L₀ from rfl,mul_div_cancel₀ _ (deg_pos L₀).ne'] at ht
  have hh := ht.trans_le (exp_le_exp.mpr hx)
  rw [exp_add,exp_logN hi,mul_comm _ (exp X)] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_left (norm_ideal hz' hz) (exp_pos _).le)
set_option maxHeartbeats 1600000 in
lemma box_bound (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (hl : deg L₀*delta L₀/2 ≤ X) :
    (S₀.card:ℝ) ≤ exp (X + deg L₀^2 + 2*deg L₀ - delta L₀/2) := by
  rcases (generated S₀).finrank_le.eq_or_lt with hh|hh
  · exact box_full hi hs hx hh
  have hd := deg_pos L₀
  have hd' : 1 ≤ Module.finrank ℚ L₀ := Module.finrank_pos
  have hx' : delta L₀/2 ≤ X/deg L₀ := (le_div_iff₀ hd).mpr (by linarith)
  have he := one_le_exp (le_trans (div_nonneg (PrimeMass.discr_log_nonneg L₀) (by norm_num)) hx')
  let m := ⌈3*exp (X/deg L₀)⌉₊
  have hm : 3*exp (X/deg L₀) ≤ m := Nat.le_ceil _
  have hm' : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  have hk : (m:ℝ) ≤ exp (2+X/deg L₀) := by
    have hu : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]; nlinarith [add_one_le_exp 1]
    rw [exp_add]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*exp (X/deg L₀))).le.trans
      (by linarith only [he,mul_le_mul_of_nonneg_right hu (exp_pos (X/deg L₀)).le])
  have hb := pack_thin hm' hh (A₀ := I.restrictScalars ℤ) (fun x hx => (hs _ hx).1)
    (scaled_diff hi hs hx hm)
  rw [RingOfIntegers.rank] at hb
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
  rw [← exp_nat_mul,Nat.cast_sub hd',Nat.cast_one,exp_le_exp]
  change (deg L₀-1)*(2+X/deg L₀) ≤ _
  linarith only [mul_div_cancel₀ X hd.ne',hx',sq_nonneg (deg L₀)]
end Packing
end Descent
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
variable {K: Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
-- Exponents
lemma sizeI_of_dvd {J : NZ K} {I : Ideal (𝓞 K)} (hd : I ∣ J.val) :
    (Ideal.absNorm I : ℝ) ≤ sizeI J :=
  Nat.cast_le.mpr (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J)
    (map_dvd Ideal.absNorm hd))
lemma ord_log_le (J : NZ K) (p : Place K) :
    (ord p J.val:ℝ) * Real.log (primeSize p) ≤ Real.log (sizeI J) := by
  have hh := sizeI_of_dvd (J := J) (pow_multiplicity_dvd p.asIdeal J.val)
  rw [map_pow,Nat.cast_pow] at hh
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (primeSize_pos _) _) hh
def large (J : NZ K) (Y : ℝ) := (places K (sizeI J)).filter
  (fun p => Y < Real.log (primeSize p) ∧ p.asIdeal ∣ J.val)
lemma mem_large {p : Place K} {J : NZ K} {Y : ℝ} :
    p ∈ large J Y ↔ Y < Real.log (primeSize p) ∧ p.asIdeal ∣ J.val := by
  rw [large,mem_filter,mem_places]
  exact ⟨And.right,fun h => ⟨sizeI_of_dvd h.2,h⟩⟩
lemma card_large {J : NZ K} {Y : ℝ} {m : ℕ} (hy : 0 < Y)
    (h : Real.log (sizeI J) ≤ m * Y) : (large J Y).card ≤ m := by
  have hf : (large J Y).filter (fun p => p.asIdeal ∣ J.val) = large J Y :=
    filter_true_of_mem (fun p hp => (mem_large.mp hp).2)
  have hh := sum_log_primes_dvd J (large J Y)
  rw [hf] at hh
  have ha := sum_le_sum (s := large J Y) (fun p hp => (mem_large.mp hp).1.le)
  rw [sum_const,nsmul_eq_mul] at ha
  exact Nat.cast_le (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ hy).mp ((ha.trans hh).trans h))
end Erdos89.Lattice
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {g: Motion} {p: ℂ} {c: Comparison} {J K: ℝ} {k: ℕ}
variable {e h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
namespace Counting
variable {P₀: Finset (Place L₀)} {p₀: Place L₀} {A₀: Finset (Ideal (𝓞 L₀))} {I J': Ideal (𝓞 L₀)}
-- ExceptionalDivisors
def Supported (P₀ : Finset (Place L₀)) (I : Ideal (𝓞 L₀)) : Prop :=
  I ≠ 0 ∧ ∀ p : Place L₀, p.asIdeal ∣ I → p ∈ P₀
lemma Supported.vanish (hi : Supported P₀ I) (hp : p₀ ∉ P₀) :
    ord p₀ I = 0 := multiplicity_eq_zero.mpr (mt (hi.2 _) hp)
lemma Supported.fact (hi : Supported P₀ I) : ∏ p ∈ P₀, p.asIdeal ^ ord p I = I := by
  refine Eq.trans (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi.1)
  intro p hp
  by_contra hn
  exact hp (by simp only [hi.vanish hn,pow_zero])
lemma Supported.cost (hi : Supported P₀ I) :
    logN I = ∑ p ∈ P₀, (ord p I:ℝ)*log (primeSize p) := by
  have he := congrArg (fun J : Ideal (𝓞 L₀) => (Ideal.absNorm J:ℝ)) hi.fact
  simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] at he
  rw [logN,← he,log_prod]
  · simp only [log_pow,primeSize]
  exact fun p _ => pow_ne_zero _ (primeSize_pos p).ne'
lemma Supported.restr (hi : Supported P₀ I) (hj : Supported P₀ J')
    (he : ∀ p ∈ P₀, ord p I = ord p J') : I = J' := by
  rw [← hi.fact,← hj.fact]
  exact prod_congr rfl fun p hp => by rw [he p hp]
set_option maxHeartbeats 1600000 in
lemma euler (h : ∀ I ∈ A₀, Supported P₀ I) (f : Place L₀ → ℕ → ℝ)
    (hf : ∀ p i, 0 ≤ f p i) (g : Place L₀ → ℝ) (hg : ∀ p ∈ P₀,
      ∀ k, ∑ i ∈ range k, f p i ≤ g p) :
    ∑ I ∈ A₀, ∏ p ∈ P₀, f p (ord p I) ≤ ∏ p ∈ P₀, g p := by
  let K := A₀.sup fun I => P₀.sup fun p => ord p I
  let tag (I : Ideal (𝓞 L₀)) (p : P₀) := ord p.val I
  have ht : Set.InjOn tag A₀ := by
    intro I hi J hj e
    exact (h I hi).restr (h J hj) fun p hp => congrFun e ⟨p,hp⟩
  let weight (c : P₀ → ℕ) := ∏ p, f p.val (c p)
  have he : ∑ I ∈ A₀, ∏ p ∈ P₀, f p (ord p I) = ∑ c ∈ A₀.image tag, weight c := by
    rw [sum_image ht]
    exact sum_congr rfl fun I _ => prod_attach P₀ (fun p => f p (ord p I)) |>.symm
  rw [he, ← prod_attach P₀ g]
  have hs : A₀.image tag ⊆ Fintype.piFinset (fun _ : P₀ => range (K+1)) := by
    intro c hc
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hc
    apply Fintype.mem_piFinset.mpr
    intro p
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.le_sup (f := fun q => ord q I) p.property).trans (Finset.le_sup (f := fun J => P₀.sup fun q => ord q J) hi)))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => hf _ _)).trans ?_
  have hprod := prod_univ_sum (fun _ : P₀ => range (K+1)) (fun p i => f p.val i)
  rw [← hprod]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => hf _ _) (fun p _ => hg _ p.property _)
end Counting
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {k: ℕ}
variable {a h Z: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
namespace Counting
variable {P₀: Finset (Place L₀)} {A₀: Finset (Ideal (𝓞 L₀))} {I: Ideal (𝓞 L₀)}
def debt (a : ℝ) (p : Place L₀) := 1/(exp (a*log (primeSize p))-1)
lemma log_prime (p : Place L₀) : 1/2 ≤ log (primeSize p) :=
  (show 1/2 ≤ log (2:ℝ) by linarith [log_two_gt_d9]).trans
    (log_le_log (by norm_num) (two_le_primeSize p))
lemma geo_bound (hz : 0 < Z) (k : ℕ) :
    ∑ j ∈ range k, exp (-Z)^j ≤ exp (1/(exp Z-1)) := by
  have h₁ := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  have h₂ := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have h := geom_sum_mul_neg (exp (-Z)) k
  refine le_trans ?_ (add_one_le_exp _)
  apply le_of_mul_le_mul_right _ h₂
  rw [h]
  refine (sub_le_self _ (by positivity)).trans_eq ?_
  rw [exp_neg]
  have he := exp_pos Z
  field_simp
  <;> ring
lemma harmonic_bound (hs : ∀ I ∈ A₀, Supported P₀ I) (ha : 0 < a) :
    ∑ I ∈ A₀, exp (-a*logN I) ≤ exp (∑ p ∈ P₀, debt a p) := by
  let f (p : Place L₀) (j : ℕ) := exp (-(a*log (primeSize p))) ^ j
  have hg : ∀ p ∈ P₀, ∀ k, ∑ i ∈ range k, f p i ≤ exp (debt a p) :=
    fun p _ k => geo_bound (mul_pos ha (Real.log_pos (one_lt_primeSize p))) k
  rw [exp_sum]
  refine le_trans ?_ (euler hs f (fun _ _ => pow_nonneg (exp_pos _).le _) _ hg)
  refine sum_le_sum fun I hI => le_of_eq ?_
  rw [(hs I hI).cost,Finset.mul_sum,exp_sum]
  exact prod_congr rfl fun p _ => by unfold f; rw [← exp_nat_mul]; congr 1; ring
end Counting
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {Y: ℝ} {n: ℕ}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
namespace Counting
variable {P₀: Finset (Place L₀)}
open Erdos89.FinitePlace
lemma interval_prime (h : ∀ p ∈ P₀, Y ≤ log (prime p) ∧ log (prime p) ≤ 2*Y)
    (hy : 0 ≤ Y) : ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ 4*deg L₀ := by
  refine (Levels.multiplicity P₀).weight (deg_pos L₀).le (one_le_exp hy)
    (fun p _ => natPrime p) fun p hp => ?_
  have h0 : (0:ℝ) < prime p := by exact_mod_cast (natPrime p).pos
  rw [sq,← exp_add,← two_mul]
  exact ⟨(le_log_iff_exp_le h0).mp (h p hp).1,(log_le_iff_le_exp h0).mp (h p hp).2⟩
lemma split_prime (n : ℕ) (h : ∀ p ∈ P₀, log (prime p) ≤ (1/2)*2^n) :
    ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ n*(4*deg L₀) := by
  induction n generalizing P₀ with
  | zero =>
    have he : P₀ = ∅ := eq_empty_of_forall_notMem (fun p hp => by
      have ht := log_le_log (show (0:ℝ) < 2 by norm_num)
        (show (2:ℝ) ≤ prime p by exact_mod_cast (natPrime p).two_le)
      linarith [h p hp,log_two_gt_d9])
    simp [he]
  | succ n ih =>
    rw [← sum_filter_add_sum_filter_not P₀ (fun p => log (prime p) ≤ (1/2)*2^n),
      Nat.cast_succ,add_mul,one_mul]
    refine add_le_add (ih (fun p hp => (mem_filter.mp hp).2))
      (interval_prime (Y := (1/2)*2^n) ?_ (by positivity))
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine ⟨(lt_of_not_ge he).le,?_⟩
    rw [pow_succ] at h
    linarith [h p hp]
end Counting
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {X: ℝ} {n: ℕ}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
namespace Counting
variable {P₀: Finset (Place L₀)}
open Erdos89.FinitePlace
lemma prime_sum (hx : 0 ≤ X) (h : ∀ p ∈ P₀, log (prime p) ≤ X) :
    ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ (12+8*log (X+1))*deg L₀ := by
  have hl : 0 ≤ log (X+1) := log_nonneg (by linarith)
  let n := ⌈2*(1+log (X+1))⌉₊
  have hn : 2*(1+log (X+1)) ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 2*(1+log (X+1))+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have he : X ≤ 1/2*2^n := by
    have ht : log 2 + log (X+1) ≤ n * log 2 := by
      nlinarith [log_two_gt_d9,log_two_lt_d9]
    apply_fun Real.exp at ht using exp_monotone
    rw [exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),exp_log (by positivity)] at ht
    linarith only [ht]
  refine (split_prime n (fun p hp => (h p hp).trans he)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (deg_pos _).le
lemma rat_pos (p : Place L₀) : (0:ℝ) < prime p := by exact_mod_cast (natPrime p).pos
lemma rat_size (p : Place L₀) : (prime p:ℝ) ≤ primeSize p :=
  Nat.cast_le.mpr (Levels.prime_le_norm p)
end Counting
end Descent
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {K: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
variable {v₀: 𝓞 F.K}
open Counting
-- CountRotations
lemma eval_ne (hv : v₀ ≠ 0) : F.evalC v₀ ≠ 0 :=
  fun h => hv (F.evalC_injective (h.trans (map_zero _).symm))
end Descent
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y z: ℂ} {K: ℝ} {F: StableField}
variable {u: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
open Erdos89.FinitePlace
-- OverlapFree
lemma mul_conjugate (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  simp
lemma nonfix (h : Nonreal F) : ∃ z ∈ F.K, z ≠ conj z := by
  by_contra! hf
  exact h (AlgEquiv.ext fun z => Subtype.ext (hf z z.property).symm)
lemma hilbert (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ z ∈ F.K, z ≠ 0 ∧ z = u * conj z := by
  by_cases he : u = -1
  · obtain ⟨z,hz,hz'⟩ := nonfix h
    refine ⟨z - conj z,F.K.sub_mem hz (F.stable _ hz),sub_ne_zero.mpr hz',?_⟩
    rw [he,map_sub,Complex.conj_conj]
    ring
  refine ⟨u+1,F.K.add_mem hu F.K.one_mem,fun hz => he (eq_neg_of_add_eq_zero_left hz),?_⟩
  rw [map_add,map_one,mul_add,mul_conjugate hn,mul_one,add_comm]
lemma integer_pair (h : z ∈ F.K) :
    ∃ x y : 𝓞 F.K, y ≠ 0 ∧ F.evalC x = z * F.evalC y := by
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (𝓞 F.K) (pick F z)
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hy
  refine ⟨x,y,hn,?_⟩
  have hh : F.evalC x / F.evalC y = z := by
    change F.K.subtype ((x:F.K)/(y:F.K)) = _
    rw [show (x:F.K)/(y:F.K) = pick F z from he]
    exact pick_spec h
  exact (div_eq_iff (eval_ne hn)).mp hh
lemma spin_exists (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ z : 𝓞 F.K, z ≠ 0 ∧ Spins z u := by
  obtain ⟨z,hz,hz',he⟩ := hilbert h hu hn
  obtain ⟨x,y,hy,hxy⟩ := integer_pair hz
  have hx : x ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hz' (eval_ne hy)) (hxy.symm.trans (map_zero _))
  refine ⟨x * F.flip y,mul_ne_zero hx (flip_ne hy),?_⟩
  rw [Spins,map_mul F.flip,F.flip_inv,map_mul,map_mul,StableField.eval_flip,
    StableField.eval_flip,hxy,map_mul]
  calc
    _ = u * conj z * F.evalC y * conj (F.evalC y) := by rw [← he]
    _ = _ := by ring
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {K: ℝ} {F: StableField}
variable {u v: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
variable {v₀: 𝓞 F.K}
open Erdos89.FinitePlace
variable {p₀: Place F.K} {w₀: 𝓞 F.K}
def step (F : StableField) (u : ℂ) (p : Place F.K) : ℤ := -(rates F u p).log
lemma step_iff (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0) :
    step F u p₀ = step F v p₀ ↔ rates F u p₀ = rates F v p₀ := by
  rw [step,step,neg_inj]
  exact ⟨fun he => by rw [← WithZero.exp_log (rates_ne hu hu' p₀),he,WithZero.exp_log
    (rates_ne hv hv' p₀)],fun he => by rw [he]⟩
lemma step_mul (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0) (p : Place F.K) :
    step F (u*v) p = step F u p + step F v p := by
  have he : rates F (u*v) p = rates F u p * rates F v p := by
    rw [rates,pick_mul hu hv,map_mul]; rfl
  rw [step,step,step,he,WithZero.log_mul (rates_ne hu hu' p) (rates_ne hv hv' p),neg_add]
lemma step_eval (hz : v₀ ≠ 0) (p : Place F.K) :
    step F (F.evalC v₀) p = (ord p (principal v₀):ℤ) := by
  have he : pick F (F.evalC v₀) = (v₀:F.K) :=
    Subtype.ext (pick_spec (show F.evalC v₀ ∈ F.K from (v₀:F.K).property))
  unfold step rates
  rw [he]
  change -(p.valuation F.K (algebraMap (𝓞 F.K) F.K v₀)).log = _
  rw [p.valuation_of_algebraMap,p.intValuation_eq_exp_neg_multiplicity hz,
    WithZero.log_exp,neg_neg]; rfl
lemma step_eq (hu : u ∈ F.K) (hu' : u ≠ 0) (hx : v₀ ≠ 0)
    (he : F.evalC w₀ = u * F.evalC v₀) (p : Place F.K) :
    step F u p = (ord p (principal w₀):ℤ) - ord p (principal v₀) := by
  have hw : w₀ ≠ 0 := by
    intro h
    exact (mul_ne_zero hu' (eval_ne hx)) (he.symm.trans (by rw [h,map_zero]))
  rw [← step_eval hw,he,step_mul hu (show F.evalC v₀ ∈ F.K from (v₀:F.K).property) hu' (eval_ne hx),step_eval hx,add_sub_cancel_right]
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p z: ℂ} {K: ℝ} {F: StableField}
variable {u: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
variable {v₀: 𝓞 F.K}
open Erdos89.FinitePlace
lemma ord_flip (hz : v₀ ≠ 0) (p : Place F.K) :
    ord p (principal (F.flip v₀)) = ord (F.mirror.act p) (principal v₀) := by
  have ht := ord_span_map F.flip (mapped F.flip p) hz
  rw [mapped_twice F.flip_inv] at ht
  exact ht
lemma spin_eq (hu : u ∈ F.K) (hn : ‖u‖ = 1) (hz : v₀ ≠ 0) (he : Spins v₀ u)
    (p : Place F.K) :
    step F u p = (ord p (principal v₀):ℤ) - ord (F.mirror.act p) (principal v₀) := by
  rw [step_eq hu (nz_of_unit hn) (flip_ne hz) he p,ord_flip hz]
lemma reverse_order (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (p : Place F.K) : step F u (F.mirror.act p) = -step F u p := by
  obtain ⟨z,hz,he⟩ := spin_exists h hu hn
  rw [spin_eq hu hn hz he,spin_eq hu hn hz he,F.mirror.inv]
  ring
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {S: Finset Comparison} {p: ℂ} {s: Segment} {n: ℕ}
variable {a h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
open Erdos89.FinitePlace
lemma ord_prime (p q : Place L₀) :
    ord p q.asIdeal = if p = q then 1 else 0 := by
  by_cases h : p = q
  · rw [if_pos h,h,ord,multiplicity_self]
  rw [if_neg h,ord,multiplicity_eq_zero]
  exact fun hd => p.prime.not_isUnit ((p.isCoprime_of_ne q h).isUnit_of_dvd hd)
lemma ord_one (p : Place L₀) : ord p 1 = 0 :=
  multiplicity_eq_zero.mpr fun h => p.prime.not_isUnit (isUnit_of_dvd_one h)
lemma ord_pow {I : Ideal (𝓞 L₀)} (hi : I ≠ 0) (p : Place L₀) (n : ℕ) :
    ord p (I ^ n) = n * ord p I := by
  induction n with
  | zero => rw [pow_zero,ord_one,zero_mul]
  | succ n ih =>
    rw [pow_succ,ord_mul _ (pow_ne_zero n hi) hi,ih,Nat.succ_mul]
lemma ord_prod {α : Type} {A₀ : Finset α} {f : α → Ideal (𝓞 L₀)}
    (hf : ∀ i ∈ A₀, f i ≠ 0) (p : Place L₀) :
    ord p (∏ i ∈ A₀, f i) = ∑ i ∈ A₀, ord p (f i) := by
  induction A₀ using Finset.induction_on with
  | empty => rw [prod_empty,ord_one,sum_empty]
  | @insert a s ha ih =>
    rw [forall_mem_insert] at hf
    rw [prod_insert ha, sum_insert ha,ord_mul _ hf.1 (prod_ne_zero_iff.mpr hf.2),ih hf.2]
lemma ord_factors (p : Place L₀) (A₀ : Finset (Place L₀)) (f : Place L₀ → ℕ) :
    ord p (∏ q ∈ A₀, q.asIdeal ^ f q) = if p ∈ A₀ then f p else 0 := by
  rw [ord_prod (fun q _ => pow_ne_zero _ q.prime.ne_zero)]
  simp only [ord_pow (IsDedekindDomain.HeightOneSpectrum.prime _).ne_zero,ord_prime,
    mul_ite,mul_one,mul_zero,sum_ite_eq]
def factors (S : Finset (Place L₀)) := ∏ p ∈ S, p.asIdeal
def price (S : Finset (Place L₀)) := ∑ p ∈ S, log (primeSize p)
lemma factors_ne (S : Finset (Place L₀)) : factors S ≠ 0 :=
  prod_ne_zero_iff.mpr fun p _ => p.prime.ne_zero
lemma price_log (S : Finset (Place L₀)) : logN (factors S) = price S := by
  rw [logN,factors,map_prod,Nat.cast_prod]
  exact log_prod fun p _ => (primeSize_pos p).ne'
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {S: Finset Comparison} {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
open Erdos89.FinitePlace
def barred (F : StableField) (S : Finset (Place F.K)) := S ∪ S.image F.mirror.act
lemma barred_size (S : Finset (Place F.K)) : (barred F S).card ≤ 2*S.card :=
  (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add le_rfl card_image_le)
end Descent
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {Q A: Finset ℂ} {g: Motion} {x y t z: ℂ} {s: Segment} {C K: ℝ}
variable {u v: ℂ} {a T: ℝ} {i j: ℕ} {G: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α ι₀: Type} {Q₀: Finset ι₀} {W₀: ι₀ → ℝ}
-- FamilyError
structure Phase (A : AddSubgroup ℂ) (φ : ℂ → ℂ) : Prop where
  unit : ∀ z, ‖φ z‖ = 1
  add : ∀ x ∈ A, ∀ y ∈ A, φ (x+y) = φ x*φ y
lemma two_term {s t u v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*(s*u)*(t*v) ≤ s*u^2*t+t*v^2*s := by
  linarith only [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u-v))]
set_option maxHeartbeats 1600000 in
lemma schur_sum {K : ι₀ → ι₀ → ℝ} (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i)
    (hn : ∀ i ∈ Q₀, ∀ j ∈ Q₀, 0 ≤ K i j)
    (hs : ∀ i ∈ Q₀, ∀ j ∈ Q₀, K i j = K j i)
    (hr : ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * K i j ≤ C)
    (v : ι₀ → ℝ) :
    ∑ i ∈ Q₀, ∑ j ∈ Q₀, (W₀ i*v i)*(W₀ j*v j)*K i j ≤
      C * ∑ i ∈ Q₀, W₀ i*(v i)^2 := by
  let g i j := W₀ i*(v i)^2 * (W₀ j*K i j)
  have h₀ : ∑ i ∈ Q₀, ∑ j ∈ Q₀, g i j ≤ C * ∑ i ∈ Q₀, W₀ i*(v i)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    unfold g
    rw [← Finset.mul_sum,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hr _ hi) (mul_nonneg (hw _ hi) (sq_nonneg _))
  have h₁ : 2 * (∑ i ∈ Q₀, ∑ j ∈ Q₀, (W₀ i*v i)*(W₀ j*v j)*K i j) ≤
      ∑ i ∈ Q₀, ∑ j ∈ Q₀, (g i j + g j i) := by
    simp only [Finset.mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    unfold g
    rw [hs j hj i hi]
    linarith only [mul_le_mul_of_nonneg_right
      (two_term (u := v i) (v := v j) (hw i hi) (hw j hj)) (hn i hi j hj)]
  simp only [sum_add_distrib] at h₁
  have he := sum_comm (s := Q₀) (t := Q₀) (f := g)
  linarith only [h₀,h₁,he]
def corr {α : Type} (G : Finset α) (f g : α → ℂ) :=
  ∑ x ∈ G, f x * conj (g x)
lemma corr_swap {f g : α → ℂ} (G : Finset α) :
    ‖corr G f g‖ = ‖corr G g f‖ := by
  rw [← Complex.norm_conj (corr G f g)]
  simp only [corr,map_sum,map_mul,starRingEnd_self_apply,mul_comm]
def Energy (Q : Finset ι₀) (W : ι₀ → ℝ) (a : ι₀ → ℂ) :=
  ∑ i ∈ Q, W i * ‖a i‖^2
def blend (Q : Finset ι₀) (W : ι₀ → ℝ) (a : ι₀ → ℂ) (f : ι₀ → α → ℂ) (x : α) :=
  ∑ i ∈ Q, W i * a i * f i x
lemma schur {T : Finset α} {f : ι₀ → α → ℂ} (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i)
    (hr : ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * ‖corr T (f i) (f j)‖ ≤ C) (a : ι₀ → ℂ) :
    ∑ x ∈ T, ‖blend Q₀ W₀ a f x‖^2 ≤ C * Energy Q₀ W₀ a := by
  have he := Beat.gram_sum Q₀ T (fun x i => f i x) (fun i => (W₀ i:ℂ)*a i)
  unfold blend
  rw [← abs_of_nonneg (by positivity : 0 ≤ ∑ x ∈ T, ‖∑ i ∈ Q₀, (W₀ i:ℂ)*a i*f i x‖^2),
    ← Real.norm_eq_abs,← Complex.norm_real,he]
  refine (norm_sum_le ..).trans (le_trans ?_ (schur_sum (K := fun i j => ‖corr T (f i) (f j)‖)
    hw (fun _ _ _ _ => norm_nonneg _) (fun _ _ _ _ => corr_swap _) hr (fun i => ‖a i‖)))
  refine sum_le_sum fun i hi => (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real, Real.norm_of_nonneg (hw i hi),
    Real.norm_of_nonneg (hw j hj)]
  exact le_rfl
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {B: Finset ℂ} {x y t z: ℂ} {s: Segment} {m: ℕ}
variable {h T: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type} {A₀: AddSubgroup ℂ} {Ξ Ψ: ℂ → ℂ}
lemma Phase.zero (h : Phase A₀ Ξ) : Ξ 0 = 1 := by
  have ht := h.add _ A₀.zero_mem _ A₀.zero_mem
  rw [zero_add] at ht
  exact (mul_left_cancel₀ (show Ξ 0 ≠ 0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
    (ht.symm.trans (mul_one _).symm))
lemma Phase.neg (h : Phase A₀ Ξ) (hx : x ∈ A₀) : Ξ (-x) = conj (Ξ x) := by
  apply mul_left_cancel₀ (show Ξ x ≠ 0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
  rw [← h.add _ hx _ (A₀.neg_mem hx),add_neg_cancel,h.zero,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,h.unit]
  simp
lemma Phase.pairs (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ) :
    Phase A₀ (fun z => Ξ z * conj (Ψ z)) :=
  ⟨fun z => by simp only [norm_mul,Complex.norm_conj,h.unit,h'.unit,one_mul],
    fun x hx y hy => by rw [h.add x hx y hy,h'.add x hx y hy,map_mul]; ring⟩
def walk (t : Fin m → B) := ∑ i, (t i).val
lemma walk_mem (t : Fin m → B) : walk t ∈ m • B :=
  mem_nsmul.mpr ⟨t,List.sum_ofFn⟩
lemma walk_in (hb : ∀ z ∈ B, z ∈ A₀) (t : Fin m → B) :
    walk t ∈ A₀ := A₀.sum_mem fun i _ => hb _ (t i).property
lemma Phase.sum (h : Phase A₀ Ξ) {T : Finset α} {f : α → ℂ}
    (hf : ∀ i ∈ T, f i ∈ A₀) :
    Ξ (∑ i ∈ T, f i) = ∏ i ∈ T, Ξ (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    rw [forall_mem_insert] at hf
    rw [sum_insert hi,prod_insert hi,h.add _ hf.1 _ (A₀.sum_mem hf.2),ih hf.2]
lemma walk_sum (m : ℕ) (h : Phase A₀ Ξ) (hb : ∀ z ∈ B, z ∈ A₀) (hy : y ∈ A₀) :
    ∑ t : Fin m → B, Ξ (y+walk t) = Ξ y * (∑ z ∈ B, Ξ z)^m := by
  have he (t : Fin m → B) : Ξ (y+walk t) = Ξ y * ∏ i, Ξ (t i).val := by
    rw [h.add _ hy _ (walk_in hb t),walk,h.sum (fun i _ => hb _ (t i).property)]
  simp_rw [he]
  rw [← Finset.mul_sum,← Fintype.prod_sum (fun _ : Fin m => fun t : B => Ξ t.val),
    prod_const,card_univ,Fintype.card_fin,sum_coe_sort]
lemma walk_corr (m : ℕ) (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ)
    (hb : ∀ z ∈ B, z ∈ A₀) (hy : y ∈ A₀) :
    ‖corr (univ : Finset (Fin m → B)) (fun t => Ξ (y+walk t)) (fun t => Ψ (y+walk t))‖ =
      ‖corr B Ξ Ψ‖^m := by
  have he := walk_sum m (h.pairs h') hb hy
  simp only [corr,he,norm_mul,norm_pow,Complex.norm_conj,h.unit,h'.unit,one_mul]
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P B: Finset ℂ} {D: Finset Segment} {g: Motion} {x y t z: ℂ} {C: ℝ} {m: ℕ}
variable {a h T: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {ι₀: Type} {A₀: AddSubgroup ℂ} {Q₀: Finset ι₀} {W₀: ι₀ → ℝ} {f₀: ι₀ → ℂ → ℂ}
def Synthesis (P : Finset ℂ) (Q₀ : Finset ι₀) (W₀ : ι₀ → ℝ)
    (f : ι₀ → ℂ → ℂ) (C : ℝ) :=
  ∀ a, ∑ x ∈ P, ‖blend Q₀ W₀ a f x‖^2 ≤ C * Energy Q₀ W₀ a
def Tested (B : Finset ℂ) (Q₀ : Finset ι₀) (W₀ : ι₀ → ℝ) (f : ι₀ → ℂ → ℂ)
    (m : ℕ) (C : ℝ) :=
  ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * (‖corr B (f i) (f j)‖ / B.card)^m ≤ C
lemma in_sumset (hb : ∀ z ∈ B, z ∈ A₀) (hx : x ∈ m • B) : x ∈ A₀ := by
  obtain ⟨t,ht⟩ := mem_nsmul.mp hx
  rw [List.sum_ofFn] at ht
  exact ht ▸ A₀.sum_mem fun i _ => hb _ (t i).property
lemma gain_shift (t : Fin m → B) (f : ℂ → ℝ) (hf : ∀ x, 0 ≤ f x) (P : Finset ℂ) :
    ∑ x ∈ P, f x ≤ ∑ y ∈ P - m • B, f (y+walk t) := by
  let g (x : ℂ) := x - walk t
  have h : P.image g ⊆ P - m • B := by
    exact image_subset_iff.mpr (fun x hx => sub_mem_sub hx (walk_mem t))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun y _ _ => hf _))
  rw [sum_image (show Set.InjOn g ↑P from fun _ _ _ _ h => sub_left_inj.mp h)]
  simp [g]
set_option maxHeartbeats 1600000 in
lemma Tested.lift (h : Tested B Q₀ W₀ f₀ m C)
    (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (he : ∀ i ∈ Q₀, Phase A₀ (f₀ i))
    (hn : B.Nonempty) (hb : ∀ z ∈ B, z ∈ A₀) (hp : ∀ z ∈ P, z ∈ A₀) :
    Synthesis P Q₀ W₀ f₀ ((P - m • B).card * C) := by
  have ht : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hn
  intro a
  let T := (univ : Finset (Fin m → B))
  let D := P - m • B
  let g x := ‖blend Q₀ W₀ a f₀ x‖^2
  have hg : ∀ x, 0 ≤ g x := fun _ => sq_nonneg _
  have hc (y) (hy : y ∈ D) :
      ∑ t ∈ T, g (y+walk t) ≤ (C * (B.card:ℝ)^m) * Energy Q₀ W₀ a := by
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_sub.mp hy
    have hs := A₀.sub_mem (hp _ hx) (in_sumset hb hz)
    refine schur (f := fun i t => f₀ i (x-z+walk t)) hw ?_ a
    intro i hi
    have hmul := mul_le_mul_of_nonneg_right (h i hi) (pow_nonneg ht.le m)
    rw [Finset.sum_mul] at hmul
    refine le_trans ?_ hmul
    refine sum_le_sum fun j hj => ?_
    rw [walk_corr m (he _ hi) (he _ hj) hb hs,div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
  apply le_of_mul_le_mul_left _ (pow_pos ht m)
  change (B.card:ℝ)^m * (∑ x ∈ P, g x) ≤ _
  calc
    _ = ∑ _ ∈ T, ∑ x ∈ P, g x := by
      simp [T,nsmul_eq_mul]
    _ ≤ ∑ t ∈ T, ∑ y ∈ D, g (y+walk t) := sum_le_sum fun t _ => gain_shift t g hg P
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ _ hc).trans_eq ?_
      rw [nsmul_eq_mul]; unfold D; ring
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P V: Finset ℂ} {x: ℂ} {C: ℝ}
variable {a d h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {ι₀: Type} {Q₀: Finset ι₀} {W₀: ι₀ → ℝ} {f₀: ι₀ → ℂ → ℂ}
lemma Energy.nonneg (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (a : ι₀ → ℂ) :
    0 ≤ Energy Q₀ W₀ a :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
lemma pairing {d : ℂ → ℂ}
    (a : ι₀ → ℂ) (ha : ∀ i, a i = conj (∑ x ∈ V, d x * f₀ i x)) :
    ∑ x ∈ V, d x * blend Q₀ W₀ a f₀ x = (Energy Q₀ W₀ a : ℂ) := by
  simp only [blend,Finset.mul_sum,Energy, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (d _) ((W₀ i:ℂ) * a i)]
  rw [← Finset.mul_sum,ha,mul_assoc, mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.norm_conj,Complex.ofReal_mul]
set_option maxHeartbeats 1600000 in
lemma Synthesis.dual (h : Synthesis P Q₀ W₀ f₀ C)
    (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (hc : 0 ≤ C) (hv : V ⊆ P) (d : ℂ → ℂ) :
    ∑ i ∈ Q₀, W₀ i * ‖∑ x ∈ V, d x * f₀ i x‖^2 ≤ C * ∑ x ∈ V, ‖d x‖^2 := by
  let a i := conj (∑ x ∈ V, d x * f₀ i x)
  have hp := pairing (V := V) (W₀ := W₀) (Q₀ := Q₀) (f₀ := f₀) (d := d) a (fun i => rfl)
  have he : Energy Q₀ W₀ a = ∑ i ∈ Q₀, W₀ i * ‖∑ x ∈ V, d x * f₀ i x‖^2 := by
    simp only [Energy,a,Complex.norm_conj]
  have hn := Energy.nonneg hw a
  have hl : Energy Q₀ W₀ a ≤ ∑ x ∈ V, ‖d x‖ * ‖blend Q₀ W₀ a f₀ x‖ := by
    rw [← Real.norm_of_nonneg hn,← Complex.norm_real,← hp]
    simpa only [norm_mul] using norm_sum_le V (fun x => d x * blend Q₀ W₀ a f₀ x)
  rw [← he]
  by_cases hz : Energy Q₀ W₀ a = 0
  · rw [hz]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hn (Ne.symm hz))
  rw [← sq]
  refine (pow_le_pow_left₀ hn hl _).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hv (fun x _ _ => sq_nonneg _)).trans (h a))
    (sum_nonneg fun x _ => sq_nonneg _)
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {Γ: Type} [AddCommGroup Γ] [Fintype Γ] {ψ: AddChar Γ ℂ}
def q (Γ : Type) [Fintype Γ] : ℝ := Fintype.card Γ
lemma full_orth (x y : Γ) :
    ∑ ψ : AddChar Γ ℂ, ψ x * conj (ψ y) = if x = y then (q Γ:ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  rw [AddChar.sum_apply_eq_ite,sub_eq_zero]
  simp [q]
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {A B: Finset ℂ} {x y: ℂ} {r: ℕ}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {A₀: AddSubgroup ℂ} {Ξ Ψ: ℂ → ℂ}
variable {Γ: Type} [AddCommGroup Γ] [Fintype Γ] {r₀: ℂ → Γ} {ψ: AddChar Γ ℂ}
def tone (r : ℂ → Γ) (ψ : AddChar Γ ℂ) (x : ℂ) := ψ (r x)
def Admits (A : AddSubgroup ℂ) (r : ℂ → Γ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, r (x+y) = r x + r y
lemma Admits.phase (ha : Admits A₀ r₀) (ψ : AddChar Γ ℂ) : Phase A₀ (tone r₀ ψ) :=
  ⟨fun _ => ψ.norm_apply _,fun x hx y hy => by simp only [tone,ha _ hx _ hy,AddChar.map_add_eq_mul]⟩
def overlap (B : Finset ℂ) (Ξ Ψ : ℂ → ℂ) := ‖corr B Ξ Ψ‖ / B.card
lemma overlap_le (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ) (B : Finset ℂ) :
    overlap B Ξ Ψ ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  refine (norm_sum_le ..).trans_eq ?_
  simp [h.unit,h'.unit]
lemma overlap_nonneg (B : Finset ℂ) (Ξ Ψ : ℂ → ℂ) : 0 ≤ overlap B Ξ Ψ := by
  unfold overlap; positivity
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {V U B: Finset ℂ} {x y: ℂ}
variable {h T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {A₀: AddSubgroup ℂ} {Ξ: ℂ → ℂ}
-- TestRows
lemma sum_boundary (h : Phase A₀ Ξ) (hu : U ⊆ V) :
    ‖(∑ x ∈ V, Ξ x) - ∑ x ∈ U, Ξ x‖ ≤ (V.card:ℝ) - U.card := by
  rw [← eq_sub_of_add_eq (sum_sdiff (f := Ξ) hu)]
  refine (norm_sum_le ..).trans_eq ?_
  simp [h.unit,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]
lemma phase_move (h : Phase A₀ Ξ) (hb : ∀ x ∈ B, x ∈ A₀) (hu : 0 ∈ U)
    (hy : y ∈ U) (hy' : y ∈ A₀) :
    ‖Ξ y - 1‖ * ‖∑ x ∈ B, Ξ x‖ ≤ 2 * (((B+U).card:ℝ) - B.card) := by
  have h₀ : B ⊆ B+U := fun x hx => by simpa using add_mem_add hx hu
  let T := B.image (fun x => y+x)
  have hi : Set.InjOn (fun x => y+x) (B : Set ℂ) := fun _ _ _ _ h => add_left_cancel h
  have ht : T ⊆ B+U :=
    image_subset_iff.mpr fun x hx => by rw [add_comm B]; exact Finset.add_mem_add hy hx
  have hm : Ξ y * (∑ x ∈ B, Ξ x) = ∑ x ∈ T, Ξ x := by
    rw [Finset.mul_sum,sum_image hi]
    exact sum_congr rfl fun x hx => (h.add y hy' x (hb x hx)).symm
  rw [← norm_mul,sub_mul,hm,one_mul,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ x ∈ B+U, Ξ x) _).trans ?_
  rw [norm_sub_rev (∑ x ∈ T, _)]
  refine add_le_add ?_ (sum_boundary h h₀)
  simpa only [T,card_image_of_injOn hi] using sum_boundary h ht
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y: ℂ}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {A₀: AddSubgroup ℂ}
variable {Γ: Type} [AddCommGroup Γ] [Fintype Γ] {r₀: ℂ → Γ}
-- TrimRegime
lemma Admits.zero (ha : Admits A₀ r₀) : r₀ 0 = 0 := by
  have h := ha _ A₀.zero_mem _ A₀.zero_mem
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
lemma Admits.neg (ha : Admits A₀ r₀) (hx : x ∈ A₀) : r₀ (-x) = -r₀ x := by
  symm
  apply neg_eq_of_add_eq_zero_left
  rw [← ha _ (A₀.neg_mem hx) _ hx,neg_add_cancel,ha.zero]
lemma Admits.sub (ha : Admits A₀ r₀) (hx : x ∈ A₀) (hy : y ∈ A₀) :
    r₀ (x-y) = r₀ x - r₀ y := by
  rw [sub_eq_add_neg,ha _ hx _ (A₀.neg_mem hy), ha.neg hy,sub_eq_add_neg]
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y p z: ℂ} {H K: ℝ} {F: StableField}
variable {v: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
variable {ι₀: Type}
variable {I: Finset ι₀}
open Descent Erdos89.FinitePlace
-- PacketTrials
abbrev integral (F : StableField) : AddSubgroup ℂ := F.evalC.range.toAddSubgroup
lemma whole_in (hx : Whole F x H) : x ∈ integral F := by
  obtain ⟨v,_,he⟩ := (whole_box ..).mp hx
  exact ⟨v,he⟩
def reprZ (F : StableField) := Function.invFun F.evalC
lemma rep_eval (F : StableField) (z : 𝓞 F.K) : reprZ F (F.evalC z) = z :=
  Function.leftInverse_invFun F.evalC_injective _
lemma eval_rep (hx : x ∈ integral F) : F.evalC (reprZ F x) = x := by
  obtain ⟨z,rfl⟩ := hx
  rw [rep_eval]
lemma in_K (hx : x ∈ integral F) : x ∈ F.K := by
  obtain ⟨z,rfl⟩ := hx
  exact (algebraMap (𝓞 F.K) F.K z).property
lemma reprZ_box (hx : Whole F x H) : reprZ F x ∈ Lattice.box F.K H := by
  obtain ⟨v,hv,he⟩ := (whole_box ..).mp hx
  change F.evalC v = x at he
  rw [← he,rep_eval]
  exact hv
lemma reprZ_ne (hx : x ∈ integral F) (hn : x ≠ 0) : reprZ F x ≠ 0 :=
  fun he => hn ((eval_rep hx).symm.trans (by rw [he,map_zero]))
lemma reprZ_ord (hx : x ∈ integral F) (hn : x ≠ 0) (p : Place F.K) :
    step F x p = (ord p (principal (reprZ F x)) : ℤ) :=
  (congrArg (fun z => step F z p) (eval_rep hx).symm).trans (step_eval (reprZ_ne hx hn) _)
lemma reprZ_add (hx : x ∈ integral F) (hy : y ∈ integral F) :
    reprZ F (x+y) = reprZ F x + reprZ F y := by
  apply F.evalC_injective
  rw [eval_rep ((integral F).add_mem hx hy),map_add,eval_rep hx,eval_rep hy]
abbrev Residues (I : NZ L₀) := (𝓞 L₀) ⧸ I.val
noncomputable instance resFintype (I : NZ L₀) : Fintype (Residues I) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot I.val
    (mem_nonZeroDivisors_iff_ne_zero.mp I.property))
lemma residues_card (I : NZ L₀) : Fintype.card (Residues I) = Ideal.absNorm I.val := by
  rw [← Nat.card_eq_fintype_card,Ideal.absNorm_apply]
  rfl
lemma res_q (I : NZ L₀) : q (Residues I) = sizeI I := by rw [q,residues_card,sizeI]
def residue (F : StableField) (I : NZ F.K) (x : ℂ) : Residues I :=
  Ideal.Quotient.mk I.val (reprZ F x)
lemma admits_residue (I : NZ F.K) : Admits (integral F) (residue F I) :=
  fun _ hx _ hy => by simp only [residue,reprZ_add hx hy,map_add]
lemma residue_zero (I : NZ F.K) (x : ℂ) :
    residue F I x = 0 ↔ I.val ∣ principal (reprZ F x) := by
  rw [residue,Ideal.Quotient.eq_zero_iff_mem,Ideal.dvd_iff_le,Lattice.principal,
    Ideal.span_singleton_le_iff_mem]
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {n: ℕ}
variable {v: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
lemma lives (p : Place L₀) :
    p.asIdeal.LiesOver (Ideal.span {(prime p:ℤ)}) := by
  have hp := Levels.dvd_char p
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] at hp
  rw [Ideal.liesOver_span_iff p.isPrime.ne_top (Nat.prime_iff_prime_int.mp (natPrime p)),
    map_natCast]
  exact hp
lemma natural_mem (p : Place L₀) (n : ℕ) :
    (n : 𝓞 L₀) ∈ p.asIdeal ↔ prime p ∣ n := by
  rw [← Int.natCast_dvd_natCast,← Ideal.mem_span_singleton,
    (lives p).over,Ideal.mem_under,map_natCast]
lemma principal_ne {v : 𝓞 L₀} (hv : v ≠ 0) : principal v ≠ 0 := by
  rw [Lattice.principal,Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
  exact hv
lemma natural_order (p : Place L₀) (hn : n ≠ 0) :
    1 ≤ ord p (principal (n : 𝓞 L₀)) ↔ prime p ∣ n := by
  rw [ord_ge _ (principal_ne (Nat.cast_ne_zero.mpr hn)),pow_one,Ideal.dvd_iff_le,
    Lattice.principal,Ideal.span_singleton_le_iff_mem,natural_mem]
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {m: ℕ}
variable {T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
def packet (T : Finset (Place L₀)) (m : ℕ) : NZ L₀ :=
  ⟨factors T ^ m,mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (factors_ne _))⟩
lemma packet_val (T : Finset (Place L₀)) (m : ℕ) :
    (packet T m).val = ∏ p ∈ T, p.asIdeal ^ m := (prod_pow _ _ _).symm
lemma packet_order (T : Finset (Place L₀)) (m : ℕ) (p : Place L₀) :
    ord p (packet T m).val = if p ∈ T then m else 0 := by
  rw [packet_val,ord_factors]
lemma packet_size (T : Finset (Place L₀)) (m : ℕ) :
    sizeI (packet T m) = exp (m * price T) := by
  unfold sizeI packet
  simp only [map_pow,Nat.cast_pow,Real.exp_nat_mul]
  have hp : 0 < Ideal.absNorm (factors T) :=
    Ideal.absNorm_pos_of_nonZeroDivisors (⟨_,mem_nonZeroDivisors_iff_ne_zero.mpr (factors_ne T)⟩ : NZ L₀)
  rw [← price_log,logN,Real.exp_log (Nat.cast_pos.mpr hp)]
lemma packet_prime (T : Finset (Place L₀)) (m : ℕ) {p : Place L₀} (hp : p ∈ T) :
    p.asIdeal^m ∣ (packet T m).val := by
  rw [packet_val]
  exact dvd_prod_of_mem _ hp
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y p: ℂ} {K: ℝ} {m: ℕ} {F: StableField}
variable {e h T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
variable {ι₀: Type}
variable {I: Finset ι₀}
open Descent Erdos89.FinitePlace
variable {T₀: Finset (Place F.K)}
def label (F : StableField) (m : ℕ) (T : Finset (Place F.K)) := residue F (packet T m)
lemma packet_iff {T : Finset (Place L₀)} {I : Ideal (𝓞 L₀)} :
    (packet T m).val ∣ I ↔ ∀ p ∈ T, p.asIdeal^m ∣ I := by
  refine ⟨fun h _ hp => (packet_prime T m hp).trans h,fun h => ?_⟩
  rw [packet_val]
  refine prod_dvd_of_isRelPrime ?_ h
  intro p _ q _ hpq
  exact (Ideal.isCoprime_of_isMaximal (show p.asIdeal ≠ q.asIdeal from
    fun e => hpq (IsDedekindDomain.HeightOneSpectrum.ext e))).isRelPrime.pow
lemma label_zero (hx : x ∈ integral F) (hn : x ≠ 0) :
    label F m T₀ x = 0 ↔ ∀ p ∈ T₀, (m:ℤ) ≤ step F x p := by
  rw [label,residue_zero,packet_iff]
  have hv := principal_ne (reprZ_ne hx hn)
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [reprZ_ord hx hn,← ord_ge p hv]
  exact_mod_cast Iff.rfl
lemma label_eq (hx : x ∈ integral F) (hy : y ∈ integral F) (hn : x ≠ y) :
    label F m T₀ x = label F m T₀ y ↔ ∀ p ∈ T₀, (m:ℤ) ≤ step F (x-y) p := by
  rw [← label_zero ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn),label,
    (admits_residue _).sub hx hy,sub_eq_zero]
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x p: ℂ} {H K: ℝ} {m: ℕ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K}
def carrierI (F : StableField) (x : ℂ) : NZ F.K :=
  if h : reprZ F x ≠ 0 then
    ⟨principal (reprZ F x),mem_nonZeroDivisors_iff_ne_zero.mpr (principal_ne h)⟩
  else 1
lemma carrierI_val (hx : x ∈ integral F) (hn : x ≠ 0) :
    (carrierI F x).val = principal (reprZ F x) := by simp [carrierI,reprZ_ne hx hn]
def supp (F : StableField) (x : ℂ) := Lattice.large (carrierI F x) (1/4)
lemma mem_supp (hx : x ∈ integral F) (hn : x ≠ 0) :
    p₀ ∈ supp F x ↔ 1 ≤ step F x p₀ := by
  have hh : 1/4 < log (primeSize p₀) := by linarith only [Counting.log_prime p₀]
  rw [supp,Lattice.mem_large,and_iff_right hh,carrierI_val hx hn,reprZ_ord hx hn]
  have he := ord_ge p₀ (m := 1) (principal_ne (reprZ_ne hx hn))
  rw [pow_one] at he
  exact_mod_cast he.symm
lemma step_ge (hx : x ∈ integral F) (hn : x ≠ 0) (p : Place F.K) :
    0 ≤ step F x p := by rw [reprZ_ord hx hn]; exact Int.natCast_nonneg _
lemma carrier_bound (hx : Whole F x H) (hn : x ≠ 0) :
    log (sizeI (carrierI F x)) ≤ F.degree * log H := by
  have he : sizeI (carrierI F x) ≤ H^F.degree := by
    rw [sizeI,carrierI_val (whole_in hx) hn,integral_norm]
    refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => Lattice.mem_box.mp (reprZ_box hx) σ)).trans_eq ?_
    rw [prod_const,card_univ,Embeddings.card,StableField.degree]
  exact (Real.log_le_log (sizeI_pos _) he).trans_eq (Real.log_pow _ _)
lemma step_upper (hx : Whole F x H) (hn : x ≠ 0) (p : Place F.K) :
    (step F x p:ℝ) ≤ 2 * F.degree * log H := by
  have ht := (ord_log_le (carrierI F x) p).trans (carrier_bound hx hn)
  rw [carrierI_val (whole_in hx) hn] at ht
  rw [reprZ_ord (whole_in hx) hn,Int.cast_natCast]
  linarith only [ht,mul_le_mul_of_nonneg_left (Counting.log_prime p)
    (Nat.cast_nonneg (ord p (principal (reprZ F x))))]
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y: ℂ} {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K}
lemma single_one (hx : x ∈ integral F) (hy : y ∈ integral F) (hn : x ≠ y) :
    label F 1 {p₀} x = label F 1 {p₀} y ↔ p₀ ∈ supp F (x-y) := by
  simp [label_eq hx hy hn,mem_supp ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn)]
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x: ℂ} {c: Comparison} {n: ℕ}
variable {a b d h: ℝ}
open Growth
variable {f g₀: ℝ → ℝ} {j₀: ℝ → ℕ}
-- ScreenError
def High (f : ℝ → ℝ) (a : ℝ) := 0 ≤ a ∧ ∀ b, a < b → ∀ᶠ x in atTop, |f x| ≤ big b x
def dust (a x : ℝ) := exp (-exp (a*x))
lemma dust_pos (a x : ℝ) : 0 < dust a x := exp_pos _
lemma dust_inv (a x : ℝ) : dust a x = (big a x)⁻¹ := exp_neg _
lemma big_pos' (a x : ℝ) : 0 < big a x := exp_pos _
namespace High
lemma simple (hf : Rate f a) : High f 0 := by
  refine ⟨le_rfl,fun b hb => ?_⟩
  filter_upwards [hf (a+1) (by linarith),big_bound hb (a+1)] with x hx he using hx.trans he
lemma grow (a : ℝ) : High (big a) (max 0 a) := by
  refine ⟨le_max_left ..,fun b hb => ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [abs_of_pos (big_pos' ..)]
  exact big_mono hx ((le_max_right ..).trans hb.le)
lemma le (hf : High f a) (hab : a < b) : ∀ᶠ x in atTop, f x ≤ big b x :=
  (hf.2 _ hab).mono fun _ h => (le_abs_self _).trans h
lemma exp' (hf : Rate f a) : High (fun x => exp (f x)) (max 0 a) := by
  refine ⟨le_max_left ..,fun b hb => ?_⟩
  filter_upwards [hf.le ((le_max_right ..).trans_lt hb)] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr hx
lemma add (hf : High f a) (hg : High g₀ b) : High (fun x => f x + g₀ x) (max a b) := by
  refine ⟨hf.1.trans (le_max_left ..),fun c hc => ?_⟩
  obtain ⟨d,h₁,h₂⟩ := exists_between hc
  filter_upwards [hf.2 d ((le_max_left ..).trans_lt h₁), hg.2 d ((le_max_right ..).trans_lt h₁),
    big_pow h₂ 2,big_ge (hf.1.trans_lt ((le_max_left ..).trans_lt h₁)) 2] with x hx hy hp hd
  exact (abs_add_le ..).trans ((add_le_add hx hy).trans ((by nlinarith : big d x + big d x ≤
    big d x ^ 2).trans hp))
lemma mul (hf : High f a) (hg : High g₀ b) : High (fun x => f x * g₀ x) (max a b) := by
  refine ⟨hf.1.trans (le_max_left ..),fun c hc => ?_⟩
  obtain ⟨d,h₁,h₂⟩ := exists_between hc
  filter_upwards [hf.2 d ((le_max_left ..).trans_lt h₁), hg.2 d ((le_max_right ..).trans_lt h₁),
    big_pow h₂ 2] with x hx hy hp
  rw [abs_mul]
  rw [sq] at hp
  exact (mul_le_mul hx hy (abs_nonneg _) (big_pos' ..).le).trans hp
lemma pow (hf : High f a) (n : ℕ) : High (fun x => f x ^ n) a := by
  refine ⟨hf.1,fun c hc => ?_⟩
  obtain ⟨b,h₁,h₂⟩ := exists_between hc
  filter_upwards [hf.2 b h₁,big_pow h₂ n] with x hx hp
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans hp
set_option maxHeartbeats 1600000 in
lemma npow (hf : High f a) (hg : Rate (fun x => (j₀ x:ℝ)) b) :
    High (fun x => f x ^ j₀ x) (max 0 (a+b)) := by
  refine ⟨le_max_left ..,fun c hc => ?_⟩
  obtain ⟨d,h₁,h₂⟩ := exists_between (show a < c-b by linarith [le_max_right 0 (a+b)])
  filter_upwards [hf.2 d h₁,(hg.mul (Rate.power d)).le (show b+d < c by linarith)]
    with x hx hy
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) hx _).trans ?_
  rw [big,← exp_nat_mul]
  exact exp_le_exp.mpr hy
set_option maxHeartbeats 1600000 in
lemma ceil (hf : High f a) : High (fun x => (⌈f x⌉₊:ℝ)) a := by
  refine ⟨hf.1,fun b hb => ?_⟩
  have hs := hf.add (simple (Rate.const 1))
  filter_upwards [hs.le (show max a 0 < b by rw [max_eq_left hf.1]; exact hb)] with x hx
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  by_cases hn : 0 ≤ f x
  · exact (Nat.ceil_lt_add_one hn).le.trans hx
  rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hn),Nat.cast_zero]
  exact (big_pos' ..).le
end High
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x: ℂ}
variable {a b e: ℝ}
open Growth
variable {f: ℝ → ℝ}
lemma High.division (hf : High f a) (hba : a < b) (hbc : e < b) :
    ∀ᶠ x in atTop, f x / big b x ≤ dust e x := by
  have ht := (hf.mul (High.grow e)).le (b := b) (by
    exact max_lt hba (max_lt (hf.1.trans_lt hba) hbc))
  filter_upwards [ht] with x hx
  rw [dust_inv,div_le_iff₀ (big_pos' ..),le_inv_mul_iff₀ (big_pos' ..),mul_comm]
  exact hx
lemma High.times (hf : High f a) (hba : a < b) (hbc : e < b) :
    ∀ᶠ x in atTop, f x * dust b x ≤ dust e x := by
  simpa only [dust_inv,← div_eq_mul_inv] using hf.division hba hbc
lemma High.div_ceil (hf : High f a) (hba : a < b) (hbc : e < b) :
    ∀ᶠ x in atTop, f x / (⌈big b x⌉₊:ℝ) ≤ dust e x := by
  filter_upwards [hf.division hba hbc] with x hx
  have hp := big_pos' b x
  have hc := Nat.le_ceil (big b x)
  rw [div_le_iff₀ (hp.trans_le hc)]
  exact ((div_le_iff₀ hp).mp hx).trans (mul_le_mul_of_nonneg_left hc (dust_pos ..).le)
lemma high_use (hf : High f a) : High f a := hf
lemma rate_use (hf : Rate f a) : Rate f a := hf
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {A B: Finset ℂ} {x p: ℂ} {C: ℝ} {ι: Type} [Fintype ι] [DecidableEq ι] {β: ι → ℂ}
variable {h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
-- DefectCost
lemma cover_sum {α β : Type*} {A : Finset α} {I : Finset β}
    (p : α → β → Prop) (h : ∀ x ∈ A, ∃ i ∈ I, p x i)
    (f : β → ℝ)
    (hc : ∀ i ∈ I, ∀ A' ⊆ A, (∀ x ∈ A', p x i) → (A'.card:ℝ) ≤ f i) :
    (A.card:ℝ) ≤ ∑ i ∈ I, f i := by
  let B i := A.filter fun x => p x i
  have he : A ⊆ I.biUnion B := by
    intro x hx
    obtain ⟨i,hi,hp⟩ := h _ hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hp⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun i hi => hc i hi (B i) (filter_subset ..) fun _ hx => (mem_filter.mp hx).2
lemma cover_by {α β : Type*} {A : Finset α} {I : Finset β}
    (p : α → β → Prop) (h : ∀ x ∈ A, ∃ i ∈ I, p x i)
    (hc : ∀ i ∈ I, ∀ A' ⊆ A, (∀ x ∈ A', p x i) → (A'.card:ℝ) ≤ C) :
    (A.card:ℝ) ≤ I.card*C := by
  simpa only [sum_const,nsmul_eq_mul] using cover_sum p h (fun _ => C) hc
end Initial
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {D: Finset Segment} {g: Motion} {s: Segment} {k: ℕ}
variable {a h T: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
-- ReadMask
lemma exp_product {α : Type} {T : Finset α} {f : α → ℝ} (hf : ∀ i ∈ T, 0 ≤ f i) :
    ∏ i ∈ T, (1 + f i) ≤ exp (∑ i ∈ T, f i) := by
  rw [exp_sum]
  refine prod_le_prod (fun _ hi => add_nonneg zero_le_one (hf _ hi)) fun i _ => ?_
  rw [add_comm]
  exact add_one_le_exp _
set_option maxHeartbeats 1600000 in
lemma elementary_tail {α : Type} {T : Finset α} {D : Finset (Finset α)} {f : α → ℝ}
    (hf : ∀ i ∈ T, 0 ≤ f i) (h : ∀ s ∈ D, s ⊆ T ∧ k ≤ s.card) (ha : 0 ≤ a) :
    ∑ s ∈ D, ∏ i ∈ s, f i ≤ exp (exp a * (∑ i ∈ T, f i) - k*a) := by
  let g i := exp a * f i
  have hg : ∀ i ∈ T, 0 ≤ g i := fun _ hi => mul_nonneg (exp_pos _).le (hf _ hi)
  have he := exp_product hg
  rw [prod_one_add] at he
  rw [exp_sub,le_div_iff₀ (exp_pos _),Finset.sum_mul,Finset.mul_sum]
  refine le_trans ?_ he
  have hu : D ⊆ T.powerset := fun _ hs => mem_powerset.mpr (h _ hs).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun s hs _ =>
    prod_nonneg fun i hi => hg _ (mem_powerset.mp hs hi)))
  refine sum_le_sum fun s hs => ?_
  unfold g
  rw [prod_mul_distrib,prod_const,mul_comm,← exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h s hs).2) ha))
    (prod_nonneg fun i hi => hf _ ((h s hs).1 hi))
end Initial
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {c: Comparison}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
-- PrimeFew
lemma rot_vec (hc : c ∈ Motion.all P) : rotation c * vec c.1 = vec c.2 :=
  div_mul_cancel₀ _ (vec_ne_zero (mem_comparisons.mp hc).1)
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {U: Finset ℂ} {p: ℂ} {s: Segment} {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
def agrees (F : StableField) (s : Segment) (p : Place F.K) :=
  label F 1 {p} s.1 = label F 1 {p} s.2
def markedAt (F : StableField) (U : Finset (Place F.K)) (s : Segment) :=
  U.filter (agrees F s)
end Initial
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {J: ℝ}
variable {a h T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
-- NormCost
def prescribed (T : Finset (Place L₀)) (f : Place L₀ → ℕ) : NZ L₀ :=
  ∏ p ∈ T, packet {p} (f p)
lemma prescribed_order (T : Finset (Place L₀)) (f : Place L₀ → ℕ) (p : Place L₀) :
    ord p (prescribed T f) = if p ∈ T then f p else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    have h := ord_mul p (I := 1) (J := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [prescribed,prod_empty,Submonoid.coe_one,if_neg (notMem_empty p)]
    omega
  | @insert a T ha ih =>
    rw [prescribed,prod_insert ha,Submonoid.coe_mul]
    change ord p ((packet {a} (f a)).val * (prescribed T f).val) = _
    rw [ord_mul p (nonZeroDivisors.ne_zero
      (packet {a} (f a)).property) (nonZeroDivisors.ne_zero (prescribed T f).property),
      packet_order,ih]
    by_cases hh : p = a
    · subst p; simp [ha]
    simp [hh]
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
lemma packet_log (T : Finset (Place L₀)) :
    logN (packet T 1).val = price T := by
  change log (sizeI (packet T 1)) = _
  rw [packet_size,log_exp,Nat.cast_one,one_mul]
end Initial
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {D E: Finset Segment} {S: Finset Comparison} {p: ℂ} {J: ℝ} {k: ℕ}
variable {h T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
namespace Bonferroni
variable [DecidableEq α] {I J: Finset α} {f: α → ℝ} {i₀: α}
-- UnionTests
def chunks (k : ℕ) (I : Finset α) := I.powerset.filter fun S => S.card < k
lemma mem_chunks : J ∈ chunks k I ↔ J ⊆ I ∧ J.card < k := by simp [chunks]
lemma chunks_insert (hi : i₀ ∉ I) :
    chunks (k+1) (insert i₀ I) = chunks (k+1) I ∪ (chunks k I).image (insert i₀) := by
  unfold chunks
  rw [powerset_insert,filter_union,filter_image]
  congr 2
  exact filter_congr fun S hs => by
    have ha : i₀ ∉ S := fun h => hi (mem_powerset.mp hs h)
    simp [card_insert_of_notMem ha]
def poly (D : Finset (Finset α)) (f : α → ℝ) : ℝ := ∑ S ∈ D, ∏ p ∈ S, f p
lemma poly_decomp {D E : Finset (Finset α)}
    (hi : i₀ ∉ I) (hd : ∀ S ∈ D, S ⊆ I) (he : ∀ S ∈ E, S ⊆ I) (f : α → ℝ) :
    poly (D ∪ E.image (insert i₀)) f = poly D f + f i₀ * poly E f := by
  have hn : ∀ S ∈ E, i₀ ∉ S := fun S h hi' => hi (he _ h hi')
  have hm : Disjoint D (E.image (insert i₀)) := by
    rw [Finset.disjoint_left]
    intro S hs hh
    obtain ⟨_,_,rfl⟩ := mem_image.mp hh
    exact hi (hd _ hs (mem_insert_self ..))
  have hj : Set.InjOn (insert i₀) (E:Set (Finset α)) := by
    intro S hs T ht h
    simpa only [erase_insert (hn S hs), erase_insert (hn T ht)] using congrArg (·.erase i₀) h
  rw [poly,sum_union hm,sum_image hj,poly,poly,Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ h => prod_insert (hn _ h))
def approx (k : ℕ) (I : Finset α) (f : α → ℝ) := poly (chunks k I) (-f)
def level (k : ℕ) (I : Finset α) (f : α → ℝ) := poly (I.powersetCard k) f
lemma approx_insert (hi : i₀ ∉ I) :
    approx (k+1) (insert i₀ I) f = approx (k+1) I f - f i₀ * approx k I f := by
  rw [approx,chunks_insert hi,poly_decomp hi (fun _ h => (mem_chunks.mp h).1)
    (fun _ h => (mem_chunks.mp h).1),Pi.neg_apply,neg_mul,sub_eq_add_neg]
  rfl
lemma level_insert (hi : i₀ ∉ I) :
    level (k+1) (insert i₀ I) f = level (k+1) I f + f i₀ * level k I f := by
  rw [level,powersetCard_succ_insert hi]
  exact poly_decomp hi (fun _ h => (mem_powersetCard.mp h).1)
    (fun _ h => (mem_powersetCard.mp h).1) _
end Bonferroni
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {S: Finset Comparison} {p: ℂ} {k: ℕ}
variable {a h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
namespace Bonferroni
variable [DecidableEq α] {I: Finset α} {f: α → ℝ}
def avoid (I : Finset α) (f : α → ℝ) := ∏ p ∈ I, (1 - f p)
set_option maxHeartbeats 1600000 in
lemma bound (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) (k : ℕ) :
    |avoid I f - approx k I f| ≤ level k I f := by
  induction I using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [avoid,approx,chunks,level,poly]
    | succ k =>
      have h : chunks (k+1) (∅:Finset α) = {∅} := by ext; simp [mem_chunks]; aesop
      have h' : powersetCard (k+1) (∅:Finset α) = ∅ := by
        ext; simp [mem_powersetCard]; aesop
      simp [avoid,approx,level,h,h',poly]
  | @insert i I hi ih =>
    cases k with
    | zero =>
      have hh : ∀ p ∈ insert i I, 0 ≤ 1-f p := fun _ h => sub_nonneg.mpr (hf _ h).2
      simp only [avoid,approx,chunks,level,poly,Nat.not_lt_zero,filter_false,sum_empty,
        sub_zero,powersetCard_zero,sum_singleton,prod_empty,abs_of_nonneg (prod_nonneg hh)]
      exact prod_le_one hh (fun _ h => sub_le_self _ (hf _ h).1)
    | succ k =>
      have hi' := (hf i (mem_insert_self ..)).1
      have ha := ih (fun _ h => hf _ (mem_insert_of_mem h))
      have he : avoid (insert i I) f = (1-f i)*avoid I f := prod_insert hi
      rw [he,approx_insert hi,level_insert hi,show (1-f i)*avoid I f -
        (approx (k+1) I f - f i * approx k I f) =
        (avoid I f - approx (k+1) I f) - f i * (avoid I f - approx k I f) by ring]
      refine (abs_sub ..).trans (add_le_add (ha _) ?_)
      rw [abs_mul,abs_of_nonneg hi']
      exact mul_le_mul_of_nonneg_left (ha _) hi'
lemma level_scaled (hf : ∀ p ∈ I, 0 ≤ f p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    level k I (fun i => a*f i) ≤ exp (exp 1 * ∑ i ∈ I, f i - k * 1) := by
  refine le_trans ?_ (elementary_tail hf (fun _ h => (mem_powersetCard.mp h).imp_right
    (fun h => h.ge)) zero_le_one)
  refine sum_le_sum fun S hs => prod_le_prod ?_ ?_
  · exact fun i hi => mul_nonneg ha (hf i ((mem_powersetCard.mp hs).1 hi))
  exact fun i hi => mul_le_of_le_one_left (hf i ((mem_powersetCard.mp hs).1 hi)) ha'
set_option maxHeartbeats 1600000 in
lemma exp_product_error (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) :
    |avoid I f - exp (-(∑ p ∈ I, f p))| ≤ ∑ p ∈ I, (f p)^2 := by
  induction I using Finset.induction_on with
  | empty => simp [avoid]
  | @insert i I hi ih =>
    have hh := hf i (mem_insert_self ..)
    have ht : ∀ p ∈ I, f p ∈ Set.Icc 0 1 := fun _ h => hf _ (mem_insert_of_mem h)
    have ha := ih ht
    have hm : |1 - f i - exp (-f i)| ≤ (f i)^2 := by
      rw [abs_of_nonpos (by linarith only [add_one_le_exp (-f i)])]
      have hs := add_one_le_exp (f i)
      have hl : exp (-f i) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hh.1)
      have hx := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hh.2)
      have he := mul_le_mul_of_nonneg_right hx (exp_pos (-f i)).le
      rw [mul_assoc (1-f i) (exp (f i)),← exp_add,add_neg_cancel,exp_zero,mul_one] at he
      nlinarith only [he, mul_le_mul_of_nonneg_right hl (sq_nonneg (f i))]
    have hb : exp (-(∑ p ∈ I, f p)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg (fun _ h => (ht _ h).1)))
    rw [sum_insert hi,sum_insert hi,neg_add,exp_add,show avoid (insert i I) f =
      (1-f i)*avoid I f from prod_insert hi]
    rw [show (1-f i)*avoid I f - exp (-f i)*exp (-(∑ p ∈ I, f p)) =
      (1-f i-exp (-f i))*exp (-(∑ p ∈ I, f p)) +
      (1-f i)*(avoid I f-exp (-(∑ p ∈ I, f p))) by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hm
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hh.1)).trans ha
end Bonferroni
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {D: Finset Segment} {S: Finset Comparison} {x p: ℂ} {R N: ℝ} {k: ℕ}
variable {w: ℂ} {a h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {ε: ℝ}
namespace Bonferroni
variable {Ω: Type} [DecidableEq α] {I: Finset α} {R₀: Finset Ω} {f: α → ℝ}
variable {w: Ω → ℝ} {data: Ω → α → ℝ} {N₀: ℝ} {𝒟: Finset (Finset α)}
def scale (a : ℝ) (f : α → ℝ) := fun p => a * f p
lemma poly_scale (w : Ω → ℝ) (data : Ω → α → ℝ) (N : ℝ) (f : α → ℝ)
    (D : Finset (Finset α)) (a : ℝ) (R : Finset Ω) :
    (∑ x ∈ R, w x * poly D (scale a (data x))) - N * poly D (scale a f) =
      ∑ S ∈ D, a^S.card * ((∑ x ∈ R, w x * ∏ p ∈ S, data x p) - N * ∏ p ∈ S, f p) := by
  simp only [poly,scale,Finset.prod_mul_distrib,prod_const,Finset.mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sub,Finset.mul_sum]
  have hh : ∑ x ∈ R, w x * (a^S.card * ∏ p ∈ S, data x p) =
    ∑ x ∈ R, a^S.card * (w x * ∏ p ∈ S, data x p) :=
      sum_congr rfl fun x _ => mul_left_comm ..
  rw [hh,mul_left_comm N]
def totalError (w : Ω → ℝ) (data : Ω → α → ℝ) (N : ℝ) (f : α → ℝ)
    (D : Finset (Finset α)) (R : Finset Ω) :=
  ∑ S ∈ D, |(∑ x ∈ R, w x * ∏ p ∈ S, data x p) - N * ∏ p ∈ S, f p|
lemma poly_error (ha : |a| ≤ 1) (hd : 𝒟 ⊆ chunks (k+1) I)
    (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    |(∑ x ∈ R₀, w x * poly 𝒟 (scale a (data x))) - N₀ * poly 𝒟 (scale a f)| ≤ ε := by
  rw [poly_scale]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans
    ((sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => abs_nonneg _)).trans he))
  intro S _
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
lemma level_bound (hf : ∀ p ∈ I, 0 ≤ f p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : 0 ≤ N₀) (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    ∑ x ∈ R₀, w x * level k I (scale a (data x)) ≤
      N₀ * exp (exp 1 * ∑ i ∈ I, f i - k) + ε := by
  have hc : I.powersetCard k ⊆ chunks (k+1) I := by
    intro S hs
    exact mem_chunks.mpr ((mem_powersetCard.mp hs).imp_right fun h => by omega)
  have hb := (le_abs_self _).trans (poly_error (by rwa [abs_of_nonneg ha]) hc he)
  have hl : level k I (scale a f) ≤ exp (exp 1 * ∑ i ∈ I, f i - k) := by
    have hh := level_scaled (k := k) hf ha ha'
    rw [mul_one] at hh
    exact hh
  have ht := mul_le_mul_of_nonneg_left hl hn
  unfold level at ht ⊢
  linarith only [ht,hb]
end Bonferroni
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {g: Motion} {x p: ℂ} {k: ℕ}
variable {w: ℂ} {a h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
variable {ε: ℝ}
namespace Bonferroni
variable {Ω: Type} [DecidableEq α] {I: Finset α} {R₀: Finset Ω} {f g: α → ℝ}
variable {w: Ω → ℝ} {data: Ω → α → ℝ} {N₀: ℝ}
lemma scale_range (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∀ p ∈ I, scale a f p ∈ Set.Icc 0 1 := by
  intro p hp
  have h := hf _ hp
  exact ⟨mul_nonneg ha h.1,mul_le_one₀ ha' h.1 h.2⟩
lemma approx_error (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    |(∑ x ∈ R₀, w x * approx k I (scale a (data x))) - N₀ * approx k I (scale a f)| ≤ ε := by
  have hc : chunks k I ⊆ chunks (k+1) I := fun _ hs =>
    mem_chunks.mpr ((mem_chunks.mp hs).imp_right fun h => by omega)
  have hs (g : α → ℝ) : -scale a g = scale (-a) g := by funext p; simp [scale]
  simp only [approx,hs]
  exact poly_error (by rwa [abs_neg,abs_of_nonneg ha]) hc he
end Bonferroni
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
open Bonferroni
variable {I: Finset (Place F.K)}
def chance (p : Place L₀) := (primeSize p)⁻¹
def volume (I : Finset (Place L₀)) := ∑ p ∈ I, chance p
lemma chance_pos (p : Place L₀) : 0 < chance p := inv_pos.mpr (primeSize_pos _)
lemma chance_range (p : Place L₀) : chance p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(chance_pos _).le,inv_le_one_of_one_le₀ (one_lt_primeSize _).le⟩
lemma volume_nonneg (I : Finset (Place L₀)) : 0 ≤ volume I :=
  sum_nonneg fun _ _ => (chance_pos _).le
end Initial
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
open Bonferroni
variable {I: Finset (Place F.K)}
-- PassingDensity
def passingRate (I : Finset (Place L₀)) := exp (-volume I)
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {J K: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K}
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
open Bonferroni
variable {I J: Finset (Place F.K)}
structure Paired (F : StableField) (I : Finset (Place F.K)) : Prop where
  stable : ∀ p ∈ I, F.mirror.act p ∈ I
  moved : ∀ p ∈ I, F.mirror.act p ≠ p
structure Half (F : StableField) (J I : Finset (Place F.K)) : Prop where
  separate : Disjoint I (I.image F.mirror.act)
  full : J = I ∪ I.image F.mirror.act
lemma Half.sub (h : Half F J I) : I ⊆ J := h.full ▸ subset_union_left
lemma Half.other (h : Half F J I) (hp : p₀ ∈ J) (hn : p₀ ∉ I) : F.mirror.act p₀ ∈ I := by
  rw [h.full] at hp
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ((mem_union.mp hp).resolve_left hn)
  rwa [F.mirror.inv]
lemma volume_mirror (F : StableField) (I : Finset (Place F.K)) :
    volume (I.image F.mirror.act) = volume I := by
  rw [volume,sum_image F.mirror.inv.injective.injOn]
  exact sum_congr rfl fun _ _ => by rw [chance,F.mirror.size];rfl
lemma Half.balance (h : Half F J I) : volume J = 2*volume I := by
  rw [h.full,volume,sum_union h.separate]
  change volume I + volume (I.image F.mirror.act) = _
  rw [volume_mirror,two_mul]
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {D: Finset Segment} {p: ℂ} {s: Segment} {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
open Bonferroni
variable {I: Finset (Place F.K)}
def passes (F : StableField) (I : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ I, ¬ agrees F s p
def survivors (F : StableField) (I : Finset (Place F.K)) (D : Finset Segment) :=
  D.filter (passes F I)
lemma survives_iff : s ∈ survivors F I D ↔ s ∈ D ∧ passes F I s := mem_filter
end Initial
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {J K: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K}
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
open Bonferroni
variable {I J: Finset (Place F.K)}
-- ChosenSide
set_option maxHeartbeats 1600000 in
lemma Paired.take_out (h : Paired F I) (hp : p₀ ∈ I) :
    ∃ J : Finset (Place F.K), Paired F J ∧ p₀ ∉ J ∧ F.mirror.act p₀ ∉ J ∧
       I = insert p₀ (insert (F.mirror.act p₀) J) ∧ J.card < I.card := by
  let J := I \ {p₀,F.mirror.act p₀}
  have hx : ∀ p ∈ J, p ∈ I ∧ p ≠ p₀ ∧ p ≠ F.mirror.act p₀ := by
    intro p hp
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    exact ⟨ht,fun he => hn (mem_insert.mpr (.inl he)),
      fun he => hn (mem_insert.mpr (.inr (mem_singleton.mpr he)))⟩
  have hk : p₀ ∉ J := fun h => (hx _ h).2.1 rfl
  have hl : F.mirror.act p₀ ∉ J := fun h => (hx _ h).2.2 rfl
  refine ⟨J,⟨?_,fun _ ht => h.moved _ (hx _ ht).1⟩,hk,hl,?_,?_⟩
  · intro p ht
    obtain ⟨ht,h₁,h₂⟩ := hx _ ht
    refine mem_sdiff.mpr ⟨h.stable _ ht,fun he => ?_⟩
    rcases mem_insert.mp he with he|he
    · exact h₂ ((F.mirror.inv p).symm.trans (congrArg _ he))
    exact h₁ (F.mirror.inv.injective (mem_singleton.mp he))
  · have hs : {p₀,F.mirror.act p₀} ⊆ I :=
      insert_subset hp (singleton_subset_iff.mpr (h.stable _ hp))
    exact (union_sdiff_of_subset hs).symm.trans (by rw [insert_union,singleton_union])
  exact card_lt_card ⟨sdiff_subset,fun he => hk (he hp)⟩
lemma Half.extend (h : Half F J I)
    (hn : p₀ ∉ J) (hq : F.mirror.act p₀ ∉ J) (hne : F.mirror.act p₀ ≠ p₀) :
    Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert p₀ I) := by
  constructor
  · have hs : I.image F.mirror.act ⊆ J := h.full ▸ subset_union_right
    rw [image_insert,disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun hp => (mem_insert.mp hp).elim hne.symm (fun hh => hn (hs hh)),
      fun hp => hq (h.sub hp),h.separate⟩
  rw [image_insert,h.full]
  ext p
  simp only [mem_insert,mem_union]
  tauto
lemma Half.extend' (h : Half F J I)
    (hn : p₀ ∉ J) (hq : F.mirror.act p₀ ∉ J) (hne : F.mirror.act p₀ ≠ p₀) :
    Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert (F.mirror.act p₀) I) := by
  have hh := h.extend hq (by rwa [F.mirror.inv]) (by rw [F.mirror.inv];exact hne.symm)
  rwa [F.mirror.inv,insert_comm] at hh
end Initial
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {D: Finset Segment} {x p: ℂ} {s: Segment} {J K: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀ q₀: Place F.K}
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
open Bonferroni
variable {I J: Finset (Place F.K)}
def missing (F : StableField) (p : Place F.K) (D : Finset Segment) :=
  D.filter fun s => ¬ agrees F s p
lemma choose_first (F : StableField) (I : Finset (Place F.K)) (p : Place F.K)
    (D : Finset Segment) :
    survivors F (insert p I) D = survivors F I (missing F p D) := by
  apply Finset.ext
  intro s
  simp only [survives_iff,passes,forall_mem_insert,missing,mem_filter]
  tauto
def halfWeight (F : StableField) (I : Finset (Place F.K)) (s : Segment) :=
  (1/2:ℝ)^(markedAt F I s).card
lemma half_insert (h : p₀ ∉ I) :
    halfWeight F (insert p₀ I) s =
      if agrees F s p₀ then halfWeight F I s / 2 else halfWeight F I s := by
  unfold halfWeight markedAt
  rw [filter_insert]
  have hn : p₀ ∉ I.filter (agrees F s) := fun hp => h (mem_filter.mp hp).1
  split
  · rw [card_insert_of_notMem hn,pow_succ]; ring
  rfl
lemma avoid_mid (hp : p₀ ∉ I) (hq : q₀ ∉ I) (hne : q₀ ≠ p₀) (D : Finset Segment) :
    (∑ s ∈ missing F p₀ D, halfWeight F I s) + (∑ s ∈ missing F q₀ D, halfWeight F I s) ≤
      2 * ∑ s ∈ D, halfWeight F (insert p₀ (insert q₀ I)) s := by
  have hn : p₀ ∉ insert q₀ I := by simp [hp,hne.symm]
  rw [missing,missing,sum_filter,sum_filter,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [half_insert hn,half_insert hq]
  have ht : 0 ≤ halfWeight F I s := by unfold halfWeight; positivity
  split_ifs <;> linarith
set_option maxHeartbeats 1600000 in
lemma choose_avoidance (h : Paired F I) (D : Finset Segment) :
    ∃ J, Half F I J ∧ ((survivors F J D).card:ℝ) ≤ ∑ s ∈ D, halfWeight F I s := by
  induction I using Finset.strongInductionOn generalizing D with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · exact ⟨∅,⟨by simp,by simp⟩,by simp [survivors,halfWeight,markedAt]; exact card_filter_le ..⟩
    obtain ⟨K,hk,hn,hq,he,hl⟩ := h.take_out hp
    have ht : K ⊂ I := ssubset_iff_of_subset (by rw [he]; intro x hx; simp [hx]) |>.mpr
      ⟨p,hp,hn⟩
    have hm := avoid_mid hn hq (h.moved _ hp) D
    rw [← he] at hm
    obtain ⟨J,hj,hj'⟩ := ih K ht hk (missing F p D)
    obtain ⟨J',ha,ha'⟩ := ih K ht hk (missing F (F.mirror.act p) D)
    rcases le_total ((survivors F J (missing F p D)).card:ℝ)
        (survivors F J' (missing F (F.mirror.act p) D)).card with hy|hy
    · refine ⟨insert p J,he.symm ▸ hj.extend hn hq (h.moved _ hp),?_⟩
      rw [choose_first]; linarith only [hm,hj',ha',hy]
    refine ⟨insert (F.mirror.act p) J',he.symm ▸ ha.extend' hn hq (h.moved _ hp),?_⟩
    rw [choose_first]; linarith only [hm,hj',ha',hy]
end Initial
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y: ℂ} {H K: ℝ} {F: StableField}
variable {v: ℂ} {a b h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {v₀: 𝓞 F.K}
namespace Wide
open Growth Initial
-- BoxSpectrum
lemma floor_error (q : ℚ) : ‖(q:ℂ) - ↑⌊q⌋‖ ≤ 1 := by
  rw [show (q:ℂ) - ↑⌊q⌋ = ↑(q - ↑⌊q⌋ : ℚ) by push_cast; rfl, Complex.norm_ratCast]
  exact_mod_cast (abs_le.mpr ⟨by linarith [Int.floor_le q],
    by linarith [Int.lt_floor_add_one q]⟩ : |q - ↑⌊q⌋| ≤ 1)
set_option maxHeartbeats 1600000 in
lemma rounded (B₁ : Frame F a) (hv : v₀ ≠ 0) (hb : v₀ ∈ Lattice.box F.K H)
    (x₀ : 𝓞 F.K) :
    ∃ y₀ ∈ Lattice.box F.K (F.degree * exp a * H), v₀ ∣ x₀ - y₀ := by
  let q := B₁.basis.repr ((x₀:F.K) / (v₀:F.K))
  let y := ∑ i : Idx F, (⌊q i⌋ : 𝓞 F.K) * B₁.v i
  refine ⟨x₀ - v₀ * y, mem_box.mpr fun σ => ?_,by rw [sub_sub_cancel]; exact dvd_mul_right _ _⟩
  have hn : (v₀:F.K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hv
  have hq : ∑ i, (q i:ℂ) * emb σ (B₁.v i) = emb σ x₀ / emb σ v₀ := by
    have hr (x : ℚ) : σ (algebraMap ℚ F.K x) = ↑x := by
      simpa only [Rat.cast_id, RingHom.comp_apply] using map_ratCast (σ.comp (algebraMap ℚ F.K)) x
    have h := congrArg σ (B₁.basis.sum_repr ((x₀:F.K) / (v₀:F.K)))
    simp only [map_sum, Algebra.smul_def, map_mul, map_div₀, ← B₁.agrees, hr] at h
    exact h
  have hy : emb σ (x₀ - v₀*y) =
      (∑ i, ((q i:ℂ) - ↑⌊q i⌋) * emb σ (B₁.v i)) * emb σ v₀ := by
    simp only [y,map_sub,map_mul,map_sum,map_intCast,sub_mul,sum_sub_distrib,hq]
    rw [div_mul_cancel₀ _ (show emb σ v₀ ≠ 0 from (map_ne_zero σ).mpr hn)]
    ring
  rw [hy,norm_mul]
  refine mul_le_mul ?_ (mem_box.mp hb σ) (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ : Idx F, exp a)
  · apply sum_le_sum
    intro i _
    rw [norm_mul]
    exact (mul_le_mul (floor_error _) (mem_box.mp (B₁.size i) σ)
      (norm_nonneg _) zero_le_one).trans (one_mul _).le
  · simp [Idx]
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {B: Finset ℂ} {y: ℂ} {R K: ℝ} {r: ℕ} {F: StableField}
variable {v w: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)} {M₀ Λ: ℝ}
structure Span (F : StableField) (M₀ Λ : ℝ) : Prop where
  min : 100 ≤ M₀
  disc : delta F.K ≤ M₀
  dim : (F.degree:ℝ) ≤ M₀
  wide : 10000*M₀^4 ≤ Λ
def stretch (F : StableField) (Λ : ℝ) := Λ / F.degree
def radius (F : StableField) (M₀ Λ : ℝ) := exp (M₀ + stretch F Λ)
def reach (F : StableField) (Λ : ℝ) := exp (stretch F Λ / 4)
lemma dim_one (F : StableField) : 1 ≤ (F.degree:ℝ) := by
  exact_mod_cast (show 1 ≤ F.degree from F.degree_pos)
lemma stretch_dim (F : StableField) (Λ : ℝ) : stretch F Λ * F.degree = Λ :=
  div_mul_cancel₀ Λ (Nat.cast_ne_zero.mpr F.degree_pos.ne')
namespace Span
variable (env: Span F M₀ Λ)
include env
lemma pos : 0 < M₀ := by linarith [env.min]
lemma long : 10000*M₀^3 ≤ stretch F Λ := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr F.degree_pos)).mpr
  exact (mul_le_mul_of_nonneg_left env.dim (by have := env.pos; positivity :
    0 ≤ 10000*M₀^3)).trans (by linarith only [env.wide])
lemma square : 10000*M₀^2 ≤ stretch F Λ := by
  nlinarith [mul_nonneg (sq_nonneg M₀) (show 0 ≤ M₀-1 by linarith [env.min]),env.long]
lemma enough : 10000*M₀ ≤ stretch F Λ := by nlinarith [env.square,env.min]
lemma covered : 10000*M₀^2 ≤ Λ := by
  nlinarith [env.square,stretch_dim F Λ,dim_one F,env.enough,env.pos]
lemma large : 1000000 ≤ Λ := by nlinarith [env.covered,env.min]
set_option maxHeartbeats 1600000 in
lemma small_reps (hi : I ≠ 0) (hl : logN I ≤ Λ/8) (x₀ : 𝓞 F.K) :
    ∃ y₀ ∈ Lattice.box F.K (reach F Λ), x₀ - y₀ ∈ I := by
  let r := stretch F Λ
  have ds : deg F.K = (F.degree:ℝ) := rfl
  have hs : logN I + delta F.K/2 + 2*deg F.K ≤
      ∑ w : InfinitePlace F.K, (w.mult:ℝ)*(r/6) := by
    rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
    change _ ≤ deg F.K*(stretch F Λ/6)
    rw [ds]
    nlinarith [env.dim, env.disc, env.covered, env.min, stretch_dim F Λ]
  obtain ⟨v,hv,hv',h⟩ := small_point hi _ hs
  obtain ⟨B⟩ := PrimeMass.frame env.disc
  obtain ⟨y,hy,hd⟩ := rounded B hv' ((mem_box (R := exp (r/6))).mpr
    (fun σ => h (InfinitePlace.mk σ))) x₀
  refine ⟨y,mem_box.mpr fun σ => (mem_box.mp hy σ).trans ?_, Ideal.mem_of_dvd _ hd hv⟩
  calc
    _ ≤ exp M₀ * exp (PrimeMass.height F M₀) * exp (r/6) := by
      gcongr
      linarith [env.dim, add_one_le_exp M₀]
    _ ≤ reach F Λ := by
      rw [← exp_add,← exp_add,reach,exp_le_exp]
      unfold r PrimeMass.height
      nlinarith [env.min,env.dim,env.square]
end Span
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {g: Motion} {x t z: ℂ} {s: Segment} {J K: ℝ} {F: StableField}
variable {v w: ℂ} {a b e h ρ: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {v₀ w₀: 𝓞 F.K} {I₀: NZ F.K}
namespace Wide
open Growth Initial
variable {I J: Ideal (𝓞 F.K)}
abbrev Frequency (F : StableField) := AddChar (𝓞 F.K) ℂ
def periodic (I : Ideal (𝓞 F.K)) (χ : Frequency F) : Prop := ∀ x ∈ I, χ x = 1
def extend (I₀ : NZ F.K) (χ : AddChar (Residues I₀) ℂ) : Frequency F :=
  χ.compAddMonoidHom (Ideal.Quotient.mk I₀.val).toAddMonoidHom
def spectrum (I₀ : NZ F.K) : Finset (Frequency F) :=
  univ.image (extend I₀)
def wave (χ : Frequency F) (z : ℂ) := χ (reprZ F z)
lemma nz (I₀ : NZ F.K) : I₀.val ≠ 0 := nonZeroDivisors.ne_zero I₀.property
variable {χ: Frequency F}
lemma periodic.mono (h : periodic I χ) (hk : J ≤ I) : periodic J χ :=
  fun x hx => h x (hk hx)
lemma periodic.sup (h : periodic I χ) (h' : periodic J χ) : periodic (I ⊔ J) χ := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [AddChar.map_add_eq_mul,h a ha,h' b hb,one_mul]
lemma periodic.eq (h : periodic I χ) (hv : v₀ - w₀ ∈ I) : χ v₀ = χ w₀ := by
  calc
    _ = χ (v₀ - w₀ + w₀) := by rw [sub_add_cancel]
    _ = _ := by rw [AddChar.map_add_eq_mul,h _ hv,one_mul]
lemma ext_apply (I₀ : NZ F.K) (f : AddChar (Residues I₀) ℂ) (v : 𝓞 F.K) :
    extend I₀ f v = f (Ideal.Quotient.mk I₀.val v) := rfl
lemma ext_inj (I₀ : NZ F.K) : Function.Injective (extend I₀) := by
  intro f g h
  apply AddChar.ext
  intro x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun t : Frequency F => t v) h
lemma mem_spectrum : χ ∈ spectrum I₀ ↔ periodic I₀.val χ := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    intro x hx
    rw [ext_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,AddChar.map_zero_eq_one]
  · intro h
    let ρ := Ideal.Quotient.mk I₀.val
    let s := Function.invFun ρ
    have hs (x : Residues I₀) : ρ (s x) = x :=
      Function.rightInverse_invFun Ideal.Quotient.mk_surjective x
    have e (v : 𝓞 F.K) : χ (s (ρ v)) = χ v :=
      h.eq (Ideal.Quotient.eq.mp (hs _))
    let f : AddChar (Residues I₀) ℂ :=
      { toFun := fun z => χ (s z)
        map_zero_eq_one' := by rw [← map_zero ρ,e,AddChar.map_zero_eq_one]
        map_add_eq_mul' := by
          intro a b
          conv_lhs => rw [← hs a,← hs b,← map_add,e,AddChar.map_add_eq_mul] }
    exact mem_image.mpr ⟨f,mem_univ _,AddChar.ext _ _ e⟩
lemma spectrum_phase (h : χ ∈ spectrum I₀) : Phase (integral F) (wave χ) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  exact (admits_residue I₀).phase f
lemma fourier (I₀ : NZ F.K) (v w : 𝓞 F.K) :
    ∑ χ ∈ spectrum I₀, χ v * conj (χ w) =
      if v - w ∈ I₀.val then (sizeI I₀:ℂ) else 0 := by
  rw [spectrum,sum_image (ext_inj _).injOn]
  simp only [ext_apply]
  rw [full_orth,res_q,Ideal.Quotient.eq]
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x z: ℂ} {J K: ℝ} {F: StableField}
variable {v: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {I₀: NZ F.K}
namespace Wide
open Growth Initial
variable {I J: Ideal (𝓞 F.K)} {M₀ Λ: ℝ}
variable {χ ψ: Frequency F}
def Short (Λ : ℝ) (χ : Frequency F) : Prop :=
  ∃ I₀ : NZ F.K, logN I₀.val ≤ Λ/16 ∧ χ ∈ spectrum I₀
lemma Short.phase (h : Short Λ χ) : Phase (integral F) (wave χ) := by
  obtain ⟨_,_,hm⟩ := h
  exact spectrum_phase hm
lemma periodic.div (h : periodic I χ) (h' : periodic J ψ) :
    periodic (I*J) (χ/ψ) := by
  intro x hx
  rw [AddChar.div_apply,h _ (Ideal.mul_le_left hx),
    h' _ (J.neg_mem (Ideal.mul_le_right hx)),mul_one]
lemma at_eval (χ : Frequency F) (x : 𝓞 F.K) : wave χ (F.evalC x) = χ x := by
  rw [wave,rep_eval]
lemma eval_in (F : StableField) (x : 𝓞 F.K) : F.evalC x ∈ integral F := ⟨x,rfl⟩
lemma sub_wave (h : Phase (integral F) (wave ψ)) (χ : Frequency F) (x : ℂ) :
    wave (χ/ψ) x = wave χ x * conj (wave ψ x) := by
  have hm := h.neg (eval_in F (reprZ F x))
  rw [← map_neg, at_eval, at_eval] at hm
  exact congrArg (fun z => χ (reprZ F x)*z) hm
lemma far {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {f : AddChar Γ ℂ} (hf : f ≠ 1) :
    ∃ x, 1 ≤ ‖f x - 1‖ := by
  by_contra! h
  have hh := (norm_sum_le (univ : Finset Γ) (fun x => f x - 1)).trans_lt
    (sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x))
  simpa [sum_sub_distrib,AddChar.sum_eq_zero_of_ne_one hf] using hh
lemma Short.apart (env : Span F M₀ Λ) (h : Short Λ χ) (h' : Short Λ ψ) (hne : χ ≠ ψ) :
    Phase (integral F) (wave (χ/ψ)) ∧
    ∃ z ∈ Lattice.box F.K (reach F Λ), 1 ≤ ‖wave (χ/ψ) (F.evalC z) - 1‖ := by
  obtain ⟨I,hi,hm⟩ := h
  obtain ⟨J,hj,hn⟩ := h'
  have hc : χ/ψ ∈ spectrum (I*J) :=
    mem_spectrum.mpr ((mem_spectrum.mp hm).div (mem_spectrum.mp hn))
  refine ⟨spectrum_phase hc,?_⟩
  obtain ⟨f,_,hf⟩ := mem_image.mp hc
  have hfn : f ≠ 1 := by
    intro h
    apply hne
    apply div_eq_one.mp
    rw [← hf,h]
    exact AddChar.ext _ _ (fun x => rfl)
  obtain ⟨x,hx⟩ := far hfn
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hs : logN (I*J).val ≤ Λ/8 := by
    change logN (I.val*J.val) ≤ _
    rw [logN_mul (nz I) (nz J)]
    linarith
  obtain ⟨z,hz,hz'⟩ := env.small_reps (nz (I*J)) hs v
  refine ⟨z,hz,?_⟩
  rw [at_eval,← (mem_spectrum.mp hc).eq hz',← hf,ext_apply]
  exact hx
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U B: Finset ℂ} {x y z: ℂ} {H J K: ℝ} {n r: ℕ} {F: StableField}
variable {v: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
variable {J: Ideal (𝓞 F.K)} {M₀ Λ: ℝ}
def cube (F : StableField) (H : ℝ) := (Lattice.box F.K H).image F.evalC
lemma mem_cube : x ∈ cube F H ↔ Whole F x H := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨(show IsIntegral ℤ (v:F.K) from v.property).map F.K.subtype.toIntAlgHom, v,rfl, mem_box.mp hv⟩
  · intro h
    exact mem_image.mpr ⟨_,reprZ_box h,eval_rep (whole_in h)⟩
lemma cube_zero (F : StableField) (h : 0 ≤ H) : 0 ∈ cube F H := by
  exact mem_image.mpr ⟨0,mem_box.mpr (by simpa),map_zero _⟩
lemma cube_in : ∀ x ∈ cube F H, x ∈ integral F :=
  fun _ hx => whole_in (mem_cube.mp hx)
lemma cube_card (F : StableField) (h : 0 ≤ H) :
    ((cube F H).card:ℝ) ≤ (2*H+1)^F.degree := by
  rw [cube,card_image_of_injective _ F.evalC_injective]
  exact card_box _ h
lemma in_cube {J : ℝ} (h : U ⊆ cube F H) (hn : (n:ℝ) * H ≤ J) :
    n • U ⊆ cube F J :=
  fun _ hx => mem_cube.mpr ((Whole.nsmul (fun _ hu => mem_cube.mp (h hu)) hx).mono hn)
namespace Span
def bill (M₀ Λ : ℝ) := exp (Λ + 2*M₀^2)
variable (env: Span F M₀ Λ)
include env
lemma rpos : 1000000 ≤ stretch F Λ := by linarith [env.enough,env.min]
lemma basis_card (h : P ⊆ cube F (radius F M₀ Λ)) :
    (P.card:ℝ) ≤ bill M₀ Λ := by
  have hh : 0 ≤ radius F M₀ Λ := (exp_pos _).le
  apply (Nat.cast_le.mpr (card_le_card h)).trans
  apply (cube_card F hh).trans
  have hc : 2*radius F M₀ Λ + 1 ≤ exp (2*M₀+stretch F Λ) := by
    rw [radius,show 2*M₀+stretch F Λ = M₀ + (M₀+stretch F Λ) by ring, exp_add M₀ (M₀+stretch F Λ)]
    have h1 : 1 ≤ exp (M₀+stretch F Λ) := one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
    nlinarith [add_one_le_exp M₀,env.min]
  refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
  rw [← exp_nat_mul,bill,exp_le_exp]
  nlinarith [env.dim,env.min,stretch_dim F Λ]
set_option maxHeartbeats 1600000 in
lemma shift_card (h : P ⊆ cube F (radius F M₀ Λ)) (hb : B ⊆ cube F (exp (stretch F Λ))) :
    ((P - (16*F.degree) • B).card:ℝ) ≤ exp (Λ+3*M₀^2) := by
  let r := stretch F Λ
  have eh : 0 ≤ radius F M₀ Λ := (exp_pos _).le
  have eb : exp r * (16 * (F.degree:ℝ)) ≤ radius F M₀ Λ := by
    rw [radius,add_comm,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hh := add_one_le_exp (M₀/2)
    rw [show M₀ = M₀/2 + M₀/2 by ring,exp_add]
    nlinarith [env.min,env.dim]
  have hi : P - (16*F.degree) • B ⊆ cube F (2*radius F M₀ Λ) := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hx
    apply mem_cube.mpr
    refine ((mem_cube.mp (h hy)).sub (Whole.nsmul (fun _ hx => mem_cube.mp (hb hx)) hz)).mono ?_
    push_cast
    change _ + 16 * (F.degree:ℝ) * exp r ≤ _
    linarith
  apply (Nat.cast_le.mpr (card_le_card hi)).trans
  apply (cube_card F (show 0 ≤ 2*radius F M₀ Λ by positivity)).trans
  have hc : 2*(2*radius F M₀ Λ)+1 ≤ exp (3*M₀+stretch F Λ) := by
    rw [radius,show 3*M₀+stretch F Λ = 2*M₀ + (M₀+stretch F Λ) by ring,exp_add (2*M₀)]
    have h1 : 1 ≤ exp (M₀+stretch F Λ) := one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
    nlinarith [add_one_le_exp (2*M₀),env.min]
  refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  nlinarith [env.dim,env.min,stretch_dim F Λ]
end Span
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {U B: Finset ℂ} {x: ℂ} {k n r: ℕ} {F: StableField}
variable {a e h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
variable {M₀ Λ: ℝ}
lemma slow_step {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/4)
    (h : ((n • U).card:ℝ) < exp (n*a)) :
    ∃ k < n, 2*(((k • U+U).card:ℝ) - (k • U).card) ≤ 4*a*(k • U).card := by
  have e : exp a ≤ 1+2*a := (exp_bound_div_one_sub_of_interval ha.le
    (by linarith)).trans ((div_le_iff₀ (by linarith : 0 < 1-a)).mpr (by nlinarith))
  by_contra! hn
  suffices hh : ∀ i ≤ n, exp (i*a) ≤ ((i • U).card:ℝ) from (not_le.mpr h) (hh n le_rfl)
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := hi
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,add_smul,one_smul]
    refine (mul_le_mul (ih hi'.le) e (exp_pos _).le (Nat.cast_nonneg _)).trans ?_
    linarith [hn i hi']
namespace Span
variable (env: Span F M₀ Λ)
include env
set_option maxHeartbeats 1600000 in
lemma cushion :
    ∃ B ⊆ cube F (exp (stretch F Λ)), B.Nonempty ∧
      2*(((B + cube F (reach F Λ)).card:ℝ) - B.card) ≤ exp (-(stretch F Λ/8))*B.card := by
  let r := stretch F Λ
  let U := cube F (reach F Λ)
  let n := ⌈16*Λ * exp (r/8)⌉₊
  let a := exp (-(r/8))/4
  have hr : 1000000 ≤ r := env.rpos
  have hr' : 10000*(F.degree:ℝ) ≤ r := by unfold r; linarith [env.enough,env.dim]
  have hr2 : r*F.degree = Λ := stretch_dim F Λ
  have hn : (n:ℝ) * reach F Λ ≤ exp r := by
    have hl : 0 < Λ := by linarith [env.large]
    have h1 : (n:ℝ) ≤ (16*Λ+1)*exp (r/8) := by
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*Λ * exp (r/8))).le.trans
        (by linarith [add_one_le_exp (r/8)])
    have h2 : 16*Λ+1 ≤ exp (r/2) := by
      rw [show r/2 = r/4 + r/4 by ring,exp_add]
      nlinarith [add_one_le_exp (r/4)]
    unfold reach
    change (n:ℝ) * exp (r/4) ≤ _
    refine (mul_le_mul_of_nonneg_right (h1.trans
      (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  have small (k : ℕ) (h : k ≤ n) : k • U ⊆ cube F (exp r) :=
    in_cube (Subset.refl _) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (exp_pos _).le).trans hn)
  have hh : (n:ℝ)*a ≥ 4*Λ := by
    calc
      _ ≥ (16*Λ * exp (r/8))*a :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by unfold a; positivity)
      _ = 4*Λ := by rw [show a = (exp (r/8))⁻¹/4 by unfold a; rw [exp_neg]]; field_simp; ring
  have hw : ((n • U).card:ℝ) < exp (n*a) := by
    have sub : n • U ⊆ cube F (radius F M₀ Λ) := fun x hx => mem_cube.mpr
      ((mem_cube.mp (small n le_rfl hx)).mono (exp_le_exp.mpr (by unfold r; linarith [env.min])))
    apply (env.basis_card sub).trans_lt
    rw [bill,exp_lt_exp]
    linarith [env.covered,env.large]
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1/4 := by
    unfold a
    gcongr
    exact exp_le_one_iff.mpr (by linarith)
  obtain ⟨k,hk,h⟩ := slow_step ha hb hw
  exact ⟨k • U, small k hk.le,
    ⟨0,Finset.zero_mem_nsmul (cube_zero F (exp_pos _).le)⟩,
    by rw [show exp (-(stretch F Λ/8)) = 4*a by unfold a r; ring]; exact h⟩
end Span
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {U B: Finset ℂ} {x z: ℂ} {F: StableField}
variable {b d h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
variable {M₀ Λ: ℝ}
variable {χ ψ: Frequency F} {𝒳: Finset (Frequency F)}
namespace Span
variable (env: Span F M₀ Λ)
include env
lemma decorrelate (hb : B ⊆ cube F (exp (stretch F Λ))) (hn : B.Nonempty)
    (hm : 2*(((B + cube F (reach F Λ)).card:ℝ) - B.card) ≤ exp (-(stretch F Λ/8))*B.card)
    (h : Short Λ χ) (h' : Short Λ ψ) (he : χ ≠ ψ) :
    (‖corr B (wave χ) (wave ψ)‖ / B.card)^(16*F.degree) ≤ exp (-2*Λ) := by
  obtain ⟨ha,z,hz,hf⟩ := h.apart env h' he
  have ht := phase_move ha (fun x hx => cube_in x (hb hx))
    (cube_zero F (exp_pos _).le) (mem_image_of_mem F.evalC hz) (eval_in F z)
  have hc : corr B (wave χ) (wave ψ) = ∑ x ∈ B, wave (χ/ψ) x :=
    sum_congr rfl (fun x _ => (sub_wave h'.phase χ x).symm)
  rw [hc]
  have hd : 0 < (B.card:ℝ) := Nat.cast_pos.mpr hn.card_pos
  have hl := (div_le_iff₀ hd).mpr ((le_mul_of_one_le_left (norm_nonneg _)
    hf).trans (ht.trans hm))
  apply (pow_le_pow_left₀ (by positivity) hl _).trans
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [stretch_dim F Λ]
set_option maxHeartbeats 1600000 in
lemma test_box (hs : ∀ χ ∈ 𝒳, Short Λ χ) :
    Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
      (exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ))) := by
  obtain ⟨B,hb,hn,hm⟩ := env.cushion
  have h : Tested B 𝒳 (fun _ => 1) wave (16*F.degree) (1+𝒳.card*exp (-2*Λ)) := by
    intro χ hχ
    apply le_trans (b := ∑ ψ ∈ 𝒳, ((if χ = ψ then (1:ℝ) else 0) + exp (-2*Λ)))
    · apply sum_le_sum
      intro ψ hψ
      rw [one_mul]
      split
      · exact (pow_le_one₀ (overlap_nonneg B _ _)
          (overlap_le (hs χ hχ).phase (hs ψ hψ).phase B)).trans
            (le_add_of_nonneg_right (exp_pos _).le)
      · rename_i he
        rw [zero_add]
        exact env.decorrelate hb hn hm (hs χ hχ) (hs ψ hψ) he
    · rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => (1:ℝ)) hχ,sum_const,nsmul_eq_mul]
  intro f
  apply (h.lift (fun _ _ => zero_le_one) (fun χ hχ => (hs χ hχ).phase)
    hn (fun x hx => cube_in x (hb hx)) cube_in f).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (env.shift_card (Subset.refl _) hb) (by positivity))
    (Energy.nonneg (fun _ _ => zero_le_one) _)
set_option maxHeartbeats 1600000 in
lemma synthesis (hs : ∀ χ ∈ 𝒳, Short Λ χ) :
    Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
      (exp (Λ+4*M₀^2)) := by
  have h := env.test_box hs
  have h0 := h.dual (fun _ _ => zero_le_one) (by positivity)
    (singleton_subset_iff.mpr (cube_zero F (exp_pos _).le)) (fun _ => 1)
  have h1 : ∀ χ ∈ 𝒳, wave χ 0 = 1 := fun χ hχ => (hs χ hχ).phase.zero
  simp only [sum_singleton, one_mul, norm_one,one_pow,mul_one] at h0
  have hc : (𝒳.card:ℝ) ≤ exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)) := by
    have h' : ∑ χ ∈ 𝒳, ‖wave χ 0‖ ^ 2 = ∑ _ ∈ 𝒳, (1:ℝ) :=
      sum_congr rfl (fun χ hχ => by rw [h1 χ hχ,norm_one,one_pow])
    rw [h'] at h0
    simpa using h0
  have hl : exp (Λ+3*M₀^2) * exp (-2*Λ) ≤ 1/2 := by
    rw [← exp_add, show Λ+3*M₀^2 + -2*Λ = -(Λ-3*M₀^2) by ring,exp_neg]
    rw [inv_eq_one_div]
    gcongr
    linarith [env.large,env.covered,add_one_le_exp (Λ-3*M₀^2)]
  have he : exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)) ≤ exp (Λ+4*M₀^2) := by
    apply le_trans (b := exp (Λ+3*M₀^2)*2)
    · linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) 𝒳.card)]
    · rw [show Λ+4*M₀^2 = (Λ+3*M₀^2)+M₀^2 by ring,exp_add (Λ+3*M₀^2)]
      gcongr
      nlinarith [add_one_le_exp (M₀^2),env.min]
  exact fun f => (h f).trans (mul_le_mul_of_nonneg_right he
    (Energy.nonneg (fun _ _ => zero_le_one) _))
lemma spectrum_bound (hs : ∀ χ ∈ 𝒳, Short Λ χ) (hu : U ⊆ cube F (radius F M₀ Λ))
    (d : ℂ → ℂ) :
    ∑ χ ∈ 𝒳, ‖∑ x ∈ U, d x * wave χ x‖ ^ 2 ≤ exp (Λ+4*M₀^2) * ∑ x ∈ U, ‖d x‖ ^ 2 := by
  simpa only [one_mul] using
    (env.synthesis hs).dual (fun _ _ => zero_le_one) (exp_pos _).le hu d
end Span
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {U A: Finset ℂ} {S: Finset Comparison} {p: ℂ} {K: ℝ} {F: StableField}
variable {e h T: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K} {I₀: NZ F.K} {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)} {Λ: ℝ}
variable {χ: Frequency F}
-- UniformSamples
lemma other_prime (h : p₀ ∉ T₀) : IsCoprime p₀.asIdeal (factors T₀) := by
  apply IsCoprime.prod_right
  exact fun q hq => Ideal.isCoprime_iff_sup_eq.mpr
    (p₀.isMaximal.coprime_of_ne q.isMaximal
      (fun e => h (IsDedekindDomain.HeightOneSpectrum.ext e ▸ hq)))
lemma disjoint_factors (h : Disjoint S₀ T₀) : IsCoprime (factors S₀) (factors T₀) :=
  IsCoprime.prod_left fun _ hp => other_prime (disjoint_left.mp h hp)
set_option maxHeartbeats 1600000 in
lemma periodic.required (hm : periodic (I * factors S₀) χ) (h : ¬periodic I χ) :
    ∃ p ∈ S₀, ∀ T, periodic (I * factors T) χ → p ∈ T := by
  induction S₀ using Finset.induction_on with
  | empty => simp [factors] at hm; exact (h hm).elim
  | @insert p A hp ih =>
    by_cases hA : periodic (I*factors A) χ
    · obtain ⟨q,hq,hq'⟩ := ih hA
      exact ⟨q,mem_insert_of_mem hq,hq'⟩
    refine ⟨p,mem_insert_self _ _,fun T ht => ?_⟩
    by_contra hpt
    have e : p.asIdeal ⊔ factors T = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp (other_prime hpt)
    have h1 : periodic (I*factors A*p.asIdeal) χ := by
      rw [mul_assoc,mul_comm (factors A)]
      simpa only [factors,prod_insert hp] using hm
    have h2 : periodic (I*factors A*factors T) χ := by
      rw [mul_right_comm]
      exact ht.mono Ideal.mul_le_left
    have hh := h1.sup h2
    rw [← Ideal.mul_sup,e,Ideal.mul_top] at hh
    exact hA hh
def attachI (I₀ : NZ F.K) (T : Finset (Place F.K)) := I₀ * packet T 1
lemma attach_val (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    (attachI I₀ T).val = I₀.val * factors T := by
  change I₀.val * (packet T 1).val = _
  simp only [packet_val,pow_one,factors]
lemma attach_log (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    logN (attachI I₀ T).val = logN I₀.val + price T := by
  change logN (I₀.val * (packet T 1).val) = _
  rw [logN_mul (nz _) (nz _),packet_log]
def prob (S₀ : Finset (Place L₀)) := ∏ p ∈ S₀, chance p
lemma prob_pos (T : Finset (Place L₀)) : 0 < prob T :=
  prod_pos (fun _ _ => chance_pos _)
lemma prob_union {T U : Finset (Place L₀)} (h : Disjoint T U) :
    prob (T ∪ U) = prob T * prob U := prod_union h
lemma prob_val (T : Finset (Place L₀)) : prob T = exp (-price T) := by
  simp only [prob,price,chance,exp_neg,exp_sum,prod_inv_distrib,exp_log (primeSize_pos _)]
lemma prob_powerset (T : Finset (Place L₀)) :
    ∑ S ∈ T.powerset, prob S ≤ exp (volume T) := by
  rw [volume,exp_sum]
  unfold prob
  rw [← prod_one_add]
  apply prod_le_prod (fun i _ => add_nonneg zero_le_one (chance_pos _).le)
  exact fun i _ => by linarith [add_one_le_exp (chance i)]
lemma attach_prob (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    (sizeI (attachI I₀ T))⁻¹ = (sizeI I₀)⁻¹ * prob T := by
  rw [attachI,sizeI_mul,packet_size,prob_val,exp_neg,mul_inv, Nat.cast_one,one_mul]
def novel (I₀ : NZ F.K) (T : Finset (Place F.K)) :=
  spectrum (attachI I₀ T) \ spectrum I₀
lemma novel_witness (h : χ ∈ novel I₀ S₀) :
    ∃ p ∈ S₀, ∀ T, χ ∈ novel I₀ T → p ∈ T := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp h
  rw [mem_spectrum,attach_val] at hm
  obtain ⟨p,hp,hh⟩ := hm.required (mt mem_spectrum.mpr hn)
  exact ⟨p,hp,fun T ht => hh T (by
    rw [← attach_val,← mem_spectrum]; exact (mem_sdiff.mp ht).1)⟩
lemma novel_short (h : χ ∈ novel I₀ S₀)
    (hl : logN I₀.val + price S₀ ≤ Λ/16) : Short Λ χ :=
  ⟨_,by rwa [attach_log],(mem_sdiff.mp h).1⟩
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {A: Finset ℂ} {S: Finset Comparison} {g: Motion} {x y p t: ℂ} {s: Segment} {C Y K: ℝ} {F: StableField} {ι: Type} [Fintype ι] [DecidableEq ι]
variable {a b e h T: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K} {I₀: NZ F.K} {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {Λ: ℝ}
variable {χ: Frequency F} {𝒳: Finset (Frequency F)}
variable {𝒟: Finset (Finset (Place F.K))}
lemma p_cost (hp : Y ≤ log (primeSize p₀)) : chance p₀ ≤ exp (-Y) := by
  rw [chance,exp_neg]
  exact (inv_le_inv₀ (primeSize_pos _) (exp_pos _)).mpr ((le_log_iff_exp_le (primeSize_pos _)).mp hp)
lemma required_bound (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ T ∈ 𝒟, p₀ ∈ T) :
    ∑ T ∈ 𝒟, prob T ≤ chance p₀ * exp (volume S₀) := by
  let g := fun T : Finset (Place F.K) => T.erase p₀
  have h1 : Set.InjOn g (𝒟 : Set (Finset (Place F.K))) := by
    intro x hx y hy e
    have he := congrArg (insert p₀) e
    simpa only [g,insert_erase (hp x hx),insert_erase (hp y hy)] using he
  have h2 : 𝒟.image g ⊆ S₀.powerset := by
    intro _ ht
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (h hT)))
  calc
    _ = chance p₀ * ∑ T ∈ 𝒟.image g, prob T := by
      rw [sum_image h1,mul_sum]
      exact sum_congr rfl (fun T hT => (mul_prod_erase T chance (hp T hT)).symm)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg h2 (fun T _ _ => (prob_pos T).le)).trans
        (prob_powerset S₀)) (chance_pos _).le
lemma novel_mass (h : 𝒟 ⊆ S₀.powerset)
    (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p)) (hc : χ ∈ 𝒟.biUnion (novel I₀)) :
    ∑ T ∈ 𝒟 with χ ∈ novel I₀ T, prob T ≤ exp (volume S₀ - Y) := by
  obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hc
  obtain ⟨p,hp',hr⟩ := novel_witness ht
  have hy := p_cost (hp p (mem_powerset.mp (h hT) hp'))
  rw [sub_eq_neg_add,exp_add]
  exact (required_bound ((filter_subset _ _).trans h)
    (fun A hA => hr A (mem_filter.mp hA).2)).trans
    (mul_le_mul_of_nonneg_right hy (exp_pos _).le)
lemma reverse_sum {ι ι' : Type} (S : Finset ι) (t : ι → Finset ι')
    (a : ι → ℝ) (b : ι' → ℝ) :
    ∑ i ∈ S, a i * ∑ j ∈ t i, b j =
    ∑ j ∈ S.biUnion t, (∑ i ∈ S with j ∈ t i, a i) * b j := by
  simp only [sum_filter,mul_sum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := S.biUnion t)]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  have h : (S.biUnion t).filter (· ∈ t i) = t i := by
    ext j
    exact mem_filter.trans ⟨And.right,fun hj => ⟨mem_biUnion.mpr ⟨i,hi,hj⟩,hj⟩⟩
  rw [h]
lemma summed_cost {f : Frequency F → ℝ} (hn : ∀ χ, 0 ≤ f χ)
    (hf : ∀ 𝒳, (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, f χ ≤ C)
    (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p))
    (hl : ∀ T ∈ 𝒟, logN I₀.val + price T ≤ Λ/16) :
    ∑ T ∈ 𝒟, prob T * ∑ χ ∈ novel I₀ T, f χ ≤ exp (volume S₀ - Y) * C := by
  rw [reverse_sum]
  apply le_trans (b := exp (volume S₀ - Y) * ∑ χ ∈ 𝒟.biUnion (novel I₀), f χ)
  · rw [mul_sum]
    exact sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_right (novel_mass h hp hχ) (hn χ)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply hf
  intro χ hχ
  obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hχ
  exact novel_short ht (hl T hT)
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {A B: Finset ℂ} {x p t z: ℂ} {C H K: ℝ} {r: ℕ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α ι₀: Type}
open Descent Erdos89.FinitePlace
variable {I₀: NZ F.K}
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)} {M₀ Λ: ℝ}
variable {χ: Frequency F} {𝒳: Finset (Frequency F)}
variable {A₁: Finset α} {B₁: Finset ι₀} {r₁: α → ℂ} {r₂: ι₀ → ℂ}
def massAt (A : Finset α) (r : α → ℂ) (χ : Frequency F) : ℂ := ∑ x ∈ A, wave χ (r x)
def billAt (A : Finset α) (r : α → ℂ) (B : Finset ι₀) (t : ι₀ → ℂ) (χ : Frequency F) :=
  ‖massAt A r χ‖ * ‖massAt B t χ‖
def SumBound (F : StableField) (Λ C : ℝ) (A : Finset α) (r : α → ℂ) (B : Finset ι₀)
    (t : ι₀ → ℂ) :=
  ∀ 𝒳 : Finset (Frequency F), (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, billAt A r B t χ ≤ C
def Classes (F : StableField) (Λ H : ℝ) (A : Finset α) (r : α → ℂ) :=
  ∀ 𝒳 : Finset (Frequency F), (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, ‖massAt A r χ‖^2 ≤ H
lemma Classes.pair (ha : Classes F Λ H A₁ r₁) (hb : Classes F Λ K B₁ r₂) :
    SumBound F Λ (√H * √K) A₁ r₁ B₁ r₂ := by
  intro 𝒳 h𝒳
  apply (Real.sum_mul_le_sqrt_mul_sqrt 𝒳
    (fun χ => ‖massAt A₁ r₁ χ‖) (fun χ => ‖massAt B₁ r₂ χ‖)).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (ha 𝒳 h𝒳)) (Real.sqrt_le_sqrt (hb 𝒳 h𝒳))
    (sqrt_nonneg _) (sqrt_nonneg _)
lemma Span.classes (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ)) :
    Classes F Λ (exp (Λ+4*M₀^2) * A₁.card) A₁ r₁ := by
  have hi : A₁.image r₁ ⊆ cube F (radius F M₀ Λ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_cube.mpr (hs _ hx)
  intro 𝒳 h𝒳
  simpa only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one,
    card_image_of_injOn h,sum_image h,massAt] using env.spectrum_bound h𝒳 hi (fun _ => 1)
lemma Span.pair (env : Span F M₀ Λ) (ha : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (hb : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ)) :
    SumBound F Λ (exp (Λ+4*M₀^2) * (√(A₁.card:ℝ) * √(B₁.card:ℝ))) A₁ r₁ B₁ r₂ := by
  have h := (env.classes ha hs).pair (env.classes hb ht)
  rw [Real.sqrt_mul (exp_pos _).le,Real.sqrt_mul (exp_pos _).le,mul_mul_mul_comm,
    Real.mul_self_sqrt (exp_pos _).le] at h
  exact h
def collision (I : NZ F.K) (r : α → ℂ) (t : ι₀ → ℂ) (x : α × ι₀) : ℝ :=
  if reprZ F (r x.1) - reprZ F (t x.2) ∈ I.val then 1 else 0
def sample (F : StableField) (r : α → ℂ) (t : ι₀ → ℂ) (x : α × ι₀) (p : Place F.K) : ℝ :=
  if reprZ F (r x.1) - reprZ F (t x.2) ∈ p.asIdeal then 1 else 0
lemma collision_nonneg (I₀ : NZ F.K) (x : α × ι₀) : 0 ≤ collision I₀ r₁ r₂ x := by
  unfold collision; split <;> simp
lemma sample_range (F : StableField) (x : α × ι₀) (p : Place F.K) :
    sample F r₁ r₂ x p ∈ Set.Icc (0:ℝ) 1 := by unfold sample; split <;> simp
lemma collision_transform (I₀ : NZ F.K) (A₁ : Finset α) (r₁ : α → ℂ)
    (B₁ : Finset ι₀) (r₂ : ι₀ → ℂ) :
    ((∑ x ∈ A₁ ×ˢ B₁, collision I₀ r₁ r₂ x : ℝ) : ℂ) =
    (↑(sizeI I₀) : ℂ)⁻¹ *
      ∑ χ ∈ spectrum I₀, massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ) := by
  have he (χ : Frequency F) : massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ) =
      ∑ x ∈ A₁ ×ˢ B₁, wave χ (r₁ x.1) * conj (wave χ (r₂ x.2)) := by
    rw [massAt,massAt,map_sum,sum_mul_sum,sum_product]
  simp_rw [he]
  rw [sum_comm, mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold wave
  rw [fourier,collision]
  split
  · rw [Complex.ofReal_one,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sizeI_pos _).ne')]
  · rw [Complex.ofReal_zero,mul_zero]
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x p: ℂ} {C Y K: ℝ} {F: StableField}
variable {h T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α ι₀: Type}
open Descent Erdos89.FinitePlace
variable {I₀: NZ F.K} {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {Λ: ℝ}
variable {χ: Frequency F} {𝒳: Finset (Frequency F)}
variable {𝒟: Finset (Finset (Place F.K))}
variable {A₁: Finset α} {B₁: Finset ι₀} {r₁: α → ℂ} {r₂: ι₀ → ℂ}
def incidence (I₀ : NZ F.K) (A₁ : Finset α) (r₁ : α → ℂ)
    (B₁ : Finset ι₀) (r₂ : ι₀ → ℂ) := ∑ x ∈ A₁ ×ˢ B₁, collision I₀ r₁ r₂ x
lemma incidence_nonneg (I₀ : NZ F.K) : 0 ≤ incidence I₀ A₁ r₁ B₁ r₂ :=
  sum_nonneg (fun x _ => collision_nonneg I₀ x)
lemma bill_nonneg (χ : Frequency F) : 0 ≤ billAt A₁ r₁ B₁ r₂ χ :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)
lemma norm_charge (𝒳 : Finset (Frequency F)) :
    ‖∑ χ ∈ 𝒳, massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ)‖ ≤
      ∑ χ ∈ 𝒳, billAt A₁ r₁ B₁ r₂ χ := by
  apply (norm_sum_le _ _).trans
  simp [billAt]
lemma SumBound.incidence_bound (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (hl : logN I₀.val ≤ Λ/16) : incidence I₀ A₁ r₁ B₁ r₂ ≤ (sizeI I₀)⁻¹ * C := by
  have hn : incidence I₀ A₁ r₁ B₁ r₂ = ‖(incidence I₀ A₁ r₁ B₁ r₂:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (incidence_nonneg _)]
  rw [hn,incidence,collision_transform,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sizeI_pos _)]
  exact mul_le_mul_of_nonneg_left ((norm_charge _).trans
    (hb _ (fun _ h => ⟨_,hl,h⟩))) (inv_pos.mpr (sizeI_pos _)).le
lemma spectrum_grows (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    spectrum I₀ ⊆ spectrum (attachI I₀ T) :=
  fun _ h => mem_spectrum.mpr ((mem_spectrum.mp h).mono Ideal.mul_le_left)
set_option maxHeartbeats 1600000 in
lemma extra_bound (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    |incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂ * prob T| ≤
      (sizeI I₀)⁻¹ * (prob T * ∑ χ ∈ novel I₀ T, billAt A₁ r₁ B₁ r₂ χ) := by
  let f := fun χ : Frequency F => massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ)
  have he : ((incidence (attachI I₀ T) A₁ r₁ B₁ r₂ -
      incidence I₀ A₁ r₁ B₁ r₂ * prob T : ℝ):ℂ) =
      (↑((sizeI I₀)⁻¹ * prob T) : ℂ) * ∑ χ ∈ novel I₀ T, f χ := by
    rw [Complex.ofReal_sub,Complex.ofReal_mul,incidence,incidence,
      collision_transform,collision_transform,novel,sum_sdiff_eq_sub (spectrum_grows _ _),
      ← Complex.ofReal_inv,attach_prob]
    unfold f
    push_cast
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr (sizeI_pos _)) (prob_pos _)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_charge _) (mul_pos (inv_pos.mpr
    (sizeI_pos _)) (prob_pos _)).le
lemma SumBound.extra (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p))
    (hl : ∀ T ∈ 𝒟, logN I₀.val + price T ≤ Λ/16) :
    ∑ T ∈ 𝒟, |incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂ * prob T| ≤
      ((sizeI I₀)⁻¹ * C) * exp (volume S₀ - Y) := by
  apply (sum_le_sum (fun T _ => extra_bound (A₁ := A₁) (r₁ := r₁) (B₁ := B₁)
    (r₂ := r₂) I₀ T)).trans
  rw [← mul_sum, mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left (summed_cost bill_nonneg hb h hp hl)
    (inv_pos.mpr (sizeI_pos _)).le
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {V U: Finset ℂ} {S: Finset Comparison} {x y p: ℂ} {C R Y K: ℝ} {F: StableField}
variable {w: ℂ} {h T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α ι₀: Type}
open Descent Erdos89.FinitePlace
variable {v₀: 𝓞 F.K} {I₀: NZ F.K} {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {Λ: ℝ}
variable {𝒟: Finset (Finset (Place F.K))}
variable {A₁: Finset α} {B₁: Finset ι₀} {r₁: α → ℂ} {r₂: ι₀ → ℂ}
open Bonferroni
variable {Ω: Type} {f: Ω → Place F.K → ℝ}
lemma factors_mem {T : Finset (Place F.K)} :
    v₀ ∈ factors T ↔ ∀ p ∈ T, v₀ ∈ p.asIdeal := by
  have hv : (packet T 1).val = factors T := by simp only [packet_val,pow_one,factors]
  rw [← hv,← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le,packet_iff]
  simp only [pow_one,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
def Free (I₀ : NZ F.K) (S₀ : Finset (Place F.K)) :=
  ∀ p ∈ S₀, IsCoprime I₀.val p.asIdeal
lemma Free.mono (h : Free I₀ S₀) (ht : T₀ ⊆ S₀) : Free I₀ T₀ :=
  fun _ hp => h _ (ht hp)
lemma Free.attach (h : Free I₀ S₀) (ht : Disjoint S₀ T₀) : Free (attachI I₀ T₀) S₀ := by
  intro p hp
  rw [attach_val]
  exact (h _ hp).mul_left (other_prime (disjoint_left.mp ht hp)).symm
lemma Free.product (h : Free I₀ S₀) (x : α × ι₀) :
    collision I₀ r₁ r₂ x * ∏ p ∈ S₀, sample F r₁ r₂ x p =
      collision (attachI I₀ S₀) r₁ r₂ x := by
  have hh : IsCoprime I₀.val (factors S₀) := IsCoprime.prod_right h
  unfold sample collision
  rw [prod_boole,attach_val,Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hh),
    Submodule.mem_inf,factors_mem]
  split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto
def Flat (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (K C : ℝ) (w : Ω → ℝ) : Prop :=
  ∀ (U V : Finset (Place F.K)), U ⊆ S → V ⊆ S → Disjoint U V →
    ∀ 𝒟 ⊆ V.powerset, (∀ T ∈ 𝒟, price U + price T ≤ K) →
    ∀ Y, (∀ p ∈ V, Y ≤ log (primeSize p)) →
      totalError (fun x => w x * ∏ p ∈ U, f x p) f
        (∑ x ∈ R, w x * ∏ p ∈ U, f x p) chance 𝒟 R ≤
        (C * prob U) * exp (volume V - Y)
structure Regular (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (K C : ℝ) (w : Ω → ℝ) : Prop where
  flat : Flat R f S K C w
  nonneg : ∀ x ∈ R, 0 ≤ w x
  mass : ∑ x ∈ R, w x ≤ C
  data : ∀ x ∈ R, ∀ p ∈ S, f x p ∈ Set.Icc 0 1
lemma SumBound.regular (hb : SumBound F Λ C A₁ r₁ B₁ r₂) (hf : Free I₀ S₀)
    (hk : 0 ≤ K) (hl : logN I₀.val + K ≤ Λ/16) :
    Regular (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ K ((sizeI I₀)⁻¹*C) (collision I₀ r₁ r₂) := by
  refine ⟨?_,fun x _ => collision_nonneg _ x,hb.incidence_bound (by linarith),
    fun x _ p _ => sample_range _ x p⟩
  intro U V hu hv hd 𝒟 h𝒟 hs y hy
  have hl' : ∀ T ∈ 𝒟, logN (attachI I₀ U).val + price T ≤ Λ/16 := by
    intro T hT
    rw [attach_log]
    linarith [hs T hT]
  have he := hb.extra h𝒟 hy hl'
  have ft := (hf.mono hv).attach hd.symm
  unfold totalError
  simp_rw [(hf.mono hu).product]
  rw [attach_prob,mul_right_comm _ (prob U) C] at he
  refine (le_of_eq ?_).trans he
  refine sum_congr rfl fun T hT => ?_
  simp_rw [(ft.mono (mem_powerset.mp (h𝒟 hT))).product]
  rfl
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {V U: Finset ℂ} {D: Finset Segment} {S: Finset Comparison} {g: Motion} {x y p t: ℂ} {s: Segment} {c: Comparison} {C H R X K: ℝ} {F: StableField}
variable {w: ℂ} {a h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {𝒟: Finset (Finset (Place F.K))}
open Bonferroni
variable {Ω: Type} {R₀: Finset Ω} {w₁: Ω → ℝ} {f: Ω → Place F.K → ℝ}
-- BoxSieve
def moments (R : Finset Ω) (f : Ω → Place F.K → ℝ) (𝒟 : Finset (Finset (Place F.K)))
    (w : Ω → ℝ) := totalError w f (∑ x ∈ R, w x) chance 𝒟 R
lemma combine_moments (R : Finset Ω) (f : Ω → Place F.K → ℝ)
    (𝒟 : Finset (Finset (Place F.K))) (U : Finset α) (c : α → ℝ)
    (g : α → Ω → ℝ) (hc : ∀ i ∈ U, |c i| ≤ 1) :
    moments R f 𝒟 (fun x => ∑ i ∈ U, c i * g i x) ≤
      ∑ i ∈ U, moments R f 𝒟 (g i) := by
  unfold moments totalError
  rw [sum_comm (s := U)]
  refine sum_le_sum fun S _ => ?_
  have he :
      (∑ x ∈ R, (∑ i ∈ U, c i * g i x) * ∏ p ∈ S, f x p) -
        (∑ x ∈ R, ∑ i ∈ U, c i * g i x) * ∏ p ∈ S, chance p =
        ∑ i ∈ U, c i * ((∑ x ∈ R, g i x * ∏ p ∈ S, f x p) -
        (∑ x ∈ R, g i x) * ∏ p ∈ S, chance p) := by
    rw [sum_comm (s := R) (t := U)]
    simp only [sum_mul,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]
    rw [sum_comm (s := R)]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i hi => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc i hi)
set_option maxHeartbeats 1600000 in
lemma Flat.weigh (h : Flat R₀ f (S₀ ∪ T₀) K C w₁) (hd : Disjoint S₀ T₀)
    (hc : 0 ≤ C) (ha : |a| ≤ 1) (hw : 𝒟 ⊆ S₀.powerset) (hk : ∀ S ∈ 𝒟, price S + H ≤ K)
    (hb : volume S₀ ≤ X) :
    Flat R₀ f T₀ H (C * exp X)
      (fun x => w₁ x * poly 𝒟 (Bonferroni.scale a (f x))) := by
  intro U V hu hv huv 𝒜 hs ht y hy
  let g := fun (S : Finset (Place F.K)) (x : Ω) => w₁ x * ∏ p ∈ S ∪ U, f x p
  let c := fun (S : Finset (Place F.K)) => a ^ S.card
  have hsu (S) (hs : S ∈ 𝒟) := mem_powerset.mp (hw hs)
  have he : (fun x => w₁ x * poly 𝒟 (Bonferroni.scale a (f x)) * ∏ p ∈ U, f x p) =
      fun x => ∑ S ∈ 𝒟, c S * g S x := by
    funext x
    rw [poly,mul_sum,sum_mul]
    apply sum_congr rfl
    intro S hS
    have hd' : Disjoint S U := hd.mono (hsu S hS) hu
    unfold c g Bonferroni.scale
    rw [prod_union hd',prod_mul_distrib,prod_const]
    ring
  have hh (S) (hS : S ∈ 𝒟) :
      moments R₀ f 𝒜 (g S) ≤ prob S * ((C * prob U) * exp (volume V - y)) := by
    have hh := hsu S hS
    have hd' : Disjoint S U := hd.mono hh hu
    have hp (D) (hD : D ∈ 𝒜) : price (S ∪ U) + price D ≤ K := by
      rw [show price (S ∪ U) = price S + price U from sum_union hd']
      linarith [hk _ hS,ht _ hD]
    have ho := h (S ∪ U) V (union_subset_union hh hu) (hv.trans subset_union_right)
      (disjoint_union_left.mpr ⟨hd.mono hh hv,huv⟩) 𝒜 hs hp y hy
    rw [prob_union hd'] at ho
    apply ho.trans
    exact le_of_eq (by ring)
  change moments R₀ f 𝒜 _ ≤ _
  rw [he]
  refine (combine_moments R₀ f 𝒜 𝒟 c g (fun S _ => ?_)).trans
    ((sum_le_sum hh).trans ?_)
  · unfold c; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
  rw [← sum_mul]
  have hl : ∑ S ∈ 𝒟, prob S ≤ exp X :=
    (sum_le_sum_of_subset_of_nonneg hw (fun S _ _ => (prob_pos S).le)).trans
      ((prob_powerset _).trans (exp_le_exp.mpr hb))
  exact (mul_le_mul_of_nonneg_right hl (by have := prob_pos U; positivity)).trans
    (le_of_eq (by ring))
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {V: Finset ℂ} {S: Finset Comparison} {K: ℝ} {k: ℕ} {F: StableField}
variable {a e h T: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
open Bonferroni
variable {Ω: Type} {f: Ω → Place F.K → ℝ}
lemma avoid_ge {T : Finset α} {f : α → ℝ} (h : ∀ i ∈ T, f i ∈ Set.Icc 0 1) :
    0 ≤ avoid T f := prod_nonneg fun i hi => sub_nonneg.mpr (h i hi).2
lemma bonf_sign {T : Finset α} {f : α → ℝ} (h : ∀ i ∈ T, f i ∈ Set.Icc 0 1)
    (k : ℕ) : 0 ≤ (-1:ℝ)^k * (avoid T f - approx k T f) := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [approx,poly,chunks,avoid,filter_singleton]
  | @insert i T hi ih =>
    cases k with
    | zero =>
      have e : chunks 0 (insert i T) = ∅ := by ext; simp [chunks]
      rw [pow_zero,one_mul,approx,e,poly,sum_empty,sub_zero]
      exact avoid_ge h
    | succ k =>
      have hn : 0 ≤ f i := (h i (mem_insert_self _ _)).1
      have hh : ∀ j ∈ T, f j ∈ Set.Icc 0 1 := fun _ hj => h _ (mem_insert_of_mem hj)
      rw [approx_insert hi,show avoid (insert i T) f = (1-f i)*avoid T f from prod_insert hi]
      have hs := add_nonneg (ih hh (k+1)) (mul_nonneg hn (ih hh k))
      rw [pow_succ] at hs ⊢
      linarith
def order (j : ℕ) := 2*j+201
def upper (j : ℕ) (a : ℝ) (T : Finset α) (f : α → ℝ) :=
  approx (order j) T (Bonferroni.scale a f)
def tail (j : ℕ) (a : ℝ) (T : Finset α) (f : α → ℝ) :=
  level (order j) T (Bonferroni.scale a f)
def survive (a : ℝ) (T : Finset α) (f : α → ℝ) :=
  avoid T (Bonferroni.scale a f)
lemma upper_poly (j : ℕ) (a : ℝ) (T : Finset α) (f : α → ℝ) :
    upper j a T f = poly (chunks (order j) T) (Bonferroni.scale (-a) f) := by
  unfold upper approx Bonferroni.scale
  simp only [Pi.neg_def,neg_mul]
lemma upper_sandwich {T : Finset α} {f : α → ℝ} (h : ∀ i ∈ T, f i ∈ Set.Icc 0 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    0 ≤ survive a T f ∧ survive a T f ≤ upper j a T f ∧
      upper j a T f ≤ survive a T f + tail j a T f := by
  have h' := scale_range h ha ha'
  have he := bonf_sign h' (order j)
  rw [order,pow_add,pow_mul] at he
  norm_num at he
  refine ⟨avoid_ge h',?_,?_⟩
  · exact he
  · exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (bound h' (order j))).2
def model (a : ℝ) (S : Finset (Place L₀)) := exp (-(a*volume S))
lemma model_pos (a : ℝ) (S : Finset (Place L₀)) : 0 < model a S := exp_pos _
lemma model_one (ha : 0 ≤ a) (S : Finset (Place L₀)) : model a S ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (volume_nonneg _)))
lemma model_union (a : ℝ) (hs : Disjoint S₀ T₀) :
    model a (S₀ ∪ T₀) = model a S₀ * model a T₀ := by
  simp only [model,volume,sum_union hs,mul_add,neg_add,exp_add]
lemma survive_union {T V : Finset α} (a : ℝ) (h : Disjoint T V) (f : α → ℝ) :
    survive a (T ∪ V) f = survive a T f * survive a V f :=
  prod_union h
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {C N Y K: ℝ} {k: ℕ} {F: StableField}
variable {a h: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)}
open Bonferroni
structure Block (S₀ : Finset (Place F.K)) (Y : ℝ) : Prop where
  start : 1000 ≤ Y
  half : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y
  thin : volume S₀ ≤ 14
def slack (j : ℕ) (Y C N : ℝ) := exp (-(j:ℝ)-20)*N + exp (-3*Y/4)*C
lemma slack_small (hc : 0 ≤ C) (hn : 0 ≤ N) (hm : N ≤ C) (hy : 1000 ≤ Y) :
    slack j Y C N ≤ 2*C := by
  have h : exp (-(j:ℝ)-20) ≤ 1 := exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h' : exp (-3*Y/4) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold slack
  nlinarith
namespace Block
variable (bl: Block S₀ Y)
include bl
lemma price_le (ht : T₀ ⊆ S₀) (hk : T₀.card ≤ k) :
    price T₀ ≤ k*(2*Y) := by
  unfold price
  apply (sum_le_sum (fun p hp => (bl.half p (ht hp)).2)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by linarith [bl.start])
lemma squares : ∑ p ∈ S₀, chance p ^ 2 ≤ exp (14-Y) := by
  calc
    _ ≤ ∑ p ∈ S₀, chance p * exp (-Y) := sum_le_sum fun p hp => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (p_cost (bl.half _ hp).1) (chance_pos _).le
    _ ≤ _ := by
      rw [← sum_mul,sub_eq_add_neg,exp_add]
      exact mul_le_mul_of_nonneg_right (bl.thin.trans (by linarith [add_one_le_exp 14]))
        (exp_pos _).le
set_option maxHeartbeats 1600000 in
lemma pay (ha : a ≤ 1) (hn : 0 ≤ N) (hm : N ≤ C) (j : ℕ) :
    C*exp (volume S₀-Y) + N*(exp (exp 1 * volume S₀ - order j) + exp (14-Y))
      ≤ model a S₀ * slack j Y C N := by
  have h1 : a*volume S₀ ≤ 14 := (mul_le_of_le_one_left (volume_nonneg _) ha).trans bl.thin
  have hl : exp (exp 1 * volume S₀ - order j) ≤ model a S₀ * exp (-(j:ℝ)-20) := by
    rw [model,← exp_add,exp_le_exp,order]
    push_cast
    nlinarith [exp_one_lt_three,bl.thin,volume_nonneg S₀,Nat.cast_nonneg (α := ℝ) j]
  have hh : 2*exp (14-Y) ≤ model a S₀ * exp (-3*Y/4) := by
    apply (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
    rw [model,← exp_add,← exp_add,exp_le_exp]
    linarith [bl.start]
  have hr : exp (volume S₀ - Y) ≤ exp (14-Y) := exp_le_exp.mpr (by linarith [bl.thin])
  have hc := hn.trans hm
  unfold slack
  linarith [mul_le_mul_of_nonneg_left hl hn,mul_le_mul_of_nonneg_left hh hc,
    mul_le_mul_of_nonneg_left hr hc,mul_le_mul_of_nonneg_right hm (exp_pos (14-Y)).le]
lemma error (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    |upper j a S₀ chance - model a S₀| ≤
      exp (exp 1 * volume S₀ - order j) + exp (14-Y) := by
  have hf := scale_range (I := S₀) (fun p _ => chance_range p) ha ha'
  have hh := exp_product_error hf
  have he : (∑ i ∈ S₀, Bonferroni.scale a chance i) = a * volume S₀ := by
    rw [volume,mul_sum]; rfl
  rw [he] at hh
  apply (abs_sub_le (upper j a S₀ chance) (survive a S₀ chance) (model a S₀)).trans
  apply add_le_add
  · rw [abs_sub_comm]
    exact (bound hf (order j)).trans (by
      unfold Bonferroni.scale
      simpa only [mul_one,volume] using level_scaled (I := S₀) (k := order j) (fun p _ => (chance_pos p).le) ha ha')
  · apply hh.trans
    refine (sum_le_sum ?_).trans bl.squares
    intro p _
    exact pow_le_pow_left₀ (by have := chance_pos p; positivity)
      (mul_le_of_le_one_left (chance_pos p).le ha') _
end Block
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {D: Finset Segment} {x p: ℂ} {C H Y K: ℝ} {n: ℕ} {F: StableField}
variable {u v w: ℂ} {a e h: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
open Bonferroni
variable {Ω: Type} {R₀: Finset Ω} {w₁: Ω → ℝ} {f: Ω → Place F.K → ℝ}
lemma Regular.total (h : Regular R₀ f S₀ K C w₁) : 0 ≤ ∑ x ∈ R₀, w₁ x :=
  sum_nonneg h.nonneg
lemma Regular.cost_pos (h : Regular R₀ f S₀ K C w₁) : 0 ≤ C :=
  h.total.trans h.mass
def applyTop (j : ℕ) (a : ℝ) (S₀ : Finset (Place F.K)) (w : Ω → ℝ)
    (f : Ω → Place F.K → ℝ) (x : Ω) := w x * upper j a S₀ (f x)
def applyTail (j : ℕ) (a : ℝ) (S₀ : Finset (Place F.K)) (w : Ω → ℝ)
    (f : Ω → Place F.K → ℝ) (x : Ω) := w x * tail j a S₀ (f x)
set_option maxHeartbeats 1600000 in
lemma Block.one_step (bl : Block S₀ Y) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : Regular R₀ f (S₀ ∪ T₀) K C w₁) (hd : Disjoint S₀ T₀)
    (hh : 0 ≤ H) (hk : order j * (2*Y) + H ≤ K) :
    let u := applyTop j a S₀ w₁ f
    let v := applyTail j a S₀ w₁ f
    let q := model a S₀
    let n := ∑ x ∈ R₀, w₁ x
    |∑ x ∈ R₀, u x - n * q| ≤ q * slack j Y C n ∧
    ∑ x ∈ R₀, v x ≤ q * slack j Y C n ∧
    Regular R₀ f T₀ H (C*exp 14) u ∧ Regular R₀ f T₀ H (C*exp 14) v := by
  let n := ∑ x ∈ R₀, w₁ x
  let q := model a S₀
  let u := applyTop j a S₀ w₁ f
  let v := applyTail j a S₀ w₁ f
  have hc := h.cost_pos
  have hn : 0 ≤ n := h.total
  have hm : n ≤ C := h.mass
  have hb : ∀ D ∈ chunks (order j + 1) S₀, price D + H ≤ K := by
    intro D hD
    obtain ⟨h1,h2⟩ := mem_chunks.mp hD
    linarith [bl.price_le h1 (Nat.le_of_lt_succ h2)]
  have he : totalError w₁ f n chance (chunks (order j+1) S₀) R₀ ≤
      C*exp (volume S₀-Y) := by
    have he := h.flat ∅ S₀ (empty_subset _) subset_union_left (disjoint_empty_left _)
      (chunks (order j+1) S₀) (filter_subset _ _)
      (fun D hD => by rw [price,sum_empty,zero_add]; linarith [hb _ hD])
      Y (fun _ hp => (bl.half _ hp).1)
    simpa only [prob,prod_empty,mul_one] using he
  have hu : |∑ x ∈ R₀, u x - n*q| ≤ q * slack j Y C n := by
    apply (abs_sub_le _ (n * upper j a S₀ chance) _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg hn]
    exact (add_le_add (approx_error ha ha' he)
      (mul_le_mul_of_nonneg_left (bl.error ha ha' j) hn)).trans (bl.pay ha' hn hm j)
  have hv : ∑ x ∈ R₀, v x ≤ q * slack j Y C n := by
    apply (level_bound (fun p _ => (chance_pos p).le) ha ha' hn he).trans
    apply le_trans _ (bl.pay ha' hn hm j)
    unfold volume
    linarith [mul_nonneg hn (exp_pos (14-Y)).le]
  have hl : q * slack j Y C n ≤ 2*C := by
    have hs : 0 ≤ slack j Y C n := by unfold slack; positivity
    exact (mul_le_of_le_one_left hs (model_one ha S₀)).trans
      (slack_small hc hn hm bl.start)
  have hu' : ∑ x ∈ R₀, u x ≤ C*exp 14 := by
    have hz : n*q ≤ C := (mul_le_of_le_one_right hn (model_one ha S₀)).trans hm
    linarith [le_trans (le_abs_self _) hu,
      mul_le_mul_of_nonneg_left (add_one_le_exp 14) hc]
  have hv' : ∑ x ∈ R₀, v x ≤ C*exp 14 := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 14) hc]
  have hm' (x) (hx : x ∈ R₀) := upper_sandwich
    (fun i hi => h.data x hx i (mem_union_left T₀ (show i ∈ S₀ from hi))) ha ha' j
  have hdata : ∀ x ∈ R₀, ∀ p ∈ T₀, f x p ∈ Set.Icc 0 1 :=
    fun x hx p hp => h.data x hx p (mem_union_right _ hp)
  have ha0 : |a| ≤ 1 := by rwa [abs_of_nonneg ha]
  refine ⟨hu,hv,⟨?_,?_,hu',hdata⟩,⟨?_,?_,hv',hdata⟩⟩
  · unfold applyTop
    simp only [upper_poly]
    exact h.flat.weigh hd hc (by rwa [abs_neg]) (filter_subset _ _)
      (fun D hD => hb D (mem_chunks.mpr ⟨(mem_chunks.mp hD).1,
        (mem_chunks.mp hD).2.trans (Nat.lt_succ_self _)⟩)) bl.thin
  · intro x hx
    obtain ⟨e,e',_⟩ := hm' x hx
    exact mul_nonneg (h.nonneg _ hx) (e.trans e')
  · exact h.flat.weigh hd hc ha0 (fun _ hD => mem_powerset.mpr (mem_powersetCard.mp hD).1)
      (fun D hD => hb D (mem_chunks.mpr ⟨(mem_powersetCard.mp hD).1,
        by rw [(mem_powersetCard.mp hD).2]; exact Nat.lt_succ_self _⟩)) bl.thin
  · intro x hx
    obtain ⟨_,e,e'⟩ := hm' x hx
    exact mul_nonneg (h.nonneg _ hx) (by linarith)
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {z: ℂ} {C N Y: ℝ}
variable {u v: ℂ} {b h: ℝ} {j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α ι₀: Type}
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
variable {μ ω: ℝ}
variable {r₁: α → ℂ} {r₂: ι₀ → ℂ}
open Bonferroni
def margin (j : ℕ) := (1 - exp (-(j:ℝ))) / 20
lemma margin_nonneg (j : ℕ) : 0 ≤ margin j :=
  div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))) (by norm_num)
lemma margin_le (j : ℕ) : margin j ≤ 1/20 := by
  unfold margin
  linarith [exp_pos (-(j:ℝ))]
lemma margin_increase (j : ℕ) : margin j + 5*exp (-(j:ℝ)-20) ≤ margin (j+1) := by
  have he : exp 1 ≥ 2 := by linarith [add_one_le_exp 1]
  have h1 : exp (-1) ≤ 1/2 := by rw [exp_neg,inv_eq_one_div]; gcongr
  have h2 : exp (-20) ≤ 1/200 := by
    rw [exp_neg,inv_eq_one_div]
    gcongr
    apply le_trans (b := (2:ℝ)^20)
    · norm_num
    simpa only [← exp_nat_mul, Nat.cast_ofNat, mul_one] using
      pow_le_pow_left₀ (by norm_num) he 20
  unfold margin
  rw [Nat.cast_succ,neg_add,exp_add,sub_eq_add_neg (-(j:ℝ)) 20,exp_add (-(j:ℝ)) (-20)]
  linarith [mul_le_mul_of_nonneg_left h1 (exp_pos (-(j:ℝ))).le,
    mul_le_mul_of_nonneg_left h2 (exp_pos (-(j:ℝ))).le]
def allowance (j : ℕ) (Y C N : ℝ) := margin j*N + exp (-Y/2)*C
set_option maxHeartbeats 1600000 in
lemma slack_sum (hy : 1000 ≤ Y) (hc : 0 ≤ C) (hn : 0 ≤ N)
    (hq : exp (-14) ≤ μ) (j : ℕ) :
    margin j*(N*μ) + 5*(μ*slack j Y C N) + 2*(exp (-(2*Y)/2)*(C*exp 14))
      ≤ μ*allowance (j+1) Y C N := by
  have h1 : 5*exp (-3*Y/4) ≤ (1/2)*exp (-Y/2) := by
    have h : 10*exp (-3*Y/4) ≤ exp (-Y/2) := by
      refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 10] : 10 ≤ exp 10)
        (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]; linarith
    linarith
  have h2 : 4*exp (-(2*Y)/2)*exp 14 ≤ μ*exp (-Y/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hq (exp_pos _).le)
    apply le_trans (b := exp 4 * exp (-(2*Y)/2) * exp 14)
    · gcongr; linarith [add_one_le_exp 4]
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp]; linarith
  have hm := (exp_pos _).le.trans hq
  unfold slack allowance
  linarith [mul_le_mul_of_nonneg_right (margin_increase j) (mul_nonneg hn hm),
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hc hm),
    mul_le_mul_of_nonneg_right h2 hc]
set_option maxHeartbeats 1600000 in
lemma join_bounds {u v z r₁ r₂ : ℝ}
    (hy : 1000 ≤ Y) (hc : 0 ≤ C) (hn : 0 ≤ N) (hq : exp (-14) ≤ μ) (hw : 0 ≤ ω)
    (hu : |u-N*μ| ≤ μ*slack j Y C N) (hv : v ≤ μ*slack j Y C N)
    (hr : |r₁-u*ω| ≤ ω*allowance j (2*Y) (C*exp 14) u)
    (ht : |r₂-v*ω| ≤ ω*allowance j (2*Y) (C*exp 14) v)
    (hr' : z ≤ r₁) (ht' : r₁ ≤ z+r₂) :
    |z-N*(μ*ω)| ≤ (μ*ω)*allowance (j+1) Y C N := by
  have he := slack_sum hy hc hn hq j
  have hz := (abs_nonneg _).trans hu
  have hs := margin_nonneg j
  have hs' : margin j ≤ 1 := by linarith [margin_le j]
  have hb := mul_le_mul_of_nonneg_right hs' hz
  have he' : allowance j (2*Y) (C*exp 14) u + allowance j (2*Y) (C*exp 14) v +
      2*(μ*slack j Y C N) ≤ μ*allowance (j+1) Y C N := by
    unfold allowance at *
    linarith [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hu) hs,
      mul_le_mul_of_nonneg_left hv hs]
  have hep := mul_le_mul_of_nonneg_right he' hw
  obtain ⟨hr1,hr2⟩ := abs_le.mp hr
  have ht2 := (abs_le.mp ht).2
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right hu1 hw, mul_le_mul_of_nonneg_right hv hw]
  · linarith [mul_le_mul_of_nonneg_right hu2 hw, mul_nonneg hw hz,
      (abs_nonneg _).trans ht]
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {V U: Finset ℂ} {S: Finset Comparison} {x p z: ℂ} {C H R Y K: ℝ} {F: StableField}
variable {u v w: ℂ} {a h: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
open Bonferroni
variable {Ω: Type} {R₀: Finset Ω} {w₁: Ω → ℝ} {f: Ω → Place F.K → ℝ}
def budget (j : ℕ) (Y : ℝ) := (408*(2:ℝ)^j - (4*j+408))*Y
lemma budget_step (j : ℕ) (hy : 0 ≤ Y) :
    order j * (2*Y) + budget j (2*Y) ≤ budget (j+1) Y := by
  unfold order budget; rw [pow_succ]; push_cast
  linarith
lemma budget_nonneg (j : ℕ) (hy : 0 ≤ Y) : 0 ≤ budget j Y := by
  induction j generalizing Y with
  | zero => simp [budget]
  | succ j ih =>
    exact (add_nonneg (by positivity) (ih (by positivity))).trans (budget_step j hy)
def measure (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (a : ℝ) (w : Ω → ℝ) :=
  ∑ x ∈ R, w x * survive a S (f x)
set_option maxHeartbeats 1600000 in
lemma as_union (h : Regular R₀ f (S₀ ∪ T₀) K C w₁) (hd : Disjoint S₀ T₀)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    let u := measure R₀ f T₀ a (applyTop j a S₀ w₁ f)
    let v := measure R₀ f T₀ a (applyTail j a S₀ w₁ f)
    let z := measure R₀ f (S₀ ∪ T₀) a w₁
    z ≤ u ∧ u ≤ z + v := by
  have ht (x) (hx : x ∈ R₀) : 0 ≤ w₁ x * survive a T₀ (f x) :=
    mul_nonneg (h.nonneg x hx) (avoid_ge (scale_range
      (fun i hi => h.data x hx i (mem_union_right _ hi)) ha ha'))
  have hs (x) (hx : x ∈ R₀) := (upper_sandwich (fun i hi =>
    h.data x hx i (mem_union_left T₀ (show i ∈ S₀ from hi))) ha ha' j).2
  unfold measure
  simp only [applyTop,applyTail,survive_union a hd,← sum_add_distrib]
  constructor
  · apply sum_le_sum; intro x hx
    linarith [mul_le_mul_of_nonneg_left (hs x hx).1 (ht x hx)]
  · apply sum_le_sum; intro x hx
    linarith [mul_le_mul_of_nonneg_left (hs x hx).2 (ht x hx)]
lemma vol_band (hd : delta F.K ≤ H) (hy : 1 ≤ Y) (ht : PrimeMass.threshold F H ≤ Y)
    (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y) :
    volume S₀ ≤ 14 := by
  have h := PrimeMass.mertens hd hy ht (by linarith : Y ≤ 2*Y) hp
  rw [mul_div_cancel_right₀ _ (show Y ≠ 0 by linarith)] at h
  simp only [volume,chance,← one_div]
  linarith [log_two_lt_d9]
set_option maxHeartbeats 1600000 in
lemma Regular.blocks (j : ℕ) (hd : delta F.K ≤ H) (hy : 1000 ≤ Y)
    (ht : PrimeMass.threshold F H ≤ Y) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y)
    (h : Regular R₀ f S₀ K C w₁) (hk : budget j Y ≤ K) :
    |measure R₀ f S₀ a w₁ - (∑ x ∈ R₀, w₁ x)*model a S₀| ≤
      model a S₀ * allowance j Y C (∑ x ∈ R₀, w₁ x) := by
  induction j generalizing Y S₀ K C w₁ with
  | zero =>
    have hs : S₀ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h'
      have hh := hp _ h'
      simp only [pow_zero,one_mul] at hh
      exact (not_lt.mpr hh.2) hh.1
    have hc := h.cost_pos
    simp [hs,measure,survive,avoid,model,volume,allowance,margin]
    positivity
  | succ j ih =>
    let U := S₀.filter fun p => log (primeSize p) ≤ 2*Y
    let V := S₀.filter fun p => 2*Y < log (primeSize p)
    have he : S₀ = U ∪ V := by
      ext p
      simp only [U,V,mem_union,mem_filter]
      exact ⟨fun hx => (le_or_gt (log (primeSize p)) (2*Y)).imp (And.intro hx)
        (And.intro hx),fun h => h.elim And.left And.left⟩
    have ds : Disjoint U V :=
      disjoint_left.mpr (fun _ hu hv => (not_lt.mpr (mem_filter.mp hu).2) (mem_filter.mp hv).2)
    have hv (p) (h : p ∈ V) : 2*Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*(2*Y) := by
      obtain ⟨hs,hv⟩ := mem_filter.mp h
      exact ⟨hv,by simpa only [pow_succ,mul_assoc] using (hp _ hs).2⟩
    have hu (p) (h : p ∈ U) : Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y :=
      ⟨(hp p (mem_filter.mp h).1).1.le,(mem_filter.mp h).2⟩
    have bl : Block U Y := ⟨hy,hu,vol_band hd (by linarith) ht hu⟩
    rw [he] at h ⊢
    obtain ⟨hu',hv',hu'',hv''⟩ := bl.one_step ha ha' h ds
      (budget_nonneg j (by linarith)) ((budget_step j (by linarith)).trans hk)
    have hm : exp (-14) ≤ model a U := exp_le_exp.mpr
      (neg_le_neg ((mul_le_of_le_one_left (volume_nonneg _) ha').trans bl.thin))
    rw [model_union _ ds]
    obtain ⟨hz,hz'⟩ := as_union h ds ha ha' j
    exact join_bounds hy h.cost_pos h.total hm (model_pos _ _).le hu' hv'
      (ih (by linarith) (by linarith) hv hu'' le_rfl)
      (ih (by linarith) (by linarith) hv hv'' le_rfl) hz hz'
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {E: Finset Segment} {x p: ℂ} {C N Y K: ℝ} {F: StableField}
variable {a e h: ℝ} {j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α ι₀: Type}
open Descent Erdos89.FinitePlace
variable {I₀: NZ F.K} {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {Λ μ ε: ℝ}
variable {A₁: Finset α} {B₁: Finset ι₀} {r₁: α → ℂ} {r₂: ι₀ → ℂ}
open Bonferroni
variable {Ω: Type} {R₀: Finset Ω} {w₁: Ω → ℝ} {f: Ω → Place F.K → ℝ}
def limit (Λ : ℝ) := Λ / 1000000
structure Interval (S₀ : Finset (Place F.K)) (Λ Y : ℝ) : Prop where
  start : 1000 ≤ Y
  good : PrimeMass.threshold F (delta F.K) ≤ Y
  range : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ limit Λ
lemma Interval.depth (h : Interval S₀ Λ Y) (hl : 0 ≤ Λ) :
    ∃ j, budget j Y ≤ Λ/32 ∧
      ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y := by
  by_cases hr : limit Λ < Y
  · refine ⟨0,by simp [budget]; positivity,?_⟩
    intro p hp
    exact ((not_lt.mpr (h.range p hp).2) (hr.trans (h.range p hp).1)).elim
  have hy : 0 < Y := by linarith [h.start]
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    ((one_le_div hy).mpr (not_lt.mp hr)) (by norm_num : (1:ℝ)<2)
  have hb := (le_div_iff₀ hy).mp hj
  have hb' := (div_lt_iff₀ hy).mp hj'
  refine ⟨j+1,?_,fun p hp => ⟨(h.range _ hp).1,(h.range _ hp).2.trans hb'.le⟩⟩
  unfold limit at hb
  rw [budget,pow_succ]
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hy.le]
def Estimate (W N μ E : ℝ) := |W - N*μ| ≤ μ * (N/20 + E)
lemma Estimate.upper {W : ℝ} (he : Estimate W N μ ε) :
    W ≤ μ * (1.05*N+ε) := by unfold Estimate at he; linarith [(abs_le.mp he).2]
lemma Estimate.lower {W : ℝ} (he : Estimate W N μ ε) :
    μ * (0.95*N-ε) ≤ W := by unfold Estimate at he; linarith [(abs_le.mp he).1]
lemma Estimate.weaken {W : ℝ} (he : Estimate W N μ ε) (hm : 0 ≤ μ) (h : ε ≤ e) :
    Estimate W N μ e :=
  he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hm)
lemma Regular.sieve (h : Regular R₀ f S₀ (Λ/32) C w₁)
    (hd : Interval S₀ Λ Y) (hl : 0 ≤ Λ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Estimate (measure R₀ f S₀ a w₁) (∑ x ∈ R₀, w₁ x) (model a S₀) (exp (-Y/2)*C) := by
  obtain ⟨j,hk,hp⟩ := hd.depth hl
  apply (h.blocks j le_rfl hd.start hd.good ha ha' hp hk).trans
  apply mul_le_mul_of_nonneg_left _ (model_pos _ _).le
  unfold allowance
  linarith [mul_le_mul_of_nonneg_right (margin_le j) h.total]
lemma SumBound.sieve (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (hd : Interval S₀ Λ Y) (hf : Free I₀ S₀)
    (hi : logN I₀.val ≤ Λ/32) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Estimate (measure (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ a (collision I₀ r₁ r₂))
      (incidence I₀ A₁ r₁ B₁ r₂) (model a S₀) (exp (-Y/2)*((sizeI I₀)⁻¹ * C)) := by
  have hl : 0 ≤ Λ := by linarith [logN_nonneg (nz I₀)]
  exact (hb.regular hf (by positivity : 0 ≤ Λ/32) (by linarith)).sieve hd hl ha ha'
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {D: Finset Segment} {x y z: ℂ} {F: StableField}
variable {w: ℂ} {d e h: ℝ} {G: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α ι₀: Type}
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
variable {M₀ Λ: ℝ}
variable {χ ψ: Frequency F} {𝒳 𝒴: Finset (Frequency F)}
variable {A₁: Finset α} {B₁: Finset ι₀} {r₁: α → ℂ} {r₂: ι₀ → ℂ}
variable {E₁: Finset (α × ι₀)}
-- SplitTests
set_option maxHeartbeats 1600000 in
lemma Span.pullback (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (hχ : ∀ χ ∈ 𝒳, Short Λ χ) (d : α → ℂ) :
    ∑ χ ∈ 𝒳, ‖∑ x ∈ A₁, d x * wave χ (r₁ x)‖^2 ≤
      exp (Λ+4*M₀^2) * ∑ x ∈ A₁, ‖d x‖^2 := by
  let w := fun z : ℂ => if hz : ∃ x ∈ A₁, r₁ x = z then d hz.choose else 0
  have hw (x : α) (hx : x ∈ A₁) : w (r₁ x) = d x := by
    have e : ∃ y ∈ A₁, r₁ y = r₁ x := ⟨x,hx,rfl⟩
    rw [show w (r₁ x) = _ from dif_pos e,h e.choose_spec.1 hx e.choose_spec.2]
  have hi : A₁.image r₁ ⊆ cube F (radius F M₀ Λ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_cube.mpr (hs _ hx)
  have e := env.spectrum_bound hχ hi w
  simp_rw [sum_image h] at e
  have h1 (χ : Frequency F) :
      ∑ x ∈ A₁, w (r₁ x) * wave χ (r₁ x) = ∑ x ∈ A₁, d x * wave χ (r₁ x) :=
    sum_congr rfl fun x hx => by rw [hw x hx]
  have h2 : ∑ x ∈ A₁, ‖w (r₁ x)‖^2 = ∑ x ∈ A₁, ‖d x‖^2 :=
    sum_congr rfl fun x hx => by rw [hw x hx]
  simpa only [h1,h2] using e
def pairWave (E₁ : Finset (α × ι₀)) (r₁ : α → ℂ) (r₂ : ι₀ → ℂ)
    (ξ : Frequency F × Frequency F) :=
  ∑ x ∈ E₁, wave ξ.1 (r₁ x.1) * wave ξ.2 (r₂ x.2)
set_option maxHeartbeats 1600000 in
lemma Span.tensor (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (h' : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ))
    (he : E₁ ⊆ A₁ ×ˢ B₁) (hχ : ∀ χ ∈ 𝒳, Short Λ χ) (hψ : ∀ ψ ∈ 𝒴, Short Λ ψ) :
    ∑ ξ ∈ 𝒳 ×ˢ 𝒴, ‖pairWave E₁ r₁ r₂ ξ‖^2 ≤
      exp (Λ+4*M₀^2)^2 * (A₁.card*B₁.card:ℝ) := by
  let D := fun x => B₁.filter fun y => (x,y) ∈ E₁
  let G := exp (Λ+4*M₀^2)
  have hp : 0 ≤ G := (exp_pos _).le
  have e (χ ψ : Frequency F) : pairWave E₁ r₁ r₂ (χ,ψ) =
      ∑ x ∈ A₁, massAt (D x) r₂ ψ * wave χ (r₁ x) := by
    have hs' : E₁ = (A₁ ×ˢ B₁).filter (· ∈ E₁) := by
      ext x
      exact ⟨fun hx => mem_filter.mpr ⟨he hx,hx⟩,fun hx => (mem_filter.mp hx).2⟩
    unfold pairWave
    conv_lhs => rw [hs',sum_filter,sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [massAt,mul_comm,mul_sum]
    simp only [D,sum_filter]
  rw [sum_product,sum_comm]
  simp_rw [e]
  calc
    _ ≤ ∑ ψ ∈ 𝒴, G * ∑ x ∈ A₁, ‖massAt (D x) r₂ ψ‖ ^ 2 :=
      sum_le_sum fun ψ _ => env.pullback h hs hχ (fun x => massAt (D x) r₂ ψ)
    _ = G * ∑ x ∈ A₁, ∑ ψ ∈ 𝒴, ‖massAt (D x) r₂ ψ‖ ^ 2 := by rw [← mul_sum,sum_comm]
    _ ≤ G * ∑ _ ∈ A₁, G*B₁.card := by
      apply mul_le_mul_of_nonneg_left _ hp
      refine sum_le_sum fun x _ => ?_
      have hd : D x ⊆ B₁ := filter_subset _ _
      exact (env.classes (h'.mono hd) (fun y hy => ht _ (hd hy)) 𝒴 hψ).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hd)) hp)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold G; ring
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x p z: ℂ} {K: ℝ} {F: StableField}
variable {v w: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α ι₀: Type}
open Descent Erdos89.FinitePlace
variable {v₀ w₀: 𝓞 F.K}
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)} {M₀ Λ: ℝ}
variable {χ ψ: Frequency F} {𝒳: Finset (Frequency F)}
variable {A₁: Finset α} {B₁: Finset ι₀} {r₁: α → ℂ} {r₂: ι₀ → ℂ}
variable {E₁: Finset (α × ι₀)} {Z₁: Finset ℂ} {r₃: ℂ → ℂ}
def restrict (v : 𝓞 F.K) (χ : Frequency F) :=
  χ.compAddMonoidHom (AddMonoidHom.mulLeft v)
lemma Short.restrict (h : Short Λ χ) (v : 𝓞 F.K) :
    Short Λ (Wide.restrict v χ) := by
  obtain ⟨I,hI,h⟩ := h
  exact ⟨I,hI,mem_spectrum.mpr (fun x hx => mem_spectrum.mp h _ (I.val.mul_mem_left v hx))⟩
def parts (v w : 𝓞 F.K) (χ : Frequency F) := (restrict v χ, restrict w χ)
lemma parts_inj (he : v₀+w₀ = 1) : Function.Injective (parts v₀ w₀) := by
  have eq (χ : Frequency F) (x : 𝓞 F.K) : (parts v₀ w₀ χ).1 x * (parts v₀ w₀ χ).2 x = χ x := by
    change χ (v₀*x) * χ (w₀*x) = χ x
    rw [← AddChar.map_add_eq_mul,← add_mul,he,one_mul]
  intro χ ψ h
  exact AddChar.ext _ _ fun x => by rw [← eq χ,← eq ψ,h]
def crt (v w : 𝓞 F.K) (r₁ : α → ℂ) (r₂ : ι₀ → ℂ) (x : α × ι₀) :=
  F.evalC (v*reprZ F (r₁ x.1)+w*reprZ F (r₂ x.2))
lemma crt_mass (χ : Frequency F) :
    massAt E₁ (crt v₀ w₀ r₁ r₂) χ = pairWave E₁ r₁ r₂ (parts v₀ w₀ χ) := by
  refine sum_congr rfl fun x _ => ?_
  rw [crt,at_eval,AddChar.map_add_eq_mul]
  rfl
set_option maxHeartbeats 1600000 in
lemma Span.pair_classes (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (h' : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ))
    (he : E₁ ⊆ A₁ ×ˢ B₁) (hw : v₀+w₀ = 1) :
    Classes F Λ (exp (Λ+4*M₀^2)^2 * (A₁.card*B₁.card:ℝ)) E₁ (crt v₀ w₀ r₁ r₂) := by
  intro 𝒳 hχ
  have ho (z : 𝓞 F.K) : ∀ ψ ∈ 𝒳.image (restrict z), Short Λ ψ := by
    intro ψ hψ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hψ
    exact (hχ _ hx).restrict _
  have hu : 𝒳.image (parts v₀ w₀) ⊆ 𝒳.image (restrict v₀) ×ˢ 𝒳.image (restrict w₀) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  refine le_trans ?_ (env.tensor h hs h' ht he (ho v₀) (ho w₀))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _))
  rw [sum_image (parts_inj hw).injOn]
  simp only [crt_mass]
  exact le_rfl
lemma Span.two_ends (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (h' : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ))
    (h₃ : Set.InjOn r₃ ↑Z₁) (ht₃ : ∀ x ∈ Z₁, Whole F (r₃ x) (radius F M₀ Λ))
    (he : E₁ ⊆ A₁ ×ˢ B₁) (hw : v₀+w₀ = 1)
    (ha : (A₁.card:ℝ) ≤ exp Λ) (hb : (B₁.card:ℝ) ≤ exp Λ) (hc : (Z₁.card:ℝ) ≤ exp Λ) :
    SumBound F Λ (exp (3*Λ+6*M₀^2)) E₁ (crt v₀ w₀ r₁ r₂) Z₁ r₃ := by
  intro 𝒳 hχ
  apply ((env.pair_classes h hs h' ht he hw).pair (env.classes h₃ ht₃) 𝒳 hχ).trans
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  calc
    _ ≤ exp (Λ+4*M₀^2)^2 * (exp Λ * exp Λ) * (exp (Λ+4*M₀^2) * exp Λ) := by gcongr
    _ = _ := by simp only [← exp_nat_mul,← exp_add]; congr 1; push_cast; ring
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {x y p t z: ℂ} {c: Comparison} {C Y K: ℝ} {r: ℕ} {F: StableField}
variable {v w: ℂ} {a e h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α ι₀: Type}
open Descent Erdos89.FinitePlace
variable {v₀ w₀: 𝓞 F.K} {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {M₀ Λ: ℝ}
variable {A₁: Finset α} {B₁: Finset ι₀} {r₁: α → ℂ} {r₂: ι₀ → ℂ}
variable {E₁: Finset (α × ι₀)} {Z₁: Finset ℂ} {r₃: ℂ → ℂ}
lemma collision_one (x : α × ι₀) :
    collision (1 : NZ F.K) r₁ r₂ x = 1 := by
  unfold collision
  change (if _ ∈ (1 : Ideal (𝓞 F.K)) then _ else _) = _
  rw [Ideal.one_eq_top,if_pos Submodule.mem_top]
lemma free_unit (S₀ : Finset (Place F.K)) : Free 1 S₀ := by
  intro p _
  apply Ideal.isCoprime_iff_sup_eq.mpr
  change 1 ⊔ p.asIdeal = ⊤
  rw [Ideal.one_eq_top,top_sup_eq]
lemma SumBound.plain (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (hl : 0 ≤ Λ) (hd : Interval S₀ Λ Y) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Estimate (∑ x ∈ A₁ ×ˢ B₁, survive a S₀ (sample F r₁ r₂ x))
      (A₁.card*B₁.card) (model a S₀) (exp (-Y/2)*C) := by
  have hi : logN (1 : NZ F.K).val ≤ Λ/32 := by
    change logN (1 : Ideal (𝓞 F.K)) ≤ _
    rw [logN,map_one,Nat.cast_one,log_one]
    positivity
  simpa only [measure,incidence,collision_one,one_mul,sum_const,nsmul_eq_mul,mul_one,
    sizeI_one,inv_one,card_product,Nat.cast_mul] using hb.sieve hd (free_unit S₀) hi ha ha'
def gate (F : StableField) (S₀ : Finset (Place F.K)) (r : α → ℂ) (t : ι₀ → ℂ)
    (x : α) (z : ι₀) :=
  survive 1 S₀ (sample F r t (x,z))
set_option maxHeartbeats 1600000 in
lemma gate_split (he : v₀+w₀ = 1) (hv : v₀ ∈ factors T₀) (hw : w₀ ∈ factors S₀)
    (hd : Disjoint S₀ T₀) (t : α × ι₀) (z : ℂ) :
    survive 1 (S₀ ∪ T₀) (sample F (crt v₀ w₀ r₁ r₂) r₃ (t,z)) =
      gate F S₀ r₁ r₃ t.1 z * gate F T₀ r₂ r₃ t.2 z := by
  let x := reprZ F (r₁ t.1)
  let y := reprZ F (r₂ t.2)
  let c := reprZ F (crt v₀ w₀ r₁ r₂ t)
  have e : c = v₀*x + w₀*y := rep_eval F _
  have hs : ∀ p ∈ S₀, c-x ∈ p.asIdeal := by
    intro p hp
    rw [e,show v₀*x + w₀*y - x = (y-x)*w₀ by linear_combination x*he]
    exact p.asIdeal.mul_mem_left _ (factors_mem.mp hw p hp)
  have ht : ∀ p ∈ T₀, c-y ∈ p.asIdeal := by
    intro p hp
    rw [e,show v₀*x + w₀*y - y = (x-y)*v₀ by linear_combination y*he]
    exact p.asIdeal.mul_mem_left _ (factors_mem.mp hv p hp)
  have hh (p : Place F.K) (v) (h : c-v ∈ p.asIdeal) :
      c - reprZ F (r₃ z) ∈ p.asIdeal ↔ v - reprZ F (r₃ z) ∈ p.asIdeal := by
    rw [← Ideal.Quotient.eq,← Ideal.Quotient.eq,Ideal.Quotient.eq.mpr h]
  rw [survive_union _ hd]
  unfold gate survive Bonferroni.avoid Bonferroni.scale sample
  congr 1
  · apply prod_congr rfl
    intro p hp
    rw [hh p x (hs p hp)]
  · apply prod_congr rfl
    intro p hp
    rw [hh p y (ht p hp)]
set_option maxHeartbeats 1600000 in
lemma Span.split_test (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (h' : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ))
    (h₃ : Set.InjOn r₃ ↑Z₁) (ht₃ : ∀ x ∈ Z₁, Whole F (r₃ x) (radius F M₀ Λ))
    (he : E₁ ⊆ A₁ ×ˢ B₁) (hd : Disjoint S₀ T₀) (hi : Interval (S₀ ∪ T₀) Λ Y)
    (ha : (A₁.card:ℝ) ≤ exp Λ) (hb : (B₁.card:ℝ) ≤ exp Λ) (hc : (Z₁.card:ℝ) ≤ exp Λ) :
    Estimate (∑ t ∈ E₁ ×ˢ Z₁,
        gate F S₀ r₁ r₃ t.1.1 t.2 * gate F T₀ r₂ r₃ t.1.2 t.2)
      (E₁.card * Z₁.card) (model 1 (S₀ ∪ T₀)) (exp (-Y/2)*exp (3*Λ+6*M₀^2)) := by
  have hcop := Ideal.isCoprime_iff_sup_eq.mp (disjoint_factors hd.symm)
  have hm : (1 : 𝓞 F.K) ∈ factors T₀ ⊔ factors S₀ := by rw [hcop]; exact Submodule.mem_top
  obtain ⟨v,hv,w,hw,heq⟩ := Submodule.mem_sup.mp hm
  have hh := (env.two_ends h hs h' ht h₃ ht₃ he heq ha hb hc).plain
    (by linarith [env.large]) hi zero_le_one le_rfl
  simpa only [gate_split heq hv hw hd] using hh
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {x p: ℂ} {H Y K: ℝ} {k n: ℕ} {F: StableField}
variable {h T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K} {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {Λ: ℝ}
-- SheetSieve
structure Room (P : Finset ℂ) (F : StableField) (H : ℝ) where
  min : 100 ≤ H
  dim : (F.degree:ℝ) ≤ H
  disc : delta F.K ≤ H
  den : ℂ → ℕ
  pos : ∀ x ∈ P, 0 < den x
  den_le : ∀ x ∈ P, (den x:ℝ) ≤ exp H
  ok : ∀ x ∈ P, IsIntegral ℤ ((den x:ℂ)*x)
  cap : ∀ x ∈ P, Capped F x (radius F H (L P.card))
def Ample (P : Finset ℂ) (H : ℝ) := 10000000 * H^4 ≤ L P.card
def High (H Y : ℝ) := 100 * H^4 ≤ Y
def Range (S₀ : Finset (Place F.K)) (Λ Y : ℝ) :=
  ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ limit Λ
lemma Range.mono (h : Range S₀ Λ Y) (hs : T₀ ⊆ S₀) : Range T₀ Λ Y :=
  fun _ hp => h _ (hs hp)
lemma High.large (h : High H Y) (hh : 100 ≤ H) : 1000000*H^2 ≤ Y := by
  unfold High at h
  nlinarith [mul_le_mul_of_nonneg_right (show 10000 ≤ H^2 by nlinarith) (sq_nonneg H)]
lemma High.lower (h : High H Y) (hh : 100 ≤ H) : 1000 ≤ Y := by
  nlinarith [h.large hh]
lemma High.mono (h : High H Y) (hy : Y ≤ T) : High H T := le_trans h hy
lemma prime_norm_log (p : Place F.K) :
    log (primeSize p) ≤ (F.degree:ℝ)*log (prime p) := by
  have hp : 0 < (prime p:ℝ) := Nat.cast_pos.mpr (natPrime p).pos
  rw [← log_pow]
  exact log_le_log (primeSize_pos _) (by unfold primeSize StableField.degree; exact_mod_cast Levels.norm_le_prime_pow p)
lemma exp_length (hn : 0 < n) : exp (L n) = 2*n :=
  exp_log (by positivity)
namespace Room
variable (rm: Room P F H)
include rm
lemma field (hx : x ∈ P) : x ∈ F.K := (rm.cap x hx).mem
lemma lower : 0 < H := by linarith [rm.min]
lemma span (h : Ample P H) : Span F (4*H) (L P.card) := by
  refine ⟨by linarith [rm.min],by linarith [rm.disc,rm.min],by linarith [rm.dim,rm.min],?_⟩
  unfold Ample at h
  linarith [show 0 ≤ H^4 from by positivity]
lemma populated (h : Ample P H) : 0 < P.card := by
  by_contra! hn
  have hl := (rm.span h).large
  have hz : P.card = 0 := by omega
  norm_num [L,hz] at hl
lemma threshold (hy : High H Y) : PrimeMass.threshold F (delta F.K) ≤ Y := by
  apply le_trans _ hy
  unfold PrimeMass.threshold PrimeMass.allowance PrimeMass.height
  have hm := rm.min
  have hh : 0 ≤ H := rm.lower.le
  calc
    _ ≤ H * (H + 2 + H*(3*H+10)) := by
      refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) F.degree)).trans
        (mul_le_mul_of_nonneg_right rm.dim (by positivity : 0 ≤ H + 2 + H*(3*H+10)))
      · apply add_le_add (by linarith [rm.dim])
        exact (mul_le_mul_of_nonneg_left (by linarith [rm.disc] : 3*delta F.K+10 ≤ 3*H+10)
          (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right rm.dim (by positivity))
    _ ≤ _ := by
      have hl : H^3 ≤ H^4 := pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide)
      have hk : H^2 ≤ H^3 := pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide)
      nlinarith
lemma interval (hy : High H Y) (hr : Range S₀ Λ Y) : Interval S₀ Λ Y :=
  ⟨hy.lower rm.min,rm.threshold hy,hr⟩
lemma high_unit (hy : High H Y) (hp : Y < log (primeSize p₀)) :
    exp (3*H) < (prime p₀:ℝ) := by
  apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr (natPrime p₀).pos)).mp
  by_contra! h
  have hb := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) F.degree)
  nlinarith [hy.large rm.min,rm.min,rm.dim,prime_norm_log p₀]
end Room
def dil (n : ℕ) (x : ℂ) := (n:ℂ)*x
lemma dil_inj (hn : 0 < n) : Function.Injective (dil n) :=
  fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
lemma Room.cleared (rm : Room P F H) (hx : x ∈ P) (hd : rm.den x ∣ n)
    (hn : (n:ℝ) ≤ exp (3*H)) : Whole F (dil n x) (radius F (4*H) (L P.card)) := by
  refine ⟨?_,((rm.cap _ hx).scale n).mono ?_⟩
  · obtain ⟨k,rfl⟩ := hd
    rw [dil,Nat.cast_mul,mul_comm (rm.den x:ℂ),mul_assoc]
    exact (isIntegral_natCast k).mul (rm.ok _ hx)
  · apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
    simp only [radius]
    rw [← exp_add,exp_le_exp]; linarith
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {D: Finset Segment} {S: Finset Comparison} {x y p: ℂ} {s: Segment} {K: ℝ} {m: ℕ} {F: StableField}
variable {a e h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K}
namespace Wide
open Growth Initial
lemma step_nat (p : Place F.K) (hm : 0 < m) :
    Descent.step F (m:ℂ) p = ↑(ord p (principal (m:𝓞 F.K))) := by
  simpa only [map_natCast] using step_eval (F := F) (Nat.cast_ne_zero.mpr hm.ne' :
    (m : 𝓞 F.K) ≠ 0) p
lemma nat_unit (hm : 0 < m) (hu : m < prime p₀) : Descent.step F (m:ℂ) p₀ = 0 := by
  rw [step_nat _ hm]
  have h : ¬1 ≤ ord p₀ (principal (m:𝓞 F.K)) :=
    mt (natural_order p₀ hm.ne').mp (fun h => (not_le.mpr hu) (Nat.le_of_dvd hm h))
  omega
lemma scale_step (hx : x ∈ F.K) (hn : x ≠ 0) (hm : 0 < m) (hu : m < prime p₀) :
    Descent.step F (dil m x) p₀ = Descent.step F x p₀ := by
  rw [dil,step_mul (show (m:ℂ) ∈ F.K by simp) hx (Nat.cast_ne_zero.mpr hm.ne') hn,
    nat_unit hm hu,zero_add]
def Hit (F : StableField) (s : Segment) (p : Place F.K) : Prop :=
  vec s = 0 ∨ 1 ≤ Descent.step F (vec s) p
def mark (F : StableField) (s : Segment) (p : Place F.K) : ℝ :=
  if Hit F s p then 1 else 0
def value (F : StableField) (a : ℝ) (S : Finset (Place F.K)) (s : Segment) :=
  survive a S (mark F s)
def Pass (F : StableField) (S : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ S, ¬Hit F s p
def kept (F : StableField) (S : Finset (Place F.K)) (D : Finset Segment) :=
  D.filter (Pass F S)
def pass (F : StableField) (S : Finset (Place F.K)) (P : Finset ℂ) :=
  kept F S (P ×ˢ P)
lemma value_pass (F : StableField) (S : Finset (Place F.K)) (s : Segment) :
    value F 1 S s = if Pass F S s then 1 else 0 := by
  have e (p : Place F.K) : (1 - 1 * mark F s p) = if ¬Hit F s p then 1 else 0 := by
    unfold mark; split <;> simp_all
  unfold value survive Bonferroni.avoid Bonferroni.scale
  simp_rw [e]
  rw [prod_boole]; exact if_congr Iff.rfl rfl rfl
lemma label_mark (hx : x ∈ integral F) (hy : y ∈ integral F) (p : Place F.K) :
    reprZ F x - reprZ F y ∈ p.asIdeal ↔ Hit F (x,y) p := by
  have e : (packet {p} 1).val = p.asIdeal := by simp [packet_val]
  rw [← e,← Ideal.Quotient.eq,eq_comm]
  change Signal.label F 1 {p} y = Signal.label F 1 {p} x ↔ y-x = 0 ∨ 1 ≤ Descent.step F (y-x) p
  by_cases he : y = x
  · simp [he]
  rw [single_one hy hx he,mem_supp ((integral F).sub_mem hy hx) (sub_ne_zero.mpr he),
    or_iff_right (sub_ne_zero.mpr he)]
lemma sample_scale (hx : x ∈ F.K) (hy : y ∈ F.K)
    (hx' : dil m x ∈ integral F) (hy' : dil m y ∈ integral F)
    (hm : 0 < m) (hu : m < prime p₀) :
    sample F (dil m) (dil m) (x,y) p₀ = mark F (x,y) p₀ := by
  have e : Hit F (dil m x,dil m y) p₀ ↔ Hit F (x,y) p₀ := by
    unfold Hit vec
    simp only [dil,← mul_sub]
    by_cases he : y-x = 0
    · simp [he]
    have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [or_iff_right (mul_ne_zero h he),or_iff_right he]
    rw [show (m:ℂ)*(y-x) = dil m (y-x) from rfl,scale_step (F.K.sub_mem hy hx) he hm hu]
  unfold sample mark
  simp only [label_mark hx' hy',e]
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P V U: Finset ℂ} {g: Motion} {x y p: ℂ} {s: Segment} {H Y K: ℝ} {m n: ℕ} {F: StableField} {ι: Type} [Fintype ι] [DecidableEq ι]
variable {a e h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {I₀: NZ F.K} {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)} {Λ μ ε: ℝ}
variable {rm: Room P F H}
lemma Estimate.collect {ι α : Type} [DecidableEq ι] {I : Finset ι} {U : Finset α}
    {g : α → ι} {f e : α → ℝ} (hg : ∀ x ∈ U, g x ∈ I)
    (h : ∀ i ∈ I, Estimate (∑ x ∈ U with g x = i, f x) (∑ x ∈ U with g x = i, e x) μ ε) :
    Estimate (∑ x ∈ U, f x) (∑ x ∈ U, e x) μ (I.card*ε) := by
  unfold Estimate at *
  rw [← sum_fiberwise_of_maps_to hg f,← sum_fiberwise_of_maps_to hg e,sum_mul,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
def names (H : ℝ) := Icc 1 ⌊exp H⌋₊
lemma names_le (H : ℝ) : ((names H).card:ℝ) ≤ exp H := by
  simp only [names,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (exp_pos _).le
lemma names_prop (h : m ∈ names H) : 0 < m ∧ (m:ℝ) ≤ exp H :=
  ⟨(mem_Icc.mp h).1, (Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le (exp_pos _).le)⟩
namespace Room
variable (rm: Room P F H)
def sheet (U : Finset ℂ) (m : ℕ) := U.filter (rm.den · = m)
def tag (s : Segment) := (rm.den s.1,rm.den s.2)
def common (s : Segment) := rm.den s.1 * rm.den s.2
def clearedVec (s : Segment) := dil (rm.common s) (vec s)
def integer (s : Segment) := reprZ F (rm.clearedVec s)
def test (I₀ : NZ F.K) (s : Segment) : ℝ := if rm.integer s ∈ I₀.val then 1 else 0
lemma test_nonneg (I₀ : NZ F.K) (s : Segment) : 0 ≤ rm.test I₀ s := by
  unfold test; split <;> simp
lemma name (hx : x ∈ P) : rm.den x ∈ names H :=
  mem_Icc.mpr ⟨rm.pos x hx,Nat.le_floor (rm.den_le x hx)⟩
lemma pair_name (hx : s ∈ P ×ˢ P) : rm.tag s ∈ names H ×ˢ names H :=
  mem_product.mpr ⟨rm.name (mem_product.mp hx).1,rm.name (mem_product.mp hx).2⟩
lemma range_sheet (U : Finset ℂ) (m : ℕ) : rm.sheet U m ⊆ U := filter_subset _ _
lemma tag_split (U V : Finset ℂ) (i : ℕ × ℕ) :
    ((U ×ˢ V).filter fun s => rm.tag s = i) = rm.sheet U i.1 ×ˢ rm.sheet V i.2 := by
  ext s
  simp only [sheet,tag,mem_filter,mem_product,Prod.ext_iff]
  tauto
lemma sheet_whole (hu : U ⊆ P) (hx : x ∈ rm.sheet U m) (hd : m ∣ n)
    (hn : (n:ℝ) ≤ exp (3*H)) :
    Whole F (dil n x) (radius F (4*H) (L P.card)) :=
  rm.cleared (hu (mem_filter.mp hx).1) (by rwa [(mem_filter.mp hx).2]) hn
lemma common_pos (hs : s ∈ P ×ˢ P) : 0 < rm.common s :=
  Nat.mul_pos (rm.pos _ (mem_product.mp hs).1) (rm.pos _ (mem_product.mp hs).2)
lemma common_le (hs : s ∈ P ×ˢ P) : (rm.common s:ℝ) ≤ exp (2*H) := by
  rw [common,Nat.cast_mul,two_mul,exp_add]
  exact mul_le_mul (rm.den_le _ (mem_product.mp hs).1) (rm.den_le _ (mem_product.mp hs).2)
    (Nat.cast_nonneg _) (exp_pos _).le
lemma sample_clear (hy : High H Y) (hr : Range S₀ Λ Y) (hx : x ∈ P) (hy' : y ∈ P)
    (h₁ : rm.den x ∣ n) (h₂ : rm.den y ∣ n) (hn : 0 < n) (hl : (n:ℝ) ≤ exp (3*H))
    (a : ℝ) :
    survive a S₀ (sample F (dil n) (dil n) (x,y)) = value F a S₀ (x,y) := by
  apply prod_congr rfl
  intro p hp
  have hs : n < prime p := by exact_mod_cast hl.trans_lt (rm.high_unit hy (hr p hp).1)
  rw [Bonferroni.scale,Bonferroni.scale,sample_scale (rm.field hx) (rm.field hy')
    (whole_in (rm.cleared hx h₁ hl)) (whole_in (rm.cleared hy' h₂ hl)) hn hs]
lemma test_eq (hs : s ∈ P ×ˢ P) (hn : rm.common s = n) (I₀ : NZ F.K) :
    rm.test I₀ s = collision I₀ (dil n) (dil n) s := by
  subst n
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have ht : (rm.common s:ℝ) ≤ exp (3*H) :=
    (rm.common_le hs).trans (exp_le_exp.mpr (by linarith [rm.lower]))
  have xh := whole_in (rm.cleared hx (dvd_mul_right _ _) ht)
  have yh := whole_in (rm.cleared hy (dvd_mul_left _ _) ht)
  change dil (rm.common s) s.1 ∈ integral F at xh
  change dil (rm.common s) s.2 ∈ integral F at yh
  have e : rm.integer s = -(reprZ F (dil (rm.common s) s.1) -
      reprZ F (dil (rm.common s) s.2)) := by
    apply F.evalC_injective
    rw [integer,clearedVec,vec,dil,mul_sub]
    rw [map_neg,map_sub,eval_rep xh,eval_rep yh,neg_sub]
    exact eval_rep ((integral F).sub_mem yh xh)
  unfold test collision
  rw [e,Submodule.neg_mem_iff]
end Room
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P V U: Finset ℂ} {D: Finset Segment} {s: Segment} {H Y K: ℝ} {n: ℕ} {F: StableField}
variable {a b h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {I₀: NZ F.K} {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Room
variable (rm: Room P F H)
set_option maxHeartbeats 1600000 in
lemma fixed (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : Free I₀ S₀) (hi : logN I₀.val ≤ L P.card/32)
    (hu : U ⊆ P) (hv : V ⊆ P) {i : ℕ × ℕ} (hn : i ∈ names H ×ˢ names H) :
    let D := (U ×ˢ V).filter fun s => rm.tag s = i
    Estimate (∑ s ∈ D, rm.test I₀ s * value F a S₀ s)
      (∑ s ∈ D, rm.test I₀ s) (model a S₀)
      (exp (-Y/2)*((sizeI I₀)⁻¹ * (exp (L P.card+4*(4*H)^2) *
        (√(U.card:ℝ) * √(V.card:ℝ))))) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hn
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hu hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hv hx ha₂ hl)
  have hs := hb.sieve (rm.interval hy hr) hf hi ha ha'
  let D := rm.sheet U i.1 ×ˢ rm.sheet V i.2
  have he (s : Segment) (hs : s ∈ D) :
      rm.test I₀ s = collision I₀ (dil n) (dil n) s ∧
      value F a S₀ s = survive a S₀ (sample F (dil n) (dil n) s) := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hs
    obtain ⟨hx,hx'⟩ := mem_filter.mp h₁
    obtain ⟨ht,ht'⟩ := mem_filter.mp h₂
    exact ⟨rm.test_eq (mem_product.mpr ⟨hu hx,hv ht⟩) (by rw [common,hx',ht']) _,
      (rm.sample_clear hy hr (hu hx) (hv ht) (by rwa [hx']) (by rwa [ht']) hp hl a).symm⟩
  have he₁ : (∑ s ∈ D, rm.test I₀ s * value F a S₀ s) =
      measure D (sample F (dil n) (dil n)) S₀ a (collision I₀ (dil n) (dil n)) :=
    sum_congr rfl fun s hs => congrArg₂ (· * ·) (he s hs).1 (he s hs).2
  have he₂ : (∑ s ∈ D, rm.test I₀ s) =
      ∑ s ∈ D, collision I₀ (dil n) (dil n) s :=
    sum_congr rfl fun s hs => (he s hs).1
  rw [tag_split]
  dsimp only
  rw [he₁,he₂]
  apply hs.weaken (model_pos _ _).le
  have := sizeI_pos I₀
  gcongr
  · exact rm.range_sheet _ _
  · exact rm.range_sheet _ _
include rm in
lemma pair_error (hh : Ample P H) (hy : High H Y) :
    (((names H ×ˢ names H).card:ℝ)*exp (-Y/2))*exp (L P.card+4*(4*H)^2)
      ≤ exp (-Y/3)*P.card := by
  have hn := (rm.span hh).large
  rw [card_product,Nat.cast_mul,exp_add,exp_length (rm.populated hh)]
  have hl : ((names H).card:ℝ)*(names H).card*exp (-Y/2)*exp (4*(4*H)^2)*2 ≤
      exp (-Y/3) := by
    apply le_trans (b := exp H * exp H * exp (-Y/2)*exp (4*(4*H)^2)*exp 1)
    · gcongr <;> first | exact names_le _ | linarith [add_one_le_exp 1]
    simp only [← exp_add,exp_le_exp]
    nlinarith [hy.large rm.min,rm.min]
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) P.card)]
lemma extra_sieve (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : Free I₀ S₀) (hi : logN I₀.val ≤ L P.card/32)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate (∑ s ∈ U ×ˢ V, rm.test I₀ s * value F a S₀ s)
      (∑ s ∈ U ×ˢ V, rm.test I₀ s) (model a S₀)
      (exp (-Y/3)*P.card*((sizeI I₀)⁻¹ * (√(U.card:ℝ) * √(V.card:ℝ)))) := by
  apply (Estimate.collect (fun _ hs => rm.pair_name (product_subset_product hu hv hs))
    (fun _ h => rm.fixed hh hy hr ha ha' hf hi hu hv h)).weaken (model_pos _ _).le
  have := sizeI_pos I₀
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (rm.pair_error hh hy) (by positivity))
lemma one (s : Segment) : rm.test 1 s = 1 := by
  unfold test
  change (if _ ∈ (1 : Ideal (𝓞 F.K)) then _ else _) = _
  rw [Ideal.one_eq_top,if_pos Submodule.mem_top]
include rm in
lemma sieve (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate (∑ s ∈ U ×ˢ V, value F a S₀ s) (U.card*V.card) (model a S₀)
      (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))) := by
  have hi : logN (1 : NZ F.K).val ≤ L P.card/32 := by
    change logN (1 : Ideal (𝓞 F.K)) ≤ _
    rw [logN,map_one,Nat.cast_one,log_one]
    linarith [(rm.span hh).large]
  simpa only [rm.one,one_mul,sum_const,nsmul_eq_mul,mul_one,sizeI_one,inv_one,
    card_product,Nat.cast_mul] using rm.extra_sieve hh hy hr ha ha' (free_unit _) hi hu hv
end Room
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U: Finset ℂ} {D E: Finset Segment} {x t z: ℂ} {s: Segment} {H Y K: ℝ} {m n: ℕ} {F: StableField}
variable {b e h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
-- HighSieve
def legs (F : StableField) (S₀ T₀ : Finset (Place F.K)) (t : Segment × ℂ) :=
  value F 1 S₀ (t.1.1,t.2) * value F 1 T₀ (t.1.2,t.2)
namespace Room
variable (rm: Room P F H)
def triple (x : Segment × ℂ) := (rm.tag x.1,rm.den x.2)
def labels (H : ℝ) := (names H ×ˢ names H) ×ˢ names H
lemma triple_mem (he : E ⊆ P ×ˢ P) (hu : U ⊆ P)
    {t : Segment × ℂ} (ht : t ∈ E ×ˢ U) : rm.triple t ∈ labels H :=
  mem_product.mpr ⟨rm.pair_name (he (mem_product.mp ht).1),rm.name (hu (mem_product.mp ht).2)⟩
lemma triple_eq (E : Finset Segment) (U : Finset ℂ) (i : (ℕ × ℕ) × ℕ) :
    ((E ×ˢ U).filter fun t => rm.triple t = i) =
      (E.filter (fun s => rm.tag s = i.1)) ×ˢ rm.sheet U i.2 := by
  ext t
  simp only [triple,sheet,mem_filter,mem_product,Prod.ext_iff]
  tauto
lemma card_sample (hh : Ample P H) (hu : U ⊆ P) (m : ℕ) :
    ((rm.sheet U m).card:ℝ) ≤ exp (L P.card) := by
  rw [exp_length (rm.populated hh)]
  have hc : ((rm.sheet U m).card:ℝ) ≤ P.card :=
    Nat.cast_le.mpr (card_le_card ((rm.range_sheet _ _).trans hu))
  linarith [Nat.cast_nonneg (α := ℝ) P.card]
set_option maxHeartbeats 1600000 in
lemma fixed_three (hh : Ample P H) (hy : High H Y) (hr : Range (S₀ ∪ T₀) (L P.card) Y)
    (hd : Disjoint S₀ T₀) (he : E ⊆ P ×ˢ P) (hu : U ⊆ P)
    {i : (ℕ × ℕ) × ℕ} (hi : i ∈ labels H) :
    let D := (E ×ˢ U).filter fun t => rm.triple t = i
    Estimate (∑ t ∈ D, legs F S₀ T₀ t) (∑ _ ∈ D, (1:ℝ)) (model 1 (S₀ ∪ T₀))
      (exp (-Y/2)*exp (3*L P.card+6*(4*H)^2)) := by
  obtain ⟨hi',hi₃⟩ := mem_product.mp hi
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hi'
  let n := i.1.1*i.1.2*i.2
  have hp : 0 < n := Nat.mul_pos (Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1)
    (names_prop hi₃).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; push_cast
    rw [show 3*H = H+H+H by ring,exp_add,exp_add]
    gcongr <;> first | exact (names_prop hi₁).2 | exact (names_prop hi₂).2 | exact (names_prop hi₃).2
  have ha₁ : i.1.1 ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ha₂ : i.1.2 ∣ n := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ha₃ : i.2 ∣ n := dvd_mul_left _ _
  let E' := E.filter (fun s => rm.tag s = i.1)
  have hsub : E' ⊆ rm.sheet P i.1.1 ×ˢ rm.sheet P i.1.2 := by
    rw [← rm.tag_split]
    exact filter_subset_filter _ he
  have hb := (rm.span hh).split_test (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl _) hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl _) hx ha₂ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hu hx ha₃ hl) hsub hd (rm.interval hy hr)
    (rm.card_sample hh (Subset.refl _) _) (rm.card_sample hh (Subset.refl _) _)
    (rm.card_sample hh hu _)
  rw [triple_eq]
  dsimp only
  rw [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul]
  refine Eq.mpr (congrArg (fun z => Estimate z _ _ _) ?_) hb
  apply sum_congr rfl
  intro t ht
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  obtain ⟨h₃,h₄⟩ := mem_product.mp (hsub h₁)
  obtain ⟨hz,hz'⟩ := mem_filter.mp h₂
  obtain ⟨hx,hx'⟩ := mem_filter.mp h₃
  obtain ⟨hy',hy''⟩ := mem_filter.mp h₄
  exact congrArg₂ (· * ·)
    (rm.sample_clear hy (hr.mono subset_union_left) hx (hu hz) (by rwa [hx']) (by rwa [hz']) hp hl 1).symm
    (rm.sample_clear hy (hr.mono subset_union_right) hy' (hu hz) (by rwa [hy'']) (by rwa [hz']) hp hl 1).symm
include rm in
set_option maxHeartbeats 1600000 in
lemma three (hh : Ample P H) (hy : High H Y) (hr : Range (S₀ ∪ T₀) (L P.card) Y)
    (hd : Disjoint S₀ T₀) (he : E ⊆ P ×ˢ P) (hu : U ⊆ P) :
    Estimate (∑ t ∈ E ×ˢ U, legs F S₀ T₀ t) (E.card*U.card) (model 1 (S₀ ∪ T₀))
      (exp (-Y/3)*P.card^3) := by
  have hb := Estimate.collect (f := legs F S₀ T₀) (e := fun _ => (1:ℝ))
    (fun _ ht => rm.triple_mem he hu ht) (fun _ h => rm.fixed_three hh hy hr hd he hu h)
  rw [sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul] at hb
  apply hb.weaken (model_pos _ _).le
  rw [labels,card_product,card_product,Nat.cast_mul,Nat.cast_mul,exp_add (3*L P.card),
    show 3*L P.card = (↑(3:ℕ):ℝ)*L P.card by norm_num,exp_nat_mul,exp_length (rm.populated hh)]
  have hl : ((names H).card:ℝ)*(names H).card*(names H).card*exp (-Y/2)*exp (6*(4*H)^2)*8 ≤
      exp (-Y/3) := by
    apply le_trans (b := exp H * exp H * exp H * exp (-Y/2)*exp (6*(4*H)^2)*exp 8)
    · gcongr <;> first | exact names_le _ | linarith [add_one_le_exp 8]
    simp only [← exp_add,exp_le_exp]
    nlinarith [hy.large rm.min,rm.min]
  linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (P.card:ℝ)^3)]
end Room
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P V U: Finset ℂ} {D E: Finset Segment} {s: Segment} {H Y K: ℝ} {F: StableField}
variable {h T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
lemma omega_pos (T : Finset (Place L₀)) : 0 < passingRate T := exp_pos _
lemma mem_kept : s ∈ kept F S₀ E ↔ s ∈ E ∧ Pass F S₀ s := mem_filter
lemma mem_pass : s ∈ pass F S₀ P ↔ s ∈ P ×ˢ P ∧ Pass F S₀ s := mem_filter
lemma kept_mono (hs : T₀ ⊆ S₀) (he : E ⊆ D) :
    kept F S₀ E ⊆ kept F T₀ D := fun s h => by
  obtain ⟨ht,hh⟩ := mem_kept.mp h
  exact mem_kept.mpr ⟨he ht,fun _ hp => hh _ (hs hp)⟩
lemma value_sum (F : StableField) (S₀ : Finset (Place F.K)) (E : Finset Segment) :
    ∑ s ∈ E, value F 1 S₀ s = ((kept F S₀ E).card:ℝ) := by
  simp only [value_pass,sum_boole,kept]
namespace Room
variable (rm: Room P F H)
include rm
lemma rectangle (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate ((kept F S₀ (U ×ˢ V)).card:ℝ) (U.card*V.card) (passingRate S₀)
      (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))) := by
  simpa only [value_sum,model,one_mul,passingRate] using
    (sieve (rm := rm) hh hy hr zero_le_one le_rfl hu hv)
lemma plain (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) (hu : U ⊆ P) :
    Estimate ((pass F S₀ U).card:ℝ) (U.card^2) (passingRate S₀)
      (exp (-Y/3)*P.card*U.card) := by
  have h := rectangle (rm := rm) hh hy hr hu hu
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg _),← sq] at h
end Room
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {Y K: ℝ} {F: StableField}
variable {h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {Λ: ℝ}
def raiseTo (S₀ : Finset (Place L₀)) (Z : ℝ) :=
  S₀.filter fun p => Z < log (primeSize p)
lemma above_range (h : Range S₀ Λ Y) (Z : ℝ) :
    Range (raiseTo S₀ Z) Λ Z :=
  fun _ hp => ⟨(mem_filter.mp hp).2,(h _ (mem_filter.mp hp).1).2⟩
lemma vol_interval (hd : PrimeMass.threshold F (delta F.K) ≤ Y)
    (hy : 1 ≤ Y) (hz : Y ≤ Z)
    (h : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ Z) :
    volume S₀ ≤ log (Z/Y) + 13 := by
  simpa only [volume,chance,one_div] using PrimeMass.mertens le_rfl hy hd hz h
lemma raise_bound (hi : Interval S₀ Λ Y) (hz : Y ≤ Z) :
    passingRate (raiseTo S₀ Z) ≤ passingRate S₀ * (exp 13 * (Z/Y)) := by
  have hl : 1 ≤ Y := by linarith [hi.start]
  have hm : ∀ p ∈ S₀ \ raiseTo S₀ Z, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ Z := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact ⟨(hi.range _ h).1.le,not_lt.mp fun he => h' (mem_filter.mpr ⟨h,he⟩)⟩
  have hv := vol_interval hi.good hl hz hm
  have he : volume (S₀ \ raiseTo S₀ Z) = volume S₀ - volume (raiseTo S₀ Z) :=
    sum_sdiff_eq_sub (filter_subset _ _)
  have hp : 0 < Z/Y := div_pos (by linarith) (by linarith)
  rw [he] at hv
  unfold passingRate
  rw [← exp_log hp,← exp_add,← exp_add,exp_le_exp]
  linarith
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U B: Finset ℂ} {E: Finset Segment} {p z: ℂ} {s: Segment} {H Y K: ℝ} {F: StableField}
variable {e h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {Λ: ℝ}
variable {rm: Room P F H}
lemma Interval.volume_le (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ) :
    volume S₀ ≤ log Λ - log Y + 13 := by
  have hy : 0 < Y := by linarith [hi.start]
  rw [← log_div (hy.trans_le hl).ne' hy.ne']
  exact vol_interval hi.good (by linarith [hi.start]) hl (fun p hp =>
    ⟨(hi.range p hp).1.le,(hi.range p hp).2.trans (by unfold limit; linarith)⟩)
lemma half_density (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ) (hf : Half F S₀ T₀) :
    exp (log Y/2 - 7) ≤ passingRate T₀ * √Λ := by
  have hy : 0 < Y := by linarith [hi.start]
  have hp := hy.trans_le hl
  have hm := omega_pos T₀
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul hm.ne'
    (Real.sqrt_pos.mpr hp).ne',passingRate,log_exp,log_sqrt hp.le]
  linarith [hi.volume_le hl,hf.balance]
lemma half_model (hf : Half F S₀ T₀) : model 1 S₀ = passingRate T₀ ^ 2 := by
  rw [model,one_mul,hf.balance,passingRate,sq,← exp_add]; congr 1; ring
lemma tiny_error (hy : 1000 ≤ Y) : exp (-Y/3) ≤ 1/100 := by
  rw [show -Y/3 = -(Y/3) by ring,exp_neg,inv_eq_one_div]
  gcongr
  linarith [add_one_le_exp (Y/3)]
namespace Room
variable (rm: Room P F H)
include rm
lemma total (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) :
    0.9*passingRate S₀*P.card^2 ≤ ((pass F S₀ P).card:ℝ) ∧
      ((pass F S₀ P).card:ℝ) ≤ 1.1*passingRate S₀*P.card^2 := by
  have h := plain (rm := rm) hh hy hr (Subset.refl _)
  have hp : 0 ≤ passingRate S₀*P.card^2 := by have := omega_pos S₀; positivity
  have he := mul_le_mul_of_nonneg_right (tiny_error (hy.lower rm.min)) hp
  constructor <;> linarith [h.lower,h.upper]
def centers (F : StableField) (S₀ T₀ : Finset (Place F.K)) (U : Finset ℂ) (s : Segment) :=
  U.filter fun z => Pass F S₀ (s.1,z) ∧ Pass F T₀ (s.2,z)
lemma common_sum (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hf : Half F S₀ T₀) (he : E ⊆ P ×ˢ P) (hu : U ⊆ P) :
    let B := T₀.image F.mirror.act
    Estimate (∑ s ∈ E, ((centers F T₀ B U s).card:ℝ))
      (E.card*U.card) (passingRate T₀ ^ 2) (exp (-Y/3)*P.card^3) := by
  have hr' := hr
  rw [hf.full] at hr'
  have h := three (rm := rm) hh hy hr' hf.separate he hu
  rw [← hf.full,half_model hf,sum_product] at h
  have e (s : Segment) :
      (∑ z ∈ U, legs F T₀ (T₀.image F.mirror.act) (s,z)) =
        ((centers F T₀ (T₀.image F.mirror.act) U s).card:ℝ) := by
    unfold centers
    rw [← sum_boole]
    refine sum_congr rfl fun z _ => ?_
    simp only [legs,value_pass]
    split_ifs <;> simp_all
  simpa only [e] using h
end Room
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {p: ℂ} {J Y K: ℝ} {n: ℕ} {F: StableField}
variable {h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {I₀: NZ F.K} {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {I J: Ideal (𝓞 F.K)} {Λ: ℝ}
namespace Terminal
open Counting
-- SmoothException
def below (K : Type) [Field K] [NumberField K] (Y : ℝ) :=
  places K (exp Y)
lemma below_iff {p : Place L₀} : p ∈ below L₀ Y ↔ log (primeSize p) ≤ Y :=
  mem_places.trans (log_le_iff_le_exp (primeSize_pos p)).symm
def smooth (Y : ℝ) (I : Ideal (𝓞 L₀)) := Supported (below L₀ Y) I
def part (Y : ℝ) (I : Ideal (𝓞 L₀)) := prescribed (below L₀ Y) (fun p => ord p I)
lemma part_ord (Y : ℝ) (I : Ideal (𝓞 L₀)) (p : Place L₀) :
    ord p (part Y I).val = if log (primeSize p) ≤ Y then ord p I else 0 := by
  rw [part,prescribed_order]; simp only [below_iff]
lemma part_smooth (Y : ℝ) (I : Ideal (𝓞 L₀)) : smooth Y (part Y I).val := by
  refine ⟨nonZeroDivisors.ne_zero (part Y I).property,?_⟩
  intro p hp
  by_contra h
  have hz : ord p (part Y I).val = 0 := by rw [part_ord,if_neg (mt below_iff.mpr h)]
  exact multiplicity_eq_zero.mp hz hp
lemma coprime_places {p q : Place L₀} (hp : p ≠ q) : IsCoprime p.asIdeal q.asIdeal :=
  Ideal.isCoprime_iff_sup_eq.mpr (p.isMaximal.coprime_of_ne q.isMaximal
    (fun he => hp (IsDedekindDomain.HeightOneSpectrum.ext he)))
lemma part_dvd (Y : ℝ) (I : Ideal (𝓞 L₀)) : (part Y I).val ∣ I := by
  rw [← (part_smooth Y I : Supported _ _).fact]
  refine prod_dvd_of_coprime (fun _ _ _ _ he => (coprime_places he).pow) ?_
  intro p hp
  rw [part_ord,if_pos (below_iff.mp hp)]
  exact pow_multiplicity_dvd _ _
lemma smooth.sub (hs : smooth Y I) (hj : J ∣ I) : smooth Y J :=
  ⟨ne_zero_of_dvd_ne_zero hs.1 hj,fun p hp => hs.2 p (hp.trans hj)⟩
lemma smooth.free (hs : smooth Y I₀.val) (hr : Range S₀ Λ Y) : Free I₀ S₀ := by
  intro p hp
  have hh : p ∉ below F.K Y := mt below_iff.mp (not_le.mpr (hr p hp).1)
  rw [← (hs : Supported _ _).fact]
  exact IsCoprime.prod_left fun q hq => (coprime_places (by rintro rfl; contradiction)).pow_left
set_option maxHeartbeats 1600000 in
lemma smooth.divisor (hs : smooth Y I) (hy : 0 ≤ Y) (hz : 0 < Z) (hb : Z ≤ logN I) :
    ∃ J₀ : NZ F.K, J₀.val ∣ I ∧ smooth Y J₀.val ∧ Z ≤ logN J₀.val ∧ logN J₀.val ≤ Z+Y := by
  induction hN : Ideal.absNorm I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases ha : logN I ≤ Z+Y
    · exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hs.1⟩,dvd_refl I,hs,hb,ha⟩
    have hd : ∃ p ∈ below F.K Y, p.asIdeal ∣ I := by
      by_contra! hu
      have h : logN I = 0 := by
        rw [(hs : Supported _ _).cost]
        exact sum_eq_zero fun p hp => by rw [ord,multiplicity_eq_zero.mpr (hu p hp)]; simp
      linarith
    obtain ⟨p,hp,J,hj⟩ := hd
    have hdiv : J ∣ I := hj.symm ▸ dvd_mul_left J p.asIdeal
    have ht := hs.sub hdiv
    have hv : logN I = log (primeSize p)+logN J := by
      rw [hj,logN_mul p.prime.ne_zero ht.1]; rfl
    have hu : Ideal.absNorm J < n := by
      rw [← hN]
      apply Nat.cast_lt (α := ℝ) |>.mp
      rw [← exp_logN hs.1,← exp_logN ht.1,exp_lt_exp]; linarith [log_prime p]
    obtain ⟨K',h₁,h₂,h₃,h₄⟩ := ih _ hu ht (by linarith [below_iff.mp hp]) rfl
    exact ⟨K',h₁.trans hdiv,h₂,h₃,h₄⟩
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {A: Finset ℂ} {x p: ℂ} {J Y K: ℝ} {F: StableField}
variable {e h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
variable {I J: Ideal (𝓞 F.K)}
namespace Terminal
open Counting
variable {𝒜: Finset (NZ F.K)}
lemma rankin_debt {p : Place L₀} (hy : 2 ≤ Y) (hp : p ∈ below L₀ Y) :
    debt (1-1/Y) p ≤ 15*(prime p:ℝ)⁻¹ := by
  let x := (1-1/Y)*log (primeSize p)
  have hy' : 0 < Y := by linarith
  have ha : 1/2 ≤ 1-1/Y := by linarith [one_div_le_one_div_of_le (by norm_num) hy]
  have hx : 1/4 ≤ x := by unfold x; nlinarith [log_prime p]
  have ht : 5/4 ≤ exp x := by linarith [add_one_le_exp x]
  have hx' : log (primeSize p) ≤ 1 + x := by
    unfold x
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [(div_le_one hy').mpr (below_iff.mp hp)]
  have hq : primeSize p ≤ 3 * exp x := by
    apply le_trans ((log_le_iff_le_exp (primeSize_pos _)).mp hx')
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le
  change 1/(exp x-1) ≤ _
  rw [← div_eq_mul_inv,(div_le_div_iff₀ (by linarith : 0 < exp x - 1) (rat_pos p))]
  linarith [rat_size p]
set_option maxHeartbeats 1600000 in
lemma smooth_sum (hy : 2 ≤ Y) (hs : ∀ I ∈ 𝒜, smooth Y I.val)
    (hz : ∀ I ∈ 𝒜, Z ≤ logN I.val) :
    ∑ I ∈ 𝒜, (sizeI I)⁻¹ ≤ exp (15*((12+8*log (Y+1))*deg F.K) - Z/Y) := by
  have hy' : 0 < Y := by linarith
  have ha : 0 < 1 - 1/Y := by linarith [one_div_le_one_div_of_le (by norm_num) hy]
  have hp : ∀ p ∈ below F.K Y, log (prime p) ≤ Y := fun p hp =>
    (log_le_log (rat_pos _) (rat_size _)).trans (below_iff.mp hp)
  have h1 : ∑ p ∈ below F.K Y, debt (1-1/Y) p ≤ 15*((12+8*log (Y+1))*deg F.K) := by
    apply (sum_le_sum (fun p h => rankin_debt hy h)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (prime_sum hy'.le hp) (by norm_num)
  let A := 𝒜.image Subtype.val
  have hA : ∀ I ∈ A, Supported (below F.K Y) I := by
    intro I h
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp h
    exact hs _ hJ
  have h2 := (harmonic_bound hA ha).trans (exp_le_exp.mpr h1)
  unfold A at h2
  rw [sum_image Subtype.val_injective.injOn] at h2
  rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  apply le_trans _ h2
  refine sum_le_sum fun I hI => ?_
  have e : exp (logN I.val) = sizeI I := exp_logN (nz I)
  rw [← e,← exp_neg,← exp_add,exp_le_exp]
  rw [neg_mul,sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith [div_le_div_of_nonneg_right (hz I hI) hy'.le]
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {g: Motion} {t: ℂ} {s: Segment} {H Y K: ℝ} {n: ℕ} {F: StableField}
variable {b e h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {I₀: NZ F.K} {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
set_option maxHeartbeats 1600000 in
lemma fixed_test (rm : Room P F H) (hh : Ample P H)
    (hi : logN I₀.val ≤ L P.card/32) {i : ℕ × ℕ} (hn : i ∈ names H ×ˢ names H) :
    ∑ s ∈ P ×ˢ P with rm.tag s = i, rm.test I₀ s ≤
      (sizeI I₀)⁻¹ * (exp (L P.card+4*(4*H)^2)*P.card) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hn
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl P) hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl P) hx ha₂ hl)
  have hs := hb.incidence_bound (I₀ := I₀) (by linarith [(rm.span hh).large])
  have ht : ∑ s ∈ P ×ˢ P with rm.tag s = i, rm.test I₀ s =
      incidence I₀ (rm.sheet P i.1) (dil n) (rm.sheet P i.2) (dil n) := by
    rw [incidence,← rm.tag_split]
    refine sum_congr rfl fun s h => rm.test_eq (mem_filter.mp h).1 ?_ _
    exact congrArg (fun t => t.1*t.2) (mem_filter.mp h).2
  rw [ht]
  apply hs.trans
  have := sizeI_pos I₀
  have hh' : (P.card:ℝ) = √(P.card:ℝ)*√(P.card:ℝ) := (Real.mul_self_sqrt (by positivity)).symm
  conv_rhs => rw [hh']
  gcongr <;> exact rm.range_sheet _ _
lemma all_test (rm : Room P F H) (hh : Ample P H)
    (hi : logN I₀.val ≤ L P.card/32) :
    ∑ s ∈ P ×ˢ P, rm.test I₀ s ≤
      exp (70*H^2)*P.card^2*(sizeI I₀)⁻¹ := by
  rw [← sum_fiberwise_of_maps_to (g := rm.tag) (fun _ h => rm.pair_name h)]
  apply (sum_le_sum (fun i hi' => fixed_test rm hh hi hi')).trans
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,exp_add,exp_length (rm.populated hh)]
  have h : ((names H).card:ℝ)*(names H).card*exp (4*(4*H)^2)*2 ≤ exp (70*H^2) := by
    apply le_trans (b := exp H * exp H * exp (4*(4*H)^2)*exp 1)
    · gcongr <;> first | exact names_le _ | linarith [add_one_le_exp 1]
    simp only [← exp_add,exp_le_exp]
    nlinarith [rm.min]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (P.card:ℝ)^2*(sizeI I₀)⁻¹)]
set_option maxHeartbeats 1600000 in
lemma pass_test (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hi : logN I₀.val ≤ L P.card/32) (hf : Free I₀ S₀) :
    ∑ s ∈ pass F S₀ P, rm.test I₀ s ≤
      (passingRate S₀*P.card^2) * exp (71*H^2) * (sizeI I₀)⁻¹ := by
  have hs := (rm.extra_sieve hh hy hr zero_le_one le_rfl hf hi
    (Subset.refl _) (Subset.refl _)).upper
  have e : ∑ s ∈ P ×ˢ P, rm.test I₀ s * value F 1 S₀ s =
      ∑ s ∈ pass F S₀ P, rm.test I₀ s := by
    simp only [value_pass,mul_ite,mul_one,mul_zero,pass,kept,sum_filter]
  rw [e,model,one_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  have hp : 0 ≤ passingRate S₀ := (omega_pos _).le
  change _ ≤ passingRate S₀ * _ at hs
  apply hs.trans
  have h : 1.05*exp (70*H^2) + exp (-Y/3) ≤ exp (71*H^2) := by
    rw [show 71*H^2 = H^2+70*H^2 by ring,exp_add]
    have he : 3 ≤ exp (H^2) := by nlinarith [rm.min,add_one_le_exp (H^2)]
    have he' : 1 ≤ exp (70*H^2) := one_le_exp_iff.mpr (by positivity)
    nlinarith [tiny_error (hy.lower rm.min)]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_left (all_test rm hh hi) hp,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ passingRate S₀*P.card^2*(sizeI I₀)⁻¹)]
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {D: Finset Segment} {x: ℂ} {s: Segment} {H R X Y K: ℝ} {F: StableField}
variable {b h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)}
variable {rm: Room P F H}
namespace Terminal
open Counting
variable {𝒜: Finset (NZ F.K)}
def low (rm : Room P F H) (Y : ℝ) (s : Segment) := part Y (principal (rm.integer s))
set_option maxHeartbeats 1600000 in
lemma bad_support (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hz : 0 < Z) (hl : Z+Y ≤ L P.card/32)
    (hs : D ⊆ pass F S₀ P) (hb : ∀ s ∈ D, Z ≤ logN (low rm Y s).val) :
    (D.card:ℝ) ≤ passingRate S₀*P.card^2 *
      exp (71*H^2 + 15*((12+8*log (Y+1))*deg F.K) - Z/Y) := by
  have hy' : 2 ≤ Y := by linarith [hy.lower rm.min]
  have he (s : D) := (part_smooth Y (principal (rm.integer s.val))).divisor
    (by linarith) hz (hb s.val s.property)
  choose f hf using he
  let 𝒜 := D.attach.image f
  have ok (I) (hi : I ∈ 𝒜) : smooth Y I.val ∧ Z ≤ logN I.val ∧ logN I.val ≤ Z+Y := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    exact (hf s).2
  have all (s) (h : s ∈ D) : ∃ I ∈ 𝒜, rm.test I s = 1 := by
    let x : D := ⟨s,h⟩
    have hi : (f x).val ∣ principal (rm.integer s) := (hf x).1.trans (part_dvd Y _)
    exact ⟨f x,mem_image_of_mem f (mem_attach D x),
      if_pos (Ideal.dvd_span_singleton.mp hi)⟩
  let R := passingRate S₀ * P.card^2
  apply le_trans (b := ∑ I ∈ 𝒜, R * exp (71*H^2) * (sizeI I)⁻¹)
  · apply cover_sum (fun s I => rm.test I s = 1) all
    intro I hI D' hD' hd'
    obtain ⟨hi,_,hk⟩ := ok I hI
    have hd : (D'.card:ℝ) = ∑ s ∈ D', rm.test I s := by
      rw [sum_congr rfl hd',sum_const,nsmul_eq_mul,mul_one]
    rw [hd]
    exact (sum_le_sum_of_subset_of_nonneg (hD'.trans hs)
      (fun s _ _ => rm.test_nonneg I s)).trans (pass_test rm hh hy hr (hk.trans hl) (hi.free hr))
  rw [← mul_sum,sub_eq_add_neg,add_assoc,exp_add (71*H^2),← mul_assoc]
  have h0 : 0 ≤ R := mul_nonneg (omega_pos _).le (by positivity)
  exact mul_le_mul_of_nonneg_left
    (smooth_sum hy' (fun I hi => (ok I hi).1) (fun I hi => (ok I hi).2.1)) (by positivity)
lemma small_orders (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hz : 0 < Z) (hl : Z+Y ≤ L P.card/32)
    (hgain : 71*H^2 + 15*((12+8*log (Y+1))*deg F.K) + X ≤ Z/Y) :
    ((pass F S₀ P).filter (fun s => Z < logN (low rm Y s).val)).card ≤
      passingRate S₀*P.card^2 * exp (-X) := by
  refine (bad_support rm hh hy hr hz hl (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.le)).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (mul_nonneg (omega_pos _).le (by positivity))
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U: Finset ℂ} {x y t z: ℂ} {s: Segment} {H X K: ℝ} {m n r: ℕ} {F: StableField}
variable {b e h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
-- TerminalCleanup
def embAt (σ : F.K →+* ℂ) (z : ℂ) := σ (pick F z)
lemma embAt_sub (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x-y) = embAt σ x - embAt σ y := by
  rw [embAt,pick_sub hx hy,map_sub]; rfl
lemma embAt_mul (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x*y) = embAt σ x * embAt σ y := by
  rw [embAt,pick_mul hx hy,map_mul]; rfl
lemma embAt_cast (σ : F.K →+* ℂ) (n : ℕ) : embAt σ n = n := by
  have h : pick F (n:ℂ) = n := F.K.subtype.injective
    ((pick_spec (by simp)).trans (map_natCast F.K.subtype n).symm)
  rw [embAt,h,map_natCast]
lemma embAt_eval (σ : F.K →+* ℂ) (z : 𝓞 F.K) : embAt σ (F.evalC z) = emb σ z := by
  have h : pick F (F.evalC z) = (z:F.K) :=
    F.K.subtype.injective (pick_spec (eval_in F z |> in_K))
  rw [embAt,h]; rfl
lemma embAt_dil (σ : F.K →+* ℂ) (hx : x ∈ F.K) (n : ℕ) :
    embAt σ (dil n x) = n * embAt σ x := by
  rw [dil,embAt_mul _ (by simp) hx,embAt_cast]
def Fits (F : StableField) (f : (F.K →+* ℂ) → ℝ) (U : Finset ℂ) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ σ, ‖embAt σ x - embAt σ y‖ ≤ exp (f σ)
set_option maxHeartbeats 1600000 in
lemma sheet_occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
    (h : Fits F f U) (hu : U ⊆ P) (hm : m ∈ names H) (hs : ∑ σ, f σ ≤ X) (hx : 0 ≤ X) :
    ((rm.sheet U m).card:ℝ) ≤ exp (X+4*H^2) := by
  by_cases hn : (rm.sheet U m).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨y,hy⟩ := hn
  let r := fun x => reprZ F (dil m x - dil m y)
  have hh (x) (h : x ∈ rm.sheet U m) : dil m x ∈ integral F :=
    whole_in (rm.sheet_whole hu h dvd_rfl
      ((names_prop hm).2.trans (exp_le_exp.mpr (by linarith [rm.min]))))
  have he (x) (h : x ∈ rm.sheet U m) : F.evalC (r x) = dil m x - dil m y :=
    eval_rep ((integral F).sub_mem (hh x h) (hh y hy))
  have hi : Set.InjOn r ↑(rm.sheet U m) := by
    intro x hx z hz e
    have e' := congrArg F.evalC e
    rw [he x hx,he z hz] at e'
    exact dil_inj (names_prop hm).1 (sub_left_inj.mp e')
  have hb : Packing.Contained 1 ((rm.sheet U m).image r) (fun σ => H+f σ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    refine ⟨by rw [Ideal.one_eq_top]; exact Submodule.mem_top,fun σ => ?_⟩
    rw [← embAt_eval,he x hx,embAt_sub _ (in_K (hh x hx)) (in_K (hh y hy)),
      embAt_dil _ (rm.field (hu (mem_filter.mp hx).1)),
      embAt_dil _ (rm.field (hu (mem_filter.mp hy).1)),← mul_sub,norm_mul,Complex.norm_natCast,exp_add]
    exact mul_le_mul (names_prop hm).2
      (h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 σ) (norm_nonneg _) (exp_pos _).le
  have hf : ∑ σ : F.K →+* ℂ, (H+f σ) ≤ logN (1 : Ideal (𝓞 F.K)) + (X+2*H^2) := by
    rw [sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,logN,map_one,
      Nat.cast_one,log_one]
    change (F.degree:ℝ)*H + _ ≤ _
    nlinarith [rm.dim,rm.min]
  have heq : deg F.K = (F.degree:ℝ) := rfl
  have hv : deg F.K * delta F.K / 2 ≤ X+2*H^2 := by
    rw [heq]
    nlinarith [rm.dim,rm.disc,rm.min,dim_one F]
  have hbound := Packing.box_bound one_ne_zero hb hf hv
  rw [card_image_of_injOn hi,heq] at hbound
  apply hbound.trans
  apply exp_le_exp.mpr
  have hp : 0 ≤ delta F.K := PrimeMass.discr_log_nonneg _
  nlinarith [rm.min,rm.dim,dim_one F]
lemma occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
    (h : Fits F f U) (hu : U ⊆ P) (hs : ∑ σ, f σ ≤ X) (hx : 0 ≤ X) :
    (U.card:ℝ) ≤ exp (X+5*H^2) := by
  apply le_trans (b := ((names H).card:ℝ) * exp (X+4*H^2))
  · rw [← nsmul_eq_mul,← sum_const,card_eq_sum_card_fiberwise
      (f := rm.den) (t := names H) (s := U) (fun _ hx => rm.name (hu hx)),Nat.cast_sum]
    exact sum_le_sum (fun _ hm => sheet_occupancy rm h hu hm hs hx)
  apply (mul_le_mul_of_nonneg_right (names_le _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith [rm.min]
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {x y z: ℂ} {s: Segment} {R: ℝ}
variable {a b h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
namespace Terminal
open Counting
abbrev Key := ℤ × ℤ
def nbr (z : ℤ) := Icc (z-1) (z+1)
def around (z : Key) := nbr z.1 ×ˢ nbr z.2
def locate (R : ℝ) (z : ℂ) : Key := (⌊z.re/R⌋,⌊z.im/R⌋)
def patch (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) (i : Key) :=
  P.filter fun x => i ∈ around (locate R (f x))
def keys (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) := P.image (fun x => locate R (f x))
lemma near_floor {a b : ℝ} (h : |a-b| ≤ R) (hr : 0 < R) : ⌊a/R⌋ ∈ nbr ⌊b/R⌋ := by
  have h₁ : a/R ≤ b/R + 1 := by
    rw [← sub_le_iff_le_add',← sub_div]
    exact (div_le_one hr).mpr (abs_le.mp h).2
  have h₂ : b/R ≤ a/R + 1 := by
    rw [← sub_le_iff_le_add',← sub_div]
    exact (div_le_one hr).mpr (by linarith [(abs_le.mp h).1])
  have he := Int.floor_mono h₁
  have he' := Int.floor_mono h₂
  rw [Int.floor_add_one] at he he'
  exact mem_Icc.mpr ⟨by omega,he⟩
lemma near_cell (h : ‖x-y‖ ≤ R) (hr : 0 < R) :
    locate R x ∈ around (locate R y) := by
  refine mem_product.mpr ⟨near_floor ?_ hr,near_floor ?_ hr⟩
  · exact (Complex.abs_re_le_norm (x-y)).trans h
  · exact (Complex.abs_im_le_norm (x-y)).trans h
lemma floor_diam {a b : ℝ} {i : ℤ} (h : i ∈ nbr ⌊a/R⌋) (h' : i ∈ nbr ⌊b/R⌋)
    (hr : 0 < R) : |a-b| ≤ 3*R := by
  obtain ⟨ha,hA⟩ := mem_Icc.mp h
  obtain ⟨hb,hB⟩ := mem_Icc.mp h'
  have hl : (⌊a/R⌋:ℝ) ≤ ⌊b/R⌋+2 := by exact_mod_cast (by omega : ⌊a/R⌋ ≤ ⌊b/R⌋+2)
  have hu : (⌊b/R⌋:ℝ) ≤ ⌊a/R⌋+2 := by exact_mod_cast (by omega : ⌊b/R⌋ ≤ ⌊a/R⌋+2)
  have e₁ : a/R - b/R ≤ 3 := by linarith [Int.lt_floor_add_one (a/R),Int.floor_le (b/R)]
  have e₂ : b/R - a/R ≤ 3 := by linarith [Int.lt_floor_add_one (b/R),Int.floor_le (a/R)]
  rw [← sub_div,div_le_iff₀ hr] at e₁ e₂
  exact abs_le.mpr ⟨by linarith,e₁⟩
lemma patch_diam {f : ℂ → ℂ} {i : Key} (hr : 0 < R)
    (hx : x ∈ patch P f R i) (hy : y ∈ patch P f R i) :
    ‖f x - f y‖ ≤ 6*R := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).2
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp hy).2
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (floor_diam hx₁ hy₁ hr) (floor_diam hx₂ hy₂ hr)).trans (by linarith))
lemma patch_cover {f : ℂ → ℂ} (hr : 0 < R) (hs : s ∈ P ×ˢ P)
    (hn : ‖f s.1 - f s.2‖ ≤ R) :
    ∃ i ∈ keys P f R, s ∈ patch P f R i ×ˢ patch P f R i := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  exact ⟨locate R (f s.1),mem_image_of_mem _ hx,
    mem_product.mpr ⟨mem_filter.mpr ⟨hx,near_cell (by simpa using hr.le) hr⟩,
      mem_filter.mpr ⟨hy,near_cell hn hr⟩⟩⟩
lemma patch_sum (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) :
    ∑ i ∈ keys P f R, ((patch P f R i).card:ℝ) ≤ 9*P.card := by
  have he (z : ℤ) : (nbr z).card = 3 := by rw [nbr,Int.card_Icc]; omega
  have h (i : Key) : ((patch P f R i).card:ℝ) =
      ∑ x ∈ P, if i ∈ around (locate R (f x)) then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  simp_rw [h]
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  have hlo : (keys P f R).filter (· ∈ around (locate R (f x))) ⊆ around (locate R (f x)) :=
    fun _ hi => (mem_filter.mp hi).2
  exact Nat.cast_le (α := ℝ) |>.mpr (card_le_card hlo) |>.trans (by rw [around,card_product,he,he]; norm_num)
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U: Finset ℂ} {D E: Finset Segment} {x y: ℂ} {s: Segment} {C H X Y K: ℝ} {F: StableField}
variable {a h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ τ: F.K →+* ℂ}
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)}
variable {rm: Room P F H}
namespace Terminal
open Counting
def width (P : Finset ℂ) (F : StableField) (H X : ℝ) :=
  radius F H (L P.card) * exp (-X)
def Close (F : StableField) (H X : ℝ) (P : Finset ℂ) (s : Segment) :=
  ∃ σ : F.K →+* ℂ, ‖embAt σ (vec s)‖ ≤ width P F H X
lemma width_pos (P : Finset ℂ) (F : StableField) (H X : ℝ) : 0 < width P F H X :=
  mul_pos (exp_pos _) (exp_pos _)
lemma diff_bound (rm : Room P F H) (hx : x ∈ P) (hy : y ∈ P)
    (σ : F.K →+* ℂ) :
    ‖embAt σ x - embAt σ y‖ ≤ 2*radius F H (L P.card) := by
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  exact add_le_add (picked (rm.cap _ hx) _) (picked (rm.cap _ hy) _)
lemma radius_weight (P : Finset ℂ) (F : StableField) (H : ℝ) (a : ℝ) :
    a * radius F H (L P.card) ≤ exp (H+stretch F (L P.card)+a) := by
  rw [radius,exp_add (H+stretch F _),mul_comm a]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp a]) (exp_pos _).le
set_option maxHeartbeats 1600000 in
lemma thin_patch (rm : Room P F H) (hp : 0 < P.card) (hl : X ≤ L P.card)
    (σ : F.K →+* ℂ) (i : Key) :
    ((patch P (embAt σ) (width P F H X) i).card:ℝ) ≤
      P.card*exp (10*H^2 - X) := by
  let U := patch P (embAt σ) (width P F H X) i
  let f : (F.K →+* ℂ) → ℝ :=
    fun τ => H+stretch F (L P.card)+6 - (if τ = σ then X else 0)
  have hs : U ⊆ P := filter_subset _ _
  have h : Fits F f U := by
    intro x hx y hy τ
    unfold f
    split
    · rename_i he
      subst τ
      apply (patch_diam (width_pos P F H X) hx hy).trans
      rw [width,← mul_assoc,sub_eq_add_neg,exp_add _ (-X)]
      exact mul_le_mul_of_nonneg_right (radius_weight P F H 6) (exp_pos _).le
    · rw [sub_zero]
      exact (diff_bound rm (hs hx) (hs hy) τ).trans
        ((radius_weight P F H 2).trans (exp_le_exp.mpr (by linarith)))
  have hsum : ∑ τ, f τ ≤ L P.card+3*H^2-X := by
    unfold f
    rw [sum_sub_distrib,sum_ite_eq_of_mem' _ σ (fun _ => X) (mem_univ _),
      sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
    change (F.degree:ℝ)*_ - _ ≤ _
    nlinarith [rm.dim,rm.min,stretch_dim F (L P.card)]
  have hv := occupancy rm h hs hsum (by nlinarith)
  apply hv.trans
  calc
    _ ≤ exp (L P.card) * exp (10*H^2-X-1) := by
      rw [← exp_add,exp_le_exp]
      nlinarith [rm.min]
    _ ≤ _ := by
      rw [exp_length hp,exp_sub]
      field_simp
      linarith [add_one_le_exp 1]
set_option maxHeartbeats 1600000 in
lemma close_at (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hl : X ≤ L P.card)
    (σ : F.K →+* ℂ) (hd : D ⊆ pass F S₀ P)
    (hn : ∀ s ∈ D, ‖embAt σ (vec s)‖ ≤ width P F H X) :
    (D.card:ℝ) ≤ passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card * (9*P.card) := by
  let U := patch P (embAt σ) (width P F H X)
  let I := keys P (embAt σ) (width P F H X)
  let C := passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card
  have hpos : 0 ≤ C := by unfold C; have := omega_pos S₀; positivity
  have hcov : ∀ s ∈ D, ∃ i ∈ I, s ∈ U i ×ˢ U i := by
    intro s hs
    have ht := (mem_pass.mp (hd hs)).1
    apply patch_cover (width_pos _ _ _ _) ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have he := hn _ hs
    rw [vec,embAt_sub _ (rm.field hb) (rm.field ha),norm_sub_rev] at he
    exact he
  apply le_trans _ (mul_le_mul_of_nonneg_left (patch_sum P (embAt σ) (width P F H X)) hpos)
  rw [mul_sum]
  apply cover_sum (fun s i => s ∈ U i ×ˢ U i) hcov
  intro i _ E he hs
  have hsub : E ⊆ pass F S₀ (U i) := fun s h =>
    mem_pass.mpr ⟨hs s h,(mem_pass.mp (hd (he h))).2⟩
  have h1 := (Room.plain (rm := rm) hh hy hr (show U i ⊆ P from filter_subset _ _)).upper
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply h1.trans
  have h2 : ((U i).card:ℝ) ≤ P.card * exp (10*H^2-X) :=
    thin_patch rm (rm.populated hh) hl σ i
  unfold C
  linarith [mul_le_mul_of_nonneg_right h2
    (mul_nonneg (omega_pos S₀).le (Nat.cast_nonneg (α := ℝ) (U i).card))]
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P A B: Finset ℂ} {D: Finset Segment} {s: Segment} {c: Comparison} {H X Y K: ℝ} {F: StableField}
variable {e h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
structure Scale (P : Finset ℂ) (H X Y Z : ℝ) : Prop where
  ample : Ample P H
  high : High H Y
  enough : 100*H^2 ≤ X
  span : X ≤ Y
  log_cap : Y ≤ limit (L P.card)
  zpos : 0 < Z
  small : Z+Y ≤ L P.card/32
  gain : 71*H^2 + 15*((12+8*log (Y+1))*H) + X ≤ Z/Y
  width : X ≤ Z
set_option maxHeartbeats 1600000 in
lemma close_bound (rm : Room P F H) (sc : Scale P H X Y Z)
    (hr : Range S₀ (L P.card) Y) (hd : D ⊆ pass F S₀ P)
    (hn : ∀ s ∈ D, Close F H X P s) :
    (D.card:ℝ) ≤ passingRate S₀*P.card^2 * exp (-X/4) := by
  have hl : X ≤ L P.card := by linarith [sc.span,sc.small,sc.zpos,sc.enough,sq_nonneg H]
  have hh : 1000000 ≤ X := by nlinarith [rm.min,sc.enough]
  let c := passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card * (9*P.card)
  have h₁ : (D.card:ℝ) ≤ (F.degree:ℝ)*c := by
    rw [StableField.degree,← Embeddings.card F.K ℂ,← card_univ]
    apply cover_by (fun s σ => ‖embAt σ (vec s)‖ ≤ width P F H X)
    · intro s hs
      obtain ⟨σ,hσ⟩ := hn _ hs
      exact ⟨σ,mem_univ _,hσ⟩
    · intro σ _ A h h'
      exact close_at rm sc.ample sc.high hr hl σ (h.trans hd) h'
  have h₂ : 9*(F.degree:ℝ)*(1.05*exp (10*H^2-X)+exp (-Y/3)) ≤ exp (-X/4) := by
    have ht : 1.05*exp (10*H^2-X)+exp (-Y/3) ≤ 3*exp (-X/3) := by
      linarith [exp_le_exp.mpr (by linarith [sc.enough] : 10*H^2-X ≤ -X/3),
        exp_le_exp.mpr (by linarith [sc.span] : -Y/3 ≤ -X/3),exp_pos (-X/3)]
    have hd : 27*(F.degree:ℝ) ≤ exp (X/12) := by
      nlinarith [rm.min,rm.dim,sc.enough,add_one_le_exp (X/12)]
    have he : exp (X/12) * exp (-X/3) = exp (-X/4) := by rw [← exp_add]; congr 1; ring
    linarith [mul_le_mul_of_nonneg_right hd (exp_pos (-X/3)).le,
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) F.degree)]
  unfold c at h₁
  linarith [mul_le_mul_of_nonneg_right h₂ (mul_nonneg (omega_pos S₀).le
    (sq_nonneg (P.card:ℝ)))]
structure Good (rm : Room P F H) (X Y Z : ℝ) (s : Segment) : Prop where
  mem : s ∈ P ×ˢ P
  spread : ¬Close F H X P s
  small : logN (low rm Y s).val ≤ Z
def chosen (rm : Room P F H) (S₀ : Finset (Place F.K)) (X Y Z : ℝ) :=
  (pass F S₀ P).filter (Good rm X Y Z)
lemma Good.ne (h : Good rm X Y Z s) : vec s ≠ 0 := by
  intro he
  apply h.spread
  refine ⟨F.K.subtype,?_⟩
  rw [he,show embAt (F := F) F.K.subtype 0 = 0 by simpa using embAt_cast (F := F) F.K.subtype 0]
  exact (norm_zero.trans_le (width_pos _ _ _ _).le)
lemma Good.off (h : Good rm X Y Z s) : s ∈ P.offDiag :=
  mem_offDiag.mpr ⟨(mem_product.mp h.mem).1,(mem_product.mp h.mem).2,fun e =>
    h.ne (sub_eq_zero.mpr e.symm)⟩
set_option maxHeartbeats 1600000 in
lemma cleanup (rm : Room P F H) (sc : Scale P H X Y Z) (hr : Range S₀ (L P.card) Y) :
    ((pass F S₀ P \ chosen rm S₀ X Y Z).card:ℝ) ≤
      passingRate S₀*P.card^2 * exp (-X/5) := by
  let D := pass F S₀ P
  let A := D.filter (Close F H X P)
  let B := D.filter fun s => Z < logN (low rm Y s).val
  have hs : D \ chosen rm S₀ X Y Z ⊆ A ∪ B := by
    intro s hs
    obtain ⟨h,h'⟩ := mem_sdiff.mp hs
    by_cases hc : Close F H X P s
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
    have hz : Z < logN (low rm Y s).val :=
      not_le.mp fun hh => h' (mem_filter.mpr ⟨h,(⟨(mem_pass.mp h).1,hc,hh⟩ : Good rm X Y Z s)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hz⟩)
  have h₁ := close_bound rm sc hr (show A ⊆ D from filter_subset _ _)
    (fun _ hs => (mem_filter.mp hs).2)
  have hg : 71*H^2 + 15*((12+8*log (Y+1))*deg F.K) + X ≤ Z/Y := by
    have ht : 0 ≤ log (Y+1) := log_nonneg (by linarith [sc.high.lower rm.min])
    apply le_trans _ sc.gain
    have hd : deg F.K ≤ H := rm.dim
    gcongr
  have h₂ := small_orders rm sc.ample sc.high hr sc.zpos sc.small hg
  have h₃ : exp (-X/4)+exp (-X) ≤ exp (-X/5) := by
    have hx : 100 ≤ X := by nlinarith [sc.enough,rm.min]
    have hb : 2*exp (-X/4) ≤ exp (-X/5) := by
      apply (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]
      linarith
    linarith [exp_le_exp.mpr (by linarith : -X ≤ -X/4)]
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  exact (add_le_add h₁ h₂).trans (by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h₃
      (mul_nonneg (omega_pos S₀).le (sq_nonneg _)))
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {p: ℂ} {s: Segment} {c: Comparison} {H X Y K: ℝ} {F: StableField}
variable {h Z T: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K} {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {Λ: ℝ}
variable {rm: Room P F H}
namespace Terminal
open Counting
variable {s': Segment}
-- RatioList
def swaps (F : StableField) (Λ Y : ℝ) :=
  (below F.K (limit Λ)).filter fun p => Y < log (primeSize p) ∧ F.mirror.act p ≠ p
lemma swap_iff : p₀ ∈ swaps F Λ Y ↔
    Y < log (primeSize p₀) ∧ log (primeSize p₀) ≤ limit Λ ∧ F.mirror.act p₀ ≠ p₀ := by
  rw [swaps,mem_filter,below_iff]
  tauto
lemma swap_range (F : StableField) (Λ Y : ℝ) : Range (swaps F Λ Y) Λ Y :=
  fun _ hp => ⟨(swap_iff.mp hp).1,(swap_iff.mp hp).2.1⟩
lemma swap_paired (F : StableField) (Λ Y : ℝ) : Paired F (swaps F Λ Y) := by
  refine ⟨?_,fun _ hp => (swap_iff.mp hp).2.2⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := swap_iff.mp hp
  rw [swap_iff,F.mirror.size,F.mirror.inv p]
  exact ⟨h₁,h₂,Ne.symm h₃⟩
lemma select (F : StableField) (Λ Y : ℝ) : ∃ T, Half F (swaps F Λ Y) T :=
  (choose_avoidance (swap_paired F Λ Y) ∅).imp fun _ h => h.1
lemma other (h : Half F S₀ T₀) : Half F S₀ (T₀.image F.mirror.act) := by
  have he : (T₀.image F.mirror.act).image F.mirror.act = T₀ := by
    rw [image_image,show F.mirror.act ∘ F.mirror.act = id from funext F.mirror.inv,image_id]
  exact ⟨by rw [he]; exact h.separate.symm,by rw [he,union_comm]; exact h.full⟩
lemma vec_in (rm : Room P F H) (hs : s ∈ P ×ˢ P) : vec s ∈ F.K :=
  F.K.sub_mem (rm.field (mem_product.mp hs).2) (rm.field (mem_product.mp hs).1)
lemma off_sub (P : Finset ℂ) : P.offDiag ⊆ P ×ˢ P := fun _ hs =>
  mem_product.mpr ⟨(mem_offDiag.mp hs).1,(mem_offDiag.mp hs).2.1⟩
lemma comparison_in (rm : Room P F H) (hc : c ∈ Motion.all P) : rotation c ∈ F.K := by
  obtain ⟨hs,hs',_⟩ := mem_comparisons.mp hc
  exact F.K.div_mem (vec_in rm (off_sub _ hs'))
    (vec_in rm (off_sub _ hs))
lemma by_rotation (rm : Room P F H) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (rotation c) p = step F (vec c.2) p - step F (vec c.1) p := by
  have ht := (mem_comparisons.mp hc).1
  rw [← rot_vec hc,step_mul (comparison_in rm hc)
    (vec_in rm (off_sub _ ht)) (nz_of_unit (Motion.unit hc)) (vec_ne_zero ht),
    add_sub_cancel_right]
lemma by_length (rm : Room P F H) (h : Nonreal F) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (vec c.1) p + step F (vec c.1) (F.mirror.act p) =
    step F (vec c.2) p + step F (vec c.2) (F.mirror.act p) := by
  have hr := reverse_order h (comparison_in rm hc) (Motion.unit hc) p
  rw [by_rotation rm hc,by_rotation rm hc] at hr
  omega
lemma good_length (hs : Good rm X Y Z s) (hs' : Good rm X Y Z s')
    (he : lengthOf s = lengthOf s') : (s,s') ∈ Motion.all P :=
  mem_comparisons.mpr ⟨hs.off,hs'.off,he⟩
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {p: ℂ} {s: Segment} {H Y K: ℝ} {F: StableField}
variable {b h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K} {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
lemma vec_bound (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    Capped F (vec s) (2*radius F H (L P.card)) := by
  rw [two_mul]
  exact (rm.cap _ (mem_product.mp hs).2).sub (rm.cap _ (mem_product.mp hs).1)
lemma whole_vec (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    Whole F (rm.clearedVec s) (radius F (4*H) (L P.card)) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have hl : (rm.common s:ℝ) ≤ exp (3*H) :=
    (rm.common_le hs).trans (exp_le_exp.mpr (by linarith [rm.min]))
  have h₁ := rm.cleared hx (dvd_mul_right _ _) hl
  have h₂ := rm.cleared hy (dvd_mul_left _ _) hl
  refine ⟨?_,((vec_bound rm hs).scale _).mono ?_⟩
  · rw [Room.clearedVec,dil,vec,mul_sub]
    exact h₂.1.sub h₁.1
  have ht : 2 ≤ exp H := by linarith [add_one_le_exp H,rm.min]
  rw [radius,radius]
  apply le_trans (b := exp (2*H) * (exp H * exp (H+stretch F (L P.card))))
  · exact mul_le_mul (rm.common_le hs) (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
      (by positivity) (exp_pos _).le
  rw [← exp_add,← exp_add,exp_le_exp]; linarith
lemma wide_size (rm : Room P F H) (hh : Ample P H) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0) :
    log (sizeI (carrierI F (rm.clearedVec s))) ≤ 2*L P.card := by
  have hn' : rm.clearedVec s ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn
  apply (carrier_bound (whole_vec rm hs) hn').trans
  rw [radius,log_exp]
  have hd : (F.degree:ℝ) ≤ H := rm.dim
  nlinarith [stretch_dim F (L P.card),(rm.span hh).covered,rm.min]
lemma step_int (rm : Room P F H) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0) (p : Place F.K) :
    (ord p (principal (rm.integer s)) : ℤ) =
      step F (rm.common s) p + step F (vec s) p := by
  have hm : (rm.common s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rm.common_pos hs).ne'
  rw [Room.integer,← reprZ_ord (whole_in (whole_vec rm hs)) (mul_ne_zero hm hn)]
  exact step_mul (by simp) (vec_in rm hs) hm hn _
lemma intact (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) :
    step F (vec s) p₀ = ↑(ord p₀ (carrierI F (rm.clearedVec s)).val) := by
  have hu : rm.common s < prime p₀ := by
    have ht := (rm.common_le hs).trans ((exp_le_exp.mpr (by linarith [rm.min] : 2*H ≤ 3*H)))
    exact_mod_cast ht.trans_lt (rm.high_unit hy hp)
  rw [carrierI_val (whole_in (whole_vec rm hs))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)]
  change _ = (ord p₀ (principal (rm.integer s)) : ℤ)
  rw [step_int rm hs hn,nat_unit (rm.common_pos hs) hu,zero_add]
lemma step_nonneg (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) : 0 ≤ step F (vec s) p₀ := by
  rw [intact rm hy hs hn hp]; omega
lemma forced_zero (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) (ht : Pass F S₀ s) (hi : p₀ ∈ S₀) :
    step F (vec s) p₀ = 0 := by
  have hl : ¬1 ≤ step F (vec s) p₀ := fun h => ht _ hi (Or.inr h)
  have := step_nonneg rm hy hs hn hp
  omega
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {p: ℂ} {s: Segment} {H X Y K: ℝ} {m: ℕ} {F: StableField}
variable {h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
variable {s': Segment}
def tall (P : Finset ℂ) (F : StableField) (s : Segment) (p : Place F.K) :=
  if limit (L P.card) < log (primeSize p) then (step F (vec s) p).toNat else 0
def shade (P : Finset ℂ) (F : StableField) (s : Segment) :=
  (lengthOf s,tall P F s)
lemma tall_small (sc : Scale P H X Y Z) (h : Good rm X Y Z s) (p : Place F.K) :
    tall P F s p ≤ 2000000 := by
  unfold tall
  split_ifs with hp
  · rw [intact rm sc.high h.mem h.ne (sc.log_cap.trans_lt hp),Int.toNat_natCast]
    have hl := (ord_log_le (carrierI F (rm.clearedVec s)) p).trans
      (wide_size rm sc.ample h.mem h.ne)
    have hn : 0 < L P.card := L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
    change L P.card / 1000000 < _ at hp
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_of_mul_le_mul_right _ (by linarith : 0 < log (primeSize p))
    linarith
  exact Nat.zero_le _
def primeList (rm : Room P F H) (s : Segment) :=
  barred F (large (carrierI F (rm.clearedVec s)) (limit (L P.card)))
lemma list_size (hh : Ample P H) (h : Good rm X Y Z s) :
    (primeList rm s).card ≤ 4000000 := by
  have hn : 0 < L P.card := L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
  refine (barred_size _).trans (Nat.mul_le_mul_left 2 (card_large (m:=2000000) ?_ ?_))
  · unfold limit; positivity
  unfold limit; push_cast; linarith [wide_size rm hh h.mem h.ne]
lemma large_of_step (hy : High H Y) (h : Good rm X Y Z s)
    (hp : Y < log (primeSize p₀)) (hh : limit (L P.card) < log (primeSize p₀))
    (hi : 1 ≤ step F (vec s) p₀) :
    p₀ ∈ large (carrierI F (rm.clearedVec s)) (limit (L P.card)) := by
  rw [intact rm hy h.mem h.ne hp] at hi
  refine mem_large.mpr ⟨hh,?_⟩
  simpa only [pow_one] using
    (ord_ge p₀ (nonZeroDivisors.ne_zero (carrierI F (rm.clearedVec s)).property) (m:=1)).mp
      (by exact_mod_cast hi)
set_option maxHeartbeats 1600000 in
lemma tall_support (sc : Scale P H X Y Z) (hr : Nonreal F)
    (h : Good rm X Y Z s) (h' : Good rm X Y Z s') (he : lengthOf s = lengthOf s')
    (hn : p₀ ∉ primeList rm s') : tall P F s p₀ = 0 := by
  unfold tall
  split_ifs with hp
  · have hv := sc.log_cap.trans_lt hp
    have hp' : limit (L P.card) < log (primeSize (F.mirror.act p₀)) := by
      rwa [F.mirror.size]
    have hv' := sc.log_cap.trans_lt hp'
    have ht := by_length rm hr (good_length h h' he) p₀
    change step F (vec s) p₀ + step F (vec s) (F.mirror.act p₀) =
      step F (vec s') p₀ + step F (vec s') (F.mirror.act p₀) at ht
    have hm := step_nonneg rm sc.high h.mem h.ne hv'
    by_contra hx
    apply hn
    apply mem_union.mpr
    by_cases hl : 1 ≤ step F (vec s') p₀
    · exact Or.inl (large_of_step sc.high h' hv hp hl)
    exact Or.inr (mem_image.mpr ⟨_,large_of_step sc.high h' hv' hp' (by omega),F.mirror.inv _⟩)
  rfl
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P A B: Finset ℂ} {D: Finset Segment} {x y z: ℂ} {s: Segment} {H X Y K: ℝ} {m n: ℕ} {F: StableField} {ι: Type} [Fintype ι] [DecidableEq ι] {β: ι → ℂ}
variable {w: ℂ} {h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
lemma count_words {α β : Type} [DecidableEq α] [DecidableEq β] {A : Finset α}
    (B : Finset β) {w : α → β → ℕ} (m : ℕ) (n : ℕ)
    (hc : B.card ≤ n) (hw : ∀ x ∈ A, ∀ y, w x y ≤ m)
    (hz : ∀ x ∈ A, ∀ y ∉ B, w x y = 0) :
    ((A.image w).card:ℝ) ≤ ((m:ℝ)+1)^n := by
  let f (x : α) (y : B) : Fin (m+1) := ⟨min (w x y.val) m,by omega⟩
  have hi : (A.image w).card ≤ (A.image f).card := by
    apply Classes.image_refine
    intro x hx z hz' he
    funext y
    by_cases hy : y ∈ B
    · have h := congrArg Fin.val (congrFun he ⟨y,hy⟩)
      simpa only [f,min_eq_left (hw _ hx y),min_eq_left (hw _ hz' y)] using h
    rw [hz _ hx _ hy,hz _ hz' _ hy]
  refine (Nat.cast_le.mpr (hi.trans (card_le_univ _))).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  push_cast
  exact pow_le_pow_right₀ (by simp) hc
def shadeCost : ℝ := (2000000+1 : ℝ)^4000000
lemma shade_pos : 0 < shadeCost := by unfold shadeCost; positivity
lemma shade_count (sc : Scale P H X Y Z) (hr : Nonreal F)
    (hd : ∀ s ∈ D, Good rm X Y Z s) :
    ((D.image (shade P F)).card:ℝ) ≤ distinctDistances P * shadeCost := by
  refine image_by _ (f:=lengthOf) ?_ shade_pos.le ?_
  · exact Nat.cast_le.mpr (card_le_card (image_mono lengthOf (show D ⊆ P.offDiag from fun s hs => (hd s hs).off)))
  intro B hb he
  obtain rfl|⟨s,hs⟩ := B.eq_empty_or_nonempty
  · simpa using shade_pos.le
  have hi : (B.image (shade P F)).card ≤ (B.image (tall P F)).card :=
    Classes.image_refine fun _ hx _ hy ht => Prod.ext (he _ hx _ hy) ht
  refine (Nat.cast_le.mpr hi).trans ?_
  apply count_words (primeList rm s) 2000000 4000000 (list_size sc.ample (hd _ (hb hs)))
  · exact fun _ h => tall_small sc (hd _ (hb h))
  exact fun _ h _ hn => tall_support sc hr (hd _ (hb h)) (hd _ (hb hs)) (he _ h _ hs) hn
lemma chosen_iff : s ∈ chosen rm S₀ X Y Z ↔ Good rm X Y Z s ∧ Pass F S₀ s := by
  rw [chosen,pass,kept,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.mem,h.2⟩,h.1⟩⟩
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {s: Segment} {H X Y K: ℝ} {F: StableField}
variable {h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K} {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
variable {s': Segment}
set_option maxHeartbeats 1600000 in
lemma high_match (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (h : s ∈ chosen rm S₀ X Y Z) (h' : s' ∈ chosen rm S₀ X Y Z)
    (he : shade P F s = shade P F s') (hp : Y < log (primeSize p₀)) :
    step F (vec s) p₀ = step F (vec s') p₀ := by
  obtain ⟨h,hs⟩ := chosen_iff.mp h
  obtain ⟨h',hs'⟩ := chosen_iff.mp h'
  by_cases hb : limit (L P.card) < log (primeSize p₀)
  · have hl : tall P F s p₀ = tall P F s' p₀ := congrFun (congrArg Prod.snd he) _
    rw [tall,if_pos hb,tall,if_pos hb] at hl
    have ha := step_nonneg rm sc.high h.mem h.ne hp
    have ha' := step_nonneg rm sc.high h'.mem h'.ne hp
    omega
  have hg := by_length rm hr (good_length h h' (congrArg Prod.fst he)) p₀
  change step F (vec s) p₀ + step F (vec s) (F.mirror.act p₀) =
    step F (vec s') p₀ + step F (vec s') (F.mirror.act p₀) at hg
  by_cases hf : F.mirror.act p₀ = p₀
  · rw [hf] at hg
    omega
  by_cases hm : p₀ ∈ S₀
  · rw [forced_zero rm sc.high h.mem h.ne hp hs hm,forced_zero rm sc.high h'.mem h'.ne hp hs' hm]
  have hi := ht.other (swap_iff.mpr ⟨hp,le_of_not_gt hb,hf⟩) hm
  have hv : Y < log (primeSize (F.mirror.act p₀)) := by rwa [F.mirror.size]
  rw [forced_zero rm sc.high h.mem h.ne hv hs hi,forced_zero rm sc.high h'.mem h'.ne hv hs' hi] at hg
  exact add_right_cancel hg
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U: Finset ℂ} {x y: ℂ} {s: Segment} {H X Y K: ℝ} {m: ℕ} {F: StableField}
variable {u v: ℂ} {a b h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
set_option maxHeartbeats 1600000 in
lemma flags_card (ha : 0 ≤ a) (h : ∀ u ∈ U, ∀ σ, |logs F u σ - b| ≤ a) :
    ((U.image (flags F)).card:ℝ) ≤ (2*(a+3)+1)^F.degree := by
  let m := ⌈a+2⌉₊
  let f (u : ℂ) (σ : F.K →+* ℂ) := flags F u σ - ⌊b⌋
  have hs : U.image f ⊆ sides (fun _ => m) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro σ
    apply mem_Icc.mpr
    have hb : a+2 ≤ (m:ℝ) := Nat.le_ceil _
    have he := abs_le.mp (h _ hu σ)
    have hh := Int.lt_floor_add_one (logs F u σ)
    have hl := Int.floor_le (logs F u σ)
    have h₁ := Int.floor_le b
    have h₂ := Int.lt_floor_add_one b
    unfold f flags
    exact_mod_cast (show -(m:ℝ) ≤ (⌊logs F u σ⌋:ℝ) - ⌊b⌋ ∧
      (⌊logs F u σ⌋:ℝ) - ⌊b⌋ ≤ m from ⟨by linarith,by linarith⟩)
  have hc : (U.image (flags F)).card ≤ (U.image f).card := by
    apply Classes.image_refine
    intro x _ y _ he
    funext σ
    exact sub_left_inj.mp (congrFun he σ)
  apply (Nat.cast_le.mpr (hc.trans (card_le_card hs))).trans
  rw [card_sides,prod_const,card_univ,NumberField.Embeddings.card]
  push_cast
  have ht : (m:ℝ) ≤ a+3 := by
    unfold m
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a+2 by positivity)]
  unfold StableField.degree at *
  gcongr
lemma log_vec (h : Good rm X Y Z s) (σ : F.K →+* ℂ) :
    log (radius F H (L P.card)) - X ≤ logs F (vec s) σ ∧
    logs F (vec s) σ ≤ log (radius F H (L P.card)) + 2 := by
  have hl : width P F H X < ‖σ (pick F (vec s))‖ :=
    lt_of_not_ge (fun he => h.spread ⟨σ,he⟩)
  have hu := picked (vec_bound rm h.mem) σ
  have hr : 0 < radius F H (L P.card) := exp_pos _
  have hp : 0 < width P F H X := mul_pos hr (exp_pos _)
  have ht := log_le_log hp hl.le
  have hq := log_le_log (hp.trans hl) hu
  rw [width,log_mul hr.ne' (exp_pos _).ne',log_exp] at ht
  rw [log_mul (by norm_num) hr.ne'] at hq
  unfold logs
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {Y K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {Λ: ℝ}
namespace Terminal
open Counting
-- PrimeAbundance
lemma half_range (hr : Range S₀ Λ Y) (ht : Half F S₀ T₀) : Range T₀ Λ Y :=
  hr.mono (by rw [ht.full]; exact subset_union_left)
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {t: ℂ} {X: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
namespace Terminal
open Counting
variable {θ: ℝ}
structure Conditions (P : Finset ℂ) (F : StableField) (θ : ℝ) where
  room : Room P F (exp (3*θ))
  many : 2 ≤ P.card
  space : exp (1000000000000*θ) ≤ L P.card
  few : ratio P ≤ 1
  deg : (F.degree:ℝ) ≤ θ^3
  nonreal : Nonreal F
lemma log_plus (hx : 0 ≤ X) : log (exp X+1) ≤ X+1 := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add]
  nlinarith [one_le_exp_iff.mpr hx,add_one_le_exp 1]
set_option maxHeartbeats 1600000 in
lemma scale_event :
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, exp (1000000000000*t) ≤ L P.card →
      Scale P (exp (3*t)) (exp (10*t)) (exp (100*t)) (exp (111*t)) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, 10000000 * exp (3*t)^4 ≤ exp (1000000000000*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have h₂ : ∀ᶠ t : ℝ in atTop, 100 * exp (3*t)^4 ≤ exp (100*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have h₃ : ∀ᶠ t : ℝ in atTop, 100 * exp (3*t)^2 ≤ exp (10*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have h₄ : ∀ᶠ t : ℝ in atTop, 1000000 * exp (100*t) + 32*(exp (111*t)+exp (100*t)) ≤
      exp (1000000000000*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have h₅ : ∀ᶠ t : ℝ in atTop,
      71*exp (3*t)^2 + 15*((12+8*(100*t+1))*exp (3*t)) + exp (10*t) ≤ exp (11*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h₁,h₂,h₃,h₄,h₅,eventually_ge_atTop 0] with t h₁ h₂ h₃ h₄ h₅ ht P hl
  have h₆ := exp_pos (111*t)
  have h₇ := exp_pos (100*t)
  refine ⟨h₁.trans hl,h₂,h₃,exp_le_exp.mpr (by linarith),
    by unfold limit; linarith,h₆,by linarith,?_,exp_le_exp.mpr (by linarith)⟩
  rw [← exp_sub,show 111*t-100*t = 11*t by ring]
  refine le_trans ?_ h₅
  have h₈ := log_plus (show 0 ≤ 100*t by positivity)
  gcongr
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
namespace Terminal
open Counting
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
lemma half_volume (ht : Half F S₀ T₀) : volume S₀ = 2*volume T₀ := by
  rw [ht.full,two_mul,← volume_mirror F T₀]
  conv_lhs => rw [volume,sum_union ht.separate]
  rw [volume_mirror]
  change volume T₀ + volume (T₀.image F.mirror.act) = _
  rw [volume_mirror]
def Main (P : Finset ℂ) (F : StableField) (θ : ℝ) :=
  swaps F (L P.card) (exp (100*θ))
lemma Conditions.npos (ctx : Conditions P F θ) : 0 < (P.card:ℝ) :=
  by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ctx.many
lemma Conditions.count (ctx : Conditions P F θ) :
    (distinctDistances P:ℝ)*√(L P.card) ≤ P.card := by
  simpa only [one_mul] using (div_le_iff₀ ctx.npos).mp ctx.few
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P V U: Finset ℂ} {D E: Finset Segment} {s: Segment} {H Y K: ℝ} {F: StableField}
variable {h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
namespace Orders
variable {w₁ r₁: ℝ}
-- ShortList
set_option maxHeartbeats 1600000 in
lemma upper_square (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hd : E ⊆ pass F S₀ P) (ho : E ⊆ P.offDiag)
    (hw : 2*passingRate S₀ ≤ w₁) (hr₁ : 0 < r₁) (he : r₁ ≤ exp (Y/3)) :
    Small.PairUpper P E w₁ r₁ := by
  have hp := omega_pos S₀
  have hw' : 0 ≤ w₁ := by linarith
  have hi : exp (-Y/3) * P.card ≤ (P.card:ℝ)/r₁ := by
    rw [neg_div,exp_neg,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hr₁ he
  have rect (U V : Finset ℂ) (hu : U ⊆ P) (hv : V ⊆ P) :
      ((kept F S₀ (U ×ˢ V)).card:ℝ) ≤
        w₁ * (U.card*V.card + P.card * (P.card/r₁)) := by
    refine (rm.rectangle hh hy hr hu hv).upper.trans ?_
    have hs : √(U.card:ℝ)*√(V.card:ℝ) ≤ P.card := by
      apply le_trans _ (Real.mul_self_sqrt (Nat.cast_nonneg P.card)).le
      gcongr
    apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
    have hh' := mul_le_mul hi hs (by positivity) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hh' hp.le,
      show 0 ≤ passingRate S₀ * U.card * V.card by positivity,
      show 0 ≤ passingRate S₀ * P.card * (P.card/r₁) by positivity]
  refine ⟨hw',hr₁,ho,?_,?_⟩
  · intro U hu D hD hu'
    have hs : D ⊆ pass F S₀ U := fun _ hc =>
      mem_pass.mpr ⟨hu' hc,(mem_pass.mp (hd (hD hc))).2⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    apply (rm.plain hh hy hr hu).upper.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)) (by positivity))
    have hb := mul_le_mul_of_nonneg_right hi (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) U.card))
    linarith [show 0 ≤ passingRate S₀ * U.card^2 by positivity,
      show 0 ≤ passingRate S₀ * U.card * (P.card/r₁) by positivity]
  · intro U hu D hD hu'
    have hs : D ⊆ kept F S₀ (U ×ˢ P) ∪ kept F S₀ (P ×ˢ U) := by
      intro s hs
      obtain ⟨ht,hp⟩ := mem_pass.mp (hd (hD hs))
      rcases hu' _ hs with h | h
      · exact mem_union_left _ (mem_kept.mpr ⟨mem_product.mpr ⟨h,(mem_product.mp ht).2⟩,hp⟩)
      · exact mem_union_right _ (mem_kept.mpr ⟨mem_product.mpr ⟨(mem_product.mp ht).1,h⟩,hp⟩)
    apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
    rw [Nat.cast_add]
    linarith [rect U P hu (Subset.refl _),rect P U (Subset.refl _) hu]
lemma lift_cutoff (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hd : E ⊆ pass F S₀ P) (ho : E ⊆ P.offDiag)
    (hz : 1 ≤ Z) (hr₁ : 0 < r₁) (he : r₁ ≤ exp (Z*Y/3)) :
    Small.PairUpper P E (2*exp 13*Z*passingRate S₀) r₁ := by
  have hy' : 0 < Y := by linarith [hy.lower rm.min]
  have hl := le_mul_of_one_le_left hy'.le hz
  refine upper_square rm hh (hy.mono hl) (above_range hr _)
    (hd.trans (kept_mono (filter_subset _ _) (Subset.refl _))) ho ?_ hr₁ he
  have hb := raise_bound (rm.interval hy hr) hl
  rw [mul_div_cancel_right₀ _ hy'.ne'] at hb
  linarith
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U B: Finset ℂ} {D: Finset Segment} {g: Motion} {x y p z: ℂ} {s: Segment} {H N X Y K: ℝ} {F: StableField} {ι: Type} [Fintype ι] [DecidableEq ι] {β: ι → ℂ}
variable {u v γ: ℂ} {a b h Z: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {p₀: Place F.K}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
variable {s': Segment}
namespace Orders
lemma determined_card {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {U : Finset α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ U, ∀ y ∈ U, f x = f y → g x = g y)
    (hn : ((U.image f).card:ℝ) ≤ N) : ((U.image g).card:ℝ) ≤ N := by
  rw [← mul_one N]
  refine image_by g hn zero_le_one fun B hb hh => ?_
  apply Nat.cast_le_one.mpr
  refine card_le_one.mpr ?_
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact h _ (hb hx) _ (hb hy) (hh _ hx _ hy)
def points (rm : Room P F H) : Realization P F :=
  ⟨1,0,one_ne_zero,fun x hx => by simpa only [one_mul,add_zero] using rm.field hx⟩
def reader (rm : Room P F H) := Axis.original (points rm) false
lemma reader_eq (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    (reader rm).delta s = pick F (vec s) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have he : ((reader rm).delta s : ℂ) = vec s := by
    simpa [reader,Axis.original,points,Spin.twist,vec,Axis.delta] using
      (reader rm).sub _ hy _ hx
  rw [← he,pick_coe]
lemma reader_rate (rm : Room P F H) (hs : s ∈ P ×ˢ P) (p : Place F.K) :
    FinitePlace.val p ((reader rm).delta s) = rates F (vec s) p := by
  rw [reader_eq rm hs]; rfl
set_option maxHeartbeats 1600000 in
lemma order_bounds (hs : Good rm X Y Z s) (hp : log (primeSize p₀) ≤ Y) :
    -(4*H^2) ≤ (step F (vec s) p₀:ℝ) ∧ (step F (vec s) p₀:ℝ) ≤ 2*Z := by
  have hi := (ord_log_le (low rm Y s) p₀).trans hs.small
  rw [low,part_ord,if_pos hp] at hi
  have hu : (ord p₀ (principal (rm.integer s)):ℝ) ≤ 2*Z := by
    linarith [mul_le_mul_of_nonneg_left (log_prime p₀)
      (Nat.cast_nonneg (α:=ℝ) (ord p₀ (principal (rm.integer s))))]
  have he := congrArg (fun z : ℤ => (z:ℝ)) (step_int rm hs.mem hs.ne p₀)
  push_cast at he
  have hw := (whole_const F (rm.common s)).mono (rm.common_le hs.mem)
  have hn : (rm.common s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rm.common_pos hs.mem).ne'
  have h₀ : (0:ℝ) ≤ step F (rm.common s) p₀ := by
    exact_mod_cast step_ge (whole_in hw) hn p₀
  have hl := step_upper hw hn p₀
  rw [log_exp] at hl
  have hd := mul_le_mul_of_nonneg_right rm.dim rm.lower.le
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (ord p₀ (principal (rm.integer s)))]
lemma integer_count {α : Type*} {U : Finset α} {f : α → ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∈ U, -a ≤ (f x:ℝ) ∧ (f x:ℝ) ≤ b) :
    ((U.image f).card:ℝ) ≤ a+b+1 := by
  have hs : U.image f ⊆ Icc (-⌊a⌋) ⌊b⌋ := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rw [mem_Icc,neg_le,Int.le_floor,Int.cast_neg,Int.le_floor]
    exact ⟨neg_le.mp (h x hx).1,(h x hx).2⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by
    linarith [Int.floor_nonneg.mpr ha,Int.floor_nonneg.mpr hb])]
  push_cast
  linarith [Int.floor_le a,Int.floor_le b]
lemma reader_count (hd : ∀ s ∈ D, Good rm X Y Z s) (hz : 0 ≤ Z)
    (hp : log (primeSize p₀) ≤ Y) :
    ((D.image (fun s => FinitePlace.val p₀ ((reader rm).delta s))).card:ℝ) ≤
      4*H^2+2*Z+1 := by
  refine determined_card ?_ (integer_count (f:=fun s => step F (vec s) p₀)
    (by positivity) (by positivity) (fun _ hs => order_bounds (hd _ hs) hp))
  intro s hs s' hs' he
  have h := hd _ hs
  have h' := hd _ hs'
  rw [reader_rate rm h.mem,reader_rate rm h'.mem]
  exact (step_iff (vec_in rm h.mem) (vec_in rm h'.mem) h.ne h'.ne).mp he
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {p: ℂ} {s: Segment} {H K: ℝ} {F: StableField}
variable {a h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)}
variable {rm: Room P F H}
namespace Terminal
open Counting
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Orders
variable {Aₛ: Finset (Place F.K)}
abbrev clean (ctx : Conditions P F θ) (S₀ : Finset (Place F.K)) :=
  chosen ctx.room S₀ (exp (10*θ)) (exp (100*θ)) (exp (111*θ))
abbrev listAt (rm : Room P F H) (I : Finset (Place F.K)) :=
  Erdos89.Classes.valuations (reader rm) id I
abbrev floorPrimes (F : StableField) (θ : ℝ) := Terminal.below F.K (exp (100*θ))
lemma clean_off (ctx : Conditions P F θ) (S₀ : Finset (Place F.K)) :
    clean ctx S₀ ⊆ P.offDiag := fun _ h => (chosen_iff.mp h).1.off
lemma clean_pass (ctx : Conditions P F θ) (S₀ : Finset (Place F.K)) :
    clean ctx S₀ ⊆ pass F S₀ P := filter_subset _ _
lemma read_limit :
    ∀ᶠ θ : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (ctx : Conditions P F θ)
      (S₀ : Finset (Place F.K)) (p : Place F.K), p ∈ floorPrimes F θ →
      (((clean ctx S₀).image (fun s => FinitePlace.val p ((reader ctx.room).delta s))).card:ℝ) ≤
        exp (120*θ) := by
  have hl : ∀ᶠ θ : ℝ in atTop, 4*exp (3*θ)^2+2*exp (111*θ)+1 ≤ exp (120*θ) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hl] with θ h P F ctx S₀ p hp
  exact (reader_count (rm:=ctx.room) (fun _ hs => (chosen_iff.mp hs).1)
    (exp_pos _).le (below_iff.mp hp)).trans h
lemma few_primes (ctx : Conditions P F θ)
    (hi : ∀ p ∈ Aₛ, (prime p:ℝ) ≤ exp a) :
    (Aₛ.card:ℝ) ≤ (exp a + 1) * θ^3 :=
  (Small.small_size (Levels.multiplicity Aₛ) (by positivity) hi (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left ctx.deg (by positivity))
lemma initial_upper (sc : Scale P (exp (3*θ)) (exp (10*θ)) (exp (100*θ)) (exp (111*θ)))
    (ctx : Conditions P F θ) (hh : Half F (Main P F θ) S₀) :
    Small.PairUpper P (clean ctx S₀) (2*passingRate S₀) (exp (exp (100*θ)/3)) :=
  upper_square ctx.room sc.ample sc.high (half_range (swap_range _ _ _) hh)
    (clean_pass ..) (clean_off ..) le_rfl (exp_pos _) le_rfl
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {t: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
namespace Terminal
open Counting
namespace Orders
open Erdos89.Classes
-- DisplacementList
abbrev highCost (t : ℝ) := big 110 t
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {p t: ℂ} {K: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
namespace Wide
open Growth Initial
namespace Terminal
open Counting
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Orders
variable {Aₛ: Finset (Place F.K)}
open Erdos89.Classes
lemma primes_cap :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (_ctx : Conditions P F t)
      (Aₛ : Finset (Place F.K)), Aₛ ⊆ floorPrimes F t →
        (Aₛ.card:ℝ) ≤ big 200 t ∧ ∀ p ∈ Aₛ, (prime p:ℝ) ≤ big 100 t := by
  have h : ∀ᶠ t : ℝ in atTop, (big 100 t + 1)*t^3 ≤ big 200 t := by ((first | apply Erdos89.Rotation.High.le | apply Erdos89.Rotation.High.div_ceil | apply Erdos89.Rotation.High.division | apply Erdos89.Rotation.High.times); with_reducible ((repeat' first | (apply Erdos89.Rotation.high_use; assumption) | apply Erdos89.Rotation.High.grow | apply Erdos89.Rotation.High.pow | apply Erdos89.Rotation.High.mul | apply Erdos89.Rotation.High.add | apply Erdos89.Rotation.High.ceil | apply Erdos89.Rotation.High.npow | apply Erdos89.Rotation.High.exp' | apply Erdos89.Rotation.High.simple); all_goals (try push_cast); all_goals (repeat' first | (apply Erdos89.Rotation.rate_use; assumption) | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  filter_upwards [h] with t ht P F ctx Aₛ hs
  have h' : ∀ p ∈ Aₛ, (prime p:ℝ) ≤ big 100 t :=
    fun p hp => (rat_size p).trans
      ((log_le_iff_le_exp (primeSize_pos p)).mp (below_iff.mp (hs hp)))
  exact ⟨(few_primes ctx h').trans ht,h'⟩
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {t: ℂ} {K: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
namespace Terminal
open Counting
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Orders
open Erdos89.Classes
abbrev fee (t : ℝ) := 2*exp 13*exp (20*t)
lemma raised_upper :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} (ctx : Conditions P F t)
      {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      Small.PairUpper P (clean ctx S₀) (fee t*passingRate S₀) (highCost t) := by
  have he : ∀ᶠ t : ℝ in atTop, 3*exp (110*t) ≤ exp (120*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [scale_event,he,eventually_ge_atTop (0:ℝ)] with t sc ht hp P F ctx S₀ hh
  have h := sc P ctx.space
  refine lift_cutoff ctx.room h.ample h.high (half_range (swap_range _ _ _) hh)
    (clean_pass ..) (clean_off ..) (one_le_exp_iff.mpr
      (by positivity : 0 ≤ 20*t)) (big_pos' ..) ?_
  rw [highCost,big,exp_le_exp,← exp_add,show 20*t+100*t = 120*t by ring]
  linarith
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U A: Finset ℂ} {D: Finset Segment} {x t z: ℂ} {K: ℝ} {F: StableField}
variable {b d e h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
namespace Terminal
open Counting
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Orders
open Erdos89.Classes
set_option maxHeartbeats 1600000 in
lemma low_list [Fact Erdos89.ListBound] (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (ctx : Conditions P F t) {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      ∃ D ⊆ clean ctx S₀, (((clean ctx S₀) \ D).card:ℝ) ≤ exp (-d*t)*passingRate S₀*P.card^2 ∧
        PerLength D (listAt ctx.room (floorPrimes F t)) (big b t) := by
  obtain ⟨d,hd,hl⟩ := (Fact.out : Erdos89.ListBound) b hb
  refine ⟨d,hd,?_⟩
  filter_upwards [hl,scale_event,raised_upper,primes_cap,read_limit]
    with t h hsc hr hpr hread P F ctx S₀ hh
  have hn : ∃ z ∈ F.K, conj z ≠ z := by
    by_contra! e
    apply ctx.nonreal
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext (e x x.2)
  have hp := h P F.K ⟨F.stable,hn,ctx.deg,ctx.many,ctx.space,ctx.few,ctx.room.disc,
    fun x hx => ⟨ctx.room.den x,ctx.room.pos x hx,ctx.room.den_le x hx,ctx.room.ok x hx⟩,
    ctx.room.cap⟩
  have hp₁ := initial_upper (hsc P ctx.space) ctx hh
  have hp₂ := hr ctx hh
  obtain ⟨hI,hi⟩ := hpr ctx (floorPrimes F t) (Subset.refl _)
  exact hp _ (clean_off ctx S₀) _ (omega_pos S₀)
    (fun U hu A ha => ⟨hp₁.square U hu A ha,hp₁.row U hu A ha⟩)
    (fun U hu A ha => ⟨hp₂.square U hu A ha,hp₂.row U hu A ha⟩)
    (floorPrimes F t) hI hi (fun _ h => hread ctx S₀ _ h)
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P V B: Finset ℂ} {D E: Finset Segment} {x p z: ℂ} {s: Segment} {H X Y K: ℝ} {r: ℕ} {F: StableField}
variable {u v: ℂ} {b h Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
open Counting
variable {s': Segment}
namespace Orders
def unitPrice (F : StableField) (X : ℝ) :=
  (2*(X+2+3)+1)^F.degree * (2*exp 1+1)^F.degree
lemma units (h : ∀ s ∈ D, Good rm X Y Z s) (hx : 0 ≤ X)
    (he : ∀ s ∈ D, ∀ s' ∈ D, rates F (vec s) = rates F (vec s')) :
    ((D.image vec).card:ℝ) ≤ unitPrice F X := by
  have hl : ∀ u ∈ D.image vec, ∀ σ, |logs F u σ - log (radius F H (L P.card))| ≤ X+2 := by
    intro u hu σ
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨h₁,h₂⟩ := log_vec (h s hs) σ
    rw [abs_le]
    constructor <;> linarith
  refine count_by (fun x h => mem_image_of_mem (Rotation.flags F) h)
    (flags_card (by positivity) hl) (by positivity) ?_
  intro V hv hf
  refine order_flag_size ?_ ?_ hf
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (hv hx)
    exact ⟨vec_in rm (h _ hs).mem,(h _ hs).ne⟩
  · intro u hu v hv'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (hv hu)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hv hv')
    exact he _ hs _ hz
lemma equal_rates (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (h : s ∈ chosen rm S₀ X Y Z) (h' : s' ∈ chosen rm S₀ X Y Z)
    (he : shade P F s = shade P F s')
    (hi : listAt rm (Terminal.below F.K Y) s = listAt rm (Terminal.below F.K Y) s') :
    rates F (vec s) = rates F (vec s') := by
  have h₁ := (chosen_iff.mp h).1
  have h₂ := (chosen_iff.mp h').1
  funext p
  rcases le_or_gt (log (primeSize p)) Y with hp|hp
  · rw [← reader_rate rm h₁.mem,← reader_rate rm h₂.mem]
    exact congrFun hi ⟨p,below_iff.mpr hp⟩
  exact (step_iff (vec_in rm h₁.mem) (vec_in rm h₂.mem) h₁.ne h₂.ne).mp
    (high_match sc hr ht h h' he hp)
set_option maxHeartbeats 1600000 in
lemma count_vectors (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀) (hd : D ⊆ chosen rm S₀ X Y Z)
    (hb : 0 ≤ b) (hl : Erdos89.Classes.PerLength D (listAt rm (Terminal.below F.K Y)) b) :
    ((D.image vec).card:ℝ) ≤ (distinctDistances P:ℝ)*shadeCost*(b*unitPrice F X) := by
  have h : ∀ s ∈ D, Good rm X Y Z s := fun s hs => (chosen_iff.mp (hd hs)).1
  have hx := (by nlinarith [sc.enough] : 0 ≤ X)
  have hu : 0 ≤ unitPrice F X := by unfold unitPrice; positivity
  refine image_by vec (shade_count sc hr h) (by positivity) fun B hB he => ?_
  rcases B.eq_empty_or_nonempty with h' | ⟨r,hr'⟩
  · rw [h',image_empty,card_empty,Nat.cast_zero]
    positivity
  have hb' := hl B hB (lengthOf r) (fun s hs => congrArg Prod.fst (he s hs r hr'))
  refine image_by vec hb' hu fun E hE hi => units (fun _ hs => h _ (hB (hE hs))) hx ?_
  intro s hs s' hs'
  exact equal_rates sc hr ht (hd (hB (hE hs))) (hd (hB (hE hs')))
    (he _ (hE hs) _ (hE hs')) (hi _ hs _ hs')
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P: Finset ℂ} {D: Finset Segment} {t: ℂ} {K: ℝ} {n: ℕ} {F: StableField}
variable {b d e h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Descent Erdos89.FinitePlace
variable {S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
namespace Terminal
open Counting
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Orders
lemma distance_factor (ctx : Conditions P F θ) (ht : 1 ≤ θ)
    (sc : Scale P (exp (3*θ)) (exp (10*θ)) (exp (100*θ)) (exp (111*θ)))
    (hh : Half F (Main P F θ) S₀) :
    (distinctDistances P:ℝ) ≤ passingRate S₀*P.card := by
  have hn := L_pos (by have := ctx.many; omega : 1 ≤ P.card)
  have hl : exp (100*θ) ≤ L P.card := sc.log_cap.trans (by unfold limit; linarith)
  have h := half_density (ctx.room.interval sc.high (swap_range F (L P.card) _)) hl hh
  rw [log_exp] at h
  have hw : 1 ≤ passingRate S₀ * √(L P.card) := (one_le_exp_iff.mpr (by linarith)).trans h
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hn)
  linarith [ctx.count,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) P.card)]
lemma vectors_event (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ t^3 →
      shadeCost * (big (b/2) t*unitPrice F (exp (10*t))) ≤ big b t := by
  have hr : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (b/2*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have hs : ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ exp (b/2*t) →
      shadeCost * (big (b/2) t*((2*(exp (10*t)+2+3)+1)^n * (2*exp 1+1)^n)) ≤ big b t := by
    apply uniform_nat (by positivity)
    intro f hf
    ((first | apply Erdos89.Rotation.High.le | apply Erdos89.Rotation.High.div_ceil | apply Erdos89.Rotation.High.division | apply Erdos89.Rotation.High.times); with_reducible ((repeat' first | (apply Erdos89.Rotation.high_use; assumption) | apply Erdos89.Rotation.High.grow | apply Erdos89.Rotation.High.pow | apply Erdos89.Rotation.High.mul | apply Erdos89.Rotation.High.add | apply Erdos89.Rotation.High.ceil | apply Erdos89.Rotation.High.npow | apply Erdos89.Rotation.High.exp' | apply Erdos89.Rotation.High.simple); all_goals (try push_cast); all_goals (repeat' first | (apply Erdos89.Rotation.rate_use; assumption) | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
    exact hb
  filter_upwards [hr,hs] with t h ht F hd
  exact ht _ (hd.trans h)
set_option maxHeartbeats 1600000 in
lemma edge_list [Fact Erdos89.ListBound] (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}
      (_ctx : Conditions P F t) {S₀ : Finset (Place F.K)}, Half F (Main P F t) S₀ →
      ∃ D ⊆ pass F S₀ P, ((pass F S₀ P \ D).card:ℝ) ≤ exp (-d*t)*passingRate S₀*P.card^2 ∧
        ((D.image vec).card:ℝ) ≤ passingRate S₀*P.card*big b t := by
  obtain ⟨e,he,hlist⟩ := low_list (show 0 < b/2 by positivity)
  let d := min 10 (e/2)
  have h : ∀ᶠ t : ℝ in atTop, exp (-100*t)+exp (-e*t) ≤ exp (-d*t) := by
    have : d ≤ e/2 := min_le_right _ _
    have : d ≤ 10 := min_le_left _ _
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
    constructor <;> linarith
  have hne : ∀ᶠ t : ℝ in atTop, 500*t ≤ exp (10*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [hlist,scale_event,h,hne,vectors_event hb,eventually_ge_atTop (1:ℝ)]
    with t hl sc h hne hv ht P F ctx S₀ hh
  have sc := sc P ctx.space
  obtain ⟨D,hD,h₁,h₂⟩ := hl ctx hh
  have hw := omega_pos S₀
  refine ⟨D,hD.trans (clean_pass ..),?_,?_⟩
  · have hc := cleanup ctx.room sc (half_range (swap_range _ _ _) hh)
    have he := Levels.loss_inter hc (Subset.refl _) h₁
    rw [inter_eq_right.mpr hD] at he
    have hr : exp (-exp (10*t)/5) ≤ exp (-100*t) := exp_le_exp.mpr (by linarith)
    refine he.trans ?_
    linarith [mul_le_mul_of_nonneg_right (hr.trans (show exp (-100*t) ≤ exp (-d*t)-exp (-e*t)
      by linarith)) (show 0 ≤ passingRate S₀*P.card^2 by positivity)]
  · have he := count_vectors sc ctx.nonreal hh hD (big_pos' ..).le h₂
    rw [mul_assoc (distinctDistances P:ℝ)] at he
    have := shade_pos
    apply he.trans
    refine mul_le_mul (distance_factor ctx ht sc hh) (hv F ctx.deg) ?_ (by positivity)
    unfold unitPrice big
    positivity
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U: Finset ℂ} {D E: Finset Segment} {t z: ℂ} {s: Segment} {K: ℝ} {F: StableField}
variable {v: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {ω: ℝ}
namespace Terminal
open Counting
namespace Orders
variable {E₁ E₂: Finset Segment} {B₀: Finset (Segment × ℂ)}
-- BoxDifference
def light (P : Finset ℂ) (E : Finset Segment) (ω : ℝ) :=
  P.filter fun z => freq E Prod.snd z ≤ 8*ω*P.card
lemma light_large (hw : 0 < ω) (hn : 0 < P.card)
    (he : (E.card:ℝ) ≤ 1.1*ω*P.card^2) :
    ((P \ light P E ω).card:ℝ) ≤ P.card/4 := by
  have hl (z) (hz : z ∈ P \ light P E ω) : 8*ω*P.card ≤ freq E Prod.snd z :=
    le_of_not_ge fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 8*ω*P.card)
  linarith [Levels.labels_lower hl,show 0 ≤ ω*P.card^2 by positivity]
lemma middle_size (hw : 0 < ω) (hn : 0 < P.card)
    (he : (E₁.card:ℝ) ≤ 1.1*ω*P.card^2) (he' : (E₂.card:ℝ) ≤ 1.1*ω*P.card^2) :
    (P.card:ℝ)/2 ≤ (light P E₁ ω ∩ light P E₂ ω).card := by
  have h := Levels.loss_inter (light_large hw hn he)
    (filter_subset _ _) (light_large hw hn he')
  have ht : light P E₁ ω ∩ light P E₂ ω ⊆ P := inter_subset_left.trans (filter_subset _ _)
  have hs : ((P \ (light P E₁ ω ∩ light P E₂ ω)).card:ℝ) +
      (light P E₁ ω ∩ light P E₂ ω).card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ht
  linarith
def joints (D : Finset Segment) (U : Finset ℂ) (F : StableField)
    (S₀ T₀ : Finset (Place F.K)) :=
  (D ×ˢ U).filter fun t => Pass F S₀ (t.1.1,t.2) ∧ Pass F T₀ (t.1.2,t.2)
lemma joints_count :
    ((joints D U F S₀ T₀).card:ℝ) =
      ∑ s ∈ D, ((Room.centers F S₀ T₀ U s).card:ℝ) := by
  unfold joints Room.centers
  rw [← sum_boole,sum_product]
  exact sum_congr rfl fun _ _ => sum_boole _ _
lemma joint_first (hB : B₀ ⊆ joints D U F S₀ T₀) (hd : D ⊆ P ×ˢ P) (hu : U ⊆ P)
    {v : Segment × ℂ} (hv : v ∈ B₀) :
    (v.1.1,v.2) ∈ pass F S₀ P ∧ (v.1.2,v.2) ∈ pass F T₀ P := by
  obtain ⟨h,hh,hh'⟩ := mem_filter.mp (hB hv)
  obtain ⟨hs,hz⟩ := mem_product.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp (hd hs)
  exact ⟨mem_pass.mpr ⟨mem_product.mpr ⟨hx,hu hz⟩,hh⟩,mem_pass.mpr ⟨mem_product.mpr ⟨hy,hu hz⟩,hh'⟩⟩
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U A: Finset ℂ} {D: Finset Segment} {g: Motion} {x y t z: ℂ} {s: Segment} {X K: ℝ} {r: ℕ} {F: StableField}
variable {u: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {ω: ℝ}
namespace Terminal
open Counting
namespace Orders
variable {D₁ D₂ E₁ E₂: Finset Segment} {B₀: Finset (Segment × ℂ)}
lemma discard_leg (f g : Segment × ℂ → Segment) (hw : 0 < ω)
    (he : (E₁.card:ℝ) ≤ K) (hf : ∀ x ∈ B₀, f x ∈ E₁)
    (hg : ∀ x ∈ B₀, g x ∈ E₂)
    (hl : ∀ x ∈ B₀, (g x).2 ∈ light P E₂ ω)
    (hi : ∀ x y, f x = f y → (g x).2 = (g y).2)
    (hin : ∀ x y, f x = f y → g x = g y → x = y) :
    (B₀.card:ℝ) ≤ K*(8*ω*P.card) := by
  refine count_by hf he (by positivity) fun A ha hA => ?_
  rcases A.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  apply le_trans _ (mem_filter.mp (hl _ (ha hz))).2
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn g (fun x hx =>
    mem_filter.mpr ⟨hg _ (ha hx),hi _ _ (hA _ hx _ hz)⟩)
    (fun x hx y hy h => hin _ _ (hA _ hx _ hy) h)
set_option maxHeartbeats 1600000 in
lemma missed_triples (hw : 0 < ω) (hd : D ⊆ P ×ˢ P)
    (hu : U ⊆ light P (pass F S₀ P) ω ∩ light P (pass F T₀ P) ω)
    (h₁ : ((pass F S₀ P \ D₁).card:ℝ) ≤ K)
    (h₂ : ((pass F T₀ P \ D₂).card:ℝ) ≤ K)
    (hb : B₀ ⊆ joints D U F S₀ T₀)
    (hh : ∀ t ∈ B₀, (t.1.1,t.2) ∉ D₁ ∨ (t.1.2,t.2) ∉ D₂) :
    (B₀.card:ℝ) ≤ K*(8*ω*P.card)+K*(8*ω*P.card) := by
  let f (t : Segment × ℂ) := (t.1.1,t.2)
  let g (t : Segment × ℂ) := (t.1.2,t.2)
  have hU : U ⊆ P := hu.trans (inter_subset_left.trans (filter_subset _ _))
  have h (t : Segment × ℂ) (ht : t ∈ B₀) := joint_first hb hd hU ht
  have hl (t : Segment × ℂ) (ht : t ∈ B₀) :=
    mem_inter.mp (hu (mem_product.mp (mem_filter.mp (hb ht)).1).2)
  have hi (t u : Segment × ℂ) (hf : f t = f u) (hg : g t = g u) : t = u :=
    by simp only [f,g,Prod.mk.injEq] at hf hg; exact Prod.ext (Prod.ext hf.1 hg.1) hf.2
  refine Erdos89.Classes.card_or (fun t => f t ∉ D₁) (fun t => g t ∉ D₂) hh ?_ ?_
  · intro A ha hh
    exact discard_leg f g hw h₁ (fun t ht => mem_sdiff.mpr ⟨(h _ (ha ht)).1,hh _ ht⟩)
      (fun _ ht => (h _ (ha ht)).2) (fun _ ht => (hl _ (ha ht)).2)
      (fun _ _ h => by simpa only [f,g] using (Prod.mk.inj h).2) hi
  intro A ha hh
  exact discard_leg g f hw h₂ (fun t ht => mem_sdiff.mpr ⟨(h _ (ha ht)).2,hh _ ht⟩)
    (fun _ ht => (h _ (ha ht)).1) (fun _ ht => (hl _ (ha ht)).1)
    (fun _ _ h => by simpa only [f,g] using (Prod.mk.inj h).2) (fun t u hg hf => hi t u hf hg)
def forms (D₁ D₂ : Finset Segment) (s : Segment) :=
  freq (D₂.image vec ×ˢ D₁.image vec) vec (vec s)
set_option maxHeartbeats 1600000 in
lemma retained_triples (h : ∀ s ∈ D, forms D₁ D₂ s ≤ X)
    (hb : B₀ ⊆ joints D U F S₀ T₀) (hx : 0 ≤ X)
    (hh : ∀ t ∈ B₀, (t.1.1,t.2) ∈ D₁ ∧ (t.1.2,t.2) ∈ D₂) :
    (B₀.card:ℝ) ≤ D.card*X := by
  have hD (t : Segment × ℂ) (ht : t ∈ B₀) : t.1 ∈ D :=
    (mem_product.mp (mem_filter.mp (hb ht)).1).1
  refine count_by hD le_rfl hx fun A ha hA => ?_
  rcases A.eq_empty_or_nonempty with hz|⟨r,hr⟩
  · simpa [hz] using hx
  apply le_trans _ (h _ (hD _ (ha hr)))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun t : Segment × ℂ => (t.2-t.1.2,t.2-t.1.1))
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hh _ (ha ht)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem vec h₂,mem_image_of_mem vec h₁⟩,
      by rw [← hA t ht r hr]; unfold vec; dsimp; ring⟩
  · intro t ht u hu h
    have he : t.1 = u.1 := hA _ ht _ hu
    have he' : t.2-t.1.2 = u.2-u.1.2 := congrArg Prod.fst h
    rw [he] at he'
    exact Prod.ext he (sub_left_inj.mp he')
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress Erdos89.Additive
variable {P U B: Finset ℂ} {D: Finset Segment} {t: ℂ} {s: Segment} {H Y K: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Descent Erdos89.FinitePlace
variable {T₀ S₀: Finset (Place F.K)}
namespace Wide
open Growth Initial
variable {ω ε: ℝ}
variable {rm: Room P F H}
namespace Terminal
open Counting
namespace Orders
variable {D₁ D₂: Finset Segment}
lemma opposite_rate (h : Half F S₀ T₀) :
    passingRate (T₀.image F.mirror.act) = passingRate T₀ := by
  unfold passingRate
  rw [show volume (T₀.image F.mirror.act) = volume T₀ by
    linarith [half_volume h,half_volume (other h)]]
set_option maxHeartbeats 1600000 in
lemma few_rare (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hf : Half F S₀ T₀)
    (h₁ : ((pass F T₀ P \ D₁).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (h₂ : ((pass F (T₀.image F.mirror.act) P \ D₂).card:ℝ) ≤ ε*passingRate T₀*P.card^2)
    (he : exp (-Y/3) ≤ ε)
    (hd : D ⊆ P ×ˢ P)
    (hD : ∀ s ∈ D, forms D₁ D₂ s ≤ passingRate T₀^2*P.card/4) :
    (D.card:ℝ) ≤ 100*ε*P.card^2 := by
  let B := T₀.image F.mirror.act
  let ω := passingRate T₀
  let U := light P (pass F T₀ P) ω ∩ light P (pass F B P) ω
  have hU : U ⊆ P := inter_subset_left.trans (filter_subset _ _)
  have hw : 0 < ω := omega_pos _
  have hn : 0 < P.card := rm.populated hh
  have he' : 0 < ε := (exp_pos _).trans_le he
  have ht := (rm.total hh hy (half_range hr (other hf))).2
  rw [opposite_rate hf] at ht
  have hu : (P.card:ℝ)/2 ≤ U.card :=
    middle_size hw hn (rm.total hh hy (half_range hr hf)).2 ht
  have hl := (rm.common_sum hh hy hr hf hd hU).lower
  rw [← joints_count] at hl
  let K := ε*ω*P.card^2
  have hu' : ((joints D U F T₀ B).card:ℝ) ≤
      (K*(8*ω*P.card)+K*(8*ω*P.card)) + D.card*(ω^2*P.card/4) := by
    refine Erdos89.Classes.card_or
      (fun t => (t.1.1,t.2) ∉ D₁ ∨ (t.1.2,t.2) ∉ D₂)
      (fun t => (t.1.1,t.2) ∈ D₁ ∧ (t.1.2,t.2) ∈ D₂) ?_ ?_ ?_
    · intro t _
      exact or_iff_not_imp_right.mpr not_and_or.mp
    · exact fun _ hb h => missed_triples hw hd (Subset.refl U) h₁ h₂ hb h
    · exact fun _ hb h => retained_triples hD hb (by positivity) h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ω^2*P.card)
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ ω^2*D.card by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he (show 0 ≤ ω^2*P.card^3 by positivity)
  have h₅ : 0 ≤ ε*ω^2*P.card^3 := by positivity
  unfold K at hu'
  linarith
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
open Filter Finset Real Erdos89 Erdos89.Rotation Erdos89.Rotation.Signal
open Erdos89.Rotation.Signal.Wide Erdos89.Rotation.Signal.Wide.Terminal
open Erdos89.Rotation.Signal.Wide.Terminal.Orders
open scoped Classical ComplexConjugate
set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro hlists
  letI : Fact Erdos89.ListBound := ⟨hlists⟩
  obtain ⟨d,hd,hedge⟩ := edge_list (show (0:ℝ) < 0.000000000005 by norm_num)
  have hl : ∀ᶠ t : ℝ in atTop,3*d*t ≤ exp (100*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  refine ⟨d,hd,?_⟩
  filter_upwards [hedge,scale_event,hl,eventually_ge_atTop (100:ℝ)]
    with t hedge sc hl ht P K nf hready
  obtain ⟨hK,⟨z,hz,hzr⟩,hdeg,hmany,hspace,hfew,hdisc,hden,hcap⟩ := hready
  let F : StableField := ⟨K,hK⟩
  have ctx : Conditions P F t := by
    have hn : Descent.Nonreal F := by
      intro h
      apply hzr
      exact congrArg (fun f : F.K ≃ₐ[ℚ] F.K => (f (⟨z,hz⟩ : F.K) : ℂ)) h
    have hd : t^3 ≤ exp (3*t) := by
      have h := pow_le_pow_left₀ (show 0 ≤ t by linarith) (show t ≤ exp t by linarith [add_one_le_exp t]) 3
      rw [← exp_nat_mul] at h
      norm_num at h
      exact h
    have hmin : 100 ≤ exp (3*t) := by linarith [add_one_le_exp (3*t)]
    choose! den h using hden
    exact ⟨⟨hmin,hdeg.trans hd,hdisc,den,fun x hx => (h x hx).1,
      fun x hx => (h x hx).2.1,fun x hx => (h x hx).2.2,hcap⟩,hmany,hspace,hfew,hdeg,hn⟩
  have sc := sc P ctx.space
  obtain ⟨T₀,hf⟩ := Terminal.select F (L P.card) (exp (100*t))
  obtain ⟨D₁,_,h₁,h₁'⟩ := hedge ctx hf
  obtain ⟨D₂,_,h₂,h₂'⟩ := hedge ctx (other hf)
  rw [opposite_rate hf] at h₂ h₂'
  refine ⟨_,D₁,D₂,omega_pos T₀,h₁',h₂',?_⟩
  dsimp only
  intro S hS hs
  exact few_rare ctx.room sc.ample sc.high (swap_range _ _ _) hf
    h₁ h₂ (exp_le_exp.mpr (by linarith)) hS hs
