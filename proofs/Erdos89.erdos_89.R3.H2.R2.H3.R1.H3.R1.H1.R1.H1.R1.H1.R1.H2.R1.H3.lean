import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
/- 依 Liam Price 的 Planar89 改编。Apache-2.0 -/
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
lemma first (z : Comparison) : (ofPair z).act z.1.1 = z.2.1 := by
  unfold act ofPair
  simp
lemma second {z : Comparison} (h : vec z.1 ≠ 0) : (ofPair z).act z.1.2 = z.2.2 := by
  have he := div_mul_cancel₀ (vec z.2) h
  change vec z.2 / vec z.1 * z.1.2 + (z.2.1 - vec z.2 / vec z.1 * z.1.1) = _
  unfold vec at he ⊢
  linear_combination he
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
structure StableField where
  K : Subfield ℂ
  [nf : NumberField K]
  stable : ∀ z ∈ K, conj z ∈ K
instance (F : StableField) : NumberField F.K := F.nf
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
variable {i: Bool} {P: Finset ℂ} {g: Motion} {x y u: ℂ} {r z: Comparison}
-- StripCut
def twist (i : Bool) (x : ℂ) := if i then conj x else x
@[simp] theorem twist_neg (i : Bool) (x : ℂ) : twist (!i) x = conj (twist i x) := by
  cases i <;> simp [twist]
@[simp] theorem twist_norm (i : Bool) (x : ℂ) : ‖twist i x‖ = ‖x‖ := by
  cases i <;> simp [twist]
lemma twist_sub (i : Bool) (x y : ℂ) : twist i (x-y) = twist i x - twist i y := by
  cases i <;> simp [twist]
lemma twist_iso (i : Bool) : Isometry (twist i) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,← twist_sub,twist_norm,dist_eq_norm]
def reflect (i : Bool) (v : Segment) : Segment := (twist i v.1,twist i v.2)
def orient (i : Bool) (r : Comparison) : Comparison := (reflect i r.1,r.2)
def move (i : Bool) (r : Comparison) : Motion := ofPair (orient i r)
def send (i : Bool) (g : Motion) (x : ℂ) := g.act (twist i x)
def pool (i : Bool) (P : Finset ℂ) := P ∪ P.image (twist i)
def dom (i : Bool) (P : Finset ℂ) (g : Motion) := P.filter fun z => send i g z ∈ P
def freq (i : Bool) (P : Finset ℂ) (g : Motion) := (dom i P g).card
abbrev All (P : Finset ℂ) := comparisons P.offDiag lengthOf
lemma orient_mem (i : Bool) (hr : r ∈ All P) : orient i r ∈ All (pool i P) := by
  obtain ⟨hs,ht,he⟩ := mem_comparisons.mp hr
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
  refine mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨mem_union_right _ (mem_image_of_mem _ hx),
    mem_union_right _ (mem_image_of_mem _ hy),(twist_iso i).injective.ne hne⟩,
    offDiag_mono (subset_union_left) ht,((twist_iso i).dist_eq ..).trans he⟩
lemma unit_move (i : Bool) (hr : r ∈ All P) : ‖(move i r).u‖ = 1 :=
  Motion.unit (orient_mem i hr)
lemma send_fst (i : Bool) (r : Comparison) : send i (move i r) r.1.1 = r.2.1 :=
  Motion.first (orient i r)
lemma send_snd (i : Bool) (hr : r ∈ All P) : send i (move i r) r.1.2 = r.2.2 :=
  Motion.second (vec_ne_zero (mem_comparisons.mp (orient_mem i hr)).1)
lemma fst_mem (i : Bool) (hr : r ∈ All P) : r.1.1 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).1,by
    rw [send_fst]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).1⟩
lemma snd_mem (i : Bool) (hr : r ∈ All P) : r.1.2 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).2.1,by
    rw [send_snd i hr]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).2.1⟩
lemma freq_two (i : Bool) (hr : r ∈ All P) : 2 ≤ freq i P (move i r) :=
  one_lt_card.mpr ⟨_,fst_mem i hr,_,snd_mem i hr,(mem_offDiag.mp (mem_comparisons.mp hr).1).2.2⟩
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
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {x y: ℂ}
variable {A: Finset Comparison}
lemma swap_counts {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → Prop) :
    (∑ x ∈ A, ((B.filter fun y => f x y).card:ℝ)) =
    ∑ y ∈ B, ((A.filter fun x => f x y).card:ℝ) := by
  simp only [card_filter,Nat.cast_sum]
  rw [sum_comm]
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
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {v: Place 𝕜} {x y: 𝕜}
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
def red (v : Place 𝕜) (x : 𝕜) : Res v :=
  if h : val v x ≤ 1 then IsLocalRing.residue _ (⟨x,h⟩ : O v) else 0
lemma red_eq (hx : val v x ≤ 1) :
    red v x = IsLocalRing.residue _ (⟨x,hx⟩ : O v) := dif_pos hx
lemma red_iff (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v x = red v y ↔ val v (x-y) < 1 := by
  rw [red_eq hx,red_eq hy,residue_eq]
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
variable {P: Finset ℂ} {F: StableField} {b o: Bool} {x y: ℂ} {z: Comparison} {g: Motion}
-- PairReading
structure Axis (P : Finset ℂ) (F : StableField) (b : Bool) where
  atPt : ℂ → F.K
  ratio : ℂ
  nz : ratio ≠ 0
  sub : ∀ x ∈ P, ∀ y ∈ P, ((atPt x - atPt y : F.K) : ℂ) = ratio * twist b (x-y)
def asField (F : StableField) (z : ℂ) : F.K := if h : z ∈ F.K then ⟨z,h⟩ else 0
lemma asField_coe (h : x ∈ F.K) : ((asField F x : F.K) : ℂ) = x := by
  rw [asField,dif_pos h]
lemma twist_mul (b : Bool) (x y : ℂ) : twist b (x*y) = twist b x * twist b y := by
  cases b <;> simp [twist]
def side (o b : Bool) := if o then !b else b
lemma twist_xor (b o : Bool) (x : ℂ) : twist (side o b) (twist o x) = twist b x := by
  cases b <;> cases o <;> simp [twist,side]
namespace Axis
variable (X: Axis P F b) (Y: Axis P F (side o b))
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
    rw [asField_coe (hh _ hx),asField_coe (hh _ hy),← twist_sub,
      add_sub_add_right_eq_sub,← mul_sub,twist_mul]
lemma inj : Set.InjOn X.atPt P := by
  intro x hx y hy he
  have h := X.sub x hx y hy
  rw [he,sub_self] at h
  have hh : twist b (x-y) = 0 := (mul_eq_zero.mp h.symm).resolve_left X.nz
  exact sub_eq_zero.mp ((twist_iso b).injective (hh.trans (by cases b <;> simp [twist])))
def delta (s : Segment) := X.atPt s.2 - X.atPt s.1
lemma delta_ne {s : Segment} (hs : s ∈ P.offDiag) : X.delta s ≠ 0 :=
  sub_ne_zero.mpr (X.inj.ne (mem_offDiag.mp hs).2.1 (mem_offDiag.mp hs).1
    (mem_offDiag.mp hs).2.2.symm)
def factor (g : Motion) : ℂ := Y.ratio / X.ratio * twist (side o b) g.u
lemma scale_eq (hx : x ∈ dom o P g) (hy : y ∈ dom o P g) :
    ((Y.atPt (send o g x) - Y.atPt (send o g y) : F.K) : ℂ) =
    X.factor Y g * ((X.atPt x - X.atPt y : F.K) : ℂ) := by
  rw [Y.sub _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2,
    X.sub _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1]
  unfold send Motion.act factor
  rw [add_sub_add_right_eq_sub,← mul_sub,← twist_sub,twist_mul,twist_xor]
  field_simp [X.nz]
lemma valid (hg : 2 ≤ Spin.freq o P g) : X.factor Y g ∈ F.K := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hg
  have h := X.scale_eq Y hx hy
  have hx' := (mem_filter.mp hx).1
  have hy' := (mem_filter.mp hy).1
  have hn : ((X.atPt x - X.atPt y : F.K) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (X.inj.ne hx' hy' hne))
  rw [← (div_eq_iff hn).mpr h]
  exact F.K.div_mem (Subtype.property _) (Subtype.property _)
def slope (g : Motion) : F.K := asField F (X.factor Y g)
lemma slope_coe (hg : 2 ≤ Spin.freq o P g) : (X.slope Y g : ℂ) = X.factor Y g :=
  asField_coe (X.valid Y hg)
lemma scale (hg : 2 ≤ Spin.freq o P g) (hx : x ∈ dom o P g) (hy : y ∈ dom o P g) :
    Y.atPt (send o g x) - Y.atPt (send o g y) = X.slope Y g * (X.atPt x - X.atPt y) := by
  apply Subtype.ext
  change ((Y.atPt _ - Y.atPt _ : F.K) : ℂ) = (X.slope Y g : ℂ) * ((X.atPt x - X.atPt y : F.K) : ℂ)
  rw [X.slope_coe Y hg,X.scale_eq Y hx hy]
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {u: 𝕜}
open Spin
variable {P: Finset ℂ} {F: StableField} {b o: Bool} {z: Comparison} {g: Motion}
namespace Axis
variable (X: Axis P F b) (Y: Axis P F (side o b))
lemma moved (hz : z ∈ all P) :
    Y.delta z.2 = X.slope Y (move o z) * X.delta z.1 := by
  have h := X.scale Y (freq_two o hz) (snd_mem o hz) (fst_mem o hz)
  rw [send_snd o hz,send_fst] at h
  exact h
lemma prod_factor (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1) :
    X.factor Y g * X'.factor Y' g = Y.ratio/X.ratio * (Y'.ratio/X'.ratio) := by
  have he : side o (!b) = !(side o b) := by cases b <;> cases o <;> rfl
  have hh : twist (side o b) g.u * twist (side o (!b)) g.u = 1 := by
    rw [he,twist_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,twist_norm,hg]
    norm_num
  unfold factor
  rw [mul_mul_mul_comm,hh,mul_one]
lemma prod_slope (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1)
    (hg' : 2 ≤ Spin.freq o P g) :
    ((X.slope Y g * X'.slope Y' g : F.K) : ℂ) = Y.ratio/X.ratio * (Y'.ratio/X'.ratio) := by
  change (X.slope Y g : ℂ) * (X'.slope Y' g : ℂ) = _
  rw [X.slope_coe Y hg',X'.slope_coe Y' hg',X.prod_factor Y X' Y' hg]
variable (Y: Axis P F b)
abbrev coeff := X.slope (o := false) Y
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {x: 𝕜}
open Spin
variable {P U: Finset ℂ} {F: StableField} {b: Bool} {x: ℂ} {p: Place F.K}
variable {K: ℝ}
namespace Axis
variable (X: Axis P F b)
def residue (p : Place F.K) (x : ℂ) := red p (X.atPt x)
def inside (p : Place F.K) (U : Finset ℂ) := ∀ x ∈ U, val p (X.atPt x) ≤ 1
end Axis
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion
open Spin
variable {P U: Finset ℂ} {F: StableField} {b: Bool} {p: Place F.K}
namespace Axis
-- EveryPlace
lemma inside.unit {X : Axis P F b} (h : X.inside p U) {s : Segment}
    (ha : s.1 ∈ U) (hb : s.2 ∈ U) (he : X.residue p s.1 ≠ X.residue p s.2) :
    val p (X.delta s) = 1 := by
  apply le_antisymm ((Valuation.map_sub _ _ _).trans (max_le (h _ hb) (h _ ha)))
  exact le_of_not_gt fun hc => he (((red_iff (h _ hb) (h _ ha)).mpr hc).symm)
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {x: 𝕜}
open Spin
variable {P U: Finset ℂ} {F: StableField} {b o: Bool} {x: ℂ} {z: Comparison} {p: Place F.K}
variable {K: ℝ}
abbrev Pair (P : Finset ℂ) (F : StableField) := (b : Bool) → Axis P F b
namespace Pair
variable (X: Pair P F)
def product (p : Place F.K) (s : Segment) :=
  val p ((X false).delta s) * val p ((X true).delta s)
lemma both (p : Place F.K) (b : Bool) (s : Segment) :
    product X p s = val p ((X b).delta s) * val p ((X (!b)).delta s) := by
  cases b
  · rfl
  · exact mul_comm _ _
lemma product_eq (p : Place F.K) (hz : z ∈ all P) :
    product X p z.1 = product X p z.2 := by
  have hp : (X false).coeff (X false) (ofPair z) * (X true).coeff (X true) (ofPair z) = 1 := by
    apply Subtype.ext
    have hh := (X false).prod_slope (o := false) (X false) (X true) (X true)
      (unit_move _ hz) (freq_two _ hz)
    have hr (b) := div_self (X b).nz
    exact hh.trans (by rw [hr,hr,one_mul];rfl)
  have hs (b) : (X b).delta z.2 = (X b).coeff (X b) (ofPair z) * (X b).delta z.1 :=
    (X b).moved (o := false) (X b) hz
  unfold product
  rw [← map_mul,← map_mul,hs,hs,mul_mul_mul_comm,hp,one_mul]
def common (p : Place F.K) (S : Finset ℂ) :=
  S.filter fun x => ∀ b, val p ((X b).atPt x) ≤ 1
variable {X}
lemma common_iff : x ∈ common X p U ↔ x ∈ U ∧ ∀ b, val p ((X b).atPt x) ≤ 1 :=
  mem_filter
lemma within (h : U ⊆ common X p P) (b : Bool) : (X b).inside p U :=
  fun _ hx => (common_iff.mp (h hx)).2 b
lemma bound (h : U ⊆ common X p P) (b : Bool) {s : Segment}
    (hs : s ∈ U ×ˢ U) : val p ((X b).delta s) ≤ 1 :=
  (Valuation.map_sub _ _ _).trans (max_le
    (within h b _ (mem_product.mp hs).2) (within h b _ (mem_product.mp hs).1))
lemma is_unit (b : Bool) (hz : z ∈ all P) (hu : z.2 ∈ common X p P ×ˢ common X p P)
    (hs : product X p z.1 = 1) : val p ((X b).delta z.2) = 1 := by
  have h := bound Subset.rfl b hu
  have ht := bound Subset.rfl (!b) hu
  rw [product_eq X p hz,both X p b] at hs
  exact le_antisymm h (hs.ge.trans (mul_le_of_le_one_right zero_le ht))
end Pair
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
-- PureShift
abbrev Space {ι : Type*} (F : ι → Type*) := ∀ i, F i
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
-- RayActions
abbrev Twin (F : Type*) := fun _ : Bool => F
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
-- FilterLoss
lemma prime_pos (F : Type*) [Field F] [Fintype F] : 0 < (ringChar F:ℝ) :=
  Nat.cast_pos.mpr (CharP.prime_ringChar _).pos
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E D: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X: α → Space F} {J: Finset ι} {i: ι}
-- MaxProjection
def Constant (X : α → Space F) (D : Finset α) (J : Finset ι) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i ∈ J, X x i = X y i
def Limited (E : Finset α) (X : α → Space F) (J : Finset ι) (k B : ℝ) :=
  ∀ D ⊆ E, Constant X D J → D.card*k ≤ B
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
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
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E D B: Finset ℂ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x y: ℂ}
-- DoubleStep
def Single (E : Finset ℂ) (T : Pair P F) (p : Place F.K) (k B : ℝ) :=
  ∀ b D, D ⊆ E → (∀ x ∈ D, ∀ y ∈ D, (T b).residue p x = (T b).residue p y) →
    (D.card:ℝ)*k ≤ B
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P: Finset ℂ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x: ℂ}
variable {ι: Type} [Fintype ι] [DecidableEq ι] {c: ι → Bool}
def duplex (T : Pair P F) (p : Place F.K) (c : Bool) (x : ℂ) : Space (Twin (Res p)) :=
  fun b => (T (side c b)).residue p x
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E: Finset ℂ} {Z: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F}
variable {ι: Type} [Fintype ι] [DecidableEq ι] {c: ι → Bool}
def Both (E : Finset ℂ) (T : Pair P F) (p : Place F.K) (Z : ℝ) :=
  ∀ c, Limited E (duplex T p c) univ (prime p*Z^2) P.card
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E D: Finset ℂ} {Z w M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {m: ℕ} {i: ι}
-- Advance
def block (I : Finset ι) (ps : ι → Place F.K) (w M : ℝ) : Finset ι :=
  I.filter fun i => w^100 ≤ (prime (ps i):ℝ) ∧ (prime (ps i):ℝ) ≤ w^200 ∧
    (prime (ps i):ℝ) ≤ M
def prodP (ps : ι → Place F.K) (J : Finset ι) : ℝ := ∏ j ∈ J, (prime (ps j):ℝ)
def share (T : Pair P F) (p : Place F.K) (D : Finset ℂ) :=
  ∃ b, ∀ x ∈ D, ∀ y ∈ D, (T b).residue p x = (T b).residue p y
def JointCap (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (J : Finset ι) (M Z : ℝ) :=
  ∀ D ⊆ E, (∀ i ∈ J, share (axes i) (ps i) D) →
    (D.card:ℝ)*min (prodP ps J) M ≤ P.card*Z^500
def Many (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m : ℕ) (M Z : ℝ) :=
  ∀ J ⊆ I, J.card ≤ m → Set.InjOn (fun i => prime (ps i)) ↑J → JointCap E axes ps J M Z
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {J K: Finset ι}
lemma prime_product_pos (ps : ι → Place F.K) (J : Finset ι) :
    0 < prodP ps J := by
  unfold prodP
  apply prod_pos
  intro j _
  let _ := Fintype.ofFinite (Res (ps j))
  exact Symmetry.prime_pos _
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E: Finset ℂ} {Z R M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {m: ℕ} {i: ι}
def Prefix (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (R Z : ℝ) := ∀ i ∈ I, Single E (axes i) (ps i) (min (prime (ps i):ℝ) R) (P.card*Z^500)
structure Passed (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (m : ℕ) (M Z : ℝ) : Prop where
  many : Many E axes ps I m M Z
  both : ∀ i ∈ I, Both E (axes i) (ps i) Z
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E: Finset ℂ} {Z M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {m: ℕ} {i: ι}
variable {v: ℝ} {k: ℕ} {live: Finset ℝ}
-- BoxClasses
def Complete (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m k : ℕ) (M Z : ℝ) :=
  Prefix E axes ps I M Z ∧ ∃ live : Finset ℝ, live.card ≤ k ∧
    (∀ v ∈ live, 1 ≤ v ∧ Passed E axes ps (block I ps v M) m M Z) ∧
    ∀ i ∈ I, (prime (ps i):ℝ) < M → ∃ v ∈ live, i ∈ block I ps v M
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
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
open Symmetry
variable {d N W X: ℝ} {m p k: ℕ} {S: Finset ℕ}
variable {ι: Type*} [DecidableEq ι] {I J: Finset ι} {f: ι → ℕ} {w: ι → ℝ}
def freeIndices (I : Finset ι) (f : ι → ℕ) (J : Finset ι) :=
  I.filter fun i => f i ∉ J.image f
lemma increment (h : J ⊆ I) (hi : Set.InjOn f ↑J) {i : ι}
    (h' : i ∈ freeIndices I f J) :
    insert i J ⊆ I ∧ Set.InjOn f ↑(insert i J) ∧ i ∉ J := by
  obtain ⟨hi',hn⟩ := mem_filter.mp h'
  have he : i ∉ J := fun hh => hn (mem_image_of_mem f hh)
  refine ⟨insert_subset hi' h,?_,he⟩
  rw [coe_insert,Set.injOn_insert he]
  exact ⟨hi,by rw [← coe_image]; exact hn⟩
set_option maxHeartbeats 1600000 in
lemma grow_bound (g : Finset ι → ℝ) (hK : 0 ≤ X) (hN : 0 ≤ N)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i ≤ W)
    (hb : ∀ J ⊆ I, Set.InjOn f ↑J → J.card = m → g J ≤ N*∏ j ∈ J, w j)
    (hg : ∀ J ⊆ I, Set.InjOn f ↑J → J.card < m →
      g J * X ≤ ∑ i ∈ freeIndices I f J, g (insert i J))
    (hj : J ⊆ I) (hi : Set.InjOn f ↑J) (hk : J.card + k = m) :
    g J * X^k ≤ (N * ∏ j ∈ J, w j) * W^k := by
  have hW := (sum_nonneg hw).trans hs
  induction k generalizing J with
  | zero =>
    simp only [Nat.add_zero] at hk
    simpa only [pow_zero,mul_one] using hb J hj hi hk
  | succ k ih =>
    have hn := prod_nonneg fun i (h : i ∈ J) => hw i (hj h)
    have h₀ := hg J hj hi (by omega)
    rw [pow_succ',← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h₀ (pow_nonneg hK k)).trans ?_
    rw [sum_mul]
    have h₁ (i) (h : i ∈ freeIndices I f J) :
        g (insert i J)*X^k ≤ N * (∏ j ∈ J, w j) * W^k * w i := by
      obtain ⟨h1,h2,h3⟩ := increment hj hi h
      refine (ih h1 h2 (by rw [card_insert_of_notMem h3]; omega)).trans_eq ?_
      rw [prod_insert h3]; ring
    refine (sum_le_sum h₁).trans ?_
    rw [← mul_sum,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i h _ => hw i h)).trans hs) (by positivity)
def Multiplicity (I : Finset ι) (f : ι → ℕ) (d : ℝ) :=
  ∀ p, ((I.filter fun i => f i = p).card:ℝ) ≤ d
lemma Multiplicity.sub (h : Multiplicity I f d) (hj : J ⊆ I) :
    Multiplicity J f d := fun p =>
  (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hj))).trans (h p)
lemma Multiplicity.count (h : Multiplicity I f d) (S : Finset ℕ) :
    ((I.filter fun i => f i ∈ S).card:ℝ) ≤ S.card*d := by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p _ => h p
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {d t N W X: ℝ} {m p: ℕ}
variable {ι α: Type*} [DecidableEq ι] {I J: Finset ι} {A: Finset α} {f: ι → ℕ} {w: ι → ℝ} {q: α → ι → Prop}
def part (A : Finset α) (q : α → ι → Prop) (J : Finset ι) :=
  A.filter fun x => ∀ i ∈ J, q x i
lemma left_over (hd : 0 ≤ d) (hm : Multiplicity I f d) (hj : J.card < m)
    (h : X + m*d ≤ ((I.filter fun i => q x i).card:ℝ)) :
    X ≤ (((freeIndices I f J).filter fun i => q x i).card:ℝ) := by
  let T := I.filter fun i => q x i
  have hb := hm.count (J.image f)
  have hh := hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_image_le.trans hj.le)) hd)
  have hs : T ⊆ ((freeIndices I f J).filter fun i => q x i) ∪
      I.filter fun i => f i ∈ J.image f := by
    intro i hi
    obtain ⟨hi,hq⟩ := mem_filter.mp hi
    by_cases he : f i ∈ J.image f
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩,hq⟩)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le ..))
  rw [Nat.cast_add] at hu
  unfold T at hu
  linarith
set_option maxHeartbeats 1600000 in
lemma moment_bound (hK : 0 ≤ X) (hN : 0 ≤ N) (hd : 0 ≤ d)
    (hm : Multiplicity I f d) (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i ≤ W)
    (hb : ∀ J ⊆ I, Set.InjOn f ↑J → J.card = m →
      ((part A q J).card:ℝ) ≤ N*∏ j ∈ J, w j)
    (hg : ∀ x ∈ A, X + m*d ≤ ((I.filter fun i => q x i).card:ℝ)) :
    A.card*X^m ≤ N * W^m := by
  let g := fun J => ((part A q J).card:ℝ)
  have hg' (J) (_ : J ⊆ I) (_ : Set.InjOn f ↑J) (hj : J.card < m) :
      g J * X ≤ ∑ i ∈ freeIndices I f J, g (insert i J) := by
    unfold g
    rw [← nsmul_eq_mul,← sum_const]
    have h1 (x) (hx : x ∈ part A q J) := left_over hd hm hj (hg x (mem_filter.mp hx).1)
    refine (sum_le_sum h1).trans ?_
    rw [Spatial.swap_counts]
    refine sum_le_sum fun i _ => Nat.cast_le.mpr (card_le_card ?_)
    intro x hx
    obtain ⟨hx,hq⟩ := mem_filter.mp hx
    obtain ⟨ha,ha'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,by simpa using And.intro hq ha'⟩
  have hh := grow_bound g hK hN hw hs hb hg' (empty_subset _) (by simp) (Nat.zero_add m)
  simpa [g,part] using hh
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
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P D: Finset ℂ} {h: Motion}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {i: ι}
variable {s: Segment} {D: Finset Segment}
lemma card_cover {α β : Type*} {D : Finset α} {I : Finset β} (q : α → β → Prop)
    (h : ∀ x ∈ D, ∃ i ∈ I, q x i) :
    (D.card:ℝ) ≤ ∑ i ∈ I, ((D.filter fun x => q x i).card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_cover q (p:=fun _ => 1) (fun _ => zero_le_one) h
def relates (T : Pair P F) (p : Place F.K) (s : Segment) (b : Bool) :=
  (T b).residue p s.1 = (T b).residue p s.2
def touched (axes : ι → Pair P F) (ps : ι → Place F.K) (s : Segment) (i : ι) :=
  ∃ b, relates (axes i) (ps i) s b
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {D A: Finset ℂ} {h: Motion} {M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {x: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {I K: Finset ι} {i: ι}
variable {D: Finset Segment} {d X: ℝ} {v: ℝ}
lemma by_options {α β : Type*} {D : Finset α} {I : Finset β} (q : α → β → Prop)
    (h : ∀ x ∈ D, ∃ i ∈ I, q x i)
    (hc : ∀ i ∈ I, ∀ A ⊆ D, (∀ x ∈ A, q x i) → (A.card:ℝ) ≤ X) :
    (D.card:ℝ) ≤ I.card*X := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (card_cover q h).trans (sum_le_sum fun i hi =>
    hc i hi _ (filter_subset _ _) (fun _ h' => (mem_filter.mp h').2))
lemma block_weight (h : Multiplicity I (fun i => prime (ps i)) d) (hd : 0 ≤ d)
    (hv : 1 ≤ v) :
    ∑ i ∈ block I ps v M, (prime (ps i):ℝ)⁻¹ ≤ 4*d := by
  apply (h.sub (filter_subset _ _)).weight hd (one_le_pow₀ hv (n:=100)) (fun _ _ => natPrime _)
  intro i hi
  obtain ⟨_,hp,ht,_⟩ := mem_filter.mp hi
  rw [← pow_mul]
  exact ⟨hp,ht⟩
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P: Finset ℂ} {Z: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {J K: Finset ι} {t: ℝ}
variable {s: Segment} {d: ℝ} {k: ℕ}
-- ShortSubsets
def hitsAt (axes : ι → Pair P F) (ps : ι → Place F.K) (J : Finset ι) (s : Segment) :=
  J.filter (touched axes ps s)
structure Quotas (k : ℕ) (t d Z : ℝ) : Prop where
  base : 8 ≤ t
  places : 0 ≤ d
  small : d ≤ t
  power : 1 ≤ k
  dim : 2*(k:ℝ) ≤ t
  fee : t ≤ Z
  room : Z^501 ≤ t^k
namespace Quotas
variable (a: Quotas k t d Z)
include a
lemma t1 : 1 ≤ t := by linarith [a.base]
lemma z1 : 1 ≤ Z := a.t1.trans a.fee
lemma zp : 0 < Z := zero_lt_one.trans_le a.z1
lemma tp : 0 < t := zero_lt_one.trans_le a.t1
lemma mul_cost : 8*d ≤ t^2 :=
  (mul_le_mul a.base a.small a.places a.tp.le).trans_eq (sq _).symm
end Quotas
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {D A: Finset ℂ} {h: Motion}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {x y: ℂ}
variable {s: Segment} {D: Finset Segment}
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
open Symmetry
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
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P: Finset ℂ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {b: Bool}
variable {s z: Segment} {X: ℝ}
lemma same_order (X Y : Axis P F b) (hs : s ∈ P.offDiag) (hz : z ∈ P.offDiag)
    (hh : val p (X.delta s) = val p (X.delta z)) :
    val p (Y.delta s) = val p (Y.delta z) := by
  have he : X.delta s * Y.delta z = X.delta z * Y.delta s := by
    obtain ⟨hs₁,hs₂,_⟩ := mem_offDiag.mp hs
    obtain ⟨hz₁,hz₂,_⟩ := mem_offDiag.mp hz
    apply Subtype.ext
    change (↑(X.delta s) : ℂ) * (↑(Y.delta z) : ℂ) =
      (↑(X.delta z) : ℂ) * (↑(Y.delta s) : ℂ)
    unfold Axis.delta
    rw [X.sub _ hs₂ _ hs₁,Y.sub _ hz₂ _ hz₁,X.sub _ hz₂ _ hz₁,Y.sub _ hs₂ _ hs₁]
    ring
  have hh' := congrArg (val p) he
  rw [map_mul,map_mul,hh] at hh'
  exact mul_left_cancel₀ ((val p).ne_zero_iff.mpr (X.delta_ne hz)) hh'.symm
end Erdos89.Classes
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
variable {W: Finset ℂ} {B: ℝ} {x: ℂ} {A: Finset Comparison} {g: Motion} {s: Segment} {ι: Type} [DecidableEq ι] {I: Finset ι} {i: ι}
lemma tuple_bound {α β : Type*} [DecidableEq β] {A : Finset α} {f : α → ι → β}
    (_hb : 0 ≤ B) (h : ∀ i ∈ I, ((A.image fun x => f x i).card:ℝ) ≤ B) :
    ((A.image fun x => fun i : I => f x i).card:ℝ) ≤ B^I.card := by
  let W (i : I) := A.image (fun x => f x i)
  have he : (A.image fun x => fun i : I => f x i) ⊆ Fintype.piFinset W := by
    intro x hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    exact Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx'
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [Fintype.card_piFinset,Nat.cast_prod]
  apply (prod_le_prod (s:=univ) (f:=fun i : I => ((W i).card:ℝ)) (g:=fun _ => B) (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i i.property)).trans
  rw [prod_const,card_univ,Fintype.card_coe]
end Erdos89.Small
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion FinitePlace
variable {p: Segment} {r: ℤ} {ι: Type} [DecidableEq ι] {I O: Finset ι}
open NumberField IsDedekindDomain
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜]
-- OrderLayers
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
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion FinitePlace
variable {ι: Type} [DecidableEq ι] {I O: Finset ι} {i: ι} {F: StableField}
open NumberField IsDedekindDomain
variable {ps: ι → Place F.K}
variable {t: ℝ}
lemma prod_upper (ps : ι → Place F.K) (ht : 1 ≤ t) (hp : ∀ i ∈ I, (prime (ps i) : ℝ) ≤ t)
    {n : ℕ} (ho : O ⊆ I) (hc : O.card ≤ n) : Classes.prodP ps O ≤ t ^ n := by
  apply le_trans _ (pow_le_pow_right₀ ht hc)
  unfold Classes.prodP
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => by positivity) fun i h => hp _ (ho h)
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
lemma pow_scale (a x : ℝ) (n : ℕ) :
    exp (a*x) ^ n = exp ((n*a)*x) := by rw [mul_assoc,exp_nat_mul]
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
lemma big_one (a x : ℝ) : 1 ≤ big a x := one_le_exp_iff.mpr (exp_pos _).le
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion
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
open Motion
variable {x: ℂ} {c: Comparison}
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
open Motion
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
open Motion
variable {P: Finset ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Erdos89.FinitePlace
namespace Wide
open Growth
namespace Terminal
-- RatioList
lemma off_sub (P : Finset ℂ) : P.offDiag ⊆ P ×ˢ P := fun _ hs =>
  mem_product.mpr ⟨(mem_offDiag.mp hs).1,(mem_offDiag.mp hs).2.1⟩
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
open Motion
variable {U B: Finset ℂ} {g: Motion} {x y: ℂ} {N: ℝ} {ι: Type} [Fintype ι] [DecidableEq ι] {β: ι → ℂ}
variable {u v γ: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Erdos89.FinitePlace
namespace Wide
open Growth
namespace Terminal
namespace Orders
-- ShortList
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
open Motion
variable {P A B: Finset ℂ} {D E: Finset Segment} {x y: ℂ} {s: Segment} {c: Comparison} {K: ℝ} {F: StableField}
variable {h Z T: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
variable {α: Type}
open Erdos89.FinitePlace
namespace Wide
open Growth
variable {M₀: ℝ}
namespace Terminal
namespace Orders
variable {Aₛ: Finset (Place F.K)} {w₁ r₁: ℝ}
open Erdos89.Classes
variable {axes: Place F.K → Pair P F}
-- QuietOrders
set_option maxHeartbeats 1600000 in
lemma same_label {α : Type*} [DecidableEq α] (f : ℂ → α)
    (hu : Small.PairUpper P E w₁ r₁) (hb : B ⊆ P)
    (he : D ⊆ E) (hd : D ⊆ B ×ˢ B) (hh : ∀ s ∈ D, f s.1 = f s.2)
    (hc : ∀ A ⊆ B, (∀ x ∈ A, ∀ y ∈ A, f x = f y) → (A.card:ℝ) ≤ K)
    (hk : P.card/r₁ ≤ K) :
    (D.card:ℝ) ≤ 2*w₁*P.card*K := by
  have hw := hu.weight
  have hr := hu.positive
  have hk' : 0 ≤ K := le_trans (by positivity) hk
  have hd' : Set.MapsTo (fun s : Segment => f s.1) D (B.image f) :=
    fun s hs => mem_image_of_mem _ (mem_product.mp (hd hs)).1
  have hb' : Set.MapsTo f B (B.image f) := fun x hx => mem_image_of_mem _ hx
  have hi (i : α) :
      (((D.filter fun s => f s.1 = i).card:ℝ)) ≤
        2*w₁*((B.filter fun x => f x = i).card:ℝ)*K := by
    let A := B.filter fun x => f x = i
    have hA := filter_subset (fun x => f x = i) B
    have ha : (A.card:ℝ) ≤ K := hc _ hA (fun _ hx _ hy =>
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    refine (hu.square A (hA.trans hb) _ ((filter_subset _ _).trans he) ?_).trans ?_
    · intro s hs
      obtain ⟨h,hi'⟩ := mem_filter.mp hs
      obtain ⟨h₁,h₂⟩ := mem_product.mp (hd h)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,hi'⟩,mem_filter.mpr ⟨h₂,(hh _ h).symm.trans hi'⟩⟩
    · linarith [mul_le_mul_of_nonneg_left (add_le_add ha hk)
        (show 0 ≤ w₁*A.card by positivity)]
  have hs := sum_le_sum (s:=B.image f) (fun i _ => hi i)
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise hd',← sum_mul,← mul_sum,
    ← Nat.cast_sum,← card_eq_sum_card_fiberwise hb'] at hs
  exact hs.trans (by gcongr)
set_option maxHeartbeats 1600000 in
lemma assigned (h : JointCap B axes id Aₛ M₀ Z) (he : D ⊆ E) (hd : D ⊆ B ×ˢ B)
    (hb : B ⊆ P) (hu : Small.PairUpper P E w₁ r₁)
    (hz : 1 ≤ Z) (hm : M₀ ≤ r₁) (hq : prodP id Aₛ ≤ M₀)
    (hh : ∀ s ∈ D, ∀ i ∈ Aₛ, touched axes id s i) :
    (D.card:ℝ) ≤ (2:ℝ)^Aₛ.card * (2*w₁*P.card^2*Z^500/prodP id Aₛ) := by
  let q := fun (s : Segment) (c : Aₛ → Bool) =>
    ∀ i : Aₛ, relates (axes i) i s (c i)
  have h1 (s) (hs : s ∈ D) : ∃ c ∈ univ, q s c := by
    choose c hc using fun i : Aₛ => hh s hs i i.property
    exact ⟨c,mem_univ _,hc⟩
  have hp := prime_product_pos (F:=F) id Aₛ
  have hc (c : Aₛ → Bool) (_ : c ∈ univ) (A : Finset Segment) (ha : A ⊆ D)
      (hA : ∀ s ∈ A, q s c) :
      (A.card:ℝ) ≤ 2*w₁*P.card^2*Z^500/prodP id Aₛ := by
    let f : ℂ → (i : Aₛ) → Res i.val := fun x i => (axes i (c i)).residue i x
    rw [show 2*w₁*P.card^2*Z^500/prodP id Aₛ =
      2*w₁*P.card*(P.card*Z^500/prodP id Aₛ) by ring]
    refine same_label f hu hb (ha.trans he) (ha.trans hd) (fun s hs => funext (hA _ hs)) ?_ ?_
    · intro T ht ht'
      apply (le_div_iff₀ hp).mpr
      have hl := h T ht (fun i hi =>
        ⟨c ⟨i,hi⟩,fun x hx y hy => congrFun (ht' x hx y hy) ⟨i,hi⟩⟩)
      rwa [min_eq_left hq] at hl
    · exact (div_le_div_of_nonneg_left (by positivity) hp (hq.trans hm)).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)) hp.le)
  simpa [Fintype.card_fun] using by_options q h1 hc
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
open Motion
variable {P B: Finset ℂ} {D E: Finset Segment} {s: Segment} {J X Y K: ℝ} {k: ℕ} {F: StableField}
variable {a d h Z T: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Erdos89.FinitePlace
namespace Wide
open Growth
variable {J: Ideal (𝓞 F.K)} {M₀: ℝ}
namespace Terminal
namespace Orders
variable {Aₛ: Finset (Place F.K)} {w₁ r₁: ℝ}
open Erdos89.Classes
variable {axes: Place F.K → Pair P F} {v₁: ℝ}
set_option maxHeartbeats 1600000 in
lemma residue_moment (h : Many B axes id (Erdos89.Classes.block Aₛ id v₁ M₀) (2*k) M₀ Z)
    (hb : B ⊆ P) (hu : Small.PairUpper P E w₁ r₁)
    (hz : 1 ≤ Z) (hm : M₀ ≤ r₁) (hy : 1 ≤ Y) (hy' : Y^k ≤ M₀)
    (hp : ∀ i ∈ Aₛ, (prime i:ℝ) ≤ Y)
    (hd : 0 ≤ d) (hM : Multiplicity Aₛ prime d) (hv : 1 ≤ v₁)
    (hx : 0 ≤ X) (he : D ⊆ E) (hD : D ⊆ B ×ˢ B)
    (h' : ∀ s ∈ D, X+k*d ≤ ((hitsAt axes id (Erdos89.Classes.block Aₛ id v₁ M₀) s).card:ℝ)) :
    D.card*X^k ≤ (2:ℝ)^k*(2*w₁*P.card^2*Z^500)*(4*d)^k := by
  have hw := hu.weight
  refine moment_bound hx (by positivity) hd (hM.sub (filter_subset _ _))
    (fun _ _ => by positivity) (block_weight (ps:=id) hM hd hv) ?_ h'
  intro J hj hh hc
  have hq := (Levels.prod_upper (F:=F) id hy hp
    (hj.trans (filter_subset _ _)) hc.le).trans hy'
  have h₁ := assigned (h J hj (by omega) hh) ((filter_subset _ _).trans he)
    ((filter_subset _ _).trans hD) hb hu hz hm hq (fun s hs => (mem_filter.mp hs).2)
  rw [hc] at h₁
  rw [prod_inv_distrib,← div_eq_mul_inv,mul_div_assoc (2^k)]
  exact h₁
set_option maxHeartbeats 1600000 in
lemma residue_cut (a : Quotas k T d Z)
    (h : Many B axes id (Erdos89.Classes.block Aₛ id v₁ M₀) (2*k) M₀ Z)
    (hb : B ⊆ P) (hu : Small.PairUpper P E w₁ r₁)
    (hm : M₀ ≤ r₁) (hy : 1 ≤ Y) (hy' : Y^k ≤ M₀)
    (hp : ∀ i ∈ Aₛ, (prime i:ℝ) ≤ Y)
    (hM : Multiplicity Aₛ prime d) (hv : 1 ≤ v₁)
    (he : D ⊆ E) (hD : D ⊆ B ×ˢ B)
    (h' : ∀ s ∈ D, T^4 < ((hitsAt axes id (Erdos89.Classes.block Aₛ id v₁ M₀) s).card:ℝ)) :
    (D.card:ℝ) ≤ 2*w₁*P.card^2/Z := by
  have ht := a.tp
  have hz := a.zp
  have hw := hu.weight
  have ha : (k:ℝ)*d ≤ T^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [a.dim,(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
      a.small a.places ht.le
  have hb' : T^2*T+k*d ≤ T^4 := by
    calc
      _ ≤ T^3 + T^3 := add_le_add (pow_succ T 2).symm.le
        (ha.trans (pow_le_pow_right₀ a.t1 (by decide)))
      _ ≤ _ := by
        rw [← two_mul,pow_succ T 3,mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith [a.base]) (by positivity)
  have hh := residue_moment h hb hu a.z1 hm hy hy' hp a.places hM hv (by positivity : 0 ≤ T^2*T)
    he hD (fun s hs => hb'.trans (h' s hs).le)
  have h₁ : D.card*((T^2)^k*Z^501) ≤ 2*w₁*P.card^2*Z^500*(T^2)^k := by
    calc
      _ ≤ D.card*(T^2*T)^k := by rw [mul_pow]; gcongr; exact a.room
      _ ≤ (2:ℝ)^k*(2*w₁*P.card^2*Z^500)*(4*d)^k := hh
      _ = 2*w₁*P.card^2*Z^500*(8*d)^k := by
        rw [mul_comm (2^k),mul_assoc,← mul_pow,show (2:ℝ)*(4*d) = 8*d by ring]
      _ ≤ _ := by have := a.places; gcongr; exact a.mul_cost
  rw [le_div_iff₀ hz]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Z^500*(T^2)^k)
  calc
    _ = D.card*((T^2)^k*Z^501) := by ring
    _ ≤ _ := h₁.trans_eq (by ring)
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
open Motion
variable {P U A B: Finset ℂ} {D E: Finset Segment} {s: Segment} {Y K: ℝ} {k: ℕ} {F: StableField}
variable {v: ℂ} {a d h Z T: ℝ} {i l: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Erdos89.FinitePlace
namespace Wide
open Growth
variable {M₀: ℝ}
namespace Terminal
namespace Orders
variable {Aₛ: Finset (Place F.K)} {w₁ r₁: ℝ}
open Erdos89.Classes
variable {axes: Place F.K → Pair P F}
set_option maxHeartbeats 1600000 in
lemma sparse_residues (a : Quotas k T d Z) (hl : (l:ℝ) ≤ T)
    (h : Complete B axes id Aₛ (2*k) l M₀ Z) (hb : B ⊆ P)
    (hu : Small.PairUpper P E w₁ r₁)
    (hm : M₀ ≤ r₁) (hy : 1 ≤ Y) (hy' : Y^k ≤ M₀) (hy'' : Y < M₀)
    (hp : ∀ i ∈ Aₛ, (prime i:ℝ) ≤ Y) (hM : Multiplicity Aₛ prime d) :
    ∃ D ⊆ E, D ⊆ B ×ˢ B ∧
      ((E \ D).card:ℝ) ≤ 2*w₁*P.card*((P \ B).card+P.card/r₁) + T*(2*w₁*P.card^2/Z) ∧
      ∀ s ∈ D, ((hitsAt axes id Aₛ s).card:ℝ) ≤ T^5 := by
  obtain ⟨_,live,hsize,hpass,hcover⟩ := h
  have hw := hu.weight
  have hz := a.zp
  let test (s : Segment) (v : ℝ) :=
    T^4 < ((hitsAt axes id (Erdos89.Classes.block Aₛ id v M₀) s).card:ℝ)
  let D := E.filter fun s => s ∈ B ×ˢ B ∧ ¬∃ v ∈ live, test s v
  have hs : D ⊆ B ×ˢ B := fun s h => (mem_filter.mp h).2.1
  refine ⟨D,filter_subset _ _,hs,?_,?_⟩
  · refine card_or (fun s => s ∉ B ×ˢ B)
      (fun s => s ∈ B ×ˢ B ∧ ∃ v ∈ live, test s v) ?_ ?_ ?_
    · intro s he
      obtain ⟨he,he'⟩ := mem_sdiff.mp he
      by_cases h : s ∈ B ×ˢ B
      · exact .inr ⟨h,by_contra (fun hh => he' (mem_filter.mpr ⟨he,h,hh⟩))⟩
      exact .inl h
    · intro A ha hin
      have hA : A ⊆ E := ha.trans sdiff_subset
      refine hu.row (P \ B) sdiff_subset _ hA ?_
      intro s hs
      obtain ⟨hx,hy⟩ := mem_product.mp (off_sub P (hu.off (hA hs)))
      by_cases h : s.1 ∈ B
      · exact Or.inr (mem_sdiff.mpr ⟨hy,fun h' => hin _ hs (mem_product.mpr ⟨h,h'⟩)⟩)
      exact Or.inl (mem_sdiff.mpr ⟨hx,h⟩)
    · intro A ha hin
      have hA : A ⊆ E := ha.trans sdiff_subset
      have hB : A ⊆ B ×ˢ B := fun s h => (hin s h).1
      apply le_trans _ (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hsize).trans hl)
        (by positivity : 0 ≤ 2*w₁*P.card^2/Z))
      refine by_options test (fun s hs => (hin _ hs).2) ?_
      intro v hv U hU hu'
      exact residue_cut a (hpass _ hv).2.many hb hu hm hy hy' hp hM (hpass _ hv).1
        (hU.trans hA) (hU.trans hB) hu'
  intro s hs
  have h₁ : ∀ i ∈ hitsAt axes id Aₛ s, ∃ v ∈ live,
      i ∈ hitsAt axes id (Erdos89.Classes.block Aₛ id v M₀) s := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨v,hv,hb⟩ := hcover i hi ((hp i hi).trans_lt hy'')
    exact ⟨v,hv,mem_filter.mpr ⟨hb,ht⟩⟩
  apply (card_cover _ h₁).trans
  calc
    _ ≤ ∑ _v ∈ live, T^4 := by
      refine sum_le_sum fun v hv => ?_
      apply le_trans _ (le_of_not_gt (show ¬test s v from
        fun ht => (mem_filter.mp hs).2.2 ⟨v,hv,ht⟩))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      simp only [mem_filter] at hi
      exact hi.2
    _ ≤ T^5 := by
      rw [sum_const,nsmul_eq_mul,pow_succ T 4,mul_comm (T^4)]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hsize).trans hl) (by positivity)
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
open Motion
variable {P U A B: Finset ℂ} {D: Finset Segment} {x y p z: ℂ} {s: Segment} {H J X Y K: ℝ} {n r: ℕ} {F: StableField}
variable {b h T: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Erdos89.FinitePlace
variable {p₀: Place F.K}
namespace Wide
open Growth
variable {I J: Ideal (𝓞 F.K)}
namespace Terminal
variable {s': Segment}
namespace Orders
variable {Aₛ: Finset (Place F.K)}
open Erdos89.Classes
variable {axes: Place F.K → Pair P F}
lemma same_untouched (rm : Axis P F false)
    (hin : B ⊆ (axes p₀).common p₀ P)
    (hs : s ∈ B ×ˢ B) (hs' : s' ∈ B ×ˢ B)
    (hc : (s,s') ∈ Motion.all P)
    (h : ¬touched axes id s p₀) :
    FinitePlace.val p₀ (rm.delta s) =
      FinitePlace.val p₀ (rm.delta s') := by
  have he (b : Bool) : FinitePlace.val p₀ ((axes p₀ b).delta s) = 1 :=
    (Pair.within hin b).unit (mem_product.mp hs).1 (mem_product.mp hs).2
      (fun hv => h ⟨b,hv⟩)
  have he' : (axes p₀).product p₀ s = 1 := by rw [Pair.product,he,he,mul_one]
  have hv := Pair.is_unit false hc (product_subset_product hin hin hs') he'
  obtain ⟨ht,ht',_⟩ := mem_comparisons.mp hc
  exact same_order (axes p₀ false) _ ht ht' ((he false).trans hv.symm)
set_option maxHeartbeats 1600000 in
lemma fixed_length_list (rm : Axis P F false) (hD : D ⊆ P.offDiag) (hd : D ⊆ B ×ˢ B)
    (hin : ∀ p ∈ Aₛ, B ⊆ (axes p).common p P)
    (hh : ∀ s ∈ D, ((hitsAt axes id Aₛ s).card:ℝ) ≤ T)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : ∀ i ∈ Aₛ, ((D.image (fun s => FinitePlace.val i (rm.delta s))).card:ℝ) ≤ X)
    (hp : ∀ n : ℕ, (n:ℝ) ≤ T → X^n ≤ Y) :
    PerLength D (fun s (i:Aₛ) => FinitePlace.val i.val (rm.delta s)) Y := by
  intro U hu x hU
  rcases U.eq_empty_or_nonempty with h | ⟨r,hr⟩
  · simpa only [h,image_empty,card_empty,Nat.cast_zero] using hy
  let J := hitsAt axes id Aₛ r
  have hJ : J ⊆ Aₛ := filter_subset _ _
  have hm : ((U.image (fun s (i:J) => FinitePlace.val i.val (rm.delta s))).card:ℝ) ≤ X^J.card := by
    refine Small.tuple_bound (f:=fun s i => FinitePlace.val i (rm.delta s))
      (I:=J) (A:=U) hx (fun i hi => ?_)
    exact (Nat.cast_le.mpr (card_le_card ((image_mono _) hu))).trans (hc i (hJ hi))
  refine determined_card ?_ (hm.trans (hp _ (hh r (hu hr))))
  intro s hs z hz he
  funext i
  by_cases hi : i.val ∈ J
  · exact congrFun he ⟨i.val,hi⟩
  have hn : ¬touched axes id r i.val := fun h => hi (mem_filter.mpr ⟨i.property,h⟩)
  have hn' (y) (hy : y ∈ U) :=
    same_untouched rm (hin _ i.property) (hd (hu hr)) (hd (hu hy))
      (mem_comparisons.mpr ⟨hD (hu hr),hD (hu hy),(hU r hr).trans (hU y hy).symm⟩) hn
  exact (hn' s hs).symm.trans (hn' z hz)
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
open Motion
variable {t: ℂ} {k: ℕ}
variable {d: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Erdos89.FinitePlace
namespace Wide
open Growth
namespace Terminal
variable {ξ: ℝ}
namespace Orders
open Erdos89.Classes
-- DisplacementList
abbrev widthZ (t : ℝ) := exp (400000000*t)
abbrev highCost (t : ℝ) := big 110 t
set_option maxHeartbeats 1600000 in
lemma choose_moment (hg : 0 < ξ) (hu : ξ ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ t : ℝ in atTop, ∀ d : ℝ, 0 ≤ d → d ≤ t^3 →
      Quotas k (exp (ξ*t)) d (widthZ t) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (200400000000/ξ)
  have hk' : 1 ≤ k := Nat.cast_pos.mp ((by positivity : (0:ℝ)<200400000000/ξ).trans hk)
  have hr : ∀ᶠ t : ℝ in atTop, exp (400000000*t)^501 ≤ exp (ξ*t)^k := by
    simp_rw [pow_scale ξ]
    have := (div_lt_iff₀ hg).mp hk
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have hs : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (ξ*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  refine ⟨k,hk',?_⟩
  filter_upwards [hr,hs,Growth.grows hg 8,Growth.grows hg (2*k),eventually_ge_atTop 0]
    with t hr hs ht ht' hw d h₀ h₁
  exact ⟨ht,h₀,h₁.trans hs,hk',ht',
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : ξ ≤ 400000000) hw),hr⟩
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
open Motion
variable {t: ℂ} {k n: ℕ}
variable {u: ℂ} {b h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Erdos89.Spatial
open Erdos89.FinitePlace
namespace Wide
open Growth
variable {ω: ℝ}
namespace Terminal
variable {ξ: ℝ}
namespace Orders
open Erdos89.Classes
abbrev fee (t : ℝ) := 2*exp 13*exp (20*t)
set_option maxHeartbeats 1600000 in
lemma cost_raised (hu : ξ ≤ 1) :
    ∀ᶠ t : ℝ in atTop, ∀ n ω u : ℝ, 0 ≤ n → 0 ≤ ω → u ≤ 193*n/exp (100000*t) →
      2*(fee t*ω)*n*(u+n/highCost t)+exp (ξ*t)*(2*(fee t*ω)*n^2/widthZ t) ≤
        exp (-100*t)*ω*n^2 := by
  have hl : ∀ᶠ t : ℝ in atTop, 2*fee t*(193/exp (100000*t)+1/exp (100000*t))+
      exp (ξ*t)*(2*fee t/widthZ t) ≤ exp (-100*t) := by
    unfold widthZ fee
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hl,big_bound (by norm_num : (0:ℝ)<110) 100000] with t ht hh n ω u hn hw hv
  have h₁ : n/highCost t ≤ n/exp (100000*t) := div_le_div_of_nonneg_left hn (exp_pos _) hh
  have h₂ := add_le_add hv h₁
  apply (add_le_add_left (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 2*(fee t*ω)*n by unfold fee; positivity)) _).trans
  convert mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ω*n^2) using 1 <;> ring
lemma power_quota (hg : 0 < ξ) (hb : 5*ξ < b) :
    ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ exp (ξ*t)^5 → exp (120*t)^n ≤ big b t := by
  simp_rw [pow_scale ξ]
  apply uniform_nat (by positivity)
  intro f hf
  ((first | apply Erdos89.Rotation.High.le | apply Erdos89.Rotation.High.div_ceil | apply Erdos89.Rotation.High.division | apply Erdos89.Rotation.High.times); with_reducible ((repeat' first | (apply Erdos89.Rotation.high_use; assumption) | apply Erdos89.Rotation.High.grow | apply Erdos89.Rotation.High.pow | apply Erdos89.Rotation.High.mul | apply Erdos89.Rotation.High.add | apply Erdos89.Rotation.High.ceil | apply Erdos89.Rotation.High.npow | apply Erdos89.Rotation.High.exp' | apply Erdos89.Rotation.High.simple); all_goals (try push_cast); all_goals (repeat' first | (apply Erdos89.Rotation.rate_use; assumption) | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)); all_goals (try norm_num); all_goals (try simp only [max_lt_iff,add_max,max_add]); all_goals (try norm_num); all_goals (try (repeat' apply And.intro) <;> linarith))
  exact ⟨by linarith,hb⟩
lemma high_product (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, big 100 t ^ k ≤ highCost t ∧ big 100 t < highCost t := by
  filter_upwards [big_pow (by norm_num : (100:ℝ) < 110) k,eventually_gt_atTop (0:ℝ)]
    with t h ht
  exact ⟨h,exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith))⟩
end Orders
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
open Filter Real Finset NumberField EuclideanGeometry
open scoped Classical ComplexConjugate Pointwise
open Erdos89 Erdos89.Rotation Erdos89.Rotation.Signal
open Erdos89.Rotation.Signal.Wide Erdos89.Rotation.Signal.Wide.Terminal
open Erdos89.Motion
open Erdos89.Classes Erdos89.FinitePlace Erdos89.Lattice Erdos89.Growth Orders
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro b hb
  let ξ := min 1 (b/10)
  have hg : 0 < ξ := by unfold ξ; positivity
  have hu : ξ ≤ 1 := min_le_left _ _
  have hb' : 5*ξ < b := by linarith [show ξ ≤ b/10 from min_le_right _ _]
  obtain ⟨k,hk,hq⟩ := choose_moment hg hu
  refine ⟨ξ,hg,2*k,by omega,?_⟩
  filter_upwards [hq,high_product k,cost_raised hu,power_quota hg hb'] with t hq hprod hc hpow
  dsimp only
  intro P K nf hst hmem hdeg E hE w hw _ hupper I _ hp hread hclass
  let F : StableField := {K:=K, nf:=nf, stable:=hst}
  let rep : Realization P F := ⟨1,0,one_ne_zero,fun z hz => by simpa using hmem z hz⟩
  obtain ⟨B,hB,hsize,g,u,ha,hin,hpre,J,hJ,hblock,hcov⟩ := hclass
  let axes : Place F.K → Pair P F := fun i b =>
    ⟨g i b,u i b,(ha i b).1,(ha i b).2⟩
  have hpass : Complete B axes id I (2*k) J.card (highCost t) (widthZ t) := by
    refine ⟨hpre,J,le_rfl,?_,hcov⟩
    intro r hr
    obtain ⟨hr',hj,hh⟩ := hblock r hr
    refine ⟨hr',⟨?_,?_⟩⟩
    · intro U hU hnum hi
      exact hj U hU hnum (fun i hi' j hj' he => hi hi' hj' (Nat.cast_injective (R:=ℝ) he))
    intro i hi c D hD hconst
    apply hh i hi D hD
    intro b x hx y hy
    cases c
    · exact hconst _ hx _ hy b (mem_univ _)
    · cases b
      · exact hconst _ hx _ hy true (mem_univ _)
      · exact hconst _ hx _ hy false (mem_univ _)
  have hup : Small.PairUpper P E (fee t*w) (highCost t) :=
    ⟨by unfold fee; positivity,by unfold highCost big; positivity,hE,
      fun U hu A ha => (hupper U hu A ha).1,fun U hu A ha => (hupper U hu A ha).2⟩
  obtain ⟨D,hD,hd,hcost,hits⟩ := sparse_residues (hq _ (by positivity) hdeg) hJ
    hpass hB hup le_rfl (big_one 100 t) hprod.1 hprod.2 hp (Levels.multiplicity _)
  have hcom : ∀ i∈I,B ⊆ (axes i).common i P :=
    fun i hi _ h => mem_filter.mpr ⟨hB h,hin i hi _ h⟩
  refine ⟨D,hD,hcost.trans (hc _ _ _ (Nat.cast_nonneg _) hw.le hsize),
    fixed_length_list (Axis.original rep false) (hD.trans hE) hd hcom hits
      (exp_pos _).le (big_pos' ..).le ?_ hpow⟩
  intro i hi
  exact (Nat.cast_le.mpr (card_le_card ((image_mono _) hD))).trans (hread i hi)
