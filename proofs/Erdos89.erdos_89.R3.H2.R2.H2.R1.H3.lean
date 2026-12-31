import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1
import Mathlib

/-!
低高度表示。依据 Liam Price 的 Lean 形式化，提取点集投影、加法组合、
消元和高度界的引理。次数、稀疏关联和差集界分别作为显式前提。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Apache-2.0
-/
section
noncomputable section
open Filter Finset Asymptotics
open scoped Classical
namespace Erdos89
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
-- Basic
theorem mem_distanceSet {P : Finset X} {r : ℝ} :
    r ∈ distanceSet P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r := by
  constructor
  · intro hr
    obtain ⟨⟨x,y⟩, hp, e⟩ := mem_image.mp hr
    obtain ⟨hx,hy,h⟩ := mem_offDiag.mp hp
    exact ⟨x,hx,y,hy,h,e⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,h⟩, rfl⟩
theorem distanceSet_mono {P Q : Finset X} (h : Q ⊆ P) :
    distanceSet Q ⊆ distanceSet P := by
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distanceSet.mp hd
  exact mem_distanceSet.mpr ⟨x,h hx,y,h hy,hne,rfl⟩
theorem distinctDistances_mono {P Q : Finset X} (h : Q ⊆ P) :
    distinctDistances Q ≤ distinctDistances P :=
  card_le_card (distanceSet_mono h)
theorem distinctDistances_pos {P : Finset X} (h : 2 ≤ P.card) :
    0 < distinctDistances P := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
  exact card_pos.mpr ⟨dist x y, mem_distanceSet.mpr ⟨x,hx,y,hy,hxy,rfl⟩⟩
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
variable {α β : Type*} [DecidableEq β]
-- Comparisons
def comparisons (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2
theorem mem_comparisons {S : Finset α} {f : α → β} {z : α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2 := by
  simp only [comparisons, mem_filter, mem_product, and_assoc]
theorem comparisons_mono {S T : Finset α} (h : S ⊆ T) (f : α → β) :
    comparisons S f ⊆ comparisons T f := by
  intro z hz
  obtain ⟨hx,hy,e⟩ := mem_comparisons.mp hz
  exact mem_comparisons.mpr ⟨h hx,h hy,e⟩
theorem comparisons_fiber (S : Finset α) (f : α → β) (b : β) :
    ((comparisons S f).filter fun z => f z.1 = b) =
      (S.filter (fun x => f x = b)) ×ˢ (S.filter (fun x => f x = b)) := by
  ext z
  simp only [mem_filter,mem_comparisons,mem_product]
  exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩ => ⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
    fun ⟨⟨hx,h⟩,hy,h'⟩ => ⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
theorem comparisons_card {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    (comparisons S f).card = ∑ b ∈ B, (S.filter fun x => f x = b).card ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := B)
    (s := comparisons S f) (fun z hz => h z.1 (mem_comparisons.mp hz).1)]
  exact sum_congr rfl fun b _ => by rw [comparisons_fiber, card_product, sq]
theorem comparisons_cs {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    S.card ^ 2 ≤ B.card * (comparisons S f).card := by
  rw [comparisons_card h, card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) h]
  exact sq_sum_le_card_mul_sum_sq
section Distances
variable {X : Type*} [MetricSpace X]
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
theorem vec_ne_zero {P : Finset ℂ} {p : Segment} (hp : p ∈ P.offDiag) : vec p ≠ 0 :=
  sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm
structure Motion where
  u : ℂ
  v : ℂ
  deriving DecidableEq
namespace Motion
def act (g : Motion) (z : ℂ) : ℂ := g.u * z + g.v
def domain (P : Finset ℂ) (g : Motion) : Finset ℂ :=
  P.filter fun z => g.act z ∈ P
def k (P : Finset ℂ) (g : Motion) : ℕ := (domain P g).card
theorem mem_domain {P : Finset ℂ} {g : Motion} {z : ℂ} :
    z ∈ domain P g ↔ z ∈ P ∧ g.act z ∈ P := mem_filter
theorem k_le (P : Finset ℂ) (g : Motion) : k P g ≤ P.card :=
  card_le_card (filter_subset ..)
theorem eq_of_agree {g h : Motion} {x y : ℂ} (hxy : x ≠ y)
    (hx : g.act x = h.act x) (hy : g.act y = h.act y) : g = h := by
  have du : g.u = h.u := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [mul_sub,mul_sub]
    unfold act at hx hy
    linear_combination hx - hy
  have dv : g.v = h.v := by
    unfold act at hx
    rw [du] at hx
    exact add_left_cancel hx
  cases g
  cases h
  exact Motion.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩
def ofPair (z : Comparison) : Motion :=
  ⟨vec z.2 / vec z.1, z.2.1 - (vec z.2 / vec z.1) * z.1.1⟩
theorem first (z : Comparison) : (ofPair z).act z.1.1 = z.2.1 := by
  unfold act ofPair
  simp
theorem second {z : Comparison} (h : vec z.1 ≠ 0) : (ofPair z).act z.1.2 = z.2.2 := by
  have he := div_mul_cancel₀ (vec z.2) h
  change vec z.2 / vec z.1 * z.1.2 + (z.2.1 - vec z.2 / vec z.1 * z.1.1) = _
  unfold vec at he ⊢
  linear_combination he
theorem unit {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    ‖(ofPair z).u‖ = 1 := by
  obtain ⟨h₁,h₂,e⟩ := mem_comparisons.mp h
  have hp : lengthOf z.1 ≠ 0 := by rw [← norm_vec]; exact norm_ne_zero_iff.mpr (vec_ne_zero h₁)
  change ‖vec z.2 / vec z.1‖ = 1
  rw [norm_div, norm_vec, norm_vec, ← e, div_self hp]
theorem source_matches {P : Finset ℂ} {z : Comparison}
    (h : z ∈ comparisons P.offDiag lengthOf) :
    z.1 ∈ (domain P (ofPair z)).offDiag := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h₁
  obtain ⟨hx',hy',_⟩ := mem_offDiag.mp h₂
  rw [mem_offDiag,mem_domain,mem_domain,first,second (vec_ne_zero h₁)]
  exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
theorem k_ge_two {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    2 ≤ k P (ofPair z) := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (source_matches h)
  exact one_lt_card.mpr ⟨_,hx,_,hy,hne⟩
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
def mass (P : Finset ℂ) (g : Motion) : ℝ := k P g
@[simp] theorem mem_matchesOf {E : Finset Segment} {g : Motion} {a : Segment} :
    a ∈ matchesOf E g ↔ a ∈ E ∧ g.act a.1 = a.2 := mem_filter
theorem mass_le (P : Finset ℂ) (g : Motion) : mass P g ≤ (P.card:ℝ) := Nat.cast_le.mpr (k_le ..)
theorem pop_full (P : Finset ℂ) (g : Motion) : pop (P ×ˢ P) g = mass P g := by
  have he : matchesOf (P ×ˢ P) g = (domain P g).image (fun x => (x,g.act x)) := by
    ext a
    simp only [mem_matchesOf,mem_product,mem_image,mem_domain]
    constructor
    · rintro ⟨⟨hx,hy⟩,ha⟩
      exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨hx,hy⟩,rfl⟩
  unfold pop
  rw [he,card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  rfl
def SparseCount (C : ℝ) : Prop :=
  ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P, ∀ (G : Finset Motion) (t N : ℝ),
    2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.u‖ = 1) → (∀ g ∈ G, t ≤ pop E g) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card
theorem sparse_of_pairs (h :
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
def W (n : ℕ) : ℝ := Real.log (L n)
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
def FieldModel (P : Finset ℂ) (d : ℝ) : Prop :=
  ∃ F : StableField, (F.degree : ℝ) ≤ d ∧ Nonempty (Realization P F)
def Degree : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    FieldModel P (100 * W n ^ 2)
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
section Sum
variable {α : Type*} {G : Finset α} {f : α → ℝ} {A l u : ℝ}
-- Dyadic
set_option maxHeartbeats 1600000 in
theorem dyadic_aux (ha : 0 ≤ A) (hl : 0 < l)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (m : ℕ) (hg : ∀ g ∈ G, l ≤ f g ∧ f g < l*2^m) :
    (∑ g ∈ G, f g ^ 2) ≤ 4*A*m ∧ (∑ g ∈ G, f g)*l ≤ 4*A := by
  induction m generalizing G l with
  | zero =>
    have : G = ∅ := eq_empty_iff_forall_notMem.mpr fun g h => by
      have he := hg g h
      simp only [pow_zero,mul_one] at he
      exact he.2.not_ge he.1
    simp [this,ha]
  | succ m ih =>
    let H := G.filter fun g => f g < l*2
    let J := G.filter fun g => ¬f g < l*2
    have hl' : l ≤ l*2 := by linarith
    have hn := h H (filter_subset _ _) l le_rfl (fun g h => (hg g (mem_filter.mp h).1).1)
    have hm (g) (hh : g ∈ H) := (mem_filter.mp hh).2.le
    have hp := sum_le_card_nsmul H (fun g => f g ^ 2) ((l*2)^2)
      (fun g hh => pow_le_pow_left₀ (hl.le.trans (hg g (mem_filter.mp hh).1).1) (hm g hh) 2)
    have hq := sum_le_card_nsmul H f (l*2) hm
    rw [nsmul_eq_mul] at hp hq
    have hsub : J ⊆ G := filter_subset ..
    obtain ⟨h₁,h₂⟩ := ih (G:=J) (l:=l*2) (hl.trans_le hl')
      (fun K hK t ht => h _ (hK.trans hsub) t (hl'.trans ht)) (by
        intro g hj
        refine ⟨le_of_not_gt (mem_filter.mp hj).2,?_⟩
        apply (hg g (hsub hj)).2.trans_eq
        rw [pow_succ]
        ring)
    have he (v : α → ℝ) : ∑ g ∈ G, v g = ∑ g ∈ H, v g + ∑ g ∈ J, v g :=
      (sum_filter_add_sum_filter_not ..).symm
    constructor
    · rw [he,Nat.cast_succ]
      linarith only [hp,h₁,hn]
    · rw [he]
      linarith only [mul_le_mul_of_nonneg_right hq hl.le,h₂,hn]
set_option maxHeartbeats 1600000 in
theorem dyadic (ha : 0 ≤ A) (hl : 0 < l) (hu : l ≤ u)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → t ≤ u → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (hg : ∀ g ∈ G, l ≤ f g ∧ f g ≤ u) :
    (∑ g ∈ G, f g ^ 2) ≤ 8*A*(1 + Real.log u - Real.log l) ∧
    (∑ g ∈ G, f g)*l ≤ 4*A := by
  have h₂ := Real.log_two_gt_d9
  have hu' := hl.trans_le hu
  let m := ⌊(Real.log u - Real.log l)/Real.log 2⌋₊ + 1
  have hlog := Real.log_le_log hl hu
  have hm : (m:ℝ) ≤ 2*(1+Real.log u-Real.log l) := by
    have hfloor := Nat.floor_le (show 0 ≤ (Real.log u - Real.log l)/Real.log 2 from
      div_nonneg (sub_nonneg.mpr hlog) (by linarith))
    have he : (Real.log u - Real.log l)/Real.log 2 ≤ 2*(Real.log u-Real.log l) := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
      nlinarith
    unfold m
    push_cast
    linarith
  have hmu : u < l*2^m := by
    rw [← Real.log_lt_log_iff hu' (by positivity),Real.log_mul hl.ne' (by positivity),
      Real.log_pow]
    have he : (Real.log u-Real.log l)/Real.log 2 < (m:ℝ) := by
      unfold m
      push_cast
      exact Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ (by linarith : 0 < Real.log 2)).mp he]
  have h' (H) (hh : H ⊆ G) (t) (ht : l ≤ t) (ht' : ∀ g ∈ H, t ≤ f g) :
      (H.card:ℝ)*t^2 ≤ A := by
    obtain he|⟨g,hg'⟩ := H.eq_empty_or_nonempty
    · simpa [he] using ha
    exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
  obtain ⟨h₁,h₂⟩ := dyadic_aux ha hl h' m
    (fun g hh => ⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*A)).trans_eq
    (by ring)),h₂⟩
end Sum
variable {C : ℝ} {G : Finset Motion} {P : Finset ℂ} {E : Finset Segment}
    {l u : ℝ}
theorem SparseCount.full_band (hC : SparseCount C) (hc : 0 ≤ C)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hl : 2 ≤ l) (hlu : l ≤ u)
    (hg : ∀ g ∈ G, l ≤ mass P g ∧ mass P g ≤ u) :
    (∑ g ∈ G, mass P g ^ 2) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, mass P g)*l ≤ 4*(C*P.card^3) := by
  apply dyadic (by positivity) (by linarith : 0 < l) hlu _ hg
  intro H hH t ht _ hG
  obtain he|⟨g,hg'⟩ := H.eq_empty_or_nonempty
  · simp only [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have ht' : 1 ≤ t := by linarith
  have hh := hC P (P ×ˢ P) (Subset.refl _) H t P.card (hl.trans ht)
    ((hG g hg').trans (mass_le ..)) (le_mul_of_one_le_right (Nat.cast_nonneg _) ht')
    (by rw [card_product,Nat.cast_mul,sq]) (fun _ h => hu _ (hH h))
    (fun g h => (hG g h).trans_eq (pop_full P g).symm)
  rw [card_product,Nat.cast_mul] at hh
  exact hh.trans_eq (by ring)
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
variable {C H : ℝ} {P : Finset ℂ} {G : Finset Motion}
-- Selective
def Middle (P : Finset ℂ) (H : ℝ) (g : Motion) : Prop :=
  ‖g.u‖ = 1 ∧ H^2 ≤ mass P g ∧ mass P g ≤ P.card/H^2
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
-- MotionCosts
abbrev all (P : Finset ℂ) := comparisons P.offDiag lengthOf
def left (z : Comparison) := (z.1.1,z.2.1)
def right (z : Comparison) := (z.1.2,z.2.2)
variable {P : Finset ℂ} {S : Finset Comparison} {G : Finset Motion} {C H : ℝ}
theorem left_mem {z : Comparison} (h : z ∈ all P) :
    left z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).1,(mem_offDiag.mp h₂).1⟩,first z⟩
theorem right_mem {z : Comparison} (h : z ∈ all P) :
    right z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).2.1,(mem_offDiag.mp h₂).2.1⟩,
    second (vec_ne_zero h₁)⟩
set_option maxHeartbeats 1600000 in
theorem motion_fibers (hs : S ⊆ all P) (hg : ∀ z ∈ S, ofPair z ∈ G)
    (E F : Motion → Finset Segment) (he : ∀ z ∈ S, left z ∈ E (ofPair z))
    (hf : ∀ z ∈ S, right z ∈ F (ofPair z)) :
    (S.card:ℝ) ≤ ∑ g ∈ G, pop (E g) g * pop (F g) g := by
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  unfold pop
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => (left z,right z))
  · intro z hz
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    have hz : z ∈ S := hz'
    exact mem_product.mpr ⟨mem_matchesOf.mpr ⟨he z hz,(mem_matchesOf.mp (left_mem (hs hz))).2⟩,
      mem_matchesOf.mpr ⟨hf z hz,(mem_matchesOf.mp (right_mem (hs hz))).2⟩⟩
  · intro z _ w _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h₁
    obtain ⟨hc,hd⟩ := Prod.mk.inj h₂
    exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
theorem count_motions (hs : S ⊆ all P) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, mass P g ^ 2 := by
  have h := motion_fibers hs (G:=S.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => P ×ˢ P) (fun _ => P ×ˢ P)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hs hz))).1)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hs hz))).1)
  simpa only [pop_full,sq] using h
theorem image_scale (hs : S ⊆ all P) (g) (hg : g ∈ S.image ofPair) :
    ‖g.u‖ = 1 ∧ 2 ≤ mass P g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ⟨unit (hs hz),by unfold mass; exact_mod_cast k_ge_two (hs hz)⟩
theorem SparseCount.cost_band (hC : SparseCount C) (hc : 0 ≤ C)
    (hs : S ⊆ all P) {l u : ℝ} (hl : 2 ≤ l) (hu : l ≤ u)
    (hg : ∀ z ∈ S, l ≤ mass P (ofPair z) ∧ mass P (ofPair z) ≤ u) :
    (S.card:ℝ) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l) := by
  apply (count_motions hs).trans
  apply (hC.full_band hc (fun g h => (image_scale hs g h).1) hl hu _).1
  intro g h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact hg z hz
set_option maxHeartbeats 1600000 in
theorem SparseCount.outside (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hs : S ⊆ all P) (hg : ∀ z ∈ S, ¬Middle P H (ofPair z)) :
    (S.card:ℝ) ≤ 64*C*P.card^3*Real.log H := by
  have hh : 0 < H := by linarith
  have hl := (Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hH))
  obtain he|⟨z,hz⟩ := S.eq_empty_or_nonempty
  · have : 0 ≤ Real.log H := by linarith
    rw [he,card_empty,Nat.cast_zero]
    positivity
  have hk (w) (hw : w ∈ S) : 2 ≤ mass P (ofPair w) := by
    unfold mass
    exact_mod_cast k_ge_two (hs hw)
  have hn := (hk z hz).trans (mass_le ..)
  have hn' : 0 < (P.card:ℝ) := by linarith
  let B (w : Comparison) := mass P (ofPair w) < H^2
  let l := max 2 ((P.card:ℝ)/H^2)
  have hl' : 2 ≤ l := le_max_left ..
  have hln : l ≤ P.card := max_le hn (div_le_self hn'.le (by nlinarith))
  have h1 := hC.cost_band hc ((filter_subset B S).trans hs) le_rfl
    (show 2 ≤ H^2 by nlinarith) (fun w h => ⟨hk w (mem_filter.mp h).1,(mem_filter.mp h).2.le⟩)
  have h2 := hC.cost_band hc ((filter_subset (fun w => ¬B w) S).trans hs) hl' hln (by
    intro w hw
    obtain ⟨hw',hb⟩ := mem_filter.mp hw
    refine ⟨max_le (hk _ hw') (le_of_not_ge fun he => ?_),mass_le ..⟩
    exact hg w hw' ⟨unit (hs hw'),le_of_not_gt hb,he⟩)
  have h3 := Real.log_le_log (show 0 < (P.card:ℝ)/H^2 by positivity)
    (show (P.card:ℝ)/H^2 ≤ l from le_max_right ..)
  rw [Real.log_div hn'.ne' (by positivity),Real.log_pow] at h3
  rw [Real.log_pow] at h1
  push_cast at h1 h3
  rw [← card_filter_add_card_filter_not (s:=S) B,Nat.cast_add]
  apply (add_le_add h1 h2).trans
  have h4 : (1+2*Real.log H-Real.log 2)+(1+Real.log P.card-Real.log l) ≤ 8*Real.log H :=
    by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8*(C*P.card^3))]
end Erdos89.Motion
end
end
section
noncomputable section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace Erdos89
-- Asymptotics
theorem L_pos {n : ℕ} (hn : 1 ≤ n) : 0 < L n := by
  apply Real.log_pos
  have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith
theorem L_mono {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : L n ≤ L m := by
  unfold L
  apply Real.log_le_log (by positivity)
  gcongr
theorem L_le_log {n : ℕ} (hn : 2 ≤ n) : L n ≤ 2 * Real.log (n : ℝ) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold L
  rw [Real.log_mul (by norm_num) (by positivity), two_mul]
  exact add_le_add_left (Real.log_le_log (by norm_num) h) _
theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
theorem tendsto_W : Tendsto W atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L
theorem ratio_le_iff {P : Finset ℂ} (hp : 1 ≤ P.card) (b : ℝ) :
    ratio P ≤ b ↔ (distinctDistances P : ℝ) ≤ b * P.card / Real.sqrt (L P.card) := by
  unfold ratio
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (Real.sqrt_pos.2 (L_pos hp))]
theorem ratio_subset {P Q : Finset ℂ} (hs : Q ⊆ P) (hQ : 1 ≤ Q.card) :
    ratio Q * (Q.card : ℝ) ≤ ratio P * P.card := by
  have hc := card_le_card hs
  have hp := hQ.trans hc
  unfold ratio
  rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul (by exact_mod_cast distinctDistances_mono hs)
    (Real.sqrt_le_sqrt (L_mono hQ hc)) (Real.sqrt_nonneg _) (by positivity)
end Erdos89
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
section Image
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {T : Finset α} {f : α → β} {b c : ℝ}
-- MotionMean
theorem occupancy (hf : ((T.image f).card:ℝ) ≤ b) (hc : 0 ≤ c)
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
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace Erdos89.Beck
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
-- Shrink
theorem det_update (x : V) (f : V →ₗ[ℂ] ℂ) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
  let b := Module.finBasis ℂ V
  let u := fun i => b.repr x i
  let v := fun i => f (b i)
  have he : LinearMap.toMatrix b b (f.smulRight x) =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
  have h : v ⬝ᵥ u = f x := by
    have h' := congrArg f (b.sum_repr x)
    rw [map_sum] at h'
    simpa [v,u,dotProduct,mul_comm] using h'
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
    Matrix.det_one_add_replicateCol_mul_replicateRow,h]
def shrink (x : V) : V →ₗ[ℂ] V := LinearMap.id +
  (innerₛₗ ℂ x).smulRight ((-1/2 : ℂ) • x)
theorem det_shrink {x : V} (hx : ‖x‖ = 1) :
    LinearMap.det (shrink x) = 1/2 := by
  rw [shrink,det_update,map_smul,smul_eq_mul]
  change 1 + -1 / 2 * inner ℂ x x = (1:ℂ) / 2
  rw [inner_self_eq_norm_sq_to_K,hx]
  norm_num
omit [FiniteDimensional ℂ V] in
theorem shrink_norm {x : V} (hx : ‖x‖ = 1) (y : V) :
    ‖shrink x y‖^2 = ‖y‖^2 - 3/4 * ‖inner ℂ x y‖^2 := by
  have he : shrink x y = y - (inner ℂ x y / 2) • x := by
    change y + inner ℂ x y • ((-1/2:ℂ) • x) = _
    rw [smul_smul,sub_eq_add_neg,← neg_smul,show inner ℂ x y * (-1/2) =
      -(inner ℂ x y/2) by ring]
  rw [he,norm_sub_sq (𝕜:=ℂ),inner_smul_right,← inner_conj_symm y x,norm_smul,hx,mul_one,
    div_mul_eq_mul_div,RCLike.mul_conj,norm_div]
  simp [← Complex.ofReal_pow]
  ring
def rescale (d : ℕ) : ℝ := 2 ^ ((d:ℝ)⁻¹)
theorem rescale_one (d : ℕ) : 1 ≤ rescale d :=
  Real.one_le_rpow (by norm_num) (by positivity)
def step (x : V) : V →ₗ[ℂ] V := (rescale (Module.finrank ℂ V) : ℂ) • shrink x
theorem step_det {x : V} (hx : ‖x‖ = 1) (hd : 0 < Module.finrank ℂ V) :
    LinearMap.det (step x) = 1 := by
  rw [step,LinearMap.det_smul,det_shrink hx,← Complex.ofReal_pow,rescale,
    Real.rpow_inv_natCast_pow (by norm_num) hd.ne']
  norm_num
def direction (y : V) := ((‖y‖:ℂ)⁻¹) • y
omit [FiniteDimensional ℂ V] in
theorem norm_direction {y : V} (hy : 1 ≤ ‖y‖) : ‖direction y‖ = 1 := by
  rw [direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (one_pos.trans_le hy).ne']
def cost (y : V) := Real.log (1 + ‖y‖^2)
omit [FiniteDimensional ℂ V] [InnerProductSpace ℂ V] in
theorem cost_nonneg (y : V) : 0 ≤ cost y :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
omit [FiniteDimensional ℂ V] in
theorem shrink_cost {x : V} (hx : ‖x‖ = 1) (y : V) :
    cost (shrink x y) - cost y ≤
      -(if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
  unfold cost
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [shrink_norm hx,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  split
  · rename_i hy
    have hy' := one_pos.trans_le hy
    rw [direction,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    field_simp
    nlinarith only [sq_nonneg ‖inner ℂ x y‖,
      mul_nonneg (show 0 ≤ ‖y‖^2-1 by nlinarith) (sq_nonneg ‖inner ℂ x y‖)]
  · linarith [sq_nonneg ‖inner ℂ x y‖]
omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 1600000 in
theorem step_cost {x : V} (hx : ‖x‖ = 1) (y : V) :
    cost (step x y) - cost y ≤ 2 / (Module.finrank ℂ V:ℝ) -
      (if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
  let d := Module.finrank ℂ V
  have r := rescale_one d
  have hr := one_pos.trans_le r
  have hh : cost (step x y) ≤ 2/(d:ℝ) + cost (shrink x y) := by
    have h₁ : 1 + ‖step x y‖^2 ≤ (rescale d)^2 * (1 + ‖shrink x y‖^2) := by
      rw [step,LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,
        mul_pow]
      nlinarith
    unfold cost
    apply (Real.log_le_log (by positivity) h₁).trans
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,rescale,
      Real.log_rpow (by norm_num)]
    apply add_le_add _ le_rfl
    push_cast
    rw [div_eq_mul_inv]
    nlinarith [Real.log_two_lt_d9,inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) d)]
  unfold d at hh
  linarith only [hh,shrink_cost hx y]
end Erdos89.Beck
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace Erdos89.Beck
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
omit [FiniteDimensional ℂ V] in
-- Isotropy
theorem bounded_in_span {S : Set V} {x : V} (h : x ∈ Submodule.span ℂ S) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → ‖A x‖ ≤ R := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1,fun _ ha => ha x hx⟩
  | zero => exact ⟨0,fun _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,fun A hA => ?_⟩
    rw [map_add]
    exact (norm_add_le ..).trans (add_le_add (ha _ hA) (hb _ hA))
  | smul c x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨‖c‖*a,fun A hA => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (ha A hA) (norm_nonneg _)
set_option maxHeartbeats 1600000 in
theorem det_bound (S : Set V) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → Submodule.span ℂ S = ⊤ →
    ‖LinearMap.det A‖ ≤ R := by
  by_cases hs : Submodule.span ℂ S = ⊤
  · let b := stdOrthonormalBasis ℂ V
    have h (i) : b i ∈ Submodule.span ℂ S := by rw [hs]; exact Submodule.mem_top
    choose f hf using fun i => bounded_in_span (h i)
    obtain ⟨R,hR⟩ := Finite.exists_le f
    refine ⟨(Fintype.card (Fin (Module.finrank ℂ V))).factorial • R^Fintype.card
      (Fin (Module.finrank ℂ V)),fun A ha _ => ?_⟩
    rw [← LinearMap.det_toMatrix b.toBasis]
    apply Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ)
    intro i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
    change ‖inner ℂ (b i) (A (b j))‖ ≤ R
    apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
    rw [b.norm_eq_one,one_mul]
    exact (hf j A ha).trans (hR j)
  · exact ⟨0,fun _ _ h => (hs h).elim⟩
variable {ι : Type}
theorem exceptional_bound (P : Finset ι) (v : ι → V) :
    ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, R < ‖LinearMap.det A‖ →
    Submodule.span ℂ (v '' (↑(P.filter fun i => ¬1 ≤ ‖A (v i)‖) : Set ι)) ≠ ⊤ := by
  choose f hf using (fun Q : ↥P.powerset => det_bound (v '' (Q.val : Set ι)))
  obtain ⟨R,hR⟩ := Finite.exists_le f
  refine ⟨R,?_⟩
  intro A ha hs
  let Q : ↥P.powerset := ⟨P.filter (fun i => ¬1 ≤ ‖A (v i)‖),mem_powerset.mpr (filter_subset ..)⟩
  apply ha.not_ge
  apply le_trans _ (hR Q)
  apply hf Q A _ hs
  rintro _ ⟨i,hi,rfl⟩
  exact le_of_not_ge (mem_filter.mp hi).2
set_option maxHeartbeats 1600000 in
theorem radial (P : Finset ι) (v : ι → V) (hd : 0 < Module.finrank ℂ V)
    (hp : P.Nonempty) :
    ∃ (A : V →ₗ[ℂ] V) (G : Finset ι), G ⊆ P ∧
      Submodule.span ℂ (v '' (↑(P \ G) : Set ι)) ≠ ⊤ ∧
      (∀ i ∈ G, ‖direction (A (v i))‖ = 1) ∧
      ∀ x : V, ‖x‖ = 1 → (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2) ≤
        12 * P.card / (Module.finrank ℂ V : ℝ) := by
  let d := Module.finrank ℂ V
  obtain ⟨R,hR⟩ := exceptional_bound P v
  let Φ (A : V →ₗ[ℂ] V) := ∑ i ∈ P, cost (A (v i))
  let S := Φ '' {A | R < ‖LinearMap.det A‖}
  have he : S.Nonempty := by
    let r := max R 1 + 1
    have hr : 1 ≤ r := by unfold r; linarith [le_max_right R 1]
    refine ⟨_,⟨(r:ℂ) • LinearMap.id,?_,rfl⟩⟩
    change R < ‖LinearMap.det ((r:ℂ) • LinearMap.id : V →ₗ[ℂ] V)‖
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hr)]
    have hr' : R < r := by unfold r; linarith [le_max_left R 1]
    exact hr'.trans_le (by simpa using pow_le_pow_right₀ hr (show 1 ≤ Module.finrank ℂ V from hd))
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨A,_,rfl⟩
    exact sum_nonneg (fun i _ => cost_nonneg _)
  have hε : 0 < (P.card:ℝ) / d := div_pos (Nat.cast_pos.mpr (card_pos.mpr hp)) (Nat.cast_pos.mpr hd)
  obtain ⟨_,⟨A,ha,rfl⟩,hA⟩ := exists_lt_of_csInf_lt he (lt_add_of_pos_right _ hε)
  let G := P.filter fun i => 1 ≤ ‖A (v i)‖
  refine ⟨A,G,filter_subset ..,?_,fun _ hi => norm_direction (mem_filter.mp hi).2,?_⟩
  · have h : P \ G = P.filter fun i => ¬1 ≤ ‖A (v i)‖ := by
      ext i
      simp [G]
      tauto
    rw [h]
    exact hR A ha
  intro x hx
  let B := (step x).comp A
  have hB : sInf S ≤ Φ B := by
    apply csInf_le hb
    refine ⟨B,?_,rfl⟩
    change R < ‖LinearMap.det ((step x).comp A)‖
    rw [LinearMap.det_comp,step_det hx hd,one_mul]
    exact ha
  have hh := sum_le_sum (s:=P) (fun i _ => step_cost hx (A (v i)))
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,← sum_filter] at hh
  change Φ B - Φ A ≤ (P.card:ℝ)*(2/d) -
    (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2)/4 at hh
  change _ ≤ 12 * P.card / (d:ℝ)
  simp only [div_eq_mul_inv] at hA hh ⊢
  linarith only [hh,hA,hB]
end Erdos89.Beck
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace Erdos89.Beck
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
variable {ι : Type}
-- Welch
def frame (S : Finset ι) (v : ι → V) (x : V) : V :=
  ∑ i ∈ S, inner ℂ (v i) x • v i
omit [FiniteDimensional ℂ V] in
theorem mul_inner (x y : V) : inner ℂ x y * inner ℂ y x = (‖inner ℂ x y‖:ℂ)^2 := by
  rw [← inner_conj_symm y x,RCLike.mul_conj]
  rfl
omit [FiniteDimensional ℂ V] in
theorem frame_diag (S : Finset ι) (v : ι → V) (x : V) :
    ‖inner ℂ (frame S v x) x‖ = ∑ i ∈ S, ‖inner ℂ (v i) x‖^2 := by
  have he : inner ℂ (frame S v x) x = (↑(∑ i ∈ S, ‖inner ℂ (v i) x‖^2) : ℂ) := by
    rw [frame,sum_inner,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left,inner_conj_symm,mul_comm,mul_inner,Complex.ofReal_pow]
  rw [he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
omit [FiniteDimensional ℂ V] in
theorem frame_sum (S : Finset ι) (v : ι → V) {α : Type} [Fintype α]
    (b : OrthonormalBasis α ℂ V) :
    (∑ j, ‖frame S v (b j)‖^2) = ∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2 := by
  apply Complex.ofReal_injective
  have hn (x : V) : (‖x‖:ℂ)^2 = inner ℂ x x := (inner_self_eq_norm_sq_to_K x).symm
  simp_rw [Complex.ofReal_sum,Complex.ofReal_pow,hn]
  simp_rw [frame,sum_inner,inner_sum,inner_smul_right,inner_smul_left,inner_conj_symm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = (∑ j, inner ℂ (v k) (b j) * inner ℂ (b j) (v i)) * inner ℂ (v i) (v k) := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [b.sum_inner_mul_inner,mul_comm,mul_inner]
theorem welch (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ V:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
  let b := stdOrthonormalBasis ℂ V
  have ht : (S.card:ℝ) = ∑ j, ‖inner ℂ (frame S v (b j)) (b j)‖ := by
    simp_rw [frame_diag]
    rw [sum_comm]
    simp_rw [b.sum_sq_norm_inner_left]
    rw [sum_congr rfl (g:= fun _ => (1:ℝ)) (fun i hi => by rw [hv i hi,one_pow])]
    simp
  conv_lhs => rw [ht]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [card_univ,Fintype.card_fin,← frame_sum S v b]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one,mul_one])) 2
theorem welch_subspace (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ W:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
  let u : ι → W := fun i => if h : i ∈ S then ⟨v i,hw i h⟩ else 0
  have he (i) (hi : i ∈ S) : (u i : V) = v i := by simp [u,hi]
  have hh := welch S u (fun i hi => by change ‖(u i : V)‖ = _; rw [he i hi,hv i hi])
  apply hh.trans_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  change ‖inner ℂ (u i : V) (u k : V)‖^2 = _
  rw [he i hi,he k hk]
def correlation (v : ι → V) (a : ι × ι) : ℝ := ‖inner ℂ (v a.1) (v a.2)‖^2
set_option maxHeartbeats 1600000 in
theorem welch_pairs (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) {r : ℕ}
    (hr : Module.finrank ℂ W ≤ r) (hs : 2*r ≤ S.card) :
    (S.card:ℝ)^2 ≤ 2*r*∑ a ∈ S.offDiag, correlation v a := by
  have h₁ := welch_subspace S v hv W hw
  have he : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
      S.card + ∑ a ∈ S.offDiag, correlation v a := by
    have he' : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
        ∑ a ∈ S ×ˢ S, correlation v a := (sum_product S S (correlation v)).symm
    rw [he',← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag]
    congr 1
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (by
      intro i hi
      simp [correlation,inner_self_eq_norm_sq_to_K,hv i hi])]
    simp
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hr)
    (sum_nonneg (fun i _ => sum_nonneg (fun k _ => sq_nonneg _))))
  rw [he] at h₂
  have hs' : 2*(r:ℝ) ≤ S.card := by exact_mod_cast hs
  linarith only [h₂,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg S.card)]
omit [FiniteDimensional ℂ V] in
theorem correlation_total (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    {c : ℝ} (h : ∀ x : V, ‖x‖ = 1 → (∑ i ∈ S, ‖inner ℂ x (v i)‖^2) ≤ c) :
    ∑ a ∈ S ×ˢ S, correlation v a ≤ S.card * c := by
  rw [sum_product]
  exact (sum_le_card_nsmul S _ c (fun i hi => h _ (hv _ hi))).trans_eq (nsmul_eq_mul ..)
end Erdos89.Beck
end
end
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Erdos89.Beck
-- Lift
abbrev Idx (t : ℕ) := Fin t × Fin t
abbrev Space (t : ℕ) := EuclideanSpace ℂ (Idx t)
variable {t : ℕ}
def basis (t : ℕ) := (EuclideanSpace.basisFun (Idx t) ℂ).toBasis
theorem dim_space (t : ℕ) : Module.finrank ℂ (Space t) = t^2 := by
  rw [Module.finrank_eq_card_basis (basis t)]
  simp [Idx,sq]
def lift (t : ℕ) (x y : ℂ) : Space t :=
  ∑ i : Idx t, (x^i.1.val * y^i.2.val) • basis t i
def linePoly (g : Motion) (i : Idx t) : ℂ[X] := X^i.1.val * (C g.u * X+C g.v)^i.2.val
theorem line_degree (g : Motion) (i : Idx t) : (linePoly g i).natDegree < 2*t := by
  have h : (C g.u * X+C g.v).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      simp
    · simp
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow,natDegree_pow]
  have := Nat.mul_le_mul_left i.2.val h
  omega
@[simp] theorem line_eval (g : Motion) (i : Idx t) (x : ℂ) :
    (linePoly g i).eval x = x^i.1.val * (g.act x)^i.2.val := by
  simp [linePoly,Motion.act]
def col (t : ℕ) (g : Motion) (k : ℕ) : Space t :=
  ∑ i : Idx t, (linePoly g i).coeff k • basis t i
theorem expand (g : Motion) (x : ℂ) :
    lift t x (g.act x) = ∑ k ∈ range (2*t), x^k • col t g k := by
  unfold col lift
  simp_rw [Finset.smul_sum]
  rw [sum_comm (s:=range (2*t))]
  apply sum_congr rfl
  intro i _
  rw [← line_eval,eval_eq_sum_range' (line_degree g i),sum_smul]
  apply sum_congr rfl
  intro k _
  rw [smul_smul,mul_comm]
theorem line_space (A : Space t →ₗ[ℂ] Space t) (g : Motion) :
    ∃ W : Submodule ℂ (Space t), Module.finrank ℂ W ≤ 2*t ∧
      ∀ x : ℂ, direction (A (lift t x (g.act x))) ∈ W := by
  let S := (range (2*t)).image (fun k => A (col t g k))
  let W := Submodule.span ℂ (S : Set (Space t))
  have hs : S.card ≤ 2*t := card_image_le.trans (card_range _).le
  refine ⟨W,(finrank_span_finset_le_card _).trans hs,?_⟩
  intro x
  unfold direction
  apply W.smul_mem
  rw [expand,map_sum]
  apply W.sum_mem
  intro k hk
  rw [map_smul]
  exact W.smul_mem _ (Submodule.subset_span (mem_image_of_mem _ hk))
def testPoly (a : Space t →ₗ[ℂ] ℂ) (g : Motion) :=
  ∑ i : Idx t, C (a (basis t i)) * linePoly g i
theorem test_degree (a : Space t →ₗ[ℂ] ℂ) (g : Motion) (ht : 0 < t) :
    (testPoly a g).natDegree < 2*t := by
  apply lt_of_le_of_lt (b:=2*t-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  have := line_degree g i
  omega
theorem test_eval (a : Space t →ₗ[ℂ] ℂ) (g : Motion) (x : ℂ) :
    (testPoly a g).eval x = a (lift t x (g.act x)) := by
  simp [testPoly,lift,eval_finsetSum,mul_comm]
theorem identically_zero (a : Space t →ₗ[ℂ] ℂ) (g : Motion)
    {S : Finset ℂ} (h : 2*t < S.card) (ht : 0 < t)
    (hS : ∀ x ∈ S, a (lift t x (g.act x)) = 0) (z : ℂ) : a (lift t z (g.act z)) = 0 := by
  have he := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (testPoly a g) S
    (fun x hx => by rw [test_eval,hS x hx]) ((test_degree a g ht).trans h)
  rw [← test_eval,he,eval_zero]
def series (f : Fin t → ℂ) : ℂ[X] := ∑ i, C (f i) * X^i.val
theorem series_degree (f : Fin t → ℂ) : (series f).natDegree ≤ t := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,natDegree_X_pow]
  exact i.isLt.le
theorem series_coeff {f : Fin t → ℂ} (h : series f = 0) (i : Fin t) : f i = 0 := by
  have hh := congrArg (fun p : ℂ[X] => p.coeff i.val) h
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
    if_neg (fun e => hji (Fin.ext e.symm))),if_pos rfl] at hh
  exact hh
def rowPoly (a : Space t →ₗ[ℂ] ℂ) (j : Fin t) : ℂ[X] :=
  series (fun i => a (basis t (i,j)))
def vertical (a : Space t →ₗ[ℂ] ℂ) (x : ℂ) : ℂ[X] :=
  series (fun j => (rowPoly a j).eval x)
theorem vertical_eval (a : Space t →ₗ[ℂ] ℂ) (x y : ℂ) :
    (vertical a x).eval y = a (lift t x y) := by
  simp only [vertical,rowPoly,series,lift,eval_finsetSum,eval_mul,eval_C,eval_pow,
    eval_X,map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
  rw [sum_comm (f:= fun i : Fin t => fun j : Fin t =>
    x^i.val * y^j.val * a (basis t (i,j)))]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring
set_option maxHeartbeats 1600000 in
theorem few_lines_through (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0)
    {x y : ℂ} (G : Finset Motion) (hg : ∀ g ∈ G, g.act x = y)
    (hz : ∀ g ∈ G, ∀ z, a (lift t z (g.act z)) = 0) : G.card ≤ t := by
  by_contra! ht
  have hv (z : ℂ) (hzx : z ≠ x) : vertical a z = 0 := by
    let f (g : G) := g.val.act z
    have hinj : Function.Injective f := by
      intro g h he
      exact Subtype.ext (Motion.eq_of_agree hzx he
        ((hg g.val g.property).trans (hg h.val h.property).symm))
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro g
      rw [vertical_eval]
      exact hz _ g.property z
    · rw [Fintype.card_coe]
      exact lt_of_le_of_lt (series_degree _) ht
  have hr (j : Fin t) : rowPoly a j = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton x).infinite_compl.mono
    intro z hzx
    rw [Set.mem_ofPred,eval_zero]
    exact series_coeff (hv z hzx) j
  apply ha
  apply (basis t).ext
  rintro ⟨i,j⟩
  exact series_coeff (hr j) i
end Erdos89.Beck
end
end
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Erdos89.Beck
-- RichLines
def sectionOf (P : Finset ℂ) (f : ℂ → ℂ) (g : Motion) :=
  P.filter fun x => g.act x = f x
variable {P G : Finset ℂ} {f : ℂ → ℂ} {g : Motion} {x : ℂ} {t m : ℕ}
@[simp] theorem mem_section {x} : x ∈ sectionOf P f g ↔ x ∈ P ∧ g.act x = f x := mem_filter
set_option maxHeartbeats 1600000 in
theorem many_good (A : Space t →ₗ[ℂ] Space t)
    (h : ∀ x ∈ G, ‖direction (A (lift t x (f x)))‖ = 1)
    (hsize : 8*t ≤ (sectionOf P f g).card)
    (hb : (sectionOf (P \ G) f g).card ≤ 2*t) :
    ((sectionOf P f g).card:ℝ)^2 ≤ 16*t * ∑ a ∈ (sectionOf G f g).offDiag,
      correlation (fun x => direction (A (lift t x (f x)))) a := by
  have hh : sectionOf P f g ⊆ sectionOf (P \ G) f g ∪ sectionOf G f g := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_section.mp hx
    by_cases hg : x ∈ G
    · exact mem_union_right _ (mem_section.mpr ⟨hg,he⟩)
    exact mem_union_left _ (mem_section.mpr ⟨mem_sdiff.mpr ⟨hx,hg⟩,he⟩)
  have hc := (card_le_card hh).trans (card_union_le ..)
  have hs : ((sectionOf P f g).card:ℝ) ≤ 2*(sectionOf G f g).card := by
    exact_mod_cast (show (sectionOf P f g).card ≤ 2*(sectionOf G f g).card by omega)
  obtain ⟨W,hw,hmem⟩ := line_space A g
  let u (x : ℂ) := direction (A (lift t x (f x)))
  have he (x) (hx : x ∈ sectionOf G f g) : u x ∈ W := by
    unfold u
    rw [← (mem_section.mp hx).2]
    exact hmem x
  have hp := welch_pairs (sectionOf G f g) u (fun x hx => h _ (mem_section.mp hx).1)
    W he hw (by omega)
  push_cast at hp
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
  unfold u at hp
  linarith only [hp]
theorem line_sums (U : Finset Motion) (G : Finset ℂ) (f : ℂ → ℂ)
    (w : Segment → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ g ∈ U, ∑ a ∈ (sectionOf G f g).offDiag, w a) ≤ ∑ a ∈ G ×ˢ G, w a := by
  have hd : (U : Set Motion).PairwiseDisjoint (fun g => (sectionOf G f g).offDiag) := by
    intro g _ h _ hne
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨hx,hy,hne'⟩ := mem_offDiag.mp ha
    obtain ⟨hx',hy',-⟩ := mem_offDiag.mp ha'
    exact hne (Motion.eq_of_agree hne'
      ((mem_section.mp hx).2.trans (mem_section.mp hx').2.symm)
      ((mem_section.mp hy).2.trans (mem_section.mp hy').2.symm))
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hw a)
  apply biUnion_subset.mpr
  intro g _ a ha
  obtain ⟨hx,hy,-⟩ := mem_offDiag.mp ha
  exact mem_product.mpr ⟨(mem_section.mp hx).1,(mem_section.mp hy).1⟩
set_option maxHeartbeats 1600000 in
theorem bad_sums (U : Finset Motion) (ht : 0 < t)
    (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0) (hz : ∀ x ∈ P \ G, a (lift t x (f x)) = 0)
    (hu : ∀ g ∈ U, 2*t < (sectionOf (P \ G) f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, (sectionOf P f g).card ^ 2) ≤ m * (P.card * t) := by
  have hzero (g) (hg : g ∈ U) (z) : a (lift t z (g.act z)) = 0 := by
    apply identically_zero a g (hu g hg) ht _ z
    intro y hy
    obtain ⟨hy,he⟩ := mem_section.mp hy
    rw [he]
    exact hz y hy
  have hn : ∑ g ∈ U, (sectionOf P f g).card ≤ P.card*t := by
    unfold sectionOf
    simp_rw [card_filter]
    rw [sum_comm]
    apply (sum_le_card_nsmul P _ t ?_).trans_eq (smul_eq_mul ..)
    intro x _
    rw [← card_filter]
    exact few_lines_through a ha _ (fun _ h => (mem_filter.mp h).2)
      (fun _ h => hzero _ (mem_filter.mp h).1)
  apply le_trans _ (Nat.mul_le_mul_left m hn)
  rw [mul_sum]
  exact sum_le_sum fun g hg => by rw [sq]; exact Nat.mul_le_mul_right _ (hm g hg)
set_option maxHeartbeats 1600000 in
theorem rich_lines (hp : P.Nonempty) (ht : 0 < t) (U : Finset Motion)
    (hu : ∀ g ∈ U, 8*t ≤ (sectionOf P f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, ((sectionOf P f g).card:ℝ)^2) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t) := by
  obtain ⟨A,G,hG,hbad,h₁,h₂⟩ := radial P (fun x => lift t x (f x))
    (by rw [dim_space]; positivity) hp
  let d (g : Motion) := (sectionOf (P \ G) f g).card ≤ 2*t
  let I := U.filter d
  let J := U.filter (fun g => ¬d g)
  let u (x) := direction (A (lift t x (f x)))
  have hi : ∑ g ∈ I, ((sectionOf P f g).card:ℝ)^2 ≤ 192 * P.card^2 / t := by
    have hw := correlation_total G u h₁ h₂
    rw [dim_space,Nat.cast_pow] at hw
    have hle : (G.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hG)
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    calc
      _ ≤ ∑ g ∈ I, 16*t * ∑ a ∈ (sectionOf G f g).offDiag, correlation u a :=
        sum_le_sum fun g h => many_good A h₁ (hu g (mem_filter.mp h).1) (mem_filter.mp h).2
      _ ≤ 16*t * ((G.card:ℝ) * (12*P.card/(t:ℝ)^2)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((line_sums I G f _ (fun _ => sq_nonneg _)).trans hw) (by positivity)
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle
          (by positivity : 0 ≤ 12*P.card/(t:ℝ)^2)) (by positivity : 0 ≤ 16*(t:ℝ))).trans_eq
        field_simp
        ring
  obtain ⟨a,ha,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hbad)
  have hj : ∑ g ∈ J, ((sectionOf P f g).card:ℝ)^2 ≤ m * ((P.card:ℝ)*t) := by
    have hj' : ∑ g ∈ J, (sectionOf P f g).card^2 ≤ m * (P.card*t) :=
      bad_sums (G:=G) J ht a ha (fun x hx => hker (Submodule.subset_span ⟨x,hx,rfl⟩))
        (fun g h => lt_of_not_ge (mem_filter.mp h).2) (fun g h => hm g (mem_filter.mp h).1)
    exact_mod_cast hj'
  rw [← sum_filter_add_sum_filter_not U d]
  exact add_le_add hi hj
def join (f : ℂ → ℂ) (p : Segment) := Motion.ofPair (p,(f p.1,f p.2))
theorem join_hits {p : Segment} (h : p ∈ P.offDiag) (f : ℂ → ℂ) :
    p ∈ (sectionOf P f (join f p)).offDiag := by
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
  exact mem_offDiag.mpr ⟨mem_section.mpr ⟨hx,Motion.first (p,(f p.1,f p.2))⟩,
    mem_section.mpr ⟨hy,Motion.second (z:=(p,(f p.1,f p.2))) (vec_ne_zero h)⟩,hxy⟩
set_option maxHeartbeats 1600000 in
theorem rich_pairs (hp : P.Nonempty) (ht : 0 < t)
    (hm : ∀ g, (sectionOf P f g).card ≤ m) :
    (((P.offDiag.filter fun p => 8*t ≤ (sectionOf P f (join f p)).card).card):ℝ) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t) := by
  let S := P.offDiag.filter fun p => 8*t ≤ (sectionOf P f (join f p)).card
  let U := S.image (join f)
  have hu (g) (hg : g ∈ U) : 8*t ≤ (sectionOf P f g).card := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact (mem_filter.mp hp).2
  apply le_trans _ (rich_lines hp ht U hu (fun g _ => hm g))
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=U) (f:=join f)
    (fun _ h => mem_image_of_mem _ h),Nat.cast_sum]
  apply sum_le_sum
  intro g _
  have he : S.filter (fun p => join f p = g) ⊆ (sectionOf P f g).offDiag := by
    intro p h
    obtain ⟨hp,rfl⟩ := mem_filter.mp h
    exact join_hits (mem_filter.mp hp).1 f
  have hc := card_le_card he
  rw [offDiag_card] at hc
  exact_mod_cast hc.trans (show _ ≤ (sectionOf P f g).card^2 by rw [sq]; omega)
end Erdos89.Beck
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion
variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}
variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ}
variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}
section Generic
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
  {T : Finset α} {f : α → β} {d M : ℝ}
-- RegularStamps
theorem count_by {I : Finset β} (h : ∀ x ∈ T, f x ∈ I) (hi : (I.card:ℝ) ≤ d)
    (hm : 0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → (B.card:ℝ) ≤ M) :
    (T.card:ℝ) ≤ d*M := by
  have he : T.image f ⊆ I := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact h x hx
  exact occupancy ((Nat.cast_le.mpr (card_le_card he)).trans hi) hm fun x _ =>
    ht _ (filter_subset ..) (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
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
variable {x y a b c : ℝ}
theorem mono (h : Cap x a) (ha : a ≤ b) : Cap x b := ⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
theorem lt (h : Cap x a) (ha : a < b) : x < exp b := h.le.trans_lt (exp_lt_exp.mpr ha)
theorem out (h : Cap x a) (ha : a ≤ b) : x ≤ exp b := (h.mono ha).le
theorem unit (x : ℝ) : Cap (exp x) x := ⟨(exp_pos x).le,le_rfl⟩
theorem one : Cap 1 0 := ⟨zero_le_one,by simp⟩
theorem small (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap x 100 := by
  refine ⟨hx,hx'.trans ?_⟩
  calc
    (10:ℝ)^24 ≤ 2^100 := by norm_num
    _ ≤ exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9]) _
    _ = exp 100 := by rw [← Real.exp_nat_mul];norm_num
theorem mul (hx : Cap x a) (hy : Cap y b) : Cap (x*y) (a+b) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg, (mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
    (exp_add _ _).symm⟩
theorem pow (hx : Cap x a) (n : ℕ) : Cap (x^n) (n*a) :=
  ⟨pow_nonneg hx.nonneg _, (pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
theorem neg (a : ℝ) : Cap (exp a)⁻¹ (-a) := by rw [← exp_neg];exact unit _
theorem div (hx : Cap x a) (b : ℝ) : Cap (x / exp b) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul (neg b)
theorem div_pow (hx : Cap x a) (b : ℝ) (n : ℕ) : Cap (x / exp b ^ n) (a-n*b) := by
  rw [← Real.exp_nat_mul]
  exact hx.div _
theorem sqrt (hx : Cap x a) : Cap (√x) (a/2) :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
theorem add (hx : Cap x a) (hy : Cap y b) : Cap (x+y) (max a b+1) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  apply (add_le_add (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
  rw [← mul_two,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
theorem ceil (hx : Cap x a) (ha : 0 ≤ a) : Cap (⌈x⌉₊:ℝ) (a+1) := by
  have h := hx.add one
  rw [max_eq_left ha] at h
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hx.nonneg).le.trans h.le⟩
end Cap
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module MeasureTheory Metric
variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : Finset α} {f : α → V} {R r : ℝ}
-- Volumetric
set_option maxHeartbeats 1600000 in
theorem packing (hr : 0 < r) (hrR : r ≤ R)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ R)
    (hs : (↑S : Set α).Pairwise (fun i j => r ≤ dist (f i) (f j))) :
    (S.card:ℝ) ≤ (6*R/r)^finrank ℝ V := by
  let := FiniteDimensional.proper ℝ V
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  let B := fun i => closedBall (f i) (r/3)
  have hd : (↑S : Set α).PairwiseDisjoint B := by
    intro i hi j hj hn
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have h₃ := mem_closedBall.mp h₁
    have h₄ := mem_closedBall.mp h₂
    linarith [dist_triangle_left (f i) (f j) x,dist_comm x (f i),dist_comm x (f j),
      hs hi hj hn]
  have hc : (⋃ i ∈ S, B i) ⊆ closedBall 0 (2*R) := by
    apply Set.iUnion₂_subset
    intro i hi
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith [hf i hi]
  have h := measureReal_mono (μ:=μ) hc (isCompact_closedBall _ _).measure_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
      (fun _ _ => (isCompact_closedBall _ _).measure_lt_top.ne)] at h
  have hR := hr.trans_le hrR
  simp only [B, Measure.addHaar_real_closedBall μ _ (show 0 ≤ r/3 by positivity),
    Measure.addHaar_real_closedBall μ _ (show 0 ≤ 2*R by positivity),sum_const,nsmul_eq_mul] at h
  have hp : 0 < μ.real (ball 0 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne'
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  rw [← mul_assoc] at h
  have ht := le_of_mul_le_mul_right h hp
  rw [show 6*R/r = 2*R/(r/3) by ring,div_pow,le_div_iff₀ (by positivity)]
  exact ht
set_option maxHeartbeats 1600000 in
theorem finite_net [DecidableEq α] {X : Type*} [PseudoMetricSpace X] (S : Finset α)
    (f : α → X) (hr : 0 < r) :
    ∃ B ⊆ S, (↑B : Set α).Pairwise (fun i j => r ≤ dist (f i) (f j)) ∧
      ∀ i ∈ S, ∃ j ∈ B, dist (f i) (f j) < r := by
  let D := fun i j => r ≤ dist (f i) (f j)
  let E := S.powerset.filter fun B : Finset α => (↑B : Set α).Pairwise D
  have h₀ : E.Nonempty := ⟨∅,by simp [E]⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image E card h₀
  obtain ⟨hB,hD⟩ := mem_filter.mp hB
  have hb := mem_powerset.mp hB
  refine ⟨B,hb,hD,?_⟩
  intro i hi
  by_contra! hn
  have he : i ∉ B := fun h => hr.not_ge ((hn i h).trans_eq (dist_self _))
  have hi' : insert i B ∈ E := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hi hb),?_⟩
    have : Std.Symm D := ⟨fun a b ha => by unfold D at ha ⊢; rwa [dist_comm]⟩
    rw [coe_insert,Set.pairwise_insert_of_symm]
    exact ⟨hD,fun j hj _ => hn j hj⟩
  have hlt := hmax _ hi'
  rw [card_insert_of_notMem he] at hlt
  omega
theorem volume_bound [DecidableEq α] (S : Finset α) (f : α → V) {m : ℕ}
    (hr : 0 < r) (hrR : r ≤ R) (hf : ∀ i ∈ S, ‖f i‖ ≤ R)
    (hm : ∀ j ∈ S, (S.filter fun i => dist (f i) (f j) < r).card ≤ m) :
    (S.card:ℝ) ≤ (6*R/r)^finrank ℝ V * m := by
  obtain ⟨B,hb,hsep,hcov⟩ := finite_net S f hr
  let F := fun j => S.filter fun i => dist (f i) (f j) < r
  have hs : S ⊆ B.biUnion F := by
    intro i hi
    obtain ⟨j,hj,h⟩ := hcov i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,h⟩⟩
  have h₀ := (card_le_card hs).trans (card_biUnion_le_card_mul B F m (fun j h => hm j (hb h)))
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr h₀
  rw [Nat.cast_mul] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (packing hr hrR (fun i h => hf i (hb h)) hsep) (Nat.cast_nonneg _))
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
-- ShortBasis
def space (f : G → V) (A : Finset G) :=
  Submodule.span ℝ (f '' (↑A : Set G))
omit [FiniteDimensional ℝ V] in
theorem mem_space (f : G → V) {a : G} (ha : a ∈ A) : f a ∈ space f A :=
  Submodule.subset_span ⟨a,ha,rfl⟩
omit [FiniteDimensional ℝ V] in
theorem space_mono (f : G → V) {B : Finset G} (h : A ⊆ B) :
    space f A ≤ space f B :=
  Submodule.span_mono (Set.image_mono h)
omit [FiniteDimensional ℝ V] in
theorem space_le {W : Submodule ℝ V} (h : ∀ a ∈ A, f a ∈ W) : space f A ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨a,ha,rfl⟩; exact h _ ha)
variable [DecidableEq G]
omit [FiniteDimensional ℝ V] in
theorem space_insert (f : G → V) (A : Finset G) (a : G) :
    space f (insert a A) = space f A ⊔ ℝ ∙ f a := by
  unfold space
  rw [coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]
set_option maxHeartbeats 1600000 in
theorem step_basis (h : 0 < finrank ℝ (space f A)) :
    ∃ v ∈ A, ∃ B ⊆ A, f v ∉ space f B ∧
      finrank ℝ (space f B) + 1 = finrank ℝ (space f A) ∧
      (∀ a ∈ B, ‖f a‖ ≤ ‖f v‖) ∧
      ∀ x ∈ A, ‖f x‖ < ‖f v‖ → f x ∈ space f B := by
  let E := A.powerset.filter fun B => space f B = space f A
  let g := fun x => 1 + ‖f x‖
  obtain ⟨S,hS,hmin⟩ := exists_min_image E (fun B => ∑ a ∈ B, g a)
    (show E.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩⟩)
  obtain ⟨hs,he⟩ := mem_filter.mp hS
  have hs' := mem_powerset.mp hs
  have hn : S.Nonempty := by
    by_contra! h'
    rw [← he,h'] at h
    rw [space, Finset.coe_empty,Set.image_empty,Submodule.span_empty,finrank_bot] at h
    omega
  obtain ⟨v,hv,hmax⟩ := exists_max_image S (fun a => ‖f a‖) hn
  let B := S.erase v
  have hb : B ⊆ A := (erase_subset _ _).trans hs'
  have hS : space f B ⊔ ℝ ∙ f v = space f A := by
    rw [← space_insert, show insert v B = S from insert_erase hv,he]
  have hsum : ∑ i ∈ S, g i = g v + ∑ i ∈ B, g i := (add_sum_erase _ _ hv).symm
  have hv' : f v ∉ space f B := by
    intro ht
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)] at hS
    have e := hmin B (mem_filter.mpr ⟨mem_powerset.mpr hb,hS⟩)
    rw [hsum] at e
    have hg : 0 < g v := by unfold g; positivity
    linarith
  have hr : finrank ℝ (space f B)+1 = finrank ℝ (space f A) := by
    rw [← hS,Submodule.finrank_sup_span_singleton hv']
  refine ⟨v,hs' hv,B,hb,hv',hr,fun a ha => hmax _ (mem_erase.mp ha).2,?_⟩
  intro x hx hlt
  by_contra ht
  have hxb : x ∉ B := fun hx => ht (mem_space f hx)
  have hx' : insert x B ⊆ A := insert_subset hx hb
  have he' : space f (insert x B) = space f A := by
    apply Submodule.eq_of_le_of_finrank_le (space_mono f hx')
    rw [space_insert,Submodule.finrank_sup_span_singleton ht,hr]
  have hcmp := hmin (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr hx',he'⟩)
  rw [hsum,sum_insert hxb] at hcmp
  unfold g at hcmp
  linarith
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
variable [AddCommGroup G] [DecidableEq G] {R r : ℝ}
-- Phase
structure Phase (f : G → V) : Prop where
  zero : f 0 = 0
  norm : ∀ x, ‖f x‖ ≤ 4
  add : ∀ a b, ‖f a + f b‖ ≤ 1 → f (a+b) = f a + f b
  sub : ∀ a b, ‖f a - f b‖ ≤ 1 → f (a-b) = f a - f b
theorem cluster (hr : 0 < r) (hrR : r ≤ R)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R) {B : Finset G}
    (hB : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < r → a-b ∈ B) :
    (A.card:ℝ) ≤ (6*R/r)^finrank ℝ (space f A) * B.card := by
  let F : G → space f A := fun a => if h : a ∈ A then ⟨f a,mem_space f h⟩ else 0
  have he (a) (h : a ∈ A) : (F a:V) = f a := by simp [F,h]
  apply volume_bound A F hr hrR
  · intro a ha
    change ‖(F a:V)‖ ≤ R
    rw [he a ha]
    exact hA a ha
  intro b hb
  apply card_le_card_of_injOn (fun a => a-b)
  · intro a ha
    obtain ⟨ha',hd⟩ := mem_filter.mp ha
    have heq : ‖f a - f b‖ < r := by
      rw [← he a ha',← he b hb,← dist_eq_norm]
      exact hd
    exact hB a b ha' hb heq
  exact fun _ _ _ _ e => sub_left_inj.mp e
variable [Fintype G]
def smallBall (f : G → V) (r : ℝ) : Finset G := univ.filter fun x => ‖f x‖ ≤ r
theorem Phase.first (hf : Phase f) :
    (Fintype.card G:ℝ) ≤ 24^finrank ℝ V * (smallBall f 1).card := by
  have h : (Fintype.card G:ℝ) ≤ (6*4/1:ℝ)^finrank ℝ V * (smallBall f 1).card := by
    rw [← card_univ]
    apply volume_bound univ f (by norm_num) (by norm_num) (fun a _ => hf.norm a)
    intro b _
    apply card_le_card_of_injOn (fun a => a-b)
    · intro a ha
      have he := (mem_filter.mp ha).2
      rw [dist_eq_norm] at he
      exact mem_filter.mpr ⟨mem_univ _,by rw [hf.sub a b he.le]; exact he.le⟩
    exact fun _ _ _ _ e => sub_left_inj.mp e
  norm_num at h
  exact h
omit [Fintype G] in
set_option maxHeartbeats 1600000 in
theorem Phase.step (hf : Phase f) (h : 0 < finrank ℝ (space f A)) (hR : R ≤ 1)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R)
    (hc : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < R → a-b ∈ A) :
    ∃ v ∈ A, ∃ B ⊆ A, 0 < ‖f v‖ ∧ f v ∉ space f B ∧
      finrank ℝ (space f B) + 1 = finrank ℝ (space f A) ∧
      (∀ a ∈ B, ‖f a‖ ≤ ‖f v‖) ∧
      (∀ a b, a ∈ B → b ∈ B → ‖f a - f b‖ < ‖f v‖ → a-b ∈ B) ∧
      (A.card:ℝ) ≤ (6*R/‖f v‖)^finrank ℝ (space f A) * B.card := by
  obtain ⟨v,hv,S,hs,hn,he,hm,hh⟩ := step_basis h
  have hp := norm_pos_iff.mpr (show f v ≠ 0 from fun h => hn (h.symm ▸ (space f S).zero_mem))
  have hr := hA v hv
  let B := A.filter fun i => ‖f i‖ ≤ ‖f v‖ ∧ f i ∈ space f S
  have hb : B ⊆ A := filter_subset _ _
  have hsp : space f B = space f S := by
    apply le_antisymm
    · exact space_le (fun a ha => (mem_filter.mp ha).2.2)
    apply space_mono
    exact fun i hi => mem_filter.mpr ⟨hs hi,hm _ hi,mem_space f hi⟩
  have hmem (a b) (ha : a ∈ A) (hd : b ∈ A) (hab : ‖f a - f b‖ < ‖f v‖) :
      a-b ∈ B := by
    have hx := hc a b ha hd (hab.trans_le hr)
    have hy : ‖f (a-b)‖ < ‖f v‖ := by
      rw [hf.sub _ _ (hab.le.trans (hr.trans hR))]
      exact hab
    exact mem_filter.mpr ⟨hx,hy.le,hh _ hx hy⟩
  refine ⟨v,hv,B,hb,hp,by rw [hsp]; exact hn,by rw [hsp]; exact he,
    fun _ ha => (mem_filter.mp ha).2.1,fun a b ha hb' => hmem a b (hb ha) (hb hb'),?_⟩
  exact cluster hp hr hA hmem
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
variable [AddCommGroup G] [DecidableEq G]
-- Progression
def interval (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem interval_card (m : ℕ) : (interval m).card = 2*m+1 := by
  rw [interval,Int.card_Icc]
  omega
theorem interval_abs {m : ℕ} {i : ℤ} (hi : i ∈ interval m) : |(i:ℝ)| ≤ m := by
  have h := mem_Icc.mp hi
  exact_mod_cast (abs_le.mpr h : |i| ≤ (m:ℤ))
def extend (B : Finset G) (v : G) (m : ℕ) :=
  (interval m ×ˢ B).image fun p => p.1 • v + p.2
theorem mem_extend {B : Finset G} {v x : G} {m : ℕ} :
    x ∈ extend B v m ↔ ∃ i ∈ interval m, ∃ b ∈ B, i • v + b = x := by
  simp only [extend,mem_image,Prod.exists,mem_product]
  grind
inductive Boxed : ℕ → Finset G → Prop where
  | base {B : Finset G} (h₀ : 0 ∈ B) (hB : ∀ a ∈ B, ∀ b ∈ B, a-b ∈ B) : Boxed 0 B
  | step {k : ℕ} {B : Finset G} (v : G) (m : ℕ) (h : Boxed k B)
      (he : (extend B v m).card = (2*m+1)*B.card) : Boxed (k+1) (extend B v m)
theorem Boxed.zero_mem {B : Finset G} {k : ℕ} (h : Boxed k B) : 0 ∈ B := by
  induction h with
  | base h _ => exact h
  | step v m _ _ ih => exact mem_extend.mpr ⟨0,by simp [interval],0,ih,by simp⟩
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.nat (hf : Phase f) (v : G) (n : ℕ) (h : (n:ℝ)*‖f v‖ ≤ 1) :
    f (n • v) = n • f v := by
  induction n with
  | zero => simp [hf.zero]
  | succ n ih =>
    have h' : (n:ℝ) * ‖f v‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (norm_nonneg _)).trans h
    rw [succ_nsmul, hf.add, ih h',succ_nsmul]
    rw [ih h',← succ_nsmul]
    exact norm_nsmul_le.trans h
omit [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.int (hf : Phase f) (v : G) (n : ℤ) (h : |(n:ℝ)| *‖f v‖ ≤ 1) :
    f (n • v) = (n:ℝ) • f v := by
  rw [Int.cast_smul_eq_zsmul]
  obtain ⟨k,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [natCast_zsmul,natCast_zsmul]
    exact hf.nat v _ (by simpa using h)
  have h' : (k:ℝ)*‖f v‖ ≤ 1 := by simpa using h
  rw [neg_smul,natCast_zsmul,neg_smul,natCast_zsmul,← zero_sub,hf.sub]
  · rw [hf.zero,hf.nat v _ h',zero_sub]
  rw [hf.zero,hf.nat v _ h',zero_sub,norm_neg]
  exact norm_nsmul_le.trans h'
omit [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.inject {v : G} {W : Submodule ℝ V} (hn : f v ∉ W)
    {a b : G} (ha : f a ∈ W) (hb : f b ∈ W)
    {i j : ℤ} (h : i • v + a = j • v + b)
    (he : (i:ℝ) • f v + f a = (j:ℝ) • f v + f b) : (i,a) = (j,b) := by
  have he' : (i:ℝ) = j := by
    by_contra hi
    have hu : ((i:ℝ) - (j:ℝ)) • f v = f b - f a := by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm] using he
    exact hn ((W.smul_mem_iff (sub_ne_zero.mpr hi)).mp (hu.symm ▸ W.sub_mem hb ha))
  have hi : i = j := by exact_mod_cast he'
  subst i
  rw [add_left_cancel h]
omit [FiniteDimensional ℝ V] in
set_option maxHeartbeats 1600000 in
theorem Phase.extend_card (hf : Phase f) {B : Finset G} {W : Submodule ℝ V}
    {v : G} {δ : ℝ} {m k : ℕ} (hn : f v ∉ W)
    (hp : (k+1:ℝ)*δ ≤ 1) (hδ : 0 ≤ δ) (hm : m*‖f v‖ ≤ δ)
    (hb : ∀ b ∈ B, f b ∈ W ∧ ‖f b‖ ≤ k*δ) :
    (extend B v m).card = (2*m+1)*B.card ∧
      ∀ z ∈ extend B v m, ‖f z‖ ≤ (k+1:ℝ)*δ ∧ f z ∈ W ⊔ ℝ ∙ f v := by
  have he {i : ℤ} {b : G} (hi : i ∈ interval m) (hx : b ∈ B) :
      f (i • v+b) = (i:ℝ) • f v + f b ∧ ‖(i:ℝ) • f v + f b‖ ≤ (k+1:ℝ)*δ := by
    have h₁ := (mul_le_mul_of_nonneg_right (interval_abs hi) (norm_nonneg _)).trans hm
    have h₂ : ‖(i:ℝ) • f v + f b‖ ≤ (k+1:ℝ)*δ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      linarith [(hb b hx).2]
    have h₃ := hf.int v i (h₁.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]))
    exact ⟨(hf.add _ _ (by rw [h₃]; exact h₂.trans hp)).trans (by rw [h₃]),h₂⟩
  constructor
  · unfold extend
    rw [← interval_card,← card_product,card_image_iff]
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb' e
    obtain ⟨hi,hx⟩ := mem_product.mp ha
    obtain ⟨hj,hy⟩ := mem_product.mp hb'
    exact Phase.inject hn (hb a hx).1 (hb b hy).1 e
      ((he hi hx).1.symm.trans ((congrArg f e).trans (he hj hy).1))
  intro z hz
  obtain ⟨i,hi,b,hx,rfl⟩ := mem_extend.mp hz
  rw [(he hi hx).1]
  refine ⟨(he hi hx).2,Submodule.mem_sup.mpr ⟨f b,(hb b hx).1,_,?_,add_comm _ _⟩⟩
  exact Submodule.smul_mem _ (i:ℝ) (Submodule.mem_span_singleton_self (f v))
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
variable [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {δ R : ℝ}
-- Successive
theorem radius_product {s q : ℝ} (hs : 0 < s) (hR : 0 < R) (hd : 0 < δ)
    (hq : δ/s ≤ q) (k : ℕ) :
    (6*R/s)^(k+1) * (6^(k^2)*(s/δ)^k) ≤
      (6:ℝ)^((k+1)^2)*(R/δ)^(k+1)*q := by
  have hh : (6:ℝ)^(k+1+k^2) ≤ 6^((k+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  calc
    _ = 6^(k+1+k^2)*(R/δ)^(k+1)*(δ/s) := by
      rw [pow_add _ (k+1),div_pow,mul_pow,div_pow,div_pow]
      simp only [pow_succ]
      field_simp
    _ ≤ _ := by gcongr
set_option maxHeartbeats 1600000 in
theorem Phase.box_aux (hf : Phase f) (hd : 0 < δ)
    (hR : 0 < R) (hu : R ≤ 1)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R)
    (hc : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < R → a-b ∈ A)
    (k : ℕ) (hr : finrank ℝ (space f A) = k) (hk : (k:ℝ)*δ ≤ 1) :
    ∃ B : Finset G, Boxed k B ∧
      (∀ b ∈ B, f b ∈ space f A ∧ ‖f b‖ ≤ (k:ℝ)*δ) ∧
      (A.card:ℝ) ≤ 6^(k^2)*(R/δ)^k * B.card := by
  induction k generalizing A R with
  | zero =>
    let B := univ.filter fun x => f x = 0
    have hb : Boxed 0 B := by
      refine .base (mem_filter.mpr ⟨mem_univ _,hf.zero⟩) ?_
      intro x hx y hy
      have h₀ := (mem_filter.mp hx).2
      have h₁ := (mem_filter.mp hy).2
      apply mem_filter.mpr
      exact ⟨mem_univ _,by rw [hf.sub,h₀,h₁,sub_zero]; simp [h₀,h₁]⟩
    have hs : A ⊆ B := by
      intro a ha
      have h := mem_space f ha
      rw [Submodule.finrank_eq_zero.mp hr,Submodule.mem_bot] at h
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    refine ⟨B,hb,?_,?_⟩
    · intro b hb
      simp [(mem_filter.mp hb).2]
    simpa using (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs))
  | succ k ih =>
    obtain ⟨v,hv,S,hs,hp,hn,he,hs',hc',hm⟩ :=
      hf.step (by rw [hr]; omega) hu hA hc
    have hs'' : finrank ℝ (space f S) = k := by omega
    rw [Nat.cast_succ] at hk
    obtain ⟨B,hB,hb,hl⟩ := ih hp ((hA v hv).trans hu) hs' hc' hs'' (by linarith)
    let m := ⌊δ / ‖f v‖⌋₊
    have hm' : (m:ℝ) * ‖f v‖ ≤ δ := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
    obtain ⟨he',hx⟩ := hf.extend_card hn hk hd.le hm' hb
    refine ⟨extend B v m,.step v m hB he',?_,?_⟩
    · intro z hz
      rw [Nat.cast_succ]
      refine ⟨?_,(hx _ hz).1⟩
      have hh : space f S ⊔ ℝ ∙ f v ≤ space f A :=
        sup_le (space_mono f hs) ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_space f hv))
      exact hh (hx z hz).2
    rw [hr] at hm
    apply hm.trans
    rw [he',Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (6*R/‖f v‖)^(k+1))).trans
    have hh : δ/‖f v‖ ≤ 2*(m:ℝ)+1 := by
      have hi : δ/‖f v‖ < m+1 := Nat.lt_floor_add_one _
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    linarith [mul_le_mul_of_nonneg_right (radius_product hp hR hd hh k) (Nat.cast_nonneg B.card)]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {α : Type*} [Fintype α] {f : α → ℝ} {t : ℝ}
-- Sampling
theorem word_product {R : Type*} [CommSemiring R] (p : α → R) (k : ℕ) :
    ∑ w : Fin k → α, ∏ i, p (w i) = (∑ a, p a)^k := by
  simpa using (Fintype.prod_sum (κ := fun _ : Fin k => α) (fun _ x => p x)).symm
theorem exp_moment (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∑ a, Real.exp (t * f a) ≤ Fintype.card α * Real.exp (t^2) := by
  have h (a : α) : Real.exp (t * f a) ≤ Real.exp (t^2) + t*f a := by
    have ha : |t*f a| ≤ t := by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht (hf a)
    have hh := le_abs_self (Real.exp (t*f a) - 1 - t*f a)
    have he := Real.abs_exp_sub_one_sub_id_le (ha.trans hu)
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at h₂
    linarith [Real.add_one_le_exp (t^2)]
  apply (sum_le_sum (s:=univ) (fun a _ => h a)).trans_eq
  simp [sum_add_distrib,← mul_sum,hs]
def highWords (f : α → ℝ) (k : ℕ) (t : ℝ) :=
  univ.filter fun w : Fin k → α => (k:ℝ) * t ≤ ∑ i, f (w i)
set_option maxHeartbeats 1600000 in
theorem highWords_bound (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    ((highWords f k t).card:ℝ) ≤ (Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4) := by
  let u := t / 2
  have h₀ : 0 ≤ u := by unfold u; positivity
  have hm := exp_moment hf hs h₀ (by unfold u; linarith)
  have h₁ (w : Fin k → α) (hw : w ∈ highWords f k t) :
      Real.exp (u*(k*t)) ≤ ∏ i, Real.exp (u*f (w i)) := by
    rw [← Real.exp_sum,← mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2 h₀)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (u*(k*t)))
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum h₁).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => prod_nonneg
    (fun _ _ => (Real.exp_pos _).le))).trans
  rw [word_product (fun a => Real.exp (u*f a))]
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) hm k).trans_eq
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  unfold u
  ring_nf
def outliers (f : α → ℝ) (k : ℕ) (t : ℝ) :=
  univ.filter fun w : Fin k → α => (k:ℝ) * t < |∑ i, f (w i)|
theorem outliers_bound (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    ((outliers f k t).card:ℝ) ≤ 2 * ((Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4)) := by
  have h : outliers f k t ⊆ highWords f k t ∪ highWords (-f) k t := by
    intro w hw
    have hh := (mem_filter.mp hw).2
    simp only [mem_union,highWords,mem_filter,mem_univ,true_and,Pi.neg_apply,sum_neg_distrib]
    rcases lt_abs.mp hh with h|h
    · exact Or.inl h.le
    exact Or.inr (by linarith)
  have he := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h).trans (card_union_le _ _))
  rw [Nat.cast_add] at he
  apply he.trans
  rw [two_mul]
  exact add_le_add (highWords_bound hf hs ht hu k)
    (highWords_bound (by simpa) (by simp [hs]) ht hu k)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {α β : Type*} [Fintype α] [Fintype β] {t m : ℝ} {k : ℕ}
-- Empirical
def err (f : β → α → ℝ) (w : Fin k → α) (x : β) : ℝ := ∑ i, f x (w i)
def badArgs (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) : Finset β :=
  univ.filter fun x => k*t < |err f w x|
def accurate (f : β → α → ℝ) (k : ℕ) (t m : ℝ) : Finset (Fin k → α) :=
  univ.filter fun w => ((badArgs f t w).card:ℝ) ≤ t*m
variable {f : β → α → ℝ}
theorem badArgs_sum (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    ∑ w : Fin k → α, ((badArgs f t w).card:ℝ) ≤
      Fintype.card β * (2 * ((Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4))) := by
  unfold badArgs
  simp_rw [← sum_boole]
  rw [sum_comm]
  conv_rhs => rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  exact outliers_bound (hf x) (hs x) ht hu k
set_option maxHeartbeats 1600000 in
theorem accurate_card (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a = 0)
    (ht : 0 < t) (hu : t ≤ 1) (hm : 0 < m)
    (h : 4 * Fintype.card β * Real.exp (-(k:ℝ)*t^2/4) ≤ t*m) :
    Fintype.card α ^ k ≤ 2 * (accurate f k t m).card := by
  let S := univ \ accurate f k t m
  have h₁ : (S.card:ℝ) * (t*m) ≤ ∑ w : Fin k → α, ((badArgs f t w).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.cast_nonneg _))
    apply sum_le_sum
    intro w hw
    exact le_of_not_ge fun h' => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have he := h₁.trans (badArgs_sum hf hs ht.le hu k)
  have hp := mul_le_mul_of_nonneg_right h (show 0 ≤ (Fintype.card α:ℝ)^k by positivity)
  have h₂ : 2*S.card ≤ Fintype.card α ^ k := by
    suffices (2:ℝ)*S.card ≤ (Fintype.card α:ℝ)^k by exact_mod_cast this
    apply le_of_mul_le_mul_left _ (show 0 < t*m by positivity)
    linarith
  have h₃ : S.card + (accurate f k t m).card = Fintype.card α ^ k := by
    rw [show S = univ \ accurate f k t m by rfl,
      card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_fin]
  omega
set_option maxHeartbeats 1600000 in
theorem accurate_error (hf : ∀ x a, |f x a| ≤ 1) (ht : 0 ≤ t)
    {w : Fin k → α} (hw : w ∈ accurate f k t m)
    {S : Finset β} (hS : (S.card:ℝ) = m) :
    |∑ x ∈ S, err f w x| ≤ 2*k*t*m := by
  have hba := (mem_filter.mp hw).2
  have he (x : β) : |err f w x| ≤ (k:ℝ)*t + (if x ∈ badArgs f t w then (k:ℝ) else 0) := by
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_card_nsmul univ (fun i => |f x (w i)|) 1 (fun _ _ => hf _ _)
    · rename_i h
      rw [add_zero]
      exact le_of_not_gt fun hx => h (mem_filter.mpr ⟨mem_univ _,hx⟩)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => he x)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hS,← sum_filter,sum_const,nsmul_eq_mul]
  have hle : S.filter (fun x => x ∈ badArgs f t w) ⊆ badArgs f t w := fun _ h => (mem_filter.mp h).2
  linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hle)).trans hba)
    (Nat.cast_nonneg k)]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
-- WordShifts
theorem large_fiber {α β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (S : Finset α) (f : α → β) :
    ∃ y, S.card ≤ (S.filter (fun x => f x = y)).card * Fintype.card β := by
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => (S.filter fun x => f x = y).card) univ_nonempty
  refine ⟨y,?_⟩
  rw [← card_univ]
  exact card_le_mul_card_image_of_maps_to (f:=f) (fun _ _ => mem_univ _) _ hy
set_option maxHeartbeats 1600000 in
theorem shifts_of_words (W : Finset (Fin k → A)) (hW : W.Nonempty) :
    ∃ (v : Fin k → A) (_ : v ∈ W) (T : Finset G),
      W.card * Fintype.card G ≤ T.card * Fintype.card G ^ k ∧
      ∀ u ∈ T, ∃ w ∈ W, ∀ i, (w i : G) = (v i : G) + u := by
  let f := fun z : (Fin k → A) × G => fun i => (z.1 i : G) + z.2
  let S := W ×ˢ (univ : Finset G)
  obtain ⟨y,hy⟩ := large_fiber S f
  let B := S.filter fun z => f z = y
  have he : W.card * Fintype.card G ≤ B.card * Fintype.card G ^ k := by
    simpa only [B,S,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hy
  have hp := card_pos.mpr hW
  obtain ⟨⟨v,t⟩,hv⟩ := card_pos.mp
    (Nat.pos_of_mul_pos_right ((show 0 < W.card * Fintype.card G by positivity).trans_le he))
  obtain ⟨hv,ht⟩ := mem_filter.mp hv
  let d := fun z : (Fin k → A) × G => t - z.2
  have hinj : Set.InjOn d (↑B : Set ((Fin k → A) × G)) := by
    rintro ⟨w,u⟩ hw ⟨w',u'⟩ hw' h
    have heq : u = u' := sub_right_inj.mp h
    subst u'
    refine Prod.ext ?_ rfl
    change w = w'
    funext i
    apply Subtype.ext
    have e := (mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm
    exact add_right_cancel (congrFun e i)
  refine ⟨v,(mem_product.mp hv).1,B.image d,by rw [card_image_iff.mpr hinj]; exact he,?_⟩
  intro u hu
  obtain ⟨⟨w,s⟩,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  refine ⟨w,(mem_product.mp hw).1,?_⟩
  intro i
  have h : (w i : G) + s = (v i : G) + t := congrFun (hs.trans ht.symm) i
  change (w i : G) = (v i : G) + (t-s)
  rw [← add_sub_assoc,← h, add_sub_cancel_right]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
variable {h : G → ℝ}
-- AlmostPeriods
def correlate (A : Finset G) (h : G → ℝ) (x : G) :=
  ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)
def centered (A : Finset G) (h : G → ℝ) (x : G) (a : A) :=
  h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card
omit [DecidableEq G] [Fintype G] in
theorem centered_sum (ha : A.Nonempty) (h : G → ℝ) (x : G) :
    ∑ a, centered A h x a = 0 := by
  have hp : (A.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ha)).ne'
  simp only [centered,sum_sub_distrib,sum_coe_sort A (fun a => h (x-a)),sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀ _ hp,sub_self]
omit [DecidableEq G] [Fintype G] in
theorem centered_abs (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (x : G) (a : A) :
    |centered A h x a| ≤ 1 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have h₀ : (0:ℝ) ≤ ∑ b ∈ A, h (x-b) := sum_nonneg (fun _ _ => (hh _).1)
  have h₁ : (∑ b ∈ A, h (x-b)) / A.card ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    simpa using sum_le_card_nsmul A (fun b => h (x-b)) 1 (fun _ _ => (hh _).2)
  rw [centered,abs_le]
  constructor <;> linarith [(hh (x-(a:G))).1,(hh (x-(a:G))).2,div_nonneg h₀ hp.le]
def probeSum (h : G → ℝ) (w : Fin k → A) (x : G) :=
  ∑ a ∈ A, ∑ i, h (x+a-(w i:G))
omit [DecidableEq G] [Fintype G] in
theorem sum_err (A : Finset G) (w : Fin k → A) (h : G → ℝ) (x : G) :
    (∑ a ∈ A, err (centered A h) w (x+a)) =
      probeSum h w x - k * correlate A h x / A.card := by
  simp only [err,centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    probeSum,correlate,← mul_sum,← sum_div,mul_div_assoc]
theorem probe_approx (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (ht : 0 < t)
    {w : Fin k → A} (hw : w ∈ accurate (centered A h) k t A.card) (x : G) :
    |probeSum h w x - k * correlate A h x / A.card| ≤ 2*k*t*A.card := by
  let f := fun a => x+a
  have hi : Function.Injective f := fun _ _ e => add_left_cancel e
  have hc : ((A.image f).card : ℝ) = A.card := by rw [card_image_of_injective _ hi]
  have h' := accurate_error (centered_abs ha hh) ht.le hw hc
  rw [sum_image hi.injOn] at h'
  rw [← sum_err]
  exact h'
set_option maxHeartbeats 1600000 in
theorem shift_estimate (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hk : 0 < k) (ht : 0 < t) {v w : Fin k → A}
    (hv : v ∈ accurate (centered A h) k t A.card)
    (hw : w ∈ accurate (centered A h) k t A.card)
    {u : G} (hu : ∀ i, (w i:G) = (v i:G)+u) (x : G) :
    correlate A h x ≤ correlate A h (x+u) + 4*t*A.card^2 := by
  have h₀ := probe_approx ha hh ht hv x
  have h₁ := probe_approx ha hh ht hw (x+u)
  have h₂ : probeSum h w (x+u) = probeSum h v x := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    rw [hu,add_right_comm x u a,add_sub_add_right_eq_sub]
  rw [h₂] at h₁
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have hk' := Nat.cast_pos (α:=ℝ) |>.mpr hk
  have he : (k:ℝ) * correlate A h x / A.card - k * correlate A h (x+u) / A.card ≤
      4*k*t*A.card := by linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
  rw [← sub_div,div_le_iff₀ hp] at he
  apply le_of_mul_le_mul_left _ hk'
  linarith
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
-- Shifts
def Dense (A : Finset G) (l : ℕ) : Prop :=
  (Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card
omit [DecidableEq G] in
theorem Dense.nonempty (h : Dense A l) : A.Nonempty := by
  by_contra! e
  have ha : A.card = 0 := card_eq_zero.mpr e
  unfold Dense at h
  rw [ha,Nat.cast_zero,mul_zero] at h
  exact (Nat.cast_pos (α:=ℝ) |>.mpr Fintype.card_pos).not_ge h
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem Dense.parameters (h : Dense A l) (hl : 64 ≤ l) :
    4 * Fintype.card G * Real.exp (-((↑(1024*l^3 : ℕ)):ℝ)*(1/(8*(l:ℝ)))^2/4) ≤
      1/(8*(l:ℝ)) * A.card := by
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  push_cast
  rw [show -(1024*(l:ℝ)^3)*(1/(8*(l:ℝ)))^2/4 = -(4*(l:ℝ)) by field_simp; ring,
    Real.exp_neg,← div_eq_mul_inv,one_div,inv_mul_eq_div, div_le_div_iff₀
      (Real.exp_pos _) (by positivity)]
  have hq : 32 * l ≤ Real.exp (3 * (l:ℝ)) := by
    have hh : Real.exp (3 * (l:ℝ)) = Real.exp (l:ℝ) ^ 3 := by
      simpa using Real.exp_nat_mul (l:ℝ) 3
    rw [hh]
    have hu : (l:ℝ) ≤ Real.exp l := by linarith [Real.add_one_le_exp (l:ℝ)]
    apply le_trans _ (pow_le_pow_left₀ hp.le hu 3)
    have hx : (32:ℝ) ≤ (l:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hx hp.le]
  calc
    _ = (32*(l:ℝ)) * Fintype.card G := by ring
    _ ≤ Real.exp (3*(l:ℝ)) * (Real.exp ((l:ℝ)/8) * A.card) :=
      mul_le_mul hq h (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, ← Real.exp_add,mul_comm]
      gcongr
      linarith
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem Dense.transfer (h : Dense A l) (hl : 64 ≤ l) {w : ℕ} {T : Finset G}
    (hw : A.card ^ (1024*l^3) ≤ 2*w)
    (ht : w * Fintype.card G ≤ T.card * Fintype.card G ^ (1024*l^3)) :
    (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card := by
  let k := 1024*l^3
  have hc : (A.card:ℝ)^k ≤ 2*(w:ℝ) := by unfold k; exact_mod_cast hw
  have ht' : (w:ℝ)*Fintype.card G ≤ T.card*(Fintype.card G:ℝ)^k := by
    unfold k
    exact_mod_cast ht
  have ha := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr h.nonempty)
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hl₄ : (l:ℝ) ≤ (l:ℝ)^4 := by
    exact le_self_pow₀ (by linarith) (by decide)
  have he : 2 * Real.exp ((l:ℝ) / 8)^k ≤ Real.exp (1024 * (l:ℝ)^4) := by
    rw [← Real.exp_nat_mul]
    have he₀ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    apply (mul_le_mul_of_nonneg_right he₀ (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold k
    push_cast
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℝ)^k by positivity)
  calc
    _ ≤ Fintype.card G * (2*(w:ℝ)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * ((w:ℝ)*Fintype.card G) := by ring
    _ ≤ 2 * (T.card * (Real.exp ((l:ℝ)/8)*A.card)^k) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h k)
        (by positivity))
    _ = 2 * Real.exp ((l:ℝ) / 8)^k * T.card * (A.card:ℝ)^k := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr
set_option maxHeartbeats 1600000 in
theorem Dense.walk (h : Dense A l) (hl : 64 ≤ l) {p : G → ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ w : Fin l → T, correlate A p 0 ≤ correlate A p (∑ i, (w i:G)) + (A.card:ℝ)^2/2 := by
  let t : ℝ := 1/(8*(l:ℝ))
  let k := 1024*l^3
  let W := accurate (centered A p) k t A.card
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hl₀ : 0 < l := by omega
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have hk : 0 < k := by unfold k; positivity
  have ha := card_pos.mpr h.nonempty
  have hw : A.card^k ≤ 2 * W.card := by
    rw [← Fintype.card_coe]
    exact accurate_card (centered_abs h.nonempty hp) (centered_sum h.nonempty p)
      ht hu (by positivity) (h.parameters hl)
  have hw' : 0 < W.card := Nat.pos_of_mul_pos_left ((by positivity : 0 < A.card^k).trans_le hw)
  obtain ⟨v,hv,T,hT,hsh⟩ := shifts_of_words W (card_pos.mp hw')
  refine ⟨T, h.transfer hl hw hT,?_⟩
  intro w
  have he (s : Finset (Fin l)) : correlate A p 0 ≤
      correlate A p (∑ i ∈ s, (w i:G)) + s.card * (4*t*A.card^2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨u,hu',he⟩ := hsh (w i) (w i).property
      have hh := shift_estimate h.nonempty hp hk ht hv hu' he (∑ j ∈ s, (w j:G))
      rw [sum_insert hi,add_comm (w i:G),card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith
  have e := he univ
  rw [card_univ,Fintype.card_fin] at e
  apply e.trans_eq
  congr 1
  unfold t
  field_simp
  ring
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
-- Frequencies
def charSum (A : Finset G) (χ : AddChar G ℂ) := ∑ a ∈ A, χ a
omit [DecidableEq G] in
theorem charSum_le (A : Finset G) (χ : AddChar G ℂ) : ‖charSum A χ‖ ≤ A.card := by
  apply (norm_sum_le _ _).trans
  simp [AddChar.norm_apply]
omit [DecidableEq G] in
theorem charSum_sq (A : Finset G) (χ : AddChar G ℂ) :
    (↑(‖charSum A χ‖ ^ 2) : ℂ) = ∑ a ∈ A, ∑ b ∈ A, χ (a-b) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [charSum,map_sum,sum_mul,mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]
  rw [sum_comm]
theorem charSum_energy (A : Finset G) :
    ∑ χ : AddChar G ℂ, ‖charSum A χ‖ ^ 2 = Fintype.card G * (A.card:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [charSum_sq]
  rw [sum_comm]
  have h (a : G) (ha : a ∈ A) :
      (∑ χ : AddChar G ℂ, ∑ b ∈ A, χ (a-b)) = (Fintype.card G:ℂ) := by
    rw [sum_comm]
    simp [AddChar.sum_apply_eq_ite,sub_eq_zero,ha]
  rw [sum_congr rfl h]
  simp [mul_comm]
def test (D : Finset G) (x : G) : ℝ := if x ∈ D then 1 else 0
omit [Fintype G] in
theorem test_zero (A : Finset G) : correlate A (test (A-A)) 0 = (A.card:ℝ)^2 := by
  unfold correlate
  have h (a : G) (ha : a ∈ A) : (∑ b ∈ A, test (A-A) (0+a-b)) = A.card := by
    have he (b : G) (hb : b ∈ A) : test (A-A) (0+a-b) = 1 := by
      rw [test,zero_add,if_pos (mem_sub.mpr ⟨a,ha,b,hb,rfl⟩)]
    rw [sum_congr rfl he]
    simp
  rw [sum_congr rfl h]
  simp [sq]
theorem test_expand (D : Finset G) (x : G) :
    (Fintype.card G:ℂ) * test D x =
      ∑ χ : AddChar G ℂ, χ x * conj (charSum D χ) := by
  simp only [charSum,map_sum,mul_sum,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg]
  rw [sum_comm]
  by_cases hx : x ∈ D <;> simp [AddChar.sum_apply_eq_ite,sub_eq_zero,test,hx]
def coeff (A D : Finset G) (χ : AddChar G ℂ) : ℂ :=
  (‖charSum A χ‖ ^ 2:ℝ) * conj (charSum D χ)
theorem correlate_expand (A D : Finset G) (x : G) :
    (Fintype.card G:ℂ) * correlate A (test D) x =
      ∑ χ : AddChar G ℂ, χ x * coeff A D χ := by
  simp only [correlate,Complex.ofReal_sum,mul_sum,test_expand,coeff,charSum_sq,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro χ _
  rw [add_sub_assoc,AddChar.map_add_eq_mul,mul_assoc]
theorem coeff_sum (A D : Finset G) :
    ∑ χ : AddChar G ℂ, ‖coeff A D χ‖ ≤
      (Fintype.card G:ℝ) * A.card * Fintype.card G := by
  rw [← charSum_energy,sum_mul]
  apply sum_le_sum
  intro χ _
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left ((charSum_le D χ).trans
    (Nat.cast_le.mpr (card_le_univ _))) (sq_nonneg _)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
-- Spectrum
def walkSum (w : Fin l → T) : G := ∑ i, (w i:G)
omit [Fintype G] [DecidableEq G] in
theorem apply_sum {ι : Type*} (s : Finset ι) (w : ι → G) (χ : AddChar G ℂ) :
    χ (∑ i ∈ s, w i) = ∏ i ∈ s, χ (w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
omit [Fintype G] [DecidableEq G] in
theorem walk_char (T : Finset G) (l : ℕ) (χ : AddChar G ℂ) :
    (∑ w : Fin l → T, χ (walkSum w)) = charSum T χ ^ l := by
  simp only [walkSum,apply_sum]
  rw [word_product (fun a : T => χ (a:G)),sum_coe_sort]
  rfl
def spec (T : Finset G) : Finset (AddChar G ℂ) :=
  univ.filter fun χ => (T.card:ℝ) ≤ 2 * ‖charSum T χ‖
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem walk_factor (hl : 64 ≤ l) {x : G}
    (hx : ∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4))
    (χ : AddChar G ℂ) :
    ‖(χ x - 1) * charSum T χ ^ l‖ ≤ Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l := by
  rw [norm_mul,norm_pow]
  by_cases h : χ ∈ spec T
  · exact mul_le_mul (hx χ h) (pow_le_pow_left₀ (norm_nonneg _) (charSum_le T χ) _)
      (by positivity) (by positivity)
  have hh : ‖charSum T χ‖ ≤ (T.card:ℝ)/2 := by
    simp only [spec,mem_filter,mem_univ,true_and,not_le] at h
    linarith
  have h₂ : ‖χ x - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [AddChar.norm_apply]; norm_num)
  apply (mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hh l)
    (by positivity) (by positivity)).trans
  rw [div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹),mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h' : (2:ℝ)⁻¹ ≤ Real.exp (-(1/2:ℝ)) := by
    rw [Real.exp_neg,← one_div,← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos (1/2)) (b:= (2:ℝ))
    ·
      apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp
      rw [sq,← Real.exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
  have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  apply (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h' l)
    (by positivity) (by positivity)).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith [show (64:ℝ) ≤ l by exact_mod_cast hl]
def walkDiff (A D T : Finset G) (l : ℕ) (x : G) : ℝ :=
  ∑ w : Fin l → T, (correlate A (test D) (x+walkSum w) - correlate A (test D) (walkSum w))
theorem walk_expand (A D T : Finset G) (l : ℕ) (x : G) :
    (Fintype.card G:ℂ) * walkDiff A D T l x =
    ∑ χ : AddChar G ℂ, (χ x-1) * charSum T χ ^ l * coeff A D χ := by
  simp only [walkDiff,Complex.ofReal_sum,Complex.ofReal_sub,mul_sum,mul_sub,
    correlate_expand,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  rw [← walk_char]
  simp only [mul_sum,sum_mul,AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro w _
  ring
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
-- SpectrumControl
set_option maxHeartbeats 1600000 in
theorem walk_bound (h : Dense A l) (hl : 64 ≤ l) {x : G}
    (hx : ∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) (D : Finset G) :
    |walkDiff A D T l x| ≤ (T.card:ℝ)^l * ((A.card:ℝ)^2 / 4) := by
  have h₀ : ‖(Fintype.card G:ℂ) * walkDiff A D T l x‖ ≤
      Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l * ((Fintype.card G:ℝ) * A.card * Fintype.card G) := by
    rw [walk_expand]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (coeff_sum A D) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro χ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (walk_factor hl hx χ) (norm_nonneg _)
  have h₁ : Real.exp (-(l:ℝ)/4) * Fintype.card G ≤ (A.card:ℝ)/4 := by
    apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
    rw [← mul_assoc, ← Real.exp_add,show -(l:ℝ)/4+l/8 = -((l:ℝ)/8) by ring, Real.exp_neg,
      inv_mul_eq_div]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith [Real.add_one_le_exp ((l:ℝ)/8),show (64:ℝ) ≤ l by exact_mod_cast hl]
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at h₀
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  linarith [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (Fintype.card G:ℝ)*A.card*(T.card:ℝ)^l by positivity)]
theorem pos_summand {ι : Type*} {S : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ S, f i) : ∃ i ∈ S, 0 < f i := by
  by_contra! h'
  exact h.not_ge (sum_nonpos h')
omit [Fintype G] in
theorem correlate_support {x : G} (h : 0 < correlate A (test (A-A)) x) :
    x ∈ 2 • A - 2 • A := by
  obtain ⟨a,ha,h⟩ := pos_summand h
  obtain ⟨b,hb,h⟩ := pos_summand h
  have hx : x + a - b ∈ A-A := by
    by_contra hn
    simp [test,hn] at h
  obtain ⟨c,hc,d,hd,e⟩ := mem_sub.mp hx
  rw [two_nsmul]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a) = (c-d)+b-a by abel,e]; abel⟩
omit [Fintype G] in
theorem cancel_walk {x u : G} (h : 0 < correlate A (test (A-A)) u)
    (h' : 0 < correlate A (test (A-A)) (x+u)) :
    x ∈ 4 • A - 4 • A := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_sub.mp (correlate_support h)
  obtain ⟨c,hc,d,hd,hf⟩ := mem_sub.mp (correlate_support h')
  rw [show 4 • A = 2 • A + 2 • A by rw [← add_nsmul]]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a) = (c-d)-(a-b) by abel,hf,he]; abel⟩
set_option maxHeartbeats 1600000 in
theorem Dense.spectrum (h : Dense A l) (hl : 64 ≤ l) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ x, (∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) → x ∈ 4 • A - 4 • A := by
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
  obtain ⟨T,hT,hw⟩ := h.walk hl (p := test (A-A)) (by intro x; unfold test; split <;> norm_num)
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  refine ⟨T,hT,?_⟩
  intro x hx
  by_contra he
  have h₀ := (abs_le.mp (walk_bound h hl hx (A-A))).1
  have h₁ (w : Fin l → T) :
      correlate A (test (A-A)) (x+walkSum w) - correlate A (test (A-A)) (walkSum w) ≤
        -((A.card:ℝ)^2/2) := by
    have hu := hw w
    rw [test_zero] at hu
    have hp : (A.card:ℝ)^2 ≤ correlate A (test (A-A)) (walkSum w) + (A.card:ℝ)^2/2 := hu
    have hq : correlate A (test (A-A)) (x+walkSum w) ≤ 0 :=
      le_of_not_gt fun hz => he (cancel_walk (by nlinarith) hz)
    linarith
  have h₂ := sum_le_sum (s:=univ) (fun w _ => h₁ w)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_pow] at h₂
  unfold walkDiff at h₀
  linarith [show 0 < (T.card:ℝ)^l * (A.card:ℝ)^2 by positivity]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
omit [DecidableEq G] in
-- Riesz
set_option maxHeartbeats 1600000 in
theorem eval_orth {ι : Type*} (s : Finset ι) (f : ι → AddChar G ℂ) (z : ι → ℂ)
    (hf : Set.InjOn f (↑s : Set ι)) :
    (∑ x, ‖∑ i ∈ s, z i * f i x‖^2) = (Fintype.card G:ℝ) * ∑ i ∈ s, ‖z i‖^2 := by
  have hh (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, ∑ x, z i * f i x * conj (z j * f j x)) =
        (Fintype.card G:ℂ) * (‖z i‖^2:ℝ) := by
    rw [sum_eq_single_of_mem i hi]
    · have he (x : G) : z i * f i x * conj (z i * f i x) = (↑(‖z i‖^2) : ℂ) := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,AddChar.norm_apply,mul_one]
      rw [sum_congr rfl (fun x _ => he x),sum_const,card_univ,nsmul_eq_mul]
    · intro j hj hji
      have hz : f i / f j ≠ 1 := div_ne_one.mpr fun e => hji (hf hj hi e.symm)
      have he (x : G) :
          z i * f i x * conj (z j * f j x) = (z i * conj (z j)) * (f i / f j) x := by
        rw [map_mul,AddChar.div_apply,AddChar.map_neg_eq_conj]
        ring
      rw [sum_congr rfl (fun x _ => he x),← mul_sum,AddChar.sum_eq_zero_of_ne_one hz,mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
    simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,hh i hi]
def riesz (S : Finset (AddChar G ℂ)) (z : AddChar G ℂ → ℂ) (x : G) :=
  ∏ χ ∈ S, (1 + z χ * χ x)
omit [DecidableEq G] in
theorem riesz_energy {S : Finset (AddChar G ℂ)} (z : AddChar G ℂ → ℂ)
    (hs : MulDissociated (↑S : Set (AddChar G ℂ))) :
    ∑ x, ‖riesz S z x‖^2 = (Fintype.card G:ℝ) * ∏ χ ∈ S, (1+‖z χ‖^2) := by
  have h : Set.InjOn (fun t : Finset (AddChar G ℂ) => ∏ χ ∈ t, χ) (↑S.powerset) := by
    intro x hx y hy he
    exact hs (show (↑x : Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hx)
      (show (↑y : Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hy) he
  have e := eval_orth S.powerset _ (fun t => ∏ χ ∈ t, z χ) h
  simp only [riesz,prod_one_add,prod_mul_distrib]
  simpa only [AddChar.prod_apply,norm_prod,prod_pow] using e
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
-- Tilt
def tilt (T : Finset G) (χ : AddChar G ℂ) :=
  conj (charSum T χ) / (32 * (T.card:ℂ))
omit [DecidableEq G] in
theorem tilt_norm (hT : T.Nonempty) (χ : AddChar G ℂ) : ‖tilt T χ‖ ≤ 1/32 := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  rw [tilt,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith [charSum_le T χ]
def slope (T : Finset G) (χ : AddChar G ℂ) (x : G) :=
  2 * (tilt T χ * χ x).re - 1/128
omit [DecidableEq G] in
theorem tilt_sum (hT : T.Nonempty) {χ : AddChar G ℂ} (hχ : χ ∈ spec T) :
    (T.card:ℝ)/128 ≤ ∑ x ∈ T, slope T χ x := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  have h₁ : (T.card:ℝ) ≤ 2 * ‖charSum T χ‖ := (mem_filter.mp hχ).2
  have h₂ := pow_le_pow_left₀ ht.le h₁ 2
  have h₃ : (T.card:ℝ)/128 ≤ (tilt T χ * charSum T χ).re := by
    rw [tilt,div_mul_eq_mul_div,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have h₀ : (32:ℂ)*T.card = ↑((32:ℝ)*T.card) := by push_cast; rfl
    rw [h₀,← Complex.ofReal_div,Complex.ofReal_re,le_div_iff₀ (by positivity)]
    linarith
  unfold slope
  rw [sum_sub_distrib,← mul_sum,← Complex.re_sum,← mul_sum,sum_const,nsmul_eq_mul]
  unfold charSum at h₃
  linarith
theorem tilt_exp {z : ℂ} (h : ‖z‖ ≤ 1/32) :
    Real.exp (2*z.re-1/128) ≤ ‖1+z‖^2 := by
  have hh := (Complex.abs_re_le_norm z).trans h
  let x := 2*z.re-1/128
  have h' : |x| ≤ 9/128 := by
    unfold x
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  have hs := pow_le_pow_left₀ (abs_nonneg x) h' 2
  rw [sq_abs] at hs
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h'.trans (by norm_num)))).2
  change Real.exp x ≤ _
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,
    Complex.one_im]
  unfold x at *
  nlinarith [sq_nonneg z.im]
theorem exp_sum_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : S.card * c ≤ ∑ i ∈ S, f i) :
    S.card * Real.exp c ≤ ∑ i ∈ S, Real.exp (f i) := by
  have h₀ (i : ι) : Real.exp c * ((f i - c) + 1) ≤ Real.exp (f i) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos c).le).trans_eq
    rw [← Real.exp_add,add_sub_cancel]
  apply le_trans _ (sum_le_sum fun i _ => h₀ i)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos c).le]
omit [DecidableEq G] in
theorem riesz_lower (hT : T.Nonempty) {S : Finset (AddChar G ℂ)} (hs : S ⊆ spec T) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤ ∑ x ∈ T, ‖riesz S (tilt T) x‖^2 := by
  apply le_trans (b := ∑ x ∈ T, Real.exp (∑ χ ∈ S, slope T χ x))
  · apply exp_sum_lower
    rw [sum_comm]
    apply le_trans _ (sum_le_sum (s:=S) (fun χ h => tilt_sum hT (hs h)))
    rw [sum_const,nsmul_eq_mul]
    ring_nf
    exact le_rfl
  apply sum_le_sum
  intro x _
  rw [Real.exp_sum,riesz,norm_prod,← prod_pow]
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro χ _
  exact tilt_exp (by rw [norm_mul,AddChar.norm_apply,mul_one]; exact tilt_norm hT χ)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
omit [DecidableEq G] in
-- Chang
theorem dissociated_bound {S : Finset (AddChar G ℂ)} (hT : T.Nonempty) (hs : S ⊆ spec T)
    (h : MulDissociated (↑S : Set (AddChar G ℂ))) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤
      Fintype.card G * Real.exp ((S.card:ℝ)/1024) := by
  apply (riesz_lower hT hs).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
  rw [riesz_energy _ h]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (Real.prod_one_add_le_exp_sum S (fun _ => sq_nonneg _)).trans
  apply Real.exp_le_exp.mpr
  apply le_trans (b := ∑ _ ∈ S, (1:ℝ)/1024)
  · exact sum_le_sum fun χ _ => (pow_le_pow_left₀ (norm_nonneg _) (tilt_norm hT χ) 2).trans_eq
      (by norm_num)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem chang (hT : (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 262144 * l^4 ∧ spec T ⊆ S.mulSpan := by
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  have h (S : Finset (AddChar G ℂ)) (hS : S ⊆ spec T) (hs : MulDissociated (↑S : Set (AddChar G ℂ))) :
      S.card ≤ 262144 * l^4 := by
    have ha := dissociated_bound (card_pos.mp (Nat.cast_pos.mp ht)) hS hs
    have hb := ha.trans (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le)
    rw [mul_comm _ (T.card:ℝ),mul_assoc,← Real.exp_add] at hb
    have he := Real.exp_le_exp.mp (le_of_mul_le_mul_left hb ht)
    have hh : (S.card:ℝ) ≤ 262144 * (l:ℝ)^4 := by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
    exact_mod_cast hh
  obtain ⟨S,_,hs,hh⟩ := exists_subset_mulSpan_card_le_of_forall_mulDissociated h
  exact ⟨S,hs,hh⟩
omit [DecidableEq G] in
theorem prod_close {ι : Type*} (s : Finset ι) (f : ι → AddChar G ℂ) (x : G) :
    ‖(∏ i ∈ s, f i) x - 1‖ ≤ ∑ i ∈ s, ‖f i x - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,AddChar.mul_apply]
    let y := (∏ j ∈ s, f j) x
    have he : f i x * y - 1 = (f i x-1)*y+(y-1) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,show ‖y‖ = 1 from AddChar.norm_apply ..,mul_one]
    exact add_le_add le_rfl ih
omit [DecidableEq G] in
theorem span_close {S : Finset (AddChar G ℂ)} {χ : AddChar G ℂ} (h : χ ∈ S.mulSpan) (x : G) :
    ‖χ x - 1‖ ≤ ∑ γ ∈ S, ‖γ x - 1‖ := by
  obtain ⟨ε,hε,rfl⟩ := mem_mulSpan.mp h
  apply (prod_close S (fun i => i ^ ε i) x).trans
  apply sum_le_sum
  intro i _
  rw [AddChar.zpow_apply]
  rcases hε i with hh | hh | hh
  · rw [hh,zpow_neg_one,AddChar.inv_apply_eq_conj,← Complex.norm_conj (i x-1),map_sub,map_one]
  · rw [hh,zpow_zero,sub_self,norm_zero]
    exact norm_nonneg _
  rw [hh,zpow_one]
theorem Dense.bohr (h : Dense A l) (hl : 64 ≤ l) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 262144 * l^4 ∧
      ∀ x, (∑ χ ∈ S, ‖χ x-1‖) ≤ Real.exp (-(l:ℝ)/4) → x ∈ 4 • A - 4 • A := by
  obtain ⟨T,hT,hx⟩ := h.spectrum hl
  obtain ⟨S,hs,he⟩ := chang hT
  exact ⟨S,hs,fun x h => hx x (fun _ hχ => (span_close (he hχ) x).trans h)⟩
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
open Module
-- CharacterPhase
def args (S : Finset (AddChar G ℂ)) (x : G) : S → ℝ :=
  fun χ => Complex.arg (χ.val x)
omit [DecidableEq G] in
theorem exp_arg (χ : AddChar G ℂ) (x : G) :
    Complex.exp (↑(Complex.arg (χ x)) * Complex.I) = χ x := by
  simpa only [AddChar.norm_apply,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (χ x)
theorem arg_small {x : ℝ} (h : ‖x‖ ≤ 1) :
    (Complex.exp (x*Complex.I)).arg = x := by
  rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
  rw [Real.norm_eq_abs,abs_le] at h
  constructor <;> linarith [Real.pi_gt_three]
omit [DecidableEq G] in
theorem args_phase (S : Finset (AddChar G ℂ)) : Phase (args S) := by
  constructor
  · funext χ
    simp [args]
  · intro x
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    exact fun χ => (Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le
  · intro a b h
    funext χ
    have h' := arg_small ((norm_le_pi_norm _ χ).trans h)
    simp only [Pi.add_apply,args,Complex.ofReal_add,add_mul,Complex.exp_add,exp_arg] at h'
    simp only [Pi.add_apply,args,AddChar.map_add_eq_mul]
    exact h'
  · intro a b h
    funext χ
    have h' := arg_small ((norm_le_pi_norm _ χ).trans h)
    simp only [Pi.sub_apply,args,Complex.ofReal_sub,sub_mul,Complex.exp_sub,exp_arg] at h'
    simp only [Pi.sub_apply,args,AddChar.map_sub_eq_div]
    exact h'
omit [DecidableEq G] in
theorem args_close (S : Finset (AddChar G ℂ)) (x : G) :
    (∑ χ ∈ S, ‖χ x-1‖) ≤ S.card * ‖args S x‖ := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro χ hχ
  apply le_trans _ (norm_le_pi_norm (args S x) (⟨χ,hχ⟩:S))
  have he := Complex.norm_exp_I_mul_ofReal_sub_one (Complex.arg (χ x))
  rw [mul_comm Complex.I, exp_arg] at he
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change _ ≤ |Complex.arg (χ x)|
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
open Module
-- DenseBox
private theorem costs {d L : ℝ} (hd : 1 ≤ d) (hL : L ≤ d) :
    d^2 * Real.exp (-(3*d)) ≤ Real.exp (-L/4) ∧ d * Real.exp (-(3*d)) ≤ 1 := by
  have h₀ : 0 < d := by linarith
  have h₁ : d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  constructor
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le h₁ 2) (Real.exp_pos _).le).trans
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith
set_option maxHeartbeats 1600000 in
private theorem volume_cost {r m d : ℕ} (hd : 1 ≤ d) (hr : r ≤ m) (hm : m ≤ d) :
    24^m * ((6:ℝ)^(r^2)*(1 / Real.exp (-(3*(d:ℝ))))^r) ≤ Real.exp (32 * (d:ℝ)^2) := by
  have h₁ : (24:ℝ) ≤ Real.exp 24 := by linarith [Real.add_one_le_exp 24]
  have h₂ : (6:ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  rw [Real.exp_neg,one_div,inv_inv]
  have h₃ : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply le_trans (b := Real.exp 24 ^ d * (Real.exp 5 ^ (d^2) * Real.exp (3*d)^d))
  · have h₄ : 1 ≤ Real.exp (3*(d:ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
    have hr' := hr.trans hm
    have ha := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 24) hm).trans
      (pow_le_pow_left₀ (by norm_num) h₁ d)
    have hb := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) (Nat.pow_le_pow_left hr' 2)).trans
      (pow_le_pow_left₀ (by norm_num) h₂ (d^2))
    have he := pow_le_pow_right₀ h₄ hr'
    exact mul_le_mul ha (mul_le_mul hb he (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,Nat.cast_pow]
  nlinarith
set_option maxHeartbeats 1600000 in
theorem box_of_chars {d : ℕ} (hd : 1 ≤ d) (hl : l ≤ d) {S : Finset (AddChar G ℂ)}
    (hs : S.card ≤ d) (h : ∀ x, (∑ χ ∈ S, ‖χ x-1‖) ≤ Real.exp (-(l:ℝ)/4) → x ∈ A) :
    ∃ r ≤ d, ∃ B ⊆ A, Boxed r B ∧
      (Fintype.card G:ℝ) ≤ Real.exp (32 * (d:ℝ)^2) * B.card := by
  let f := args S
  let δ := Real.exp (-(3*(d:ℝ)))
  let X := smallBall f 1
  let r := finrank ℝ (space f X)
  have hf : Phase f := args_phase S
  have hfr : finrank ℝ (S → ℝ) = S.card := by rw [finrank_pi,Fintype.card_coe]
  have hr : r ≤ S.card := (Submodule.finrank_le (space f X)).trans_eq hfr
  have hc := costs (by exact_mod_cast hd : (1:ℝ) ≤ d) (by exact_mod_cast hl : (l:ℝ) ≤ d)
  have hp : 0 < δ := Real.exp_pos _
  have hδ : (r:ℝ)*δ ≤ 1 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hr.trans hs)) hp.le).trans hc.2
  have hX : ∀ a b, a ∈ X → b ∈ X → ‖f a - f b‖ < 1 → a-b ∈ X := by
    intro a b _ _ hab
    exact mem_filter.mpr ⟨mem_univ _, (hf.sub _ _ hab.le).symm ▸ hab.le⟩
  obtain ⟨B,hb,hB,he⟩ := hf.box_aux hp zero_lt_one le_rfl
    (fun _ hx => (mem_filter.mp hx).2) hX r rfl hδ
  refine ⟨r,hr.trans hs,B,?_,hb,?_⟩
  · intro b hbb
    apply h
    apply (args_close S b).trans
    apply le_trans _ hc.1
    rw [sq,mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hs) ((hB b hbb).2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr.trans hs)) hp.le))
      (norm_nonneg _) (Nat.cast_nonneg _)
  have h₀ := hf.first
  rw [hfr] at h₀
  apply h₀.trans
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (24:ℝ)^S.card)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (volume_cost hd hr hs) (Nat.cast_nonneg _)
theorem Dense.progression (h : Dense A l) (hl : 64 ≤ l) :
    ∃ r ≤ 262144 * l^4, ∃ B ⊆ 4 • A - 4 • A, Boxed r B ∧
      (Fintype.card G:ℝ) ≤ Real.exp (32 * (262144 * (l:ℝ)^4)^2) * B.card := by
  obtain ⟨S,hs,he⟩ := h.bohr hl
  have hd : l ≤ 262144*l^4 :=
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) l).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hp : 1 ≤ 262144*l^4 := by omega
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using box_of_chars hp hd hs he
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
-- Avoid
set_option maxHeartbeats 1600000 in
theorem avoid_one_choice {ι : Type*} [DecidableEq ι] [Fintype ι]
    (hm : Fintype.card ι < m)
    (P : ι → (ι → Fin m) → Prop)
    (h : ∀ i v w, P i v → P i w → (∀ j, j ≠ i → v j = w j) → v i = w i) :
    ∃ w, ∀ i, ¬P i w := by
  have hm' : 0 < m := by omega
  have : NeZero m := ⟨hm'.ne'⟩
  let W := (univ : Finset (ι → Fin m))
  let E := fun i => W.filter (P i)
  have he (i) : (E i).card * m ≤ W.card := by
    have hh : (E i).card * (univ : Finset (Fin m)).card ≤ W.card := by
      rw [← card_product]
      apply card_le_card_of_injOn (fun p => Function.update p.1 i p.2)
      · exact fun _ _ => mem_univ _
      rintro ⟨v,a⟩ hv ⟨w,b⟩ hw e
      have hx : ∀ j, j ≠ i → v j = w j := by
        intro j hj
        simpa only [Function.update_of_ne hj] using congrFun e j
      refine Prod.ext (funext fun j => ?_) ?_
      · by_cases hj : j = i
        · subst j
          exact h i v w (mem_filter.mp (mem_product.mp hv).1).2
            (mem_filter.mp (mem_product.mp hw).1).2 hx
        exact hx j hj
      simpa using congrFun e i
    simpa using hh
  by_contra! hh
  have hS : W ⊆ univ.biUnion E := by
    intro w hw
    obtain ⟨i,hi⟩ := hh w
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,hi⟩⟩
  have h₁ := Nat.mul_le_mul_right m ((card_le_card hS).trans card_biUnion_le)
  rw [sum_mul] at h₁
  have h₂ := h₁.trans (sum_le_sum (fun i _ => he i))
  rw [sum_const,smul_eq_mul,card_univ,mul_comm] at h₂
  exact (Nat.mul_lt_mul_of_pos_right hm (card_pos.mpr (show W.Nonempty from univ_nonempty))).not_ge h₂
theorem avoid_scalar {x : ℝ} {i j : Fin m} {a b : ℤ} (hm : 3*m ≤ M)
    (ha : |x + (i.val:ℝ)*3 - (M:ℝ)*a| ≤ 1)
    (hb : |x + (j.val:ℝ)*3 - (M:ℝ)*b| ≤ 1) : i = j := by
  have h₁ : (i.val:ℤ)*3 - j.val*3 - (M:ℤ)*(a-b) ≤ 2 := by
    suffices (i.val:ℝ)*3 - j.val*3 - (M:ℝ)*((a:ℝ)-(b:ℝ)) ≤ 2 by exact_mod_cast this
    linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
  have h₂ : (j.val:ℤ)*3 - i.val*3 + (M:ℤ)*(a-b) ≤ 2 := by
    suffices (j.val:ℝ)*3 - i.val*3 + (M:ℝ)*((a:ℝ)-(b:ℝ)) ≤ 2 by exact_mod_cast this
    linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
  apply Fin.ext
  rcases lt_trichotomy a b with h|rfl|h
  · have h' := mul_le_mul_of_nonneg_left (show a-b ≤ -1 by omega) (Int.ofNat_nonneg M)
    omega
  · simp only [sub_self,mul_zero] at h₁ h₂
    omega
  · have h' := mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega) (Int.ofNat_nonneg M)
    omega
def Detects (G : Type*) [AddCommGroup G] : Prop :=
  ∀ x : G, x ≠ 0 → ∃ f : G →+ ℝ, f x = 3
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem Detects.avoid (hg : Detects G) (D : Finset G)
    (hm : 3*(D.card+1) ≤ M) :
    ∃ u : G →+ ℝ, ∀ x ∈ D, x ≠ 0 → ∀ a : ℤ, 1 < |u x - M * (a:ℝ)| := by
  choose! F hF using hg
  let U := fun w : D → Fin (D.card+1) => fun x => ∑ i : D, ((w i).val:ℝ) * F i x
  let P := fun i : D => fun w => (i:G) ≠ 0 ∧ ∃ a : ℤ, |U w i - M * (a:ℝ)| ≤ 1
  have h : ∀ i v w, P i v → P i w → (∀ j, j ≠ i → v j = w j) → v i = w i := by
    intro i v w hv hw he
    obtain ⟨hn,a,ha⟩ := hv
    obtain ⟨_,b,hb⟩ := hw
    unfold U at ha hb
    rw [← sum_erase_add _ _ (mem_univ i), hF _ hn] at ha hb
    have hs : (∑ j ∈ univ.erase i, ((v j).val:ℝ) * F j i) =
        ∑ j ∈ univ.erase i, ((w j).val:ℝ) * F j i :=
      sum_congr rfl fun j hj => by rw [he j (mem_erase.mp hj).1]
    rw [hs] at ha
    exact avoid_scalar hm ha hb
  obtain ⟨w,hw⟩ := avoid_one_choice (by simp : Fintype.card D < D.card+1) P h
  have hadd : ∀ a b, U w (a+b) = U w a + U w b := by
    intro a b
    simp only [U,map_add,mul_add,sum_add_distrib]
  refine ⟨AddMonoidHom.mk' _ hadd,?_⟩
  intro x hx hn a
  exact lt_of_not_ge fun h => hw ⟨x,hx⟩ ⟨hn,a,h⟩
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
-- Rounding
def bucket (x : ℝ) : Fin 64 :=
  ⟨⌊64*Int.fract x⌋₊,(Nat.floor_lt (by positivity)).mpr
    (by have := Int.fract_lt_one x; push_cast; linarith)⟩
theorem bucket_error {x : ℝ} {i : Fin 64} (hi : bucket x = i) :
    |64*(x-⌊x⌋) - i.val| ≤ 1 := by
  subst i
  change |64 * Int.fract x - (⌊64*Int.fract x⌋₊:ℝ)| ≤ 1
  have ht : 0 ≤ 64 * Int.fract x := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
  linarith [Nat.lt_floor_add_one (64*Int.fract x)]
theorem round_fiber (A : Finset G) (u : G →+ ℝ) (M : ℕ) :
    ∃ C : Finset (G × ZMod M), C.image Prod.fst ⊆ A ∧
      A.card ≤ (C.image Prod.fst).card * 64 ∧
      ∃ y : ℝ, ∀ z ∈ C, ∃ k : ℤ, (k:ZMod M) = z.2 ∧
        |64*(u z.1-k)-y| ≤ 1 := by
  classical
  obtain ⟨i,hi⟩ := large_fiber A (fun x => bucket (u x))
  let B := A.filter (fun x => bucket (u x) = i)
  let C := B.image (fun x => (x,(⌊u x⌋:ZMod M)))
  have he : C.image Prod.fst = B := by simp [C,image_image,Function.comp_def]
  refine ⟨C,he ▸ ?_,?_,i.val,?_⟩
  · exact filter_subset _ _
  · rw [he]
    simpa [B] using hi
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨⌊u x⌋,rfl,bucket_error (mem_filter.mp hx).2⟩
theorem round_sum {C : Finset (G × ZMod M)} {u : G →+ ℝ} {y : ℝ}
    (h : ∀ z ∈ C, ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
    (n : ℕ) (z : G × ZMod M) (hz : z ∈ n • C) :
    ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-n*y| ≤ n := by
  induction n generalizing z with
  | zero =>
    rw [zero_smul,Finset.mem_zero] at hz
    subst z
    exact ⟨0, by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨k,hk,he⟩ := ih _ ha
    obtain ⟨l,hl,hf⟩ := h _ hb
    refine ⟨k+l,by simp [hk,hl],?_⟩
    rw [Prod.fst_add,map_add,Int.cast_add,Nat.cast_succ,abs_le]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]
theorem round_test {C : Finset (G × ZMod M)} {u : G →+ ℝ} {y : ℝ}
    (h : ∀ z ∈ C, ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
    (z : G × ZMod M) (hz : z ∈ 12 • C - 12 • C) :
    ∃ k : ℤ, (k:ZMod M) = z.2 ∧ |u z.1-k| < 1 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨k,hk,he⟩ := round_sum h 12 _ ha
  obtain ⟨l,hl,hf⟩ := round_sum h 12 _ hb
  refine ⟨k-l,by simp [hk,hl],?_⟩
  push_cast at he hf
  rw [Prod.fst_sub,map_sub,Int.cast_sub,abs_lt]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
-- Graph
theorem diff_sum (A B : Finset G) (n : ℕ) : n • (A-B) = n • A - n • B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,ih,succ_nsmul,succ_nsmul]
    ext x
    constructor
    · intro hx
      obtain ⟨_,ha₀,_,hb₀,rfl⟩ := mem_add.mp hx
      obtain ⟨a,ha,b,hb',rfl⟩ := mem_sub.mp ha₀
      obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp hb₀
      exact mem_sub.mpr ⟨_,add_mem_add ha hc,_,add_mem_add hb' hd, by abel⟩
    intro hx
    obtain ⟨_,ha₀,_,hb₀,rfl⟩ := mem_sub.mp hx
    obtain ⟨a,ha,c,hc,rfl⟩ := mem_add.mp ha₀
    obtain ⟨b,hb,d,hd,rfl⟩ := mem_add.mp hb₀
    exact mem_add.mpr ⟨_,sub_mem_sub ha hb,_,sub_mem_sub hc hd, by abel⟩
theorem image_diff (f : G →+ H) (A : Finset G) : (A-A).image f = A.image f - A.image f := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,ha₀,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ha₀
    rw [map_sub]
    exact sub_mem_sub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  intro hx
  obtain ⟨_,ha₀,_,hb₀,rfl⟩ := mem_sub.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ha₀
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hb₀
  exact mem_image.mpr ⟨_,sub_mem_sub ha hb,map_sub f _ _⟩
theorem zero_diff (ha : A.Nonempty) : 0 ∈ A-A := by
  obtain ⟨a,ha⟩ := ha
  simpa using sub_mem_sub ha ha
theorem diff_comb {a b c : G} (ha : a ∈ n • (A-A)) (hb : b ∈ m • (A-A))
    (hc : c ∈ M • (A-A)) : a+b-c ∈ (n+m+M) • (A-A) := by
  rw [add_nsmul,add_nsmul,sub_eq_add_neg (a+b)]
  refine add_mem_add (add_mem_add ha hb) ?_
  rw [diff_sum] at hc ⊢
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hc
  rw [neg_sub]
  exact sub_mem_sub hy hx
set_option maxHeartbeats 1600000 in
theorem Detects.round_graph (hg : Detects G) (A : Finset G)
    (hm : 3*((12 • (A-A)).card+1) ≤ M) :
    ∃ C : Finset (G × ZMod M), C.image Prod.fst ⊆ A ∧
      A.card ≤ (C.image Prod.fst).card * 64 ∧
      ∀ z ∈ 12 • (C-C), z.1 = 0 ↔ z.2 = 0 := by
  obtain ⟨u,hu⟩ := hg.avoid _ hm
  obtain ⟨C,hc,hs,y,hy⟩ := round_fiber A u M
  refine ⟨C,hc,hs,?_⟩
  intro z hz
  have hz₁ : z.1 ∈ 12 • (A-A) := by
    have h₁ := mem_image_of_mem (AddMonoidHom.fst G (ZMod M)) hz
    rw [image_nsmul,image_diff] at h₁
    exact nsmul_subset_nsmul_left (sub_subset_sub hc hc) h₁
  rw [diff_sum] at hz
  obtain ⟨k,hk,he⟩ := round_test hy z hz
  constructor
  · intro e
    rw [e,map_zero,zero_sub,abs_neg] at he
    have hh : |k| < (1:ℤ) := by exact_mod_cast he
    have hk' : k = 0 := by have := abs_lt.mp hh; omega
    rw [← hk,hk',Int.cast_zero]
  intro e
  rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
  obtain ⟨a,rfl⟩ := hk
  push_cast at he
  by_contra hn
  exact he.asymm (hu _ hz₁ hn a)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
-- Model
structure PartialAdd (f : G → H) (A : Finset G) : Prop where
  zero : f 0 = 0
  inj : Set.InjOn f A
  add : ∀ a ∈ A, ∀ b ∈ A, a+b ∈ A → f (a+b) = f a + f b
theorem PartialAdd.mono {f : G → H} {B : Finset G} (h : PartialAdd f A)
    (hb : B ⊆ A) : PartialAdd f B :=
  ⟨h.zero,h.inj.mono (show (B:Set G) ⊆ A from hb),
    fun a ha b hb' hab => h.add a (hb ha) b (hb hb') (hb hab)⟩
theorem graph_projection {R : Finset (G × H)} (h₀ : 0 ∈ R)
    (h : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 + b.1 = c.1 ↔ a.2 + b.2 = c.2) :
    ∃ f : H → G, PartialAdd f (R.image Prod.snd) ∧ (R.image Prod.snd).image f ⊆ R.image Prod.fst := by
  have hs : ∀ y ∈ R.image Prod.snd, ∃ x, (x,y) ∈ R := by
    intro y hy
    obtain ⟨⟨x,z⟩,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx⟩
  choose! f hf using hs
  have hz : (0:H) ∈ R.image Prod.snd := mem_image_of_mem _ h₀
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · have he : f 0 + 0 = 0 := (h _ (hf _ hz) _ h₀ _ h₀).mpr (add_zero _)
    simpa using he
  · intro x hx y hy e
    have he : x+0 = y := (h _ (hf _ hx) _ h₀ _ (hf _ hy)).mp ((add_zero _).trans e)
    simpa using he
  · intro a ha b hb hab
    exact ((h _ (hf _ ha) _ (hf _ hb) _ (hf _ hab)).mpr rfl).symm
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem _ (hf _ hx)
set_option maxHeartbeats 1600000 in
theorem Detects.model (hg : Detects G) (ha : A.Nonempty)
    (hm : 3*((12 • (A-A)).card+1) ≤ M) :
    ∃ B : Finset (ZMod M), A.card ≤ B.card * 64 ∧
      ∃ f : ZMod M → G, PartialAdd f (4 • B - 4 • B) ∧
        (4 • B - 4 • B).image f ⊆ 4 • A - 4 • A := by
  obtain ⟨C,hc,hs,hk⟩ := hg.round_graph A hm
  have hn : C.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro e
    rw [e] at hs
    simp at hs
    exact ha.ne_empty hs
  let R := 4 • (C-C)
  have hz : (0:G × ZMod M) ∈ R := by simpa [R] using nsmul_mem_nsmul (n:=4) (zero_diff hn)
  have hr : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 + b.1 = c.1 ↔ a.2 + b.2 = c.2 := by
    intro a ha b hb c hc
    simpa only [Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add,sub_eq_zero] using
      hk _ (diff_comb ha hb hc)
  obtain ⟨f,hf,he⟩ := graph_projection hz hr
  let B := C.image Prod.snd
  have hb : R.image Prod.snd = 4 • B - 4 • B := by
    change R.image (AddMonoidHom.snd G (ZMod M)) = _
    unfold R
    rw [image_nsmul,image_diff,diff_sum]
    rfl
  have ha' : R.image Prod.fst ⊆ 4 • A - 4 • A := by
    change (4 • (C-C)).image (AddMonoidHom.fst G (ZMod M)) ⊆ _
    rw [image_nsmul,image_diff,diff_sum]
    exact sub_subset_sub (nsmul_subset_nsmul_left hc) (nsmul_subset_nsmul_left hc)
  rw [hb] at hf he
  refine ⟨B,?_,f,hf,he.trans ha'⟩
  have hinj : Set.InjOn Prod.snd (C : Set (G × ZMod M)) := by
    intro x hx y hy e
    have hv : x-y ∈ 12 • (C-C) := by
      apply nsmul_subset_nsmul_right (zero_diff hn) (show 1 ≤ 12 by decide)
      rw [one_smul]
      exact sub_mem_sub hx hy
    have hv' := (hk _ hv).mpr (sub_eq_zero.mpr e)
    exact Prod.ext (sub_eq_zero.mp hv') e
  exact hs.trans (Nat.mul_le_mul_right _ (card_image_le.trans_eq (card_image_iff.mpr hinj).symm))
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
variable {f : G → H} {v : G}
-- Transfer
theorem subset_extend (A : Finset G) (v : G) (m : ℕ) : A ⊆ extend A v m :=
  fun b hb => mem_extend.mpr ⟨0,by simp [interval],b,hb,by simp⟩
theorem PartialAdd.nat (h : PartialAdd f A) (hn : ∀ i : ℕ, i ≤ n → i • v ∈ A) :
    f (n • v) = n • f v := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have hv : v ∈ A := by simpa using hn 1 (by omega)
    rw [succ_nsmul,h.add _ (hn _ (by omega)) _ hv,ih (fun i hi => hn _ (by omega)),succ_nsmul]
    simpa [← succ_nsmul] using hn (n+1) le_rfl
theorem PartialAdd.int (h : PartialAdd f A) {i : ℤ} (hi : i ∈ interval m)
    (hv : ∀ j ∈ interval m, j • v ∈ A) : f (i • v) = i • f v := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg i
  · rw [natCast_zsmul,natCast_zsmul]
    apply h.nat
    intro j hj
    rw [← natCast_zsmul]
    apply hv
    simp only [interval,mem_Icc] at hi ⊢
    omega
  have hz : (0:G) ∈ A := by simpa using hv 0 (by simp [interval])
  have hi' : ∀ j : ℕ, j ≤ n → j • v ∈ A := by
    intro j hj
    rw [← natCast_zsmul]
    apply hv
    simp only [interval,mem_Icc] at hi ⊢
    omega
  have hm := hv _ hi
  rw [neg_smul,natCast_zsmul] at hm
  rw [neg_smul,neg_smul,natCast_zsmul,natCast_zsmul,← h.nat hi']
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add _ hm _ (hi' _ le_rfl) (by simpa),neg_add_cancel,h.zero]
theorem PartialAdd.extend_image (h : PartialAdd f (extend A v m)) (ha : 0 ∈ A) :
    (extend A v m).image f = extend (A.image f) (f v) m := by
  have hv : ∀ j ∈ interval m, j • v ∈ extend A v m :=
    fun j hj => mem_extend.mpr ⟨j,hj,0,ha,add_zero _⟩
  have he (i) (hi : i ∈ interval m) (a) (hx : a ∈ A) :
      f (i • v + a) = i • f v + f a := by
    rw [h.add _ (hv _ hi) _ (subset_extend _ _ _ hx)
      (mem_extend.mpr ⟨i,hi,a,hx,rfl⟩),h.int hi hv]
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_extend.mp hz
    exact mem_extend.mpr ⟨i,hi,f a,mem_image_of_mem _ ha,(he i hi a ha).symm⟩
  intro hx
  obtain ⟨i,hi,b,hb,rfl⟩ := mem_extend.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨_,mem_extend.mpr ⟨i,hi,a,ha,rfl⟩,he i hi a ha⟩
theorem Boxed.transport (hb : Boxed n A) (hf : PartialAdd f A) :
    Boxed n (A.image f) := by
  induction hb with
  | @base B hz h =>
    refine .base (by simpa [hf.zero] using mem_image_of_mem f hz) ?_
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨x-y,h x hx y hy,eq_sub_iff_add_eq.mpr ?_⟩
    rw [← hf.add _ (h x hx y hy) _ hy (by simpa),sub_add_cancel]
  | @step k B v m h he ih =>
    have hm := hf.mono (subset_extend _ _ _)
    rw [hf.extend_image h.zero_mem]
    refine .step _ _ (ih hm) ?_
    rw [← hf.extend_image h.zero_mem,card_image_iff.mpr hf.inj,card_image_iff.mpr hm.inj,he]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
open Real
-- Sanders
structure Small (A : Finset G) (k : ℕ) : Prop where
  pos : 0 < k
  nonempty : A.Nonempty
  diff : ((A-A).card:ℝ) ≤ exp k * A.card
variable {k : ℕ}
theorem Small.growth (h : Small A k) (m n : ℕ) :
    ((m • A - n • A).card:ℝ) ≤ exp (((m:ℝ)+n)*k) * A.card := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr h.nonempty
  have hh := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
  push_cast at hh
  apply hh.trans
  rw [← Nat.cast_add,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ ha).mpr h.diff) _) ha.le
set_option maxHeartbeats 1600000 in
theorem Small.model (h : Small A k) (hg : Detects G) :
    ∃ M : ℕ, ∃ _ : NeZero M, ∃ B : Finset (ZMod M), Dense B (512*k) ∧
      A.card ≤ B.card * 64 ∧ ∃ f : ZMod M → G, PartialAdd f (4 • B - 4 • B) ∧
        (4 • B - 4 • B).image f ⊆ 4 • A - 4 • A := by
  let D := 12 • (A-A)
  let M := 3*(D.card+1)
  have hM : NeZero M := ⟨by unfold M; omega⟩
  obtain ⟨B,hb,hf⟩ := hg.model h.nonempty (le_refl M)
  refine ⟨M,hM,B,?_,hb,hf⟩
  have hd : (D.card:ℝ) ≤ exp (24*k) * A.card := by
    simpa only [D,diff_sum,Nat.cast_ofNat,show (12:ℝ)+12 = 24 by norm_num]
      using h.growth 12 12
  have hh : (1:ℝ) ≤ D.card := by
    exact_mod_cast card_pos.mpr (show D.Nonempty from (h.nonempty.sub h.nonempty).nsmul)
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.pos
  have hc : (384:ℝ) ≤ exp (40*k) := by
    have he : (41:ℝ) ≤ exp (20*k) * 2 := by linarith [add_one_le_exp (20*k)]
    rw [show 40*(k:ℝ) = 20*k + 20*k by ring,Real.exp_add]
    nlinarith
  unfold Dense
  rw [ZMod.card]
  calc
    (M:ℝ) ≤ 6 * D.card := by unfold M; push_cast; linarith
    _ ≤ 6 * (exp (24*k) * (B.card*64)) := by
      gcongr
      exact hd.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (exp_pos _).le)
    _ = 384 * exp (24*k) * B.card := by ring
    _ ≤ exp (40*k) * exp (24*k) * B.card := by gcongr
    _ = exp (((512*k:ℕ):ℝ)/8) * B.card := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
def rankBound (k : ℕ) : ℕ := 262144 * (512*k)^4
def loss (k : ℕ) : ℝ := 64 * (rankBound k:ℝ)^2
theorem rankBound_ge (k : ℕ) : k ≤ rankBound k := by
  unfold rankBound
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 512)).trans
    ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))
set_option maxHeartbeats 1600000 in
theorem Small.progression (h : Small A k) (hg : Detects G) :
    ∃ r ≤ rankBound k, ∃ U ⊆ 4 • A - 4 • A, Boxed r U ∧
      (A.card:ℝ) ≤ exp (loss k) * U.card := by
  obtain ⟨M,i,B,hd,hb,f,hf,he⟩ := h.model hg
  have hp := h.pos
  obtain ⟨r,hr,T,ht,hT,hc⟩ := hd.progression (by omega)
  have h₁ := hf.mono ht
  refine ⟨r,hr,T.image f,(image_mono f ht).trans he,hT.transport h₁,?_⟩
  rw [card_image_iff.mpr h₁.inj]
  have h₂ : (A.card:ℝ) ≤ (Fintype.card (ZMod M):ℝ)*64 := by
    exact_mod_cast hb.trans (Nat.mul_le_mul_right _ (card_le_univ B))
  have h₃ : (64:ℝ) ≤ exp (32 * (rankBound k:ℝ)^2) := by
    have ht : (1:ℝ) ≤ rankBound k := by exact_mod_cast hp.trans_le (rankBound_ge k)
    rw [show 32*(rankBound k:ℝ)^2 = 16*(rankBound k:ℝ)^2 + 16*(rankBound k:ℝ)^2 by ring,
      Real.exp_add]
    have hu := add_one_le_exp (16 * (rankBound k:ℝ)^2)
    have : 8 ≤ exp (16 * (rankBound k:ℝ)^2) := by nlinarith
    nlinarith
  apply h₂.trans
  apply (mul_le_mul hc h₃ (by norm_num) (by positivity)).trans
  rw [mul_right_comm,← Real.exp_add]
  unfold loss rankBound
  push_cast
  ring_nf
  exact le_rfl
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A : Finset G} {M m n : ℕ}
open Real
variable {k : ℕ}
omit [DecidableEq G] in
-- LongSide
theorem Detects.of_hom (h : ∀ x : G, x ≠ 0 → ∃ f : G →+ ℝ, f x ≠ 0) :
    Detects G := by
  intro x hx
  obtain ⟨f,hf⟩ := h x hx
  refine ⟨(3 / f x) • f,?_⟩
  rw [AddMonoidHom.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hf]
theorem Detects.singleton (hg : Detects G) (hz : 0 ∈ A)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a-b ∈ A) : A = {0} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hz)
  intro x hx
  apply mem_singleton.mpr
  by_contra he
  obtain ⟨f,hf⟩ := hg _ he
  obtain ⟨y,hy,hm⟩ := exists_max_image A f ⟨0,hz⟩
  have hl := hm _ (hs _ hy _ (hs _ hz _ hx))
  rw [map_sub,map_sub,map_zero,hf] at hl
  linarith
theorem Small.cover (hg : Detects G) (h : Small A k) :
    ∃ r ≤ rankBound k, ∃ U ⊆ 4 • A - 4 • A, Boxed r U ∧
      (A.card:ℝ) ≤ exp (loss k) * U.card ∧
      ∃ F ⊆ A, (F.card:ℝ) ≤ exp (9*k + loss k) ∧ A ⊆ F + (U-U) := by
  obtain ⟨r,hr,U,hu,hU,hc⟩ := h.progression hg
  refine ⟨r,hr,U,hu,hU,hc,ruzsa_covering_add ⟨0,hU.zero_mem⟩ ?_⟩
  have hs : A + U ⊆ 5 • A - 4 • A := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨c,hc',d,hd,rfl⟩ := mem_sub.mp (hu hb)
    rw [← add_sub_assoc]
    apply sub_mem_sub _ hd
    rw [show 5 = 4+1 by decide, succ_nsmul,add_comm]
    exact add_mem_add ha hc'
  have hv : ((5 • A - 4 • A).card:ℝ) ≤ exp (9*k) * A.card := by
    simpa only [Nat.cast_ofNat,show (5:ℝ)+4 = 9 by norm_num] using h.growth 5 4
  rw [Real.exp_add,mul_assoc]
  exact ((Nat.cast_le.mpr (card_le_card hs)).trans hv).trans (mul_le_mul_of_nonneg_left hc (exp_pos _).le)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89
-- FieldProjection
def Stable (E : Subfield ℂ) : Prop := ∀ z ∈ E, conj z ∈ E
def Over (P : Finset ℂ) (E : Subfield ℂ) : Prop :=
  ∃ u v : ℂ, u ≠ 0 ∧ ∀ x ∈ P, u * x + v ∈ E
namespace Beck
variable {E : Subfield ℂ} {P : Finset ℂ} {x y : ℂ}
def parallel (E : Subfield ℂ) (x y : ℂ) : Submodule E (ℂ →ₗ[E] ℂ) where
  carrier := {f | f x * y = f y * x}
  add_mem' := by
    intro f g hf hg
    change f x * y = f y * x at hf
    change g x * y = g y * x at hg
    simp only [Set.mem_ofPred_eq,LinearMap.add_apply,add_mul,hf,hg]
  zero_mem' := by simp
  smul_mem' := by
    intro c f hf
    change f x * y = f y * x at hf
    change (c • f x) * y = (c • f y) * x
    rw [smul_mul_assoc,smul_mul_assoc,hf]
theorem parallel_proper (h : x/y ∉ E) : parallel E x y ≠ ⊤ := by
  have hy : y ≠ 0 := fun he => h (by rw [he,div_zero]; exact E.zero_mem)
  have hx : x ∉ Submodule.span E ({y} : Set ℂ) := by
    intro hm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    apply h
    rw [← hc,Subfield.smul_def,smul_eq_mul,mul_div_cancel_right₀ _ hy]
    exact c.property
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hx
  have hfy : f y = 0 := hker (Submodule.subset_span (Set.mem_singleton _))
  let g := (Algebra.linearMap E ℂ).comp f
  intro he
  have hh : g ∈ parallel E x y := by rw [he]; exact Submodule.mem_top
  change (f x : ℂ) * y = (f y : ℂ) * x at hh
  rw [hfy,Subfield.coe_zero,zero_mul] at hh
  exact hf (Subtype.ext ((mul_eq_zero.mp hh).resolve_right hy))
theorem project (E : Subfield ℂ) (S : Finset ℂ) :
    ∃ f : ℂ →ₗ[E] ℂ, ∀ x ∈ S, ∀ y ∈ S, f x * y = f y * x → x/y ∈ E := by
  let T := (S ×ˢ S).filter (fun p => p.1/p.2 ∉ E)
  let W (p : T) := parallel E p.val.1 p.val.2
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W
    (fun p => parallel_proper (mem_filter.mp p.property).2)
  refine ⟨f,?_⟩
  intro x hx y hy he
  by_contra h
  exact hf ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h⟩⟩ he
theorem parallel_of_ratio {f : ℂ →ₗ[E] ℂ} (hy : y ≠ 0) (h : x/y ∈ E) :
    f x * y = f y * x := by
  let c : E := ⟨x/y,h⟩
  have he : x = c • y := (div_mul_cancel₀ _ hy).symm
  rw [he,map_smul,Subfield.smul_def,Subfield.smul_def,smul_eq_mul,smul_eq_mul]
  ring
def Faithful (P : Finset ℂ) (f : ℂ →ₗ[E] ℂ) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
    f (a-b)*(c-d) = f (c-d)*(a-b) → (a-b)/(c-d) ∈ E
theorem projection (P : Finset ℂ) (E : Subfield ℂ) : ∃ f : ℂ →ₗ[E] ℂ, Faithful P f := by
  obtain ⟨f,hf⟩ := project E ((P ×ˢ P).image fun a => a.1 - a.2)
  exact ⟨f,fun a ha b hb c hc d hd => hf _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩)
    _ (mem_image.mpr ⟨(c,d),mem_product.mpr ⟨hc,hd⟩,rfl⟩)⟩
theorem Faithful.line {f : ℂ →ₗ[E] ℂ} (hf : Faithful P f) {g : Motion} {z : ℂ}
    (hx : x ∈ sectionOf P f g) (hy : y ∈ sectionOf P f g) (hz : z ∈ sectionOf P f g) :
    (z-x)/(y-x) ∈ E := by
  obtain ⟨hx,hx'⟩ := mem_section.mp hx
  obtain ⟨hy,hy'⟩ := mem_section.mp hy
  obtain ⟨hz,hz'⟩ := mem_section.mp hz
  apply hf z hz x hx y hy x hx
  rw [map_sub,map_sub,← hz',← hx',← hy']
  unfold Motion.act
  ring
end Beck
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Beck
variable {P : Finset ℂ} {E : Subfield ℂ} {f : ℂ →ₗ[E] ℂ} {g : Motion}
-- FieldLines
theorem norm_bisector {z w : ℂ} (h : ‖z‖ = ‖z-w‖) :
    z * conj w + conj z * w = w * conj w := by
  have he : z * conj z = (z-w)*conj (z-w) := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  rw [map_sub] at he
  linear_combination he
theorem center_mem (he : Stable E) {z w : ℂ} (hw : w ∈ E) (hw' : w ≠ 0) (hw'' : w ≠ 1)
    (h₁ : ‖z‖ = ‖z-1‖) (h₂ : ‖z‖ = ‖z-w‖) : z ∈ E := by
  have h := norm_bisector h₁
  rw [map_one,mul_one,mul_one,mul_one] at h
  have h' := norm_bisector h₂
  have hmul : z * (conj w - w) = w * (conj w-1) := by
    linear_combination h' - w*h
  have hn : conj w - w ≠ 0 := by
    intro he
    rw [he,mul_zero] at hmul
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul.symm).resolve_left hw')
    exact hw'' ((sub_eq_zero.mp he).symm.trans h1)
  have hcw := he w hw
  rw [← (div_eq_iff hn).mpr hmul.symm]
  exact E.div_mem (E.mul_mem hw (E.sub_mem hcw E.one_mem)) (E.sub_mem hcw hw)
theorem center_ratio (he : Stable E) {a b c z : ℂ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hw : (c-a)/(b-a) ∈ E)
    (h₁ : dist z a = dist z b) (h₂ : dist z a = dist z c) : (z-a)/(b-a) ∈ E := by
  have hn := sub_ne_zero.mpr hab.symm
  apply center_mem he hw (div_ne_zero (sub_ne_zero.mpr hac.symm) hn)
  · intro h
    exact hbc (sub_left_injective ((div_eq_one_iff_eq hn).mp h).symm)
  · rw [div_sub_one hn,sub_sub_sub_cancel_right,norm_div,norm_div,← dist_eq_norm,
      ← dist_eq_norm,h₁,dist_eq_norm z b]
  · rw [← sub_div,sub_sub_sub_cancel_right,norm_div,norm_div,← dist_eq_norm,
      ← dist_eq_norm,h₂,dist_eq_norm z c]
theorem on_graph {a b c : ℂ} (ha : g.act a = f a) (hb : g.act b = f b)
    (hab : a ≠ b) (hc : (c-a)/(b-a) ∈ E) : g.act c = f c := by
  have hh := parallel_of_ratio (f:=f) (sub_ne_zero.mpr hab.symm) hc
  rw [map_sub,map_sub,← ha,← hb] at hh
  apply mul_right_cancel₀ (sub_ne_zero.mpr hab.symm)
  unfold Motion.act at hh ⊢
  linear_combination -hh
set_option maxHeartbeats 1600000 in
theorem section_cap (hP : 2 ≤ P.card) (hf : Faithful P f) (he : Stable E) (hp : ¬Over P E) (g : Motion) :
    (sectionOf P f g).card ≤ 2*distinctDistances P := by
  by_contra! hh
  have hlarge : 1 < (sectionOf P f g).card := by
    have hD := distinctDistances_pos hP
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hlarge
  have hba := sub_ne_zero.mpr hab.symm
  apply hp
  refine ⟨(b-a)⁻¹,-((b-a)⁻¹*a),inv_ne_zero hba,?_⟩
  intro z hz
  rw [← sub_eq_add_neg,← mul_sub,inv_mul_eq_div]
  apply hf.line ha hb
  by_contra h
  have hd : ∀ x ∈ sectionOf P f g, dist z x ∈ distanceSet P := by
    intro x hx
    exact mem_distanceSet.mpr ⟨z,hz,x,(mem_section.mp hx).1,fun heq => h (heq.symm ▸ hx),rfl⟩
  have hct : (sectionOf P f g).card ≤ 2 * (distanceSet P).card := by
    apply card_le_mul_card_image_of_maps_to hd
    intro d _
    by_contra! hm
    obtain ⟨x,hx,y,hy,w,hw,hxy,hxw,hyw⟩ := two_lt_card.mp hm
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    have hz' := center_ratio he hxy hxw hyw (hf.line hx hy hw)
      (hx'.trans hy'.symm) (hx'.trans hw'.symm)
    exact h (mem_section.mpr ⟨hz,on_graph (mem_section.mp hx).2 (mem_section.mp hy).2 hxy hz'⟩)
  exact hh.not_ge hct
theorem join_parallel {p q : Segment} (hp : vec p ≠ 0) (hq : vec q ≠ 0)
    (h : vec q / vec p ∈ E) :
    (join f q).u = f (vec p) / vec p := by
  change (f q.2-f q.1) / vec q = _
  rw [← map_sub,div_eq_div_iff hq hp]
  exact parallel_of_ratio hp h
def thin (P : Finset ℂ) (f : ℂ → ℂ) (t : ℕ) :=
  P.offDiag.filter fun p => (sectionOf P f (join f p)).card < 8*t
set_option maxHeartbeats 1600000 in
theorem thin_comparisons {t : ℕ} {S : Finset Comparison} (hs : S ⊆ Motion.all P)
    (hf : ∀ z ∈ S, z.2 ∈ thin P f t) (he : ∀ z ∈ S, (Motion.ofPair z).u ∈ E) :
    S.card ≤ 8*t*P.card^3 := by
  have hh (z : Comparison) (hz : z ∈ S) :
      (z.1,z.2.1) ∈ (P ×ˢ P) ×ˢ P := by
    obtain ⟨hx,hy,-⟩ := mem_comparisons.mp (hs hz)
    exact mem_product.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp hx).1,(mem_offDiag.mp hx).2.1⟩,
      (mem_offDiag.mp hy).1⟩
  have hu (z : Comparison) (hz : z ∈ S) :
      (join f z.2).u = f (vec z.1) / vec z.1 :=
    join_parallel (vec_ne_zero (mem_comparisons.mp (hs hz)).1)
      (vec_ne_zero (mem_comparisons.mp (hs hz)).2.1) (he z hz)
  rw [show P.card^3 = ((P ×ˢ P) ×ˢ P).card by rw [card_product,card_product]; ring]
  apply card_le_mul_card_image_of_maps_to (f:=fun z : Comparison => (z.1,z.2.1)) hh
  intro p _
  let U := S.filter fun z => (z.1,z.2.1) = p
  obtain h|⟨a,ha⟩ := U.eq_empty_or_nonempty
  · change U.card ≤ _
    simp [h]
  obtain ⟨ha',hp⟩ := mem_filter.mp ha
  apply le_trans _ (mem_filter.mp (hf a ha')).2.le
  apply card_le_card_of_injOn (fun z : Comparison => z.2.2)
  · intro z hz
    obtain ⟨hz',he'⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he'.trans hp.symm)
    have hj : join f z.2 = join f a.2 := by
      have heq : (join f z.2).u = (join f a.2).u := by rw [hu _ hz',hu _ ha',h₁]
      have hval (w : Segment) : (join f w).v = f w.1 - (join f w).u * w.1 := rfl
      have hv : (join f z.2).v = (join f a.2).v := by rw [hval,hval,heq,h₂]
      exact (show ∀ b c : Motion, b.u = c.u → b.v = c.v → b = c from
        by rintro ⟨_,_⟩ ⟨_,_⟩ h₁ h₂; exact (Motion.mk.injEq _ _ _ _).mpr ⟨h₁,h₂⟩) _ _ heq hv
    rw [← hj]
    exact (mem_offDiag.mp (join_hits (mem_comparisons.mp (hs hz')).2.1 f)).2.1
  · intro z hz w hw hzw
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    exact Prod.ext h₁ (Prod.ext h₂ hzw)
theorem field_exclusions (hP : 2 ≤ P.card) (he : Stable E) (hp : ¬Over P E)
    {t : ℕ} (ht : 0 < t) :
    ∃ T ⊆ P.offDiag,
      (P.offDiag.card:ℝ) ≤ T.card + (192 * P.card^2 / t +
        2*(distinctDistances P:ℝ)*(P.card*t)) ∧
      ∀ S ⊆ Motion.all P, (∀ z ∈ S, z.2 ∈ T) → (∀ z ∈ S, (Motion.ofPair z).u ∈ E) →
        S.card ≤ 8*t*P.card^3 := by
  obtain ⟨f,hf⟩ := projection P E
  refine ⟨thin P f t,filter_subset ..,?_,fun _ hs hh he => thin_comparisons hs hh he⟩
  have h := rich_pairs (P:=P) (card_pos.mp (by omega)) ht (section_cap hP hf he hp)
  push_cast at h
  apply le_trans _ (add_le_add le_rfl h)
  unfold thin
  exact_mod_cast (show P.offDiag.card ≤ _ from
    (by simpa only [not_lt] using
      (card_filter_add_card_filter_not (s:=P.offDiag) (fun p =>
        (sectionOf P f (join f p)).card < 8*t)).symm.le))
end Erdos89.Beck
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
open Filter
variable {P : Finset ℂ} {C H : ℝ}
-- Generation
set_option maxHeartbeats 1600000 in
theorem simultaneously (hP : 2 ≤ P.card)
    (S : Finset (Subfield ℂ)) (he : ∀ E ∈ S, Stable E ∧ ¬Over P E)
    {t : ℕ} (ht : 0 < t) :
    ∃ T ⊆ P.offDiag,
      (P.offDiag.card : ℝ) ≤ T.card + S.card *
        (192 * (P.card : ℝ)^2 / t + 2 * (distinctDistances P : ℝ) * (P.card * (t : ℝ))) ∧
      ∀ R ⊆ all P, (∀ z ∈ R, z.2 ∈ T) →
        (∀ z ∈ R, ∃ E ∈ S, (ofPair z).u ∈ E) →
        R.card ≤ S.card * (8 * t * P.card^3) := by
  choose! A hA hB hR using fun E h =>
    Beck.field_exclusions hP (he E h).1 (he E h).2 ht
  let B := fun E => P.offDiag \ A E
  refine ⟨P.offDiag \ S.biUnion B,sdiff_subset,?_,?_⟩
  · apply le_trans (b := ((P.offDiag \ S.biUnion B).card : ℝ) + (S.biUnion B).card)
    · exact_mod_cast card_le_card_sdiff_add_card
    apply add_le_add_right
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro E h
    dsimp [B]
    rw [card_sdiff_of_subset (hA E h), Nat.cast_sub (card_le_card (hA E h))]
    linarith [hB E h]
  · intro R hr ht' er
    let F := fun E : Subfield ℂ => R.filter fun z => (ofPair z).u ∈ E
    apply le_trans (b := (S.biUnion F).card)
    · apply card_le_card
      intro z hz
      obtain ⟨E,h,hz'⟩ := er z hz
      exact mem_biUnion.mpr ⟨E,h,mem_filter.mpr ⟨hz,hz'⟩⟩
    apply card_biUnion_le_card_mul
    intro E h
    refine hR E h _ ((filter_subset _ _).trans hr) ?_ (fun _ hz => (mem_filter.mp hz).2)
    intro z hz
    obtain ⟨hz',hne⟩ := mem_sdiff.mp (ht' z (mem_filter.mp hz).1)
    by_contra hy
    exact hne (mem_biUnion.mpr ⟨E,h,mem_sdiff.mpr ⟨hz',hy⟩⟩)
private theorem retained {m n d f a : ℝ}
    (hm : 0 ≤ m) (hn : 4 ≤ n) (hf : 1048576 * (m+1)^2 ≤ f) (hd : d * f ≤ n)
    (h : n*n-n ≤ a + m * (192*n^2/(2048*(m+1)) + 2*d*(n*(2048*(m+1))))) :
    n^2/2 ≤ a := by
  have hn' : 0 ≤ n := by linarith
  have hb : 0 < m+1 := by positivity
  have h₁ : m * (192*n^2/(2048*(m+1))) ≤ n^2/8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hm (sq_nonneg n)]
  have h₂ : m * (2*d*(n*(2048*(m+1)))) ≤ n^2/8 := by
    by_cases hh : 0 ≤ d
    · have hh' : 32768*m*(m+1) ≤ f := by
        nlinarith [sq_nonneg m]
      have hh'' := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh' hh).trans hd) hn'
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m * (2*(n*(2048*(m+1)))) by positivity)
        (le_of_not_ge hh)
      nlinarith
  nlinarith
set_option maxHeartbeats 1600000 in
theorem comparison_lower (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    {T : Finset Segment} (ht : T ⊆ P.offDiag) (hc : (P.card:ℝ)^2/2 ≤ T.card) :
    (P.card:ℝ)^3 * Real.sqrt (L P.card) / 4 ≤ (comparisons T lengthOf).card := by
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have h := comparisons_cs (S := T) (f := lengthOf) (B := distanceSet P)
    fun p h => mem_image_of_mem (fun p => dist p.1 p.2) (ht h)
  have hd := (ratio_le_iff (by omega : 1 ≤ P.card) 1).mp hp
  have hf := Real.sqrt_pos.2 (L_pos (by omega : 1 ≤ P.card))
  have hb : (P.card:ℝ)^4/4 ≤ (P.card:ℝ) / Real.sqrt (L P.card) * (comparisons T lengthOf).card := by
    apply le_trans (b := (T.card : ℝ)^2)
    · nlinarith [pow_le_pow_left₀ (by positivity) hc 2]
    apply le_trans (b := (distinctDistances P : ℝ) * (comparisons T lengthOf).card)
    · unfold distinctDistances
      exact_mod_cast h
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa using hd
  rw [div_mul_eq_mul_div, le_div_iff₀ hf] at hb
  apply le_of_mul_le_mul_left _ hn'
  linarith
def avoiding (P : Finset ℂ) (H : ℝ) (S : Finset (Subfield ℂ)) : Finset Comparison :=
  (all P).filter fun z => Middle P H (ofPair z) ∧ ∀ E ∈ S, (ofPair z).u ∉ E
set_option maxHeartbeats 800000 in
set_option maxHeartbeats 1600000 in
theorem many_avoiding (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hh : 1024 * C * Real.log H ≤ Real.sqrt (L P.card))
    (S : Finset (Subfield ℂ)) (he : ∀ E ∈ S, Stable E ∧ ¬Over P E)
    (hf : 1048576 * ((S.card:ℝ)+1)^2 ≤ Real.sqrt (L P.card)) :
    (P.card:ℝ)^3 * Real.sqrt (L P.card) / 8 ≤ (avoiding P H S).card := by
  let t := 2048 * (S.card + 1)
  obtain ⟨T,ht,hb,hr⟩ := simultaneously (by omega : 2 ≤ P.card) S he
    (show 0 < t by unfold t; omega)
  have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
  have hp' := (div_le_iff₀ hn').mp hp
  rw [one_mul] at hp'
  have ht' : (P.card:ℝ)^2 / 2 ≤ T.card := by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_of_pos_left _ (by omega))] at hb
    unfold t at hb
    push_cast at hb
    exact retained (Nat.cast_nonneg _) (by exact_mod_cast hn) hf hp' hb
  let A := comparisons T lengthOf
  let B := A.filter fun z => ¬ Middle P H (ofPair z)
  let D := A.filter fun z => ∃ E ∈ S, (ofPair z).u ∈ E
  have hs : A ⊆ all P := comparisons_mono ht _
  have hcov : A.card ≤ (avoiding P H S).card + B.card + D.card := by
    apply le_trans (b := ((avoiding P H S ∪ B) ∪ D).card)
    · apply card_le_card
      intro z hz
      by_cases h : Middle P H (ofPair z)
      · by_cases h' : ∃ E ∈ S, (ofPair z).u ∈ E
        · exact mem_union_right _ (mem_filter.mpr ⟨hz,h'⟩)
        push Not at h'
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs hz,h,h'⟩))
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
    exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hB : (B.card:ℝ) ≤ 64 * C * (P.card:ℝ)^3 * Real.log H :=
    hC.outside hc hH ((filter_subset _ _).trans hs) (fun _ hz => (mem_filter.mp hz).2)
  have hD : D.card ≤ S.card * (8 * t * P.card^3) :=
    hr D ((filter_subset _ _).trans hs)
      (fun _ hz => (mem_comparisons.mp (mem_filter.mp hz).1).2.1)
      (fun _ hz => (mem_filter.mp hz).2)
  have hD' : (D.card:ℝ) ≤ S.card * (8 * (2048 * ((S.card : ℝ)+1)) * (P.card:ℝ)^3) := by
    unfold t at hD
    exact_mod_cast hD
  have hS : (S.card:ℝ) * (8 * (2048 * ((S.card : ℝ)+1))) * 16 ≤ Real.sqrt (L P.card) := by
    nlinarith [(Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  have hl := (comparison_lower hn hp ht ht').trans (Nat.cast_le.mpr hcov)
  push_cast at hl
  have h0 : 0 ≤ (P.card:ℝ)^3 := by positivity
  linarith [mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hh h0]
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
open scoped ComplexConjugate
variable {P : Finset ℂ} {C H : ℝ} {E K : Subfield ℂ}
-- CoordinateField
theorem stable_of_unit {S : Set ℂ} (hs : ∀ u ∈ S, ‖u‖ = 1) :
    Stable (Subfield.closure S) := by
  have h : Subfield.closure S ≤ (Subfield.closure S).comap (starRingEnd ℂ) := by
    apply Subfield.closure_le.mpr
    intro z hz
    rw [SetLike.mem_coe, Subfield.mem_comap, ← Complex.inv_eq_conj (hs z hz)]
    exact (Subfield.closure S).inv_mem (Subfield.subset_closure hz)
  exact fun _ hz => h hz
theorem multiplier_mem (h : Over P E) {z : Comparison} (hz : z ∈ all P) :
    (ofPair z).u ∈ E := by
  obtain ⟨u,v,hu,he⟩ := h
  have hv : ∀ p ∈ P.offDiag, u * vec p ∈ E := by
    intro p hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    simpa only [add_sub_add_right_eq_sub,vec,mul_sub] using E.sub_mem (he _ hy) (he _ hx)
  obtain ⟨hx,hy,_⟩ := mem_comparisons.mp hz
  change vec _ / vec _ ∈ E
  rw [← mul_div_mul_left _ _ hu]
  exact E.div_mem (hv _ hy) (hv _ hx)
def coord (P : Finset ℂ) (H : ℝ) :=
  Subfield.closure {u | ∃ z ∈ all P, Middle P H (ofPair z) ∧ (ofPair z).u = u}
theorem stable_coord : Stable (coord P H) := by
  apply stable_of_unit
  rintro u ⟨z,_,hz,rfl⟩
  exact hz.1
theorem coord_le (h : Over P E) : coord P H ≤ E := by
  apply Subfield.closure_le.mpr
  rintro u ⟨z,hz,_,rfl⟩
  exact multiplier_mem h hz
theorem over_coord (hn : 4 ≤ P.card) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hh : 1024 * C * Real.log H ≤ Real.sqrt (L P.card))
    (hf : 4194304 ≤ Real.sqrt (L P.card)) : Over P (coord P H) := by
  by_contra he
  have h := many_avoiding hn hp hC hc hH hh {coord P H}
    (by simpa using And.intro stable_coord he) (by norm_num; exact hf)
  have ha : 0 < (avoiding P H {coord P H}).card := by
    have hn' : (0:ℝ) < P.card := by exact_mod_cast (by omega : 0 < P.card)
    have hf' : 0 < Real.sqrt (L P.card) := by linarith
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h)
  obtain ⟨z,hz⟩ := card_pos.mp ha
  obtain ⟨hz,hg,hf⟩ := mem_filter.mp hz
  exact hf _ (mem_singleton_self _) (Subfield.subset_closure ⟨z,hz,hg,rfl⟩)
end Erdos89.Motion
end
end
section
noncomputable section
open scoped Classical
open Cardinal
namespace Erdos89
-- EmbeddingCount
theorem extend_to_complex {K L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (f : K →+* ℂ) :
    ∃ g : L →+* ℂ, ∀ x, g (algebraMap K L x) = f x := by
  let : Algebra K ℂ := f.toAlgebra
  let g : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨g.toRingHom,fun x => g.commutes x⟩
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}
open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}
-- LargeScale
def middle (q : ℝ) := exp (exp (8*q))
structure Large (N : ℕ) (q : ℝ) (C : ℝ) : Prop where
  pos : 0 < N
  size : 10^15 ≤ q
  log : L N = exp (100*q)
  scale : exp (8*q) < Real.log N
  const : Cap C q
open Filter
set_option maxHeartbeats 1600000 in
theorem eventually_large (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Large N (W N / 100) C := by
  have ht := tendsto_W.atTop_div_const (by norm_num : (0:ℝ) < 100)
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (10^15)),
    (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop C)] with N hn hq hc'
  let q := W N/100
  have he : L N = exp (100*q) := by
    rw [show 100*q = W N by unfold q;ring,W,exp_log (L_pos (by omega))]
  refine ⟨by omega,hq,he,?_,hc,hc'⟩
  have h₁ := L_le_log hn
  rw [he] at h₁
  have h₂ : 2 * exp (8*q) < exp (100*q) := by
    ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
    change 10^15 ≤ q at hq
    linarith
  change exp (8*q) < _
  linarith
theorem Large.ge (h : Large N q C) : 1 ≤ q := by linarith [h.size]
theorem Large.posq (h : Large N q C) : 0 < q := by linarith [h.ge]
theorem Large.num (h : Large N q C) : Cap N (Real.log N) :=
  ⟨Nat.cast_nonneg _,(exp_log (Nat.cast_pos.mpr h.pos)).symm.le⟩
theorem Large.card (h : Large N q C) : (N:ℝ) = exp (Real.log N) := h.num.le.antisymm
    (exp_log (Nat.cast_pos.mpr h.pos)).le
theorem Large.middle_ge (h : Large N q C) : 2 ≤ middle q := by
  unfold middle
  linarith [Real.add_one_le_exp (8*q),Real.add_one_le_exp (exp (8*q)),h.ge]
theorem Large.q_cap (h : Large N q C) : Cap q (q/128) := by
  refine ⟨h.posq.le,?_⟩
  rw [show q/128 = q/256 + q/256 by ring,Real.exp_add]
  have ht := Real.add_one_le_exp (q/256)
  nlinarith [h.size]
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}
open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}
-- BudgetScale
set_option maxHeartbeats 1600000 in
theorem Large.poly (h : Large N q C) : 10^7*q ≤ exp q := by
  have := h.q_cap
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]
theorem Large.big (h : Large N q C) : 10^7*q < Real.log N :=
  h.poly.trans_lt ((exp_le_exp.mpr (by linarith [h.ge] : q ≤ 8*q)).trans_lt h.scale)
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}
open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}
variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}
-- Regular
set_option maxHeartbeats 1600000 in
theorem Large.four (h : Large N q C) : 4 ≤ N := by
  have h₁ : (4:ℝ) ≤ N := by
    rw [h.card];((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast);linarith [h.ge,h.big]
  exact_mod_cast h₁
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}
open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}
variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}
variable {R : Finset Comparison} {g : Motion} {T M b : ℝ}
-- Pruning
structure Regime (P : Finset ℂ) (q C : ℝ) : Prop extends Large P.card q C where
  ratio_le : ratio P ≤ 1
  incidences : SparseCount C
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}
open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}
variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}
variable {ι : Type*} [Fintype ι] {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- Simultaneous
set_option maxHeartbeats 1600000 in
theorem Regime.over (h : Regime P q C) : Over P (coord P (middle q)) := by
  have he : √(L P.card) = exp (50*q) := by
    rw [h.log,← Real.exp_half,show 100*q/2 = 50*q by ring]
  apply over_coord h.four h.ratio_le h.incidences h.const.nonneg h.middle_ge
  · have := h.const
    rw [he,middle,Real.log_exp];((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast);linarith [h.size]
  rw [he];((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast);linarith [h.size]
end Erdos89.Scale
end
end
section
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
-- ChartDensity
def corner (κ : Type*) : (κ → ℤ) →+ (κ → ℝ) :=
  AddMonoidHom.mk' (fun x i => (x i:ℝ)) (by simp [funext_iff])
end Erdos89.Scale
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
-- UniformPlaces
def Rate (f : ℝ → ℝ) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
theorem grows (ha : 0 < a) (t : ℝ) :
    ∀ᶠ x in atTop, t ≤ exp (a*x) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
set_option maxHeartbeats 1600000 in
theorem Rate.lt (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x < exp (b*x) := by
  obtain ⟨c,ha,hc⟩ := exists_between hb
  filter_upwards [h c ha, eventually_gt_atTop 0] with x hx hx'
  exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
set_option maxHeartbeats 1600000 in
theorem Rate.le (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x) := (h.lt hb).mono fun _ h => h.le
set_option maxHeartbeats 1600000 in
theorem Rate.const (t : ℝ) : Rate (fun _ => t) 0 := fun _ h => grows h |t|
set_option maxHeartbeats 1600000 in
theorem Rate.self : Rate (fun x => x) 0 := by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht : b/2*x ≤ exp (b/2*x) := by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)
set_option maxHeartbeats 1600000 in
theorem Rate.power (a : ℝ) : Rate (fun x => exp (a*x)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
set_option maxHeartbeats 1600000 in
theorem Rate.mul (h : Rate f a) (k : Rate g b) : Rate (fun x => f x * g x) (a+b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem Rate.div (h : Rate f a) (b : ℝ) : Rate (fun x => f x / exp (b*x)) (a-b) := by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
set_option maxHeartbeats 1600000 in
theorem Rate.pow (h : Rate f a) (n : ℕ) : Rate (fun x => f x ^ n) (n*a) := by
  induction n with
  | zero => simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h
set_option maxHeartbeats 1600000 in
theorem Rate.add (h : Rate f a) (k : Rate g b) : Rate (fun x => f x + g x) (max a b) := by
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
set_option maxHeartbeats 1600000 in
theorem Rate.mono (h : Rate f a) (hb : a ≤ b) : Rate f b :=
  fun c hc => h c (hb.trans_lt hc)
set_option maxHeartbeats 1600000 in
theorem Rate.ceil (h : Rate f 0) : Rate (fun x => (⌈f x⌉₊ : ℝ)) 0 := by
  intro c hc
  filter_upwards [h c hc, (Rate.const 2 |>.mul h).le (b := c) (by simpa),
    grows hc 2] with x hx hy hz
  rw [abs_of_nonneg (by positivity)]
  by_cases hf : f x ≤ 0
  · simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
  · linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
set_option maxHeartbeats 1600000 in
theorem Rate.small (h : Rate f a) (ha : a < 0) (ht : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ b := by
  obtain ⟨c,ha,hc⟩ := exists_between ha
  filter_upwards [h.le ha,grows (neg_pos.mpr hc) b⁻¹] with x hx hy
  rw [neg_mul,exp_neg, inv_le_inv₀ ht (exp_pos _)] at hy
  exact hx.trans hy
set_option maxHeartbeats 1600000 in
theorem Rate.subpower (h : Rate f a) (hb : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)) := by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b := b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)
theorem pow_scale (a x : ℝ) (n : ℕ) :
    exp (a*x) ^ n = exp ((n*a)*x) := by rw [mul_assoc,exp_nat_mul]
theorem pow_scale_le (x y : ℝ) (n : ℕ) : exp x ^ n ≤ exp y ↔ (n:ℝ)*x ≤ y := by
  rw [← exp_nat_mul, exp_le_exp]
set_option maxHeartbeats 1600000 in
theorem double (ha : a < b) (n : ℕ) :
    ∀ᶠ x in atTop, exp (exp (a*x)) ^ n ≤ exp (exp (b*x)) := by
  simp_rw [pow_scale_le]
  exact ((Rate.const n).mul (Rate.power a)).le (by simpa using ha)
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {I O : Finset ι}
def big (δ x : ℝ) := exp (exp (δ*x))
set_option maxHeartbeats 1600000 in
theorem big_ge (hd : 0 < δ) (C : ℝ) : ∀ᶠ x in atTop, C ≤ big δ x :=
  (Rate.const C).subpower hd
set_option maxHeartbeats 1600000 in
theorem big_bound (ha : 0 < δ) (b : ℝ) :
    ∀ᶠ x in atTop, exp (b*x) ≤ big δ x := (Rate.power b).subpower ha
theorem big_pow (ha : a < b) (n : ℕ) :
    ∀ᶠ x in atTop, big a x ^ n ≤ big b x := double ha n
theorem big_mono (hx : 0 ≤ x) (ha : a ≤ b) : big a x ≤ big b x :=
  exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx))
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {I O : Finset ι}
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}
-- CutPlaces
theorem expW (hn : 1 ≤ n) : exp (W n) = L n := exp_log (L_pos hn)
theorem sqrtL (hn : 1 ≤ n) : √(L n) = exp (0.5*W n) := by
  rw [show (0.5:ℝ)*W n = W n/2 by ring,exp_half,expW hn]
theorem count_dist (hn : 1 ≤ P.card) (hp : ratio P ≤ 1) :
    (distinctDistances P:ℝ) ≤ P.card / exp (0.5*W P.card) := by
  rwa [ratio_le_iff hn,one_mul,sqrtL hn] at hp
theorem root_price (hn : 1 ≤ P.card) (hp : ratio P ≤ 1)
    {p : ℝ} (hc : p ≤ exp (a*W P.card) * P.card ^ 3)
    (hw : 0 ≤ W P.card) (h : a-0.5 ≤ -2*b) :
    √((distinctDistances P:ℝ) * p) ≤ exp (-b*W P.card)*P.card^2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ P.card / exp (0.5*W P.card) * (exp (a*W P.card) * P.card ^ 3) :=
      (mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (mul_le_mul_of_nonneg_right (count_dist hn hp) (by positivity))
    _ = exp ((a-0.5)*W P.card)*(P.card:ℝ)^4 := by rw [sub_mul,exp_sub]; ring
    _ ≤ exp ((-2*b)*W P.card)*(P.card:ℝ)^4 := by gcongr
    _ = _ := by rw [mul_pow, pow_scale, show ((2:ℕ):ℝ)* -b = -2*b by push_cast; ring]; ring
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
-- FractionalModel
theorem detects : Detects ℂ := by
  apply Detects.of_hom
  intro x hx
  by_cases h : x.re = 0
  · exact ⟨Complex.imAddGroupHom,fun he => hx (Complex.ext h he)⟩
  · exact ⟨Complex.reAddGroupHom,h⟩
def sides (M : ι → ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun i => interval (M i)
def form (β : ι → ℂ) (u : ι → ℤ) : ℂ := ∑ i, (u i : ℂ) * β i
@[simp] theorem mem_sides {u : ι → ℤ} : u ∈ sides M ↔ ∀ i, u i ∈ interval (M i) :=
  Fintype.mem_piFinset
theorem card_sides (M : ι → ℕ) : (sides M).card = ∏ i, (2*M i+1) := by
  simp [sides,Fintype.card_piFinset]
theorem form_sub (β : ι → ℂ) (u v : ι → ℤ) :
    form β (u-v) = form β u - form β v := by
  simp [form,sub_mul,sum_sub_distrib]
theorem form_add (β : ι → ℂ) (u v : ι → ℤ) :
    form β (u+v) = form β u + form β v := by
  simp [form,add_mul,sum_add_distrib]
structure Proper (B : Finset ℂ) (β : ι → ℂ) (M : ι → ℕ) : Prop where
  positive : ∀ i, 0 < M i
  image : (sides M).image (form β) = B
  size : (sides M).card = B.card
theorem Proper.base :
    Proper {0} (fun _ : Fin 0 => (0:ℂ)) (fun _ => 0) := by
  refine ⟨fun i => Fin.elim0 i,?_,?_⟩
  · ext x
    simp [form,eq_comm]
  · simp [card_sides]
set_option maxHeartbeats 1600000 in
theorem Proper.step {β : Fin r → ℂ} {M : Fin r → ℕ} (h : Proper B β M) (v : ℂ)
    (hm : 0 < m) (he : (extend B v m).card = (2*m+1)*B.card) :
    Proper (extend B v m) (Fin.cons (α := fun _ => ℂ) v β)
      (Fin.cons (α := fun _ => ℕ) m M) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hm
    | succ i => simpa using h.positive i
  · rw [← h.image]
    ext x
    simp only [mem_image,mem_extend,form,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rw [mem_sides] at hu
      exact ⟨u 0,hu 0,_,⟨fun i => u i.succ,mem_sides.mpr fun i =>
        by simpa using hu i.succ,rfl⟩,by simp [zsmul_eq_mul]⟩
    · rintro ⟨j,hj,_,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨Fin.cons (α := fun _ => ℤ) j u,mem_sides.mpr ?_,by simp [zsmul_eq_mul]⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hj
      | succ i => simpa using mem_sides.mp hu i
  · rw [card_sides,Fin.prod_univ_succ,he,← h.size,card_sides]
    simp
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
theorem unpack (h : Boxed k B) :
    ∃ r ≤ k, ∃ (β : Fin r → ℂ) (M : Fin r → ℕ), Proper B β M := by
  induction h with
  | base h₀ hB =>
    rw [detects.singleton h₀ hB]
    exact ⟨0,le_rfl,_,_,Proper.base⟩
  | @step k B v m hB he ih =>
    obtain ⟨r,hr,β,M,h⟩ := ih
    by_cases hm : m = 0
    · have h' := subset_extend B v m
      have : B = extend B v m := eq_of_subset_of_card_le h' (by rw [he,hm];simp)
      rw [← this]
      exact ⟨r,by omega,β,M,h⟩
    · exact ⟨r+1,by omega,_,_,h.step v (Nat.pos_of_ne_zero hm) he⟩
theorem Proper.side_le (h : Proper B β M) (i : ι) : 2*M i+1 ≤ B.card := by
  rw [← h.size,card_sides]
  exact single_le_prod' (f := fun j => 2*M j+1) (fun _ _ => Nat.succ_pos _) (mem_univ i)
theorem form_single (β : ι → ℂ) (i : ι) (t : ℤ) :
    form β (Pi.single i t) = (t:ℂ)*β i := by
  simp [form,Pi.single_apply,ite_mul]
structure Chart (P : Finset ℂ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  β : ι → ℂ
  M : ι → ℕ
  U : Finset ℂ
  A : Finset ℂ
  proper : Proper U β M
  inside : U ⊆ 4 • P - 4 • P
  offsets : A ⊆ P
  label : ℂ → ℂ
  coeff : ℂ → ι → ℤ
  mem : ∀ p ∈ P, label p ∈ A
  bound : ∀ p ∈ P, ∀ i, |(coeff p i:ℝ)| ≤ 2 * M i
  value : ∀ p ∈ P, p = label p + form β (coeff p)
theorem chart (hp : Proper U β M) (hi : U ⊆ 4 • P - 4 • P)
    (ha : A ⊆ P) (hc : P ⊆ A + (U - U)) :
    ∃ a : Chart P ι, a.U = U ∧ a.A = A := by
  have h (p : ℂ) (h : p ∈ P) : ∃ (x : ℂ) (u : ι → ℤ),
      x ∈ A ∧ (∀ i, |(u i:ℝ)| ≤ 2 * M i) ∧ p = x + form β u := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (hc h)
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_sub.mp hy
    rw [← hp.image] at hv hw
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
    refine ⟨x,v-w,hx,?_,by rw [form_sub]⟩
    intro i
    rw [Pi.sub_apply,Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith [interval_abs (mem_sides.mp hv' i),interval_abs (mem_sides.mp hw' i)])
  choose! x u hx hu he using h
  exact ⟨⟨β,M,U,A,hp,hi,ha,x,u,hx,hu,he⟩,rfl,rfl⟩
theorem proper_cover (h : Additive.Small P k) :
    ∃ r ≤ rankBound k, ∃ a : Chart P (Fin r), (P.card:ℝ) ≤ exp (Additive.loss k)*a.U.card ∧
      (a.A.card:ℝ) ≤ exp (9*k+Additive.loss k) := by
  obtain ⟨m,hm,U,hU,hp,hs,A,ha,hb,hc⟩ := h.cover detects
  obtain ⟨r,hr,β,M,h⟩ := unpack hp
  obtain ⟨a,h₁,h₂⟩ := chart h hU ha hc
  exact ⟨r,hr.trans hm,a,h₁.symm ▸ hs,h₂.symm ▸ hb⟩
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
theorem same_motion {d : Comparison} (h : left c = left d)
    (hu : (ofPair c).u = (ofPair d).u) : ofPair c = ofPair d := by
  change (c.1.1,c.2.1) = (d.1.1,d.2.1) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  change vec c.2 / vec c.1 = vec d.2 / vec d.1 at hu
  unfold ofPair
  rw [hu,h₁,h₂]
theorem inject_at {d : Comparison} (hc : c ∈ Motion.all P) (hd : d ∈ Motion.all P)
    (he : ofPair c = ofPair d) (hl : left c = left d) (hy : c.1.2 = d.1.2) : c = d := by
  have h₁ := (mem_matchesOf.mp (right_mem hc)).2
  have h₂ := (mem_matchesOf.mp (right_mem hd)).2
  unfold right at h₁ h₂
  simp only at h₁ h₂
  rw [he,hy,h₂] at h₁
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj (show (c.1.1,c.2.1) = (d.1.1,d.2.1) from hl)
  exact Prod.ext (Prod.ext h₃ hy) (Prod.ext h₄ h₁.symm)
set_option maxHeartbeats 1600000 in
theorem few_rotations {α : Type*} [DecidableEq α] {T : Finset α} (f : Comparison → α)
    (h : S ⊆ Motion.all P) (hm : ∀ c ∈ S, Middle P H (ofPair c))
    (hf : ∀ c ∈ S, f c ∈ T)
    (hu : ∀ c ∈ S, ∀ d ∈ S, f c = f d → (ofPair c).u = (ofPair d).u) :
    (S.card:ℝ) ≤ T.card * (P.card:ℝ)^2 * (P.card / H^2) := by
  apply Spatial.count_by (I := T ×ˢ (P ×ˢ P)) (f := fun c => (f c,left c))
    (fun c hc => mem_product.mpr ⟨hf _ hc,(mem_matchesOf.mp (left_mem (h hc))).1⟩)
    (by simp [sq]) (by positivity)
  intro B hb he
  by_cases ha : B.Nonempty
  · obtain ⟨c,hc⟩ := ha
    have hl (d) (hd : d ∈ B) : left d = left c := (Prod.mk.inj (he d hd c hc)).2
    have hg (d) (hd : d ∈ B) : ofPair d = ofPair c :=
      same_motion (hl d hd) (hu d (hb hd) c (hb hc) (Prod.mk.inj (he d hd c hc)).1)
    apply le_trans _ (hm c (hb hc)).2.2
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun d : Comparison => d.1.2)
    · intro d hd
      rw [← hg d hd]
      exact (mem_offDiag.mp (source_matches (h (hb hd)))).2.1
    · intro d hd e he hde
      exact inject_at (h (hb hd)) (h (hb he)) ((hg d hd).trans (hg e he).symm)
        ((hl d hd).trans (hl e he).symm) hde
  · rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
    positivity
set_option maxHeartbeats 1600000 in
theorem by_comparisons (h : D ⊆ P.offDiag) (hC : SparseCount C) (hc : 0 ≤ C) (hh : 2 ≤ H)
    (ht : ∀ S ⊆ comparisons D lengthOf, (∀ c ∈ S, Middle P H (ofPair c)) → (S.card:ℝ) ≤ X) :
    (D.card:ℝ)^2 ≤ distinctDistances P * (64*C*P.card^3*log H + X) := by
  let T := comparisons D lengthOf
  let f := fun c => Middle P H (ofPair c)
  have h₁ := hC.outside hc hh (S := T.filter (fun c => ¬ f c))
    ((filter_subset ..).trans (comparisons_mono h _)) (fun c he => (mem_filter.mp he).2)
  have h₂ := ht (T.filter f) (filter_subset ..) (fun _ he => (mem_filter.mp he).2)
  have h₃ : D.card^2 ≤ distinctDistances P * T.card :=
    comparisons_cs (S := D) (f := lengthOf) (B := distanceSet P)
      (fun x hx => mem_image.mpr ⟨x,h hx,rfl⟩)
  apply le_trans (by exact_mod_cast h₃ : (D.card:ℝ)^2 ≤ distinctDistances P * (T.card:ℝ))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu := congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not (s := T) f)
  rw [Nat.cast_add] at hu
  linarith
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
namespace Chart
variable (a : Chart P ι)
def shift (s : Segment) := a.label s.2 - a.label s.1
def code (c : Comparison) := (a.shift c.1,a.shift c.2)
theorem code_mem (h : c ∈ Motion.all P) :
    a.code c ∈ (a.A-a.A) ×ˢ (a.A-a.A) := by
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp h
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp ht
  exact mem_product.mpr ⟨sub_mem_sub (a.mem _ h₂) (a.mem _ h₁),
    sub_mem_sub (a.mem _ h₄) (a.mem _ h₃)⟩
def Recovers (H : ℝ) (x : ℂ) :=
  x = 0 ∨ ∃ c ∈ Motion.all P, ∃ d ∈ Motion.all P,
    a.shift c.1 = x ∧ a.code c = a.code d ∧ Middle P H (ofPair c) ∧
    Middle P H (ofPair d) ∧ (ofPair c).u ≠ (ofPair d).u
def lost (H : ℝ) := (P ×ˢ P).filter fun s => ¬a.Recovers H (a.shift s)
theorem lost_off : a.lost H ⊆ P.offDiag := by
  intro s hs
  obtain ⟨hp,he⟩ := mem_filter.mp hs
  exact mem_offDiag.mpr ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,
    fun h => he (.inl (by rw [shift,h,sub_self]))⟩
set_option maxHeartbeats 1600000 in
theorem lost_sq (hC : SparseCount C) (hc : 0 ≤ C) (hh : 2 ≤ H)
    (ha : (a.A.card:ℝ)^2 ≤ H) :
    ((a.lost H).card:ℝ)^2 ≤ distinctDistances P * (64*C*P.card^3*log H + P.card^3) := by
  apply by_comparisons (a.lost_off) hC hc hh
  intro T ht hm
  have h : T ⊆ Motion.all P := ht.trans (comparisons_mono a.lost_off _)
  have hu (c) (hc : c ∈ T) (d) (hd : d ∈ T) (he : a.code c = a.code d) :
      (ofPair c).u = (ofPair d).u := by
    by_contra hn
    exact (mem_filter.mp (mem_comparisons.mp (ht hc)).1).2
      (.inr ⟨c,h hc,d,h hd,rfl,he,hm c hc,hm d hd,hn⟩)
  apply le_trans (few_rotations a.code h hm (fun _ he => a.code_mem (h he)) hu)
  have hm : ((a.A-a.A).card:ℝ) ≤ H :=
    le_trans (Nat.cast_le.mpr card_sub_le) (by rw [Nat.cast_mul,← sq]; exact ha)
  rw [card_product,Nat.cast_mul,← sq]
  calc
    _ ≤ H^2 * P.card^2 * (P.card / H^2) := by gcongr
    _ = _ := by
      have : 0 < H := by linarith
      field_simp
theorem rich (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H) (hg : Middle P H g) :
    ∃ p ∈ domain P g, ∃ q ∈ domain P g,
      p ≠ q ∧ a.label p = a.label q ∧ a.label (g.act p) = a.label (g.act q) := by
  have he : (a.A ×ˢ a.A).card < (domain P g).card := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [card_product,Nat.cast_mul,← sq]
    exact (ha.trans_lt (by nlinarith : H < H^2)).trans_le hg.2.1
  obtain ⟨p,hp,q,hq,hpq,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to he
    (f := fun p => (a.label p,a.label (g.act p))) (fun p hp => mem_product.mpr
      ⟨a.mem _ (mem_domain.mp hp).1,a.mem _ (mem_domain.mp hp).2⟩)
  exact ⟨p,hp,q,hq,hpq,Prod.mk.inj h⟩
theorem plenty (hn : 0 < P.card) (hh : ((a.lost H).card:ℝ) ≤ X * P.card^2) :
    ∃ x ∈ P, ∃ Q ⊆ P, ((P \ Q).card:ℝ) ≤ X * P.card ∧
      ∀ z ∈ Q, a.Recovers H (a.label z - a.label x) := by
  let bad := fun x => P.filter (fun z => ¬a.Recovers H (a.label z - a.label x))
  have he : ∑ x ∈ P, (bad x).card = (a.lost H).card := by
    unfold lost
    rw [card_filter,sum_product]
    simp only [bad,card_filter,shift]
    rfl
  have ht : ∑ x ∈ P, ((bad x).card:ℝ) ≤ ∑ _x ∈ P, X * P.card := by
    rw [← Nat.cast_sum,he,sum_const,nsmul_eq_mul]
    exact hh.trans_eq (by ring)
  obtain ⟨x,hx,hs⟩ := exists_le_of_sum_le (card_pos.mp hn) ht
  refine ⟨x,hx,P \ bad x,sdiff_subset,?_,?_⟩
  · rwa [Finset.sdiff_sdiff_eq_self (show bad x ⊆ P from filter_subset ..)]
  · intro z hz
    exact of_not_not fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)
end Chart
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
def Sized (w : ι → ℤ) (X : ℝ) := ∀ i, |(w i:ℝ)| ≤ X
def Short (β : ι → ℂ) (X : ℝ) (z : ℂ) := ∃ w, Sized w X ∧ form β w = z
def pair (β : ι → ℂ) (γ : κ → ℂ) (i : ι × κ) := β i.1 * γ i.2
def pad (β : ι → ℂ) (i : Option ι) := i.elim 1 β
theorem Short.add (hx : Short β X x) (hy : Short β Y y) : Short β (X+Y) (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨u+v,?_,form_add ..⟩
  intro i
  rw [Pi.add_apply,Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hu i) (hv i))
theorem Short.sub (hx : Short β X x) (hy : Short β Y y) : Short β (X+Y) (x-y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨u-v,?_,form_sub ..⟩
  intro i
  rw [Pi.sub_apply,Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (hu i) (hv i))
theorem Short.mul {γ : κ → ℂ} (hx : Short β X x) (hy : Short γ Y y) :
    Short (pair β γ) (X*Y) (x*y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨fun i => u i.1*v i.2,?_,?_⟩
  · intro i
    rw [Int.cast_mul,abs_mul]
    exact mul_le_mul (hu _) (hv _) (abs_nonneg _) ((abs_nonneg _).trans (hu i.1))
  · rw [form,form,form,Fintype.sum_prod_type,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul,pair]
    ring
theorem Short.mono (hx : Short β X x) (h : X ≤ Y) : Short β Y x := by
  obtain ⟨u,hu,he⟩ := hx
  exact ⟨u,fun i => (hu i).trans h,he⟩
theorem Short.pad (hx : Short β X x) (h : 0 ≤ X) : Short (Progress.pad β) X x := by
  obtain ⟨u,hu,rfl⟩ := hx
  refine ⟨fun i => i.elim 0 u,?_,?_⟩
  · rintro (_|i)
    · simpa
    · exact hu i
  · simp [form,Fintype.sum_option,Progress.pad]
theorem one_short (β : ι → ℂ) (h : 1 ≤ X) : Short (pad β) X 1 := by
  refine ⟨Pi.single none 1,?_,by simp [form_single,pad]⟩
  rintro (_|i)
  · simpa
  · simp [zero_le_one.trans h]
theorem zero_short (β : ι → ℂ) (h : 0 ≤ X) : Short β X 0 :=
  ⟨0,fun _ => by simpa,by simp [form]⟩
namespace Chart
variable (a : Chart P ι)
def size (P : Finset ℂ) : ℝ := 4 * P.card^8
def vecOf (s : Segment) := a.coeff s.2 - a.coeff s.1
theorem value_vec (hs : s ∈ P.offDiag) : vec s = a.shift s + form a.β (a.vecOf s) := by
  obtain ⟨hp,hq,_⟩ := mem_offDiag.mp hs
  rw [vec,shift,vecOf,form_sub]
  linear_combination a.value s.2 hq - a.value s.1 hp
theorem width_le (i : ι) : (a.M i:ℝ) ≤ P.card^8 := by
  have hu : a.U.card ≤ P.card ^ 8 := by
    apply le_trans (card_le_card a.inside) (card_sub_le.trans _)
    simpa only [← pow_add] using Nat.mul_le_mul
      (card_nsmul_le (n := 4) (s := P)) (card_nsmul_le (n := 4) (s := P))
  have hh := (a.proper.side_le i).trans hu
  exact_mod_cast (by omega : a.M i ≤ P.card ^ 8)
theorem control (hs : s ∈ P.offDiag) :
    Short (pad a.β) (size P) (vec s - a.shift s) := by
  obtain ⟨hp,hq,_⟩ := mem_offDiag.mp hs
  rw [a.value_vec hs,add_sub_cancel_left]
  apply Short.pad _ (by unfold size; positivity)
  refine ⟨a.vecOf s,?_,rfl⟩
  intro i
  rw [vecOf,Pi.sub_apply,Int.cast_sub]
  apply (abs_sub _ _).trans
  unfold size
  linarith [a.bound _ hp i,a.bound _ hq i,a.width_le i]
end Chart
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
namespace Chart
variable (a : Chart P ι)
theorem multiplier (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hg : Middle P H g) :
    ∃ u : ℂ, u ≠ 0 ∧ Short (pad a.β) (size P) u ∧ Short (pad a.β) (size P) (u*g.u) := by
  obtain ⟨p,hp,q,hq,h,he,hf⟩ := a.rich ha hh hg
  obtain ⟨hp,hp'⟩ := mem_domain.mp hp
  obtain ⟨hq,hq'⟩ := mem_domain.mp hq
  have hx : (p,q) ∈ P.offDiag := mem_offDiag.mpr ⟨hp,hq,h⟩
  have hne : g.act p ≠ g.act q := by
    intro e
    have hn : g.u ≠ 0 := norm_ne_zero_iff.mp (by rw [hg.1]; norm_num)
    exact h (mul_left_cancel₀ hn (add_right_cancel e))
  have hy : (g.act p,g.act q) ∈ P.offDiag := mem_offDiag.mpr ⟨hp',hq',hne⟩
  refine ⟨q-p, vec_ne_zero hx,?_,?_⟩
  · simpa only [vec,shift,he,sub_self,sub_zero] using a.control hx
  · rw [show (q-p)*g.u=g.act q-g.act p by unfold act; ring]
    simpa only [vec,shift,hf,sub_self,sub_zero] using a.control hy
def quad (a : Chart P ι) := pair (pad a.β) (pad a.β)
def cube (a : Chart P ι) := pair a.quad (pad a.β)
theorem equation (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H) (hc : c ∈ Motion.all P)
    (hg : Middle P H (ofPair c)) :
    ∃ u : ℂ, u ≠ 0 ∧ Short (pad a.β) (size P) u ∧ Short (pad a.β) (size P) (u*(ofPair c).u) ∧
      Short a.quad (2 * size P^2) (u*((ofPair c).u*a.shift c.1-a.shift c.2)) := by
  obtain ⟨u,hu,h₁,h₂⟩ := a.multiplier ha hh hg
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp hc
  refine ⟨u,hu,h₁,h₂,?_⟩
  have he : (ofPair c).u * vec c.1 = vec c.2 := div_mul_cancel₀ _ (vec_ne_zero hs)
  have h := (h₁.mul (a.control ht)).sub (h₂.mul (a.control hs))
  unfold quad
  convert h using 1
  · ring
  · linear_combination u * he
set_option maxHeartbeats 1600000 in
theorem solve (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H) (hn : 0 < P.card)
    (h : a.Recovers H x) :
    ∃ u : ℂ, u ≠ 0 ∧ Short a.quad (2 * size P^2) u ∧ Short a.cube (4 * size P^3) (u*x) := by
  rcases h with rfl | ⟨c,hc,d,hd,rfl,hcd,hg,hg',hne⟩
  · have hn' : (1:ℝ) ≤ P.card := by exact_mod_cast hn
    have h₀ : 1 ≤ size P := by unfold size; linarith [one_le_pow₀ hn' (n := 8)]
    have h₁ := one_short a.β h₀
    refine ⟨1,one_ne_zero,?_,by rw [mul_zero]; exact zero_short _ (by unfold size; positivity)⟩
    unfold quad
    simpa only [mul_one] using (h₁.mul h₁).mono
      (by nlinarith : size P*size P ≤ 2*size P^2)
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := a.equation ha hh hc hg
  obtain ⟨v,hv,h₄,h₅,h₆⟩ := a.equation ha hh hd hg'
  have h₇ := (h₂.mul h₄).sub (h₅.mul h₁)
  have h₈ := (h₃.mul h₄).sub (h₆.mul h₁)
  refine ⟨u*(ofPair c).u*v-v*(ofPair d).u*u,?_,h₇.mono (le_of_eq (by ring)),?_⟩
  · rw [show u*(ofPair c).u*v-v*(ofPair d).u*u=u*v*((ofPair c).u-(ofPair d).u) by ring]
    exact mul_ne_zero (mul_ne_zero hu hv) (sub_ne_zero.mpr hne)
  obtain ⟨he,hf⟩ := Prod.mk.inj hcd
  rw [← he,← hf] at h₈
  unfold cube
  convert h₈ using 1 <;> ring
end Chart
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
structure Model (Q : Finset ℂ) (ι : Type) [Fintype ι] (X : ℝ) where
  num : ℂ → ι → ℤ
  den : ℂ → ι → ℤ
  num_le : ∀ p ∈ Q, Sized (num p) X
  den_le : ∀ p ∈ Q, Sized (den p) X
def Model.Valid (m : Model Q ι X) (f : ℂ → ℂ) (z : ι → ℂ) :=
  ∀ p ∈ Q, form z (m.den p) ≠ 0 ∧ form z (m.num p) = f p * form z (m.den p)
def joined (u : ι → ℤ) (v : κ → ℤ) := Sum.elim u v
theorem Sized.join {u : ι → ℤ} {v : κ → ℤ} (hu : Sized u X) (hv : Sized v X) :
    Sized (joined u v) X := by
  rintro (i|i)
  · exact hu i
  · exact hv i
theorem form_join {γ : κ → ℂ} {u : ι → ℤ} {v : κ → ℤ} :
    form (Sum.elim β γ) (joined u v) = form β u + form γ v := by
  simp [form,joined,Fintype.sum_sum_type]
theorem form_zero (β : ι → ℂ) : form β 0 = 0 := by simp [form]
theorem form_scale (c : ℂ) (β : ι → ℂ) (u : ι → ℤ) :
    form (fun i => c * β i) u = c * form β u := by
  unfold form
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)
theorem sized_zero (hX : 0 ≤ X) : Sized (0 : ι → ℤ) X := fun _ => by simpa
namespace Chart
variable (a : Chart P ι)
set_option maxHeartbeats 1600000 in
theorem rebuild (h : Q ⊆ P) (hx : x ∈ P) (hn : 0 < P.card)
    (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p-a.label x)) :
    ∃ b : ℂ → Option ι × Option ι → ℤ, ∀ p ∈ Q, ∃ d : ℂ,
      d ≠ 0 ∧ Sized (b (a.label p)) (2 * size P^2) ∧
      form a.quad (b (a.label p)) = d ∧ Short a.cube (6 * size P^3) (d*(p-x)) := by
  have h₁ (y : ℂ) (hy : a.Recovers H (y-a.label x)) :
      ∃ b d, d ≠ 0 ∧ Sized b (2 * size P^2) ∧ form a.quad b = d ∧
        Short a.cube (4 * size P^3) (d*(y-a.label x)) := by
    obtain ⟨d,hd,⟨b,hb,he⟩,hs⟩ := a.solve ha hh hn hy
    exact ⟨b,d,hd,hb,he,hs⟩
  choose! b d hd hb he hs using h₁
  refine ⟨b,fun p hp => ⟨_,hd _ (hr p hp),hb _ (hr p hp),he _ (hr p hp),?_⟩⟩
  have ht : Short (pad a.β) (size P) (p-x-(a.label p-a.label x)) := by
    by_cases ha : x = p
    · subst p
      simp only [sub_self]
      exact zero_short _ (by unfold size; positivity)
    · exact a.control (s := (x,p)) (mem_offDiag.mpr ⟨hx,h hp,ha⟩)
  have hd' : Short a.quad (2 * size P^2) (d (a.label p)) :=
    ⟨_,hb _ (hr p hp),he _ (hr p hp)⟩
  have ht' := (hs _ (hr p hp)).add (hd'.mul ht)
  rw [← mul_add,add_sub_cancel] at ht'
  exact ht'.mono (by ring_nf; exact le_rfl)
abbrev Double (ι : Type) := Option ι × Option ι
abbrev Params (ι : Type) := ((Double ι) × Option ι) ⊕ (Double ι) ⊕ (Double ι)
set_option maxHeartbeats 1600000 in
theorem linear_model (h : Q ⊆ P) (hx : x ∈ P) (hn : 0 < P.card)
    (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p-a.label x))
    (u v : ℂ) :
    ∃ m : Model Q (Params ι) (6 * size P^3),
      (Q.image m.den).card ≤ a.A.card ∧ ∃ z, m.Valid (fun p => u*p+v) z := by
  obtain ⟨b,he⟩ := a.rebuild h hx hn ha hh hr
  simp only [Short] at he
  choose! d hd hb hf w hw hg using he
  let n := fun p => joined (w p) (joined (b (a.label p)) (0 : Double ι → ℤ))
  let t := fun y => joined (0 : Double ι × Option ι → ℤ)
    (joined (0 : Double ι → ℤ) (b y))
  have hn' : (1:ℝ) ≤ P.card := by exact_mod_cast hn
  have h₀ : 1 ≤ size P := by unfold size; linarith [one_le_pow₀ hn' (n := 8)]
  have hs : 2 * size P^2 ≤ 6 * size P^3 := by
    have : size P^2 ≤ size P^3 := pow_le_pow_right₀ h₀ (by decide)
    linarith [sq_nonneg (size P)]
  have hz : 0 ≤ 6 * size P^3 := by unfold size; positivity
  have ht (p) (hp : p ∈ Q) : Sized (b (a.label p)) (6*size P^3) :=
    fun i => (hb p hp i).trans hs
  let m : Model Q (Params ι) (6*size P^3) :=
    ⟨n,fun p => t (a.label p),fun p hp => (hw p hp).join ((ht p hp).join (sized_zero hz)),
      fun p hp => (sized_zero hz).join ((sized_zero hz).join (ht p hp))⟩
  refine ⟨m,le_trans (card_le_card ?_) (card_image_le (s := a.A) (f := t)),
    Sum.elim (fun i => u*a.cube i) (Sum.elim (fun i => (u*x+v)*a.quad i) a.quad),?_⟩
  · exact image_subset_iff.mpr fun p hp => mem_image.mpr ⟨_,a.mem _ (h hp),rfl⟩
  · intro p hp
    simp only [m,n,t,form_join,form_scale,hg p hp,hf p hp,form_zero,zero_add,add_zero]
    exact ⟨hd p hp,by ring⟩
end Chart
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
-- LocalCountable
def Pins (Q : Finset ℂ) (v : ι → ℂ) (I : Finset ι) :=
  ∀ i ∈ I, ∃ n : ℕ, n ≤ Q.card ∧ v i = n
def Homogeneous (m₀ : Model Q ι X) (y₀ : ℂ → ℂ) (w : ι → ℂ) :=
  ∀ p ∈ Q, form w (m₀.num p) = y₀ p * form w (m₀.den p)
def Rigid (m₀ : Model Q ι X) (y₀ : ℂ → ℂ) (I : Finset ι) :=
  ∀ w, m₀.Homogeneous y₀ w → (∀ i ∈ I, w i = 0) → w = 0
theorem form_shift (v w : ι → ℂ) (t : ℂ) (f : ι → ℤ) :
    form (fun i => v i + t*w i) f = form v f + t*form w f := by
  simp only [form,mul_add,sum_add_distrib,mul_sum]
  exact congrArg (fun z => _ + z) (sum_congr rfl fun _ _ => by ring)
theorem form_difference (u v : ι → ℂ) (f : ι → ℤ) :
    form (u-v) f = form u f - form v f := by
  simp [form,mul_sub,sum_sub_distrib]
set_option maxHeartbeats 1600000 in
theorem adjust (h : m₀.Valid y₀ v) (hw : m₀.Homogeneous y₀ w) {j : ι} (hj : w j ≠ 0) :
    ∃ t : ℂ, m₀.Valid y₀ (fun i => v i + t*w i) ∧ ∃ n : ℕ, n ≤ Q.card ∧ v j + t*w j = n := by
  let avoid := fun p => v j + (-form v (m₀.den p) / form w (m₀.den p)) * w j
  have hi : (Q.image avoid).card < ((range (Q.card+1)).image (Nat.cast : ℕ → ℂ)).card := by
    rw [card_image_of_injective _ Nat.cast_injective,card_range]
    exact Nat.lt_succ_of_le card_image_le
  obtain ⟨x,hx,ha⟩ := exists_mem_notMem_of_card_lt_card hi
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  let t := ((n:ℂ) - v j) / w j
  have he : v j + t*w j = n := by unfold t; rw [div_mul_cancel₀ _ hj,add_sub_cancel]
  refine ⟨t,?_,n,Nat.le_of_lt_succ (mem_range.mp hn),he⟩
  intro p hp
  obtain ⟨h₁,h₂⟩ := h p hp
  rw [form_shift,form_shift]
  refine ⟨?_,by rw [h₂,hw p hp]; ring⟩
  intro hz
  have hn : form w (m₀.den p) ≠ 0 := fun h => h₁ (by simpa [h] using hz)
  apply ha
  exact mem_image.mpr ⟨p,hp,by
    unfold avoid
    rw [show -form v (m₀.den p) / form w (m₀.den p) = t from
      (div_eq_iff hn).mpr (by linear_combination -hz),he]⟩
theorem pin (h : ∃ v, m₀.Valid y₀ v) :
    ∃ v I, m₀.Valid y₀ v ∧ Pins Q v I ∧ m₀.Rigid y₀ I := by
  let A := univ.filter fun I : Finset ι => ∃ v, m₀.Valid y₀ v ∧ Pins Q v I
  obtain ⟨v,hv⟩ := h
  have h₀ : ∅ ∈ A := mem_filter.mpr ⟨mem_univ _,v,hv,by simp [Pins]⟩
  obtain ⟨I,hI,hmax⟩ := exists_max_image A card ⟨∅,h₀⟩
  obtain ⟨v,hv,hp⟩ := (mem_filter.mp hI).2
  refine ⟨v,I,hv,hp,?_⟩
  intro w hw he
  by_contra hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hJ : j ∉ I := fun hj' => hj (he j hj')
  obtain ⟨t,ht,hn⟩ := adjust hv hw hj
  have h' : insert j I ∈ A := by
    refine mem_filter.mpr ⟨mem_univ _,_,ht,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hn
    · simpa only [he i hi,mul_zero,add_zero] using hp i hi
  have := hmax _ h'
  rw [card_insert_of_notMem hJ] at this
  omega
end Model
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
theorem Rigid.unique (h : m₀.Rigid y₀ I)
    (hv : m₀.Homogeneous y₀ v) (hw : m₀.Homogeneous y₀ w) (he : ∀ i ∈ I, v i = w i) :
    v = w := by
  apply sub_eq_zero.mp
  apply h
  · intro p hp
    rw [form_difference,form_difference,hw p hp,hv p hp,mul_sub]
  · exact fun i hi => sub_eq_zero.mpr (he i hi)
theorem retract (L : Subfield ℂ) :
    ∃ f : ℂ →+ ℂ, (∀ x, f x ∈ L) ∧ (∀ x ∈ L, f x = x) ∧
      ∀ x ∈ L, ∀ y, f (x*y) = x*f y := by
  let g := Algebra.linearMap L ℂ
  have hi : Function.Injective g := FaithfulSMul.algebraMap_injective L ℂ
  obtain ⟨h,hh⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let f := g.comp h
  refine ⟨f.toAddMonoidHom,fun x => (h x).property,?_,?_⟩
  · intro x hx
    let x' : L := ⟨x,hx⟩
    have he : h (g x') = x' := DFunLike.congr_fun hh x'
    change g (h (g x')) = _
    rw [he]
    rfl
  · intro x hx y
    exact f.map_smul (⟨x,hx⟩ : L) y
theorem form_map (f : ℂ →+ ℂ) (v : ι → ℂ) (u : ι → ℤ) :
    form (fun i => f (v i)) u = f (form v u) := by
  unfold form
  rw [map_sum]
  exact sum_congr rfl fun i _ => by simp only [← zsmul_eq_mul,map_zsmul]
theorem Rigid.mem (h : m₀.Rigid y₀ I) (hv : m₀.Valid y₀ v) (hp : Pins Q v I)
    {L : Subfield ℂ} (hy : ∀ p ∈ Q, y₀ p ∈ L) : ∀ i, v i ∈ L := by
  obtain ⟨f,hm,hf,hg⟩ := retract L
  have he : (fun i => f (v i)) = v := by
    refine h.unique ?_ (fun p hp => (hv p hp).2) ?_
    · intro p hP
      rw [form_map,form_map,(hv p hP).2,hg _ (hy p hP)]
    · intro i hi
      apply hf
      obtain ⟨n,_,hn⟩ := hp i hi
      rw [hn]
      rw [← map_natCast L.subtype]
      exact (n:L).property
  intro i
  rw [← congrFun he i]
  exact hm _
theorem Rigid.algebraic (h : m₀.Rigid y₀ I) (hv : m₀.Valid y₀ v) (hp : Pins Q v I)
    (hy : ∀ p ∈ Q, y₀ p ∈ F.K) : ∀ i, IsAlgebraic ℚ (v i) := by
  intro i
  let u : F.K := ⟨_,h.mem hv hp hy i⟩
  exact IsAlgebraic.algebraMap (A := ℂ) (IsAlgebraic.of_finite ℚ u)
end Model
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
def row (a : ι → ℤ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, (a i : ℂ) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)
@[simp] theorem row_apply (a : ι → ℤ) (v : ι → ℂ) : row a v = form v a := by
  simp [row,form]
theorem form_cont (a : ι → ℤ) : Continuous (fun v => form v a) := by
  simpa only [← row_apply] using (row a).continuous
def matrix (m : Model Q ι X) (I : Finset ι) (y : ℂ → ℂ) :
    (ι → ℂ) →L[ℂ] ((Q → ℂ) × (I → ℂ)) :=
  (ContinuousLinearMap.pi (fun p : Q => row (m.num p) - y p • row (m.den p))).prod
    (ContinuousLinearMap.pi (fun i : I => ContinuousLinearMap.proj i.val))
theorem matrix_apply (m : Model Q ι X) (I : Finset ι) (y : ℂ → ℂ) (v : ι → ℂ) :
    matrix m I y v = (fun p : Q => form v (m.num p) - y p * form v (m.den p),fun i : I => v i) := by
  ext <;> simp [matrix]
theorem matrix_cont (m : Model Q ι X) (I : Finset ι) : Continuous (m.matrix I) := by
  rw [continuous_clm_apply]
  intro w
  simp only [matrix_apply]
  fun_prop
theorem matrix_inj :
    Function.Injective (m₀.matrix I y₀) ↔ m₀.Rigid y₀ I := by
  rw [injective_iff_map_eq_zero]
  simp only [matrix_apply,Prod.mk_eq_zero,funext_iff,Pi.zero_apply,sub_eq_zero,
    Subtype.forall,Rigid,Homogeneous,and_imp]
theorem Rigid.nearby (hr : m₀.Rigid y₀ I) :
    ∀ᶠ y in 𝓝 y₀, m₀.Rigid y I := by
  have h := ContinuousLinearMap.isOpen_injective.preimage (matrix_cont m₀ I)
  exact (h.eventually_mem (x := y₀) (matrix_inj.mpr hr)).mono fun _ hy => matrix_inj.mp hy
def output (m : Model Q ι X) (v : ι → ℂ) (p : ℂ) :=
  if p ∈ Q then form v (m.num p) / form v (m.den p) else 0
theorem Valid.out (h : m₀.Valid y₀ v) (hp : p ∈ Q) : m₀.output v p = y₀ p := by
  rw [output,if_pos hp,(h p hp).2,mul_div_cancel_right₀ _ (h p hp).1]
theorem Valid.self (h : m₀.Valid y₀ v) : m₀.Valid (m₀.output v) v :=
  fun p hp => by rw [h.out hp]; exact h _ hp
theorem Valid.cont (h : m₀.Valid y₀ v) : ContinuousAt m₀.output v := by
  apply continuousAt_pi.mpr
  intro p
  by_cases hp : p ∈ Q
  · simp only [output,if_pos hp]
    exact (form_cont _).continuousAt.div (form_cont _).continuousAt (h p hp).1
  · simp only [output,if_neg hp]
    exact continuousAt_const
theorem Valid.nearby (h : m₀.Valid y₀ v) :
    ∀ᶠ w in 𝓝 v, m₀.Valid (m₀.output w) w := by
  apply (eventually_all_finset Q).mpr
  intro p hp
  filter_upwards [(form_cont _).continuousAt.eventually_ne (h p hp).1] with w hw
  exact ⟨hw,by rw [output,if_pos hp,div_mul_cancel₀ _ hw]⟩
theorem Valid.rigid (h : m₀.Valid y₀ v) (hr : m₀.Rigid y₀ I) : m₀.Rigid (m₀.output v) I := by
  intro w hw
  exact hr w (fun p hp => by rw [hw p hp,h.out hp])
end Model
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
def Preserves (Q : Finset ℂ) (f : ℂ → ℂ) :=
  ∀ c ∈ Motion.all Q, dist (f c.1.1) (f c.1.2) = dist (f c.2.1) (f c.2.2)
def Enough (n : ℕ) :=
  ∀ Q : Finset ℂ, Q.card = n → ratio Q ≤ 1 → FieldModel Q (100*(W n)^2)
set_option maxHeartbeats 1600000 in
theorem not_more (he : Preserves Q y₀) :
    distinctDistances (Q.image y₀) ≤ distinctDistances Q := by
  let f := fun s : Segment => dist (y₀ s.1) (y₀ s.2)
  have h : distanceSet (Q.image y₀) ⊆ Q.offDiag.image f := by
    intro t ht
    obtain ⟨⟨z,w⟩,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hz,hw,hne⟩ := mem_offDiag.mp hs
    obtain ⟨x,hx,hz⟩ := mem_image.mp hz
    obtain ⟨y,hy,hw⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun h => hne
      (hz.symm.trans ((congrArg _ h).trans hw))⟩,by simp [f,hz,hw]⟩
  apply le_trans (card_le_card h)
  have hs (s) (hs : s ∈ Q.offDiag.image f) : ∃ p ∈ Q.offDiag, f p = s := mem_image.mp hs
  choose! g hg hf using hs
  apply card_le_card_of_injOn (fun s => lengthOf (g s))
  · exact fun s h => mem_image.mpr ⟨_,hg s h,rfl⟩
  · intro x hx y hy he'
    have e : (g x,g y) ∈ Motion.all Q := mem_comparisons.mpr ⟨hg _ hx,hg _ hy,he'⟩
    exact (hf x hx).symm.trans ((he _ e).trans (hf y hy))
theorem field_of_preserves (hq : ratio Q ≤ 1) (ha : Enough Q.card)
    (hi : Set.InjOn y₀ (Q : Set ℂ)) (he : Preserves Q y₀)
    (hp : p ∈ Q) (ht : t ∈ Q) (hz : y₀ p = 0) (ho : y₀ t = 1) :
    ∃ F : StableField, (F.degree : ℝ) ≤ 100*(W Q.card)^2 ∧ ∀ x ∈ Q, y₀ x ∈ F.K := by
  have hc := card_image_iff.mpr hi
  have hr : ratio (Q.image y₀) ≤ 1 := by
    apply le_trans _ hq
    unfold ratio
    rw [hc]
    gcongr
    exact not_more he
  obtain ⟨F,hF,⟨a⟩⟩ := ha _ hc hr
  have h (x) (hx : x ∈ Q) := a.image (y₀ x) (mem_image_of_mem _ hx)
  have hv := h _ hp
  rw [hz,mul_zero,zero_add] at hv
  have hu := F.K.sub_mem (h _ ht) hv
  rw [ho,mul_one,add_sub_cancel_right] at hu
  refine ⟨F,hF,fun x hx => ?_⟩
  have hs := F.K.div_mem (F.K.sub_mem (h x hx) hv) hu
  rwa [add_sub_cancel_right,mul_div_cancel_left₀ _ a.hu] at hs
theorem Valid.inj_nearby (h : m₀.Valid y₀ v) (hi : Set.InjOn y₀ (Q : Set ℂ)) :
    ∀ᶠ w in 𝓝 v, Set.InjOn (m₀.output w) (Q : Set ℂ) := by
  have h' : ∀ᶠ w in 𝓝 v, ∀ p ∈ Q.offDiag, m₀.output w p.1 ≠ m₀.output w p.2 := by
    apply (eventually_all_finset _).mpr
    intro s hs
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
    have h₀ : m₀.output v s.1 - m₀.output v s.2 ≠ 0 := by
      rw [h.out hx,h.out hy]
      exact sub_ne_zero.mpr (hi.ne hx hy hne)
    have ht := continuousAt_pi.mp h.cont
    exact ((ht s.1 |>.sub (ht s.2)).eventually_ne h₀).mono fun _ h => sub_ne_zero.mp h
  exact h'.mono fun _ hw x hx y hy he => by_contra fun hn =>
    hw (x,y) (mem_offDiag.mpr ⟨hx,hy,hn⟩) he
end Model
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
structure Anchored (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) : Prop where
  ratio_le : ratio Q ≤ 1
  size : Enough Q.card
  first : p ∈ Q
  second : t ∈ Q
  good : m.Valid (m.output v) v
  inj : Set.InjOn (m.output v) (Q : Set ℂ)
  pins : Pins Q v I
  rigid : m.Rigid (m.output v) I
  zero : m.output v p = 0
  one : m.output v t = 1
  equal : Preserves Q (m.output v)
theorem anchored (hq : ratio Q ≤ 1) (ha : Enough Q.card)
    (hi : Set.InjOn y₀ (Q : Set ℂ)) (he : Preserves Q y₀)
    (hp : p ∈ Q) (ht : t ∈ Q) (hz : y₀ p = 0) (ho : y₀ t = 1)
    (hv : ∃ v, m₀.Valid y₀ v) :
    ∃ v I, m₀.Anchored I v p t ∧ m₀.Valid y₀ v := by
  obtain ⟨v,I,h,hf,hr⟩ := pin hv
  refine ⟨v,I,⟨hq,ha,hp,ht,h.self,?_,hf,h.rigid hr,(h.out hp).trans hz,
    (h.out ht).trans ho,?_⟩,h⟩
  · intro x hx y hy ht
    exact hi hx hy ((h.out hx).symm.trans (ht.trans (h.out hy)))
  · intro c hc
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
    obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp h₁
    obtain ⟨h₅,h₆,_⟩ := mem_offDiag.mp h₂
    rw [h.out h₃,h.out h₄,h.out h₅,h.out h₆]
    exact he c hc
def Constraints (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) (w : ι → ℂ) :=
  (∀ i ∈ I, w i = v i) ∧ m.output w p = 0 ∧ m.output w t = 1 ∧ Preserves Q (m.output w)
theorem Anchored.nearby (h : m₀.Anchored I v p t) :
    ∀ᶠ w in 𝓝 v, m₀.Valid (m₀.output w) w ∧
      (m₀.Constraints I v p t w → ∀ i, IsAlgebraic ℚ (w i)) := by
  filter_upwards [h.good.nearby,h.good.inj_nearby h.inj,h.good.cont.eventually h.rigid.nearby]
    with w hv hi hr
  refine ⟨hv,?_⟩
  rintro ⟨hw,h₀,h₁,he⟩
  obtain ⟨F,_,hF⟩ := field_of_preserves h.ratio_le h.size hi he h.first h.second h₀ h₁
  exact Rigid.algebraic hr hv (fun i hi => by rw [hw i hi]; exact h.pins i hi) hF
end Model
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators
namespace Erdos89.Elim
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}
-- Eliminate
def Root (x H : ℝ) := ∃ p : ℤ[X], p ≠ 0 ∧ p.eval₂ (Int.castRingHom ℝ) x = 0 ∧
    ∀ k, |(p.coeff k:ℝ)| ≤ H
theorem circle_coeff (p : ℂ[X]) (hb : 0 ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ B) (k : ℕ) : ‖p.coeff k‖ ≤ B := by
  by_cases hk : p.coeff k = 0
  · rwa [hk,norm_zero]
  have he : ‖p.coeff k‖^2 ≤ B^2 := by
    apply le_trans (single_le_sum (f := fun i => ‖p.coeff i‖^2)
      (fun _ _ => sq_nonneg _) (mem_support_iff.mpr hk))
    rw [sum_sq_norm_coeff_eq_circleAverage]
    refine circleAverage_mono_on_of_le_circle
      ((p.continuous.norm.pow 2).continuousOn.circleIntegrable' ) ?_
    intro z hz
    rw [Metric.mem_sphere,dist_zero_right,abs_one] at hz
    exact pow_le_pow_left₀ (norm_nonneg _) (h z hz) _
  exact le_of_sq_le_sq he hb
def plug {R : Type} [CommRing R] (s t : R) : ℤ[X][X] →+* R :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom R) t) s
theorem plug_cont (p : ℤ[X][X]) :
    Continuous fun st : ℝ × ℝ => plug st.1 st.2 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a =>
    have hc : Continuous fun st : ℝ × ℝ => a.eval₂ (Int.castRingHom ℝ) st.2 := by
      simp_rw [eval₂_eq_eval_map]
      exact (Polynomial.continuous _).comp continuous_snd
    change Continuous fun st : ℝ × ℝ =>
      (monomial n a).eval₂ (eval₂RingHom (Int.castRingHom ℝ) st.2) st.1
    simp_rw [eval₂_monomial]
    exact hc.mul (continuous_fst.pow _)
theorem plug_circle (p : ℤ[X][X]) (hb : 0 ≤ B)
    (h : ∀ s t : ℂ, ‖s‖ = 1 → ‖t‖ = 1 → ‖plug s t p‖ ≤ B) (k n : ℕ) :
    |((p.coeff k).coeff n:ℝ)| ≤ B := by
  have h' : ∀ t : ℂ, ‖t‖ = 1 → ‖eval t ((p.coeff k).map (Int.castRingHom ℂ))‖ ≤ B := by
    intro t ht
    have hu : ∀ s : ℂ, ‖s‖ = 1 →
        ‖eval s (p.map (eval₂RingHom (Int.castRingHom ℂ) t))‖ ≤ B := by
      intro s hs
      rw [eval_map]
      exact h s t hs ht
    have he := circle_coeff _ hb hu k
    rw [coeff_map] at he
    rw [eval_map]
    exact he
  have hc := circle_coeff _ hb h' n
  rw [coeff_map] at hc
  simpa using hc
end Erdos89.Elim
end
noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators
namespace Erdos89.Elim
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}
set_option maxHeartbeats 1600000 in
theorem lowest {p : ℤ[X][X]} (hp : p ≠ 0) (hb : 0 ≤ B)
    (h : ∀ s t : ℂ, ‖s‖ = 1 → ‖t‖ = 1 → ‖plug s t p‖ ≤ B)
    (hl : ∃ᶠ u : ℝ × ℝ in 𝓝 (0,x), u.1 ≠ 0 ∧ plug u.1 u.2 p = 0) : Root x B := by
  obtain ⟨q,hq⟩ := X_pow_dvd_iff.mpr (fun _ hn =>
    coeff_eq_zero_of_lt_natTrailingDegree (p := p) hn)
  have he : p.coeff p.natTrailingDegree = q.coeff 0 := by
    have hu := congrArg (fun r : ℤ[X][X] => r.coeff p.natTrailingDegree) hq
    exact hu.trans (by simpa only [zero_add] using coeff_X_pow_mul q p.natTrailingDegree 0)
  refine ⟨p.coeff p.natTrailingDegree,coeff_natTrailingDegree_ne_zero.mpr hp,?_,plug_circle p hb h _⟩
  have hz : plug (0:ℝ) x q = 0 := by
    by_contra hz
    obtain ⟨u,⟨hu,ht⟩,hw⟩ := (hl.and_eventually
      ((plug_cont q).continuousAt.eventually_ne hz)).exists
    rw [hq,map_mul,map_pow] at ht
    exact (mul_ne_zero (pow_ne_zero _ (by
      change Polynomial.eval₂ _ _ X ≠ 0
      rwa [eval₂_X])) hw) ht
  rw [he]
  change Polynomial.eval₂ (eval₂RingHom (Int.castRingHom ℝ) x) 0 q = 0 at hz
  rw [eval₂_at_zero] at hz
  exact hz
def two (A : Matrix ι ι ℤ) (mark : ι → Prop) : Matrix ι ι ℤ[X][X] :=
  Matrix.diagonal (fun i => if mark i then X else C X) - A.map (fun a => C (C a))
theorem two_nonzero (A : Matrix ι ι ℤ) (mark : ι → Prop) : (two A mark).det ≠ 0 := by
  let f := evalRingHom (X:ℤ[X])
  have he : f.mapMatrix (two A mark) = A.charmatrix := by
    ext i j : 2
    simp only [two,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,
      Matrix.diagonal_apply,map_sub,Matrix.charmatrix_apply]
    simp [f,apply_ite]
  intro hh
  have h := f.map_det (two A mark)
  rw [he,hh,map_zero] at h
  exact A.charpoly_monic.ne_zero h.symm
theorem two_plug (A : Matrix ι ι ℤ) (mark : ι → Prop) {R : Type} [CommRing R] (s t : R) :
    (plug s t).mapMatrix (two A mark) =
      Matrix.diagonal (fun i => if mark i then s else t) - A.map (Int.castRingHom R) := by
  ext i j
  simp only [two,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,Matrix.diagonal_apply,
    map_sub]
  split_ifs <;> simp [plug]
theorem two_singular (A : Matrix ι ι ℤ) (mark : ι → Prop) (v : ι → ℝ) (hv : v ≠ 0)
    (h : ∀ i, (if mark i then x else y) * v i = ∑ j, (A i j:ℝ)*v j) :
    plug x y (two A mark).det = 0 := by
  rw [RingHom.map_det,two_plug]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,?_⟩
  rw [Matrix.sub_mulVec,sub_eq_zero]
  funext i
  rw [Matrix.mulVec_diagonal,h]
  rfl
end Erdos89.Elim
end
noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators
namespace Erdos89.Elim
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}
def matrixCost (n : ℕ) (B : ℝ) := ((n:ℝ)*(1+B))^n
theorem matrixCost_pos (n : ℕ) (hb : 0 ≤ B) : 0 ≤ matrixCost n B := by
  unfold matrixCost
  positivity
theorem det_bound (A : Matrix ι ι ℂ) (h : ∀ i j, ‖A i j‖ ≤ B) (hb : 0 ≤ B) :
    ‖A.det‖ ≤ ((Fintype.card ι:ℝ) * B)^(Fintype.card ι) := by
  rw [Matrix.det_apply']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ _i : ι, B := by
      apply sum_le_sum
      intro σ _
      rw [norm_mul,norm_prod]
      have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [hs,one_mul]
      exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => h _ _
    _ ≤ _ := by
      simp only [prod_const,card_univ,sum_const,nsmul_eq_mul,Fintype.card_perm,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow _) (by positivity)
theorem two_root {A : Matrix ι ι ℤ} {mark : ι → Prop}
    (ha : ∀ i j, |(A i j:ℝ)| ≤ B) (hb : 0 ≤ B)
    (h : ∃ᶠ u : ℝ × ℝ in 𝓝 (0,x), u.1 ≠ 0 ∧
      ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ i, (if mark i then u.1 else u.2)*v i = ∑ j, (A i j:ℝ)*v j) :
    Root x (matrixCost (Fintype.card ι) B) := by
  refine lowest (two_nonzero A mark) (matrixCost_pos _ hb) ?_ (h.mono ?_)
  swap
  · intro u hu
    obtain ⟨hu,v,hv,he⟩ := hu
    exact ⟨hu,two_singular A mark v hv he⟩
  · intro s t hs ht
    rw [RingHom.map_det,two_plug]
    apply det_bound _ _ (by positivity)
    intro i j
    rw [Matrix.sub_apply,Matrix.diagonal_apply,Matrix.map_apply]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ (by simpa using ha i j)
    split_ifs <;> simp [hs,ht]
end Erdos89.Elim
end
noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators
namespace Erdos89.Elim
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}
variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}
def deg (e : ι → ℕ) := ∑ i, e i
def mon (e : ι → ℕ) (v : ι → ℝ) := ∏ i, v i ^ e i
theorem deg_add (e a : ι → ℕ) : deg (e+a) = deg e + deg a := by simp [deg,sum_add_distrib]
theorem mon_add (e a : ι → ℕ) (v : ι → ℝ) : mon (e+a) v = mon e v * mon a v := by
  simp [mon,pow_add,prod_mul_distrib]
theorem deg_single (i : ι) (k : ℕ) : deg (Pi.single i k) = k := by simp [deg,Pi.single_apply]
theorem mon_single (i : ι) (k : ℕ) (v : ι → ℝ) : mon (Pi.single i k) v = v i ^ k := by
  rw [mon,prod_eq_single i]
  · simp
  · intro j _ he
    simp [Pi.single_eq_of_ne he]
  · simp
theorem exp_le (e : ι → ℕ) (i : ι) : e i ≤ deg e :=
  single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
def Poly (f : (ι → ℝ) → ℝ) (d : ℕ) (B : ℝ) :=
  ∃ (α : Type) (s : Finset α) (c : α → ℤ) (e : α → ι → ℕ),
    (∀ i ∈ s, deg (e i) ≤ d) ∧ (∑ i ∈ s, |(c i:ℝ)|) ≤ B ∧
    ∀ v, f v = ∑ i ∈ s, (c i:ℝ)*mon (e i) v
theorem Poly.nonneg (h : Poly f d B) : 0 ≤ B := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := h
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans hc
theorem Poly.mono (h : Poly f d B) (hd : d ≤ k) (hb : B ≤ H) : Poly f k H := by
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  exact ⟨α,s,c,e,fun i hi => (he i hi).trans hd,hc.trans hb,hf⟩
theorem Poly.const (z : ℤ) (d : ℕ) :
    Poly (fun _ : ι → ℝ => (z:ℝ)) d |(z:ℝ)| := by
  refine ⟨Unit,univ,fun _ => z,fun _ => 0,?_,?_,?_⟩ <;> simp [deg,mon]
theorem Poly.var (i : ι) : Poly (fun v => v i) 1 1 := by
  refine ⟨Unit,univ,fun _ => 1,fun _ => Pi.single i 1,?_,?_,?_⟩ <;> simp [deg_single,mon_single]
theorem Poly.add (h : Poly f d B) (h' : Poly g d H) : Poly (fun v => f v + g v) d (B+H) := by
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  obtain ⟨β,t,c',a,ha,hc',hg⟩ := h'
  refine ⟨α ⊕ β,s.disjSum t,Sum.elim c c',Sum.elim e a,?_,?_,?_⟩
  · rintro (i|j) hi
    · exact he i (by simpa using hi)
    · exact ha j (by simpa using hi)
  · simpa only [sum_disjSum,Sum.elim_inl,Sum.elim_inr] using add_le_add hc hc'
  · intro v
    simp only [sum_disjSum,Sum.elim_inl,Sum.elim_inr,hf,hg]
theorem Poly.neg (h : Poly f d B) : Poly (fun v => - f v) d B := by
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  exact ⟨α,s,fun i => -c i,e,he,by simpa using hc,by intro v; simp [hf,sum_neg_distrib]⟩
theorem Poly.sub (h : Poly f d B) (h' : Poly g d H) : Poly (fun v => f v - g v) d (B+H) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem Poly.mul (h : Poly f d B) (h' : Poly g k H) : Poly (fun v => f v * g v) (d+k) (B*H) := by
  have hb := h.nonneg
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  obtain ⟨β,t,c',a,ha,hc',hg⟩ := h'
  refine ⟨α × β,s ×ˢ t,fun i => c i.1*c' i.2,fun i => e i.1+a i.2,?_,?_,?_⟩
  · intro i hi
    rw [deg_add]
    exact Nat.add_le_add (he _ (mem_product.mp hi).1) (ha _ (mem_product.mp hi).2)
  · simp only [sum_product,Int.cast_mul,abs_mul,← sum_mul_sum]
    exact mul_le_mul hc hc' (sum_nonneg fun _ _ => abs_nonneg _) hb
  · intro v
    simp only [hf,hg,sum_product,sum_mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [Int.cast_mul,mon_add]
    ring
theorem Poly.sum {α : Type} {s : Finset α} {f : α → (ι → ℝ) → ℝ} {b : α → ℝ}
    (h : ∀ i ∈ s, Poly (f i) d (b i)) :
    Poly (fun v => ∑ i ∈ s, f i v) d (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.const (ι := ι) 0 d
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem Poly.continuous (h : Poly f d B) : Continuous f := by
  obtain ⟨_,s,c,e,_,_,hf⟩ := h
  rw [funext hf]
  unfold mon
  fun_prop
end Erdos89.Elim
end
noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators
namespace Erdos89.Elim
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}
variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}
def lower (e : ι → ℕ) (i : ι) := Function.update e i (e i - 1)
theorem deg_lower (e : ι → ℕ) (i : ι) : deg (lower e i) ≤ deg e := by
  apply sum_le_sum
  intro j _
  by_cases h : j = i
  · simp [lower,h]
  · simp [lower,h]
theorem mon_update (e : ι → ℕ) (i : ι) (v : ι → ℝ) (t : ℝ) :
    mon e (Function.update v i t) = t^(e i) * ∏ j ∈ univ.erase i, v j^e j := by
  unfold mon
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
theorem lower_rule (e : ι → ℕ) (i : ι) (v : ι → ℝ) :
    HasDerivAt (fun t => mon e (Function.update v i t))
      ((e i:ℝ) * mon (lower e i) v) (v i) := by
  simp only [mon_update]
  have ht : mon (lower e i) v = v i ^ (e i-1) * ∏ j ∈ univ.erase i, v j^e j := by
    unfold mon lower
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [ht,← mul_assoc]
  exact (hasDerivAt_pow _ _).mul_const _
def part (f : (ι → ℝ) → ℝ) (i : ι) (v : ι → ℝ) :=
  deriv (fun t : ℝ => f (Function.update v i t)) (v i)
set_option maxHeartbeats 1600000 in
theorem Poly.rule (h : Poly f d B) (i : ι) :
    Poly (part f i) d (B*d) ∧ ∀ v, HasDerivAt (fun t => f (Function.update v i t))
      (part f i v) (v i) := by
  obtain ⟨α,s,c,e,he,hc,hf⟩ := h
  let g (v : ι → ℝ) := ∑ j ∈ s, (((c j*(e j i:ℤ):ℤ):ℝ))*mon (lower (e j) i) v
  have h (v : ι → ℝ) : HasDerivAt (fun t => f (Function.update v i t)) (g v) (v i) := by
    simp only [hf,g]
    apply HasDerivAt.fun_sum
    intro j _
    rw [Int.cast_mul,Int.cast_natCast,mul_assoc]
    exact (lower_rule (e j) i v).const_mul _
  rw [show part f i = g from funext fun v => (h v).deriv]
  refine ⟨⟨α,s,fun j => c j*(e j i:ℤ),fun j => lower (e j) i,
    fun j hj => (deg_lower _ _).trans (he _ hj),?_,fun _ => rfl⟩,h⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d))
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (e j i) : (0:ℝ) ≤ _)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((exp_le _ _).trans (he _ hj))) (abs_nonneg _)
end Erdos89.Elim
end
noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators
namespace Erdos89.Elim
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}
variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}
def penalty (v : ι → ℝ) := ∑ i, (v i)^18
def perturbed (f : (ι → ℝ) → ℝ) (s : ℝ) (v : ι → ℝ) := 18*f v + s * penalty v
theorem penalty_nonneg (v : ι → ℝ) : 0 ≤ penalty v :=
  sum_nonneg fun _ _ => Even.pow_nonneg (by decide : Even 18) _
theorem penalty_rule (i : ι) (v : ι → ℝ) :
    HasDerivAt (fun t => penalty (Function.update v i t)) (18*v i^17) (v i) := by
  have he (t : ℝ) : penalty (Function.update v i t) =
      t^18 + ∑ j ∈ univ.erase i, v j^18 := by
    rw [penalty,← add_sum_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [he]
  simpa using (hasDerivAt_pow 18 (v i)).add_const (∑ j ∈ univ.erase i, v j^18)
theorem Poly.critical (hf : Poly f d B) (h : IsLocalMin (perturbed f x) v) (i : ι) :
    x * v i ^ 17 = -part f i v := by
  let g : ℝ → ι → ℝ := fun t => Function.update v i t
  have hg : Continuous g := (continuous_update (A := fun _ => ℝ) i).comp
    ((continuous_const (y := v)).prodMk continuous_id)
  have hw : g (v i) = v := Function.update_eq_self i v
  have h' : IsLocalMin (perturbed f x) (g (v i)) := by rwa [hw]
  have ht := (h'.comp_continuous hg.continuousAt).hasDerivAt_eq_zero
    ((((hf.rule i).2 v).const_mul 18).add ((penalty_rule i v).const_mul x))
  linarith
set_option maxHeartbeats 1600000 in
theorem nearby_minimum (hf : Continuous f) (hv : f v = 0)
    (hr : 0 < x) (h : ∀ w, dist w v = x → 0 < f w) :
    ∃ s : ℝ, 0 < s ∧ s < x ∧ ∃ w, dist w v < x ∧ IsLocalMin (perturbed f s) w := by
  have hu : ∃ a : ℝ, 0 < a ∧ ∀ w, dist w v = x → a ≤ f w := by
    by_cases hs : (Metric.sphere v x).Nonempty
    · obtain ⟨u,hu,hm⟩ := (isCompact_sphere v x).exists_isMinOn hs hf.continuousOn
      exact ⟨f u,h _ hu,fun _ hw => hm hw⟩
    · exact ⟨1,zero_lt_one,fun w hw => (hs ⟨w,hw⟩).elim⟩
  obtain ⟨a,ha,hu⟩ := hu
  have ht := penalty_nonneg v
  obtain ⟨s,hs,he⟩ := exists_between (show (0:ℝ) < min x (a/(penalty v+1)) by positivity)
  obtain ⟨hs',hb⟩ := lt_min_iff.mp he
  have hl := (lt_div_iff₀ (by positivity)).mp hb
  have hp : Continuous (perturbed f s) := by unfold perturbed penalty; fun_prop
  have hc : v ∈ Metric.closedBall v x := Metric.mem_closedBall_self hr.le
  obtain ⟨w,hw,hm⟩ := (isCompact_closedBall v x).exists_isMinOn ⟨v,hc⟩ hp.continuousOn
  have hi : dist w v < x := by
    apply (Metric.mem_closedBall.mp hw).lt_of_ne
    intro h
    have ht : perturbed f s w ≤ perturbed f s v := hm hc
    unfold perturbed at ht
    rw [hv] at ht
    linarith [mul_nonneg hs.le (penalty_nonneg w),hu w h]
  exact ⟨s,hs,hs',w,hi,hm.isLocalMin
    (mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hi))
      Metric.ball_subset_closedBall)⟩
end Erdos89.Elim
end
noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators
namespace Erdos89.Elim
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}
variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}
def Thin (f : (ι → ℝ) → ℝ) (v : ι → ℝ) :=
  ∃ T : Set (ι → ℝ), T.Countable ∧ ∀ᶠ w in 𝓝 v, f w = 0 → w ∈ T
set_option maxHeartbeats 1600000 in
theorem Poly.approach (hf : Poly f d B) (h : Thin f v) (hv : f v = 0)
    (hn : ∀ w, 0 ≤ f w) (j : ι) :
    ∃ᶠ u : ℝ × ℝ in 𝓝 (0,v j), u.1 ≠ 0 ∧ ∃ w, u.2 = w j ∧
      ∀ i, u.1*w i ^ 17 = -part f i w := by
  obtain ⟨T,hT,hg⟩ := h
  obtain ⟨δ,hδ,ht⟩ := Metric.mem_nhds_iff.mp hg
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨r,hr,h₁,h₂⟩ := ((hT.image (fun w => dist w v)).dense_compl ℝ).exists_between
    (show 0 < min δ ε from lt_min hδ hε)
  obtain ⟨hδ',hε'⟩ := lt_min_iff.mp h₂
  have h₃ (w) (hw : dist w v = r) : 0 < f w := by
    apply (hn w).lt_of_ne
    intro h₀
    exact hr ⟨w,ht (Metric.mem_ball.mpr (hw.trans_lt hδ')) h₀.symm,hw⟩
  obtain ⟨s,hs,hs',w,hw,hm⟩ := nearby_minimum hf.continuous hv h₁ h₃
  refine ⟨(s,w j),he ?_,hs.ne',w,rfl,hf.critical hm⟩
  rw [Metric.mem_ball,Prod.dist_eq]
  exact max_lt (by simpa [Real.dist_eq,abs_of_pos hs] using hs'.trans hε')
    ((dist_le_pi_dist w v j).trans_lt (hw.trans hε'))
end Erdos89.Elim
end
noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators
namespace Erdos89.Elim
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}
variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}
structure Index (ι : Type) [Fintype ι] (n : ℕ) where
  pow : ι → ℕ
  le : deg pow ≤ n
def Index.compact (e : Index ι n) : ι → Fin (n+1) :=
  fun i => ⟨e.pow i,Nat.lt_succ_of_le ((exp_le _ i).trans e.le)⟩
theorem Index.inj : Function.Injective (compact (ι := ι) (n := n)) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ he
  have : a = b := funext fun i => congrArg Fin.val (congrFun he i)
  subst b
  rfl
instance : Fintype (Index ι n) := Fintype.ofInjective _ Index.inj
theorem index_size : Fintype.card (Index ι n) ≤ (n+1)^Fintype.card ι := by
  simpa [Fintype.card_fun] using (Fintype.card_le_of_injective _ (Index.inj (ι := ι) (n := n)))
def powers (n : ℕ) (v : ι → ℝ) (e : Index ι n) := mon e.pow v
theorem powers_ne (n : ℕ) (v : ι → ℝ) : powers n v ≠ 0 := by
  intro h
  have he := congrFun h (⟨0,by simp [deg]⟩ : Index ι n)
  simp [powers,mon] at he
theorem Poly.monom (e : ι → ℕ) : Poly (mon e) (deg e) 1 := by
  refine ⟨Unit,univ,fun _ => 1,fun _ => e,?_,?_,?_⟩ <;> simp
theorem Poly.coefficients (hf : Poly f d B) (hd : d ≤ n) :
    ∃ c : Index ι n → ℤ, (∀ i, |(c i:ℝ)| ≤ B) ∧
      ∀ v, f v = ∑ i, (c i:ℝ) * powers n v i := by
  obtain ⟨α,s,c,e,he,hc,hh⟩ := hf
  let g : α → Index ι n := fun j => if hj : j ∈ s then ⟨e j,(he j hj).trans hd⟩
    else ⟨0,by simp [deg]⟩
  refine ⟨fun i => ∑ j ∈ s with g j = i, c j,?_,?_⟩
  · intro i
    simp only [Int.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => abs_nonneg _)).trans hc)
  · intro v
    rw [hh,← sum_fiberwise s g]
    apply sum_congr rfl
    intro i _
    simp only [Int.cast_sum,sum_mul]
    apply sum_congr rfl
    intro j hj
    obtain ⟨hj',rfl⟩ := mem_filter.mp hj
    simp [powers,g,hj']
theorem split_index (a : Index ι (17*Fintype.card ι+1)) :
    (∃ b : ι → ℕ, ∃ i : ι, a.pow = b + Pi.single i 17) ∨
    deg a.pow + 1 ≤ 17*Fintype.card ι+1 := by
  by_cases h : ∃ i, 17 ≤ a.pow i
  · obtain ⟨i,hi⟩ := h
    left
    refine ⟨a.pow - Pi.single i 17,i,?_⟩
    ext j
    rw [Pi.add_apply,Pi.sub_apply,Pi.single_apply]
    split <;> simp_all
  · push Not at h
    right
    refine Nat.add_le_add_right ?_ _
    have hle : ∑ j, a.pow j ≤ ∑ _ : ι, 17 := sum_le_sum fun _ _ => (h _).le
    simpa [deg,mul_comm] using hle
end Erdos89.Elim
end
noncomputable section
open Finset Filter Polynomial Real
open scoped Classical Topology BigOperators
namespace Erdos89.Elim
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {x y z : ℝ} {i j : ι} {d k m n : ℕ} {B H L : ℝ}
variable {f g : (ι → ℝ) → ℝ} {e a : ι → ℕ} {v w : ι → ℝ}
abbrev Rows (ι : Type) [Fintype ι] := Index ι (17*Fintype.card ι+1)
set_option maxHeartbeats 1600000 in
theorem Poly.row (h : Poly f 16 B) (j : ι) (a : Rows ι) :
    ∃ (mark : Prop) (c : Rows ι → ℤ), (∀ b, |(c b:ℝ)| ≤ 1+B*16) ∧
      ∀ (x : ℝ) (v : ι → ℝ), (∀ i, x*v i^17 = -part f i v) →
      (if mark then x else v j)*powers _ v a = ∑ b, (c b:ℝ) * powers _ v b := by
  have hb := h.nonneg
  rcases split_index a with ⟨b,i,he⟩|he
  · have hd : deg b + 16 ≤ 17*Fintype.card ι+1 := by
      have hu := a.le
      rw [he,deg_add,deg_single] at hu
      omega
    obtain ⟨c,h₁,h₂⟩ := ((Poly.monom b).mul (h.rule i).1.neg).coefficients hd
    refine ⟨True,c,fun a => (h₁ a).trans (by push_cast; linarith),?_⟩
    intro x v hv
    rw [← h₂,powers,he,mon_add,mon_single]
    simp only [if_true,← hv i]
    ring
  · obtain ⟨c,h₁,h₂⟩ := ((Poly.monom a.pow).mul (Poly.var j)).coefficients he
    refine ⟨False,c,fun b => (h₁ b).trans (by linarith),?_⟩
    intro x v _
    rw [← h₂,powers,if_neg not_false,mul_comm]
def cost (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℝ) := matrixCost (Fintype.card (Rows ι)) (1+B*16)
theorem Poly.eliminate (h : Poly f 16 B) (hv : f v = 0) (hp : ∀ w, 0 ≤ f w) (ht : Thin f v)
    (j : ι) : Root (v j) (cost ι B) := by
  choose mark A hA ha using h.row j
  let M : Matrix (Rows ι) (Rows ι) ℤ := Matrix.of A
  refine two_root (A := M) (mark := mark) (x := v j) hA (by linarith [h.nonneg]) ?_
  apply (h.approach ht hv hp j).mono
  rintro ⟨s,t⟩ ⟨hs,w,he,hw⟩
  change t = w j at he
  subst t
  exact ⟨hs,_,powers_ne _ w,fun i => ha i s w hw⟩
theorem matrix_cost_le (h : k ≤ n) (hb : 0 ≤ B) (hn : 0 < n) :
    matrixCost k B ≤ matrixCost n B := by
  have hl : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold matrixCost
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hl (by linarith)) h)
theorem cost_le (ι : Type) [Fintype ι] [DecidableEq ι] (hb : 0 ≤ B) :
    cost ι B ≤ matrixCost ((17*Fintype.card ι+2)^Fintype.card ι) (1+B*16) :=
  matrix_cost_le index_size (by positivity) (by positivity)
end Erdos89.Elim
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}
-- ScaleTuple
def split (v : ι → ℂ) : ι × Bool → ℝ := fun i =>
  if i.2 then (v i.1).im else (v i.1).re
def collect (x : ι × Bool → ℝ) : ι → ℂ := fun i => ⟨x (i,false),x (i,true)⟩
@[simp] theorem split_collect (x : ι × Bool → ℝ) : split (collect x) = x := by
  funext i
  rcases i with ⟨i,_|_⟩ <;> rfl
theorem continuous_collect : Continuous (collect (ι := ι)) := by
  refine continuous_pi fun i => ?_
  have he (x : ι × Bool → ℝ) : collect x i =
      (x (i,false):ℂ) + (x (i,true):ℂ) * Complex.I := (Complex.re_add_im (collect x i)).symm
  simp_rw [he]
  fun_prop
def CPoly (f : (ι → ℂ) → ℂ) (d : ℕ) (X : ℝ) :=
  Poly (fun x => (f (collect x)).re) d X ∧ Poly (fun x => (f (collect x)).im) d X
theorem CPoly.lin {a : ι → ℤ} (ha : Sized a X) :
    CPoly (fun v => form v a) 1 (Fintype.card ι*X) := by
  have h (b : Bool) : Poly
      (fun x : ι × Bool → ℝ => ∑ i, (a i:ℝ)*x (i,b)) 1 (Fintype.card ι*X) := by
    have h₀ (i : ι) : Poly (fun x : ι × Bool → ℝ => (a i:ℝ)*x (i,b)) 1 X := by
      have hh := (Elim.Poly.const (ι := ι × Bool) (a i) 0).mul (Poly.var (i,b))
      simpa using hh.mono (le_refl _) ((mul_one _).le.trans (ha i))
    simpa using (Poly.sum (s := univ) (b := fun _ : ι => X)
      (f := fun i x => (a i:ℝ)*x (i,b)) (fun i _ => h₀ i))
  constructor
  · simpa [form,Complex.re_sum,collect] using h false
  · simpa [form,Complex.im_sum,collect] using h true
theorem CPoly.sub (hf : CPoly f d X) (hg : CPoly g d Y) :
    CPoly (fun v => f v - g v) d (X+Y) := by
  constructor
  · simpa only [Complex.sub_re] using hf.1.sub hg.1
  · simpa only [Complex.sub_im] using hf.2.sub hg.2
theorem CPoly.mul (hf : CPoly f d X) (hg : CPoly g k Y) :
    CPoly (fun v => f v * g v) (d+k) (2*(X*Y)) := by
  rw [two_mul]
  constructor
  · simpa only [Complex.mul_re] using (hf.1.mul hg.1).sub (hf.2.mul hg.2)
  · simpa only [Complex.mul_im] using (hf.1.mul hg.2).add (hf.2.mul hg.1)
theorem CPoly.norm (hf : CPoly f d X) :
    Poly (fun x => ‖f (collect x)‖^2) (d+d) (2*X^2) := by
  rw [two_mul,sq X]
  simpa only [Complex.sq_norm,Complex.normSq_apply] using (hf.1.mul hf.1).add (hf.2.mul hf.2)
theorem CPoly.pin (i : ι) (n : ℕ) :
    CPoly (fun v => v i - n) 1 (1+n) := by
  apply CPoly.sub
  · exact ⟨Poly.var (i,false),Poly.var (i,true)⟩
  · constructor
    · simpa using Elim.Poly.const (ι := ι × Bool) (n:ℤ) 1
    · simpa using (Elim.Poly.const (ι := ι × Bool) 0 1).mono le_rfl (show |((0:ℤ):ℝ)| ≤ n by simp)
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
def bot (m : Model Q ι X) (s : Segment) (v : ι → ℂ) :=
  form v (m.den s.1) * form v (m.den s.2)
def top (m : Model Q ι X) (s : Segment) (v : ι → ℂ) :=
  form v (m.num s.1) * form v (m.den s.2) - form v (m.num s.2) * form v (m.den s.1)
def cross (m : Model Q ι X) (s t : Segment) (v : ι → ℂ) := m.top s v * m.bot t v
def residual (m : Model Q ι X) (c : Comparison) (v : ι → ℂ) : ℝ :=
  (‖m.cross c.1 c.2 v‖^2 - ‖m.cross c.2 c.1 v‖^2)^2
theorem Valid.bot (h : m₀.Valid y₀ v) (hs : s ∈ Q.offDiag) : m₀.bot s v ≠ 0 := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  exact mul_ne_zero (h _ h₁).1 (h _ h₂).1
theorem Valid.top (h : m₀.Valid y₀ v) (hs : s ∈ Q.offDiag) :
    m₀.top s v = (y₀ s.1 - y₀ s.2) * m₀.bot s v := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  rw [Model.top,Model.bot,(h _ h₁).2,(h _ h₂).2]
  ring
theorem Valid.residual (h : m₀.Valid y₀ v) (hc : c ∈ Motion.all Q) :
    m₀.residual c v = 0 ↔ dist (y₀ c.1.1) (y₀ c.1.2) = dist (y₀ c.2.1) (y₀ c.2.2) := by
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp hc
  rw [Model.residual,sq_eq_zero_iff,sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),cross,cross,h.top hs,h.top ht,
    mul_assoc,mul_assoc,mul_comm (m₀.bot c.2 v),norm_mul,norm_mul (y₀ c.2.1 - y₀ c.2.2),
    mul_left_inj' (norm_ne_zero_iff.mpr (mul_ne_zero (h.bot hs) (h.bot ht))),
    dist_eq_norm,dist_eq_norm]
def fee (K : ℝ) : ℝ := 2*((2*K^2+2*K^2)*(2*K^2))
def equationCost (K : ℝ) := (2*fee K^2+2*fee K^2)^2
theorem bot_poly (m : Model Q ι X) (hs : s ∈ Q.offDiag) :
    CPoly (m.bot s) 2 (2 * (Fintype.card ι*X)^2) := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  rw [sq]
  exact (CPoly.lin (m.den_le _ h₁)).mul (CPoly.lin (m.den_le _ h₂))
theorem cross_poly (m : Model Q ι X) {t : Segment} (hs : s ∈ Q.offDiag) (ht : t ∈ Q.offDiag) :
    CPoly (m.cross s t) 4 (fee (Fintype.card ι*X)) := by
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  have hu := (CPoly.lin (m.num_le _ h₁)).mul (CPoly.lin (m.den_le _ h₂))
  have hv := (CPoly.lin (m.num_le _ h₂)).mul (CPoly.lin (m.den_le _ h₁))
  unfold cross top
  simpa only [fee,sq] using (hu.sub hv).mul (m.bot_poly ht)
theorem residual_poly (m : Model Q ι X) (hc : c ∈ Motion.all Q) :
    Poly (fun x => m.residual c (collect x)) 16 (equationCost (Fintype.card ι*X)) := by
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp hc
  have h := (m.cross_poly hs ht).norm.sub (m.cross_poly ht hs).norm
  simpa only [residual,equationCost,sq] using h.mul h
end Model
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
def energy (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) (w : ι → ℂ) : ℝ :=
  ‖form w (m.num p)‖^2 +
  ‖form w (m.num t) - form w (m.den t)‖^2 +
  (∑ i ∈ I, ‖w i - v i‖^2) +
  ∑ c ∈ Motion.all Q, m.residual c w
theorem energy_nonneg (m : Model Q ι X) (I : Finset ι) (v : ι → ℂ) (p t : ℂ) (w : ι → ℂ) :
    0 ≤ m.energy I v p t w := by
  unfold energy residual
  positivity
set_option maxHeartbeats 1600000 in
theorem Anchored.energy_iff (h : m₀.Anchored I v p t) (hw : m₀.Valid (m₀.output w) w) :
    m₀.energy I v p t w = 0 ↔ m₀.Constraints I v p t w := by
  have hz (c : Comparison) (_ : c ∈ Motion.all Q) : 0 ≤ m₀.residual c w := sq_nonneg _
  rw [energy,add_eq_zero_iff_of_nonneg (by positivity) (sum_nonneg hz),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),sum_eq_zero_iff_of_nonneg hz,
    (hw _ h.first).2,(hw _ h.second).2]
  simp only [sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,mul_eq_zero,(hw _ h.first).1,or_false,
    mul_eq_right₀ (hw _ h.second).1]
  simp only [Constraints,Preserves]
  have ht : (∀ c ∈ Motion.all Q, m₀.residual c w = 0) ↔ Preserves Q (m₀.output w) :=
    forall_congr' (fun _ => forall_congr' fun hc => hw.residual hc)
  rw [ht]
  unfold Preserves
  tauto
theorem Anchored.energy_zero (h : m₀.Anchored I v p t) :
    m₀.energy I v p t (collect (split v)) = 0 :=
  (h.energy_iff h.good).mpr ⟨fun _ _ => rfl,h.zero,h.one,h.equal⟩
theorem Anchored.thin (h : m₀.Anchored I v p t) :
    Thin (fun x => m₀.energy I v p t (collect x)) (split v) := by
  refine ⟨_, (Set.countable_pi (fun _ : ι => Algebraic.countable ℚ ℂ)).image split, ?_⟩
  have hc : Tendsto collect (𝓝 (split v)) (𝓝 v) := continuous_collect.continuousAt
  filter_upwards [hc.eventually h.nearby] with x hx hz
  exact ⟨collect x,hx.2 ((h.energy_iff hx.1).mp hz),split_collect x⟩
end Model
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Elim
open scoped Topology
variable {f g : (ι → ℂ) → ℂ} {d : ℕ} {u v w : ι → ℂ}
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
def energyCost (r n X : ℝ) :=
  2*(r*X)^2 + 2*(r*X+r*X)^2 + r*(2*(1+n)^2) + n^4 * equationCost (r*X)
theorem energyCost_nonneg (r n X : ℝ) (hr : 0 ≤ r) : 0 ≤ energyCost r n X := by
  unfold energyCost equationCost
  positivity
theorem all_card (Q : Finset ℂ) : (Motion.all Q).card ≤ Q.card^4 := by
  refine (card_filter_le _ _).trans ?_
  rw [card_product,offDiag_card,show Q.card^4 = Q.card^2 * Q.card^2 by ring,sq]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
set_option maxHeartbeats 1600000 in
theorem Anchored.energy_poly (h : m₀.Anchored I v p t) :
    Poly (fun x => m₀.energy I v p t (collect x)) 16 (energyCost (Fintype.card ι) Q.card X) := by
  have h₁ := (CPoly.lin (m₀.num_le p h.first)).norm
  have h₂ := ((CPoly.lin (m₀.num_le t h.second)).sub (CPoly.lin (m₀.den_le t h.second))).norm
  have h₃ : Poly (fun x => ∑ i ∈ I, ‖collect x i - v i‖^2)
      16 (Fintype.card ι*(2*(1+(Q.card:ℝ))^2)) := by
    refine (Poly.sum (s := I) (f := fun i x => ‖collect x i - v i‖^2)
      (b := fun _ => 2*(1+(Q.card:ℝ))^2) (d := 16) ?_).mono le_rfl ?_
    · intro i hi
      obtain ⟨n, hn, he⟩ := h.pins i hi
      rw [he]
      exact (CPoly.pin i n).norm.mono (by decide) (by gcongr)
    · rw [sum_const,nsmul_eq_mul]
      gcongr
      exact card_le_univ _
  have h₄ : Poly (fun x => ∑ c ∈ Motion.all Q, m₀.residual c (collect x))
      16 ((Q.card:ℝ)^4 * equationCost (Fintype.card ι*X)) := by
    refine (Poly.sum (s := Motion.all Q) (f := fun c x => m₀.residual c (collect x))
      (b := fun _ => equationCost (Fintype.card ι*X))
      (fun c hc => m₀.residual_poly hc)).mono le_rfl ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast all_card Q) (sq_nonneg _)
  exact (((h₁.add h₂).mono (by decide) le_rfl).add h₃).add h₄
def rootBound (r n : ℕ) (X : ℝ) : ℝ :=
  matrixCost ((17 * (r*2) + 2) ^ (r*2)) (1 + energyCost r n X * 16)
theorem Anchored.roots (h : m₀.Anchored I v p t) (j : ι × Bool) :
    Root (split v j) (rootBound (Fintype.card ι) Q.card X) := by
  obtain ⟨a,ha,hz,hs⟩ := h.energy_poly.eliminate h.energy_zero
    (fun _ => m₀.energy_nonneg ..) h.thin j
  refine ⟨a,ha,hz,fun k => (hs k).trans ?_⟩
  simpa only [Fintype.card_prod,Fintype.card_bool,rootBound] using
    (cost_le (ι × Bool) (energyCost_nonneg (Fintype.card ι) Q.card X (by positivity)))
end Model
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Elim Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}
theorem root_eval {K : Type} [Field K] (σ : K →+* ℂ) {z : K} (hz : σ z = a)
    (hp : P₀.eval₂ (Int.castRingHom ℝ) a = 0) :
    P₀.eval₂ (Int.castRingHom K) z = 0 := by
  apply σ.injective
  rw [hom_eval₂,hz,map_zero]
  have hh := congrArg Complex.ofRealHom hp
  rw [hom_eval₂,map_zero] at hh
  convert hh using 2
  exact Subsingleton.elim _ _
  rfl
theorem Root_clear (h : Root a H) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H ∧ IsIntegral ℤ ((m:ℂ) * a) := by
  obtain ⟨p,hp,hz,hh⟩ := h
  refine ⟨p.leadingCoeff.natAbs,Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp),?_,?_⟩
  · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact hh _
  have hu : aeval (a:ℂ) p = 0 := root_eval (RingHom.id ℂ) rfl hz
  have hi := isIntegral_leadingCoeff_smul _ _ hu
  rw [zsmul_eq_mul] at hi
  rcases Int.natAbs_eq p.leadingCoeff with h | h
  · rwa [h,Int.cast_natCast] at hi
  · rwa [h,Int.cast_neg,Int.cast_natCast,neg_mul,IsIntegral.neg_iff] at hi
set_option maxHeartbeats 1600000 in
theorem Root_conjugate (h : Root a H) {K : Type} [Field K] (σ τ : K →+* ℂ) {z : K}
    (hz : σ z = a) : ‖τ z‖ ≤ H+1 := by
  obtain ⟨p,hp,h₀,hh⟩ := h
  let q := p.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hr : q.IsRoot (τ z) := by
    unfold q
    rw [IsRoot,eval_map]
    have hu := congrArg τ (root_eval σ hz h₀)
    rw [hom_eval₂,map_zero] at hu
    convert hu using 2
    exact Subsingleton.elim _ _
  have hx := hr.norm_lt_cauchyBound hq
  have h₁ : (1:ℝ) ≤ ‖q.leadingCoeff‖ := by
    unfold q
    rw [leadingCoeff_map_of_injective hinj,
      Int.coe_castRingHom,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have h₂ : (↑((range q.natDegree).sup fun i => ‖q.coeff i‖₊):ℝ) ≤ H := by
    have hh₀ := (abs_nonneg _).trans (hh 0)
    rw [← Real.coe_toNNReal H hh₀,NNReal.coe_le_coe]
    apply Finset.sup_le
    intro i _
    unfold q
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ hh₀,coe_nnnorm,coeff_map,Int.coe_castRingHom,
      Complex.norm_intCast]
    exact hh _
  refine (NNReal.coe_le_coe.mpr hx.le).trans ?_
  rw [cauchyBound,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,coe_nnnorm]
  exact add_le_add_left ((div_le_self (by positivity) h₁).trans h₂) _
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Elim Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}
def Capped (F : StableField) (x : ℂ) (H : ℝ) :=
  ∃ z : F.K, (z:ℂ) = x ∧ ∀ σ : F.K →+* ℂ, ‖σ z‖ ≤ H
theorem Capped.bound (h : Capped F x H) (hx : x ∈ F.K) (σ : F.K →+* ℂ) :
    ‖σ ⟨x,hx⟩‖ ≤ H := by
  obtain ⟨z, rfl, h⟩ := h
  exact h σ
theorem Capped.mem (h : Capped F x H) : x ∈ F.K := by
  obtain ⟨z,rfl,_⟩ := h
  exact z.property
theorem integral_I : IsIntegral ℤ Complex.I :=
  IsIntegral.of_pow (n := 2) (by decide) (by rw [Complex.I_sq]; exact isIntegral_one.neg)
set_option maxHeartbeats 1600000 in
theorem cap_complex (hx : x ∈ F.K) (hr : Root x.re H) (hi : Root x.im H) :
    Capped F x (2*(H+1)) := by
  let L := algebraicClosure F.K ℂ
  have hm : x ∈ L := L.algebraMap_mem ⟨x,hx⟩
  have hm' : conj x ∈ L := L.algebraMap_mem ⟨_,F.stable x hx⟩
  have hi' : Complex.I ∈ L := mem_algebraicClosure_iff.mpr
    (IsIntegral.isAlgebraic (integral_I.tower_top (A := F.K)))
  have ht : (2:ℂ) ∈ L := by simpa using L.natCast_mem 2
  have hr' : (x.re:ℂ) ∈ L := by
    rw [Complex.re_eq_add_conj]
    exact L.div_mem (L.add_mem hm hm') ht
  have hs' : (x.im:ℂ) ∈ L := by
    rw [Complex.im_eq_sub_conj]
    exact L.div_mem (L.sub_mem hm hm') (L.mul_mem ht hi')
  let r : L := ⟨_,hr'⟩
  let s : L := ⟨_,hs'⟩
  let i : L := ⟨_,hi'⟩
  refine ⟨⟨x,hx⟩,rfl,fun σ => ?_⟩
  obtain ⟨τ,hτ⟩ := extend_to_complex (L := L) σ
  have hi₂ : i^2 = -1 := by
    apply L.val.injective
    rw [map_pow,map_neg,map_one]
    exact Complex.I_sq
  have hi₁ : ‖τ i‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← norm_pow,← map_pow,hi₂,map_neg,map_one,norm_neg,norm_one,one_pow]
  have he : algebraMap F.K L ⟨x,hx⟩ = r + s*i := by
    apply L.val.injective
    rw [map_add,map_mul]
    exact (Complex.re_add_im x).symm
  rw [← hτ,he,map_add,map_mul,two_mul]
  refine (norm_add_le _ _).trans (add_le_add (Root_conjugate hr L.val.toRingHom τ rfl) ?_)
  rw [norm_mul,hi₁,mul_one]
  exact Root_conjugate hi L.val.toRingHom τ rfl
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Elim Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}
theorem integral_mul_of_dvd {m n : ℕ} (hd : m ∣ n) (hx : IsIntegral ℤ ((m:ℂ)*x)) :
    IsIntegral ℤ ((n:ℂ)*x) := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.cast_mul,mul_comm _ (k:ℂ),mul_assoc]
  exact (isIntegral_natCast k).mul hx
theorem Capped.scale (h : Capped F x H) (n : ℕ) :
    Capped F ((n:ℂ)*x) (n*H) := by
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨(n:F.K)*z,by simp,fun σ => ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hz σ) (by positivity)
theorem Capped.mono (h : Capped F x H) (he : H ≤ J) : Capped F x J := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨_,rfl,fun σ => (hz σ).trans he⟩
theorem tuple_clear (hv : ∀ j, Root (split β j) H) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ H^(Fintype.card ι * 2) ∧
      ∀ i, IsIntegral ℤ ((m:ℂ)*β i) := by
  choose d hd h₁ h₂ using fun j => Root_clear (hv j)
  let m := ∏ i, d i
  refine ⟨m,prod_pos fun i _ => hd i,?_,fun i => ?_⟩
  · calc
      _ = ∏ i, (d i:ℝ) := by simp [m]
      _ ≤ ∏ _ : ι × Bool, H := prod_le_prod (fun _ _ => by positivity) fun i _ => h₁ i
      _ = _ := by simp
  · have hs (j) : IsIntegral ℤ ((m:ℂ) * (split β j:ℂ)) :=
      integral_mul_of_dvd (dvd_prod_of_mem d (mem_univ _)) (h₂ j)
    have he := (hs (i,false)).add ((hs (i,true)).mul integral_I)
    rw [mul_assoc,← mul_add] at he
    exact (show (split β (i,false):ℂ) + (split β (i,true):ℂ)*Complex.I = β i from
      Complex.re_add_im _ ) ▸ he
theorem scale_tuple (hv : ∀ j, Root (split β j) H) (hh : 0 ≤ H) (hf : ∀ i, β i ∈ F.K) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, IsIntegral ℤ ((m:ℂ)*β i) ∧
      Capped F ((m:ℂ)*β i) (H^(Fintype.card ι*2) * (2*(H+1))) := by
  obtain ⟨m, hm, hm',ht⟩ := tuple_clear hv
  refine ⟨m,hm,fun i => ⟨ht i,?_⟩⟩
  have h := cap_complex (hf i) (hv (i,false)) (hv (i,true))
  exact (h.scale m).mono (mul_le_mul_of_nonneg_right hm' (by positivity))
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
-- IntegralImage
theorem Capped.nonneg (h : Capped F x H) : 0 ≤ H :=
  (norm_nonneg _).trans (h.bound h.mem F.K.subtype)
theorem Capped.add (h : Capped F x H) (k : Capped F y J) : Capped F (x+y) (H+J) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a+b,rfl,fun σ => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (ha σ) (hb σ))
theorem Capped.mul (h : Capped F x H) (k : Capped F y J) : Capped F (x*y) (H*J) := by
  have hp := h.nonneg
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a*b,rfl,fun σ => ?_⟩
  rw [map_mul,norm_mul]
  exact mul_le_mul (ha σ) (hb σ) (norm_nonneg _) hp
theorem Capped.int (z : ℤ) : Capped F (z:ℂ) |(z:ℝ)| :=
  ⟨(z:F.K),by simp,fun σ => by simp⟩
theorem Capped.sum {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Capped F (a i) H) : Capped F (∑ i ∈ s, a i) (s.card*H) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,fun σ => by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ H]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem Capped.prod {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Capped F (a i) H) : Capped F (∏ i ∈ s, a i) (H^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun σ => by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
def Whole (F : StableField) (x : ℂ) (H : ℝ) : Prop :=
  IsIntegral ℤ x ∧ Capped F x H
theorem Whole.sum {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Whole F (a i) H) : Whole F (∑ i ∈ s, a i) (s.card*H) :=
  ⟨IsIntegral.sum a fun i hi => (h i hi).1,Capped.sum fun i hi => (h i hi).2⟩
theorem Whole.prod {α : Type} {s : Finset α} {a : α → ℂ}
    (h : ∀ i ∈ s, Whole F (a i) H) : Whole F (∏ i ∈ s, a i) (H^s.card) :=
  ⟨IsIntegral.prod a fun i hi => (h i hi).1,Capped.prod fun i hi => (h i hi).2⟩
theorem Whole.mul (h : Whole F x H) (k : Whole F y J) : Whole F (x*y) (H*J) :=
  ⟨h.1.mul k.1,h.2.mul k.2⟩
theorem Whole.mono (h : Whole F x H) (he : H ≤ J) : Whole F x J :=
  ⟨h.1,h.2.mono he⟩
theorem Whole.linear (hv : ∀ i, Whole F (β i) H) {a : ι → ℤ} (ha : Sized a X) :
    Whole F (form β a) (Fintype.card ι*(X*H)) := by
  rw [← card_univ]
  apply Whole.sum
  intro i _
  exact Whole.mul ⟨isIntegral_intCast _, (Capped.int _).mono (ha i)⟩ (hv i)
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open scoped Topology
namespace Model
variable {m₀ : Model Q ι X} {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
theorem scaled_form (a : ι → ℤ) (m : ℕ) :
    form (fun i => (m:ℂ)*v i) a = (m:ℂ)*form v a := by
  simp only [form,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm ..
theorem Valid.scale (h : m₀.Valid y₀ v) (hm : 0 < m) :
    m₀.Valid y₀ (fun i => (m:ℂ)*v i) := by
  intro x hx
  rw [scaled_form,scaled_form,(h x hx).2,mul_left_comm _ (y₀ x)]
  exact ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (h x hx).1,rfl⟩
set_option maxHeartbeats 1600000 in
theorem Valid.clear (h : m₀.Valid y₀ v) (hv : ∀ i, Whole F (v i) H)
    (hh : Fintype.card ι*(X*H) ≤ J) (hj : 1 ≤ J) (hk : (Q.image m₀.den).card ≤ k) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ p ∈ Q, Whole F (z * y₀ p) (J^k) := by
  let D := Q.image m₀.den
  let z := ∏ a ∈ D, form v a
  have hz : z ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (h x hx).1
  refine ⟨z,hz,fun x hx => ?_⟩
  have hd : m₀.den x ∈ D := mem_image_of_mem _ hx
  have hp : Whole F (∏ a ∈ D.erase (m₀.den x), form v a) (J^(D.erase (m₀.den x)).card) := by
    apply Whole.prod
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_of_mem_erase ha)
    exact (Whole.linear hv (m₀.den_le _ hp)).mono hh
  have hu := hp.mul ((Whole.linear hv (m₀.num_le _ hx)).mono hh)
  have he : (D.erase (m₀.den x)).card + 1 ≤ k := by
    rw [card_erase_of_mem hd,Nat.sub_add_cancel (card_pos.mpr ⟨_,hd⟩)]
    exact hk
  rw [(h x hx).2,mul_comm (y₀ x),← mul_assoc,prod_erase_mul _ _ hd,← pow_succ] at hu
  exact hu.mono (pow_le_pow_right₀ hj he)
def tupleCost (r n : ℕ) (X : ℝ) : ℝ :=
  rootBound r n X ^ (r*2) * (2*(rootBound r n X+1))
def perForm (r n : ℕ) (X : ℝ) := 1 + r*(X*tupleCost r n X)
theorem rootBound_nonneg (r n : ℕ) (X : ℝ) : 0 ≤ rootBound r n X := by
  have := energyCost_nonneg (r:ℝ) n X (by positivity)
  unfold rootBound Elim.matrixCost
  positivity
theorem tupleCost_nonneg (r n : ℕ) (X : ℝ) : 0 ≤ tupleCost r n X := by
  have := rootBound_nonneg r n X
  unfold tupleCost
  positivity
theorem perForm_one (r n : ℕ) (hX : 0 ≤ X) : 1 ≤ perForm r n X := by
  have := tupleCost_nonneg r n X
  exact le_add_of_nonneg_right (by positivity)
theorem Anchored.clear (h : m₀.Anchored I v p t) (h₀ : m₀.Valid y₀ v) (hX : 0 ≤ X)
    (hf : ∀ x ∈ Q, y₀ x ∈ F.K) (hk : (Q.image m₀.den).card ≤ k) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ x ∈ Q, Whole F (z * y₀ x) ((perForm (Fintype.card ι) Q.card X)^k) := by
  have hm : ∀ i, v i ∈ F.K := h.rigid.mem h.good h.pins fun x hx => (h₀.out hx).symm ▸ hf x hx
  obtain ⟨m,hm,hs⟩ := scale_tuple h.roots (rootBound_nonneg ..) hm
  exact (h₀.scale hm).clear hs (le_add_of_nonneg_left zero_le_one) (perForm_one _ _ hX) hk
end Model
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
def Minimal (P : Finset ℂ) (F : StableField) : Prop :=
  ∀ E : Subfield ℂ, Over P E → F.K ≤ E
theorem minimal_field (h : Over P (coord P H)) (ha : FieldModel P R) :
    ∃ F : StableField, (F.degree:ℝ) ≤ R ∧ Minimal P F ∧ Over P F.K := by
  obtain ⟨G,hg,⟨g⟩⟩ := ha
  have hg' : Over P G.K := ⟨g.u,g.v,g.hu,g.image⟩
  let f : coord P H →ₗ[ℚ] G.K := (Subfield.inclusion (coord_le hg')).toRatAlgHom.toLinearMap
  have hf : Function.Injective f := (Subfield.inclusion (coord_le (H := H) hg')).injective
  letI : FiniteDimensional ℚ (coord P H) := FiniteDimensional.of_injective f hf
  letI : NumberField (coord P H) := {}
  refine ⟨⟨coord P H,stable_coord⟩,?_,fun E he => coord_le he,h⟩
  exact (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hf)).trans hg
def Ready (n : ℕ) : Prop :=
  2 ≤ n ∧ Model.Enough n ∧ ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    ∃ F : StableField, (F.degree:ℝ) ≤ 100 * W n ^ 2 ∧ Minimal P F ∧ Over P F.K
theorem ready (degree_bound : Degree) (sparse : ∃ C : ℝ, 1 ≤ C ∧ Motion.SparseCount C) : ∀ᶠ n in atTop, Ready n := by
  obtain ⟨C,hc,hC⟩ := sparse
  filter_upwards [eventually_ge_atTop 2,(show ∀ᶠ m in atTop, Model.Enough m from degree_bound),Scale.eventually_large C (by linarith)]
    with n hn ha hs
  refine ⟨hn,ha,?_⟩
  rintro P rfl hp
  have hr : Scale.Regime P (W P.card / 100) C := ⟨hs,hp,hC⟩
  exact minimal_field hr.over (ha P rfl hp)
def normalize (p t x : ℂ) := (t-p)⁻¹ * x + (-(t-p)⁻¹*p)
theorem normalize_eq (p t x : ℂ) : normalize p t x = (x-p)/(t-p) := by
  rw [normalize,div_eq_inv_mul,mul_sub,neg_mul,← sub_eq_add_neg]
theorem normalize_mem {E : Subfield ℂ} (ho : Over P E) (hp : p ∈ P) (ht : t ∈ P) (hx : x ∈ P) :
    normalize p t x ∈ E := by
  obtain ⟨u,v,hu,h⟩ := ho
  have hy := E.div_mem (E.sub_mem (h _ hx) (h _ hp)) (E.sub_mem (h _ ht) (h _ hp))
  rwa [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ hu,← normalize_eq] at hy
theorem affine_dist (u v x y : ℂ) : dist (u*x+v) (u*y+v) = ‖u‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
theorem affine_preserves (u v : ℂ) : Model.Preserves P (fun x => u*x + v) := by
  intro c hc
  rw [affine_dist,affine_dist,show dist c.1.1 c.1.2 = dist c.2.1 c.2.2 from
    (mem_comparisons.mp hc).2.2]
theorem affine_inj (h : x ≠ 0) (v : ℂ) : Function.Injective (fun p => x*p+v) := by
  exact fun _ _ he => mul_left_cancel₀ h (add_right_cancel he)
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
def Low (P : Finset ℂ) (B : ℝ) :=
  ∃ (F : StableField) (u v : ℂ), u ≠ 0 ∧ (F.degree:ℝ) ≤ 100 * W P.card^2 ∧ Minimal P F ∧
    ∀ x ∈ P, Whole F (u*x+v) B
theorem Low.mono (h : Low P X) (he : X ≤ Y) : Low P Y := by
  obtain ⟨F,u,v,hu,hf,hm,h⟩ := h
  exact ⟨F,u,v,hu,hf,hm,fun x hx => (h x hx).mono he⟩
def chartHeight (r n m k : ℕ) := (Model.perForm r n (6 * (4 * (m:ℝ)^8)^3))^k
set_option maxHeartbeats 1600000 in
theorem Chart.low (a : Chart P ι) (h : Q ⊆ P) (hx : x ∈ P)
    (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p-a.label x)) (hq : ratio Q ≤ 1)
    (hd : Ready Q.card) :
    Low Q (chartHeight (Fintype.card (Params ι)) Q.card P.card a.A.card) := by
  obtain ⟨hn,hen,hf⟩ := hd
  obtain ⟨F,hf,hm,ho⟩ := hf Q rfl hq
  obtain ⟨p,hp,t,ht,hpt⟩ := one_lt_card.mp hn
  have hu : (t-p)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hpt.symm)
  have hz : normalize p t p = 0 := by rw [normalize_eq,sub_self,zero_div]
  have hi : normalize p t t = 1 := by rw [normalize_eq,div_self (sub_ne_zero.mpr hpt.symm)]
  obtain ⟨m,hk,hv⟩ := a.linear_model h hx (card_pos.mpr ⟨_,hx⟩) ha hh hr
    (t-p)⁻¹ (-(t-p)⁻¹*p)
  obtain ⟨v,I,hv,hw⟩ := Model.anchored hq hen (affine_inj hu _).injOn
    (affine_preserves _ _) hp ht hz hi hv
  obtain ⟨z,hz,hclear⟩ := hv.clear hw (by unfold Chart.size; positivity)
    (fun _ hy => normalize_mem ho hp ht hy) hk
  refine ⟨F,z*(t-p)⁻¹,z*(-(t-p)⁻¹*p),mul_ne_zero hz hu,hf,hm,fun y hy => ?_⟩
  rw [mul_assoc,← mul_add]
  exact hclear y hy
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
-- HeightPass
set_option maxHeartbeats 1600000 in
theorem energy_cap (hZ : 100 ≤ Z) (hr : Cap R Z) (hn : Cap N Z) (hx : Cap X Z) :
    Cap (1+(1+Model.energyCost R N X * 16)) (1000*Z) := by
  unfold Model.energyCost Model.equationCost Model.fee
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  simp only [max_self]
  grind
theorem basic_cap (hx : 0 ≤ X) (hx' : X ≤ Z) : Cap X Z :=
  ⟨hx,hx'.trans (by linarith [add_one_le_exp Z])⟩
set_option maxHeartbeats 1600000 in
theorem x_cap (hZ : 100 ≤ Z) (hm : Cap (m:ℝ) Z) :
    Cap (6 * (4 * (m:ℝ)^8)^3) (30*Z) := by
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
def dimension (r : ℕ) := (17 * (r*2) + 2) ^ (r*2)
theorem root_cap (hZ : 100 ≤ Z) (hr : (r:ℝ) ≤ Z) (hn : Cap (n:ℝ) Z)
    (hx : Cap X (30*Z)) (hd : (dimension r:ℝ) ≤ Z) :
    Cap (Model.rootBound r n X) (40000*Z^2) := by
  have hc := energy_cap (show 100 ≤ 30*Z by linarith)
    ((basic_cap (Nat.cast_nonneg r) hr).mono (by linarith))
    (hn.mono (by linarith)) hx
  have ht := basic_cap (Nat.cast_nonneg _) hd
  apply ((ht.mul hc).pow (dimension r)).mono
  nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ Z by linarith)]
set_option maxHeartbeats 1600000 in
theorem form_cap (hZ : 100 ≤ Z) (hr : (r:ℝ) ≤ Z) (hn : Cap (n:ℝ) Z)
    (hx : Cap X (30*Z)) (hd : (dimension r:ℝ) ≤ Z) :
    Cap (Model.perForm r n X) (1000000*Z^3) := by
  have hb := root_cap hZ hr hn hx hd
  have hc := basic_cap (Nat.cast_nonneg _) hr
  unfold Model.perForm Model.tupleCost
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  have hz' : 0 ≤ Z := by linarith
  rw [max_eq_left (show 0 ≤ 40000*Z^2 by positivity),max_eq_right (by positivity)]
  have hz : Z^2 ≤ Z^3 := pow_le_pow_right₀ (by linarith) (by decide)
  nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg Z)]
theorem chart_cap (hZ : 100 ≤ Z) (hr : (r:ℝ) ≤ Z) (hn : Cap (n:ℝ) Z)
    (hm : Cap (m:ℝ) Z) (hd : (dimension r:ℝ) ≤ Z) (hk : (k:ℝ) ≤ Z) :
    Cap (chartHeight r n m k) (1000000*Z^4) := by
  apply ((form_cap hZ hr hn (x_cap hZ hm) hd).pow k).mono
  have : 0 ≤ Z := by linarith
  exact (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq (by ring)
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
def spreadIndex (b x : ℝ) := ⌈exp (b*x)+2⌉₊
theorem spread_pos (b x : ℝ) : 0 < spreadIndex b x := Nat.ceil_pos.mpr (by positivity)
theorem spread_large (b x : ℝ) : 2*big b x ≤ exp (spreadIndex b x) := by
  rw [big,mul_comm]
  exact (mul_le_mul_of_nonneg_left (show 2 ≤ exp 2 by linarith [add_one_le_exp 2])
    (exp_pos _).le).trans ((exp_add ..).symm.le.trans (exp_le_exp.mpr (Nat.le_ceil _)))
set_option maxHeartbeats 1600000 in
theorem spread_rate (hb : 0 < b) : Rate (fun x => (spreadIndex b x:ℝ)) b := by
  intro c hc
  have hx : ∀ᶠ x in atTop, exp (b*x)+2+1 ≤ exp (c*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals simp [hc,hb.trans hc]
  filter_upwards [hx] with x hx
  rw [abs_of_nonneg (by positivity)]
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans hx
set_option maxHeartbeats 1600000 in
theorem rank_rate (hb : 0 < b) :
    Rate (fun x => (rankBound (spreadIndex b x):ℝ)) (4*b) := by
  unfold rankBound
  push_cast
  apply Rate.mono
  · exact (Rate.const _).mul (((Rate.const _).mul (spread_rate hb)).pow 4)
  simp
set_option maxHeartbeats 1600000 in
theorem loss_rate (hb : 0 < b) :
    Rate (fun x => 9*spreadIndex b x + Additive.loss (spreadIndex b x)) (8*b) := by
  unfold Additive.loss
  apply Rate.mono
  · exact ((Rate.const _).mul (spread_rate hb)).add ((Rate.const _).mul ((rank_rate hb).pow 2))
  push_cast
  exact max_le (by linarith) (by linarith)
def parameters (r : ℕ) := (r+1)^2*(r+1) + ((r+1)^2+(r+1)^2)
theorem card_params (r : ℕ) : Fintype.card (Chart.Params (Fin r)) = parameters r := by
  simp [Chart.Params,Chart.Double,parameters,sq]
theorem params_mono (hr : r ≤ m) : parameters r ≤ parameters m := by
  unfold parameters
  gcongr
set_option maxHeartbeats 1600000 in
theorem params_rate (hb : 0 < b) :
    Rate (fun x => (parameters (rankBound (spreadIndex b x)):ℝ)) (12*b) := by
  unfold parameters
  push_cast
  have h : Rate (fun x => (rankBound (spreadIndex b x):ℝ)+1) (4*b) :=
    ((rank_rate hb).add (Rate.const 1)).mono (max_le le_rfl (by positivity))
  apply Rate.mono
  · exact ((h.pow 2).mul h).add ((h.pow 2).add (h.pow 2))
  push_cast
  simp only [max_self]
  exact max_le (by linarith) (by linarith)
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
set_option maxHeartbeats 1600000 in
theorem dimension_price (hb : 0 < b) :
    ∀ᶠ x in atTop, ∀ r : ℕ, (r:ℝ) ≤ exp (13*b*x) → (dimension r:ℝ) ≤ big (40*b) x := by
  have hu : ∀ᶠ x in atTop,
      exp (13*b*x)*2 * (17*(exp (13*b*x)*2)+2) ≤ exp (40*b*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals grind
  filter_upwards [hu] with x hx r hr
  rw [dimension,big]
  push_cast
  exact ((basic_cap (by positivity) (le_refl (17*((r:ℝ)*2)+2))).pow _).out
    (le_trans (b := exp (13*b*x)*2 * (17*(exp (13*b*x)*2)+2)) (by push_cast; gcongr) hx)
set_option maxHeartbeats 1600000 in
theorem market (hb : 0 < b) (hρ : 200*b < ρ) :
    ∀ᶠ x in atTop, ∀ (r n m k : ℕ),
      r ≤ rankBound (spreadIndex b x) → Cap (n:ℝ) (exp x) → Cap (m:ℝ) (exp x) →
      (k:ℝ) ≤ big (10*b) x →
      chartHeight (Fintype.card (Chart.Params (Fin r))) n m k ≤ exp (big ρ x) := by
  filter_upwards [dimension_price hb, (params_rate hb).le (b := 13*b) (by linarith),
    big_bound (show 0 < 40*b by positivity) (13*b),
    big_bound (show 0 < 40*b by positivity) 1,
    big_ge (show 0 < 40*b by positivity) 1000000,
    big_pow (show 40*b < ρ/5 by linarith) 5,
    eventually_ge_atTop (0:ℝ)] with x hd hr h₁ h₂ h₃ h₄ hx r n m k hk hn hm ht
  rw [one_mul] at h₂
  have hu : (parameters r:ℝ) ≤ exp (13*b*x) := (Nat.cast_le.mpr (params_mono hk)).trans hr
  rw [card_params]
  refine (chart_cap (show 100 ≤ big (40*b) x by linarith) (hu.trans h₁)
    (hn.mono h₂) (hm.mono h₂) (hd _ hu) (ht.trans (big_mono hx (by linarith)))).out ?_
  calc
    _ ≤ big (40*b) x ^ 5 := by
      rw [show 5 = 4+1 by rfl,pow_succ' _ 4]
      exact mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ ≤ big ρ x := h₄.trans (big_mono hx (by linarith))
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
theorem large_fraction {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) (l : ℕ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ l*m → p m := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop (l*M)] with n hn m hm
  exact hM _ (le_of_not_gt fun hc => (hn.trans_le hm).not_ge (Nat.mul_le_mul_left _ hc.le))
theorem W_fraction (l : ℕ) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ l*m → W n ≤ W m + 1 := by
  have hu := large_fraction (tendsto_L.eventually (eventually_ge_atTop (log (l:ℝ)))) l
  filter_upwards [hu,eventually_gt_atTop 0] with n hn hp m hm
  have hm' := Nat.pos_of_mul_pos_left (hp.trans_le hm)
  have hl := Nat.pos_of_mul_pos_right (hp.trans_le hm)
  have h₁ := L_mono hp hm
  change L n ≤ log (2*↑(l*m)) at h₁
  rw [Nat.cast_mul,mul_left_comm (2:ℝ),log_mul (by positivity) (by positivity)] at h₁
  change L n ≤ log (l:ℝ) + L m at h₁
  have h₂ : L n ≤ 2 * L m := by linarith [hn m hm]
  have h₃ := Real.log_le_log (L_pos hp) h₂
  rw [log_mul (by norm_num) (L_pos hm').ne'] at h₃
  unfold W
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
theorem card_cap (hn : 1 ≤ n) (hm : m ≤ n) : Cap (m:ℝ) (exp (W n)) := by
  unfold W
  rw [exp_log (L_pos hn)]
  refine ⟨by positivity,?_⟩
  rw [L,exp_log (by positivity)]
  linarith [show (m:ℝ) ≤ n by exact_mod_cast hm]
theorem retain_half (h : Q ⊆ P) (h' : ((P\Q).card:ℝ) ≤ 1/2*P.card) :
    P.card ≤ 2*Q.card := by
  have he := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_eq_card h)
  rw [Nat.cast_add] at he
  exact_mod_cast (show (P.card:ℝ) ≤ 2*Q.card by linarith)
theorem ratio_half (h : Q ⊆ P) (hn : 0 < P.card) (hs : P.card ≤ 2*Q.card)
    (hp : ratio P ≤ X) (hx : 0 ≤ X) : ratio Q ≤ 2*X := by
  have hq : 0 < Q.card := by omega
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Q.card by positivity)
  have ht : (P.card:ℝ) ≤ 2*Q.card := by exact_mod_cast hs
  nlinarith [ratio_subset h hq]
theorem spread_small (h : 0 < P.card) (hn : n ≤ 2*P.card)
    (hp : ((P-P).card:ℝ) ≤ n * big b W₀) :
    Additive.Small P (spreadIndex b W₀) := by
  refine ⟨spread_pos .., card_pos.mp h,hp.trans ?_⟩
  have ht : (n:ℝ) ≤ 2*P.card := by exact_mod_cast hn
  calc
    _ ≤ 2 * P.card * big b W₀ := mul_le_mul_of_nonneg_right ht (exp_pos _).le
    _ = 2 * big b W₀ * P.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (spread_large ..) (by positivity)
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
set_option maxHeartbeats 1600000 in
theorem lost_price (C : ℝ) :
    ∀ᶠ x in atTop, 64 * C * exp (0.1*x) + 1 ≤ exp (0.2*x) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
set_option maxHeartbeats 1600000 in
theorem recovery (degree_bound : Degree) (sparse : ∃ C : ℝ, 1 ≤ C ∧ Motion.SparseCount C) (hC : SparseCount C) (hc : 0 ≤ C) :
    ∀ᶠ m in atTop, ∀ (V : Finset ℂ), V.card = m → ratio V ≤ 1/2 →
      ∀ {r : ℕ} (a : Chart V (Fin r)), (a.A.card:ℝ)^2 ≤ big 0.1 (W m) →
      ∃ Q ⊆ V, V.card ≤ 2*Q.card ∧ ratio Q ≤ 2*ratio V ∧
        Low Q (chartHeight (Fintype.card (Chart.Params (Fin r))) Q.card V.card a.A.card) := by
  have ht : ∀ᶠ x : ℝ in atTop, exp (-0.1*x) ≤ 1/2 :=
    (Rate.power _).small (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop 0,large_fraction (ready degree_bound sparse) 2,
    tendsto_W.eventually (eventually_ge_atTop 0),tendsto_W.eventually ht,
    tendsto_W.eventually (big_ge (by norm_num : (0:ℝ)<0.1) 2),
    tendsto_W.eventually (lost_price C)] with m hm hd hw hs h₂ hc'
  rintro V rfl hp r a ha
  let H := big 0.1 (W V.card)
  have hprice : 64 * C * (V.card:ℝ)^3 * log H + (V.card:ℝ)^3 ≤
      exp (0.2 * W V.card) * (V.card:ℝ)^3 := by
    rw [show log H = exp (0.1*W V.card) by exact log_exp _]
    linarith only [mul_le_mul_of_nonneg_right hc' (pow_nonneg (Nat.cast_nonneg V.card) 3)]
  have h₃ := (Real.sqrt_le_sqrt (a.lost_sq hC hc h₂ ha)).trans
    (root_price hm (by linarith) hprice hw (show (0.2:ℝ)-0.5 ≤ -2*0.1 by norm_num))
  rw [Real.sqrt_sq (by positivity)] at h₃
  obtain ⟨x,hx,Q,hq,hq',hr⟩ := a.plenty hm h₃
  have hhalf := retain_half hq (hq'.trans (mul_le_mul_of_nonneg_right hs (by positivity)))
  have ht := ratio_half hq hm hhalf (le_refl _) (by unfold ratio; positivity)
  exact ⟨Q,hq,hhalf,ht,a.low hq hx ha h₂ hr (by linarith) (hd _ hhalf)⟩
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
theorem offset_limit (hb : 0 < b) (hb' : b < 0.001) :
    ∀ᶠ n in atTop, ∀ m : ℕ, n ≤ 2*m →
      (big (10*b) (W n))^2 ≤ big 0.1 (W m) := by
  filter_upwards [W_fraction 2,tendsto_W.eventually (eventually_ge_atTop 2),
    tendsto_W.eventually (big_pow (show 10*b < 0.05 by linarith) 2)]
    with n hn hw hp m hm
  exact hp.trans (exp_le_exp.mpr (exp_le_exp.mpr (by linarith [hn m hm])))
set_option maxHeartbeats 1600000 in
theorem height_pass (degree_bound : Degree) (sparse : ∃ C : ℝ, 1 ≤ C ∧ Motion.SparseCount C) (hb : 0 < b) (hb' : b < 0.001) (hρ : 200*b < ρ) :
    ∀ᶠ n in atTop, ∀ V : Finset ℂ, V.card ≤ n → n ≤ 2*V.card → ratio V ≤ 1/2 →
      ((V-V).card:ℝ) ≤ n*big b (W n) →
      ∃ Q ⊆ V, n ≤ 4*Q.card ∧ ratio Q ≤ 2*ratio V ∧
        Low Q (exp (big ρ (W n))) := by
  obtain ⟨C,hc,hC⟩ := sparse
  filter_upwards [eventually_gt_atTop 0,large_fraction (recovery degree_bound ⟨C,hc,hC⟩ hC (by linarith)) 2,
    offset_limit hb hb',tendsto_W.eventually (market hb hρ),
    tendsto_W.eventually ((loss_rate hb).le (b := 10*b) (by linarith))]
    with n hn hr ho hp hs V hv hv' hq hd
  have h₀ : 0 < V.card := by omega
  have hm := spread_small h₀ hv' hd
  obtain ⟨r,hr',a,_,ha⟩ := proper_cover hm
  have hl : (a.A.card:ℝ) ≤ big (10*b) (W n) := ha.trans (exp_le_exp.mpr hs)
  have ht := (pow_le_pow_left₀ (by positivity) hl 2).trans (ho _ hv')
  obtain ⟨Q,hQ,hQ',ht',h⟩ := hr _ hv' _ rfl hq a ht
  exact ⟨Q,hQ,by omega,ht',h.mono (hp r Q.card V.card a.A.card hr'
    (card_cap hn ((card_le_card hQ).trans hv)) (card_cap hn hv) hl)⟩
set_option maxHeartbeats 1600000 in
theorem height_reduction (degree_bound : Degree) (sparse : ∃ C : ℝ, 1 ≤ C ∧ Motion.SparseCount C) (first_doubling :
      ∀ {b : ℝ}, 0 < b → ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ P : Finset ℂ,
        P.card = n → ratio P ≤ 1 → ∀ {F : StableField}, Realization P F →
        (Module.finrank ℚ F.K:ℝ) ≤ 100*(W n)^3 → ∃ V ⊆ P,
        ((P \ V).card:ℝ) ≤ exp (-d*W n)*n ∧ ((V-V).card:ℝ) ≤ n * big b (W n)) (hb : 0 < b) (hb' : b < 0.001) (hρ : 200*b < ρ) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, n ≤ 4*Q.card ∧ ratio Q ≤ 4*ratio P ∧
        ((Q-Q).card:ℝ) ≤ n*big b (W n) ∧ Low Q (exp (big ρ (W n))) := by
  obtain ⟨d,hd,h⟩ := first_doubling hb
  have ht := (Rate.power (-d)).small (neg_neg_of_pos hd) (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [h,degree_bound, height_pass degree_bound sparse hb hb' hρ, tendsto_W.eventually ht,
    tendsto_W.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with n h₀ h₁ h₂ hs hw hn
  rintro P rfl hp
  obtain ⟨F,hF,⟨a⟩⟩ := h₁ P rfl (by linarith)
  obtain ⟨V,hv,hl,hu⟩ := h₀ P rfl (by linarith) a (hF.trans (by gcongr;decide))
  have h₃ := retain_half hv (hl.trans (mul_le_mul_of_nonneg_right hs (by positivity)))
  have h₄ := ratio_half hv hn h₃ (le_refl _) (by unfold ratio; positivity)
  obtain ⟨Q,hq,hm,hq',h₅⟩ := h₂ V (card_le_card hv) h₃ (by linarith) hu
  have hy : Q-Q ⊆ V-V := Finset.sub_subset_sub hq hq
  exact ⟨Q,hq.trans hv,hm,by linarith,(Nat.cast_le.mpr (card_le_card hy)).trans hu,h₅⟩
end Erdos89.Progress
end
end

open Filter Erdos89
open scoped Classical Pointwise ComplexConjugate

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1.H3 := by
  intro hs hd ha b ρ hb hb' hρ
  have degree : Degree := by
    filter_upwards [hd] with n hn P hp hr
    obtain ⟨K,nf,stable,hk,u,v,hu,hi⟩ := hn P hp hr
    exact ⟨⟨K,stable⟩,hk,⟨u,v,hu,hi⟩⟩
  have doubling : ∀ {a : ℝ}, 0 < a → ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 → ∀ {F : StableField}, Realization P F →
      (Module.finrank ℚ F.K:ℝ) ≤ 100*(W n)^3 → ∃ V ⊆ P,
      ((P \ V).card:ℝ) ≤ Real.exp (-d*W n)*n ∧ ((V-V).card:ℝ) ≤ n * Growth.big a (W n) := by
    intro a h
    obtain ⟨d,h₁,h₂⟩ := ha a h
    refine ⟨d,h₁,?_⟩
    filter_upwards [h₂] with n hn P hp hr F r hf
    exact hn P hp hr ⟨F.K,F.nf,F.stable,hf,r.u,r.v,r.hu,r.image⟩
  filter_upwards [Progress.height_reduction degree (Motion.sparse_of_pairs hs) doubling hb hb' hρ]
    with n hn P hp hr
  obtain ⟨Q,hQ,hc,hr',hh,F,u,v,hu,hf,hm,hw⟩ := hn P hp hr
  exact ⟨Q,hQ,hc,hr',hh,F.K,F.nf,u,v,hu,F.stable,hf,hm,hw⟩
