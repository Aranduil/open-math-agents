import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib
/-!
从距离能量中剔除极端运动及嵌入过近的比较对。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
variable {α β: Type*} [DecidableEq β]
-- Comparisons
def comparisons (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2
theorem mem_comparisons {S : Finset α} {f : α → β} {z : α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2 := by
  simp only [comparisons, mem_filter, mem_product, and_assoc]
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
section Distances
variable {X: Type*} [MetricSpace X]
def lengthOf (p : X × X) : ℝ := dist p.1 p.2
def energy (P : Finset X) : ℕ := (comparisons P.offDiag lengthOf).card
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
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
section Sum
variable {α: Type*} {G: Finset α} {f: α → ℝ} {A l u: ℝ}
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
variable {C: ℝ} {G: Finset Motion} {P: Finset ℂ} {l u: ℝ}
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
set_option maxHeartbeats 1600000 in
theorem SparseCount.second (hC : SparseCount C) (hc : 0 ≤ C)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hg : ∀ g ∈ G, 2 ≤ mass P g) :
    (∑ g ∈ G, mass P g ^ 2) ≤ 16*C*P.card^3 * L P.card := by
  obtain he|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he,sum_empty]
    by_cases h : P.card = 0
    · simp [h]
    have hl : 0 ≤ L P.card := Real.log_nonneg (by
      have : (1:ℝ) ≤ P.card := by exact_mod_cast Nat.pos_of_ne_zero h
      linarith)
    positivity
  have hn := (hg g hg').trans (mass_le ..)
  have hn' : 0 < (P.card:ℝ) := by linarith
  have h := (hC.full_band hc hu le_rfl hn (fun g h => ⟨hg g h,mass_le ..⟩)).1
  apply h.trans
  have hh : 1+Real.log P.card-Real.log 2 ≤ 2*L P.card := by
    rw [L,Real.log_mul (by norm_num) hn'.ne']
    linarith [Real.log_two_gt_d9,Real.log_nonneg (show (1:ℝ) ≤ P.card by linarith)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*(C*(P.card:ℝ)^3))).trans_eq (by ring)
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
variable {H: ℝ} {P: Finset ℂ}
-- Selective
def Middle (P : Finset ℂ) (H : ℝ) (g : Motion) : Prop :=
  ‖g.u‖ = 1 ∧ H^2 ≤ mass P g ∧ mass P g ≤ P.card/H^2
theorem log_scale {n : ℕ} (hn : (1:ℝ) ≤ n) : 1/2 ≤ L n := by
  rw [L,Real.log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)]
  linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
theorem log_scale_nonneg (n : ℕ) : 0 ≤ L n := by
  by_cases hn : n = 0
  · simp [L,hn]
  exact le_trans (by norm_num) (log_scale (by exact_mod_cast Nat.pos_of_ne_zero hn))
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
variable {P: Finset ℂ} {S: Finset Comparison} {G: Finset Motion} {C H: ℝ}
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
theorem SparseCount.energy_le (hC : SparseCount C) (hc : 0 ≤ C) (P : Finset ℂ) :
    (energy P:ℝ) ≤ 16*C*P.card^3*L P.card := by
  have ht := image_scale (Subset.refl (all P))
  exact (count_motions (Subset.refl (all P))).trans
    (hC.second hc (fun _ h => (ht _ h).1) (fun _ h => (ht _ h).2))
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
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
variable {A B P: Finset ℂ} {C: ℝ}
-- CrossEnergy
def cross (A B : Finset ℂ) : Finset Comparison :=
  (A.offDiag ×ˢ B.offDiag).filter fun z => lengthOf z.1 = lengthOf z.2
theorem mem_cross {z : Comparison} :
    z ∈ cross A B ↔ z.1 ∈ A.offDiag ∧ z.2 ∈ B.offDiag ∧ lengthOf z.1 = lengthOf z.2 := by
  simp [cross,and_assoc]
theorem cross_cs (A B : Finset ℂ) :
    (cross A B).card ^ 2 ≤ energy A * energy B := by
  let S := distanceSet A ∪ distanceSet B
  have ha : ∀ p ∈ A.offDiag, lengthOf p ∈ S :=
    fun _ h => mem_union_left _ (mem_image_of_mem _ h)
  have hb : ∀ p ∈ B.offDiag, lengthOf p ∈ S :=
    fun _ h => mem_union_right _ (mem_image_of_mem _ h)
  let f := fun z : Comparison => lengthOf z.1
  have hf : Set.MapsTo f ↑(cross A B) (↑S : Set ℝ) := fun _ h => ha _ (mem_cross.mp h).1
  have he (d : ℝ) : ((cross A B).filter (fun z => f z = d)) =
      (A.offDiag.filter (fun p => lengthOf p = d)) ×ˢ
        B.offDiag.filter (fun p => lengthOf p = d) := by
    ext z
    simp only [mem_filter,mem_cross,mem_product,f]
    grind
  unfold energy
  rw [comparisons_card ha,comparisons_card hb,card_eq_sum_card_fiberwise hf]
  simp_rw [he,card_product]
  exact sum_mul_sq_le_sq_mul_sq S _ _
theorem SparseCount.energy_sub (hC : SparseCount C) (hc : 0 ≤ C) (ha : A ⊆ P) :
    (energy A:ℝ) ≤ 16*C*A.card^3*L P.card := by
  apply (hC.energy_le hc A).trans
  by_cases h : 1 ≤ A.card
  · exact mul_le_mul_of_nonneg_left (L_mono h (card_le_card ha)) (by positivity)
  have h' : A.card = 0 := by omega
  simp [h']
theorem SparseCount.cross_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (ha : A ⊆ P) (hb : B ⊆ P) :
    ((cross A B).card:ℝ) ≤
      16*C*L P.card * ((A.card:ℝ)*B.card) * Real.sqrt ((A.card:ℝ)*B.card) := by
  have hl := log_scale_nonneg P.card
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply le_trans (b := (energy A:ℝ) * energy B)
  · exact_mod_cast cross_cs A B
  apply (mul_le_mul (hC.energy_sub hc ha) (hC.energy_sub hc hb) (by positivity) (by positivity)).trans_eq
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  ring
end Erdos89.Motion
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
theorem mono (h : Cap x a) (ha : a ≤ b) : Cap x b := ⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
abbrev _root_.pCa := @Erdos89.Cap.mono
theorem lt (h : Cap x a) (ha : a < b) : x < exp b := h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc := @Erdos89.Cap.lt
theorem out (h : Cap x a) (ha : a ≤ b) : x ≤ exp b := (h.mono ha).le
abbrev _root_.pCb := @Erdos89.Cap.out
theorem unit (x : ℝ) : Cap (exp x) x := ⟨(exp_pos x).le,le_rfl⟩
abbrev _root_.pCe := @Erdos89.Cap.unit
theorem one : Cap 1 0 := ⟨zero_le_one,by simp⟩
abbrev _root_.pCd := @Erdos89.Cap.one
theorem small (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap x 100 := by
  refine ⟨hx,hx'.trans ?_⟩
  calc
    (10:ℝ)^24 ≤ 2^100 := by norm_num
    _ ≤ exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9]) _
    _ = exp 100 := by rw [← Real.exp_nat_mul];norm_num
abbrev _root_.pCm := @Erdos89.Cap.small
theorem mul (hx : Cap x a) (hy : Cap y b) : Cap (x*y) (a+b) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg, (mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
    (exp_add _ _).symm⟩
abbrev _root_.pCj := @Erdos89.Cap.mul
theorem pow (hx : Cap x a) (n : ℕ) : Cap (x^n) (n*a) :=
  ⟨pow_nonneg hx.nonneg _, (pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
abbrev _root_.pCi := @Erdos89.Cap.pow
theorem neg (a : ℝ) : Cap (exp a)⁻¹ (-a) := by rw [← exp_neg];exact unit _
abbrev _root_.pCf := @Erdos89.Cap.neg
theorem div (hx : Cap x a) (b : ℝ) : Cap (x / exp b) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul (neg b)
abbrev _root_.pCg := @Erdos89.Cap.div
theorem div_pow (hx : Cap x a) (b : ℝ) (n : ℕ) : Cap (x / exp b ^ n) (a-n*b) := by
  rw [← Real.exp_nat_mul]
  exact hx.div _
abbrev _root_.pCh := @Erdos89.Cap.div_pow
theorem sqrt (hx : Cap x a) : Cap (√x) (a/2) :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk := @Erdos89.Cap.sqrt
theorem add (hx : Cap x a) (hy : Cap y b) : Cap (x+y) (max a b+1) := by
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
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {C: ℝ}
variable {q: ℝ} {N: ℕ}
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
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    change 10^15 ≤ q at hq
    linarith
  change exp (8*q) < _
  linarith
theorem Large.ge (h : Large N q C) : 1 ≤ q := by linarith [h.size]
theorem Large.middle_ge (h : Large N q C) : 2 ≤ middle q := by
  unfold middle
  linarith [Real.add_one_le_exp (8*q),Real.add_one_le_exp (exp (8*q)),h.ge]
end Erdos89.Scale
end
end
section
noncomputable section
open Finset NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace Erdos89
-- Balancing
theorem StableField.degree_pos (F : StableField) : 0 < F.degree := Module.finrank_pos
section
variable {K: Type} [Field K] [NumberField K]
theorem radius_product (R : (K →+* ℂ) → ℝ)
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
theorem StableField.evalC_injective (F : StableField) : Function.Injective F.evalC :=
  F.K.subtype.injective.comp NumberField.RingOfIntegers.coe_injective
end Erdos89
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {B s: ℝ} {p: Segment} {z: Comparison} {α: Type*} [DecidableEq α]
-- LabelAction
theorem retain {β : Type*} {F : Finset β} {d : ℝ} (p : β → Prop)
    (h : ∀ B ⊆ F, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p z) ∧ (F.card:ℝ) ≤ B.card + d := by
  refine ⟨F.filter p,filter_subset ..,fun _ hz => (mem_filter.mp hz).2,?_⟩
  have hs := h (F.filter fun z => ¬p z) (filter_subset ..) fun _ hz => (mem_filter.mp hz).2
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_filter_add_card_filter_not (s:=F) p)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add le_rfl hs)
end Erdos89.Local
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
theorem finite_box (K : Type) [Field K] [NumberField K] (R : ℝ) :
    {x : 𝓞 K | ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R}.Finite := by
  refine Set.Finite.of_injOn (f := algebraMap (𝓞 K) K) ?_
    RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ R)
  exact fun x hx => ⟨RingOfIntegers.isIntegral_coe x,hx⟩
def box (K : Type) [Field K] [NumberField K] (R : ℝ) : Finset (𝓞 K) :=
  (finite_box K R).toFinset
@[simp] theorem mem_box {R : ℝ} {x : 𝓞 K} :
    x ∈ box K R ↔ ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R :=
  Set.Finite.mem_toFinset _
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
theorem finite_ideals (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {I : NZ K | sizeI I ≤ X}.Finite := by
  apply (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌈X⌉₊).subset
  intro I hI
  exact Nat.cast_le (α := ℝ) |>.mp ((show sizeI I ≤ X from hI).trans (Nat.le_ceil _))
def primeSize (p : Place K) : ℝ := Ideal.absNorm p.asIdeal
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
theorem primeNZ_inj : Function.Injective (@primeNZ K _ _) := by
  intro p q h
  exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
theorem finite_places (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {p : Place K | primeSize p ≤ X}.Finite :=
  (finite_ideals K X).preimage primeNZ_inj.injOn
def places (K : Type) [Field K] [NumberField K] (X : ℝ) := (finite_places K X).toFinset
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
theorem integral_norm (v : 𝓞 K) :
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
theorem map_size (f : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.map f I) = Ideal.absNorm I :=
  Nat.card_congr (Ideal.quotientEquiv I (Ideal.map f I) f rfl).symm.toEquiv
def mapped (f : 𝓞 K ≃+* 𝓞 K) (p : Place K) : Place K where
  asIdeal := Ideal.map f p.asIdeal
  isPrime := by
    have := p.isPrime
    exact Ideal.map_isPrime_of_equiv f
  ne_bot := fun h => p.ne_bot ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)
theorem mapped_twice {f : 𝓞 K ≃+* 𝓞 K} (hf : Function.Involutive f) :
    Function.Involutive (mapped f) := by
  have h : f.toRingHom.comp f.toRingHom = RingHom.id _ := RingHom.ext fun x => hf x
  intro p
  apply IsDedekindDomain.HeightOneSpectrum.ext
  change Ideal.map f.toRingHom (Ideal.map f.toRingHom p.asIdeal) = _
  rw [Ideal.map_map,h,Ideal.map_id]
end Erdos89.Lattice
open Erdos89.Lattice
namespace Erdos89.StableField
variable (F: StableField)
def conjHom : F.K →+* F.K := (starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
  (fun z => F.stable z z.property)
theorem conjHom_inv : Function.Involutive F.conjHom := by
  intro z
  exact Subtype.ext (Complex.conj_conj (z : ℂ))
def flip : 𝓞 F.K ≃+* 𝓞 F.K := RingOfIntegers.mapRingEquiv
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective)
@[simp] theorem eval_flip (v : 𝓞 F.K) : F.evalC (F.flip v) = starRingEnd ℂ (F.evalC v) := rfl
theorem flip_inv : Function.Involutive F.flip := by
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
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g: ℝ → ℝ} {a b c: ℝ}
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
abbrev _root_.pRb := @Erdos89.Growth.Rate.lt
set_option maxHeartbeats 1600000 in
theorem Rate.le (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x) := (h.lt hb).mono fun _ h => h.le
abbrev _root_.pRa := @Erdos89.Growth.Rate.le
set_option maxHeartbeats 1600000 in
theorem Rate.const (t : ℝ) : Rate (fun _ => t) 0 := fun _ h => grows h |t|
abbrev _root_.pRc := @Erdos89.Growth.Rate.const
set_option maxHeartbeats 1600000 in
theorem Rate.self : Rate (fun x => x) 0 := by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht : b/2*x ≤ exp (b/2*x) := by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)
abbrev _root_.pRd := @Erdos89.Growth.Rate.self
set_option maxHeartbeats 1600000 in
theorem Rate.power (a : ℝ) : Rate (fun x => exp (a*x)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
abbrev _root_.pRe := @Erdos89.Growth.Rate.power
set_option maxHeartbeats 1600000 in
theorem Rate.mul (h : Rate f a) (k : Rate g b) : Rate (fun x => f x * g x) (a+b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
abbrev _root_.pRh := @Erdos89.Growth.Rate.mul
set_option maxHeartbeats 1600000 in
theorem Rate.div (h : Rate f a) (b : ℝ) : Rate (fun x => f x / exp (b*x)) (a-b) := by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
abbrev _root_.pRg := @Erdos89.Growth.Rate.div
set_option maxHeartbeats 1600000 in
theorem Rate.pow (h : Rate f a) (n : ℕ) : Rate (fun x => f x ^ n) (n*a) := by
  induction n with
  | zero => simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h
abbrev _root_.pRf := @Erdos89.Growth.Rate.pow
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
abbrev _root_.pRi := @Erdos89.Growth.Rate.add
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f: ℝ → ℝ} {a b: ℝ}
set_option maxHeartbeats 1600000 in
theorem Rate.subpower (h : Rate f a) (hb : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)) := by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b := b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
open Local Erdos89.Lattice Motion NumberField
variable {x C δ: ℝ}
def big (δ x : ℝ) := exp (exp (δ*x))
set_option maxHeartbeats 1600000 in
theorem big_ge (hd : 0 < δ) (C : ℝ) : ∀ᶠ x in atTop, C ≤ big δ x :=
  (Rate.const C).subpower hd
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {x z: ℂ} {H K: ℝ} {F: StableField}
open Polynomial
-- ScaleTuple
def Capped (F : StableField) (x : ℂ) (H : ℝ) :=
  ∃ z : F.K, (z:ℂ) = x ∧ ∀ σ : F.K →+* ℂ, ‖σ z‖ ≤ H
theorem Capped.mem (h : Capped F x H) : x ∈ F.K := by
  obtain ⟨z,rfl,_⟩ := h
  exact z.property
end Erdos89.Progress
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {x z: ℂ} {H J K: ℝ} {n: ℕ} {F: StableField}
open Polynomial
theorem Capped.scale (h : Capped F x H) (n : ℕ) :
    Capped F ((n:ℂ)*x) (n*H) := by
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨(n:F.K)*z,by simp,fun σ => ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hz σ) (by positivity)
theorem Capped.mono (h : Capped F x H) (he : H ≤ J) : Capped F x J := by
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
open Motion
variable {x: ℂ} {H: ℝ} {F: StableField}
-- IntegralImage
def Whole (F : StableField) (x : ℂ) (H : ℝ) : Prop :=
  IsIntegral ℤ x ∧ Capped F x H
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {x y z: ℂ} {H K: ℝ} {F: StableField}
variable {u v: ℂ} {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
-- OrderEstimate
def inc (F : StableField) : 𝓞 F.K →+* ℂ := F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
theorem whole_box (F : StableField) (u : ℂ) (H : ℝ) :
    Whole F u H ↔ ∃ v ∈ Lattice.box F.K H, inc F v = u := by
  have he (x : F.K) : IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x :=
    isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
  constructor
  · rintro ⟨hi,x,rfl,hx⟩
    exact ⟨⟨x,(he x).mp hi⟩,Lattice.mem_box.mpr hx,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(he _).mpr v.property,v,rfl,Lattice.mem_box.mp hv⟩
def pick (F : StableField) (x : ℂ) : F.K := if hx : x ∈ F.K then ⟨x,hx⟩ else 0
theorem pick_spec (hx : x ∈ F.K) : (pick F x:ℂ) = x := by simp [pick,hx]
@[simp] theorem pick_coe (x : F.K) : pick F (x:ℂ) = x := by simp [pick,x.property]
theorem pick_sub (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x-y) = pick F x - pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.sub_mem hx hy),Subfield.coe_sub,pick_spec hx,pick_spec hy]
theorem pick_mul (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x*y) = pick F x * pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.mul_mem hx hy),Subfield.coe_mul,pick_spec hx,pick_spec hy]
theorem picked (h : Capped F x H) (σ : F.K →+* ℂ) : ‖σ (pick F x)‖ ≤ H := by
  obtain ⟨z,rfl,hz⟩ := h
  simpa using hz σ
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {x: ℂ}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
theorem norm_pos {x : 𝓞 L₀} (hx : x ≠ 0) : 0 < Ideal.absNorm (principal x) :=
  Nat.pos_of_ne_zero fun h => (principal_ne.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {x: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
-- GeneratedField
theorem trace_cast (x : 𝓞 L₀) : (Algebra.trace ℤ (𝓞 L₀) x:ℚ) = Algebra.trace ℚ L₀ (x:L₀) :=
  (Algebra.trace_localization (Rₘ := ℚ) (Sₘ := L₀) ℤ ℤ⁰ x).symm
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {K: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace PrimeMass
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
-- UniformMertens
theorem discr_log_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ log |(NumberField.discr K:ℝ)| := by
  apply log_nonneg
  exact_mod_cast (Int.one_le_abs (discr_ne_zero K))
end PrimeMass
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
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
open Motion Progress
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
theorem norm_nonzero {I : Ideal (𝓞 L₀)} (h : I ≠ 0) : Ideal.absNorm I ≠ 0 :=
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
open Motion Progress
variable {R K: ℝ} {ι: Type} [Fintype ι] [DecidableEq ι] {M: ι → ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Descent
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I: Ideal (𝓞 L₀)}
-- ScaleWeight
def logN (I : Ideal (𝓞 L₀)) := log (Ideal.absNorm I)
def delta (K : Type) [Field K] [NumberField K] := log |(NumberField.discr K:ℝ)|
def deg (K : Type) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K
theorem exp_logN (hi : I ≠ 0) : exp (logN I) = Ideal.absNorm I :=
  exp_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))
theorem exp_delta (K : Type) [Field K] [NumberField K] : exp (delta K) = |(NumberField.discr K:ℝ)| :=
  exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))
theorem deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := by
  unfold deg
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
end Descent
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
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
theorem ell_pos (σ : L₀ →+* ℂ) (hv : v₁ ≠ 0) : 0 < ‖emb σ v₁‖ :=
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
open Motion Progress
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
theorem spans (S₀ : Finset M₀) :
    Submodule.span ℤ (Set.range (toGenerated S₀)) = ⊤ := by
  apply Submodule.map_injective_of_injective (generated S₀).subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_span,← Set.range_comp]
  change Submodule.span ℤ (Set.range (Subtype.val : S₀ → M₀)) = _
  rw [Subtype.range_val]
  rfl
set_option maxHeartbeats 1600000 in
theorem exists_tuple (b₀ : Module.Basis ι ℤ M₀)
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
theorem max_tuple (b₀ : Module.Basis ι ℤ M₀)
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
open Motion Progress
variable {x: ℂ} {c: Comparison} {K: ℝ} {F: StableField} {ι: Type} [Fintype ι] [DecidableEq ι]
variable {v: ℂ} {a h: ℝ} {i j: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
variable {v₀: 𝓞 F.K}
namespace Packing
variable {M₀: Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀: Finset M₀} {b₀: Module.Basis ι ℤ M₀} {x₀ y₀: M₀} {v₀: ι → M₀}
theorem coord (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) (a : ι → ℤ) (i : ι) :
    b₀.det (Function.update v i (∑ j, a j • v j)) = a i * b₀.det v := by
  rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i _ (by simp),
    AlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul]
  intro j _ h
  rw [AlternatingMap.map_update_smul,
    b₀.det.map_eq_zero_of_eq _ (i := j) (j := i) (by simp [h]) h,smul_zero]
theorem independent (hb : b₀.det v₀ ≠ 0) : LinearIndependent ℤ v₀ := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  have he := coord b₀ v₀ a i
  rw [ha,AlternatingMap.map_update_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hb
def triple (v : ι → M₀) (i : ι) := (3:ℤ) • v i
theorem triple_det (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) :
    b₀.det (triple v) = 3^Fintype.card ι * b₀.det v := by
  unfold triple
  rw [AlternatingMap.map_smul_univ _ (fun _ => (3:ℤ)),
    prod_const,card_univ,smul_eq_mul]
theorem separated (hb : b₀.det v₀ ≠ 0)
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
open Motion Progress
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
theorem count_rel {N : Submodule ℤ M₀} (hl : N ≤ A₀) (hn : N.toAddSubgroup.index ≠ 0)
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
theorem index_value (h : b₀.det v₀ ≠ 0) :
    (Submodule.span ℤ (Set.range v₀)).toAddSubgroup.index = (b₀.det v₀).natAbs := by
  have he := Submodule.natAbs_det_basis_change b₀ _ (Module.Basis.span (independent h))
  have hh : Subtype.val ∘ (Module.Basis.span (independent h)) = v₀ := by
    funext i
    rw [Function.comp_apply,Module.Basis.span_apply]
  rw [hh] at he
  exact he.symm
theorem pack_full (b₀ : Module.Basis ι ℤ M₀)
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
open Motion Progress
variable {x y z: ℂ} {H K: ℝ} {m: ℕ}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
namespace Packing
variable {M₀: Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀] {S₀: Finset M₀} {A₀: Submodule ℤ M₀}
set_option maxHeartbeats 1600000 in
theorem pack_thin (hm : 1 ≤ m) (hg : Module.finrank ℤ (generated S₀) < Module.finrank ℤ M₀)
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
open Motion Progress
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
theorem discr_cast (v : ι → 𝓞 L₀) :
    (Algebra.discr ℤ v:ℚ) = Algebra.discr ℚ (fun i => (v i:L₀)) := by
  have he : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ (fun i => (v i:L₀)) := by
    ext i j
    change (Algebra.trace ℤ (𝓞 L₀) (v i * v j):ℚ) = _
    rw [trace_cast,Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    rfl
  rw [Algebra.discr,Algebra.discr,← he,← RingHom.map_det]
  rfl
theorem det_eq (v : Id L₀ → 𝓞 L₀) :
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
open Motion Progress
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
theorem det_bound {v : Id L₀ → 𝓞 L₀} (h : ∀ i σ, ‖emb σ (v i)‖ ≤ exp (f σ)) :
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
theorem box_full (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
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
open Motion Progress
variable {x y z: ℂ} {s: Segment} {X K: ℝ} {m: ℕ} {F: StableField}
variable {v: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀] {σ: F.K →+* ℂ}
namespace Descent
open scoped IntermediateField
namespace Packing
variable {S₀: Finset (𝓞 L₀)} {I: Ideal (𝓞 L₀)} {f: Id L₀ → ℝ}
theorem norm_ideal {v : 𝓞 L₀} (hv : v ≠ 0) (hi : v ∈ I) :
    (Ideal.absNorm I:ℝ) ≤ ∏ σ : Id L₀, ‖emb σ v‖ := by
  rw [← integral_norm]
  apply Nat.cast_le.mpr
  exact Nat.le_of_dvd (Rotation.norm_pos hv) (map_dvd _ (Ideal.dvd_span_singleton.mpr hi))
set_option maxHeartbeats 1600000 in
theorem scaled_diff (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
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
theorem box_bound (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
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
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {x z: ℂ} {H K: ℝ} {F: StableField}
variable {v: ℂ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
-- PacketTrials
abbrev integral (F : StableField) : AddSubgroup ℂ := F.evalC.range.toAddSubgroup
theorem whole_in (hx : Whole F x H) : x ∈ integral F := by
  obtain ⟨v,_,he⟩ := (whole_box ..).mp hx
  exact ⟨v,he⟩
def reprZ (F : StableField) := Function.invFun F.evalC
theorem rep_eval (F : StableField) (z : 𝓞 F.K) : reprZ F (F.evalC z) = z :=
  Function.leftInverse_invFun F.evalC_injective _
theorem eval_rep (hx : x ∈ integral F) : F.evalC (reprZ F x) = x := by
  obtain ⟨z,rfl⟩ := hx
  rw [rep_eval]
theorem in_K (hx : x ∈ integral F) : x ∈ F.K := by
  obtain ⟨z,rfl⟩ := hx
  exact (algebraMap (𝓞 F.K) F.K z).property
end Signal
end Erdos89.Rotation
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {A B: Finset ℂ} {x p: ℂ} {ι: Type} [Fintype ι] [DecidableEq ι] {β: ι → ℂ}
variable {h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
variable {α: Type}
open Descent
open Growth Signal Descent
namespace Initial
-- DefectCost
theorem cover_sum {α β : Type*} {A : Finset α} {I : Finset β}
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
open Motion Progress
variable {p: ℂ} {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀: Type} [Field L₀] [NumberField L₀]
namespace Signal
open Descent
open Growth Signal Descent
namespace Initial
variable {I: Finset (Place F.K)}
-- UnionTests
def chance (p : Place L₀) := (primeSize p)⁻¹
def volume (I : Finset (Place L₀)) := ∑ p ∈ I, chance p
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
open Motion Progress
variable {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
variable {M₀ Λ: ℝ}
-- BoxSpectrum
def stretch (F : StableField) (Λ : ℝ) := Λ / F.degree
def radius (F : StableField) (M₀ Λ : ℝ) := exp (M₀ + stretch F Λ)
theorem dim_one (F : StableField) : 1 ≤ (F.degree:ℝ) := by
  exact_mod_cast (show 1 ≤ F.degree from F.degree_pos)
theorem stretch_dim (F : StableField) (Λ : ℝ) : stretch F Λ * F.degree = Λ :=
  div_mul_cancel₀ Λ (Nat.cast_ne_zero.mpr F.degree_pos.ne')
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {x: ℂ} {K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
theorem eval_in (F : StableField) (x : 𝓞 F.K) : F.evalC x ∈ integral F := ⟨x,rfl⟩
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
open Motion Progress
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
variable {Λ: ℝ}
-- BoxSieve
def limit (Λ : ℝ) := Λ / 1000000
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
open Motion Progress
variable {P: Finset ℂ} {x: ℂ} {H Y K: ℝ} {k n: ℕ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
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
theorem exp_length (hn : 0 < n) : exp (L n) = 2*n :=
  exp_log (by positivity)
namespace Room
variable (rm: Room P F H)
include rm
theorem field (hx : x ∈ P) : x ∈ F.K := (rm.cap x hx).mem
end Room
def dil (n : ℕ) (x : ℂ) := (n:ℂ)*x
theorem dil_inj (hn : 0 < n) : Function.Injective (dil n) :=
  fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
theorem Room.cleared (rm : Room P F H) (hx : x ∈ P) (hd : rm.den x ∣ n)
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
open Motion Progress
variable {P U: Finset ℂ} {x: ℂ} {H: ℝ} {m n: ℕ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
variable {rm: Room P F H}
def names (H : ℝ) := Icc 1 ⌊exp H⌋₊
theorem names_le (H : ℝ) : ((names H).card:ℝ) ≤ exp H := by
  simp only [names,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (exp_pos _).le
theorem names_prop (h : m ∈ names H) : 0 < m ∧ (m:ℝ) ≤ exp H :=
  ⟨(mem_Icc.mp h).1, (Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le (exp_pos _).le)⟩
namespace Room
variable (rm: Room P F H)
def sheet (U : Finset ℂ) (m : ℕ) := U.filter (rm.den · = m)
theorem name (hx : x ∈ P) : rm.den x ∈ names H :=
  mem_Icc.mpr ⟨rm.pos x hx,Nat.le_floor (rm.den_le x hx)⟩
theorem sheet_whole (hu : U ⊆ P) (hx : x ∈ rm.sheet U m) (hd : m ∣ n)
    (hn : (n:ℝ) ≤ exp (3*H)) :
    Whole F (dil n x) (radius F (4*H) (L P.card)) :=
  rm.cleared (hu (mem_filter.mp hx).1) (by rwa [(mem_filter.mp hx).2]) hn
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
open Motion Progress
variable {Y K: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
namespace Terminal
-- SmoothException
def below (K : Type) [Field K] [NumberField K] (Y : ℝ) :=
  places K (exp Y)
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
open Motion Progress
variable {P U: Finset ℂ} {x y t z: ℂ} {s: Segment} {H X K: ℝ} {m n r: ℕ} {F: StableField}
variable {b e h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
open Descent
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
-- TerminalCleanup
def embAt (σ : F.K →+* ℂ) (z : ℂ) := σ (pick F z)
theorem embAt_sub (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x-y) = embAt σ x - embAt σ y := by
  rw [embAt,pick_sub hx hy,map_sub]; rfl
theorem embAt_mul (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x*y) = embAt σ x * embAt σ y := by
  rw [embAt,pick_mul hx hy,map_mul]; rfl
theorem embAt_cast (σ : F.K →+* ℂ) (n : ℕ) : embAt σ n = n := by
  have h : pick F (n:ℂ) = n := F.K.subtype.injective
    ((pick_spec (by simp)).trans (map_natCast F.K.subtype n).symm)
  rw [embAt,h,map_natCast]
theorem embAt_eval (σ : F.K →+* ℂ) (z : 𝓞 F.K) : embAt σ (F.evalC z) = emb σ z := by
  have h : pick F (F.evalC z) = (z:F.K) :=
    F.K.subtype.injective (pick_spec (eval_in F z |> in_K))
  rw [embAt,h]; rfl
theorem embAt_dil (σ : F.K →+* ℂ) (hx : x ∈ F.K) (n : ℕ) :
    embAt σ (dil n x) = n * embAt σ x := by
  rw [dil,embAt_mul _ (by simp) hx,embAt_cast]
def Fits (F : StableField) (f : (F.K →+* ℂ) → ℝ) (U : Finset ℂ) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ σ, ‖embAt σ x - embAt σ y‖ ≤ exp (f σ)
set_option maxHeartbeats 1600000 in
theorem sheet_occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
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
theorem occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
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
open Motion Progress
variable {P: Finset ℂ} {x y z: ℂ} {s: Segment} {R: ℝ}
variable {a b h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
variable {α: Type}
open Descent
namespace Wide
open Growth Initial
namespace Terminal
abbrev Key := ℤ × ℤ
def nbr (z : ℤ) := Icc (z-1) (z+1)
def around (z : Key) := nbr z.1 ×ˢ nbr z.2
def locate (R : ℝ) (z : ℂ) : Key := (⌊z.re/R⌋,⌊z.im/R⌋)
def patch (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) (i : Key) :=
  P.filter fun x => i ∈ around (locate R (f x))
def keys (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) := P.image (fun x => locate R (f x))
theorem near_floor {a b : ℝ} (h : |a-b| ≤ R) (hr : 0 < R) : ⌊a/R⌋ ∈ nbr ⌊b/R⌋ := by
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
theorem near_cell (h : ‖x-y‖ ≤ R) (hr : 0 < R) :
    locate R x ∈ around (locate R y) := by
  refine mem_product.mpr ⟨near_floor ?_ hr,near_floor ?_ hr⟩
  · exact (Complex.abs_re_le_norm (x-y)).trans h
  · exact (Complex.abs_im_le_norm (x-y)).trans h
theorem floor_diam {a b : ℝ} {i : ℤ} (h : i ∈ nbr ⌊a/R⌋) (h' : i ∈ nbr ⌊b/R⌋)
    (hr : 0 < R) : |a-b| ≤ 3*R := by
  obtain ⟨ha,hA⟩ := mem_Icc.mp h
  obtain ⟨hb,hB⟩ := mem_Icc.mp h'
  have hl : (⌊a/R⌋:ℝ) ≤ ⌊b/R⌋+2 := by exact_mod_cast (by omega : ⌊a/R⌋ ≤ ⌊b/R⌋+2)
  have hu : (⌊b/R⌋:ℝ) ≤ ⌊a/R⌋+2 := by exact_mod_cast (by omega : ⌊b/R⌋ ≤ ⌊a/R⌋+2)
  have e₁ : a/R - b/R ≤ 3 := by linarith [Int.lt_floor_add_one (a/R),Int.floor_le (b/R)]
  have e₂ : b/R - a/R ≤ 3 := by linarith [Int.lt_floor_add_one (b/R),Int.floor_le (a/R)]
  rw [← sub_div,div_le_iff₀ hr] at e₁ e₂
  exact abs_le.mpr ⟨by linarith,e₁⟩
theorem patch_diam {f : ℂ → ℂ} {i : Key} (hr : 0 < R)
    (hx : x ∈ patch P f R i) (hy : y ∈ patch P f R i) :
    ‖f x - f y‖ ≤ 6*R := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).2
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp hy).2
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (floor_diam hx₁ hy₁ hr) (floor_diam hx₂ hy₂ hr)).trans (by linarith))
theorem patch_cover {f : ℂ → ℂ} (hr : 0 < R) (hs : s ∈ P ×ˢ P)
    (hn : ‖f s.1 - f s.2‖ ≤ R) :
    ∃ i ∈ keys P f R, s ∈ patch P f R i ×ˢ patch P f R i := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  exact ⟨locate R (f s.1),mem_image_of_mem _ hx,
    mem_product.mpr ⟨mem_filter.mpr ⟨hx,near_cell (by simpa using hr.le) hr⟩,
      mem_filter.mpr ⟨hy,near_cell hn hr⟩⟩⟩
theorem patch_sum (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) :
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
open Motion Progress
variable {P U: Finset ℂ} {x y: ℂ} {s: Segment} {H X K: ℝ} {F: StableField}
variable {a h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ τ: F.K →+* ℂ}
namespace Signal
open Descent
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
def width (P : Finset ℂ) (F : StableField) (H X : ℝ) :=
  radius F H (L P.card) * exp (-X)
def Close (F : StableField) (H X : ℝ) (P : Finset ℂ) (s : Segment) :=
  ∃ σ : F.K →+* ℂ, ‖embAt σ (vec s)‖ ≤ width P F H X
theorem width_pos (P : Finset ℂ) (F : StableField) (H X : ℝ) : 0 < width P F H X :=
  mul_pos (exp_pos _) (exp_pos _)
theorem diff_bound (rm : Room P F H) (hx : x ∈ P) (hy : y ∈ P)
    (σ : F.K →+* ℂ) :
    ‖embAt σ x - embAt σ y‖ ≤ 2*radius F H (L P.card) := by
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  exact add_le_add (picked (rm.cap _ hx) _) (picked (rm.cap _ hy) _)
theorem radius_weight (P : Finset ℂ) (F : StableField) (H : ℝ) (a : ℝ) :
    a * radius F H (L P.card) ≤ exp (H+stretch F (L P.card)+a) := by
  rw [radius,exp_add (H+stretch F _),mul_comm a]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp a]) (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem thin_patch (rm : Room P F H) (hp : 0 < P.card) (hl : X ≤ L P.card)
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
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P: Finset ℂ} {H X Y: ℝ}
variable {Z: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
namespace Terminal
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
open Motion Progress
variable {P: Finset ℂ} {p: ℂ} {Y K: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
variable {Λ: ℝ}
namespace Terminal
-- RatioList
def swaps (F : StableField) (Λ Y : ℝ) :=
  (below F.K (limit Λ)).filter fun p => Y < log (primeSize p) ∧ F.mirror.act p ≠ p
theorem off_sub (P : Finset ℂ) : P.offDiag ⊆ P ×ˢ P := fun _ hs =>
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
open Motion Progress
variable {P: Finset ℂ} {t: ℂ} {X: ℝ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
namespace Terminal
variable {θ: ℝ}
-- PrimeAbundance
structure Conditions (P : Finset ℂ) (F : StableField) (θ : ℝ) where
  room : Room P F (exp (3*θ))
  many : 2 ≤ P.card
  space : exp (1000000000000*θ) ≤ L P.card
  few : ratio P ≤ 1
  deg : (F.degree:ℝ) ≤ θ^3
  nonreal : Nonreal F
theorem log_plus (hx : 0 ≤ X) : log (exp X+1) ≤ X+1 := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add]
  nlinarith [one_le_exp_iff.mpr hx,add_one_le_exp 1]
set_option maxHeartbeats 1600000 in
theorem scale_event :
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
open Motion Progress
variable {P: Finset ℂ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
namespace Terminal
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
theorem Conditions.Lpos (ctx : Conditions P F θ) : 0 < L P.card :=
  (exp_pos _).trans_le ctx.space
theorem Conditions.npos (ctx : Conditions P F θ) : 0 < (P.card:ℝ) :=
  by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ctx.many
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P: Finset ℂ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
namespace Terminal
variable {θ: ℝ}
def tests (P : Finset ℂ) (F : StableField) (θ : ℝ) :=
  swaps F (L P.card) (exp (1000*θ))
structure Abundant (P : Finset ℂ) (F : StableField) (θ : ℝ) : Prop where
  at_least : 1 ≤ θ
  scale : Scale P (exp (3*θ)) (exp (10*θ)) (exp (100*θ)) (exp (111*θ))
  many : W P.card - 1300*θ ≤ volume (tests P F θ)
  upper : volume (tests P F θ) ≤ W P.card + 13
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
open Motion Progress
variable {n: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
namespace Terminal
namespace Weighted
-- EnergyFloor
theorem exp_W (hl : 0 < L n) : exp (W n) = L n := exp_log hl
end Weighted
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
open Motion Progress
variable {P: Finset ℂ} {F: StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
namespace Terminal
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Weighted
namespace Tilted
-- ExceptionalDomains
def base (P : Finset ℂ) := L P.card * P.card^3
theorem base_pos (ctx : Conditions P F θ) : 0 < base P :=
  mul_pos ctx.Lpos (pow_pos ctx.npos _)
end Tilted
end Weighted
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
open Motion Progress
variable {P U: Finset ℂ} {S: Finset Comparison} {c: Comparison} {C H X K: ℝ} {m: ℕ} {F: StableField}
variable {h: ℝ} {i: ℕ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
variable {α: Type}
open Descent
namespace Wide
open Growth Initial
variable {I: Ideal (𝓞 F.K)}
variable {rm: Room P F H}
namespace Terminal
namespace Obstruction
open Erdos89.Scale Weighted
-- GridAllowance
set_option maxHeartbeats 1600000 in
theorem patch_cross (hC : SparseCount C) (hc : 0 ≤ C) (rm : Room P F H)
    (hp : 0 < P.card) (hl : X ≤ L P.card) (hX : 20*H^2 ≤ X)
    (σ : F.K →+* ℂ) (i : Key) :
    let U := patch P (embAt σ) (width P F H X) i
    ((cross U P).card:ℝ) ≤
      16*C*L P.card*P.card^2*exp (-X/4)*U.card := by
  intro U
  have hx : √((U.card:ℝ)*P.card) ≤ P.card*exp (-X/4) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h₁ : (U.card:ℝ) ≤ P.card * exp (-X/4 + -X/4) :=
      (thin_patch rm hp hl σ i).trans (mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _))
    rw [exp_add] at h₁
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
  have hL : 0 ≤ L P.card := by nlinarith
  refine (hC.cross_bound hc (show U ⊆ P from filter_subset _ _) (Subset.refl P)).trans ?_
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring)
set_option maxHeartbeats 1600000 in
theorem close_pairs_at (hC : SparseCount C) (hc : 0 ≤ C) (rm : Room P F H)
    (hp : 0 < P.card) (hl : X ≤ L P.card) (hX : 20*H^2 ≤ X)
    (σ : F.K →+* ℂ) (hs : S ⊆ all P) (hd : ∀ c ∈ S, ‖embAt σ (vec c.1)‖ ≤ width P F H X) :
    (S.card:ℝ) ≤ 144*C*Tilted.base P*exp (-X/4) := by
  let U := patch P (embAt σ) (width P F H X)
  let I := keys P (embAt σ) (width P F H X)
  have hh : ∀ c ∈ S, ∃ i ∈ I, c ∈ cross (U i) P := by
    intro c h
    obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp (hs h)
    have hx := hd _ h
    obtain ⟨hx₁,hx₂,hn⟩ := mem_offDiag.mp h₁
    rw [vec,embAt_sub _ (rm.field hx₂) (rm.field hx₁),norm_sub_rev] at hx
    obtain ⟨i,hi,hu⟩ := patch_cover (width_pos ..) (off_sub _ h₁) hx
    exact ⟨i,hi,mem_cross.mpr ⟨mem_offDiag.mpr ⟨(mem_product.mp hu).1,
      (mem_product.mp hu).2,hn⟩,h₂,h₃⟩⟩
  let m := 16*C*L P.card*P.card^2*exp (-X/4)
  have hL : 0 ≤ L P.card := by nlinarith
  have hm : 0 ≤ m := by unfold m; positivity
  refine (cover_sum (fun c i => c ∈ cross (U i) P) hh (fun i => m*(U i).card)
    (fun i _ _ _ h => (Nat.cast_le.mpr (card_le_card (fun _ ha => h _ ha))).trans
      (patch_cross hC hc rm hp hl hX σ i))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (patch_sum ..) hm).trans_eq ?_
  unfold m Tilted.base; ring
end Obstruction
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P: Finset ℂ} {S: Finset Comparison} {c: Comparison} {C H X K: ℝ} {n: ℕ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {σ: F.K →+* ℂ}
namespace Signal
variable {α: Type}
open Descent
namespace Wide
open Growth Initial
variable {rm: Room P F H}
namespace Terminal
variable {θ: ℝ}
namespace Obstruction
open Erdos89.Scale Weighted
variable {q: ℝ}
theorem close_pairs (hC : SparseCount C) (hc : 0 ≤ C) (rm : Room P F H)
    (hp : 0 < P.card) (hl : X ≤ L P.card) (hX : 20*H^2 ≤ X)
    (hs : S ⊆ all P) (hd : ∀ c ∈ S, Close F H X P c.1) :
    (S.card:ℝ) ≤ F.degree*(144*C*Tilted.base P*exp (-X/4)) := by
  have he : ∀ c ∈ S, ∃ σ ∈ (univ : Finset (F.K →+* ℂ)),
      ‖embAt σ (vec c.1)‖ ≤ width P F H X := by
    intro c h
    obtain ⟨σ,hσ⟩ := hd _ h
    exact ⟨σ,mem_univ _,hσ⟩
  refine (cover_sum _ he (fun _ => 144*C*Tilted.base P*exp (-X/4))
    (fun σ _ _ h hh => close_pairs_at hC hc rm hp hl hX σ (h.trans hs) hh)).trans_eq ?_
  rw [sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
  rfl
structure Calibrated (n : ℕ) (θ q C : ℝ) : Prop extends Large n q C where
  lower : 1000000*θ ≤ q
  upper : q ≤ 2000000*θ
set_option maxHeartbeats 1600000 in
theorem ceiling_scale (ht : 1 ≤ θ) (hn : n = ⌈big 100000000 θ⌉₊) :
    1000000*θ ≤ W n/100 ∧ W n/100 ≤ 2000000*θ := by
  have h₁ : big 100000000 θ ≤ n := hn.symm ▸ (Nat.le_ceil _)
  have h₂ : (n:ℝ) ≤ big 100000000 θ + 1 := by rw [hn]; exact (Nat.ceil_lt_add_one (exp_pos _).le).le
  have h₃ : 1 ≤ big 100000000 θ := one_le_exp_iff.mpr (exp_pos _).le
  have hp : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  have hl : 0 < L n := Real.log_pos (by linarith)
  have he : big 100000000 θ ≤ exp (exp (W n)) := by
    rw [exp_W hl,exp_length hp]
    linarith
  have he' : exp (exp (W n)) ≤ big 200000000 θ := by
    rw [exp_W hl,exp_length hp]
    have ha : (2:ℝ) ≤ exp (100000000*θ) := by linarith [add_one_le_exp (100000000*θ)]
    have hb : 4 ≤ big 100000000 θ := by
      unfold big
      linarith [add_one_le_exp (exp (100000000*θ)),add_one_le_exp (100000000*θ)]
    have hh : big 100000000 θ * big 100000000 θ ≤ big 200000000 θ := by
      rw [big,big,← exp_add,exp_le_exp,show 200000000*θ = 100000000*θ+100000000*θ by ring,exp_add]
      nlinarith
    nlinarith
  unfold big at he he'
  simp only [exp_le_exp] at he he'
  constructor <;> linarith
end Obstruction
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {P: Finset ℂ} {t: ℂ} {C H: ℝ} {n: ℕ} {F: StableField}
variable {h: ℝ}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth Initial
namespace Terminal
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Obstruction
open Erdos89.Scale Weighted
variable {q: ℝ}
def allowance (P : Finset ℂ) (q : ℝ) := Tilted.base P * exp (-(100*q))

theorem allowance_pos (ctx : Conditions P F θ) (q : ℝ) : 0 < allowance P q :=
  mul_pos (Tilted.base_pos ctx) (exp_pos _)
set_option maxHeartbeats 1600000 in
theorem short_allowance :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {n : ℕ} {q C : ℝ},
      Conditions P F t → Calibrated n t q C →
      F.degree*(144*C*Tilted.base P*exp (-exp (10*t)/4)) ≤ allowance P q := by
  have h : ∀ᶠ t : ℝ in atTop, 4*(144*t^3+202000000*t) ≤ exp (10*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h] with t h P F n q C ctx H
  have hb := Tilted.base_pos ctx
  have he : (F.degree:ℝ)*144*C*exp (-exp (10*t)/4) ≤ exp (-(100*q)) := by
    have hl : (F.degree:ℝ)*144 ≤ exp (144*t^3) := by
      linarith [ctx.deg,add_one_le_exp (144*t^3)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hl H.const.le H.const.nonneg
      (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith [H.upper]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right he hb.le]
theorem middle_allowance (ctx : Conditions P F θ) (H : Calibrated n θ q C) :
    64*C*P.card^3*log (middle q) ≤ allowance P q := by
  have he : 64*C*exp (8*q) ≤ L P.card * exp (-(100*q)) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    refine le_trans ?_ ctx.space
    have hh := H.const
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [H.upper,H.size]
  rw [middle,log_exp,allowance,Tilted.base]
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg ctx.npos.le 3)]
theorem plenty (ctx : Conditions P F θ) (H : Calibrated n θ q C) :
    10*allowance P q ≤ Tilted.base P * exp (-(60000000*θ)) := by
  have hh : 10 * exp (-(100*q)) ≤ exp (-(60000000*θ)) := by
    refine (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 10] : 10 ≤ exp 10) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [H.lower,H.size]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left hh (Tilted.base_pos ctx).le]
end Obstruction
end Terminal
end Wide
end Signal
end Erdos89.Rotation
end
end
open Filter Finset Real Erdos89 Erdos89.Motion Erdos89.Scale Erdos89.Growth
open Erdos89.Rotation Erdos89.Rotation.Signal Erdos89.Rotation.Signal.Wide
open Erdos89.Rotation.Signal.Wide.Terminal Erdos89.Rotation.Signal.Wide.Terminal.Obstruction
open scoped Classical ComplexConjugate
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro hs
  obtain ⟨C,hc,hC⟩ := Motion.sparse_of_pairs hs
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Scale.eventually_large C (by linarith))
  filter_upwards [short_allowance,scale_event,eventually_ge_atTop (100:ℝ),
    big_ge (by norm_num : (0:ℝ) < 100000000) (m:ℝ)] with t hs ha ht hm'
  intro P K nf hready
  dsimp only
  intro he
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
  let n := ⌈big 100000000 t⌉₊
  let q := W n/100
  obtain ⟨hl,hu⟩ := ceiling_scale (by linarith : 1 ≤ t) (show n = _ from rfl)
  have H : Calibrated n t q C := ⟨hm n (Nat.cast_le (α:=ℝ) |>.mp (hm'.trans (Nat.le_ceil _))),hl,hu⟩
  obtain ⟨T,hT,hm,h₁⟩ := Local.retain (F:=all P) (fun c => Middle P (middle q) (ofPair c))
    (d:=allowance P q) fun _ h h' =>
      (hC.outside H.const.nonneg H.middle_ge h h').trans (middle_allowance ctx H)
  have hl := ha P ctx.space
  have hp : 0 < P.card := lt_of_lt_of_le (by decide) ctx.many
  have hx : exp (10*t) ≤ L P.card := by linarith [hl.small,hl.width,ctx.Lpos,exp_pos (100*t)]
  obtain ⟨R,hR,hr,h₂⟩ := Local.retain (F:=T) (fun c => ¬Close F (exp (3*t)) (exp (10*t)) P c.1)
    (d:=allowance P q) fun _ h h' =>
      (close_pairs hC H.const.nonneg ctx.room hp hx (by linarith [hl.enough,sq_nonneg (exp (3*t))])
        (h.trans hT) (fun c hc => not_not.mp (h' c hc))).trans (hs ctx H)
  exact ⟨R,hR.trans hT,fun _ h => hm _ (hR h),hr,
    show 6*allowance P q < (R.card:ℝ) from by
      have e : 10*allowance P q < ((all P).card:ℝ) := (plenty ctx H).trans_lt he
      linarith only [e,h₁,h₂,allowance_pos ctx q]⟩
