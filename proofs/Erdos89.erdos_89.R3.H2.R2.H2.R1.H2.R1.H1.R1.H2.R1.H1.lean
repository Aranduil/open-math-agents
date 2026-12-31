import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
多尺度归一化。由 Liam Price 的 Normalization 及其前置引理改编。
运动由复数对给出，斜率和分离性条件只在点集上使用。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Apache-2.0
-/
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
theorem isometry {g : Motion} (hu : ‖g.u‖ = 1) : Isometry g.act := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (g.u*x + g.v) (g.u*y + g.v) = dist x y
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hu, one_mul, dist_eq_norm]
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
theorem pop_nonneg (E : Finset Segment) (g : Motion) : 0 ≤ pop E g := Nat.cast_nonneg _
theorem mass_nonneg (P : Finset ℂ) (g : Motion) : 0 ≤ mass P g := Nat.cast_nonneg _
theorem mass_le (P : Finset ℂ) (g : Motion) : mass P g ≤ (P.card:ℝ) := Nat.cast_le.mpr (k_le ..)
theorem pop_mono {E F : Finset Segment} (h : E ⊆ F) (g : Motion) :
    pop E g ≤ pop F g := Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))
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
theorem pop_le_mass {P : Finset ℂ} {E : Finset Segment} (h : E ⊆ P ×ˢ P) (g : Motion) :
    pop E g ≤ mass P g := (pop_mono h g).trans_eq (pop_full P g)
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
theorem SparseCount.at_scale (hC : SparseCount C) (hE : E ⊆ P ×ˢ P)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) {t N : ℝ} (ht : 2 ≤ t) (htn : t ≤ N)
    (hn : (P.card:ℝ) ≤ N*t) (hg : ∀ g ∈ G, t ≤ pop E g) :
    (G.card:ℝ)*t^2 ≤ C*(N+Real.sqrt E.card)*E.card := by
  have ht' : 0 ≤ t := by linarith
  have hn' := ht'.trans htn
  apply hC _ _ hE _ _ _ ht (htn.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) _ _ hu hg
  · exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ht')
  · exact (Real.sq_sqrt (Nat.cast_nonneg E.card)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left hn') 2)
theorem SparseCount.band (hC : SparseCount C) (hc : 0 ≤ C) (hE : E ⊆ P ×ˢ P)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hl : 2 ≤ l) (hlu : l ≤ u)
    (hg : ∀ g ∈ G, l ≤ pop E g ∧ pop E g ≤ u) :
    let D := C*(u + P.card/l + Real.sqrt E.card)*E.card
    (∑ g ∈ G, pop E g ^ 2) ≤ 8*D*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, pop E g)*l ≤ 4*D := by
  have hl' : 0 < l := by linarith
  have hu' := hl'.trans_le hlu
  apply dyadic (by positivity) hl' hlu _ hg
  intro H hH t ht ht' hG
  apply hC.at_scale hE (fun _ h => hu _ (hH h)) (hl.trans ht)
    (ht'.trans (le_add_of_nonneg_right (by positivity))) _ hG
  exact (div_le_iff₀ (hl'.trans_le ht)).mp
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl' ht).trans (le_add_of_nonneg_left hu'.le))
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
variable {C H : ℝ} {P : Finset ℂ} {G : Finset Motion}
-- Selective
def Middle (P : Finset ℂ) (H : ℝ) (g : Motion) : Prop :=
  ‖g.u‖ = 1 ∧ H^2 ≤ mass P g ∧ mass P g ≤ P.card/H^2
theorem Middle.unit {g : Motion} (h : Middle P H g) : ‖g.u‖ = 1 := h.1
theorem middle_num {g : Motion} (hH : 2 ≤ H) (h : Middle P H g) :
    H ≤ H^2 ∧ H^2 ≤ (P.card:ℝ) ∧ (P.card:ℝ)/H^2 ≤ P.card/H ∧
    (P.card:ℝ)/H ≤ P.card := by
  have hh : H ≤ H^2 := by nlinarith
  exact ⟨hh,h.2.1.trans (mass_le ..),
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hh,
    div_le_self (Nat.cast_nonneg _) (by linarith)⟩
theorem SparseCount.middle_first (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g) :
    (∑ g ∈ G, mass P g)*H^2 ≤ 4*(C*P.card^3) := by
  obtain he|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he,sum_empty,zero_mul]
    positivity
  obtain ⟨hh,hn,-⟩ := middle_num hH (hg _ hg')
  exact (hC.full_band hc (fun g h => (hg g h).unit) (hH.trans hh) hn
    (fun g h => ⟨(hg g h).2.1,mass_le ..⟩)).2
theorem log_scale {n : ℕ} (hn : (1:ℝ) ≤ n) : 1/2 ≤ L n := by
  rw [L,Real.log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)]
  linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
theorem log_scale_nonneg (n : ℕ) : 0 ≤ L n := by
  by_cases hn : n = 0
  · simp [L,hn]
  exact le_trans (by norm_num) (log_scale (by exact_mod_cast Nat.pos_of_ne_zero hn))
set_option maxHeartbeats 1600000 in
theorem SparseCount.middle_high (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g)
    {E : Finset Segment} (hE : E ⊆ P ×ˢ P) (he : ∀ g ∈ G, H ≤ pop E g) :
    (∑ g ∈ G, pop E g ^ 2) ≤
      16*C*L P.card * (Real.sqrt E.card + 2*(P.card/H)) * E.card := by
  have hl := log_scale_nonneg P.card
  have hh : 0 < H := by linarith
  obtain he'|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he',sum_empty]
    positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := middle_num hH (hg _ hg')
  have hup (g) (h : g ∈ G) := (pop_le_mass hE g).trans ((hg _ h).2.2.trans h₃)
  have hn := (he g hg').trans (hup g hg')
  have hu := hh.trans_le hn
  have h := (hC.band hc hE (fun g h => (hg g h).unit) hH hn
    (fun g h => ⟨he g h,hup g h⟩)).1
  have hlog : 1+Real.log (P.card/H)-Real.log H ≤ 2*L P.card := by
    rw [L,Real.log_mul (by norm_num) (hu.trans_le h₄).ne']
    linarith [Real.log_two_gt_d9,Real.log_le_log hu h₄,Real.log_nonneg (show 1 ≤ H by linarith),
      Real.log_nonneg (show (1:ℝ) ≤ P.card by linarith)]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
  ring
set_option maxHeartbeats 1600000 in
theorem SparseCount.selected (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g)
    {ι : Type*} [DecidableEq ι] {I : Finset ι} (E : ι → Finset Segment)
    (hE : ∀ i ∈ I, E i ⊆ P ×ˢ P) (mark : Motion → ι) (hm : ∀ g ∈ G, mark g ∈ I) :
    (∑ g ∈ G, pop (E (mark g)) g ^ 2) ≤
      4*(C*P.card^3)/H + 16*C*L P.card *
        ∑ i ∈ I, (Real.sqrt (E i).card + 2*(P.card/H)) * (E i).card := by
  have hh : 0 < H := by linarith
  let Y := G.filter fun g => H ≤ pop (E (mark g)) g
  let Z := G.filter fun g => ¬H ≤ pop (E (mark g)) g
  have hlo : ∑ g ∈ Z, pop (E (mark g)) g ^ 2 ≤ 4*(C*P.card^3)/H := by
    have h₁ := hC.middle_first hc hH (fun g h => hg g ((filter_subset _ _ : Z ⊆ G) h))
    calc
      _ ≤ ∑ g ∈ Z, mass P g * H := by
        apply sum_le_sum
        intro g h
        obtain ⟨ha,hb⟩ := mem_filter.mp h
        rw [sq]
        exact mul_le_mul (pop_le_mass (hE _ (hm g ha)) g) (le_of_not_ge hb)
          (pop_nonneg ..) (mass_nonneg ..)
      _ ≤ _ := by rw [← sum_mul,le_div_iff₀ hh,mul_assoc,← sq]; exact h₁
  have hhi : ∑ g ∈ Y, pop (E (mark g)) g ^ 2 ≤
      16*C*L P.card * ∑ i ∈ I, (Real.sqrt (E i).card + 2*(P.card/H))*(E i).card := by
    rw [← sum_fiberwise_of_maps_to (g:=mark) (t:=I)
      (fun g h => hm g (mem_filter.mp h).1),mul_sum]
    apply sum_le_sum
    intro i hi
    let U := Y.filter fun g => mark g = i
    have hU (g) (h : g ∈ U) : g ∈ Y ∧ mark g = i := mem_filter.mp h
    calc
      _ = ∑ g ∈ U, pop (E i) g ^ 2 :=
        sum_congr rfl fun g h => by rw [(hU g h).2]
      _ ≤ _ := by
        rw [← mul_assoc]
        apply hC.middle_high hc hH (fun g h => hg g (mem_filter.mp (hU g h).1).1) (hE i hi)
        intro g h
        rw [← (hU g h).2]
        exact (mem_filter.mp (hU g h).1).2
  rw [← sum_filter_add_sum_filter_not G (fun g => H ≤ pop (E (mark g)) g),add_comm]
  exact add_le_add hlo hhi
set_option maxHeartbeats 1600000 in
theorem SparseCount.small_parts (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g)
    {ι : Type*} [DecidableEq ι] {I : Finset ι} (E : ι → Finset Segment)
    (hE : ∀ i ∈ I, E i ⊆ P ×ˢ P) (mark : Motion → ι) (hm : ∀ g ∈ G, mark g ∈ I)
    (hsize : ∑ i ∈ I, (E i).card ≤ P.card^2)
    {δ : ℝ} (hd : 1/H ≤ δ) (he : ∀ i ∈ I, ((E i).card:ℝ) ≤ (δ*P.card)^2) :
    (∑ g ∈ G, pop (E (mark g)) g ^ 2) ≤ 64*δ*C*P.card^3*L P.card := by
  have hh : 0 < H := by linarith
  have hδ : 0 ≤ δ := le_trans (by positivity) hd
  have hl := log_scale_nonneg P.card
  obtain he'|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he',sum_empty]
    positivity
  have hn : 1/2 ≤ L P.card := log_scale (by linarith [(middle_num hH (hg _ hg')).2.1,
    (middle_num hH (hg _ hg')).1])
  have ht : (P.card:ℝ)/H ≤ δ*P.card := by
    simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hd
      (Nat.cast_nonneg (α:=ℝ) P.card)
  have hm' : (∑ i ∈ I, (Real.sqrt (E i).card + 2*(P.card/H))*(E i).card) ≤
      (3*(δ*P.card))*P.card^2 := by
    have hct : ∑ i ∈ I, ((E i).card:ℝ) ≤ (P.card:ℝ)^2 := by exact_mod_cast hsize
    apply le_trans _ (mul_le_mul_of_nonneg_left hct (by positivity : 0 ≤ 3*(δ*P.card)))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have he' := Real.sqrt_le_sqrt (he _ hi)
    rw [Real.sqrt_sq (by positivity)] at he'
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hh' : 4*(C*P.card^3)/H ≤ 16*δ*C*P.card^3*L P.card := by
    have hδ' : 1/H ≤ 4*δ*L P.card := by nlinarith
    rw [one_div] at hδ'
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ 4*(C*P.card^3))]
  apply (hC.selected hc hH hg E hE mark hm).trans
  linarith only [hh',mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 16*C*L P.card)]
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
set_option maxHeartbeats 1600000 in
theorem SparseCount.marked (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hs : S ⊆ all P) (hg : ∀ z ∈ S, Middle P H (ofPair z))
    {ι : Type*} [DecidableEq ι] {I : Finset ι} (E : ι → Finset Segment)
    (hE : ∀ i ∈ I, E i ⊆ P ×ˢ P) (mark : Motion → ι)
    (hm : ∀ z ∈ S, mark (ofPair z) ∈ I ∧ left z ∈ E (mark (ofPair z)))
    (hsize : ∑ i ∈ I, (E i).card ≤ P.card^2)
    {δ : ℝ} (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (he : ∀ i ∈ I, ((E i).card:ℝ) ≤ (δ^2*P.card)^2) :
    (S.card:ℝ) ≤ 32*δ*C*P.card^3*L P.card := by
  let G := S.image ofPair
  have hG (g) (h : g ∈ G) : Middle P H g ∧ mark g ∈ I := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨hg z hz,(hm z hz).1⟩
  have h := motion_fibers hs (G:=G) (fun _ hz => mem_image_of_mem _ hz)
    (fun g => E (mark g)) (fun _ => P ×ˢ P) (fun z hz => (hm z hz).2)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hs hz))).1)
  simp_rw [pop_full] at h
  have h₁ := hC.small_parts hc hH (fun g hg => (hG g hg).1) E hE mark
    (fun g hg => (hG g hg).2) hsize hd he
  have h₂ := hC.second hc (G:=G) (P:=P) (fun g hg => (hG g hg).1.unit)
    (fun g hg => (show 2 ≤ H^2 by nlinarith).trans (hG g hg).1.2.1)
  have hl := log_scale_nonneg P.card
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans
  apply (sum_mul_sq_le_sq_mul_sq G (fun g => pop (E (mark g)) g) (mass P)).trans
  exact (mul_le_mul h₁ h₂ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq (by ring)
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
theorem ratio_le_iff {P : Finset ℂ} (hp : 1 ≤ P.card) (b : ℝ) :
    ratio P ≤ b ↔ (distinctDistances P : ℝ) ≤ b * P.card / Real.sqrt (L P.card) := by
  unfold ratio
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (Real.sqrt_pos.2 (L_pos hp))]
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
variable {A B P : Finset ℂ} {G : Finset Motion} {C : ℝ}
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
set_option maxHeartbeats 1600000 in
theorem matches_cross (A B : Finset ℂ) (g : Motion) (hg : ‖g.u‖ = 1) :
    (matchesOf (A ×ˢ B) g).offDiag.card ≤
      ((cross A B).filter fun z => ofPair z = g).card := by
  apply card_le_card_of_injOn (fun z => (left z,right z))
  · rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hz
    obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp hz
    obtain ⟨h₁,e₁⟩ := mem_matchesOf.mp h₁
    obtain ⟨h₂,e₂⟩ := mem_matchesOf.mp h₂
    change g.act x = u at e₁
    change g.act y = v at e₂
    subst u v
    have hx : x ≠ y := fun h => hne (by simp [h])
    have hxy : (x,y) ∈ A.offDiag :=
      mem_offDiag.mpr ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1,hx⟩
    apply mem_filter.mpr
    refine ⟨mem_cross.mpr ⟨hxy,mem_offDiag.mpr ⟨(mem_product.mp h₁).2,
      (mem_product.mp h₂).2,(isometry hg).injective.ne hx⟩,(isometry hg).dist_eq x y |>.symm⟩,?_⟩
    apply eq_of_agree hx
    · exact first ((x,y),(g.act x,g.act y))
    · exact second (z:=((x,y),(g.act x,g.act y))) (vec_ne_zero hxy)
  · intro z _ w _ h
    exact congrArg (fun z => (left z,right z)) h
set_option maxHeartbeats 1600000 in
theorem cross_moment (A B : Finset ℂ) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, if 2 ≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g ^ 2 else 0) ≤
      2 * ((cross A B).card:ℝ) := by
  have ht := card_eq_sum_card_fiberwise (s := cross A B) (f := ofPair)
    (t:= G ∪ (cross A B).image ofPair) (fun z h => mem_union_right _ (mem_image_of_mem _ h))
  rw [ht,Nat.cast_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := (cross A B).image ofPair))
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro g h
  have h' := matches_cross A B g (hu g h)
  rw [offDiag_card] at h'
  unfold pop
  split
  · rename_i hj
    have hj' : 2 ≤ (matchesOf (A ×ˢ B) g).card := by exact_mod_cast hj
    exact_mod_cast (show (matchesOf (A ×ˢ B) g).card ^ 2 ≤
      2 * ((cross A B).filter fun z => ofPair z = g).card by
        rw [sq]
        have hm := Nat.mul_le_mul_left (matchesOf (A ×ˢ B) g).card hj'
        omega)
  positivity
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
def charge (A B : Finset ℂ) (g : Motion) : ℝ :=
  (if 2 ≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g ^ 2 else 0) /
    Real.sqrt ((A.card:ℝ)*B.card)
theorem charge_nonneg (A B : Finset ℂ) (g : Motion) : 0 ≤ charge A B g := by
  unfold charge
  split <;> positivity
theorem SparseCount.charge_le (hC : SparseCount C) (hc : 0 ≤ C)
    (ha : A ⊆ P) (hb : B ⊆ P) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, charge A B g) ≤ 32*C*L P.card * ((A.card:ℝ)*B.card) := by
  unfold charge
  rw [← sum_div]
  have hl := log_scale_nonneg P.card
  by_cases h : (A.card:ℝ) * B.card = 0
  · simp [h]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h)))]
  linarith [cross_moment A B hu,hC.cross_bound hc ha hb]
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
-- Cells
structure Cells (ι κ : Type*) where
  U : Finset ℂ
  X : ℂ → ι
  Y : ℂ → κ
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
def src (i : ι) := d.U.filter fun x => d.X x = i
def tgt (j : κ) := d.U.filter fun x => d.Y x = j
def rows := d.U.image d.X
def cols := d.U.image d.Y
def labels (a : Segment) := (d.X a.1, d.Y a.2)
def rect (c : ι × κ) := d.src c.1 ×ˢ d.tgt c.2
def sizeX (i : ι) := ((d.src i).card:ℝ)
def sizeY (j : κ) := ((d.tgt j).card:ℝ)
def area (c : ι × κ) := d.sizeX c.1 * d.sizeY c.2
def hits (g : Motion) := matchesOf (d.U ×ˢ d.U) g
def edges (g : Motion) := (d.hits g).image d.labels
def count (g : Motion) (c : ι × κ) := pop (d.rect c) g
def volume (g : Motion) := ∑ c ∈ d.edges g, d.area c
def cost (g : Motion) := ∑ c ∈ d.edges g, charge (d.src c.1) (d.tgt c.2) g
omit [DecidableEq κ] in
theorem sum_sizeX : ∑ i ∈ d.rows, d.sizeX i = (d.U.card : ℝ) := by
  unfold sizeX src rows
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]
omit [DecidableEq ι] in
theorem sum_sizeY : ∑ j ∈ d.cols, d.sizeY j = (d.U.card : ℝ) := by
  unfold sizeY tgt cols
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]
theorem sum_area : ∑ c ∈ d.rows ×ˢ d.cols, d.area c = (d.U.card : ℝ)^2 := by
  rw [sum_product]
  simp only [area, ← mul_sum, d.sum_sizeY, ← sum_mul, d.sum_sizeX,sq]
omit [DecidableEq κ] in
theorem sizeX_pos {i : ι} (hi : i ∈ d.rows) : 0 < d.sizeX i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
omit [DecidableEq ι] in
theorem sizeY_pos {j : κ} (hj : j ∈ d.cols) : 0 < d.sizeY j := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
theorem area_nonneg (c) : 0 ≤ d.area c := by unfold area sizeX sizeY; positivity
theorem volume_nonneg (g) : 0 ≤ d.volume g := sum_nonneg (fun c _ => d.area_nonneg c)
theorem count_nonneg (g c) : 0 ≤ d.count g c := by unfold count pop; positivity
theorem edges_sub (g : Motion) : d.edges g ⊆ d.rows ×ˢ d.cols := by
  intro c h
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_matchesOf.mp ha).1
  exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
theorem pos_of_edge (hc : c ∈ d.edges g) : 0 < d.sizeX c.1 ∧ 0 < d.sizeY c.2 := by
  obtain ⟨hx,hy⟩ := mem_product.mp (d.edges_sub g hc)
  exact ⟨d.sizeX_pos hx,d.sizeY_pos hy⟩
theorem mem_rect {a : Segment} : a ∈ d.rect c ↔ a ∈ d.U ×ˢ d.U ∧ d.labels a = c := by
  simp [rect,src,tgt,labels,Prod.ext_iff,and_assoc,and_left_comm]
theorem hits_fiber (g c) :
    (d.hits g).filter (fun a => d.labels a = c) = matchesOf (d.rect c) g := by
  ext a
  simp only [hits,mem_filter,mem_matchesOf,mem_rect]
  tauto
theorem cost_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (hd : d.U ⊆ P) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, d.cost g) ≤ 32 * C * L P.card * (P.card:ℝ)^2 := by
  apply le_trans (b := ∑ g ∈ G, ∑ c ∈ d.rows ×ˢ d.cols, charge (d.src c.1) (d.tgt c.2) g)
  · exact sum_le_sum fun g _ => sum_le_sum_of_subset_of_nonneg
      (d.edges_sub g) (fun _ _ _ => charge_nonneg ..)
  rw [sum_comm]
  have hl := log_scale_nonneg P.card
  apply le_trans (b := 32 * C * L P.card * (d.U.card:ℝ)^2)
  · rw [← sum_area, mul_sum]
    exact sum_le_sum fun c _ => hC.charge_le hc
      ((filter_subset _ _).trans hd) ((filter_subset _ _).trans hd) hu
  gcongr
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
-- Valence
theorem sum_fiber_bound {α β : Type*} [DecidableEq β] {S : Finset α} {B : Finset β}
    {f : α → β} (hf : ∀ x ∈ S, f x ∈ B) {w : α → ℝ} {v : β → ℝ}
    (h : ∀ y ∈ B, ∑ x ∈ S with f x = y, w x ≤ v y) :
    ∑ x ∈ S, w x ≤ ∑ y ∈ B, v y := by
  rw [← sum_fiberwise_of_maps_to hf w]
  exact sum_le_sum h
theorem sum_weight_le {α β : Type*} [DecidableEq β] {S : Finset α} {B : Finset β}
    {f : α → β} (hf : ∀ x ∈ S, f x ∈ B) {b : ℝ}
    (hb : ∀ y ∈ B, ((S.filter fun x => f x = y).card:ℝ) ≤ b)
    (v : β → ℝ) (hv : ∀ i ∈ B, 0 ≤ v i) :
    ∑ x ∈ S, v (f x) ≤ b * ∑ y ∈ B, v y := by
  rw [← sum_fiberwise_of_maps_to' hf v, mul_sum]
  apply sum_le_sum
  intro y hy
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hb y hy) (hv y hy)
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
structure Valence (b : ℝ) (g : Motion) : Prop where
  row : ∀ i ∈ d.rows, (((d.edges g).filter fun c => c.1 = i).card:ℝ) ≤ b
  col : ∀ j ∈ d.cols, (((d.edges g).filter fun c => c.2 = j).card:ℝ) ≤ b
variable {d}
theorem Valence.sizeX (h : d.Valence b g) :
    ∑ c ∈ d.edges g, d.sizeX c.1 ≤ b*d.U.card := by
  have t := sum_weight_le (f := Prod.fst)
    (fun c hc => (mem_product.mp (d.edges_sub g hc)).1) h.row d.sizeX
    (fun _ hi => (d.sizeX_pos hi).le)
  rwa [sum_sizeX] at t
theorem Valence.sizeY (h : d.Valence b g) :
    ∑ c ∈ d.edges g, d.sizeY c.2 ≤ b*d.U.card := by
  have t := sum_weight_le (f := Prod.snd)
    (fun c hc => (mem_product.mp (d.edges_sub g hc)).2) h.col d.sizeY
    (fun _ hi => (d.sizeY_pos hi).le)
  rwa [sum_sizeY] at t
theorem Valence.card (h : d.Valence b g) : ((d.edges g).card:ℝ) ≤ b*d.rows.card := by
  simpa using sum_weight_le (f := Prod.fst)
    (fun c hc => (mem_product.mp (d.edges_sub g hc)).1) h.row
    (fun _ => 1) (fun _ _ => zero_le_one)
variable (d)
structure Regular (P : Finset ℂ) (T : ℝ) (g : Motion) (c : ι × κ) : Prop where
  loX : mass P g * d.sizeX c.1 ≤ d.count g c * P.card * T
  loY : mass P g * d.sizeY c.2 ≤ d.count g c * P.card * T
  hi : d.count g c * P.card ≤ mass P g * T * Real.sqrt (d.area c)
  coverage : (P.card:ℝ) * d.sizeX c.1 ≤ T^4 * d.volume g
variable {d}
set_option maxHeartbeats 1600000 in
theorem Regular.compare_of_bounds {n k l a y T : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hy : 0 < y) (ht : 1 ≤ T)
    (h₁ : k * a ≤ l * n * T) (h₂ : k * y ≤ l*n*T)
    (h₃ : l*n ≤ k*T*Real.sqrt (a*y)) :
    a ≤ T^4*y ∧ y ≤ T^4*a ∧ l*n ≤ k*T^3*a ∧ l*n ≤ k*T^3*y := by
  have ht' : 0 < T := by linarith
  have h (x : ℝ) (hx : k*x ≤ l*n*T) : x ≤ T^2 * Real.sqrt (a*y) := by
    apply le_of_mul_le_mul_left _ hk
    exact (hx.trans (mul_le_mul_of_nonneg_right h₃ ht'.le)).trans_eq (by ring)
  have hsq (x : ℝ) (hx' : 0 < x) (hx : k*x ≤ l*n*T) :
      x^2 ≤ T^4 * (a*y) := by
    apply (pow_le_pow_left₀ hx'.le (h x hx) 2).trans_eq
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have he : a ≤ T^4*y := le_of_mul_le_mul_left (by linarith [hsq a ha h₁]) ha
  have he' : y ≤ T^4*a := le_of_mul_le_mul_left (by linarith [hsq y hy h₂]) hy
  have hit (x : ℝ) (hx : 0 < x) (hxy : a*y ≤ T^4*x^2) :
      l*n ≤ k*T^3*x := by
    have hq : Real.sqrt (a*y) ≤ T^2*x :=
      Real.sqrt_le_iff.mpr ⟨by positivity,hxy.trans_eq (by ring)⟩
    exact (h₃.trans (mul_le_mul_of_nonneg_left hq (by positivity))).trans_eq (by ring)
  exact ⟨he,he',hit a ha (by linarith [mul_le_mul_of_nonneg_left he' ha.le]),
    hit y hy (by linarith [mul_le_mul_of_nonneg_right he hy.le])⟩
theorem Regular.compare (hr : d.Regular P T g c) (hk : 0 < mass P g) (ht : 1 ≤ T)
    (he : c ∈ d.edges g) :
    d.sizeX c.1 ≤ T^4*d.sizeY c.2 ∧ d.sizeY c.2 ≤ T^4*d.sizeX c.1 ∧
    d.count g c * P.card ≤ mass P g * T^3*d.sizeX c.1 ∧
    d.count g c * P.card ≤ mass P g * T^3*d.sizeY c.2 :=
  Regular.compare_of_bounds hk (d.pos_of_edge he).1 (d.pos_of_edge he).2 ht hr.loX hr.loY hr.hi
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
-- LabelWeights
def freq (A : Finset α) (f : α → β) (y : β) : ℝ := (A.filter fun x => f x = y).card
theorem freq_sum {A : Finset α} {B : Finset β} {f : α → β}
    (h : ∀ x ∈ A, f x ∈ B) : ∑ y ∈ B, freq A f y = (A.card:ℝ) := by
  unfold freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise h]
theorem freq_nonneg (A : Finset α) (f : α → β) (y : β) : 0 ≤ freq A f y :=
  Nat.cast_nonneg _
theorem freq_comp {A : Finset α} {B : Finset β} {f : α → β}
    (h : ∀ x ∈ A, f x ∈ B) (g : β → γ) (z : γ) :
    freq A (g ∘ f) z = ∑ y ∈ B with g y = z, freq A f y := by
  let S := A.filter fun x => g (f x) = z
  have hh : ∀ x ∈ S, f x ∈ B.filter fun y => g y = z := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h _ ha,hb⟩
  change (S.card : ℝ) = _
  rw [← freq_sum hh]
  apply sum_congr rfl
  intro y hy
  have h' := (mem_filter.mp hy).2
  have he : (S.filter fun x => f x = y) = (A.filter fun x => f x = y) := by
    ext x
    simp only [S,mem_filter]
    grind
  simp only [freq,he]
theorem freq_prod {δ : Type*} (A : Finset α) (D : Finset δ) (f : α → β)
    (g : δ → γ) (z : β × γ) :
    freq (A ×ˢ D) (Prod.map f g) z = freq A f z.1 * freq D g z.2 := by
  have h : ((A ×ˢ D).filter fun x => Prod.map f g x = z) =
      (A.filter fun x => f x = z.1) ×ˢ (D.filter fun x => g x = z.2) := by
    ext x
    simp [Prod.ext_iff,and_assoc,and_left_comm]
  rw [freq,h,card_product,Nat.cast_mul]
  rfl
set_option maxHeartbeats 1600000 in
theorem freq_pair_bound {δ : Type*} {A : Finset α} {D : Finset δ} {B : Finset β}
    {f : α → β} {g : δ → β} (hf : ∀ a ∈ A, f a ∈ B) (hg : ∀ a ∈ D, g a ∈ B)
    {n k : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (he : ∀ y ∈ B, freq A f y * n ≤ k * freq D g y) (l : β × β → γ) (z : γ) :
    freq (A ×ˢ A) (l ∘ Prod.map f f) z * n^2 ≤
      k^2 * freq (D ×ˢ D) (l ∘ Prod.map g g) z := by
  have h₁ : ∀ p ∈ A ×ˢ A, Prod.map f f p ∈ B ×ˢ B := by
    intro p h
    exact mem_product.mpr ⟨hf _ (mem_product.mp h).1,hf _ (mem_product.mp h).2⟩
  have h₂ : ∀ p ∈ D ×ˢ D, Prod.map g g p ∈ B ×ˢ B := by
    intro p h
    exact mem_product.mpr ⟨hg _ (mem_product.mp h).1,hg _ (mem_product.mp h).2⟩
  rw [freq_comp h₁, freq_comp h₂,sum_mul,mul_sum]
  apply sum_le_sum
  intro p h
  rw [freq_prod,freq_prod]
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp h).1
  have hx := mul_le_mul (he _ ha) (he _ hb)
    (mul_nonneg (freq_nonneg ..) hn) (mul_nonneg hk (freq_nonneg ..))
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
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
variable {d}
-- Irregular
set_option maxHeartbeats 1600000 in
theorem high_cost (ht : 1 ≤ T)
    (hi : mass P g*T*Real.sqrt (d.area c) < d.count g c*P.card)
    (he : 0 < d.area c) :
    d.count g c * mass P g * T ≤
      mass P g * T + P.card * charge (d.src c.1) (d.tgt c.2) g := by
  have h₀ := d.count_nonneg g c
  have hk : 0 ≤ mass P g := by unfold mass; positivity
  have hp : 0 < T := by linarith
  by_cases hj : 2 ≤ d.count g c
  · apply le_add_of_nonneg_of_le (by positivity)
    change _ ≤ (P.card:ℝ) * ((if 2 ≤ d.count g c then d.count g c ^ 2 else 0) / Real.sqrt (d.area c))
    rw [if_pos hj,← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr he)]
    linarith [mul_le_mul_of_nonneg_left hi.le h₀]
  · have hj' : d.count g c ≤ 1 := by
      unfold count pop at hj ⊢
      push Not at hj
      have h : (matchesOf (d.rect c) g).card < 2 := by exact_mod_cast hj
      exact_mod_cast (show (matchesOf (d.rect c) g).card ≤ 1 by omega)
    have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj' hk) hp.le
    rw [one_mul] at hx
    exact le_add_of_le_of_nonneg hx (by positivity)
set_option maxHeartbeats 1600000 in
theorem bad_coverage (ht : 1 ≤ T) (he : c ∈ d.edges g)
    (hv : T^4*d.volume g < P.card * d.sizeX c.1)
    (hi : d.count g c * P.card ≤ mass P g * T^3*d.sizeY c.2) :
    d.count g c * mass P g * T ≤ (mass P g)^2 * (d.area c / d.volume g) := by
  have ha : 0 < d.area c := mul_pos (d.pos_of_edge he).1 (d.pos_of_edge he).2
  have hv' : 0 < d.volume g :=
    ha.trans_le (single_le_sum (fun z _ => d.area_nonneg z) he)
  have hp : 0 < T := by linarith
  have hk : 0 ≤ mass P g := by unfold mass; positivity
  have hl := d.count_nonneg g c
  have hx := (d.pos_of_edge he).1
  rw [← mul_div_assoc,le_div_iff₀ hv']
  apply le_of_mul_le_mul_left _ (show 0 < T^3 by positivity)
  unfold area
  calc
    _ = d.count g c * mass P g * (T^4*d.volume g) := by ring
    _ ≤ d.count g c * mass P g * (P.card * d.sizeX c.1) :=
        mul_le_mul_of_nonneg_left hv.le (by positivity)
    _ = (d.count g c * P.card) * (mass P g * d.sizeX c.1) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ mass P g * d.sizeX c.1)).trans_eq
      (by ring)
set_option maxHeartbeats 1600000 in
theorem irregular_one (ht : 1 ≤ T) (hn : 0 < P.card) (hk : 0 < mass P g)
    (he : c ∈ d.edges g) (h : ¬d.Regular P T g c) :
    d.count g c * mass P g * T ≤
      (mass P g)^2/P.card * (d.sizeX c.1 + d.sizeY c.2) +
        (mass P g * T + P.card * charge (d.src c.1) (d.tgt c.2) g) +
        (mass P g)^2 * (d.area c / d.volume g) := by
  have hn' : (0:ℝ) < P.card := by exact_mod_cast hn
  have hp : 0 < T := by linarith
  obtain ⟨hx,hy⟩ := d.pos_of_edge he
  have ha : 0 < d.area c := mul_pos hx hy
  have hv := d.volume_nonneg g
  have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
  by_cases hi : d.count g c*P.card ≤ mass P g*T*Real.sqrt (d.area c)
  · by_cases hxy : mass P g * d.sizeX c.1 ≤ d.count g c*P.card*T ∧
        mass P g * d.sizeY c.2 ≤ d.count g c*P.card*T
    · have hs := Regular.compare_of_bounds hk hx hy ht hxy.1 hxy.2 hi
      exact le_add_of_nonneg_of_le (by positivity)
        (bad_coverage ht he (lt_of_not_ge fun hv => h ⟨hxy.1,hxy.2,hi,hv⟩) hs.2.2.2)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_add_of_le_of_nonneg _ (by positivity)
      have hw : d.count g c * P.card * T ≤ mass P g * (d.sizeX c.1 + d.sizeY c.2) := by
        by_contra! hgt
        exact hxy ⟨by nlinarith,by nlinarith⟩
      rw [div_mul_eq_mul_div,le_div_iff₀ hn']
      linarith [mul_le_mul_of_nonneg_left hw hk.le]
  · exact le_add_of_le_of_nonneg
      (le_add_of_nonneg_of_le (by positivity) (high_cost ht (lt_of_not_ge hi) ha)) (by positivity)
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
-- BadCells
def rejects (P : Finset ℂ) (T : ℝ) (g : Motion) :=
  (d.hits g).filter fun a => ¬d.Regular P T g (d.labels a)
theorem rejects_size (P : Finset ℂ) (T : ℝ) (g : Motion) :
    ((d.rejects P T g).card:ℝ) =
      ∑ c ∈ d.edges g with ¬d.Regular P T g c, d.count g c := by
  let S := (d.edges g).filter fun c => ¬d.Regular P T g c
  have h : Set.MapsTo d.labels ↑(d.rejects P T g) (↑S : Set (ι × κ)) := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ hx,hy⟩
  rw [card_eq_sum_card_fiberwise h,Nat.cast_sum]
  apply sum_congr rfl
  intro c hc
  unfold count pop
  rw [← hits_fiber]
  have hn := (mem_filter.mp hc).2
  congr 2
  ext z
  simp only [rejects,mem_filter]
  grind
variable {d}
set_option maxHeartbeats 1600000 in
theorem sum_irregular (ht : 1 ≤ T) (hn : 0 < P.card) (hk : 0 < mass P g) :
    ((d.rejects P T g).card:ℝ) * mass P g * T ≤
      (mass P g)^2/P.card * ((∑ c ∈ d.edges g, d.sizeX c.1) + ∑ c ∈ d.edges g, d.sizeY c.2) +
        (((d.edges g).card:ℝ) * (mass P g * T) + P.card * d.cost g) +
        (mass P g)^2 * (d.volume g / d.volume g) := by
  rw [rejects_size,← sum_add_distrib,mul_sum,cost,mul_sum]
  conv_rhs =>
    arg 1
    arg 2
    arg 1
    rw [← nsmul_eq_mul,← sum_const]
  conv_rhs =>
    arg 2
    arg 2
    arg 1
    unfold volume
  rw [sum_div,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,
    sum_mul,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun c => ¬d.Regular P T g c) _) ?_)
  · apply sum_le_sum
    intro c h
    obtain ⟨hc,hb⟩ := mem_filter.mp h
    exact irregular_one ht hn hk hc hb
  · intro c h _
    have ht' : 0 < T := by linarith
    have hv := d.volume_nonneg g
    have ha := d.area_nonneg c
    have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
    obtain ⟨hx,hy⟩ := d.pos_of_edge h
    positivity
set_option maxHeartbeats 1600000 in
theorem rejects_le (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hk : 0 < mass P g) (h : d.Valence b g) (hr : b*d.rows.card*T ≤ mass P g) :
    ((d.rejects P T g).card:ℝ) * mass P g * T ≤
      4*b*(mass P g)^2 + P.card * d.cost g := by
  have h₀ : 0 < T := by linarith
  have h₁ : 0 < b := by linarith
  have hn' : (0:ℝ) < P.card := by exact_mod_cast hn
  have hs : b*d.U.card ≤ b*P.card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hd)) h₁.le
  have hx := h.sizeX.trans hs
  have hy := h.sizeY.trans hs
  have hi : (mass P g)^2/P.card * ((∑ c ∈ d.edges g, d.sizeX c.1) +
      ∑ c ∈ d.edges g, d.sizeY c.2) ≤ 2*b*(mass P g)^2 := by
    apply (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity : 0 ≤ mass P g ^ 2 / P.card)).trans_eq
    field_simp
    ring
  have hj : ((d.edges g).card:ℝ) * (mass P g * T) ≤ (mass P g)^2 := by
    have h' := (mul_le_mul_of_nonneg_right h.card h₀.le).trans hr
    linarith [mul_le_mul_of_nonneg_left h' hk.le]
  have hq : d.volume g / d.volume g ≤ 1 := div_self_le_one _
  apply (sum_irregular ht hn hk).trans
  linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (mass P g)),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (mass P g))]
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Motion
-- Rejected
def opposite (z : Comparison) : Comparison := (z.1,z.2.swap)
def backwards (z : Comparison) : Comparison := (z.1.swap,z.2.swap)
theorem opposite_mem {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    opposite z ∈ all P := by
  obtain ⟨ha,hb,he⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hb
  exact mem_comparisons.mpr ⟨ha,mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,he.trans (dist_comm _ _)⟩
theorem backwards_mem {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    backwards z ∈ all P := by
  obtain ⟨ha,hb,he⟩ := mem_comparisons.mp (opposite_mem h)
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ha
  exact mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,hb,(dist_comm _ _).trans he⟩
theorem backwards_motion {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    ofPair (backwards z) = ofPair z := by
  apply eq_of_agree (mem_offDiag.mp (mem_comparisons.mp h).1).2.2
  · exact (second (vec_ne_zero (mem_comparisons.mp (backwards_mem h)).1)).trans (first z).symm
  · exact (first (backwards z)).trans (second (vec_ne_zero (mem_comparisons.mp h).1)).symm
theorem opposite_injective : Function.Injective opposite :=
  Function.LeftInverse.injective (f := opposite) (g := opposite) (fun _ => rfl)
theorem backwards_injective : Function.Injective backwards :=
  Function.LeftInverse.injective (f := backwards) (g := backwards) (fun _ => rfl)
end Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
def Ready (P : Finset ℂ) (b T : ℝ) (g : Motion) : Prop :=
  d.Valence b g ∧ b*d.rows.card*T ≤ mass P g
def Good (P : Finset ℂ) (T : ℝ) (z : Comparison) :=
  d.Regular P T (ofPair z) (d.labels (left z))
variable {d} {S : Finset Comparison}
set_option maxHeartbeats 1600000 in
theorem rejected (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U) (he : ∀ z ∈ S, d.Ready P b T (ofPair z))
    (hr : ∀ z ∈ S, ¬d.Good P T z) :
    (S.card:ℝ) * T ≤ 96 * b * C * L P.card * P.card^3 := by
  let G := S.image ofPair
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono hd) _)
  have hg := image_scale hs'
  have hu : ∀ g ∈ G, ‖g.u‖ = 1 := fun g h => (hg g h).1
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have h := motion_fibers hs' (G:=G) (fun _ h => mem_image_of_mem _ h)
    (d.rejects P T) (fun _ => P ×ˢ P)
    (fun _ h => mem_filter.mpr ⟨left_mem (hs h),hr _ h⟩)
    (fun _ h => (mem_matchesOf.mp (right_mem (hs' h))).1)
  simp_rw [pop_full] at h
  apply (mul_le_mul_of_nonneg_right h ht'.le).trans
  rw [sum_mul]
  apply le_trans (b := ∑ g ∈ G, (4*b*(mass P g)^2 + P.card*d.cost g))
  · apply sum_le_sum
    intro g h
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (hg g h).2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hv,hh⟩ := he z hz
    apply le_trans _ (rejects_le ht hb hn hd hk hv hh)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _)) hk.le) ht'.le
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hl := log_scale_nonneg P.card
  have ht₁ := hC.second hc hu (fun g h => (hg g h).2)
  have ht₂ := d.cost_bound hC hc hd hu
  have hx := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 4*b by positivity)
  have hy := mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg P.card)
  have hz := mul_le_mul_of_nonneg_right hb (show 0 ≤ C*L P.card*P.card^3 by positivity)
  linarith
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
-- SumSupport
def total [Add ι] (p : Segment) : ι := d.X p.1 + d.X p.2
def conv [Add ι] (s : ι) := freq (d.U ×ˢ d.U) d.total s
def allowance (L : ι × κ → Finset ι) (s : ι) : ℝ :=
  ∑ c ∈ d.rows ×ˢ d.cols, if s ∈ L c then d.area c else 0
theorem allowance_le {L : ι × κ → Finset ι} (hl : ∀ c ∈ d.rows ×ˢ d.cols, ((L c).card:ℝ) ≤ b)
    (Z : Finset ι) :
    (∑ s ∈ Z, d.allowance L s) ≤ b * (d.U.card:ℝ)^2 := by
  unfold allowance
  rw [sum_comm,← sum_area,mul_sum]
  apply sum_le_sum
  intro c h
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (Z.filter fun s => s ∈ L c) ⊆ L c := fun _ h => (mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hc)).trans (hl c h))
    (d.area_nonneg c)
theorem volume_le_allowance {L : ι × κ → Finset ι} {s : ι}
    (h : ∀ c ∈ d.edges g, s ∈ L c) : d.volume g ≤ d.allowance L s := by
  unfold allowance
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun c _ _ => d.area_nonneg c)
  exact fun c hc => mem_filter.mpr ⟨d.edges_sub g hc,h c hc⟩
def kept (P : Finset ℂ) (T : ℝ) (g : Motion) :=
  (d.hits g).filter fun a => d.Regular P T g (d.labels a)
def rowLabel (a : Segment) := d.X a.1
variable {d}
theorem rowLabel_mem {a : Segment} (ha : a ∈ d.kept P T g) : d.rowLabel a ∈ d.rows :=
  mem_image_of_mem _ (mem_product.mp (mem_matchesOf.mp (mem_filter.mp ha).1).1).1
set_option maxHeartbeats 1600000 in
theorem kept_count_le (ht : 1 ≤ T) (hk : 0 < mass P g) (h : d.Valence b g)
    (i : ι) (hi : i ∈ d.rows) :
    freq (d.kept P T g) d.rowLabel i * P.card ≤ b * mass P g * T^3 * d.sizeX i := by
  let A := (d.kept P T g).filter fun a => d.rowLabel a = i
  let B := (d.edges g).filter fun c => c.1 = i
  have hp := d.sizeX_pos hi
  have hh : ∀ x ∈ A, d.labels x ∈ B := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp h₁).1,h₂⟩
  have ht' : 0 < T := by linarith
  change (A.card:ℝ)*_ ≤ _
  rw [← freq_sum hh, sum_mul]
  apply le_trans (b := ∑ _ ∈ B, mass P g * T^3 * d.sizeX i)
  · apply sum_le_sum
    intro c hc
    obtain ⟨he,hi⟩ := mem_filter.mp hc
    by_cases hr : d.Regular P T g c
    · apply le_trans _ (hi ▸ (hr.compare hk ht he).2.2.1 :
        d.count g c * P.card ≤ mass P g * T^3 * d.sizeX i)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold count pop
      rw [← hits_fiber]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro a ha
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h₁).1).1,h₂⟩
    · have he' : A.filter (fun a => d.labels a = c) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        have hai : a ∈ A := (mem_filter.mp ha).1
        have hkept : a ∈ d.kept P T g := (mem_filter.mp hai).1
        exact hr ((mem_filter.mp ha).2 ▸ (mem_filter.mp hkept).2)
      rw [freq,he',card_empty,Nat.cast_zero,zero_mul]
      positivity
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h.row _ hi) (by positivity :
    0 ≤ mass P g * T^3 * d.sizeX i)).trans_eq (by ring)
theorem kept_sum_bound [Add ι] (ht : 1 ≤ T) (hb : 1 ≤ b) (hk : 0 < mass P g) (h : d.Valence b g)
    (s : ι) :
    freq (d.kept P T g ×ˢ d.kept P T g)
      (fun p => d.rowLabel p.1 + d.rowLabel p.2) s * (P.card:ℝ)^2 ≤
      (b * mass P g * T^3)^2 * d.conv s := by
  have hp : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  exact freq_pair_bound (fun _ => rowLabel_mem) (fun _ hx => mem_image_of_mem d.X hx)
    (Nat.cast_nonneg _) (by positivity) (kept_count_le ht hk h) (fun p => p.1 + p.2) s
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
variable [Add ι]
-- Uncommon
def Popular (P : Finset ℂ) (T : ℝ) (p : Segment) : Prop :=
  P.card * d.sizeX (d.X p.1) ≤ T^12 * d.conv (d.total p)
def Lists (b : ℝ) (S : Finset Comparison) : Prop :=
  ∃ L : ι × κ → Finset ι, (∀ c ∈ d.rows ×ˢ d.cols, ((L c).card:ℝ) ≤ b) ∧
    ∀ z ∈ S, ∀ c ∈ d.edges (ofPair (opposite z)), d.total z.1 ∈ L c
variable {d} {S : Finset Comparison}
theorem Lists.mono {U : Finset Comparison} (h : d.Lists b S) (hu : U ⊆ S) : d.Lists b U := by
  obtain ⟨L,hL,he⟩ := h
  exact ⟨L,hL,fun _ hz => he _ (hu hz)⟩
theorem allowance_conv (ht : 1 ≤ T) (hL : d.Lists b S)
    (hopp : ∀ z ∈ S, d.Good P T (opposite z))
    (hbad : ∀ z ∈ S, ¬d.Popular P T z.1) :
    T^8 * (∑ s ∈ S.image (fun z => d.total z.1), d.conv s) ≤ b * (d.U.card:ℝ)^2 := by
  obtain ⟨L,hl,he⟩ := hL
  rw [mul_sum]
  apply le_trans _ (d.allowance_le hl (S.image (fun z => d.total z.1)))
  apply sum_le_sum
  intro s hs
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
  have h₁ : P.card * d.sizeX (d.X z.1.1) ≤ T^4 * d.volume (ofPair (opposite z)) :=
    (hopp z hz).coverage
  have h₂ := d.volume_le_allowance (he _ hz)
  have h₃ := lt_of_not_ge (hbad z hz)
  have ht' : 0 < T := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < T^4 by positivity)
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ T^4))
set_option maxHeartbeats 1600000 in
theorem uncommon_one (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U) (hk : 0 < mass P g) (hv : d.Valence b g)
    (hg : ∀ z ∈ S, ofPair z = g)
    (hL : d.Lists b S) (hx : ∀ z ∈ S, d.Good P T z)
    (hy : ∀ z ∈ S, d.Good P T (backwards z))
    (hopp : ∀ z ∈ S, d.Good P T (opposite z))
    (hbad : ∀ z ∈ S, ¬d.Popular P T z.1) :
    (S.card:ℝ)*T^2 ≤ b^3 * (mass P g)^2 := by
  let f := fun z : Comparison => d.total z.1
  let A := d.kept P T g
  let B := S.image f
  have hf : ∀ z ∈ S, f z ∈ B := fun _ h => mem_image_of_mem _ h
  have h₁ (s : ι) : freq S f s * (P.card:ℝ)^2 ≤ (b * mass P g * T^3)^2 * d.conv s := by
    apply le_trans _ (kept_sum_bound ht hb hk hv s)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (left z,right z))
    · intro z hz
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      have hz : z ∈ S := hz'
      have hm := hg z hz
      subst g
      have h' := hy z hz
      unfold Good at h'
      rw [backwards_motion (hs hz)] at h'
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨left_mem (hs hz),hx z hz⟩,
        mem_filter.mpr ⟨right_mem (hs hz),h'⟩⟩,he⟩
    · exact fun _ _ _ _ h => congrArg (fun z => (left z,right z)) h
  have h₂ := sum_le_sum (s:=B) (fun s _ => h₁ s)
  rw [← sum_mul,← mul_sum,freq_sum hf] at h₂
  have h₃ : T^8 * (∑ s ∈ B, d.conv s) ≤ b * (P.card:ℝ)^2 := by
    apply (allowance_conv ht hL hopp hbad).trans
    have hb' : 0 < b := by linarith
    gcongr
  have hn' : (0:ℝ) < P.card := by exact_mod_cast hn
  have hT : 0 < T := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (P.card:ℝ)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg T),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg (b*mass P g))]
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
variable [Add ι]
-- Qualified
structure Qualified (P : Finset ℂ) (b T : ℝ) (S : Finset Comparison) : Prop where
  subset : S ⊆ all d.U
  ready : ∀ z ∈ S, d.Ready P b T (ofPair z)
  rev : ∀ z ∈ S, d.Ready P b T (ofPair (opposite z))
  lists : ∀ g, d.Lists b (S.filter fun z => ofPair z = g)
def Frequent (P : Finset ℂ) (T : ℝ) (p : Segment) : Prop :=
  d.sizeX (d.X p.1) ≤ T^8 * d.sizeX (d.X p.2) ∧
  d.sizeX (d.X p.2) ≤ T^8 * d.sizeX (d.X p.1) ∧ d.Popular P T p
variable {d} {S : Finset Comparison}
theorem Qualified.mono {A : Finset Comparison} (h : d.Qualified P b T S)
    (ha : A ⊆ S) : d.Qualified P b T A :=
  ⟨ha.trans h.subset, fun _ hz => h.ready _ (ha hz),fun _ hz => h.rev _ (ha hz),
    fun g => (h.lists g).mono (filter_subset_filter _ ha)⟩
omit [Add ι] in
theorem Good.population (ht : 1 ≤ T) (hd : d.U ⊆ P)
    {z : Comparison} (hz : z ∈ all d.U) (h : d.Good P T z) :
    d.sizeX (d.X z.1.1) ≤ T^4 * d.sizeY (d.Y z.2.1) ∧
    d.sizeY (d.Y z.2.1) ≤ T^4 * d.sizeX (d.X z.1.1) := by
  have hk := k_ge_two (comparisons_mono (offDiag_mono hd) _ hz)
  have hg : 0 < mass P (ofPair z) := Nat.cast_pos.mpr (by omega)
  have he := h.compare hg ht (mem_image_of_mem _ (left_mem hz))
  exact ⟨he.1,he.2.1⟩
theorem frequent_of_regular (ht : 1 ≤ T) (hd : d.U ⊆ P)
    {z : Comparison} (hz : z ∈ all d.U)
    (hy : d.Good P T (backwards z)) (ho : d.Good P T (opposite z))
    (hp : d.Popular P T z.1) : d.Frequent P T z.1 := by
  have h₁ := hy.population ht hd (backwards_mem hz)
  have h₂ := ho.population ht hd (opposite_mem hz)
  simp only [backwards,opposite,Prod.fst_swap] at h₁ h₂
  have ht' : 0 < T := by linarith
  refine ⟨?_,?_,hp⟩
  · exact h₂.1.trans ((mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ T^4)).trans_eq (by ring))
  exact h₁.1.trans ((mul_le_mul_of_nonneg_left h₂.2 (by positivity : 0 ≤ T^4)).trans_eq (by ring))
set_option maxHeartbeats 1600000 in
theorem uncommon_all (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : d.Qualified P b T S) (hx : ∀ z ∈ S, d.Good P T z)
    (hy : ∀ z ∈ S, d.Good P T (backwards z))
    (hopp : ∀ z ∈ S, d.Good P T (opposite z))
    (hbad : ∀ z ∈ S, ¬d.Frequent P T z.1) :
    (S.card:ℝ)*T ≤ 16 * b^3 * C * L P.card * P.card^3 := by
  let G := S.image ofPair
  have h := image_scale (hs.subset.trans (comparisons_mono (offDiag_mono hd) _))
  have hb' : 0 < b := by linarith
  have hu : ∀ g ∈ G, ‖g.u‖ = 1 := fun g hg => (h g hg).1
  apply le_trans (b := (S.card:ℝ)*T^2)
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  apply le_trans (b := b^3 * (∑ g ∈ G, mass P g ^ 2))
  · have hG : Set.MapsTo ofPair (↑S : Set Comparison) (↑G : Set Motion) :=
      fun _ hz => mem_image_of_mem _ hz
    rw [card_eq_sum_card_fiberwise hG,Nat.cast_sum,sum_mul,mul_sum]
    apply sum_le_sum
    intro g hg
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (h g hg).2
    have hv : d.Valence b g := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
      exact (hs.ready z hz).1
    refine uncommon_one ht hb hn hd ((filter_subset _ _).trans hs.subset) hk hv
      (fun _ hz => (mem_filter.mp hz).2) (hs.lists g)
      (fun _ hz => hx _ (mem_filter.mp hz).1) (fun _ hz => hy _ (mem_filter.mp hz).1)
      (fun _ hz => hopp _ (mem_filter.mp hz).1) ?_
    intro z hz hp
    have hz' := (mem_filter.mp hz).1
    exact hbad _ hz' (frequent_of_regular ht hd (hs.subset hz') (hy _ hz') (hopp _ hz') hp)
  exact (mul_le_mul_of_nonneg_left (hC.second hc hu (fun _ hg => (h _ hg).2))
    (by positivity : 0 ≤ b^3)).trans_eq (by ring)
set_option maxHeartbeats 1600000 in
theorem comparison_cost (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : d.Qualified P b T S) (hbad : ∀ z ∈ S, ¬d.Frequent P T z.1) :
    (S.card:ℝ)*T ≤ 304 * b^3 * C * L P.card * P.card^3 := by
  let A := S.filter fun z => ¬d.Good P T z
  let B := S.filter fun z => ¬d.Good P T (backwards z)
  let D := S.filter fun z => ¬d.Good P T (opposite z)
  let E := S.filter fun z => d.Good P T z ∧ d.Good P T (backwards z) ∧ d.Good P T (opposite z)
  have hE := uncommon_all hC hc ht hb hn hd (hs.mono (show E ⊆ S from filter_subset _ _))
    (fun _ hz => (mem_filter.mp hz).2.1) (fun _ hz => (mem_filter.mp hz).2.2.1)
    (fun _ hz => (mem_filter.mp hz).2.2.2) (fun _ hz => hbad _ (mem_filter.mp hz).1)
  let R := 96 * b * C * L P.card * P.card^3
  have hA : (A.card:ℝ)*T ≤ R :=
    rejected hC hc ht hb hn hd ((filter_subset _ _).trans hs.subset)
      (fun _ hz => hs.ready _ (mem_filter.mp hz).1) (fun _ hz => (mem_filter.mp hz).2)
  have hB : (B.card:ℝ)*T ≤ R := by
    rw [← card_image_of_injective B backwards_injective]
    apply rejected hC hc ht hb hn hd
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact backwards_mem (hs.subset (mem_filter.mp hw).1)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      have h := (mem_filter.mp hw).1
      rw [backwards_motion (hs.subset h)]
      exact hs.ready _ h
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hw).2
  have hD : (D.card:ℝ)*T ≤ R := by
    rw [← card_image_of_injective D opposite_injective]
    apply rejected hC hc ht hb hn hd
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact opposite_mem (hs.subset (mem_filter.mp hw).1)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact hs.rev _ (mem_filter.mp hw).1
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hw).2
  have hcov : S ⊆ (A ∪ B) ∪ (D ∪ E) := by
    intro z hz
    simp only [A,B,D,E,mem_union,mem_filter,hz,true_and]
    tauto
  have hc' := ((card_le_card hcov).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le A B) (card_union_le D E))
  have ht' : 0 < T := by linarith
  have hl := log_scale_nonneg P.card
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc') ht'.le
  push_cast at hh
  have hq : b ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hb (n:=2)) (by linarith : 0 ≤ b)]
  unfold R at hA hB hD
  linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ C*L P.card*P.card^3 by positivity)]
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
variable [Add ι]
-- Retention
def poor (P : Finset ℂ) (T : ℝ) :=
  (d.U ×ˢ d.U).filter fun p => ¬ d.Frequent P T p
def neighbors (P : Finset ℂ) (T : ℝ) (x : ℂ) :=
  d.U.filter fun y => d.Frequent P T (x,y)
def retain (P : Finset ℂ) (T : ℝ) :=
  d.U.filter fun x => 3 * d.U.card ≤ 4 * (d.neighbors P T x).card
theorem retain_sub (P : Finset ℂ) (T : ℝ) : d.retain P T ⊆ d.U := filter_subset _ _
theorem poor_sum (P : Finset ℂ) (T : ℝ) :
    (d.poor P T).card = ∑ x ∈ d.U, (d.U.card - (d.neighbors P T x).card) := by
  have hf : Set.MapsTo (@Prod.fst ℂ ℂ) (↑(d.poor P T) : Set Segment) (↑d.U : Set ℂ) := by
    intro p hp
    have hp' : p ∈ d.poor P T := hp
    exact (mem_product.mp (mem_filter.mp hp').1).1
  rw [card_eq_sum_card_fiberwise hf]
  apply sum_congr rfl
  intro x hx
  have he : (d.poor P T).filter (fun a => a.1 = x) =
      ({x} : Finset ℂ) ×ˢ d.U.filter (fun y => ¬ d.Frequent P T (x,y)) := by
    ext ⟨u,v⟩
    simp only [mem_filter,poor,mem_product,mem_singleton]
    grind
  rw [he,card_product,card_singleton,one_mul]
  unfold neighbors
  have h := card_filter_add_card_filter_not (s:=d.U) (fun y => d.Frequent P T (x,y))
  omega
theorem retention_loss (P : Finset ℂ) (T : ℝ) :
    (d.U \ d.retain P T).card * d.U.card ≤ 4 * (d.poor P T).card := by
  rw [poor_sum,mul_sum,← smul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show d.U \ d.retain P T ⊆ d.U from sdiff_subset) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro x hx
  obtain ⟨hu,hh⟩ := mem_sdiff.mp hx
  have hn : ¬ 3 * d.U.card ≤ 4 * (d.neighbors P T x).card :=
    fun h => hh (mem_filter.mpr ⟨hu,h⟩)
  omega
theorem retain_fiber (P : Finset ℂ) (T : ℝ) (i : ι)
    (hi : i ∈ (d.retain P T).image d.X) :
    (d.retain P T).filter (fun x => d.X x = i) = d.src i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  ext y
  constructor
  · intro h
    exact mem_filter.mpr ⟨d.retain_sub P T (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  intro h
  obtain ⟨hy,hxy⟩ := mem_filter.mp h
  have he : d.neighbors P T y = d.neighbors P T x := by
    ext z
    rw [neighbors,neighbors,mem_filter,mem_filter]
    simp only [Frequent,Popular,total,hxy]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,he.symm ▸ (mem_filter.mp hx).2⟩, hxy⟩
theorem retain_sum (P : Finset ℂ) (T : ℝ) :
    ∑ i ∈ (d.retain P T).image d.X, d.sizeX i = ((d.retain P T).card:ℝ) := by
  apply Eq.trans _ (freq_sum (f:=d.X) (fun _ h => mem_image_of_mem _ h))
  apply sum_congr rfl
  intro i hi
  rw [freq,retain_fiber _ _ _ _ hi]
  rfl
variable {d}
theorem common_card {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.retain P T) :
    d.U.card ≤ 2 * (d.neighbors P T x ∩ d.neighbors P T y).card := by
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have h := card_inter_add_card_union (d.neighbors P T x) (d.neighbors P T y)
  have he : d.neighbors P T x ∪ d.neighbors P T y ⊆ d.U :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hu := card_le_card he
  omega
theorem retained_ratio {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.retain P T) :
    d.sizeX (d.X x) ≤ T^16 * d.sizeX (d.X y) := by
  have hn := card_pos.mpr (show d.U.Nonempty from ⟨x,d.retain_sub _ _ hx⟩)
  have hc := common_card hx hy
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (d.neighbors P T x ∩ d.neighbors P T y).card by omega)
  obtain ⟨hxw,hyw⟩ := mem_inter.mp hw
  have h₁ := (mem_filter.mp hxw).2.1
  have h₂ := (mem_filter.mp hyw).2.2.1
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ T^8)).trans_eq (by ring))
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] (d : Cells ι κ)
variable [AddCommGroup ι]
open scoped Pointwise
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
-- Broad
def broad (P : Finset ℂ) (T : ℝ) := (d.retain P T).image d.X
def width (P : Finset ℂ) (T : ℝ) := ((d.broad P T).card:ℝ)
def largeSums (P : Finset ℂ) (T : ℝ) :=
  ((d.U ×ˢ d.U).image d.total).filter
    fun s => (P.card:ℝ)^2 ≤ 4*T^28*d.width P T*d.conv s
theorem width_nonneg (P : Finset ℂ) (T : ℝ) : 0 ≤ d.width P T := Nat.cast_nonneg _
variable {d}
theorem retained_upper (hd : d.U ⊆ P) {x : ℂ} (hx : x ∈ d.retain P T) :
    d.width P T * d.sizeX (d.X x) ≤ T^16 * P.card := by
  rw [width,← nsmul_eq_mul,← sum_const]
  apply le_trans (b := T^16 * ((d.retain P T).card:ℝ))
  · rw [← retain_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact retained_ratio hx hy
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card ((d.retain_sub _ _).trans hd))) (by positivity)
theorem retained_lower (hn : P.card ≤ 4*(d.retain P T).card)
    {x : ℂ} (hx : x ∈ d.retain P T) :
    (P.card:ℝ) ≤ 4*T^16*d.width P T * d.sizeX (d.X x) := by
  have he : ((d.retain P T).card:ℝ) ≤ d.width P T * (T^16 * d.sizeX (d.X x)) := by
    rw [width,← nsmul_eq_mul,← sum_const,← retain_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact retained_ratio hy hx
  have h' : (P.card:ℝ) ≤ 4*((d.retain P T).card:ℝ) := by exact_mod_cast hn
  linarith
theorem largeSums_card (hd : d.U ⊆ P) (hn : 0 < P.card) :
    ((d.largeSums P T).card:ℝ) ≤ 4*T^28*d.width P T := by
  have hw := d.width_nonneg P T
  have h₁ : (∑ s ∈ d.largeSums P T, d.conv s) ≤ (P.card:ℝ)^2 := by
    have hh : (∑ s ∈ (d.U ×ˢ d.U).image d.total, d.conv s) = (d.U.card:ℝ)^2 := by
      unfold conv
      rw [freq_sum (fun _ h => mem_image_of_mem _ h),card_product,Nat.cast_mul,sq]
    apply le_trans (b := (d.U.card:ℝ)^2)
    · rw [← hh]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => freq_nonneg ..)
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)^2 by positivity)
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*T^28*d.width P T))
  rw [mul_sum]
  exact sum_le_sum fun _ h => (mem_filter.mp h).2
theorem largeSums_mem (hn : P.card ≤ 4*(d.retain P T).card)
    {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.neighbors P T x) :
    d.X x + d.X y ∈ d.largeSums P T := by
  have hp : (P.card:ℝ)*d.sizeX (d.X x) ≤ T^12*d.conv (d.X x+d.X y) :=
    (mem_filter.mp hy).2.2.2
  have hw := d.width_nonneg P T
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(x,y),mem_product.mpr
    ⟨d.retain_sub _ _ hx,(mem_filter.mp hy).1⟩,rfl⟩,?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (retained_lower hn hx) (Nat.cast_nonneg P.card)
  have h₂ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*T^16*d.width P T by positivity)
  linarith
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] (d : Cells ι κ)
variable [AddCommGroup ι]
open scoped Pointwise
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
variable {d}
-- SmallDoubling
set_option maxHeartbeats 1600000 in
theorem common_labels (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card) (hp : 0 < P.card)
    {x y : ℂ} (hx : x ∈ d.retain P T) (hy : y ∈ d.retain P T) :
    d.width P T ≤ 4*T^24 * (((d.neighbors P T x ∩ d.neighbors P T y).image d.X).card:ℝ) := by
  let V := d.neighbors P T x ∩ d.neighbors P T y
  have hv : (P.card:ℝ) ≤ 4 * V.card := by
    have hc := common_card hx hy
    exact_mod_cast (show P.card ≤ 4 * V.card by unfold V; omega)
  have h₁ : (V.card:ℝ) * d.width P T ≤ ((V.image d.X).card : ℝ) * (T^24 * P.card) := by
    rw [← freq_sum (show ∀ z ∈ V, d.X z ∈ V.image d.X from fun _ hz => mem_image_of_mem _ hz),
      sum_mul,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have hh := (mem_filter.mp (mem_inter.mp hz).1).2.2.1
    have hs : freq V d.X (d.X z) ≤ d.sizeX (d.X z) := by
      apply Nat.cast_le.mpr
      exact card_le_card (filter_subset_filter _ (inter_subset_left.trans (filter_subset _ _)))
    calc
      _ ≤ T^8 * d.sizeX (d.X x) * d.width P T :=
        mul_le_mul_of_nonneg_right (hs.trans hh) (d.width_nonneg _ _)
      _ = T^8 * (d.width P T * d.sizeX (d.X x)) := by ring
      _ ≤ T^8 * (T^16 * P.card) := mul_le_mul_of_nonneg_left (retained_upper hd hx) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.card by positivity)
  change _ ≤ _ * (_ * ((V.image d.X).card:ℝ))
  linarith [mul_le_mul_of_nonneg_right hv (d.width_nonneg P T)]
theorem difference_reps (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card) (hp : 0 < P.card)
    (hn : P.card ≤ 4*(d.retain P T).card)
    {a : ι} (ha : a ∈ d.broad P T - d.broad P T) :
    d.width P T ≤ 4*T^24 *
      freq (d.largeSums P T ×ˢ d.largeSums P T) (fun z => z.1-z.2) a := by
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  apply (common_labels hd hu hp hx hy).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun k => (d.X x + k,d.X y + k))
  · intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨largeSums_mem hn hx h₁,largeSums_mem hn hy h₂⟩,
      add_sub_add_right_eq_sub _ _ _⟩
  intro a _ b _ e
  exact add_left_cancel (congrArg Prod.fst e)
set_option maxHeartbeats 1600000 in
theorem small_doubling (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card) (hp : 0 < P.card)
    (hn : P.card ≤ 4*(d.retain P T).card) :
    ((d.broad P T - d.broad P T).card:ℝ) ≤ 64*T^80*d.width P T := by
  let S := d.largeSums P T
  let X := d.broad P T
  let f := fun z : ι × ι => z.1-z.2
  have hs : (∑ a ∈ X-X, freq (S ×ˢ S) f a) ≤ (S.card:ℝ)^2 := by
    have hf : ∀ x ∈ S ×ˢ S, f x ∈ (X-X) ∪ (S ×ˢ S).image f :=
      fun _ hx => mem_union_right _ (mem_image_of_mem _ hx)
    apply (sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => freq_nonneg ..)).trans
    rw [freq_sum hf,card_product,Nat.cast_mul,sq]
  have hw : 0 < d.width P T := by
    have hc := card_pos.mp (show 0 < (d.retain P T).card by omega)
    exact Nat.cast_pos.mpr (card_pos.mpr (hc.image _))
  apply le_of_mul_le_mul_right _ hw
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun a ha => difference_reps hd hu hp hn ha).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (hs.trans (pow_le_pow_left₀ (by positivity)
    (largeSums_card hd hp) 2)) (by positivity : 0 ≤ 4*T^24)).trans_eq
  ring
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
-- PoorPairs
theorem poor_via_CS {P : Finset ℂ} {R : Finset Segment}
    (h : R ⊆ P.offDiag) :
    (R.card:ℝ)^2 ≤ (distinctDistances P : ℝ) * (comparisons R lengthOf).card := by
  have hc := comparisons_cs (S:=R) (f:=lengthOf) (B:=distanceSet P)
    (fun _ hx => mem_image_of_mem (fun p => dist p.1 p.2) (h hx))
  exact_mod_cast hc
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
variable [Add ι]
def restricted (P : Finset ℂ) (T : ℝ) (E : Finset Segment) :=
  (d.U.offDiag \ E).filter fun p => ¬d.Frequent P T p
omit [DecidableEq κ] in
theorem poor_sub (P : Finset ℂ) (T : ℝ) (E : Finset Segment) :
    (d.poor P T).card ≤ d.U.card + E.card + (d.restricted P T E).card := by
  apply le_trans (b := ((d.U.diag ∪ E) ∪ d.restricted P T E).card)
  · apply card_le_card
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    rw [← diag_union_offDiag] at h
    by_cases h' : p ∈ E
    · exact mem_union_left _ (mem_union_right _ h')
    rcases mem_union.mp h with he|he
    · exact mem_union_left _ (mem_union_left _ he)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,h'⟩,hh⟩)
  apply (card_union_le _ _).trans
  have he := card_union_le d.U.diag E
  rw [diag_card] at he
  exact Nat.add_le_add_right he _
structure Cover (P : Finset ℂ) (b T : ℝ) (E : Finset Segment) (B N : ℝ) : Prop where
  witness : ∃ (J : Finset (ℂ → κ)) (A : (ℂ → κ) → Finset Comparison)
      (F : Finset Comparison), (J.card:ℝ) ≤ B ∧ (F.card:ℝ) ≤ N ∧
      (∀ y ∈ J, (Cells.mk d.U d.X y).Qualified P b T (A y)) ∧
      comparisons (d.U.offDiag \ E) lengthOf ⊆ F ∪ J.biUnion A
variable {d} {E : Finset Segment} {B N : ℝ}
set_option maxHeartbeats 1600000 in
theorem Cover.estimate (h : d.Cover P b T E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) :
    ((comparisons (d.restricted P T E) lengthOf).card : ℝ) * T ≤
      N * T + B * (304 * b^3 * C * L P.card * P.card^3) := by
  obtain ⟨J,A,F,hJ,hF,hA,hcov⟩ := h.witness
  let S := comparisons (d.restricted P T E) lengthOf
  let R := fun y => A y ∩ S
  have hsub : S ⊆ F ∪ J.biUnion R := by
    intro z hz
    have h' := hcov (comparisons_mono (filter_subset _ _) _ hz)
    rcases mem_union.mp h' with h|h
    · exact mem_union_left _ h
    obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hz',hz⟩⟩)
  have he := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  have ht' : 0 < T := by linarith
  have he' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he) ht'.le
  push_cast at he'
  apply he'.trans
  rw [add_mul,sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right hF ht'.le)
  have hl := log_scale_nonneg P.card
  have hb' : 0 < b := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hJ (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  apply comparison_cost (d:=Cells.mk d.U d.X y) (S:=R y) hC hc ht hb hn hd
    ((hA y hy).mono inter_subset_left)
  intro z hz
  have hmem : z ∈ S := (mem_inter.mp hz).2
  exact (mem_filter.mp (mem_comparisons.mp hmem).1).2
theorem Cover.poor_le (h : d.Cover P b T E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) :
    ((d.poor P T).card : ℝ) ≤ P.card + (E.card:ℝ) +
      Real.sqrt ((distinctDistances P:ℝ) * (N + B * (304 * b^3 * C * L P.card * P.card^3) / T)) := by
  have he := h.estimate hC hc ht hb hn hd
  have ht' : 0 < T := by linarith
  have hsub : d.restricted P T E ⊆ P.offDiag :=
    (filter_subset _ _).trans (sdiff_subset.trans (offDiag_mono hd))
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (d.poor_sub P T E)
  push_cast at hp
  apply hp.trans
  apply add_le_add (add_le_add_left (Nat.cast_le.mpr (card_le_card hd)) _)
  apply Real.le_sqrt_of_sq_le
  apply (poor_via_CS hsub).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sub_le_iff_le_add',le_div_iff₀ ht']
  linarith
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]
-- GridLabels
structure Axes (V ι : Type*) [NormedAddCommGroup V] where
  coord : ι → (V →+ ℝ)
  proj : ∀ i x, |coord i x| ≤ ‖x‖
  norm : ∀ x r, 0 ≤ r → (∀ i, |coord i x| ≤ r) → ‖x‖ ≤ 2*r
namespace Axes
variable (e : Axes V ι)
def plane : Axes ℂ Bool where
  coord i := if i then Complex.reCLM.toLinearMap.toAddMonoidHom
             else Complex.imCLM.toLinearMap.toAddMonoidHom
  proj i x := by cases i <;> first | exact Complex.abs_im_le_norm x | exact Complex.abs_re_le_norm x
  norm x r _ h := by
    have hr : |x.re| ≤ r := h true
    have hi : |x.im| ≤ r := h false
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
def cell (x : V) : ι → ℤ := fun i => ⌊e.coord i x⌋
omit [DecidableEq ι] [Fintype ι] in
theorem near {x y : V} (h : e.cell x = e.cell y) : ‖x-y‖ ≤ 2 := by
  apply (e.norm _ 1 zero_le_one ?_).trans_eq (mul_one _)
  intro i
  rw [map_sub,abs_le]
  have he : ⌊e.coord i x⌋ = ⌊e.coord i y⌋ := congrFun h i
  have h₁ := Int.lt_floor_add_one (e.coord i x)
  have h₂ := Int.floor_le (e.coord i x)
  rw [he] at h₁ h₂
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y)]
omit [DecidableEq ι] [Fintype ι] in
theorem gap (x y : V) (i : ι) : |((e.cell x i - e.cell y i:ℤ):ℝ)| ≤ ‖x-y‖ + 1 := by
  have ht := e.proj i (x-y)
  rw [map_sub,abs_le] at ht
  rw [Int.cast_sub,abs_le]
  unfold cell
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y),
    Int.lt_floor_add_one (e.coord i x),Int.floor_le (e.coord i x)]
omit [DecidableEq ι] [Fintype ι] in
theorem sum_gap (x y z t : V) (i : ι) :
    |(((e.cell x+e.cell y) i - (e.cell z+e.cell t) i:ℤ):ℝ)| ≤ ‖x+y-(z+t)‖ + 2 := by
  have ht := e.proj i (x+y-(z+t))
  rw [map_sub,map_add,map_add,abs_le] at ht
  simp only [Int.cast_sub,Pi.add_apply,Int.cast_add,abs_le,cell]
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y),
    Int.lt_floor_add_one (e.coord i x),Int.floor_le (e.coord i x),
    Int.lt_floor_add_one (e.coord i z),Int.floor_le (e.coord i z),
    Int.lt_floor_add_one (e.coord i t),Int.floor_le (e.coord i t)]
end Axes
def gridCount (ι : Type*) [Fintype ι] (m : ℕ) : ℝ := (2*(m:ℝ)+1)^(Fintype.card ι)
theorem gridCount_one (ι : Type*) [Fintype ι] (m : ℕ) : 1 ≤ gridCount ι m :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m])
theorem grid_card {A : Finset (ι → ℤ)} {m : ℕ}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |((x i - y i:ℤ):ℝ)| ≤ m) :
    (A.card:ℝ) ≤ gridCount ι m := by
  rcases eq_empty_or_nonempty A with he | ⟨y,hy⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact zero_le_one.trans (gridCount_one _ _)
  let I := fun i => Icc (y i - (m:ℤ)) (y i + m)
  have hs : A ⊆ Fintype.piFinset I := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have he : |x i-y i| ≤ (m:ℤ) := by exact_mod_cast h x hx y hy i
    have := abs_le.mp he
    apply mem_Icc.mpr
    omega
  have hc (i) : (I i).card = 2*m+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  apply (Nat.cast_le.mpr (card_le_card hs)).trans_eq
  rw [Fintype.card_piFinset]
  simp only [hc,prod_const,card_univ,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rfl
end Erdos89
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
open scoped Classical
namespace Erdos89.Motion
variable {ι : Type*} [DecidableEq ι] {C H δ D : ℝ}
    {P : Finset ℂ} {G : Finset Motion} {E : Finset Segment} {g : Motion}
-- Partition
def loadPart (P : Finset ℂ) (H : ℝ) (E : Finset Segment) :=
  Real.sqrt E.card + 2*(P.card/H)
def largePart (P : Finset ℂ) (H : ℝ) (E : Finset Segment) (g : Motion) :=
  if H ≤ pop E g then pop E g ^ 2 / loadPart P H E else 0
theorem load_pos (hp : 0 < P.card) (hH : 2 ≤ H) (E : Finset Segment) :
    0 < loadPart P H E := by
  have h : 0 < H := by linarith
  unfold loadPart
  positivity
theorem SparseCount.large_bound (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hp : 0 < P.card)
    (hg : ∀ g ∈ G, Middle P H g) (he : E ⊆ P ×ˢ P) :
    ∑ g ∈ G, largePart P H E g ≤ 16*C*L P.card * E.card := by
  unfold largePart
  rw [← sum_filter,← sum_div,div_le_iff₀ (load_pos hp hH E)]
  exact (hC.middle_high hc hH (fun _ hx => hg _ (mem_filter.mp hx).1) he
    (fun _ hx => (mem_filter.mp hx).2)).trans_eq (by unfold loadPart; ring)
theorem low_load (hH : 2 ≤ H) (hp : 0 < P.card) (hg : Middle P H g) (h : pop E g < H) :
    pop E g * P.card ≤ loadPart P H E * mass P g := by
  have h₁ : 0 < H := by linarith
  calc
    _ ≤ H * P.card := mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg _)
    _ = (P.card/H) * H^2 := by field_simp
    _ ≤ _ := mul_le_mul (by unfold loadPart; linarith [Real.sqrt_nonneg (E.card:ℝ),
      show 0 ≤ (P.card:ℝ)/H by positivity]) hg.2.1 (sq_nonneg _) (load_pos hp hH _).le
set_option maxHeartbeats 1600000 in
theorem part_moment {I J : Finset ι} (A : ι → Finset Segment)
    (hH : 2 ≤ H) (hp : 0 < P.card) (hg : Middle P H g)
    (hs : I ⊆ J)
    (hb : ∑ i ∈ I, loadPart P H (A i) ≤ D*P.card) (hd : 0 ≤ D) :
    (∑ i ∈ I, pop (A i) g)^2 ≤
      2*(D*mass P g)^2 + 2*(D*P.card)*∑ i ∈ J, largePart P H (A i) g := by
  let R := I.filter fun i => H ≤ pop (A i) g
  let S := I.filter fun i => ¬ H ≤ pop (A i) g
  have hw : ∀ B ⊆ I, ∑ i ∈ B, loadPart P H (A i) ≤ D*P.card := by
    intro B h
    exact (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (load_pos hp hH _).le)).trans hb
  have hl : ∑ i ∈ S, pop (A i) g ≤ D*mass P g := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
    rw [sum_mul]
    apply (sum_le_sum fun _ hi => low_load hH hp hg (lt_of_not_ge (mem_filter.mp hi).2)).trans
    rw [← sum_mul,mul_right_comm D]
    exact mul_le_mul_of_nonneg_right (hw S (filter_subset _ _)) (mass_nonneg ..)
  have hn (i) : 0 ≤ largePart P H (A i) g := by
    unfold largePart
    split
    · exact div_nonneg (sq_nonneg _) (load_pos hp hH _).le
    exact le_rfl
  have hu : (∑ i ∈ R, pop (A i) g)^2 ≤ (D*P.card)*∑ i ∈ J, largePart P H (A i) g := by
    rcases eq_empty_or_nonempty R with he|he
    · rw [he,sum_empty,zero_pow (by decide)]
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ => hn i)
    have h₁ := sq_sum_div_le_sum_sq_div R (fun i => pop (A i) g)
      (g:=fun i => loadPart P H (A i)) (fun _ _ => load_pos hp hH _)
    have h₂ : 0 < ∑ i ∈ R, loadPart P H (A i) :=
      sum_pos (fun _ _ => load_pos hp hH _) he
    apply ((div_le_iff₀ h₂).mp h₁).trans
    rw [mul_comm]
    apply mul_le_mul (hw R (filter_subset _ _)) _ _
      (mul_nonneg hd (Nat.cast_nonneg _))
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg ((show R ⊆ I from filter_subset _ _).trans hs)
        (fun i _ _ => hn i))
      exact sum_le_sum fun i hi => by rw [largePart,if_pos (mem_filter.mp hi).2]
    exact sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (load_pos hp hH _).le
  rw [← sum_filter_add_sum_filter_not I (fun i => H ≤ pop (A i) g)]
  change ((∑ i ∈ R, pop (A i) g) + ∑ i ∈ S, pop (A i) g)^2 ≤ _
  have hl' := pow_le_pow_left₀ (sum_nonneg (s:=S) (fun i _ => pop_nonneg (A i) g)) hl 2
  linarith [sq_nonneg ((∑ i ∈ R, pop (A i) g) - ∑ i ∈ S, pop (A i) g)]
def part (E : Finset Segment) (f : Segment → ι) (i : ι) := E.filter fun x => f x = i
theorem pop_decomp (E : Finset Segment) (f : Segment → ι) (g : Motion) :
    pop E g = ∑ i ∈ (matchesOf E g).image f, pop (part E f i) g := by
  have hh (i) : matchesOf (part E f i) g = (matchesOf E g).filter fun x => f x = i := by
    ext x
    simp [part,mem_matchesOf,and_assoc,and_left_comm,and_comm]
  simp_rw [pop,hh]
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx)]
set_option maxHeartbeats 1600000 in
theorem SparseCount.partition (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hp : 0 < P.card)
    (hg : ∀ g ∈ G, Middle P H g) (he : E ⊆ P ×ˢ P)
    (f : Segment → ι) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (hb : ∀ g ∈ G, ∑ i ∈ (matchesOf E g).image f, loadPart P H (part E f i) ≤ D*P.card) :
    ∑ g ∈ G, pop E g ^ 2 ≤ 64*D*C*L P.card*P.card^3 := by
  let J := E.image f
  have hh (g) (h : g ∈ G) : pop E g ^ 2 ≤ 2*(D*mass P g)^2 +
      2*(D*P.card)*∑ i ∈ J, largePart P H (part E f i) g := by
    rw [pop_decomp E f]
    exact part_moment _ hH hp (hg _ h) (image_mono f (filter_subset _ _)) (hb _ h) hd
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm (s:=G) (t:=J)]
  have hq := hC.second hc (fun g h => (hg g h).unit)
    (fun g h => (show 2 ≤ H^2 by nlinarith).trans (hg g h).2.1)
  have hl := log_scale_nonneg P.card
  have hs : (∑ i ∈ J, ∑ g ∈ G, largePart P H (part E f i) g) ≤
      16*C*L P.card * (P.card:ℝ)^2 := by
    apply (sum_le_sum fun i _ => hC.large_bound hc hH hp hg
      (show part E f i ⊆ P ×ˢ P from (filter_subset _ _).trans he)).trans
    rw [← mul_sum,← Nat.cast_sum]
    unfold part
    rw [← card_eq_sum_card_fiberwise (show ∀ a ∈ E, f a ∈ J from fun _ hx => mem_image_of_mem _ hx)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (card_le_card he).trans_eq (by rw [card_product,sq])
  simp_rw [mul_pow D,← mul_sum]
  have hu := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(D*P.card) by positivity)
  have hv := mul_le_mul (show D^2 ≤ D by nlinarith) hq
    (sum_nonneg (fun _ _ => sq_nonneg _)) hd
  linarith
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
variable {ι : Type*} [DecidableEq ι] {C H δ D : ℝ}
    {P : Finset ℂ} {G : Finset Motion} {E : Finset Segment} {g : Motion}
omit [DecidableEq ι] in
-- ManyMarks
theorem enumerate_marks [Nonempty ι] {m : ℕ} (I : Finset ι) (hi : I.card ≤ m) :
    ∃ f : Fin m → ι, ∀ i ∈ I, ∃ j, f j = i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin m) by simpa)
  by_cases hn : I.Nonempty
  · have : Nonempty I := hn.to_subtype
    exact ⟨fun j => (Function.invFun e j).val,fun i h =>
      ⟨e ⟨i,h⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨i,h⟩)⟩⟩
  exact ⟨fun _ => Classical.arbitrary _,fun i h => (hn ⟨i,h⟩).elim⟩
variable {S : Finset Comparison}
def seen (S : Finset Comparison) (f : Segment → ι) (g : Motion) :=
  (S.filter fun x => ofPair x = g).image (f ∘ left)
set_option maxHeartbeats 1600000 in
theorem SparseCount.many_marks [Nonempty ι] (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hs : S ⊆ all P) (hg : ∀ z ∈ S, Middle P H (ofPair z))
    (f : Segment → ι) {m : ℕ} (hm : ∀ g, (seen S f g).card ≤ m)
    (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ)
    (he : ∀ x ∈ S, ((part (P ×ˢ P) f (f (left x))).card:ℝ) ≤ (δ^2*P.card)^2) :
    (S.card:ℝ) ≤ m * (32*δ*C*P.card^3*L P.card) := by
  choose F hF using fun g => enumerate_marks (seen S f g) (hm g)
  let R := fun j => S.filter fun x => F (ofPair x) j = f (left x)
  let E := part (P ×ˢ P) f
  let I := S.image (f ∘ left)
  have hi : ∑ i ∈ I, (E i).card ≤ P.card^2 := by
    have hh : I ⊆ (P ×ˢ P).image f := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem f (mem_matchesOf.mp (left_mem (hs hx))).1
    apply (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.zero_le _)).trans
    unfold E part
    rw [← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem _ hx),card_product,sq]
  have hr (j : Fin m) : ((R j).card:ℝ) ≤ 32*δ*C*P.card^3*L P.card := by
    refine hC.marked hc hH ((filter_subset _ _).trans hs) (fun _ hx => hg _ (mem_filter.mp hx).1)
      E (fun _ _ => filter_subset _ _) (fun g => F g j) ?_ hi hd hd' ?_
    · intro x hx
      obtain ⟨hx',h⟩ := mem_filter.mp hx
      rw [h]
      exact ⟨mem_image_of_mem (f ∘ left) hx',mem_filter.mpr
        ⟨(mem_matchesOf.mp (left_mem (hs hx'))).1,rfl⟩⟩
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact he _ hx
  have ht : S ⊆ univ.biUnion R := by
    intro x hx
    have hi : f (left x) ∈ seen S f (ofPair x) :=
      mem_image_of_mem (f ∘ left) (mem_filter.mpr ⟨hx,rfl⟩)
    obtain ⟨j,hj⟩ := hF _ _ hi
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,hj⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card ht).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}
-- Net
def ball (P : Finset ℂ) (z : ℂ → ℂ) (x : ℂ) (r : ℝ) :=
  P.filter fun y => dist (z x) (z y) ≤ r
set_option maxHeartbeats 1600000 in
theorem quantile {α : Type*} (A : Finset α) (f : α → ℝ)
    {u : ℝ} (hp : 0 < u) (ha : u ≤ A.card) :
    ∃ x ∈ A, u ≤ ((A.filter fun y => f y ≤ f x).card:ℝ) ∧
      ((A.filter fun y => f y < f x).card:ℝ) < u := by
  have hn := card_pos.mp (Nat.cast_pos.mp (hp.trans_le ha))
  let B := A.filter fun x => u ≤ ((A.filter fun y => f y ≤ f x).card:ℝ)
  have hb : B.Nonempty := by
    obtain ⟨x,hx,hm⟩ := exists_max_image A f hn
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
    rwa [filter_true_of_mem hm]
  obtain ⟨x,hx,hm⟩ := exists_min_image B f hb
  obtain ⟨hx',hu⟩ := mem_filter.mp hx
  refine ⟨x,hx',hu,?_⟩
  by_contra! hs
  obtain ⟨y,hy,ht⟩ := exists_max_image _ f (card_pos.mp (Nat.cast_pos.mp (hp.trans_le hs)))
  obtain ⟨hy',hxy⟩ := mem_filter.mp hy
  refine hxy.not_ge (hm _ (mem_filter.mpr ⟨hy',hs.trans (Nat.cast_le.mpr (card_le_card ?_))⟩))
  exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,ht a ha⟩
structure Radii (P : Finset ℂ) (z : ℂ → ℂ) (ρ : ℝ) (r : ℂ → ℝ) : Prop where
  pos : ∀ x ∈ P, 0 ≤ r x
  large : ∀ x ∈ P, ρ * P.card ≤ ((ball P z x (r x)).card:ℝ)
  small : ∀ x ∈ P, ((P.filter fun y => dist (z x) (z y) < r x).card:ℝ) ≤ ρ * P.card
theorem get_radii (z : ℂ → ℂ) (hp : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ r, Radii P z ρ r := by
  have h (x) := quantile P (fun y => dist (z x) (z y)) (show 0 < ρ * P.card by positivity)
    (mul_le_of_le_one_left (Nat.cast_nonneg _) hr')
  choose f hf using h
  exact ⟨fun x => dist (z x) (z (f x)),fun _ _ => dist_nonneg,
    fun x _ => (hf x).2.1,fun x _ => (hf x).2.2.le⟩
variable {r : ℂ → ℝ}
set_option maxHeartbeats 1600000 in
theorem Radii.pack (h : Radii P z ρ r) (S : Finset ℂ) (hs : S ⊆ P)
    (R : Finset ℂ) (hb : ∀ x ∈ S, ball P z x (r x) ⊆ R) :
    ∃ A ⊆ S, (A.card:ℝ) * (ρ * P.card) ≤ R.card ∧
      ∀ y ∈ S, ∃ x ∈ A, dist (z x) (z y) ≤ 2 * r y := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with h₀|hn
    · exact ⟨∅,empty_subset _,by simp,by simp [h₀]⟩
    obtain ⟨x,hx,hm⟩ := exists_min_image S r hn
    let D := ball P z x (r x)
    let T := S.filter fun y => 2 * r y < dist (z x) (z y)
    have ht : T ⊆ S := filter_subset _ _
    have hx' : x ∉ T := by
      intro he
      have hh := (mem_filter.mp he).2
      rw [dist_self] at hh
      linarith [h.pos x (hs hx)]
    have ht' : T ⊂ S := ⟨ht,fun he => hx' (he hx)⟩
    have hs' : ∀ y ∈ T, ball P z y (r y) ⊆ R \ D := by
      intro y hy t ht'
      refine mem_sdiff.mpr ⟨hb y (ht hy) ht',?_⟩
      intro he
      have hh := (mem_filter.mp hy).2
      linarith [dist_triangle_right (z x) (z y) (z t),(mem_filter.mp he).2,
        (mem_filter.mp ht').2,hm y (ht hy)]
    obtain ⟨A,ha,hc,hh⟩ := ih T ht' (ht.trans hs) _ hs'
    refine ⟨insert x A,insert_subset hx (ha.trans ht),?_,?_⟩
    · rw [card_insert_of_notMem (fun hx => hx' (ha hx)),Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      apply (add_le_add hc (h.large _ (hs hx))).trans_eq
      rw [← Nat.cast_add,card_sdiff_add_card_eq_card (hb x hx)]
    intro y hy
    by_cases he : y ∈ T
    · obtain ⟨a,ha,hb⟩ := hh y he
      exact ⟨a,mem_insert_of_mem ha,hb⟩
    exact ⟨x,mem_insert_self _ _,le_of_not_gt (fun hu => he (mem_filter.mpr ⟨hy,hu⟩))⟩
theorem Radii.net (h : Radii P z ρ r) (hp : 0 < P.card) :
    ∃ A ⊆ P, (A.card:ℝ)*ρ ≤ 1 ∧ ∀ y ∈ P, ∃ x ∈ A, dist (z x) (z y) ≤ 2*r y := by
  obtain ⟨A,ha,hc,hh⟩ := h.pack P Subset.rfl P (fun x _ => filter_subset _ _)
  refine ⟨A,ha,?_,hh⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  rw [mul_assoc,one_mul]
  exact hc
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
-- LightBins
def length (z : ℂ → ℂ) (p : Segment) := dist (z p.1) (z p.2)
def bin (x : ℝ) : ℤ := ⌊log x⌋
theorem bin_near {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : x ≤ 8*y) (h₂ : y ≤ 8*x) : |bin x - bin y| ≤ 9 := by
  have hh : log 8 ≤ 8 := log_le_self (by norm_num)
  have h₃ := log_le_log hx h₁
  have h₄ := log_le_log hy h₂
  rw [log_mul (by norm_num) hy.ne'] at h₃
  rw [log_mul (by norm_num) hx.ne'] at h₄
  suffices |((⌊log x⌋ - ⌊log y⌋:ℤ):ℝ)| ≤ 9 by exact_mod_cast this
  rw [Int.cast_sub,abs_le]
  constructor <;> linarith [Int.floor_le (log x),Int.lt_floor_add_one (log x),
    Int.floor_le (log y),Int.lt_floor_add_one (log y)]
theorem bin_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |bin (x*y) - bin x - bin y| ≤ 2 := by
  suffices |((⌊log (x*y)⌋ - ⌊log x⌋ - ⌊log y⌋:ℤ):ℝ)| ≤ 2 by exact_mod_cast this
  rw [log_mul hx.ne' hy.ne',Int.cast_sub,Int.cast_sub,abs_le]
  constructor <;> linarith [Int.floor_le (log x),Int.lt_floor_add_one (log x),
    Int.floor_le (log y),Int.lt_floor_add_one (log y),
    Int.floor_le (log x+log y),Int.lt_floor_add_one (log x+log y)]
def Light (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) (x : ℂ) :=
  freq P f (f x) ≤ δ^4 * P.card
def heavy (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) :=
  (P.image f).filter fun i => δ^4 * P.card < freq P f i
theorem heavy_card (hp : 0 < P.card) (f : ℂ → ℤ) (δ : ℝ) :
    ((heavy P f δ).card:ℝ) * δ^4 ≤ 1 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.card by positivity)
  rw [mul_assoc,one_mul,← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => freq_nonneg ..)).trans_eq
    (freq_sum (fun _ h => mem_image_of_mem _ h))
def lightPairs (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) :=
  (P ×ˢ P).filter fun p => Light P f δ p.1
def mark (f : ℂ → ℤ) (p : Segment) : ℤ := f p.2 - f p.1
def slice (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) (i : ℤ) :=
  (lightPairs P f δ).filter fun p => mark f p = i
set_option maxHeartbeats 1600000 in
theorem slice_card (P : Finset ℂ) (f : ℂ → ℤ) (δ : ℝ) (i : ℤ) :
    ((slice P f δ i).card:ℝ) ≤ (δ^2*P.card)^2 := by
  let E := slice P f δ i
  have hs (x) (hx : x ∈ E) := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have hh (y) : (((E.filter fun p => p.2 = y).card):ℝ) ≤ δ^4*P.card := by
    rcases eq_empty_or_nonempty (E.filter fun p => p.2 = y) with he|⟨p,hp⟩
    · rw [he,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hp',hpy⟩ := mem_filter.mp hp
    have hl : Light P f δ p.1 := (mem_filter.mp (mem_filter.mp hp').1).2
    apply le_trans _ hl
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro a ha
      obtain ⟨ha',hay⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨(hs _ ha').1,?_⟩
      have he := (mem_filter.mp ha').2.trans (mem_filter.mp hp').2.symm
      unfold mark at he
      rw [hay,hpy] at he
      exact sub_right_injective he
    intro a ha b hb hab
    exact Prod.ext hab ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  rw [card_eq_sum_card_fiberwise (s:=E) (t:=P) (f:=Prod.snd) (fun x hx => (hs x hx).2),Nat.cast_sum]
  apply (sum_le_sum (fun y _ => hh y)).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring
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
-- LightPairs
structure Coordinate (P : Finset ℂ) where
  val : ℂ → ℂ
  inj : Set.InjOn val (P : Set ℂ)
  slope : Motion → ℂ
  rel : ∀ g, ∀ x ∈ matchesOf (P ×ˢ P) g, ∀ y ∈ matchesOf (P ×ˢ P) g,
    val x.2 - val y.2 = slope g * (val x.1 - val y.1)
variable {a : Coordinate P} {x : Comparison} {S : Finset Comparison} {f : ℂ → ℤ}
theorem Coordinate.positive (a : Coordinate P) {p : Segment} (hp : p ∈ P.offDiag) :
    0 < length a.val p := by
  obtain ⟨hx,hy,he⟩ := mem_offDiag.mp hp
  exact dist_pos.mpr (fun eq => he (a.inj hx hy eq))
theorem Coordinate.eq (a : Coordinate P) (hx : x ∈ all P) :
    a.val x.2.1 - a.val x.2.2 = a.slope (ofPair x) * (a.val x.1.1 - a.val x.1.2) :=
  a.rel _ _ (left_mem hx) _ (right_mem hx)
theorem Coordinate.dist (a : Coordinate P) (hx : x ∈ all P) :
    length a.val x.2 = ‖a.slope (ofPair x)‖ * length a.val x.1 := by
  rw [length,length,dist_eq_norm,dist_eq_norm,a.eq hx,norm_mul]
theorem Coordinate.nonzero (a : Coordinate P) (hx : x ∈ all P) :
    0 < ‖a.slope (ofPair x)‖ := by
  have hi := a.positive (mem_comparisons.mp hx).2.1
  rw [a.dist hx] at hi
  exact pos_of_mul_pos_left hi (dist_nonneg)
theorem Coordinate.neg (a : Coordinate P) (hx : x ∈ all P) :
    a.slope (ofPair (opposite x)) = -a.slope (ofPair x) := by
  have h' := a.positive (mem_comparisons.mp hx).1
  unfold length at h'
  apply mul_right_cancel₀ (sub_ne_zero.mpr (dist_pos.mp h'))
  rw [neg_mul,← a.eq hx,neg_sub]
  exact (a.eq (opposite_mem hx)).symm
set_option maxHeartbeats 1600000 in
theorem light_bound (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (hs : S ⊆ all P)
    (hh : ∀ x ∈ S, Middle P H (ofPair x))
    (hl : ∀ x ∈ S, Light P f δ x.1.1)
    (j : Motion → ℤ) (hj : ∀ x ∈ S, mark f (left x) = j (ofPair x)) :
    (S.card:ℝ) ≤ 32 * δ*C*P.card^3*L P.card := by
  let I := (lightPairs P f δ).image (mark f)
  have h (x) (hx : x ∈ S) : left x ∈ lightPairs P f δ :=
    mem_filter.mpr ⟨(mem_matchesOf.mp (left_mem (hs hx))).1,hl x hx⟩
  apply hC.marked hc hH hs hh (I:=I) (slice P f δ)
    (fun _ _ => (filter_subset _ _).trans (filter_subset _ _)) j ?_ ?_ hd hd'
    (fun _ _ => slice_card ..)
  · intro x hx
    exact ⟨(hj _ hx) ▸ mem_image_of_mem _ (h _ hx),mem_filter.mpr ⟨h _ hx,hj _ hx⟩⟩
  unfold slice
  have he : ∀ x ∈ lightPairs P f δ, mark f x ∈ I := fun _ hx => mem_image_of_mem _ hx
  rw [← card_eq_sum_card_fiberwise he]
  exact (card_le_card (filter_subset _ _)).trans_eq (by rw [card_product,sq])
set_option maxHeartbeats 1600000 in
theorem mark_bound (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (hs : S ⊆ all P)
    (hl : ∀ x ∈ S, Light P f δ x.1.1)
    (j : Motion → ℤ) (hj : ∀ x ∈ S, |mark f (left x) - j (ofPair x)| ≤ 20) :
    (S.card:ℝ) ≤ 64*C*P.card^3*Real.log H + 41*(32*δ*C*P.card^3*L P.card) := by
  let R := S.filter fun x => Middle P H (ofPair x)
  let F := S.filter fun x => ¬Middle P H (ofPair x)
  have he : R.card + F.card = S.card := card_filter_add_card_filter_not _
  rw [← he,add_comm,Nat.cast_add]
  refine add_le_add (hC.outside hc hH ((filter_subset _ _).trans hs)
      (fun _ hx => (mem_filter.mp hx).2)) ?_
  let I := Icc (-20:ℤ) 20
  let t := fun x => mark f (left x) - j (ofPair x)
  have ht : ∀ x ∈ R, t x ∈ I :=
    fun _ hx => mem_Icc.mpr (abs_le.mp (hj _ (mem_filter.mp hx).1))
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum]
  have hh (i : ℤ) : ((R.filter fun x => t x = i).card:ℝ) ≤ 32*δ*C*P.card^3*L P.card := by
    refine light_bound hC hc hH hd hd'
      ((filter_subset _ _).trans ((filter_subset _ _).trans hs))
      (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2)
      (fun x hx => hl _ (mem_filter.mp (mem_filter.mp hx).1).1)
      (fun g => i + j g) ?_
    exact fun _ hx => sub_eq_iff_eq_add.mp (mem_filter.mp hx).2
  apply (sum_le_sum fun i _ => hh i).trans_eq
  rw [sum_const,nsmul_eq_mul,show I.card = 41 by decide]
  norm_num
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
open scoped Pointwise
-- ScaleLists
def thin (P : Finset ℂ) (z : ℂ → ℂ) (f : ℂ → ℤ) (δ : ℝ) :=
  P.offDiag.filter fun p => Light P f δ p.1 ∧ |bin (length z p) - f p.1| ≤ 9
def short (P : Finset ℂ) (z : ℂ → ℂ) (r : ℂ → ℝ) :=
  P.offDiag.filter fun p => length z p < r p.1
def lightCost (n : ℕ) (C H δ : ℝ) :=
  64*C*n^3*Real.log H + 41*(32*δ*C*n^3*L n)
set_option maxHeartbeats 1600000 in
theorem Coordinate.thin_bound (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (f : ℂ → ℤ) :
    ((thin P a.val f δ).card:ℝ) ≤
      √((distinctDistances P:ℝ) * lightCost P.card C H δ) := by
  let A := thin P a.val f δ
  have ha : A ⊆ P.offDiag := filter_subset _ _
  apply Real.le_sqrt_of_sq_le
  apply (poor_via_CS ha).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hs := comparisons_mono ha lengthOf
  apply mark_bound hC hc hH hd hd' hs
    (fun x hx => (mem_filter.mp (mem_comparisons.mp hx).1).2.1) (fun g => bin ‖a.slope g‖)
  intro x hx
  obtain ⟨hx',hy,_⟩ := mem_comparisons.mp hx
  have h₁ := abs_le.mp (mem_filter.mp hx').2.2
  have h₂ := abs_le.mp (mem_filter.mp hy).2.2
  have h₃ := bin_mul (a.nonzero (hs hx)) (a.positive (ha hx'))
  rw [← a.dist (hs hx),abs_le] at h₃
  change |f x.2.1 - f x.1.1 - bin ‖a.slope (ofPair x)‖| ≤ 20
  rw [abs_le]
  omega
variable {r : ℂ → ℝ}
theorem Radii.short_card (h : Radii P z ρ r) :
    ((short P z r).card:ℝ) ≤ ρ * P.card^2 := by
  have hh : ∀ x ∈ short P z r, x.1 ∈ P :=
    fun _ hx => (mem_offDiag.mp (mem_filter.mp hx).1).1
  rw [card_eq_sum_card_fiberwise hh,Nat.cast_sum]
  have hb (x) (hx : x ∈ P) :
      (((short P z r).filter fun p => p.1 = x).card:ℝ) ≤ ρ*P.card := by
    apply le_trans _ (h.small x hx)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.snd
    · intro a ha
      obtain ⟨ha',rfl⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_offDiag.mp (mem_filter.mp ha').1).2.1,(mem_filter.mp ha').2⟩
    intro a ha b hb e
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) e
  apply (sum_le_sum hb).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring
def exception (P : Finset ℂ) (z : ℂ → ℂ) (r : ℂ → ℝ) (δ : ℝ) :=
  let D := short P z r ∪ thin P z (bin ∘ r) δ
  D ∪ D.image Prod.swap
theorem Coordinate.ex_card (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (h : Radii P a.val ρ r) :
    ((exception P a.val r δ).card:ℝ) ≤
      2*(ρ * P.card^2 + √((distinctDistances P:ℝ)*lightCost P.card C H δ)) := by
  let D := short P a.val r ∪ thin P a.val (bin ∘ r) δ
  have hh := (card_union_le D (D.image Prod.swap)).trans
    (Nat.add_le_add (card_union_le _ _) (card_image_le.trans (card_union_le _ _)))
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at ht
  apply ht.trans
  rw [two_mul]
  exact add_le_add (add_le_add h.short_card (a.thin_bound hC hc hH hd hd' _))
    (add_le_add h.short_card (a.thin_bound hC hc hH hd hd' _))
theorem classified {a : Coordinate P} {p : Segment}
    (h : p ∈ P.offDiag) (hs : p ∉ short P a.val r ∪ thin P a.val (bin ∘ r) δ)
    (hb : length a.val p ≤ 8*r p.1) :
    ∃ i ∈ heavy P (bin ∘ r) δ, |bin (length a.val p) - i| ≤ 9 := by
  have he : 0 < length a.val p := a.positive h
  have hl : r p.1 ≤ length a.val p :=
    le_of_not_gt (fun ht => hs (mem_union_left _ (mem_filter.mpr ⟨h,ht⟩)))
  have hh := bin_near he (by linarith : 0 < r p.1) hb (by linarith)
  refine ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_offDiag.mp h).1,?_⟩,hh⟩
  exact lt_of_not_ge fun hv => hs (mem_union_right _ (mem_filter.mpr ⟨h,hv,hh⟩))
def scaleList (A : Finset ℂ) (P : Finset ℂ) (z : ℂ → ℂ) (r : ℂ → ℝ) (δ : ℝ) :=
  (heavy P (bin ∘ r) δ ∪ (A ×ˢ A).image (bin ∘ length z)) + Icc (-9) 9
set_option maxHeartbeats 1600000 in
theorem in_scaleList {a : Coordinate P} {A : Finset ℂ}
    (hA : ∀ y ∈ P, ∃ x ∈ A, dist (a.val x) (a.val y) ≤ 2*r y)
    {p : Segment} (hp : p ∈ P.offDiag \ exception P a.val r δ) :
    bin (length a.val p) ∈ scaleList A P a.val r δ := by
  obtain ⟨hp,hu⟩ := mem_sdiff.mp hp
  have hi : ∃ i ∈ heavy P (bin ∘ r) δ ∪ (A ×ˢ A).image (bin ∘ length a.val),
      |bin (length a.val p)-i| ≤ 9 := by
    by_cases h : length a.val p ≤ 8*r p.1
    · obtain ⟨i,hi,he⟩ := classified hp (fun hh => hu (mem_union_left _ hh)) h
      exact ⟨i,mem_union_left _ hi,he⟩
    by_cases h' : length a.val p ≤ 8*r p.2
    · have hm : p.swap ∈ P.offDiag := by
        obtain ⟨hx,hy,he⟩ := mem_offDiag.mp hp
        exact mem_offDiag.mpr ⟨hy,hx,he.symm⟩
      have hs : length a.val p.swap = length a.val p := dist_comm _ _
      obtain ⟨i,hi,he⟩ := classified (a:=a) hm
        (fun hh => hu (mem_union_right _ (mem_image.mpr ⟨p.swap,hh,Prod.swap_swap p⟩)))
        (hs.symm ▸ h' : length a.val p.swap ≤ 8*r p.swap.1)
      exact ⟨i,mem_union_left _ hi,hs ▸ he⟩
    obtain ⟨x,hx,hx'⟩ := hA p.1 (mem_offDiag.mp hp).1
    obtain ⟨y,hy,hy'⟩ := hA p.2 (mem_offDiag.mp hp).2.1
    refine ⟨_,mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨hx,hy⟩ : (x,y) ∈ A ×ˢ A)),?_⟩
    have h₁ := dist_triangle4_right (a.val p.1) (a.val p.2) (a.val x) (a.val y)
    have h₂ := dist_triangle4_right (a.val x) (a.val y) (a.val p.1) (a.val p.2)
    rw [dist_comm (a.val p.1) (a.val x),dist_comm (a.val p.2) (a.val y)] at h₁
    have he := a.positive hp
    unfold length at h h' he
    apply bin_near he (y:=dist (a.val x) (a.val y)) <;> linarith
  obtain ⟨i,hi,he⟩ := hi
  exact mem_add.mpr ⟨i,hi,_,mem_Icc.mpr (abs_le.mp he),add_sub_cancel ..⟩
structure Listed (P : Finset ℂ) (z : ℂ → ℂ) (B N : ℝ) : Prop where
  witness : ∃ (E : Finset Segment) (J : Finset ℤ), (E.card:ℝ) ≤ N ∧
    (J.card:ℝ) ≤ B ∧ ∀ p ∈ P.offDiag \ E, bin (length z p) ∈ J
set_option maxHeartbeats 1600000 in
theorem Coordinate.listed (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hp : 0 < P.card) (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 < δ)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    Listed P a.val ((1/δ^4 + (1/ρ)^2)*19)
      (2*(ρ * P.card^2 + √((distinctDistances P:ℝ)*lightCost P.card C H δ))) := by
  obtain ⟨r,h⟩ := get_radii a.val hp hr hr'
  obtain ⟨A,_,ha,hA⟩ := h.net hp
  refine ⟨_,_,a.ex_card hC hc hH hd hd'.le h,?_,fun _ => in_scaleList (a:=a) hA⟩
  unfold scaleList
  apply (Nat.cast_le.mpr card_add_le).trans
  rw [show (Icc (-9:ℤ) 9).card = 19 by decide,Nat.cast_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply (Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))).trans
  rw [card_product,Nat.cast_add,Nat.cast_mul,← sq]
  exact add_le_add ((le_div_iff₀ (by positivity)).mpr (heavy_card hp _ _))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_div_iff₀ hr).mpr ha) _)
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]
namespace Axes
variable {e : Axes V ι} {z w : ℂ → V} {U P : Finset ℂ} {g : Motion}
  {M : V →+ V} {K T : ℝ} {m : ℕ}
-- AffineGrid
def data (e : Axes V ι) (U : Finset ℂ) (z w : ℂ → V) :=
  Cells.mk U (e.cell ∘ z) (e.cell ∘ w)
structure Acts (U : Finset ℂ) (z w : ℂ → V) (g : Motion) (M : V →+ V) (K : ℝ) : Prop where
  pos : 0 ≤ K
  upper : ∀ x, ‖M x‖ ≤ K * ‖x‖
  lower : ∀ x, ‖x‖ ≤ K * ‖M x‖
  diff : ∀ a ∈ matchesOf (U ×ˢ U) g, ∀ b ∈ matchesOf (U ×ˢ U) g,
    w a.2 - w b.2 = M (z a.1 - z b.1)
omit [DecidableEq ι] [Fintype ι] in
theorem Acts.close (h : Acts U z w g M K) {a b : Segment}
    (ha : a ∈ matchesOf (U ×ˢ U) g) (hb : b ∈ matchesOf (U ×ˢ U) g) :
    (e.cell (z a.1) = e.cell (z b.1) → ‖w a.2 - w b.2‖ ≤ K * 2) ∧
    (e.cell (w a.2) = e.cell (w b.2) → ‖z a.1 - z b.1‖ ≤ K * 2) := by
  constructor
  · intro he
    rw [h.diff a ha b hb]
    exact (h.upper _).trans (mul_le_mul_of_nonneg_left (e.near he) h.pos)
  intro he
  apply (h.lower _).trans
  rw [← h.diff a ha b hb]
  exact mul_le_mul_of_nonneg_left (e.near he) h.pos
set_option maxHeartbeats 1600000 in
theorem Acts.valence (h : Acts U z w g M K) (e : Axes V ι) (hm : K * 2 + 1 ≤ m) :
    (e.data U z w).Valence (gridCount ι m) g := by
  let d := e.data U z w
  constructor
  · intro i _
    let A := (d.edges g).filter fun c => c.1 = i
    have hi : Set.InjOn Prod.snd (A : Set ((ι → ℤ) × (ι → ℤ))) := by
      intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    rw [← card_image_iff.mpr hi]
    apply grid_card
    intro x hx y hy j
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨hq',hf⟩ := mem_filter.mp hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq'
    have hc := (h.close (e:=e) ha hb).1 (he.trans hf.symm)
    exact (e.gap _ _ j).trans ((add_le_add_left hc 1).trans hm)
  intro i _
  let A := (d.edges g).filter fun c => c.2 = i
  have hi : Set.InjOn Prod.fst (A : Set ((ι → ℤ) × (ι → ℤ))) := by
    intro x hx y hy he
    exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [← card_image_iff.mpr hi]
  apply grid_card
  intro x hx y hy j
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨hp',he⟩ := mem_filter.mp hp
  obtain ⟨hq',hf⟩ := mem_filter.mp hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp'
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq'
  have hc := (h.close (e:=e) ha hb).2 (he.trans hf.symm)
  exact (e.gap _ _ j).trans ((add_le_add_left hc 1).trans hm)
end Axes
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
variable {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]
namespace Axes
variable {e : Axes V ι} {z w : ℂ → V} {U P : Finset ℂ} {g : Motion}
  {M : V →+ V} {K T : ℝ} {m : ℕ}
-- OppositeGrid
def source (z : ℂ → V) (x : Comparison) (a : Segment) := z x.1.1 + z x.1.2 - z a.1
theorem source_identity {x : Comparison} {a : Segment}
    (hx : x ∈ all U) (h : Acts U z w (ofPair (opposite x)) (-M) K)
    (ha : a ∈ matchesOf (U ×ˢ U) (ofPair (opposite x))) :
    w a.2 - w x.2.1 = M (source z x a - z x.1.1) := by
  have hh := h.diff _ ha _ (right_mem (opposite_mem hx))
  change w a.2 - w x.2.1 = - M (z a.1 - z x.1.2) at hh
  rw [hh,← map_neg]
  congr 1
  unfold source
  abel
theorem source_compare {x y : Comparison} {a b : Segment}
    (hx : x ∈ all U) (hy : y ∈ all U)
    (h : Acts U z w (ofPair x) M K) (he : ofPair y = ofPair x)
    (h₁ : Acts U z w (ofPair (opposite x)) (-M) K)
    (h₂ : Acts U z w (ofPair (opposite y)) (-M) K)
    (ha : a ∈ matchesOf (U ×ˢ U) (ofPair (opposite x)))
    (hb : b ∈ matchesOf (U ×ˢ U) (ofPair (opposite y))) :
    w a.2 - w b.2 = M (source z x a - source z y b) := by
  have h₃ := h.diff _ (left_mem hx) _ (he ▸ left_mem hy : left y ∈ matchesOf (U ×ˢ U) (ofPair x))
  change w x.2.1 - w y.2.1 = M (z x.1.1 - z y.1.1) at h₃
  have h₄ := source_identity hx h₁ ha
  have h₅ := source_identity hy h₂ hb
  rw [map_sub] at h₃ h₄ h₅ ⊢
  rw [sub_eq_iff_eq_add.mp h₄,sub_eq_iff_eq_add.mp h₅,sub_eq_iff_eq_add.mp h₃]
  abel
set_option maxHeartbeats 1600000 in
theorem grid_lists {S : Finset Comparison} (hs : S ⊆ all U)
    (h : Acts U z w g M K)
    (he : ∀ x ∈ S, ofPair x = g)
    (h' : ∀ x ∈ S, Acts U z w (ofPair (opposite x)) (-M) K)
    (e : Axes V ι) (hm : 2*K + 4 ≤ m) :
    (e.data U z w).Lists (gridCount ι m) S := by
  let d := e.data U z w
  let R := fun c => S.filter fun x => c ∈ d.edges (ofPair (opposite x))
  let L := fun c => (R c).image fun x => d.total x.1
  refine ⟨L,?_,fun x hx c hc => mem_image_of_mem _ (mem_filter.mpr ⟨hx,hc⟩)⟩
  intro c _
  apply grid_card
  intro i hi j hj t
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hj
  obtain ⟨hx,hcx⟩ := mem_filter.mp hx'
  obtain ⟨hy,hcy⟩ := mem_filter.mp hy'
  obtain ⟨a,ha,hac⟩ := mem_image.mp hcx
  obtain ⟨b,hb,hbc⟩ := mem_image.mp hcy
  have hl := hac.trans hbc.symm
  have h₁ : ‖z a.1 - z b.1‖ ≤ 2 := e.near (congrArg Prod.fst hl)
  have h₂ : ‖w a.2 - w b.2‖ ≤ 2 := e.near (congrArg Prod.snd hl)
  have h₃ := source_compare (hs hx) (hs hy) ((he _ hx).symm ▸ h : Acts U z w (ofPair x) M K)
    ((he y hy).trans (he x hx).symm) (h' _ hx) (h' _ hy) ha hb
  have h₄ : ‖source z x a - source z y b‖ ≤ K*2 :=
    (h.lower _).trans (mul_le_mul_of_nonneg_left (h₃ ▸ h₂) h.pos)
  have heq : z x.1.1 + z x.1.2 - (z y.1.1 + z y.1.2) =
      (source z x a - source z y b) + (z a.1 - z b.1) := by unfold source; abel
  apply (e.sum_gap (z x.1.1) (z x.1.2) (z y.1.1) (z y.1.2) t).trans
  rw [heq]
  linarith [norm_add_le (source z x a - source z y b) (z a.1 - z b.1)]
set_option maxHeartbeats 1600000 in
theorem grid_qualified {S : Finset Comparison} (hs : S ⊆ all U)
    (F : Motion → (V →+ V))
    (h : ∀ x ∈ S, Acts U z w (ofPair x) (F (ofPair x)) K ∧
      Acts U z w (ofPair (opposite x)) (-(F (ofPair x))) K)
    (e : Axes V ι) (hm : 2*K + 4 ≤ m)
    (hk : ∀ x ∈ S, ∀ g ∈ ({ofPair x,ofPair (opposite x)} : Finset Motion),
      gridCount ι m * (e.data U z w).rows.card * T ≤ mass P g) :
    (e.data U z w).Qualified P (gridCount ι m) T S := by
  have hm' : K * 2 + 1 ≤ m := by linarith
  refine ⟨hs,fun x hx => ⟨(h x hx).1.valence e hm',hk _ hx _ (by simp)⟩,
    fun x hx => ⟨(h x hx).2.valence e hm',hk _ hx _ (by simp)⟩,?_⟩
  intro g
  rcases eq_empty_or_nonempty (S.filter fun x => ofPair x = g) with he|⟨x,hx⟩
  · rw [he]
    exact ⟨fun _ => ∅,fun c _ => by simpa using zero_le_one.trans (gridCount_one ι m),by simp⟩
  obtain ⟨hx',rfl⟩ := mem_filter.mp hx
  refine grid_lists ((filter_subset _ _).trans hs) (h x hx').1
    (fun _ hy => (mem_filter.mp hy).2) ?_ _ hm
  intro y hy
  rw [← (mem_filter.mp hy).2]
  exact (h y (mem_filter.mp hy).1).2
end Axes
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
open scoped Pointwise
variable {a : Coordinate P} {U : Finset ℂ} {s : ℝ} {g : Motion} {i : ℤ}
-- SlopeBins
def scaleBy (s : ℝ) (z : ℂ → ℂ) := fun x => (s:ℂ) * z x
def grid (z : ℂ → ℂ) : ℂ → Bool → ℤ := Axes.plane.cell ∘ z
def target (z : ℂ → ℂ) (s : ℝ) (i : ℤ) := scaleBy (s / exp i) z
def scaledSlope (u : ℂ) (i : ℤ) := u / (exp (i:ℝ):ℂ)
def times (u : ℂ) : ℂ →+ ℂ := AddMonoidHom.mk' (u * ·) (mul_add u)
theorem scaled_bounds {u : ℂ} (hu : 0 < ‖u‖) (hi : bin ‖u‖ = i) :
    1 ≤ ‖scaledSlope u i‖ ∧ ‖scaledSlope u i‖ ≤ 3 := by
  rw [scaledSlope,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  subst i
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  constructor
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact (exp_le_exp.mpr (Int.floor_le (log ‖u‖))).trans_eq (exp_log hu)
  rw [div_le_iff₀ (by positivity),mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [← Real.exp_add]
  exact (exp_log hu).symm.le.trans (exp_le_exp.mpr (Int.lt_floor_add_one _).le)
set_option maxHeartbeats 1600000 in
theorem Coordinate.acts (a : Coordinate P) (hu : U ⊆ P) (s : ℝ)
    (hp : 0 < ‖a.slope g‖) (hi : bin ‖a.slope g‖ = i) :
    Axes.Acts U (scaleBy s a.val) (target a.val s i) g (times (scaledSlope (a.slope g) i)) 4 := by
  obtain ⟨h₁,h₂⟩ := scaled_bounds hp hi
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro x
    change ‖scaledSlope (a.slope g) i * x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · intro x
    change _ ≤ 4 * ‖scaledSlope (a.slope g) i * x‖
    rw [norm_mul]
    nlinarith [norm_nonneg x]
  have hm : matchesOf (U ×ˢ U) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hu hu)
  intro x hx y hy
  change ((s / exp (i:ℝ):ℝ):ℂ) * a.val x.2 - ((s / exp (i:ℝ):ℝ):ℂ) * a.val y.2 =
    (a.slope g / (exp (i:ℝ):ℂ)) * ((s:ℂ) * a.val x.1 - s * a.val y.1)
  rw [Complex.ofReal_div,← mul_sub,a.rel _ _ (hm hx) _ (hm hy)]
  ring
theorem Coordinate.opposite_acts (a : Coordinate P) (hu : U ⊆ P) (s : ℝ)
    {x : Comparison} (hx : x ∈ all P) (hi : bin ‖a.slope (ofPair x)‖ = i) :
    Axes.Acts U (scaleBy s a.val) (target a.val s i) (ofPair (opposite x))
      (-(times (scaledSlope (a.slope (ofPair x)) i))) 4 := by
  have he : times (scaledSlope (a.slope (ofPair (opposite x))) i) =
      -times (scaledSlope (a.slope (ofPair x)) i) := by
    rw [a.neg hx]
    ext w
    change (-a.slope (ofPair x) / (exp (i:ℝ):ℂ)) * w =
      -(a.slope (ofPair x) / (exp (i:ℝ):ℂ) * w)
    rw [neg_div,neg_mul]
  rw [← he]
  exact a.acts hu s (a.nonzero (opposite_mem hx)) (by rw [a.neg hx,norm_neg,hi])
def indices (J : Finset ℤ) := J - J + Icc (-2) 2
theorem Coordinate.index_mem {J : Finset ℤ} {x : Comparison} (hx : x ∈ all P)
    (h₁ : bin (length a.val x.1) ∈ J) (h₂ : bin (length a.val x.2) ∈ J) :
    bin ‖a.slope (ofPair x)‖ ∈ indices J := by
  have ht := bin_mul (a.nonzero hx) (a.positive (mem_comparisons.mp hx).1)
  rw [← a.dist hx,abs_le] at ht
  refine mem_add.mpr ⟨_,sub_mem_sub h₂ h₁,bin ‖a.slope (ofPair x)‖ -
    (bin (length a.val x.2) - bin (length a.val x.1)),mem_Icc.mpr ?_,add_sub_cancel ..⟩
  omega
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
-- IndexCover
theorem end_cost {C H : ℝ} {P : Finset ℂ} (hC : SparseCount C)
    (hc : 0 ≤ C) (hH : 2 ≤ H) :
    ∃ F : Finset Comparison, (F.card:ℝ) ≤ 128*C*P.card^3*Real.log H ∧
      ∀ x ∈ all P, x ∉ F → Middle P H (ofPair x) ∧ Middle P H (ofPair (opposite x)) := by
  let E := (all P).filter fun x => ¬Middle P H (ofPair x)
  have he : (E.card:ℝ) ≤ 64*C*P.card^3*Real.log H :=
    hC.outside hc hH (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
  refine ⟨E ∪ E.image opposite,?_,?_⟩
  · have ht := Nat.cast_le (α:=ℝ) |>.mpr
      ((card_union_le E (E.image opposite)).trans (Nat.add_le_add_left card_image_le _))
    rw [Nat.cast_add] at ht
    linarith
  intro x hx hn
  constructor
  · by_contra hm
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hx,hm⟩))
  by_contra hm
  exact hn (mem_union_right _ (mem_image.mpr
    ⟨opposite x,mem_filter.mpr ⟨opposite_mem hx,hm⟩,rfl⟩))
namespace Cells
set_option maxHeartbeats 1600000 in
theorem Cover.by_index {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [Add ι]
    {d : Cells ι κ} {E : Finset Segment} {P : Finset ℂ} {b T B N : ℝ}
    {F : Finset Comparison} (hF : (F.card:ℝ) ≤ N)
    {J : Finset α} (hJ : (J.card:ℝ) ≤ B) (Y : α → ℂ → κ) (j : Motion → α)
    (hj : ∀ x ∈ comparisons (d.U.offDiag \ E) lengthOf \ F, j (ofPair x) ∈ J)
    (hq : ∀ i ∈ J, (Cells.mk d.U d.X (Y i)).Qualified P b T
      ((comparisons (d.U.offDiag \ E) lengthOf \ F).filter fun x => j (ofPair x) = i)) :
    d.Cover P b T E B N := by
  classical
  let S := comparisons (d.U.offDiag \ E) lengthOf \ F
  let A := fun y => S.filter fun x => Y (j (ofPair x)) = y
  have hh (y) (x) (hx : x ∈ A y) :
      (Cells.mk d.U d.X y).Qualified P b T (S.filter fun w => j (ofPair w) = j (ofPair x)) := by
    obtain ⟨hx',rfl⟩ := mem_filter.mp hx
    exact hq _ (hj _ hx')
  refine ⟨⟨J.image Y,A,F,(Nat.cast_le.mpr card_image_le).trans hJ,hF,?_,?_⟩⟩
  · intro y hy
    have hm (x) (hx : x ∈ A y) : x ∈ S.filter fun w => j (ofPair w) = j (ofPair x) :=
      mem_filter.mpr ⟨(mem_filter.mp hx).1,rfl⟩
    refine ⟨fun x hx => (hh _ _ hx).subset (hm _ hx),
      fun x hx => (hh _ _ hx).ready _ (hm _ hx),
      fun x hx => (hh _ _ hx).rev _ (hm _ hx),?_⟩
    intro g
    rcases eq_empty_or_nonempty ((A y).filter fun x => ofPair x = g) with he|⟨x,hx⟩
    · rw [he]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (show y ∈ J.image Y by assumption)
      exact ((hq _ hi).lists g).mono (empty_subset _)
    obtain ⟨hxa,rfl⟩ := mem_filter.mp hx
    apply ((hh _ _ hxa).lists _).mono
    intro w hw
    obtain ⟨hwa,he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hwa).1,congrArg j he⟩,he⟩
  intro x hx
  by_cases he : x ∈ F
  · exact mem_union_left _ he
  have hs := mem_sdiff.mpr ⟨hx,he⟩
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨_,mem_image_of_mem Y (hj x hs),mem_filter.mpr ⟨hs,rfl⟩⟩)
end Cells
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
open scoped Pointwise
-- GridCover
def planeCells (U : Finset ℂ) (z : ℂ → ℂ) (s : ℝ) :=
  Axes.plane.data U (scaleBy s z) (scaleBy s z)
theorem plane_count : gridCount Bool 12 = 625 := by norm_num [gridCount]
theorem indices_card {J : Finset ℤ} {B : ℝ} (hj : (J.card:ℝ) ≤ B) :
    ((indices J).card:ℝ) ≤ B^2 * 5 := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
      ((card_add_le (s:=J-J) (t:=Icc (-2:ℤ) 2)).trans
        (Nat.mul_le_mul_right _ card_sub_le))
  rw [show (Icc (-2:ℤ) 2).card = 5 by decide] at hh
  push_cast at hh
  rw [← sq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj 2) (by norm_num))
set_option maxHeartbeats 1600000 in
theorem Coordinate.cover {a : Coordinate P} {B N T : ℝ} {U : Finset ℂ} (s : ℝ)
    (hl : Listed P a.val B N)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hu : U ⊆ P)
    (hr : 625 * ((planeCells U a.val s).rows.card:ℝ) * T ≤ H^2) :
    ∃ E : Finset Segment, (E.card:ℝ) ≤ N ∧
      (planeCells U a.val s).Cover P 625 T E (B^2*5) (128*C*P.card^3*Real.log H) := by
  obtain ⟨E,J,he,hj,h⟩ := hl.witness
  obtain ⟨F,hF,hf⟩ := end_cost (P:=P) hC hc hH
  let S := comparisons (U.offDiag \ E) lengthOf \ F
  have hs : S ⊆ all P := sdiff_subset.trans
    (comparisons_mono (sdiff_subset.trans (offDiag_mono hu)) _)
  have hd : ∀ p ∈ U.offDiag \ E, bin (length a.val p) ∈ J := by
    intro p hp
    exact h p (mem_sdiff.mpr ⟨offDiag_mono hu (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)
  refine ⟨E,he,Cells.Cover.by_index hF (indices_card hj)
    (fun i => grid (target a.val s i)) (fun g => bin ‖a.slope g‖) ?_ ?_⟩
  · intro x hx
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp (mem_sdiff.mp hx).1
    exact Coordinate.index_mem (a:=a) (hs hx) (hd _ hx₁) (hd _ hx₂)
  intro i _
  let A := S.filter fun x => bin ‖a.slope (ofPair x)‖ = i
  have ha : A ⊆ all U := (filter_subset _ _).trans (sdiff_subset.trans
    (comparisons_mono sdiff_subset _))
  rw [← plane_count]
  change (Axes.plane.data U (scaleBy s a.val) (target a.val s i)).Qualified P (gridCount Bool 12) T A
  apply Axes.grid_qualified (m:=12) (K:=4) (P:=P) (T:=T) (z:=scaleBy s a.val) (w:=target a.val s i) ha
    (fun g => times (scaledSlope (a.slope g) i)) _ Axes.plane (by norm_num)
  · intro x hx g hg
    rw [plane_count]
    have hm := hf _ (hs (mem_filter.mp hx).1) (mem_sdiff.mp (mem_filter.mp hx).1).2
    rcases mem_insert.mp hg with rfl|hg
    · exact hr.trans hm.1.2.1
    rw [mem_singleton] at hg
    exact hg.symm ▸ hr.trans hm.2.2.1
  intro x hx
  obtain ⟨hx',hi⟩ := mem_filter.mp hx
  exact ⟨a.acts hu _ (a.nonzero (hs hx')) hi,a.opposite_acts hu _ (hs hx') hi⟩
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
-- HeavyMismatch
def Skew (P : Finset ℂ) (T : ℝ) (g : Motion) (c : ι × κ) :=
  P.card*T ≤ mass P g * (d.sizeX c.1 + d.sizeY c.2) ∧
    ¬(d.sizeX c.1 ≤ T^4 * d.sizeY c.2 ∧ d.sizeY c.2 ≤ T^4 * d.sizeX c.1)
def skewed (P : Finset ℂ) (T : ℝ) (g : Motion) :=
  (d.hits g).filter fun a => d.Skew P T g (d.labels a)
variable {d}
set_option maxHeartbeats 1600000 in
theorem skew_one (ht : 1 ≤ T) (hn : 0 < P.card) (hk : 0 < mass P g)
    (he : c ∈ d.edges g) (h : d.Skew P T g c) :
    d.count g c * mass P g * T ≤
      (mass P g)^2/P.card * (d.sizeX c.1 + d.sizeY c.2) +
        P.card * charge (d.src c.1) (d.tgt c.2) g := by
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  have ht' : 0 < T := by linarith
  have hc := charge_nonneg (d.src c.1) (d.tgt c.2) g
  obtain ⟨hx,hy⟩ := d.pos_of_edge he
  by_cases ha : d.count g c * P.card * T ≤ mass P g * (d.sizeX c.1 + d.sizeY c.2)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left ha hk.le]
  have hm : 1 < d.count g c := by
    by_contra! hl
    exact ha ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hp.le) ht'.le).trans
      (by rw [one_mul]; exact h.1))
  have hm' : 2 ≤ d.count g c := by
    unfold count pop at hm ⊢
    have hh : 1 < (matchesOf (d.rect c) g).card := by exact_mod_cast hm
    exact_mod_cast hh
  have hi : mass P g*T*Real.sqrt (d.area c) < d.count g c*P.card := by
    by_contra! hh
    have hu := Regular.compare_of_bounds hk hx hy ht (n:=(P.card:ℝ)) (l:=d.count g c)
      (by nlinarith) (by nlinarith) hh
    exact h.2 ⟨hu.1,hu.2.1⟩
  apply le_add_of_nonneg_of_le (by positivity)
  change _ ≤ (P.card:ℝ) * ((if 2 ≤ d.count g c then d.count g c ^ 2 else 0) / Real.sqrt (d.area c))
  rw [if_pos hm',← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr (show 0 < d.area c from mul_pos hx hy))]
  linarith [mul_le_mul_of_nonneg_left hi.le (d.count_nonneg g c)]
set_option maxHeartbeats 1600000 in
theorem skewed_le (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hk : 0 < mass P g) (h : d.Valence b g) :
    ((d.skewed P T g).card:ℝ) * mass P g * T ≤
      4*b*(mass P g)^2 + P.card * d.cost g := by
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  let E := d.skewed P T g
  have he : ∀ a ∈ E, d.labels a ∈ d.edges g :=
    fun _ ha => mem_image_of_mem _ (mem_filter.mp ha).1
  let v := fun c : ι × κ => (mass P g)^2/P.card * (d.sizeX c.1 + d.sizeY c.2) +
        P.card * charge (d.src c.1) (d.tgt c.2) g
  have hh : ∀ c ∈ d.edges g, ∑ _a ∈ E with d.labels _a = c, mass P g * T ≤ v c := by
    intro c hc
    obtain ⟨hx,hy⟩ := d.pos_of_edge hc
    have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
    rcases eq_empty_or_nonempty (E.filter fun a => d.labels a = c) with hf | ⟨a,ha⟩
    · rw [hf,sum_empty]
      unfold v
      positivity
    obtain ⟨ha',rfl⟩ := mem_filter.mp ha
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    have hu : E.filter (fun x => d.labels x = d.labels a) ⊆ matchesOf (d.rect (d.labels a)) g := by
      rw [← hits_fiber]
      exact filter_subset_filter _ (filter_subset _ _)
    apply le_trans _ (skew_one ht hn hk hc (mem_filter.mp ha').2)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) hk.le) ht'.le
  have hs := sum_fiber_bound he hh
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hs
  apply hs.trans
  unfold v
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
  apply add_le_add_left
  have h' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hd)) hb'.le
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (h.sizeX.trans h') (h.sizeY.trans h')) (by positivity : 0 ≤ mass P g^2/P.card)).trans
  field_simp
  nlinarith
set_option maxHeartbeats 1600000 in
theorem skewed_count {S : Finset Comparison} (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U) (he : ∀ z ∈ S, d.Valence b (ofPair z))
    (hr : ∀ z ∈ S, d.Skew P T (ofPair z) (d.labels (left z))) :
    (S.card:ℝ) * T ≤ 96 * b * C * L P.card * P.card^3 := by
  let G := S.image ofPair
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono hd) _)
  have hg := image_scale hs'
  have hu : ∀ g ∈ G, ‖g.u‖ = 1 := fun g h => (hg g h).1
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have h := motion_fibers hs' (G:=G) (fun _ h => mem_image_of_mem _ h)
    (d.skewed P T) (fun _ => P ×ˢ P)
    (fun _ h => mem_filter.mpr ⟨left_mem (hs h),hr _ h⟩)
    (fun _ h => (mem_matchesOf.mp (right_mem (hs' h))).1)
  simp_rw [pop_full] at h
  apply (mul_le_mul_of_nonneg_right h ht'.le).trans
  rw [sum_mul]
  apply le_trans (b := ∑ g ∈ G, (4*b*(mass P g)^2 + P.card*d.cost g))
  · apply sum_le_sum
    intro g h
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (hg g h).2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have hv := he z hz
    apply le_trans _ (skewed_le ht hb hn hd hk hv)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _)) hk.le) ht'.le
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hl := log_scale_nonneg P.card
  have ht₁ := hC.second hc hu (fun g h => (hg g h).2)
  have ht₂ := d.cost_bound hC hc hd hu
  have hx := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 4*b by positivity)
  have hy := mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg P.card)
  have hz := mul_le_mul_of_nonneg_right hb (show 0 ≤ C*L P.card*P.card^3 by positivity)
  linarith
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
variable {H : ℝ}
-- Unequal
def Unequal (P : Finset ℂ) (H T : ℝ) (p : Segment) :=
  P.card * T^5 ≤ H^2 * d.sizeX (d.X p.1) ∧
    T^8 * d.sizeX (d.X p.2) < d.sizeX (d.X p.1)
def Mismatch (P : Finset ℂ) (T : ℝ) (z : Comparison) :=
  d.Skew P T (ofPair z) (d.labels (left z))
def flip (x : Comparison) := backwards (opposite x)
theorem flip_inj : Function.Injective flip := backwards_injective.comp opposite_injective
variable {d} {S : Finset Comparison}
set_option maxHeartbeats 1600000 in
theorem skew_aux {n k l a y u : ℝ} (ht : 1 ≤ T) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hk : H^2 ≤ k) (hl : H^2 ≤ l) (hh : n*T^5 ≤ H^2*a) (he : T^8*y < a) :
    (n*T ≤ k*(a+u) ∧ ¬(a ≤ T^4*u ∧ u ≤ T^4*a)) ∨
    (n*T ≤ l*(y+u) ∧ ¬(y ≤ T^4*u ∧ u ≤ T^4*y)) := by
  have ht' : 0 < T := by linarith
  have hk₀ := (sq_nonneg H).trans hk
  have hl₀ := (sq_nonneg H).trans hl
  have h₁ : n*T ≤ k*(a+u) := calc
    _ ≤ n*T^5 := by gcongr; exact le_self_pow₀ ht (by decide)
    _ ≤ _ := hh.trans (mul_le_mul hk (by linarith) ha (by positivity))
  by_cases h : a ≤ T^4*u
  · refine Or.inr ⟨?_,fun hz => he.not_ge (h.trans ?_)⟩
    · apply le_of_mul_le_mul_left _ (show 0 < T^4 by positivity)
      calc
        _ = n*T^5 := by ring
        _ ≤ H^2*a := hh
        _ ≤ l*(T^4*u) := mul_le_mul hl h ha (by positivity)
        _ ≤ T^4*(l*(y+u)) := by nlinarith [mul_nonneg (by positivity : 0 ≤ T^4*l) hy]
    exact (mul_le_mul_of_nonneg_left hz.2 (by positivity : 0 ≤ T^4)).trans_eq (by ring)
  exact Or.inl ⟨h₁,fun hx => h hx.1⟩
theorem unequal_skew {x : Comparison} (ht : 1 ≤ T) (hx : d.Unequal P H T x.1)
    (hg : Middle P H (ofPair x)) (hr : Middle P H (ofPair (opposite x)))
    (he : x ∈ all P) : d.Mismatch P T x ∨ d.Mismatch P T (flip x) := by
  have hh := skew_aux (u:=d.sizeY (d.Y x.2.1)) ht (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hg.2.1 hr.2.1 hx.1 hx.2
  unfold Mismatch flip
  rw [backwards_motion (opposite_mem he)]
  exact hh
set_option maxHeartbeats 1600000 in
theorem unequal_cost (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U)
    (h₁ : ∀ x ∈ S, d.Valence b (ofPair x) ∧ Middle P H (ofPair x))
    (h₂ : ∀ x ∈ S, d.Valence b (ofPair (opposite x)) ∧ Middle P H (ofPair (opposite x)))
    (hu : ∀ x ∈ S, d.Unequal P H T x.1) :
    (S.card:ℝ)*T ≤ 192*b*C*L P.card*P.card^3 := by
  let A := S.filter fun x => d.Mismatch P T x
  let B := S.filter fun x => d.Mismatch P T (flip x)
  have ha : (A.card:ℝ)*T ≤ 96*b*C*L P.card*P.card^3 :=
    skewed_count hC hc ht hb hn hd ((filter_subset _ _).trans hs)
      (fun x hx => (h₁ x (mem_filter.mp hx).1).1) (fun _ hx => (mem_filter.mp hx).2)
  have hh : (B.card:ℝ)*T ≤ 96*b*C*L P.card*P.card^3 := by
    rw [← card_image_of_injective B flip_inj]
    apply skewed_count (d:=d) hC hc ht hb hn hd
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact backwards_mem (opposite_mem (hs (mem_filter.mp hy).1))
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have he := (mem_filter.mp hy).1
      rw [flip,backwards_motion (opposite_mem (hs he))]
      exact (h₂ _ he).1
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have he : S ⊆ A ∪ B := by
    intro x hx
    have h := unequal_skew ht (hu x hx) (h₁ x hx).2 (h₂ x hx).2
      (comparisons_mono (offDiag_mono hd) _ (hs hx))
    exact mem_union.mpr (h.imp (fun h => mem_filter.mpr ⟨hx,h⟩) (fun h => mem_filter.mpr ⟨hx,h⟩))
  have hu' := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card he).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu'
  linarith [mul_le_mul_of_nonneg_right hu' (show 0 ≤ T by linarith)]
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
variable {H B N : ℝ} {E : Finset Segment} [Add ι]
-- GridError
def test (P : Finset ℂ) (H T : ℝ) (E : Finset Segment) :=
  (d.U.offDiag \ E).filter fun p => d.Unequal P H T p
def unequalPairs (P : Finset ℂ) (H T : ℝ) :=
  (d.U ×ˢ d.U).filter fun p => d.Unequal P H T p
variable {d}
set_option maxHeartbeats 1600000 in
theorem Cover.unequal_estimate (h : d.Cover P b 0 E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) (hH : 2 ≤ H) :
    ((comparisons (d.test P H T E) lengthOf).card : ℝ) * T ≤
      (N + 128*C*P.card^3*Real.log H) * T + B * (192 * b * C * L P.card * P.card^3) := by
  obtain ⟨J,A,F,hJ,hF,hA,hcov⟩ := h.witness
  let S := comparisons (d.test P H T E) lengthOf
  obtain ⟨F₀,hF₀,hh⟩ := end_cost (P:=P) hC hc hH
  let R := fun y => A y ∩ (S \ F₀)
  have hsub : S ⊆ (F ∪ F₀) ∪ J.biUnion R := by
    intro z hz
    by_cases he : z ∈ F₀
    · exact mem_union_left _ (mem_union_right _ he)
    have h' := hcov (comparisons_mono (filter_subset _ _) _ hz)
    rcases mem_union.mp h' with h|h
    · exact mem_union_left _ (mem_union_left _ h)
    obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hz',mem_sdiff.mpr ⟨hz,he⟩⟩⟩)
  have he := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  have ht' : 0 < T := by linarith
  have he' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he) ht'.le
  push_cast at he'
  apply he'.trans
  rw [add_mul,sum_mul]
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le F F₀)
  rw [Nat.cast_add] at hv
  apply add_le_add (mul_le_mul_of_nonneg_right (hv.trans (add_le_add hF hF₀)) ht'.le)
  have hl := log_scale_nonneg P.card
  have hb' : 0 < b := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hJ (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have hs : R y ⊆ all d.U := inter_subset_left.trans (hA y hy).subset
  have hm (x) (hx : x ∈ R y) := hh x (comparisons_mono (offDiag_mono hd) _ (hs hx))
    (mem_sdiff.mp (mem_inter.mp hx).2).2
  apply unequal_cost (H:=H) (d:=Cells.mk d.U d.X y) (S:=R y) hC hc ht hb hn hd hs
    (fun x hx => ⟨((hA y hy).ready x (mem_inter.mp hx).1).1,(hm x hx).1⟩)
    (fun x hx => ⟨((hA y hy).rev x (mem_inter.mp hx).1).1,(hm x hx).2⟩)
  intro z hz
  have hmem : z ∈ S := (mem_sdiff.mp (mem_inter.mp hz).2).1
  exact (mem_filter.mp (mem_comparisons.mp hmem).1).2
set_option maxHeartbeats 1600000 in
theorem Cover.unequal (h : d.Cover P b 0 E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) (hH : 2 ≤ H) :
    ((d.unequalPairs P H T).card:ℝ) ≤ P.card + (E.card:ℝ) +
      Real.sqrt ((distinctDistances P:ℝ) * (N + 128*C*P.card^3*Real.log H +
        B * (192*b*C*L P.card*P.card^3) / T)) := by
  have hu : d.unequalPairs P H T ⊆ (d.U.diag ∪ E) ∪ d.test P H T E := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    rw [← diag_union_offDiag] at h
    by_cases h' : p ∈ E
    · exact mem_union_left _ (mem_union_right _ h')
    rcases mem_union.mp h with he|he
    · exact mem_union_left _ (mem_union_left _ he)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,h'⟩,hh⟩)
  have he := h.unequal_estimate hC hc ht hb hn hd hH
  have ht' : 0 < T := by linarith
  have hsub : d.test P H T E ⊆ P.offDiag :=
    (filter_subset _ _).trans (sdiff_subset.trans (offDiag_mono hd))
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card hu).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [diag_card] at hp
  push_cast at hp
  apply hp.trans
  apply add_le_add (add_le_add_left (Nat.cast_le.mpr (card_le_card hd)) _)
  apply Real.le_sqrt_of_sq_le
  apply (poor_via_CS hsub).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sub_le_iff_le_add',le_div_iff₀ ht']
  linarith
end Cells
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {C H T B N : ℝ}
-- GridBudget
def budget (n D : ℕ) (C H T B N : ℝ) :=
  n + N + sqrt (D * (256*C*n^3*Real.log H + B^2*5*(304*625^3*C*L n*n^3)/T))
structure Budget (P : Finset ℂ) (z : ℂ → ℂ) (H T R : ℝ) : Prop where
  unequal : ∀ s : ℝ, (((planeCells P z s).unequalPairs P H T).card:ℝ) ≤ R
  poor : ∀ (s : ℝ), ∀ U ⊆ P, 625*((planeCells U z s).rows.card:ℝ)*T ≤ H^2 →
    (((planeCells U z s).poor P T).card:ℝ) ≤ R
set_option maxHeartbeats 1600000 in
theorem Coordinate.to_budget {a : Coordinate P} (hl : Listed P a.val B N)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (ht : 1 ≤ T) (hn : 0 < P.card) :
    Budget P a.val H T (budget P.card (distinctDistances P) C H T B N) := by
  have hv := Real.log_nonneg (show 1 ≤ H by linarith)
  have hh := log_scale_nonneg P.card
  constructor
  · intro s
    obtain ⟨E,he,h⟩ := Coordinate.cover (a:=a) (T:=0) s hl hC hc hH
      (Subset.rfl : P ⊆ P) (by rw [mul_zero]; exact sq_nonneg _)
    apply (h.unequal hC hc ht (by norm_num) hn Subset.rfl hH).trans
    unfold budget
    apply add_le_add (add_le_add le_rfl he)
    apply Real.sqrt_monotone
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add
    · exact le_of_eq (by ring)
    gcongr <;> norm_num
  intro s U hu hr
  obtain ⟨E,he,h⟩ := Coordinate.cover (a:=a) s hl hC hc hH hu hr
  apply (h.poor_le hC hc ht (by norm_num) hn hu).trans
  unfold budget
  apply add_le_add (add_le_add le_rfl he)
  apply Real.sqrt_monotone
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr
  norm_num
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
-- MedianGrid
def coarse (z : ℂ → ℂ) (s : ℝ) := grid (scaleBy s z)
theorem scale_dist {s : ℝ} (hs : 0 ≤ s) (z : ℂ → ℂ) (x y : ℂ) :
    ‖scaleBy s z x - scaleBy s z y‖ = s * dist (z x) (z y) := by
  rw [scaleBy,scaleBy,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs,dist_eq_norm]
theorem local_labels {s R : ℝ} {m : ℕ} (hs : 0 ≤ s) (hm : 2*s*R+1 ≤ m)
    (x : ℂ) :
    (((ball P z x R).image (coarse z s)).card:ℝ) ≤ gridCount Bool m := by
  apply grid_card
  intro i hi j hj t
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  apply (Axes.plane.gap (scaleBy s z a) (scaleBy s z b) t).trans
  rw [scale_dist hs]
  have h₁ : dist (z a) (z b) ≤ 2*R := by
    linarith [dist_triangle_left (z a) (z b) (z x),(mem_filter.mp ha).2,(mem_filter.mp hb).2]
  linarith [mul_le_mul_of_nonneg_left h₁ hs]
def low (P : Finset ℂ) (z : ℂ → ℂ) (s v : ℝ) :=
  P.filter fun x => freq P (coarse z s) (coarse z s x) < v
def high (P : Finset ℂ) (z : ℂ → ℂ) (s v : ℝ) :=
  P.filter fun x => v ≤ freq P (coarse z s) (coarse z s x)
variable {r : ℂ → ℝ} {R s v : ℝ}
theorem Radii.positive (h : Radii P z ρ r) (hi : Set.InjOn z (P : Set ℂ))
    (hv : 1 < ρ * P.card) {x} (hx : x ∈ P) : 0 < r x := by
  by_contra! hh
  have hs : ball P z x (r x) ⊆ {x} := by
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    have he' : z x = z y := dist_le_zero.mp (he.trans hh)
    exact mem_singleton.mpr (hi hx hy' he').symm
  have hl := (h.large x hx).trans (Nat.cast_le.mpr (card_le_card hs))
  simpa using hv.trans_le hl
set_option maxHeartbeats 1600000 in
theorem Radii.low (h : Radii P z ρ r) (hr : 0 < R) (hs : s*R = 4)
    {x} (hx : x ∈ P) (hh : R ≤ r x) :
    x ∈ low P z s (2*ρ*P.card) := by
  have hp : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*R) hr.le
  have hu : P.filter (fun y => coarse z s y = coarse z s x) ⊆
      P.filter (fun y => dist (z x) (z y) < r x) := by
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    have h₁ := Axes.plane.near (x:=scaleBy s z x) (y:=scaleBy s z y) he.symm
    rw [scale_dist hp.le] at h₁
    refine mem_filter.mpr ⟨hy',lt_of_lt_of_le (lt_of_mul_lt_mul_left ?_ hp.le) hh⟩
    linarith
  have hv : 0 < ρ * P.card := by
    have hu' : x ∈ P.filter (fun y => dist (z x) (z y) < r x) :=
      mem_filter.mpr ⟨hx,by rw [dist_self];exact hr.trans_le hh⟩
    exact (Nat.cast_pos.mpr (card_pos.mpr ⟨_,hu'⟩)).trans_le (h.small _ hx)
  exact mem_filter.mpr ⟨hx,((Nat.cast_le.mpr (card_le_card hu)).trans
    (h.small x hx)).trans_lt (by linarith)⟩
theorem local_tiny (hv : 0 ≤ v) (hs : 0 ≤ s) (he : s*R = 4) (x : ℂ) :
    (((ball (low P z s v) z x R).card):ℝ) ≤ 361 * v := by
  let A := ball (low P z s v) z x R
  let f := coarse z s
  have h₁ : (A.image f).card ≤ (361:ℝ) := by
    have h₀ := local_labels (P:=low P z s v) (z:=z) (m:=9) hs (by push_cast; linarith) x
    norm_num [gridCount] at h₀
    exact_mod_cast h₀
  change (A.card:ℝ) ≤ _
  rw [← freq_sum (show ∀ y ∈ A, f y ∈ A.image f from fun _ hy => mem_image_of_mem _ hy)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ hv)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  have h₂ := (mem_filter.mp (mem_filter.mp hy).1).2
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
    (show A ⊆ P from (filter_subset _ _).trans (filter_subset _ _))))) h₂.le
set_option maxHeartbeats 1600000 in
theorem Radii.few_tiny (h : Radii P z ρ r) (hr : 0 < R) (he : s*R = 4)
    (hp : 0 < ρ*P.card) :
    (((P.filter fun x => r x ≤ R) \ high P z s (ρ*P.card/2048)).card:ℝ) ≤ P.card/4 := by
  let v := ρ*P.card/2048
  let X := (P.filter fun x => r x ≤ R) \ high P z s v
  let A := (X ×ˢ P).filter fun p => dist (z p.1) (z p.2) ≤ R
  have hs : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*R) hr.le
  have hl : (X.card:ℝ) * (ρ*P.card) ≤ A.card := by
    have ha : ∀ p ∈ A, p.1 ∈ X := fun _ ha => (mem_product.mp (mem_filter.mp ha).1).1
    rw [card_eq_sum_card_fiberwise ha,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨hx',hr'⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    apply (h.large _ hx').trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy',hh⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy'⟩,hh.trans hr'⟩,rfl⟩
    exact fun u _ w _ eq => congrArg Prod.snd eq
  have hu : (A.card:ℝ) ≤ P.card * (361 * v) := by
    have ha : ∀ p ∈ A, p.2 ∈ P := fun _ ha => (mem_product.mp (mem_filter.mp ha).1).2
    rw [card_eq_sum_card_fiberwise ha,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y _
    apply le_trans _ (local_tiny (P:=P) (z:=z) (v:=v) (by unfold v; positivity) hs.le he y)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro p hp'
      obtain ⟨h₁,rfl⟩ := mem_filter.mp hp'
      obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp (mem_product.mp h₂).1
      have hx'' := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx'',lt_of_not_ge
        (fun e => hx' (mem_filter.mpr ⟨hx'',e⟩))⟩,(dist_comm ..).le.trans h₃⟩
    exact fun a ha b hb eq => Prod.ext eq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  apply le_of_mul_le_mul_right _ hp
  apply (hl.trans hu).trans
  unfold v
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.card) hp.le]
set_option maxHeartbeats 1600000 in
theorem median (hi : Set.InjOn z (P : Set ℂ)) (hn : 0 < P.card)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hv : 1 < ρ*P.card) :
    ∃ s : ℝ, 0 < s ∧
      (P.card:ℝ)/4 ≤ (high P z s (ρ*P.card/2048)).card ∧
      (P.card:ℝ)/2 ≤ (low P z s (2*ρ*P.card)).card := by
  obtain ⟨r,h⟩ := get_radii z hn hρ hρ'
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  obtain ⟨x,hx,ha,hb⟩ := quantile P r (show 0 < (P.card:ℝ)/2 by positivity) (by linarith)
  let s := 4/r x
  have hr := h.positive hi hv hx
  have he : s*r x = 4 := div_mul_cancel₀ _ hr.ne'
  refine ⟨s,by unfold s; positivity,?_,?_⟩
  · let A := P.filter fun y => r y ≤ r x
    let B := high P z s (ρ*P.card/2048)
    have hl : (A.card:ℝ) ≤ ((A \ B).card:ℝ) + B.card := by
      have hu : A ⊆ (A \ B) ∪ B := by grind
      exact_mod_cast (card_le_card hu).trans (card_union_le _ _)
    have hu : ((A \ B).card:ℝ) ≤ P.card/4 := h.few_tiny hr he (by linarith)
    change _ ≤ (B.card:ℝ)
    change _ ≤ (A.card:ℝ) at ha
    linarith
  have hh : P ⊆ (P.filter fun y => r y < r x) ∪ low P z s (2*ρ*P.card) := by
    intro y hy
    rcases lt_or_ge (r y) (r x) with ht|ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,ht⟩)
    exact mem_union_right _ (h.low hr he hy ht)
  have hl := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hl
  linarith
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
variable {R T s v : ℝ}
-- RichCells
theorem high_sub : high P z s v ⊆ P := filter_subset _ _
theorem low_sub : low P z s v ⊆ P := filter_subset _ _
theorem high_count : (((high P z s v).image (coarse z s)).card:ℝ) * v ≤ P.card := by
  let A := high P z s v
  let f := coarse z s
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans (b:= ∑ i ∈ A.image f, freq P f i)
  · apply sum_le_sum
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hx).2
  apply (sum_le_sum_of_subset_of_nonneg (image_mono f high_sub) (fun _ _ _ => freq_nonneg ..)).trans_eq
  exact freq_sum fun _ h => mem_image_of_mem _ h
theorem low_count (hv : 0 ≤ v) {U : Finset ℂ} (hu : U ⊆ P) :
    ((low P z s v ∩ U).card:ℝ) ≤ ((U.image (coarse z s)).card:ℝ)*v := by
  let A := low P z s v ∩ U
  let f := coarse z s
  have hi : ∀ x ∈ A, f x ∈ U.image f := fun _ hx => mem_image_of_mem _ (mem_inter.mp hx).2
  have hp : A ⊆ P := inter_subset_right.trans hu
  rw [← freq_sum hi,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  by_cases he : i ∈ A.image f
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hp))).trans
      (mem_filter.mp (mem_inter.mp hx).1).2.le
  have he' : A.filter (fun x => f x = i) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact he (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  change ((A.filter _).card:ℝ) ≤ _
  rw [he',card_empty,Nat.cast_zero]
  exact hv
set_option maxHeartbeats 1600000 in
theorem Budget.cut (h : Budget P z H T R) (ht : 1 ≤ T)
    (hv : P.card * T^5 ≤ H^2 * v)
    (hc : (P.card:ℝ)/4 ≤ (high P z s v).card) :
    ((P \ high P z s (v/T^8)).card:ℝ) * P.card ≤ 4 * R := by
  let A := high P z s v
  let B := P \ high P z s (v/T^8)
  have hs : A ×ˢ B ⊆ (planeCells P z s).unequalPairs P H T := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx',hh⟩ := mem_filter.mp hx
    obtain ⟨hy',he⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx',hy'⟩,hv.trans
      (mul_le_mul_of_nonneg_left hh (sq_nonneg _)),?_⟩
    have hl : freq P (coarse z s) (coarse z s p.2) < v/T^8 :=
      lt_of_not_ge fun e => he (mem_filter.mpr ⟨hy',e⟩)
    have ht' : 0 < T := by linarith
    rw [lt_div_iff₀ (by positivity),mul_comm] at hl
    exact hl.trans_le hh
  have he := (Nat.cast_le.mpr (card_le_card hs)).trans (h.unequal s)
  rw [card_product,Nat.cast_mul] at he
  change _ ≤ (A.card:ℝ) at hc
  change (B.card:ℝ) * P.card ≤ _
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg B.card)]
end Erdos89.Scale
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
theorem detects_grid (ι : Type*) : Detects (ι → ℤ) := by
  apply Detects.of_hom
  intro x hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  refine ⟨AddMonoidHom.mk' (fun a => (a i:ℝ)) (by simp),?_⟩
  simpa using hi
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
set_option maxHeartbeats 1600000 in
theorem Boxed.long (hg : Detects G) (hb : Boxed k A)
    (h : (2*m+1)^k < A.card) :
    ∃ v : G, v ≠ 0 ∧ ∀ i : ℕ, i ≤ m → i • v ∈ A := by
  induction hb with
  | base hz hs => simp [hg.singleton hz hs] at h
  | @step r B v j hB he ih =>
    rw [pow_succ,he,mul_comm (2*j+1)] at h
    by_cases ht : (2*m+1)^r < B.card
    · obtain ⟨w,hw,hh⟩ := ih ht
      exact ⟨w,hw,fun i hi => subset_extend _ _ _ (hh i hi)⟩
    have hj : m < j := by
      by_contra! hh
      exact h.not_ge (Nat.mul_le_mul (le_of_not_gt ht) (by omega))
    have hv : v ≠ 0 := by
      rintro rfl
      have ht' : extend B 0 j ⊆ B := by
        intro x hx
        obtain ⟨i,hi,b,hb,rfl⟩ := mem_extend.mp hx
        simpa
      have hh := card_le_card ht'
      rw [he] at hh
      have h₁ : 1 < 2*j+1 := by omega
      have h₂ := Nat.mul_lt_mul_of_pos_right h₁ (card_pos.mpr ⟨0,hB.zero_mem⟩)
      omega
    refine ⟨v,hv,fun i hi => mem_extend.mpr ⟨i,?_,0,hB.zero_mem,by simp⟩⟩
    simp only [interval,mem_Icc]
    omega
theorem Small.long (hg : Detects G) (h : Small A k)
    (hm : exp (loss k) * (2*(m:ℝ)+1)^(rankBound k) < A.card) :
    ∃ v : G, v ≠ 0 ∧ ∀ i : ℕ, i ≤ m → i • v ∈ 4 • A - 4 • A := by
  obtain ⟨r,hr,U,hu,hU,hc⟩ := h.progression hg
  have ht := lt_of_lt_of_le hm hc
  have ht' : (2*m+1)^r < U.card := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < 2*m+1) hr) ?_
    exact_mod_cast lt_of_mul_lt_mul_left ht (exp_pos _).le
  obtain ⟨v,hv,hi⟩ := hU.long hg ht'
  exact ⟨v,hv,fun i hi' => hu (hi i hi')⟩
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}
open scoped Pointwise
variable {R T s v : ℝ}
-- GridExtraction
structure Extraction (P : Finset ℂ) (z : ℂ → ℂ) (ρ R T s : ℝ) (E : Finset ℂ) : Prop where
  pos : 0 < s
  sub : E ⊆ P
  loss : ((P \ E).card:ℝ)*P.card ≤ 12*R
  upper : ((E.image (coarse z s)).card:ℝ)*ρ ≤ 2048*T^8
  lower : 1 ≤ 8 * ((E.image (coarse z s)).card:ℝ) * ρ
  diff : let X := E.image (coarse z s)
         ((X-X).card:ℝ) ≤ 64*T^80*X.card
  size : ∀ x ∈ E, ((E.image (coarse z s)).card:ℝ)*freq E (coarse z s) (coarse z s x) ≤
    T^16 * P.card
theorem loss_card {E : Finset ℂ} (h : E ⊆ P) :
    ((P \ E).card:ℝ) + E.card = P.card := by exact_mod_cast card_sdiff_add_card_eq_card h
theorem small_loss {E : Finset ℂ} {k : ℝ} (h : E ⊆ P) (hn : (0:ℝ) < P.card)
    (he : ((P \ E).card:ℝ)*P.card ≤ k) (hk : k ≤ (P.card:ℝ)^2/4) :
    3 * P.card ≤ 4 * E.card := by
  have hh : ((P \ E).card:ℝ) ≤ P.card/4 := by
    apply le_of_mul_le_mul_right _ hn
    linarith
  have ha : 3 * (P.card:ℝ) ≤ 4 * E.card := by linarith [loss_card h]
  exact_mod_cast ha
set_option maxHeartbeats 1600000 in
theorem Budget.extract (h : Budget P z H T R) (hi : Set.InjOn z (P : Set ℂ))
    (hn : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hv : 1 < ρ*P.card)
    (ht : 1 ≤ T) (hd : 2048000*T^9 ≤ H^2 * ρ) (he : 100*R ≤ (P.card:ℝ)^2) :
    ∃ s E, Extraction P z ρ R T s E := by
  obtain ⟨s,hs,ha,hb⟩ := median hi hn hr hr' hv
  let v := ρ*P.card/2048
  let U := high P z s (v/T^8)
  let d := planeCells U z s
  let E := d.retain P T
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  have ht' : 0 < T := by linarith
  have hu : U ⊆ P := high_sub
  have hcut : ((P \ U).card:ℝ) * P.card ≤ 4*R := by
    apply h.cut ht _ ha
    have h₁ : T^5 ≤ T^9 := pow_le_pow_right₀ ht (by decide)
    linarith [mul_le_mul_of_nonneg_right hd hp.le,mul_le_mul_of_nonneg_left h₁ hp.le,
      mul_nonneg hp.le (pow_nonneg ht'.le 9)]
  have hr₀ : 0 ≤ R := (Nat.cast_nonneg _).trans (h.unequal s)
  have hul := small_loss hu hp hcut (by linarith)
  have h₁ : P.card ≤ 2 * U.card := by omega
  have h₂ : (d.rows.card:ℝ)*ρ ≤ 2048*T^8 := by
    have hc : (d.rows.card:ℝ) * (ρ*P.card/2048/T^8) ≤ P.card := high_count
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
    apply le_of_mul_le_mul_right _ hp
    linarith
  have h₃ : 625 * (d.rows.card:ℝ)*T ≤ H^2 := by
    apply le_of_mul_le_mul_right _ hr
    linarith [mul_le_mul_of_nonneg_right h₂ ht'.le,pow_nonneg ht'.le 9]
  have h₄ := h.poor s _ hu h₃
  have h₅ : ((U \ E).card:ℝ) * U.card ≤ 4*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 4))
    exact_mod_cast d.retention_loss P T
  have h₆ : E ⊆ U := d.retain_sub P T
  have h₇ : E ⊆ P := h₆.trans hu
  have h₈ : ((P \ E).card:ℝ)*P.card ≤ 12*R := by
    have h₉ : ((P \ E).card:ℝ) = ((P \ U).card:ℝ) + (U \ E).card := by
      linarith [loss_card hu,loss_card h₆,loss_card h₇]
    rw [h₉,add_mul]
    have h₁' : (P.card:ℝ) ≤ 2 * U.card := by exact_mod_cast h₁
    linarith [mul_le_mul_of_nonneg_left h₁' (Nat.cast_nonneg (U \ E).card)]
  have h₉ := small_loss h₇ hp h₈ (by linarith)
  refine ⟨s,E,hs,h₇,h₈,?_,?_,Cells.small_doubling (d:=d) hu h₁ hn (show P.card ≤ 4*E.card by omega),?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (image_mono (coarse z s) h₆))) hr.le) h₂
  · let D := low P z s (2*ρ*P.card)
    have hc : (P.card:ℝ) ≤ 4 * (D ∩ E).card := by
      have hu' : D ∪ E ⊆ P := union_subset low_sub h₇
      have ht₁ := card_inter_add_card_union D E
      have ht₂ := card_le_card hu'
      have ht₃ : P.card ≤ 2 * D.card := by
        have ht₄ : (P.card:ℝ) ≤ 2 * D.card := by unfold D; linarith
        exact_mod_cast ht₄
      exact_mod_cast (show P.card ≤ 4 * (D ∩ E).card by omega)
    apply le_of_mul_le_mul_right _ hp
    linarith [low_count (z:=z) (s:=s) (v:=2*ρ*P.card) (by positivity) h₇]
  intro x hx
  have hh := Cells.retained_upper (d:=d) hu hx
  have hh' := d.retain_fiber P T _ (mem_image_of_mem d.X hx)
  change d.width P T * ((E.filter fun y => d.X y = d.X x).card:ℝ) ≤ _
  unfold E
  rw [hh']
  exact hh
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
-- GridLevels
abbrev Label := Bool → ℤ
theorem fibers {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {f : α → β} {D : ℝ}
    (h : ∀ x ∈ A, f x ∈ B) (he : ∀ y ∈ B, ((A.filter fun x => f x = y).card:ℝ) ≤ D) :
    (A.card:ℝ) ≤ B.card * D := by
  rw [card_eq_sum_card_fiberwise h,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum he
theorem label_gap {s : ℝ} (hs : 0 ≤ s) (z : ℂ → ℂ) (x y : ℂ) (i : Bool) :
    |((coarse z s x i - coarse z s y i:ℤ):ℝ)| ≤ s*dist (z x) (z y) + 1 := by
  rw [← scale_dist hs]
  exact Axes.plane.gap _ _ i
theorem label_dist {s : ℝ} (hs : 0 ≤ s) (z : ℂ → ℂ) (x y : ℂ)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i, |((coarse z s x i - coarse z s y i:ℤ):ℝ)| ≤ D) :
    s * dist (z x) (z y) ≤ 2 * (D+1) := by
  rw [← scale_dist hs]
  apply Axes.plane.norm _ _ (by linarith)
  intro i
  rw [map_sub]
  let a := Axes.plane.coord i (scaleBy s z x)
  let b := Axes.plane.coord i (scaleBy s z y)
  have h' : |((⌊a⌋-⌊b⌋:ℤ):ℝ)| ≤ D := h i
  rw [Int.cast_sub,abs_le] at h'
  change |a-b| ≤ _
  rw [abs_le]
  constructor <;> linarith [Int.floor_le a,Int.lt_floor_add_one a,
    Int.floor_le b,Int.lt_floor_add_one b]
theorem few_labels {s : ℝ} {m : ℕ} {U : Finset ℂ} (hs : 0 ≤ s)
    (h : ∀ x ∈ U, ∀ y ∈ U, s * dist (z x) (z y) + 1 ≤ m) :
    ((U.image (coarse z s)).card:ℝ) ≤ gridCount Bool m := by
  apply grid_card
  intro a ha b hb i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact (label_gap hs _ _ _ _).trans (h x hx y hy)
theorem representatives {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    ∃ A ⊆ S, A.card = (S.image f).card ∧ Set.InjOn f (A : Set α) := by
  obtain ⟨A,ha,he,hf⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=f) S (S.image f)
    (fun _ hx => mem_image.mp hx)
  exact ⟨A,ha,(card_image_iff.mpr he).symm.trans (congrArg Finset.card hf),he⟩
theorem fewer {s t : ℝ} {U : Finset ℂ} (z : ℂ → ℂ) (ht : 0 ≤ t) (ht' : t ≤ s) :
    ((U.image (coarse z t)).card:ℝ) ≤ (U.image (coarse z s)).card * (49:ℝ) := by
  obtain ⟨A,ha,hc,hi⟩ := representatives U (coarse z t)
  rw [← hc]
  apply fibers (f:=coarse z s) (fun x hx => mem_image_of_mem _ (ha hx))
  intro i _
  let R := A.filter fun x => coarse z s x = i
  have he := card_image_iff.mpr (hi.mono (show (R:Set ℂ) ⊆ A from filter_subset _ _))
  rw [← he]
  apply le_trans _ (show gridCount Bool 3 ≤ 49 by norm_num [gridCount])
  apply few_labels ht
  intro x hx y hy
  have h₁ := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have h₂ := Axes.plane.near (x:=scaleBy s z x) (y:=scaleBy s z y) h₁
  rw [scale_dist (ht.trans ht')] at h₂
  push_cast
  linarith [mul_le_mul_of_nonneg_right ht' (dist_nonneg (x:=z x) (y:=z y))]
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
open scoped Pointwise
-- Steps
def widthAt (v : Label) (j : Bool) : ℝ := |(v j:ℝ)|
def maxWidth (v : Label) : ℝ := max (widthAt v false) (widthAt v true)
theorem width_le (v : Label) (i : Bool) : widthAt v i ≤ maxWidth v := by
  cases i
  · exact le_max_left _ _
  exact le_max_right _ _
theorem width_eq (v : Label) : ∃ i, widthAt v i = maxWidth v := by
  rcases le_total (widthAt v false) (widthAt v true) with h|h
  · exact ⟨true,(max_eq_right h).symm⟩
  exact ⟨false,(max_eq_left h).symm⟩
theorem maxWidth_one {v : Label} (hv : v ≠ 0) : 1 ≤ maxWidth v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  apply le_trans _ (width_le v i)
  change v i ≠ 0 at hi
  unfold widthAt
  exact_mod_cast (show (1:ℤ) ≤ |v i| from Int.one_le_abs hi)
variable {M n : ℕ} {v : Label}
def stride (M n : ℕ) := ⌈(M:ℝ)/n⌉₊
def step (M n : ℕ) (v : Label) (i : ℕ) := (i * stride M n) • v
theorem stride_scale (hn : 1 ≤ n) (hm : n ≤ M) :
    (M:ℝ) ≤ n * (stride M n:ℝ) ∧ n * (stride M n:ℝ) ≤ 2*M := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : (n:ℝ) ≤ M := by exact_mod_cast hm
  refine ⟨(div_le_iff₀' hp).mp (Nat.le_ceil _),?_⟩
  have hs : (stride M n:ℝ) < (M:ℝ)/n + 1 := Nat.ceil_lt_add_one (by positivity)
  have he := (lt_div_iff₀ hp).mp ((sub_lt_iff_lt_add.mpr hs) :
    (stride M n:ℝ)-1 < (M:ℝ)/n)
  linarith
theorem step_valid (hn : 1 ≤ n) (hm : n ≤ M) {i : ℕ} (hi : i ∈ range n) :
    i * stride M n ≤ 2*M := by
  have h := (stride_scale hn hm).2
  exact (Nat.mul_le_mul_right _ (mem_range.mp hi).le).trans (by exact_mod_cast h)
theorem step_dist (v : Label) (i j : ℕ) (t : Bool) :
    |(((step M n v i) t - (step M n v j) t:ℤ):ℝ)| =
      |((i:ℝ)-j)| * (stride M n:ℝ) * widthAt v t := by
  simp only [step,Pi.smul_apply,nsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,widthAt]
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (stride M n))]
theorem step_diam (hn : 1 ≤ n) (hm : n ≤ M) {i j : ℕ}
    (hi : i ∈ range n) (hj : j ∈ range n) (t : Bool) :
    |(((step M n v i) t - (step M n v j) t:ℤ):ℝ)| ≤ 2*M * maxWidth v := by
  rw [step_dist]
  have he : |(i:ℝ) - j| ≤ n := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j,
      Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hi).le,Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hj).le]
  apply mul_le_mul _ (width_le _ _) (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (stride_scale hn hm).2
theorem step_sep (hn : 1 ≤ n) (hm : n ≤ M) (hv : v ≠ 0) {i j : ℕ} (he : i ≠ j) :
    ∃ t, (M:ℝ)*maxWidth v ≤ n * |(((step M n v i) t - (step M n v j) t:ℤ):ℝ)| := by
  obtain ⟨t,ht⟩ := width_eq v
  have hp : 1 ≤ |(i:ℝ)-j| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (show (i:ℤ) ≠ j by exact_mod_cast he))
  have h₁ := maxWidth_one hv
  refine ⟨t,?_⟩
  rw [step_dist,ht,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  exact (stride_scale hn hm).1.trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp) (by positivity))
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
open scoped Pointwise
variable {M n : ℕ} {v : Label} {s : ℝ} {A Y : Finset ℂ} {B : Finset Label}
-- Placement
def spanLen (M : ℕ) (v : Label) : ℝ := M * maxWidth v
def parent (z : ℂ → ℂ) (s : ℝ) (M : ℕ) (v : Label) :=
  coarse z (s / spanLen M v)
def Narrow (B : Finset Label) (D : ℝ) (n : ℕ) :=
  ∀ b ∈ B, ∀ c ∈ B, ∀ t, (n:ℝ) * |((b t-c t:ℤ):ℝ)| ≤ D/2
theorem span_ge (hv : v ≠ 0) (M : ℕ) : (M:ℝ) ≤ spanLen M v :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (maxWidth_one hv)
theorem narrow (hs : 0 < s) (hv : v ≠ 0) (hm : 4*n ≤ M)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*s*dist (z x) (z y) ≤ spanLen M v/4) :
    Narrow (Y.image (coarse z s)) (spanLen M v) n := by
  intro a ha b hb t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply (mul_le_mul_of_nonneg_left (label_gap hs.le z x y t) (Nat.cast_nonneg n)).trans
  have h₁ : 4*(n:ℝ) ≤ M := by exact_mod_cast hm
  linarith [span_ge hv M,h x hx y hy]
abbrev Triple := ℂ × ℕ × Label
def place (z : ℂ → ℂ) (s : ℝ) (M n : ℕ) (v : Label) (p : Triple) : Label :=
  coarse z s p.1 + step M n v p.2.1 + p.2.2
set_option maxHeartbeats 1600000 in
theorem placement_parent {p q : Triple} (hn : 1 ≤ n) (hm : n ≤ M)
    (hv : v ≠ 0) (hs : 0 < s)
    (hb : Narrow B (spanLen M v) n)
    (hp : p ∈ A ×ˢ range n ×ˢ B) (hq : q ∈ A ×ˢ range n ×ˢ B)
    (he : place z s M n v p = place z s M n v q) (t : Bool) :
    |(((parent z s M v p.1 t - parent z s M v q.1 t):ℤ):ℝ)| ≤ 9 := by
  have h₀ := span_ge hv M
  have h₁ : 1 ≤ spanLen M v := (show 1 ≤ (M:ℝ) by exact_mod_cast hn.trans hm).trans h₀
  have hd : 0 < spanLen M v := by linarith
  have hh (i) : |((coarse z s p.1 i - coarse z s q.1 i:ℤ):ℝ)| ≤ 3*spanLen M v := by
    obtain ⟨hi,ha⟩ := mem_product.mp (mem_product.mp hp).2
    obtain ⟨hj,hc⟩ := mem_product.mp (mem_product.mp hq).2
    have hl := step_diam (v:=v) hn hm hi hj i
    rw [mul_assoc] at hl
    have hl' : |(((step M n v p.2.1) i - (step M n v q.2.1) i:ℤ):ℝ)| ≤ 2*spanLen M v := hl
    have hr := hb _ ha _ hc i
    have hr' : |((p.2.2 i-q.2.2 i:ℤ):ℝ)| ≤ spanLen M v/2 :=
      (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ (n:ℝ) by exact_mod_cast hn)).trans hr
    have ht := congrArg (fun l : Label => (l i:ℝ)) he
    simp only [place,Pi.add_apply,Int.cast_add] at ht
    rw [Int.cast_sub,abs_le] at hl' hr' ⊢
    constructor <;> linarith
  have h₂ := label_dist hs.le z _ _ (by positivity) hh
  apply (label_gap (div_pos hs hd).le z p.1 q.1 t).trans
  rw [div_mul_eq_mul_div]
  have h₃ := (div_le_iff₀ hd).mpr
    (show s*dist (z p.1) (z q.1) ≤ 8*spanLen M v by linarith)
  linarith
set_option maxHeartbeats 1600000 in
theorem placement_inj (hn : 1 ≤ n) (hm : n ≤ M) (hv : v ≠ 0)
    (hb : Narrow B (spanLen M v) n) (ha : Set.InjOn (parent z s M v) (A : Set ℂ))
    (l : Label) :
    Set.InjOn (fun p : Triple => parent z s M v p.1)
      (↑((A ×ˢ range n ×ˢ B).filter fun p => place z s M n v p = l) : Set Triple) := by
  rintro ⟨x,i,a⟩ hp ⟨y,j,b⟩ hq he
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  obtain ⟨hq',hq''⟩ := mem_filter.mp hq
  have hxy : x = y := ha (mem_product.mp hp').1 (mem_product.mp hq').1 he
  subst y
  have hh := hp''.trans hq''.symm
  simp only [place,add_assoc,add_right_inj] at hh
  have hij : i = j := by
    by_contra hne
    obtain ⟨t,ht⟩ := step_sep hn hm hv hne
    have h₁ := hb _ (mem_product.mp (mem_product.mp hp').2).2
      _ (mem_product.mp (mem_product.mp hq').2).2 t
    have h₂ : step M n v i t - step M n v j t = b t - a t := by
      have h₃ := congrFun hh t
      simp only [Pi.add_apply] at h₃
      omega
    rw [h₂,Int.cast_sub,abs_sub_comm,← Int.cast_sub] at ht
    have h₄ : 1 ≤ (M:ℝ) := by exact_mod_cast hn.trans hm
    change (n:ℝ) * |((a t-b t:ℤ):ℝ)| ≤ spanLen M v / 2 at h₁
    change spanLen M v ≤ _ at ht
    linarith [span_ge hv M]
  subst j
  rw [add_left_cancel hh]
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
open scoped Pointwise
variable {M n : ℕ} {v : Label} {s : ℝ} {A Y : Finset ℂ} {B : Finset Label}
open Erdos89.Additive
-- Dispersion
theorem place_bound (hn : 1 ≤ n) (hm : n ≤ M) (hv : v ≠ 0) (hs : 0 < s)
    (hb : Narrow B (spanLen M v) n) (ha : Set.InjOn (parent z s M v) (A : Set ℂ))
    (l : Label) :
    (((A ×ˢ range n ×ˢ B).filter fun p => place z s M n v p = l).card:ℝ) ≤ 361 := by
  rw [← card_image_iff.mpr (placement_inj hn hm hv hb ha l)]
  apply le_trans _ (show gridCount Bool 9 ≤ 361 by norm_num [gridCount])
  apply grid_card
  intro a hx b hy i
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  rw [Nat.cast_ofNat]
  exact placement_parent hn hm hv hs hb (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) i
theorem place_mem {X : Finset Label} {p : Triple}
    (hn : 1 ≤ n) (hm : n ≤ M) (ha : A.image (coarse z s) ⊆ X) (hb : B ⊆ X)
    (h : ∀ i : ℕ, i ≤ 2*M → i • v ∈ 4 • X - 4 • X)
    (hp : p ∈ A ×ˢ range n ×ˢ B) : place z s M n v p ∈ 6 • X - 4 • X := by
  obtain ⟨hx,hi,hb'⟩ := by simpa only [mem_product] using hp
  obtain ⟨a,h₁,b,h₂,he⟩ := mem_sub.mp (h _ (step_valid hn hm hi))
  have h₃ := ha (mem_image_of_mem _ hx)
  unfold place step
  rw [← he]
  refine mem_sub.mpr ⟨a + coarse z s p.1 + p.2.2,?_,b,h₂,by abel⟩
  rw [show (6:ℕ) = (4+1)+1 by decide,succ_nsmul,succ_nsmul]
  exact add_mem_add (add_mem_add h₁ h₃) (hb hb')
variable {E : Finset ℂ} {k : ℕ} {R T : ℝ}
def parents (E : Finset ℂ) (z : ℂ → ℂ) (s : ℝ) (M : ℕ) (v : Label) :=
  ((E.image (parent z s M v)).card:ℝ)
set_option maxHeartbeats 1600000 in
theorem label_dispersion (hn : 1 ≤ n) (hm : 4*n ≤ M) (hv : v ≠ 0) (hs : 0 < s)
    (hk : Small (E.image (coarse z s)) k)
    (h : ∀ i : ℕ, i ≤ 2*M → i • v ∈ 4 • E.image (coarse z s) - 4 • E.image (coarse z s))
    (hy : Y ⊆ E) (hl : ∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*s*dist (z x) (z y) ≤ spanLen M v/4) :
    parents E z s M v * (n:ℝ) * (Y.image (coarse z s)).card ≤
      361*exp (10*k)*(E.image (coarse z s)).card := by
  obtain ⟨A,ha,hA,hi⟩ := representatives E (parent z s M v)
  let X := E.image (coarse z s)
  let D := 6 • X - 4 • X
  let B := Y.image (coarse z s)
  have hm' : n ≤ M := by omega
  have h₁ : ∀ p ∈ A ×ˢ range n ×ˢ B, place z s M n v p ∈ D := fun _ hp =>
    place_mem hn hm' (image_mono _ ha) (image_mono _ hy) h hp
  have h₂ := fibers h₁ (fun l _ => place_bound hn hm' hv hs (narrow hs hv hm hl) hi l)
  have h₃ : (D.card:ℝ) ≤ exp (10*k)*X.card := by
    simpa only [Nat.cast_ofNat,show (6:ℝ)+4 = 10 by norm_num] using hk.growth 6 4
  rw [card_product,card_product,card_range,hA] at h₂
  push_cast at h₂
  unfold parents
  change _ * _ * (B.card:ℝ) ≤ _ * (X.card:ℝ)
  linarith
set_option maxHeartbeats 1600000 in
theorem Extraction.dispersion (he : Extraction P z ρ R T s E)
    (hn : 1 ≤ n) (hm : 4*n ≤ M) (hv : v ≠ 0) (hk : Small (E.image (coarse z s)) k)
    (h : ∀ i : ℕ, i ≤ 2*M → i • v ∈ 4 • E.image (coarse z s) - 4 • E.image (coarse z s))
    (hy : Y ⊆ E) (hl : ∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*s*dist (z x) (z y) ≤ spanLen M v/4) :
    parents E z s M v * (n:ℝ) * Y.card ≤ 361*exp (10*k)*T^16*P.card := by
  let X := E.image (coarse z s)
  let B := Y.image (coarse z s)
  have ht : (X.card:ℝ)*Y.card ≤ B.card*(T^16*P.card) := by
    have hi : ∀ x ∈ Y, coarse z s x ∈ B := fun _ hx => mem_image_of_mem _ hx
    rw [← freq_sum hi,mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ hy))) (Nat.cast_nonneg _)) (he.size x (hy hx))
  have h₁ := label_dispersion hn hm hv he.pos hk h hy hl
  have hp : 0 ≤ parents E z s M v := Nat.cast_nonneg _
  have h₂ := mul_le_mul_of_nonneg_left ht (show 0 ≤ parents E z s M v * n by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ T^16*P.card by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<X.card from Nat.cast_pos.mpr (card_pos.mpr hk.nonempty))
  unfold X B at *
  linarith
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
open scoped Pointwise
variable {M n : ℕ} {v : Label} {s : ℝ} {A Y : Finset ℂ} {B : Finset Label}
open Erdos89.Additive
variable {E : Finset ℂ} {k : ℕ} {R T D : ℝ}
-- Spread
def rowCount (E : Finset ℂ) (z : ℂ → ℂ) : ℝ := (E.image (grid z)).card
structure Spread (E : Finset ℂ) (z : ℂ → ℂ) (M : ℕ) (D : ℝ) (N : ℕ) : Prop where
  nonempty : E.Nonempty
  bound : ∀ n : ℕ, 1 ≤ n → 4*n ≤ M → ∀ Y ⊆ E,
    (∀ x ∈ Y, ∀ y ∈ Y, (n:ℝ)*dist (z x) (z y) ≤ 1/4) →
    rowCount E z * n * Y.card ≤ D*N
set_option maxHeartbeats 1600000 in
theorem Extraction.spread (he : Extraction P z ρ R T s E)
    (hr : 0 < ρ) (hk : 64*T^80 ≤ exp k) (hk' : 0 < k) (hm : 1 ≤ M)
    (h : 8 * ρ * exp (Additive.loss k) * (4*(M:ℝ)+1)^(rankBound k) < 1) :
    ∃ t : ℝ, 0 < t ∧ rowCount E (scaleBy t z)*ρ ≤ 100352*T^8 ∧
      Spread E (scaleBy t z) M (361*exp (10*k)*T^16) P.card := by
  let X := E.image (coarse z s)
  have hp : (0:ℝ) < X.card := by
    by_contra! hu
    have h₁ : 1 ≤ 8 * (X.card:ℝ) * ρ := he.lower
    linarith [mul_nonpos_of_nonpos_of_nonneg hu hr.le]
  have h₁ : Small X k := ⟨hk',card_pos.mp (Nat.cast_pos.mp hp),
    he.diff.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))⟩
  have h₂ : exp (Additive.loss k) * (2*((2*M:ℕ):ℝ)+1)^rankBound k < X.card := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8*ρ by positivity)
    have hh : 1 ≤ 8 * (X.card:ℝ) * ρ := he.lower
    push_cast
    rw [show (2:ℝ)*(2*M) = 4*M by ring]
    linarith
  obtain ⟨v,hv,h₃⟩ := h₁.long (detects_grid _) h₂
  have hs := he.pos
  have h₄ : 1 ≤ spanLen M v := (show (1:ℝ) ≤ M by exact_mod_cast hm).trans (span_ge hv M)
  have h₅ : 0 < spanLen M v := by linarith
  let t := s/spanLen M v
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,?_,image_nonempty.mp h₁.nonempty,?_⟩
  · have hf := fewer (U:=E) z ht.le (div_le_self hs.le h₄)
    have h₆ := mul_le_mul_of_nonneg_right hf hr.le
    have h₇ := he.upper
    change ((E.image (coarse z (s/spanLen M v))).card:ℝ)*ρ ≤ _
    linarith
  intro n hn hn' Y hy hl
  apply he.dispersion hn hn' hv h₁ h₃ hy
  intro x hx y hy'
  have h₆ := hl _ hx _ hy'
  rw [dist_eq_norm,scale_dist ht.le] at h₆
  unfold t at h₆
  linarith [mul_le_mul_of_nonneg_right (show (n:ℝ)*s*dist (z x) (z y) / spanLen M v ≤ 1/4 by
     convert h₆ using 1; ring) h₅.le,
    div_mul_cancel₀ ((n:ℝ)*s*dist (z x) (z y)) h₅.ne']
theorem Coordinate.scale (a : Coordinate P) (hs : 0 < s) :
    ∃ b : Coordinate P, b.val = scaleBy s a.val ∧ b.slope = a.slope := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine ⟨⟨scaleBy s a.val,?_,a.slope,?_⟩,rfl,rfl⟩
  · exact fun x hx y hy e => a.inj hx hy (mul_left_cancel₀ hs' e)
  intro g x hx y hy
  simp only [scaleBy,← mul_sub,a.rel g x hx y hy]
  ring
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
-- SlopeMarks
abbrev Tag := Label × Label
def output (z : ℂ → ℂ) (u : ℂ) (y : ℂ) := z y / u
def res (z : ℂ → ℂ) (u : ℂ) (p : Segment) := output z u p.2 - z p.1
def tag (z : ℂ → ℂ) (u : ℂ) (n : ℕ) (p : Segment) : Tag :=
  (grid (output z u) p.2,Axes.plane.cell ((8*(n:ℂ)) * res z u p))
def Close (a : Coordinate P) (u : ℂ) (n : ℕ) (g : Motion) : Prop :=
  32*(n:ℝ)*‖a.slope g/u - 1‖ ≤ 1
theorem tag_sep (h : tag z u n p = tag z u n q) (he : p.2 = q.2) :
    (n:ℝ)*dist (z p.1) (z q.1) ≤ 1/4 := by
  have hi : Axes.plane.cell ((8*(n:ℂ)) * res z u p) =
      Axes.plane.cell ((8*(n:ℂ)) * res z u q) := congrArg Prod.snd h
  have hh := Axes.plane.near hi
  rw [← mul_sub,res,res,he,sub_sub_sub_cancel_left,norm_mul,norm_mul,Complex.norm_natCast,
    Complex.norm_ofNat,← dist_eq_norm,dist_comm] at hh
  linarith
theorem out_rel (he : E ⊆ P)
    (hp : p ∈ matchesOf (E ×ˢ E) g) (hq : q ∈ matchesOf (E ×ˢ E) g) (a : Coordinate P) (u : ℂ) :
    output a.val u p.2 - output a.val u q.2 = (a.slope g / u) * (a.val p.1 - a.val q.1) := by
  have hs : matchesOf (E ×ˢ E) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product he he)
  rw [output,output,← sub_div,a.rel _ _ (hs hp) _ (hs hq),div_mul_eq_mul_div]
theorem Close.norms (h : Close a u n g) (hn : 1 ≤ n) :
    1/2 ≤ ‖a.slope g/u‖ ∧ ‖a.slope g/u‖ ≤ 2 := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  unfold Close at h
  have hs : ‖a.slope g/u-1‖ ≤ 1/2 := by nlinarith [norm_nonneg (a.slope g/u-1)]
  have h₁ := abs_le.mp ((abs_norm_sub_norm_le (a.slope g/u) 1).trans hs)
  rw [norm_one] at h₁
  constructor <;> linarith
theorem Close.targets (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P)
    (hp : p ∈ matchesOf (E ×ˢ E) g) (hq : q ∈ matchesOf (E ×ˢ E) g)
    (hs : grid a.val p.1 = grid a.val q.1) :
    ‖output a.val u p.2 - output a.val u q.2‖ ≤ 4 := by
  have ht := Axes.plane.near (x:=a.val p.1) (y:=a.val q.1) hs
  rw [out_rel he hp hq,norm_mul]
  exact (mul_le_mul (h.norms hn).2 ht (norm_nonneg _) (by norm_num)).trans (by norm_num)
theorem Close.residual (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P)
    (hp : p ∈ matchesOf (E ×ˢ E) g) (hq : q ∈ matchesOf (E ×ˢ E) g)
    (ht : grid (output a.val u) p.2 = grid (output a.val u) q.2) :
    ‖(8*(n:ℂ)) * res a.val u p - (8*(n:ℂ)) * res a.val u q‖ ≤ 1 := by
  have hs := Axes.plane.near (x:=output a.val u p.2) (y:=output a.val u q.2) ht
  rw [out_rel he hp hq,norm_mul] at hs
  have h₁ : ‖a.val p.1 - a.val q.1‖ ≤ 4 := by
    nlinarith [(h.norms hn).1,norm_nonneg (a.val p.1 - a.val q.1)]
  have h₂ : res a.val u p - res a.val u q =
      (a.slope g/u - 1) * (a.val p.1-a.val q.1) := by
    rw [res,res,sub_sub_sub_comm,out_rel he hp hq,sub_mul,one_mul]
  rw [← mul_sub,h₂,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
  unfold Close at h
  linarith [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (n:ℝ)*‖a.slope g/u - 1‖ by positivity)]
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
-- TagCount
theorem planar_fiber {α : Type*} {A : Finset α} {f : α → ℂ}
    (h : ∀ p ∈ A, ∀ q ∈ A, ‖f p - f q‖ ≤ 4) :
    ((A.image (Axes.plane.cell ∘ f)).card:ℝ) ≤ 121 := by
  apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
  apply grid_card
  intro x hx y hy i
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  apply (Axes.plane.gap (f p) (f q) i).trans
  push_cast
  linarith [h p hp q hq]
def visible (E : Finset ℂ) (g : Motion) (z : ℂ → ℂ) (u : ℂ) (n : ℕ) :=
  (matchesOf (E ×ˢ E) g).image (tag z u n)
set_option maxHeartbeats 1600000 in
theorem Close.visible_targets (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) :
    (((visible E g a.val u n).image Prod.fst).card:ℝ) ≤ rowCount E a.val * 121 := by
  let A := matchesOf (E ×ˢ E) g
  let f := fun p : Segment => grid a.val p.1
  let b := fun p : Segment => output a.val u p.2
  let F := Axes.plane.cell ∘ b
  let R := E.image (grid a.val)
  have hs : (visible E g a.val u n).image Prod.fst ⊆
      R.biUnion (fun i => (A.filter (fun p => f p = i)).image F) := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    have hm : f p ∈ R := mem_image_of_mem _ (mem_product.mp (mem_matchesOf.mp hp).1).1
    exact mem_biUnion.mpr ⟨_,hm,mem_image_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  unfold rowCount
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  apply planar_fiber (f:=b)
  intro p hp q hq
  exact h.targets hn he (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
set_option maxHeartbeats 1600000 in
theorem Close.visible_fiber (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) (i : Label) :
    (((visible E g a.val u n).filter fun t => t.1 = i).card:ℝ) ≤ 121 := by
  let S := (visible E g a.val u n).filter fun t => t.1 = i
  let A := (matchesOf (E ×ˢ E) g).filter fun p => grid (output a.val u) p.2 = i
  let f := fun p => (8*(n:ℂ)) * res a.val u p
  have hi : Set.InjOn Prod.snd (S : Set Tag) :=
    fun _ hp _ hq eq => Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq
  have hs : S.image Prod.snd ⊆ A.image (Axes.plane.cell ∘ f) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨hc',heq⟩ := mem_filter.mp hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc'
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,heq⟩)
  rw [← card_image_iff.mpr hi]
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply planar_fiber
  intro p hp q hq
  exact (h.residual hn he (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)).trans (by norm_num)
theorem Close.visible_count (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) :
    ((visible E g a.val u n).card:ℝ) ≤ rowCount E a.val * 14641 := by
  apply le_trans (b:=(((visible E g a.val u n).image Prod.fst).card:ℝ)*121)
  · exact fibers (fun _ hp => mem_image_of_mem _ hp) (fun i _ => h.visible_fiber hn he i)
  linarith [h.visible_targets hn he]
theorem Close.visible_sum (h : Close a u n g) (hn : 1 ≤ n) (he : E ⊆ P) :
    ∑ c ∈ visible E g a.val u n, freq E (grid (output a.val u)) c.1 ≤
    121 * P.card := by
  let F := grid (output a.val u)
  let B := E.image F
  have hs : ∀ c ∈ visible E g a.val u n, c.1 ∈ B := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact mem_image_of_mem F (mem_product.mp (mem_matchesOf.mp hp).1).2
  apply (sum_weight_le hs (fun i _ => h.visible_fiber hn he i) (freq E F)
    (fun _ _ => freq_nonneg ..)).trans
  rw [freq_sum (show ∀ x ∈ E, F x ∈ B from fun _ hx => mem_image_of_mem _ hx)]
  gcongr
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
-- TagWeights
theorem Spread.row_pos {N : ℕ} (h : Spread E z M D N) : 0 < rowCount E z :=
  Nat.cast_pos.mpr (card_pos.mpr (h.nonempty.image _))
set_option maxHeartbeats 1600000 in
theorem Spread.tag_size {N : ℕ} (h : Spread E z M D N) (hn : 1 ≤ n) (hm : 4*n ≤ M)
    (u : ℂ) (c : Tag) :
    rowCount E z * n * (part (E ×ˢ E) (tag z u n) c).card ≤
      D*N*freq E (grid (output z u)) c.1 := by
  let S := part (E ×ˢ E) (tag z u n) c
  let A := E.filter fun y => grid (output z u) y = c.1
  have hs : ∀ p ∈ S, p.2 ∈ A := by
    intro p hp
    obtain ⟨hx,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp hx).2,congrArg Prod.fst he⟩
  change _ * _ * (S.card:ℝ) ≤ D * N * (A.card:ℝ)
  rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum,mul_sum,mul_comm (D*N),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  let B := S.filter fun p => p.2 = y
  have hi : Set.InjOn Prod.fst (B : Set Segment) :=
    fun _ hp _ hq eq => Prod.ext eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  rw [← card_image_iff.mpr hi]
  apply h.bound n hn hm
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  intro x hx x' hx'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx'
  obtain ⟨hp',ep⟩ := mem_filter.mp hp
  obtain ⟨hq',eq⟩ := mem_filter.mp hq
  exact tag_sep ((mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm) (ep.trans eq.symm)
set_option maxHeartbeats 1600000 in
theorem Spread.tag_load (h : Spread E z M D P.card) (hn : 1 ≤ n) (hm : 4*n ≤ M)
    (hd : 0 < δ) (hδ : D ≤ δ^2*n) (hH : 2 ≤ H) (hr : rowCount E z ≤ δ*H)
    (u : ℂ) (c : Tag) :
    loadPart P H (part (E ×ˢ E) (tag z u n) c) ≤
      3*δ*((P.card:ℝ)/rowCount E z + freq E (grid (output z u)) c.1) := by
  let W := freq E (grid (output z u)) c.1
  let V := (P.card:ℝ)/rowCount E z
  let A := part (E ×ˢ E) (tag z u n) c
  have hp := h.row_pos
  have hv : 0 ≤ V := by unfold V; positivity
  have hw : 0 ≤ W := freq_nonneg ..
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : (A.card:ℝ) ≤ δ^2 * (V*W) := by
    have h₁ : rowCount E z * n * A.card ≤ D*P.card*W := h.tag_size hn hm u c
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)) hw)
    apply le_of_mul_le_mul_left _ (show 0 < rowCount E z * n by positivity)
    apply h₂.trans_eq
    unfold V
    field_simp
  have hb : √(A.card:ℝ) ≤ δ * (V+W) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,ha.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have hh : (P.card:ℝ)/H ≤ δ*V := by
    have hh' : 0 < H := by linarith
    unfold V
    rw [← mul_div_assoc,div_le_div_iff₀ hh' hp]
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) P.card)]
  change √(A.card:ℝ)+2*(P.card/H) ≤ 3*δ*(V+W)
  linarith [mul_nonneg hd.le hw]
theorem Spread.total_load (h : Spread E a.val M D P.card) (he : E ⊆ P)
    (hn : 1 ≤ n) (hm : 4*n ≤ M) (hd : 0 < δ) (hδ : D ≤ δ^2*n)
    (hH : 2 ≤ H) (hr : rowCount E a.val ≤ δ*H) (hg : Close a u n g) :
    ∑ c ∈ visible E g a.val u n, loadPart P H (part (E ×ˢ E) (tag a.val u n) c) ≤
      (50000*δ)*P.card := by
  apply (sum_le_sum fun c _ => h.tag_load hn hm hd hδ hH hr u c).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hc := hg.visible_count hn he
  have hs := hg.visible_sum hn he
  have hp := h.row_pos
  have he' := mul_le_mul_of_nonneg_right hc (show 0 ≤ (P.card:ℝ)/rowCount E a.val by positivity)
  rw [show rowCount E a.val * 14641 * ((P.card:ℝ)/rowCount E a.val) = 14641 * P.card by field_simp] at he'
  apply (mul_le_mul_of_nonneg_left (add_le_add he' hs) (by positivity : 0 ≤ 3*δ)).trans
  linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) P.card)]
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
-- SlopeBound
def SlopeBound (a : Coordinate P) (E : Finset ℂ) (H : ℝ) (n : ℕ) (η : ℝ) :=
  ∀ u : ℂ, u ≠ 0 → ∀ G : Finset Motion,
    (∀ g ∈ G, Middle P H g ∧ Close a u n g) →
      ∑ g ∈ G, mass E g ^ 2 ≤ η * P.card^3
theorem SlopeBound.mono {η η' : ℝ} {U : Finset ℂ} (h : SlopeBound a E H n η)
    (hu : U ⊆ E) (he : η ≤ η') : SlopeBound a U H n η' := by
  intro u h₀ G hg
  apply le_trans _ ((h u h₀ G hg).trans (mul_le_mul_of_nonneg_right he (by positivity)))
  apply sum_le_sum
  intro g _
  rw [← pop_full,← pop_full]
  exact pow_le_pow_left₀ (pop_nonneg ..) (pop_mono (product_subset_product hu hu) _) _
theorem Spread.slope (h : Spread E a.val M D P.card) (he : E ⊆ P)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hn : 1 ≤ n) (hm : 4*n ≤ M) (hd : 0 < δ) (hd' : 50000*δ ≤ 1)
    (hδ : D ≤ δ^2*n) (hr : rowCount E a.val ≤ δ*H) :
    SlopeBound a E H n (3200000*δ*C*L P.card) := by
  intro u _ G hg
  simp_rw [← pop_full]
  have hp := card_pos.mpr (h.nonempty.mono he)
  apply (hC.partition hc hH hp (fun g h => (hg g h).1) (product_subset_product he he)
    (tag a.val u n) (by positivity : 0 ≤ 50000*δ) hd'
    (fun g h' => h.total_load he hn hm hd hδ hH hr (hg g h').2)).trans_eq
  ring
open Erdos89.Additive
variable {T R : ℝ} {k : ℕ}
set_option maxHeartbeats 1600000 in
theorem Budget.slopes (h : Budget P a.val H T R)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hp : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hv : 1 < ρ*P.card)
    (ht : 1 ≤ T) (hd : 2048000*T^9 ≤ H^2 * ρ) (he : 100*R ≤ (P.card:ℝ)^2)
    (hk : 64*T^80 ≤ exp k) (hk' : 0 < k) (hm : 1 ≤ M)
    (hM : 8 * ρ * exp (Additive.loss k) * (4*(M:ℝ)+1)^(rankBound k) < 1) :
    ∃ s E, Extraction P a.val ρ R T s E ∧
      ∀ n : ℕ, 1 ≤ n → 4*n ≤ M →
      ∀ δ : ℝ, 0 < δ → 50000*δ ≤ 1 → 361*exp (10*k)*T^16 ≤ δ^2*n →
      100352*T^8 ≤ δ*H*ρ → SlopeBound a E H n (3200000*δ*C*L P.card) := by
  obtain ⟨s,E,hE⟩ := h.extract a.inj hp hr hr' hv ht hd he
  obtain ⟨t,ht',hr₁,hs⟩ := hE.spread hr hk hk' hm hM
  obtain ⟨b,hb,hb'⟩ := a.scale ht'
  rw [← hb] at hs hr₁
  refine ⟨s,E,hE,?_⟩
  intro n hn hn' δ hδ hδ' hh hR
  have hu := hs.slope hE.sub hC hc hH hn hn' hδ hδ' hh
    (le_of_mul_le_mul_right (hr₁.trans hR) hr)
  simpa only [SlopeBound,Close,hb'] using hu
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
variable {ι : Type*} [DecidableEq ι] {η : ℝ} {S : Finset Comparison}
-- SlopeClasses
theorem SlopeBound.comparisons (h : SlopeBound a E H n η)
    (hs : S ⊆ all E) (hu : u ≠ 0)
    (hg : ∀ x ∈ S, Middle P H (ofPair x) ∧ Close a u n (ofPair x)) :
    (S.card:ℝ) ≤ η * P.card^3 := by
  apply (count_motions hs).trans
  apply h _ hu
  intro g hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact hg x hx
theorem SlopeBound.classes (h : SlopeBound a E H n η)
    (hs : S ⊆ all E) (hg : ∀ x ∈ S, Middle P H (ofPair x))
    (f : Comparison → ι)
    (hf : ∀ x ∈ S, ∃ u : ℂ, u ≠ 0 ∧ ∀ y ∈ S, f y = f x → Close a u n (ofPair y)) :
    (S.card:ℝ) ≤ (S.image f).card * (η * P.card^3) := by
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=S.image f)
    (fun _ hx => mem_image_of_mem _ hx),Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨u,hu,hh⟩ := hf x hx
  exact h.comparisons ((filter_subset _ _).trans hs) hu (fun _ hy =>
    ⟨hg _ (mem_filter.mp hy).1,hh _ (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩)
set_option maxHeartbeats 1600000 in
theorem SlopeBound.first [Nonempty ι] (h : SlopeBound a E H n η)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hn : 0 < P.card)
    (he : E ⊆ P) (hs : S ⊆ all E) (hg : ∀ x ∈ S, Middle P H (ofPair x))
    (f : Segment → ι) {m : ℕ} (hm : ∀ g, (seen S f g).card ≤ m)
    (hf : ∀ x ∈ S, ∃ u : ℂ, u ≠ 0 ∧ ∀ y ∈ S, f (left y) = f (left x) → Close a u n (ofPair y))
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η) :
    (S.card:ℝ) ≤ m*(32*δ*C*P.card^3*L P.card) + 1/δ^4*(η * P.card^3) := by
  let T := fun x => ((part (P ×ˢ P) f (f (left x))).card:ℝ) ≤ (δ^2*P.card)^2
  let A := S.filter T
  let B := S.filter fun x => ¬T x
  have h₀ : A.card+B.card = S.card := card_filter_add_card_filter_not _
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono he) _)
  rw [← h₀,Nat.cast_add]
  apply add_le_add
  · apply hC.many_marks hc hH ((filter_subset _ _).trans hs') (fun x hx => hg _ (mem_filter.mp hx).1)
      f _ hd hd'.le (fun _ hx => (mem_filter.mp hx).2)
    exact fun g => (card_le_card (image_mono _ (filter_subset_filter _ (filter_subset _ _)))).trans (hm g)
  let I := B.image (f ∘ left)
  have hb : B ⊆ S := filter_subset _ _
  have hs₁ := h.classes (hb.trans hs) (fun x hx => hg _ (hb hx)) (f ∘ left)
    (fun x hx => by
      obtain ⟨u,hu,hh⟩ := hf x (hb hx)
      exact ⟨u,hu,fun y hy => hh y (hb hy)⟩)
  apply hs₁.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hi : I ⊆ (P ×ˢ P).image f := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (mem_matchesOf.mp (left_mem (hs' (hb hx)))).1
  have hv : (I.card:ℝ)*(δ^2*P.card)^2 ≤ (P.card:ℝ)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ i ∈ I, freq (P ×ˢ P) f i)
    · apply sum_le_sum
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact le_of_not_ge (mem_filter.mp hx).2
    apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => freq_nonneg ..)).trans_eq
    rw [freq_sum (fun _ hx => mem_image_of_mem _ hx),card_product,Nat.cast_mul,sq]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)^2 by positivity)
  change (I.card:ℝ) * δ^4 * _ ≤ _
  linarith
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
variable {v t : ℂ}
-- Relative
def Approx (n : ℕ) (u t : ℂ) := u ≠ 0 ∧ 1024*(n:ℝ)*‖t-u‖ ≤ ‖u‖
def stretch (n : ℕ) (i : ℤ) (u : ℂ) := (256*(n:ℂ)) * scaledSlope u i
def chart (n : ℕ) (u : ℂ) : ℤ × Label :=
  (bin ‖u‖,Axes.plane.cell (stretch n (bin ‖u‖) u))
theorem chart_dist (n : ℕ) (i : ℤ) (u v : ℂ) :
    ‖stretch n i v - stretch n i u‖ = 256*(n:ℝ)*‖v-u‖/exp i := by
  rw [stretch,stretch,← mul_sub,scaledSlope,scaledSlope,← sub_div,norm_mul,norm_mul,
    Complex.norm_natCast,Complex.norm_ofNat,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),mul_div_assoc]
theorem Approx.level (h : Approx n u t) (hn : 1 ≤ n) :
    |bin ‖u‖ - bin ‖t‖| ≤ 9 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr h.1
  have hb : 2 * ‖t-u‖ ≤ ‖u‖ := by nlinarith [h.2,norm_nonneg (t-u)]
  have he := abs_le.mp (abs_norm_sub_norm_le t u)
  exact bin_near hu (by linarith) (by linarith) (by linarith)
theorem level_bounds (hu : u ≠ 0) :
    exp (bin ‖u‖) ≤ ‖u‖ ∧ ‖u‖ ≤ 3*exp (bin ‖u‖) := by
  have h := scaled_bounds (norm_pos_iff.mpr hu) rfl
  rw [scaledSlope,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
    le_div_iff₀ (by positivity),one_mul,div_le_iff₀ (by positivity)] at h
  exact h
theorem Approx.unit (h : Approx n u t) :
    ‖stretch n (bin ‖u‖) t - stretch n (bin ‖u‖) u‖ ≤ 1 := by
  rw [chart_dist,div_le_iff₀ (by positivity)]
  linarith [h.2,(level_bounds h.1).2,exp_pos (bin ‖u‖:ℝ)]
theorem Approx.close (h : Approx n u (a.slope g)) (hv : v ≠ 0)
    (he : chart n u = chart n v) : Close a v n g := by
  have hi : bin ‖u‖ = bin ‖v‖ := congrArg Prod.fst he
  have hx := Axes.plane.near (x:=stretch n (bin ‖u‖) u) (y:=stretch n (bin ‖v‖) v)
    (congrArg Prod.snd he)
  have hy := h.unit
  rw [hi] at hx hy
  have hh := (norm_sub_le_norm_sub_add_norm_sub (stretch n (bin ‖v‖) (a.slope g))
    (stretch n (bin ‖v‖) u) (stretch n (bin ‖v‖) v)).trans (add_le_add hy hx)
  rw [chart_dist,div_le_iff₀ (by positivity)] at hh
  unfold Close
  rw [div_sub_one hv,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr hv)]
  linarith [(level_bounds hv).1,norm_nonneg v]
set_option maxHeartbeats 1600000 in
theorem chart_count {I : Finset (ℤ × Label)} (hn : 1 ≤ n)
    (h : ∀ c ∈ I, ∃ u, Approx n u t ∧ chart n u = c) :
    I.card ≤ 2299 := by
  let J := Icc (bin ‖t‖-9) (bin ‖t‖+9)
  have hj : ∀ c ∈ I, c.1 ∈ J := by
    intro c hc
    obtain ⟨u,hu,rfl⟩ := h c hc
    have hh := abs_le.mp (hu.level hn)
    change bin ‖u‖ ∈ Icc _ _
    exact mem_Icc.mpr (by omega)
  have he (i) : (((I.filter fun c => c.1 = i).card):ℝ) ≤ 121 := by
    let S := I.filter fun c => c.1 = i
    have hs : Set.InjOn Prod.snd (S:Set (ℤ × Label)) :=
      fun _ hx _ hy eq => Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    rw [← card_image_iff.mpr hs]
    apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
    apply grid_card
    intro a ha b hb j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := h x (mem_filter.mp hx).1
    obtain ⟨v,hv,rfl⟩ := h y (mem_filter.mp hy).1
    have h₁ : bin ‖u‖ = i := (mem_filter.mp hx).2
    have h₂ : bin ‖v‖ = i := (mem_filter.mp hy).2
    have hu' := hu.unit
    have hv' := hv.unit
    rw [h₁,norm_sub_rev] at hu'
    rw [h₂] at hv'
    have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hu' hv')
    simp only [chart,h₁,h₂]
    apply (Axes.plane.gap _ _ j).trans
    push_cast
    linarith
  have hc := fibers hj (fun i _ => he i)
  rw [show J.card = 19 by unfold J;rw [Int.card_Icc];omega] at hc
  norm_num at hc
  exact_mod_cast hc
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
-- Gap
set_option maxHeartbeats 1600000 in
theorem approx_div {z w x y t : ℂ} {r : ℝ} (hr : 0 < r) (hn : 1 ≤ n)
    (hz : 4096*n*r ≤ ‖z‖) (hw : 4096*n*r ≤ ‖w‖) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (he : w-y = t*(z-x)) : Approx n (w/z) t := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hz' := norm_pos_iff.mp ((show 0 < 4096*(n:ℝ)*r by positivity).trans_le hz)
  have hw' := norm_pos_iff.mp ((show 0 < 4096*(n:ℝ)*r by positivity).trans_le hw)
  refine ⟨div_ne_zero hw' hz',?_⟩
  have h₁ : t-w/z = (t*x-y)/z := by
    apply (eq_div_iff hz').mpr
    rw [sub_mul,div_mul_cancel₀ _ hz']
    linear_combination -he
  have h₂ : ‖t*x-y‖ ≤ ‖t‖*r+r := by
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hy
  have h₃ : 4095*n*r ≤ ‖z-x‖ := by
    linarith [(abs_le.mp (abs_norm_sub_norm_le z x)).2,le_mul_of_one_le_left hr.le hn']
  have h₄ := norm_sub_le w y
  rw [he,norm_mul] at h₄
  rw [h₁,norm_div,norm_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1024*(n:ℝ))).trans
  linarith [mul_le_mul_of_nonneg_left h₃ (norm_nonneg t),le_mul_of_one_le_left hr.le hn']
def gapCost (N : ℕ) (C H δ η : ℝ) :=
  64*C*Real.log H + 2299*(32*δ*C*L N) + 1/δ^4*η
set_option maxHeartbeats 1600000 in
theorem SlopeBound.approx_count {η : ℝ} {S : Finset Comparison}
    (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hs : S ⊆ all E) (w : Segment → ℂ)
    (hw : ∀ x ∈ S, Approx n (w (left x)) (a.slope (ofPair x)))
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η) :
    (S.card:ℝ) ≤ gapCost P.card C H δ η * P.card^3 := by
  let F := fun x => Middle P H (ofPair x)
  let A := S.filter F
  let B := S.filter fun x => ¬F x
  have ha : A ⊆ S := filter_subset _ _
  have hh : A.card + B.card = S.card := card_filter_add_card_filter_not _
  have hb : B ⊆ all P := (show B ⊆ S from filter_subset _ _).trans
    (hs.trans (comparisons_mono (offDiag_mono he) _))
  have h₁ := hC.outside hc hH hb (fun _ hx => (mem_filter.mp hx).2)
  have h₂ : (A.card:ℝ) ≤ 2299*(32*δ*C*P.card^3*L P.card) + 1/δ^4*(η*P.card^3) := by
    apply h.first (m:=2299) hC hc hH hp he (ha.trans hs) (fun _ hx => (mem_filter.mp hx).2)
      (chart n ∘ w) _ _ hd hd' hη
    · intro g
      apply chart_count (t:=a.slope g) hn
      intro c h'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
      obtain ⟨hx',rfl⟩ := mem_filter.mp hx
      exact ⟨_,hw _ (ha hx'),rfl⟩
    intro x hx
    exact ⟨_,(hw x (ha hx)).1,fun y hy heq =>
      (hw y (ha hy)).close (hw x (ha hx)).1 heq⟩
  rw [← hh,Nat.cast_add]
  unfold gapCost
  linarith
set_option maxHeartbeats 1600000 in
theorem SlopeBound.gap {η r w : ℝ} {c : ℂ} (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hr : 0 < r) (hw : 0 < w)
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η)
    (hcost : (distinctDistances P:ℝ) * gapCost P.card C H δ η < w^4 * P.card)
    (hin : w*P.card ≤ ((E.filter fun x => ‖a.val x-c‖ ≤ r).card:ℝ)) :
    ((E.filter fun x => 4096*n*r ≤ ‖a.val x-c‖).card:ℝ) < w*P.card := by
  let A := E.filter fun x => 4096*n*r ≤ ‖a.val x-c‖
  let B := E.filter fun x => ‖a.val x-c‖ ≤ r
  let T := A ×ˢ B
  by_contra! hout
  have h₁ : T ⊆ E.offDiag := by
    intro p ht
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := mem_filter.mp hy
    refine mem_offDiag.mpr ⟨hx',hy',?_⟩
    intro eq
    rw [eq] at hx''
    linarith [le_mul_of_one_le_left hr.le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)]
  have h₂ : ((Erdos89.comparisons T lengthOf).card:ℝ) ≤ gapCost P.card C H δ η * P.card^3 := by
    apply h.approx_count hn hC hc hH hp he (comparisons_mono h₁ _)
      (fun p => (a.val p.2-c)/(a.val p.1-c)) _ hd hd' hη
    intro x hx
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp hx
    obtain ⟨hx',hy'⟩ := mem_product.mp hx₁
    obtain ⟨hx'',hy''⟩ := mem_product.mp hx₂
    apply approx_div hr hn (mem_filter.mp hx').2 (mem_filter.mp hx'').2
      (mem_filter.mp hy').2 (mem_filter.mp hy'').2
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact a.eq (comparisons_mono (offDiag_mono he) _ (comparisons_mono h₁ _ hx))
  have h₃ := (poor_via_CS (h₁.trans (offDiag_mono he))).trans
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  have h₄ : (w*P.card)*(w*P.card) ≤ (T.card:ℝ) := by
    unfold T
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul hout hin (by positivity) (by positivity)
  linarith [pow_le_pow_left₀ (by positivity) h₄ 2,
    mul_lt_mul_of_pos_right hcost (by positivity : 0 < (P.card:ℝ)^3)]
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
-- Anchor
def Centered (P E : Finset ℂ) (z : ℂ → ℂ) (w : ℝ) :=
  ∀ x ∈ E, ((E.filter fun y => Dist.dist (z x) (z y) < 1).card:ℝ) ≤ w*P.card
set_option maxHeartbeats 1600000 in
theorem Coordinate.center (a : Coordinate P) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ b : Coordinate P, b.slope = a.slope ∧
      (∀ x, ‖b.val x‖ = ‖a.val x-c‖/r) ∧
      (∀ x y, Dist.dist (b.val x) (b.val y) = Dist.dist (a.val x) (a.val y)/r) ∧
      ∀ x, b.val x = (a.val x-c)/(r:ℂ) := by
  let f := fun x => (a.val x-c)/(r:ℂ)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd (x y) : Dist.dist (f x) (f y) = Dist.dist (a.val x) (a.val y)/r := by
    rw [dist_eq_norm,dist_eq_norm]
    unfold f
    rw [← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr]
  have hi : Set.InjOn f (P : Set ℂ) := by
    intro x hx y hy h
    apply a.inj hx hy
    apply sub_left_injective (b:=c)
    exact (div_left_inj' hr').mp h
  have he : ∀ g, ∀ x ∈ matchesOf (P ×ˢ P) g, ∀ y ∈ matchesOf (P ×ˢ P) g,
      f x.2 - f y.2 = a.slope g * (f x.1 - f y.1) := by
    intro g x hx y hy
    unfold f
    rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      a.rel g x hx y hy,mul_div_assoc]
  refine ⟨⟨f,hi,a.slope,he⟩,rfl,?_,hd,fun _ => rfl⟩
  intro x
  change ‖f x‖ = _
  unfold f
  rw [norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
set_option maxHeartbeats 1600000 in
theorem SlopeBound.anchor {η w : ℝ} (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hw : 1 < w*P.card) (hw' : w * P.card ≤ E.card)
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η)
    (hcost : (distinctDistances P:ℝ) * gapCost P.card C H δ η < w^4 * P.card) :
    ∃ b : Coordinate P, b.slope = a.slope ∧ Centered P E b.val w ∧
      (((E.filter fun y => 4096*n ≤ ‖b.val y‖).card):ℝ) < w*P.card ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (a.val x-c)/(r:ℂ) := by
  have hv := zero_lt_one.trans hw
  have hu := hv.trans_le hw'
  have hen := Nat.cast_pos.mp hu
  have hw₀ : 0 < w := pos_of_mul_pos_left hv (Nat.cast_nonneg _)
  let ρ := w*P.card/E.card
  have hρ := div_pos hv hu
  obtain ⟨r,hr⟩ := get_radii a.val hen hρ ((div_le_one hu).mpr hw')
  have hrho : ρ * E.card = w*P.card := div_mul_cancel₀ _ hu.ne'
  obtain ⟨x,hx,hm⟩ := exists_min_image E r (card_pos.mp hen)
  have hr' := hr.positive (a.inj.mono (show (E:Set ℂ) ⊆ P from he)) (hrho.symm ▸ hw) hx
  obtain ⟨b,hb,hb',hh,hq⟩ := a.center (a.val x) hr'
  refine ⟨b,hb,?_,?_,r x,hr',_,hq⟩
  · intro y hy
    rw [← hrho]
    apply le_trans _ (hr.small y hy)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    obtain ⟨hu',hd⟩ := mem_filter.mp hu
    rw [hh,div_lt_iff₀ hr',one_mul] at hd
    exact mem_filter.mpr ⟨hu',hd.trans_le (hm _ hy)⟩
  have hin : w*P.card ≤ ((E.filter fun y => ‖a.val y-a.val x‖ ≤ r x).card:ℝ) := by
    simp_rw [← dist_eq_norm,dist_comm _ (a.val x)]
    rw [← hrho]
    exact hr.large _ hx
  have hout := h.gap hn hC hc hH hp he hr' hw₀ hd hd' hη hcost hin
  simpa only [hb',le_div_iff₀ hr'] using hout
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
open scoped Pointwise
variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
  {E Y : Finset ℂ} {f : ℂ → Γ} {T R s : ℝ}
-- ProjectedCells
def Compatible (E : Finset ℂ) (f : ℂ → Γ) (z : ℂ → ℂ) :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ u ∈ E, ∀ v ∈ E,
    f x - f y = f u - f v → ‖z x - z y - (z u - z v)‖ ≤ 2
set_option maxHeartbeats 1600000 in
theorem Compatible.count (h : Compatible E f z) (hy : Y ⊆ E)
    (hd : ∀ x ∈ Y, ∀ y ∈ Y, ‖z x-z y‖ ≤ 2) :
    ((E.image (grid z)).card:ℝ)*(Y.image f).card ≤
      ((E.image f-E.image f).card:ℝ)*121 := by
  obtain ⟨A,ha,ha',hi⟩ := representatives E (grid z)
  obtain ⟨B,hb,hb',hj⟩ := representatives Y f
  let F := fun p : Segment => f p.1-f p.2
  have hs : ∀ p ∈ A ×ˢ B, F p ∈ E.image f-E.image f := by
    intro p hp
    obtain ⟨hx,hy'⟩ := mem_product.mp hp
    exact sub_mem_sub (mem_image_of_mem _ (ha hx)) (mem_image_of_mem _ (hy (hb hy')))
  rw [← ha',← hb',← Nat.cast_mul,← card_product]
  apply fibers hs
  intro i _
  let S := (A ×ˢ B).filter fun p => F p = i
  have hp (p) (hh : p ∈ S) := mem_product.mp (mem_filter.mp hh).1
  have hi' : Set.InjOn (fun p => grid z p.1) (S : Set Segment) := by
    intro p hp' q hq' e
    obtain ⟨ha₁,hb₁⟩ := hp p hp'
    obtain ⟨ha₂,hb₂⟩ := hp q hq'
    have h₁ := hi ha₁ ha₂ e
    have h₂ := (mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm
    unfold F at h₂
    rw [h₁] at h₂
    exact Prod.ext h₁ (hj hb₁ hb₂ (sub_right_injective h₂))
  rw [← card_image_iff.mpr hi']
  apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
  apply grid_card
  intro a ha' b hb' j
  obtain ⟨p,hp',rfl⟩ := mem_image.mp ha'
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hb'
  obtain ⟨ha₁,hb₁⟩ := hp p hp'
  obtain ⟨ha₂,hb₂⟩ := hp q hq'
  have h₁ := h _ (ha ha₁) _ (hy (hb hb₁)) _ (ha ha₂) _ (hy (hb hb₂))
    ((mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm)
  rw [sub_sub_sub_comm] at h₁
  have h₂ := hd _ (hb hb₁) _ (hb hb₂)
  apply (Axes.plane.gap (z p.1) (z q.1) j).trans
  push_cast
  linarith [norm_le_norm_sub_add (z p.1 - z q.1) (z p.2 - z q.2)]
theorem Extraction.count (he : Extraction P z ρ R T s E) (hy : Y ⊆ E) :
    ((E.image (coarse z s)).card:ℝ)*Y.card ≤ (Y.image (coarse z s)).card * (T^16*P.card) := by
  let B := Y.image (coarse z s)
  have hi : ∀ x ∈ Y, coarse z s x ∈ B := fun _ hx => mem_image_of_mem _ hx
  rw [← freq_sum hi,mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hy))) (Nat.cast_nonneg _)) (he.size x (hy hx))
theorem Extraction.project {w : ℂ → ℂ} (he : Extraction P z ρ R T s E) (hy : Y ⊆ E)
    (h : Compatible E (coarse z s) w) (hd : ∀ x ∈ Y, ∀ y ∈ Y, ‖w x-w y‖ ≤ 2) :
    ((E.image (grid w)).card:ℝ)*Y.card ≤ 7744*T^96*P.card := by
  let X := E.image (coarse z s)
  have hp : (0:ℝ) < X.card := by
    by_contra! hn
    have he' : (X.card:ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
    have h' : 1 ≤ 8*(X.card:ℝ)*ρ := he.lower
    rw [he',mul_zero,zero_mul] at h'
    norm_num at h'
  have ht := h.count hy hd
  have hh := mul_le_mul_of_nonneg_left (he.count hy) (Nat.cast_nonneg (α:=ℝ) (E.image (grid w)).card)
  have hu := ht.trans (mul_le_mul_of_nonneg_right he.diff (by norm_num : (0:ℝ) ≤ 121))
  apply le_of_mul_le_mul_right _ hp
  unfold X
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ T^16*P.card)]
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
variable {E Y : Finset ℂ} {w : ℂ → ℂ} {T R s t r ε : ℝ} {c : ℂ}
-- Compatible
set_option maxHeartbeats 1600000 in
theorem diff_error (z : ℂ → ℂ) {s : ℝ} (hs : 0 < s) {x y u v : ℂ}
    (h : coarse z s x-coarse z s y = coarse z s u-coarse z s v) :
    s * ‖z x-z y - (z u-z v)‖ ≤ 4 := by
  have hh : scaleBy s z x-scaleBy s z y-(scaleBy s z u-scaleBy s z v) =
      (s:ℂ) * (z x-z y-(z u-z v)) := by simp only [scaleBy,mul_sub]
  have hm : ‖scaleBy s z x-scaleBy s z y-(scaleBy s z u-scaleBy s z v)‖ ≤ 2*2 := by
    apply Axes.plane.norm _ _ (by norm_num)
    intro i
    let F := fun a => Axes.plane.coord i (scaleBy s z a)
    have he : ⌊F x⌋-⌊F y⌋ = ⌊F u⌋-⌊F v⌋ := congrFun h i
    have he' : (⌊F x⌋:ℝ)-⌊F y⌋ = (⌊F u⌋:ℝ)-⌊F v⌋ := by exact_mod_cast he
    simp only [map_sub]
    change |F x-F y-(F u-F v)| ≤ 2
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (F x),Int.lt_floor_add_one (F x),
      Int.floor_le (F y),Int.lt_floor_add_one (F y),Int.floor_le (F u),
      Int.lt_floor_add_one (F u),Int.floor_le (F v),Int.lt_floor_add_one (F v)]
  rw [hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hm
  linarith
theorem regrid (hw : ∀ x, w x = (z x-c)/(r:ℂ)) (hr : 0 < r) (ht : 0 < t)
    (hs : 0 < s) (hh : 2*t ≤ s*r) :
    Compatible E (coarse z s) (scaleBy t w) := by
  intro x _ y _ u _ v _ he
  have h := diff_error z hs he
  simp only [scaleBy,hw,← mul_sub,← sub_div,sub_sub_sub_cancel_right,norm_mul,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos ht]
  rw [← mul_div_assoc,div_le_iff₀ hr]
  linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (z x-z y-(z u-z v))),
    mul_le_mul_of_nonneg_right h hr.le]
set_option maxHeartbeats 1600000 in
theorem Extraction.cluster (he : Extraction P z ρ R T s E) (hy : Y ⊆ E)
    (hw : ∀ x, w x = (z x-c)/(r:ℂ)) (hr : 0 < r) (ht : 0 < t)
    (hd : ∀ x ∈ Y, ∀ y ∈ Y, t * dist (w x) (w y) ≤ 2)
    (hp : 0 < P.card) (hm : ε*P.card ≤ Y.card)
    (h₁ : 1000*ρ*T^16 < ε) (hρ : 0 < ρ) :
    ((E.image (coarse w t)).card:ℝ)*ε ≤ 7744*T^96 := by
  have hs : 2*t ≤ s*r := by
    by_contra! h
    have h₂ : ((Y.image (coarse z s)).card:ℝ) ≤ 121 := by
      apply le_trans _ (show gridCount Bool 5 ≤ 121 by norm_num [gridCount])
      apply few_labels he.pos.le
      intro x hx y hy'
      have h₃ := hd x hx y hy'
      rw [hw,hw,dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm,← mul_div_assoc,div_le_iff₀ hr] at h₃
      have h₄ : s * dist (z x) (z y) ≤ 4 := by
        apply le_of_mul_le_mul_right _ hr
        linarith [mul_le_mul_of_nonneg_right h.le (dist_nonneg (x:=z x) (y:=z y))]
      push_cast
      linarith
    have h₃ := (he.count hy).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ T^16*P.card))
    have h₄ := mul_le_mul_of_nonneg_right he.lower (Nat.cast_nonneg Y.card)
    have h₅ := mul_le_mul_of_nonneg_left h₃ hρ.le
    linarith [mul_lt_mul_of_pos_right h₁ (show (0:ℝ) < P.card by positivity),
      mul_nonneg (mul_nonneg hρ.le (pow_nonneg (sq_nonneg T) 8)) (Nat.cast_nonneg (α:=ℝ) P.card)]
  have h₂ := he.project (w:=scaleBy t w) hy (regrid hw hr ht he.pos hs)
    (fun x hx y hy => by rw [scale_dist ht.le]; exact hd x hx y hy)
  apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ) by positivity)
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) h₂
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
variable {t w η : ℝ}
-- FarPairs
def far (E : Finset ℂ) (z : ℂ → ℂ) :=
  E.offDiag.filter fun p => 1 ≤ length z p
set_option maxHeartbeats 1600000 in
theorem Centered.far_size (h : Centered P E z w)
    (he : 3*P.card ≤ 4*E.card) (hw : w ≤ 1/4) :
    (P.card:ℝ)^2/4 ≤ (far E z).card := by
  have hp : (3:ℝ)*P.card ≤ 4*E.card := by exact_mod_cast he
  have hs : ∀ p ∈ far E z, p.1 ∈ E := fun _ hx => (mem_offDiag.mp (mem_filter.mp hx).1).1
  have h₁ : (E.card:ℝ)*(P.card/2) ≤ (far E z).card := by
    rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    let U := E.filter fun y => ¬ dist (z x) (z y) < 1
    have hu := card_filter_add_card_filter_not (s:=E) (fun y => dist (z x) (z y) < 1)
    have hu' : ((E.filter fun y => dist (z x) (z y) < 1).card:ℝ) + U.card = E.card :=
      by exact_mod_cast hu
    apply le_trans (b:=(U.card:ℝ))
    · linarith [h x hx,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) P.card)]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy',hl⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy',?_⟩,le_of_not_gt hl⟩,rfl⟩
      intro he
      change x = y at he
      exact hl (by rw [he,dist_self]; norm_num)
    exact fun _ _ _ _ e => congrArg Prod.snd e
  nlinarith [Nat.cast_nonneg (α:=ℝ) P.card]
theorem rounding {p q : Segment} (ht : 0 < t)
    (h₁ : coarse z t p.1 = coarse z t q.1)
    (h₂ : coarse z t p.2 = coarse z t q.2) :
    t*‖z p.1-z p.2 - (z q.1-z q.2)‖ ≤ 4 :=
  diff_error z ht (by rw [h₁,h₂])
set_option maxHeartbeats 1600000 in
theorem relative_slope {x y X Y α β : ℂ} (hn : 1 ≤ n)
    (ht : 512*n ≤ t) (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) (hX : 1 ≤ ‖X‖)
    (hd : t*‖x-X‖ ≤ 4) (hd' : t*‖y-Y‖ ≤ 4)
    (h : y = α*x) (h' : Y = β*X) :
    32*(n:ℝ)*‖β/α-1‖ ≤ 1 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht' : 0 < t := by linarith
  have hx' := norm_pos_iff.mp (by linarith : 0 < ‖x‖)
  have hy' := norm_pos_iff.mp (by linarith : 0 < ‖y‖)
  have hX' := norm_pos_iff.mp (by linarith : 0 < ‖X‖)
  have h₁ : ‖x‖ ≤ 2*‖X‖ := by
    have hq : ‖x-X‖ ≤ 1 := le_of_mul_le_mul_left (by linarith) ht'
    linarith [norm_le_norm_sub_add x X]
  have h₂ : β/α-1 = ((Y-y)*x + y*(x-X))/(y*X) := by
    rw [show β = Y/X from (eq_div_iff hX').mpr h'.symm,
      show α = y/x from (eq_div_iff hx').mpr h.symm]
    field_simp
    ring
  rw [h₂,norm_div,norm_mul y X,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ 32*(n:ℝ))).trans
  rw [norm_mul,norm_mul,norm_sub_rev Y y]
  have h₃ : 32*(n:ℝ)*‖x-X‖ ≤ 1/4 := by
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (x-X))]
  have h₄ : 32*(n:ℝ)*‖y-Y‖ ≤ 1/4 := by
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (y-Y))]
  have h₅ := mul_le_mul_of_nonneg_right h₃ (norm_nonneg y)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg x)
  linarith [le_mul_of_one_le_left (norm_nonneg X) hy,le_mul_of_one_le_right (norm_nonneg y) hX]
def four (z : ℂ → ℂ) (t : ℝ) (x : Comparison) :=
  ((coarse z t x.1.1,coarse z t x.1.2),(coarse z t x.2.1,coarse z t x.2.2))
set_option maxHeartbeats 1600000 in
theorem Coordinate.same_four {x y : Comparison} (a : Coordinate P)
    (he : E ⊆ P) (hn : 1 ≤ n) (ht : 512*n ≤ t)
    (hx : x ∈ comparisons (far E a.val) lengthOf)
    (hy : y ∈ comparisons (far E a.val) lengthOf)
    (hf : four a.val t y = four a.val t x) :
    Close a (a.slope (ofPair x)) n (ofPair y) := by
  have h₁ := comparisons_mono (show far E a.val ⊆ P.offDiag from (filter_subset _ _).trans (offDiag_mono he)) lengthOf
  have ht' : 0 < t := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := (Prod.mk.inj hf.symm).imp Prod.mk.inj Prod.mk.inj
  obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp hx
  obtain ⟨hy₁,_,_⟩ := mem_comparisons.mp hy
  have hl {p} (hp : p ∈ far E a.val) : 1 ≤ ‖a.val p.1 - a.val p.2‖ := by
    rw [← dist_eq_norm]
    exact (mem_filter.mp hp).2
  exact relative_slope hn ht (hl hx₁) (hl hx₂) (hl hy₁)
    (rounding (p:=x.1) (q:=y.1) ht' ha hb) (rounding (p:=x.2) (q:=y.2) ht' hc hd)
    (a.eq (h₁ hx)) (a.eq (h₁ hy))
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
variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}
variable {w η t K ε r T R s : ℝ} {c : ℂ}
-- Disk
theorem card_four {S : Finset Comparison} (hs : S ⊆ all E)
    (hk : ((E.image (coarse z t)).card:ℝ) ≤ K) :
    ((S.image (four z t)).card:ℝ) ≤ K^4 := by
  let X := E.image (coarse z t)
  have h₁ {p : Segment} (hp : p ∈ E.offDiag) :
      (coarse z t p.1,coarse z t p.2) ∈ X ×ˢ X := mem_product.mpr
    ⟨mem_image_of_mem _ (mem_offDiag.mp hp).1,mem_image_of_mem _ (mem_offDiag.mp hp).2.1⟩
  have h₂ : S.image (four z t) ⊆ (X ×ˢ X) ×ˢ (X ×ˢ X) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp (hs hx)
    exact mem_product.mpr ⟨h₁ hx₁,h₁ hx₂⟩
  apply (Nat.cast_le.mpr (card_le_card h₂)).trans
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hk 4)
  unfold X
  exact le_of_eq (by ring)
set_option maxHeartbeats 1600000 in
theorem Centered.many_cells (h : Centered P E a.val w) (hw : w ≤ 1/4)
    (hp : 0 < P.card) (he : E ⊆ P) (hl : 3*P.card ≤ 4*E.card)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hb : SlopeBound a E H n η) (hn : 1 ≤ n) (ht : 512*n ≤ t) (hη : 0 ≤ η)
    (hd : (distinctDistances P:ℝ)*(64*C*Real.log H + K^4*η) < P.card/16) :
    K < ((E.image (coarse a.val t)).card:ℝ) := by
  by_contra! hk
  let S := comparisons (far E a.val) lengthOf
  let A := S.filter fun x => Middle P H (ofPair x)
  let B := S.filter fun x => ¬Middle P H (ofPair x)
  have hf : far E a.val ⊆ E.offDiag := filter_subset _ _
  have hs : S ⊆ all E := comparisons_mono hf _
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono he) _)
  have ha : A ⊆ S := filter_subset _ _
  have hA : (A.card:ℝ) ≤ K^4 * (η*P.card^3) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_four (ha.trans hs) hk) (by positivity))
    apply hb.classes (ha.trans hs) (fun _ hx => (mem_filter.mp hx).2)
    intro x hx
    exact ⟨_,norm_pos_iff.mp (a.nonzero (hs' (ha hx))),
      fun _ hy hxy => a.same_four he hn ht (ha hx) (ha hy) hxy⟩
  have hB := hC.outside hc hH ((show B ⊆ S from filter_subset _ _).trans hs')
    (fun _ hx => (mem_filter.mp hx).2)
  have hS : (S.card:ℝ) ≤ (64*C*Real.log H + K^4*η)*P.card^3 := by
    rw [← (show A.card+B.card = S.card from card_filter_add_card_filter_not _),Nat.cast_add]
    linarith
  have h₁ := (poor_via_CS (hf.trans (offDiag_mono he))).trans
    (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
  have h₂ := pow_le_pow_left₀ (by positivity) (h.far_size hl hw) 2
  linarith [mul_lt_mul_of_pos_right hd (by positivity : 0 < (P.card:ℝ)^3)]
set_option maxHeartbeats 1600000 in
theorem Extraction.disk (h : Extraction P z ρ R T s E)
    (hw : ∀ x, a.val x = (z x-c)/(r:ℂ)) (hr : 0 < r)
    (ha : Centered P E a.val w) (hw' : w ≤ 1/4)
    (hp : 0 < P.card) (hl : 3*P.card ≤ 4*E.card)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hb : SlopeBound a E H n η) (hn : 1 ≤ n) (ht : 512*n ≤ t) (hη : 0 ≤ η)
    (hd : (distinctDistances P:ℝ)*(64*C*Real.log H + (7744*T^96/ε)^4*η) < P.card/16)
    (h₁ : 1000*ρ*T^16 < ε) (hρ : 0 < ρ) (x : ℂ) :
    ((E.filter fun y => t * ‖a.val y-x‖ ≤ 1).card:ℝ) < ε*P.card := by
  by_contra! hm
  have ht' : 0 < t := by linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]
  have he := ha.many_cells hw' hp h.sub hl hC hc hH hb hn ht hη hd
  have hε : 0 < ε := lt_of_le_of_lt (by positivity) h₁
  apply he.not_ge
  rw [le_div_iff₀ hε]
  apply h.cluster (filter_subset _ _) hw hr ht' _ hp hm h₁ hρ
  intro u hu v hv
  have hh := dist_triangle_right (a.val u) (a.val v) x
  rw [dist_eq_norm (a.val u) x,dist_eq_norm (a.val v) x] at hh
  linarith [mul_le_mul_of_nonneg_left hh ht'.le,(mem_filter.mp hu).2,(mem_filter.mp hv).2]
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
-- LargeScale
def middle (q : ℝ) := exp (exp (8*q))
def density (q : ℝ) := exp (-exp (5*q))
def side (q : ℝ) := ⌈exp (exp (3*q))⌉₊
def doubling (q : ℝ) := ⌈300000*q⌉₊
def precision (y : ℝ) := ⌈exp (300*y)⌉₊
def firstLevel (q : ℝ) := (100*q)^3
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
theorem Large.distances (h : Large P.card q C) (hp : ratio P ≤ 1) :
    Cap (distinctDistances P) (Real.log P.card - 50*q) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [exp_sub,← h.card]
  have ht := (ratio_le_iff h.pos 1).mp hp
  rw [one_mul,h.log,← Real.exp_half,show 100*q/2 = 50*q by ring] at ht
  exact ht
theorem Large.middle_ge (h : Large N q C) : 2 ≤ middle q := by
  unfold middle
  linarith [Real.add_one_le_exp (8*q),Real.add_one_le_exp (exp (8*q)),h.ge]
set_option maxHeartbeats 1600000 in
theorem Large.Hδ (h : Large N q C) : 1/middle q ≤ exp (-200*q)^2 := by
  unfold middle
  rw [← Real.exp_nat_mul]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  have ht := Real.add_one_le_exp (4*q)
  have he : exp (8*q) = exp (4*q) * exp (4*q) := by rw [← Real.exp_add]; ring_nf
  nlinarith [h.size]
theorem Large.q_cap (h : Large N q C) : Cap q (q/128) := by
  refine ⟨h.posq.le,?_⟩
  rw [show q/128 = q/256 + q/256 by ring,Real.exp_add]
  have ht := Real.add_one_le_exp (q/256)
  nlinarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.first (h : Large N q C) : firstLevel q ≤ exp q := by
  have := h.q_cap
  unfold firstLevel
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]
theorem large_level (hq : 10^15 ≤ q) (hy : firstLevel q ≤ y) :
    10^12*q ≤ y := by
  unfold firstLevel at hy
  have h₁ : (10:ℝ)^15 ≤ q^2 := by nlinarith
  have h₂ : 0 ≤ q := by linarith
  linarith [mul_le_mul_of_nonneg_right h₁ h₂]
set_option maxHeartbeats 1600000 in
theorem exp_step (hq : 10^15 ≤ q) (x : ℝ) :
    10000 * exp (x*q) < exp ((x+1)*q) := by
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith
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
def listCount (q : ℝ) := (1/exp (-200*q)^4 + (1/exp (-100*q))^2)*19
def listLoss (N d : ℕ) (C q : ℝ) :=
  2*(exp (-100*q)*N^2 + √((d:ℝ)*lightCost N C (middle q) (exp (-200*q))))
def discarded (N d : ℕ) (C q : ℝ) :=
  budget N d C (middle q) (exp (3000*q)) (listCount q) (listLoss N d C q)
set_option maxHeartbeats 1600000 in
theorem Large.list_count (h : Large N q C) : Cap (listCount q) (900*q) := by
  unfold listCount
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.light (h : Large N q C) :
    Cap (lightCost N C (middle q) (exp (-200*q))) (3*Real.log N + 10*q) := by
  have h₁ := h.num
  have h₂ := h.const
  rw [lightCost,middle,Real.log_exp,h.log]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.list_loss (h : Large N q C) (hd : Cap d (Real.log N - 50*q)) :
    Cap (listLoss N d C q) (2*Real.log N - 18*q) := by
  have h₁ := h.num
  have h₂ := h.light
  unfold listLoss
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.poly (h : Large N q C) : 10^7*q ≤ exp q := by
  have := h.q_cap
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]
theorem Large.big (h : Large N q C) : 10^7*q < Real.log N :=
  h.poly.trans_lt ((exp_le_exp.mpr (by linarith [h.ge] : q ≤ 8*q)).trans_lt h.scale)
set_option maxHeartbeats 1600000 in
theorem Large.discard (h : Large N q C) (hd : Cap d (Real.log N - 50*q)) :
    Cap (discarded N d C q) (2*Real.log N - 16*q) := by
  have h₁ := h.num
  have h₂ := h.const
  have h₃ := h.list_count
  have h₄ := h.list_loss hd
  unfold discarded budget
  rw [middle,Real.log_exp,h.log]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.size,h.big]
set_option maxHeartbeats 1600000 in
theorem Large.discard_small (h : Large N q C) (hd : Cap d (Real.log N - 50*q)) :
    100*discarded N d C q ≤ (N:ℝ)^2 := by
  have hh := h.discard hd
  rw [h.card,← Real.exp_nat_mul]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]
theorem Large.start (h : Large P.card q C) (hC : SparseCount C)
    (a : Coordinate P) :
    Budget P a.val (middle q) (exp (3000*q)) (discarded P.card (distinctDistances P) C q) := by
  have hc := h.const.nonneg
  have ht : 1 ≤ exp (3000*q) := Real.one_le_exp_iff.mpr (by linarith [h.ge])
  have hh : exp (-100*q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [h.ge])
  exact Coordinate.to_budget (a.listed hC hc h.pos h.middle_ge h.Hδ (exp_pos _)
    (exp_pos _) hh) hC hc h.middle_ge ht h.pos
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
-- SideScale
theorem Large.density_pos (h : Large N q C) : 1 < density q * N := by
  rw [density,h.card,← Real.exp_add,Real.one_lt_exp_iff]
  linarith [h.scale,exp_le_exp.mpr (show 5*q ≤ 8*q by linarith [h.ge])]
set_option maxHeartbeats 1600000 in
theorem Large.grid_size (h : Large N q C) :
    2048000*exp (3000*q)^9 ≤ middle q ^ 2 * density q := by
  unfold middle density
  rw [← Real.exp_nat_mul (exp (8*q)) 2,← Real.exp_add]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [exp_le_exp.mpr (show 5*q ≤ 8*q by linarith [h.ge]),
    exp_le_exp.mpr (show q ≤ 8*q by linarith [h.ge]),h.poly,h.size]
theorem Large.k_pos (h : Large N q C) : 0 < doubling q :=
  Nat.ceil_pos.mpr (by linarith [h.ge])
set_option maxHeartbeats 1600000 in
theorem Large.k_big (h : Large N q C) :
    64*exp (3000*q)^80 ≤ exp (doubling q) := by
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  unfold doubling
  linarith [Nat.le_ceil (300000*q),h.size]
theorem Large.k_small (h : Large N q C) : (doubling q:ℝ) ≤ 300001*q := by
  unfold doubling
  linarith [Nat.ceil_lt_add_one (by linarith [h.ge] : 0 ≤ 300000*q),h.ge]
set_option maxHeartbeats 1600000 in
theorem Large.rank (h : Large N q C) :
    Cap (rankBound (doubling q)) (q/8) := by
  have hk : Cap (doubling q) (q/64) := by
    refine ⟨Nat.cast_nonneg _,h.k_small.trans ?_⟩
    have := h.q_cap
    ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  unfold rankBound
  push_cast
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.loss_small (h : Large N q C) :
    Additive.loss (doubling q) ≤ exp q := by
  have := h.rank
  unfold Additive.loss
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.side_bound (_h : Large N q C) :
    Cap (side q) (exp (3*q)+1) :=
  (Cap.unit _).ceil (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem Large.side_cost (h : Large N q C) :
    (4*(side q:ℝ)+1)^rankBound (doubling q) ≤ exp (exp (4*q)) := by
  have h₁ : 4*(side q:ℝ)+1 ≤ exp (exp (7*q/2)) := by
    have hs := h.side_bound
    have hv : 1000 * exp (3*q) ≤ exp (7*q/2) := by
      ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
      linarith [h.size]
    ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [Real.add_one_le_exp (3*q),h.ge]
  apply (pow_le_pow_left₀ (by positivity) h₁ _).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hh := h.rank
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]
set_option maxHeartbeats 1600000 in
theorem Large.long (h : Large N q C) :
    8*density q * exp (Additive.loss (doubling q)) *
      (4*(side q:ℝ)+1)^rankBound (doubling q) < 1 := by
  have hb : 0 ≤ 8*density q * exp (Additive.loss (doubling q)) := by unfold density; positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.side_cost hb)
  unfold density
  rw [← Real.exp_zero]
  have ht : 10000*exp (4*q) < exp (5*q) := by
    convert exp_step h.size 4 using 1
    norm_num
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.loss_small,exp_le_exp.mpr (show q ≤ 4*q by linarith [h.ge]),
    Real.add_one_le_exp q,h.ge]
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
-- Precision
def Range (q y : ℝ) := firstLevel q ≤ y ∧ y ≤ exp q
theorem prec_pos (y : ℝ) : 1 ≤ precision y :=
  Nat.ceil_pos.mpr (exp_pos _)
theorem prec_low (y : ℝ) : exp (300*y) ≤ precision y := Nat.le_ceil _
set_option maxHeartbeats 1600000 in
theorem prec_high (hy : 1 ≤ y) : Cap (precision y) (301*y) :=
  ((Cap.unit _).ceil (show 0 ≤ 300*y by linarith)).mono (by linarith)
set_option maxHeartbeats 1600000 in
theorem Large.prec_size (h : Large N q C) (hy : Range q y) :
    4*precision y ≤ side q := by
  have hv := large_level h.size hy.1
  have hs := prec_high (show 1 ≤ y by linarith [h.ge])
  have h₁ : 4*(precision y:ℝ) ≤ exp (exp (3*q)) := by
    have h₂ := exp_step h.size 1
    have ht := exp_le_exp.mpr (show (1+1)*q ≤ 3*q by linarith [h.ge])
    rw [one_mul] at h₂
    ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
    linarith [hy.2,Real.add_one_le_exp q,h.ge]
  exact_mod_cast (h₁.trans (Nat.le_ceil _))
set_option maxHeartbeats 1600000 in
theorem Large.prec_dispersion (h : Large N q C) (hy : Range q y) :
    361*exp (10*doubling q)*exp (3000*q)^16 ≤ exp (-120*y)^2 * precision y := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (prec_low y)
    (show 0 ≤ exp (-120*y)^2 by positivity))
  rw [← Real.exp_nat_mul (-120*y),← Real.exp_add]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [large_level h.size hy.1,h.k_small,h.ge]
set_option maxHeartbeats 1600000 in
theorem Large.prec_parents (h : Large N q C) (hy : Range q y) :
    100352*exp (3000*q)^8 ≤ exp (-120*y)*middle q*density q := by
  have hh : 10000*exp (5*q) < exp (6*q) := by
    convert exp_step h.size 5 using 1
    norm_num
  have h₁ := exp_le_exp.mpr (show 6*q ≤ 8*q by linarith [h.ge])
  have h₂ := exp_le_exp.mpr (show q ≤ 5*q by linarith [h.ge])
  unfold middle density
  rw [← Real.exp_add,← Real.exp_add]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.poly,h.ge,hy.2]
set_option maxHeartbeats 1600000 in
theorem Large.prec_loss (h : Large N q C) (hy : Range q y) :
    50000*exp (-120*y) ≤ 1 ∧ 3200000*exp (-120*y)*C*L N ≤ exp (-100*y) := by
  have hc := h.const
  have hv := large_level h.size hy.1
  constructor
  · rw [← Real.exp_zero]
    ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
    linarith [h.ge]
  rw [h.log]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]
def baseError (P : Finset ℂ) (q C : ℝ) :=
  discarded P.card (distinctDistances P) C q
set_option maxHeartbeats 1600000 in
theorem Large.slopes (h : Large P.card q C) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (a : Coordinate P) :
    ∃ s E, Extraction P a.val (density q) (baseError P q C) (exp (3000*q)) s E ∧
      ∀ y, Range q y → SlopeBound a E (middle q) (precision y) (exp (-100*y)) := by
  have h₁ : 0 < density q := exp_pos _
  have h₂ : density q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [exp_pos (5*q)])
  have ht : 1 ≤ exp (3000*q) := Real.one_le_exp_iff.mpr (by linarith [h.ge])
  have hs : 1 ≤ side q := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨s,E,he,hh⟩ := (h.start hC a).slopes (M:=side q) hC h.const.nonneg h.middle_ge
    h.pos h₁ h₂ h.density_pos ht h.grid_size (h.discard_small (h.distances hp))
    h.k_big h.k_pos hs h.long
  refine ⟨s,E,he,?_⟩
  intro y hy
  have hv := h.prec_loss hy
  exact (hh _ (prec_pos y) (h.prec_size hy) _ (exp_pos _) hv.1
    (h.prec_dispersion hy) (h.prec_parents hy)).mono Subset.rfl hv.2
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
-- NormalizationCost
theorem Large.w_lower (h : Large N q C) : 1 < exp (-7*q) * N := by
  rw [h.card,← Real.exp_add,Real.one_lt_exp_iff]
  linarith [h.big,h.ge]
set_option maxHeartbeats 1600000 in
theorem Large.w_upper (h : Large N q C) : exp (-7*q) ≤ 1/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),← exp_zero]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.gap (h : Large P.card q C) (hp : ratio P ≤ 1) :
    (distinctDistances P:ℝ) * gapCost P.card C (middle q) (exp (-200*q))
      (exp (-100*firstLevel q)) < exp (-7*q)^4 * P.card := by
  have hc := h.const
  have hd := h.distances hp
  have ht := large_level h.size (le_refl (firstLevel q))
  have hg : Cap (gapCost P.card C (middle q) (exp (-200*q))
      (exp (-100*firstLevel q))) (12*q) := by
    rw [gapCost,middle,Real.log_exp,h.log]
    ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
    simp only [max_def]
    split_ifs <;> linarith [h.size]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]
set_option maxHeartbeats 1600000 in
theorem Large.round (h : Large N q C) (hy : Range q y) :
    4096*(precision y:ℝ) ≤ exp (400*y) := by
  have hv := large_level h.size hy.1
  have := prec_high (by linarith [h.ge] : 1 ≤ y)
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]
set_option maxHeartbeats 1600000 in
theorem Large.rad (h : Large N q C) (hy : Range q y) :
    1000*density q*exp (3000*q)^16 < exp (-y) := by
  unfold density
  have he : 10000*exp q < exp (2*q) := by
    convert exp_step h.size 1 using 1
    all_goals norm_num
  have hh := exp_le_exp.mpr (show 2*q ≤ 5*q by linarith [h.ge])
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge,h.poly,hy.2]
set_option maxHeartbeats 1600000 in
theorem Large.disk_cost (h : Large P.card q C) (hp : ratio P ≤ 1) (hy : Range q y) :
    (distinctDistances P:ℝ) * (64*C*Real.log (middle q) +
      (7744*exp (3000*q)^96/exp (-y))^4*exp (-100*y)) < P.card/16 := by
  have hc := h.const
  have hd := h.distances hp
  rw [middle,Real.log_exp,lt_div_iff₀ (by norm_num : (0:ℝ)<16)]
  conv_rhs => rw [h.card]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size,large_level h.size hy.1]
set_option maxHeartbeats 1600000 in
theorem Large.loss_bound {s : ℝ} {E : Finset ℂ}
    (h : Large P.card q C) (hp : ratio P ≤ 1)
    (he : Extraction P z (density q) (baseError P q C) (exp (3000*q)) s E) :
    ((P \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ 3*P.card ≤ 4*E.card := by
  have hv := h.discard (h.distances hp)
  have hn : (0:ℝ) < P.card := Nat.cast_pos.mpr h.pos
  have hh := he.loss
  unfold baseError at hh
  constructor
  · apply le_of_mul_le_mul_right _ hn
    apply hh.trans
    conv_rhs => rw [h.card,← Real.exp_add,← Real.exp_add]
    ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  apply small_loss he.sub hn hh
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  conv_rhs => rw [h.card,← Real.exp_nat_mul]
  ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]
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
-- Normalization
structure Normalized (a : Coordinate P) (q : ℝ) (S : Finset ℂ) : Prop where
  sub : S ⊆ P
  loss : ((P \ S).card:ℝ) ≤ exp (-6*q)*P.card
  bounded : ∀ x ∈ S, ‖a.val x‖ ≤ exp (400*firstLevel q)
  disk : ∀ y, Range q y → ∀ c : ℂ,
    ((S.filter fun x => exp (400*y)*‖a.val x-c‖ ≤ 1).card:ℝ) < exp (-y)*P.card
  slopes : ∀ y, Range q y → SlopeBound a S (middle q) (precision y) (exp (-100*y))
set_option maxHeartbeats 1600000 in
theorem Large.normalize (h : Large P.card q C) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (a : Coordinate P) :
    ∃ b : Coordinate P, ∃ S, Normalized b q S ∧ b.slope = a.slope ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (a.val x-c)/r := by
  obtain ⟨s,E,he,hs⟩ := h.slopes hp hC a
  obtain ⟨hl,hl'⟩ := h.loss_bound hp he
  have hw : exp (-7*q) * P.card ≤ E.card := by
    have h₁ : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast hl'
    nlinarith [h.w_upper]
  have hr : Range q (firstLevel q) := ⟨le_rfl,h.first⟩
  obtain ⟨b,hb,hc,ht,r,hr',c,hb'⟩ := (hs _ hr).anchor (prec_pos _)
    hC h.const.nonneg h.middle_ge h.pos he.sub h.w_lower hw h.Hδ (exp_pos _)
    (exp_pos _).le (h.gap hp)
  let F := fun x => 4096*(precision (firstLevel q):ℝ) ≤ ‖b.val x‖
  let S := E.filter fun x => ¬ F x
  have hu : S ⊆ E := filter_subset _ _
  have hu' := hu.trans he.sub
  have hs' : ∀ y, Range q y → SlopeBound b E (middle q) (precision y) (exp (-100*y)) := by
    simpa only [SlopeBound,Close,hb] using hs
  refine ⟨b,S,⟨hu',?_,?_,?_,fun y hy => (hs' y hy).mono hu le_rfl⟩,hb,r,hr',c,hb'⟩
  · have heq : (P \ S).card = (P \ E).card + (E.filter F).card := by
      have h₁ := card_sdiff_add_card_eq_card he.sub
      have h₂ := card_sdiff_add_card_eq_card hu'
      have h₃ : (E.filter F).card + S.card = E.card := card_filter_add_card_filter_not _
      omega
    rw [heq,Nat.cast_add]
    apply (add_le_add hl ht.le).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    ((first | apply Erdos89.Cap.mono | apply Erdos89.Cap.out | apply Erdos89.Cap.lt); (focus (repeat' first | assumption | exact Erdos89.Cap.one | apply Erdos89.Cap.unit | apply Erdos89.Cap.neg | apply Erdos89.Cap.div | apply Erdos89.Cap.div_pow | apply Erdos89.Cap.pow | apply Erdos89.Cap.mul | apply Erdos89.Cap.sqrt | apply Erdos89.Cap.add | solve | apply Erdos89.Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.size]
  · intro x hx
    exact (le_of_not_ge (mem_filter.mp hx).2).trans (h.round hr)
  intro y hy x
  have ht' : 512*(precision y:ℝ) ≤ exp (400*y) := by linarith [h.round hy]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu)))
    (he.disk hb' hr' hc h.w_upper h.pos hl' hC h.const.nonneg h.middle_ge (hs' y hy)
      (prec_pos _) ht' (exp_pos _).le (h.disk_cost hp hy) (h.rad hy) (exp_pos _) x)
end Erdos89.Scale
end
end

open Finset Filter Erdos89
open scoped Classical
set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro hs
  obtain ⟨C,hc,hC⟩ := Motion.sparse_of_pairs hs
  filter_upwards [Scale.eventually_large C (by linarith)] with n hn
  rintro P rfl hp
  dsimp only
  intro a s hi h
  let m (g : ℂ × ℂ) : Motion := ⟨g.1,g.2⟩
  let u : Scale.Coordinate P := {
    val := a
    inj := hi
    slope := fun g => s (g.u,g.v)
    rel := by
      rintro g ⟨x,x'⟩ hx ⟨y,y'⟩ hy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      change g.act x = x' at hx'
      change g.act y = y' at hy'
      subst x' y'
      exact h (g.u,g.v) x (mem_product.mp hx).1 (mem_product.mp hx).2 y
        (mem_product.mp hy).1 (mem_product.mp hy).2 }
  obtain ⟨b,S,hb,hslope,r,hr,c,hv⟩ := hn.normalize hp hC u
  refine ⟨S,hb.sub,hb.loss,r,hr,c,?_,?_⟩
  · intro x hx
    have h0 := hb.bounded x hx
    rw [hv x] at h0
    exact h0
  intro y hy hy'
  constructor
  · intro z
    have h0 := hb.disk y ⟨hy,hy'⟩ z
    simp only [hv] at h0
    exact h0
  intro w hw G hg
  have inj : Function.Injective m := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    exact Prod.ext (congrArg Motion.u e) (congrArg Motion.v e)
  have hh : ∀ g ∈ G.image m, Motion.Middle P (Scale.middle (W P.card/100)) g ∧
      Scale.Close b w (Scale.precision y) g := by
    intro g he
    obtain ⟨p,hh,rfl⟩ := mem_image.mp he
    refine ⟨(hg p hh).1,?_⟩
    rw [Scale.Close,hslope]
    exact (hg p hh).2
  have h0 := hb.slopes y ⟨hy,hy'⟩ w hw _ hh
  rw [sum_image inj.injOn] at h0
  exact h0
