import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/-!
从多尺度归一化得到初始圆盘估计。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
section
namespace OMA
open Finset MvPolynomial
open scoped Classical
-- External/GuthKatz
private def partitionDegree : ℕ → ℕ
  | 0 => 0
  | j+1 => partitionDegree j + 3 * 2^(j/3+1)
end OMA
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
def realAxes (ι : Type*) [Fintype ι] : Axes (ι → ℝ) ι where
  coord i := AddMonoidHom.mk' (fun x => x i) (fun _ _ => rfl)
  proj i x := by simpa using norm_le_pi_norm x i
  norm x r hr h := (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2*r)).mpr
    fun i => by have ht : |x i| ≤ r := h i; rw [Real.norm_eq_abs]; linarith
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
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
-- TwoCheap
def disk (P : Finset ℂ) (x : ℂ) (u : ℝ) := P.filter fun y => ‖y-x‖ ≤ u
def Spread (P : Finset ℂ) (H v s : ℝ) : Prop :=
  ∀ x : ℂ, ∀ u : ℝ, v ≤ u → ((disk P x u).card:ℝ) ≤ H*u^s
def label (u : ℝ) (x : ℂ) := Axes.plane.cell (u⁻¹ • x)
end Erdos89.Spatial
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
theorem cells_few (f : α → ℂ) {m : ℕ} (hu : 0 < u)
    (h : ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ m*u) :
    ((T.image fun x => label u (f x)).card:ℝ) ≤ (2*((m:ℝ)+1)+1)^2 := by
  suffices hh : ((T.image fun x => label u (f x)).card:ℝ) ≤ gridCount Bool (m+1) by
    simpa [gridCount] using hh
  apply grid_card
  intro a ha b hb i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply (Axes.plane.gap ..).trans
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu,Nat.cast_succ]
  gcongr
  rw [inv_mul_le_iff₀ hu,mul_comm]
  exact h x hx y hy
end Image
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
def part (E : Finset Segment) (f : Segment → ι) (i : ι) := E.filter fun x => f x = i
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
-- LightBins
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
theorem Coordinate.eq (a : Coordinate P) (hx : x ∈ all P) :
    a.val x.2.1 - a.val x.2.2 = a.slope (ofPair x) * (a.val x.1.1 - a.val x.1.2) :=
  a.rel _ _ (left_mem hx) _ (right_mem hx)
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
def scaledSlope (u : ℂ) (i : ℤ) := u / (exp (i:ℝ):ℂ)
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
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}
open scoped Pointwise
variable {R T s v : ℝ}
-- GridExtraction
theorem loss_card {E : Finset ℂ} (h : E ⊆ P) :
    ((P \ E).card:ℝ) + E.card = P.card := by exact_mod_cast card_sdiff_add_card_eq_card h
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
theorem representatives {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    ∃ A ⊆ S, A.card = (S.image f).card ∧ Set.InjOn f (A : Set α) := by
  obtain ⟨A,ha,he,hf⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=f) S (S.image f)
    (fun _ hx => mem_image.mp hx)
  exact ⟨A,ha,(card_image_iff.mpr he).symm.trans (congrArg Finset.card hf),he⟩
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
def Close (a : Coordinate P) (u : ℂ) (n : ℕ) (g : Motion) : Prop :=
  32*(n:ℝ)*‖a.slope g/u - 1‖ ≤ 1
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
open Erdos89.Additive
variable {T R : ℝ} {k : ℕ}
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
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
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
theorem Large.Hδ (h : Large N q C) : 1/middle q ≤ exp (-200*q)^2 := by
  unfold middle
  rw [← Real.exp_nat_mul]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  have ht := Real.add_one_le_exp (4*q)
  have he : exp (8*q) = exp (4*q) * exp (4*q) := by rw [← Real.exp_add]; ring_nf
  nlinarith [h.size]
theorem Large.q_cap (h : Large N q C) : Cap q (q/128) := by
  refine ⟨h.posq.le,?_⟩
  rw [show q/128 = q/256 + q/256 by ring,Real.exp_add]
  have ht := Real.add_one_le_exp (q/256)
  nlinarith [h.size]
theorem Large.first (h : Large N q C) : firstLevel q ≤ exp q := by
  have := h.q_cap
  unfold firstLevel
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size]
theorem large_level (hq : 10^15 ≤ q) (hy : firstLevel q ≤ y) :
    10^12*q ≤ y := by
  unfold firstLevel at hy
  have h₁ : (10:ℝ)^15 ≤ q^2 := by nlinarith
  have h₂ : 0 ≤ q := by linarith
  linarith [mul_le_mul_of_nonneg_right h₁ h₂]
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
theorem Large.poly (h : Large N q C) : 10^7*q ≤ exp q := by
  have := h.q_cap
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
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
-- Precision
def Range (q y : ℝ) := firstLevel q ≤ y ∧ y ≤ exp q
theorem prec_pos (y : ℝ) : 1 ≤ precision y :=
  Nat.ceil_pos.mpr (exp_pos _)
set_option maxHeartbeats 1600000 in
theorem prec_high (hy : 1 ≤ y) : Cap (precision y) (301*y) :=
  ((Cap.unit _).ceil (show 0 ≤ 300*y by linarith)).mono (by linarith)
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
theorem Large.round (h : Large N q C) (hy : Range q y) :
    4096*(precision y:ℝ) ≤ exp (400*y) := by
  have hv := large_level h.size hy.1
  have := prec_high (by linarith [h.ge] : 1 ≤ y)
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.ge]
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
-- Supply
def Supply (S : Finset ℂ) (G : Motion → Prop) (u v : ℝ) : Prop :=
  ∃ E : Finset Segment, (E.card:ℝ) ≤ u ∧
    ∀ R ⊆ comparisons (S.offDiag \ E) lengthOf,
      (∀ z ∈ R, ¬G (ofPair z)) → (R.card:ℝ) ≤ v
theorem Supply.mono (h : Supply S G u v) (hs : U ⊆ S)
    (hg : ∀ g, G g → G' g) (hu : u ≤ u') (hv : v ≤ v') :
    Supply U G' u' v' := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he.trans hu,?_⟩
  intro R hR hbad
  exact (hr R (hR.trans (comparisons_mono (sdiff_subset_sdiff (offDiag_mono hs)
    Subset.rfl) _)) (fun z hz t => hbad z hz (hg _ t))).trans hv
theorem Supply.prune (h : Supply S G u v)
    (ha : ∀ R ⊆ all S, (∀ z ∈ R, G (ofPair z) ∧ ¬G' (ofPair z)) → (R.card:ℝ) ≤ v') :
    Supply S G' u (v+v') := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he,?_⟩
  intro R hR hbad
  rw [← card_filter_add_card_filter_not (s:=R) (fun z => G (ofPair z)),Nat.cast_add,add_comm]
  exact add_le_add (hr _ ((filter_subset _ _).trans hR) (fun _ hz => (mem_filter.mp hz).2))
    (ha _ ((filter_subset _ _).trans (hR.trans (comparisons_mono sdiff_subset _)))
      fun z hz => ⟨(mem_filter.mp hz).2,hbad z (mem_filter.mp hz).1⟩)
set_option maxHeartbeats 1600000 in
theorem Supply.both (h : Supply S G u v) :
    ∃ (E : Finset Segment) (F : Finset Comparison), (E.card:ℝ) ≤ 2*u ∧ (F.card:ℝ) ≤ 2*v ∧
      ∀ z ∈ comparisons (S.offDiag \ E) lengthOf, z ∉ F →
        G (ofPair z) ∧ G (ofPair (opposite z)) := by
  obtain ⟨E,he,hr⟩ := h
  let F := (comparisons (S.offDiag \ E) lengthOf).filter fun z => ¬G (ofPair z)
  have hf : (F.card:ℝ) ≤ v := hr _ (filter_subset _ _) fun _ hz => (mem_filter.mp hz).2
  refine ⟨E ∪ E.image Prod.swap,F ∪ F.image opposite,?_,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,two_mul]
    exact add_le_add he ((Nat.cast_le.mpr card_image_le).trans he)
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,two_mul]
    exact add_le_add hf ((Nat.cast_le.mpr card_image_le).trans hf)
  intro z hz hn
  have hz' := comparisons_mono (sdiff_subset_sdiff Subset.rfl subset_union_left) lengthOf hz
  have ho : opposite z ∈ comparisons (S.offDiag \ E) lengthOf := by
    have hs := opposite_mem (comparisons_mono sdiff_subset _ hz')
    obtain ⟨_,h₂,he⟩ := mem_comparisons.mp hs
    refine mem_comparisons.mpr ⟨(mem_comparisons.mp hz').1,mem_sdiff.mpr ⟨h₂,?_⟩,he⟩
    intro h
    exact (mem_sdiff.mp (mem_comparisons.mp hz).2.1).2 (mem_union_right _
      (mem_image.mpr ⟨_,h,rfl⟩))
  constructor
  · by_contra ha
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hz',ha⟩))
  by_contra ha
  exact hn (mem_union_right _ (mem_image.mpr ⟨opposite z,mem_filter.mpr ⟨ho,ha⟩,rfl⟩))
set_option maxHeartbeats 1600000 in
theorem Supply.test (h : Supply S G u v) (hs : S ⊆ P) {T : Finset Segment}
    (ht : T ⊆ S ×ˢ S)
    (ha : ∀ R ⊆ all S, (∀ z ∈ R, z.1 ∈ T ∧ z.2 ∈ T ∧ G (ofPair z)) → (R.card:ℝ) ≤ v') :
    (T.card:ℝ) ≤ P.card + u + Real.sqrt ((distinctDistances P:ℝ) * (v+v')) := by
  obtain ⟨E,he,hr⟩ := h
  let A := T ∩ (S.offDiag \ E)
  have hu : T ⊆ S.diag ∪ E ∪ A := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp (ht hxy)
    by_cases hh : x = y
    · subst y;exact mem_union_left _ (mem_union_left _ (mem_diag.mpr ⟨hx,rfl⟩))
    by_cases hb : (x,y) ∈ E
    · exact mem_union_left _ (mem_union_right _ hb)
    exact mem_union_right _ (mem_inter.mpr ⟨hxy,mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hh⟩,hb⟩⟩)
  have hb := ((card_le_card hu).trans (card_union_le _ _)).trans (Nat.add_le_add_right
    (card_union_le _ _) _)
  rw [diag_card] at hb
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hb
  push_cast at hh
  apply hh.trans
  apply add_le_add (add_le_add (Nat.cast_le.mpr (card_le_card hs)) he)
  apply Real.le_sqrt_of_sq_le
  have ht' : A ⊆ S.offDiag := inter_subset_right.trans sdiff_subset
  apply (poor_via_CS (ht'.trans (offDiag_mono hs))).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← card_filter_add_card_filter_not (s:=comparisons A lengthOf)
    (fun z => G (ofPair z)),Nat.cast_add,add_comm]
  apply add_le_add
  · exact hr _ ((filter_subset _ _).trans (comparisons_mono inter_subset_right _))
      fun _ hz => (mem_filter.mp hz).2
  apply ha _ ((filter_subset _ _).trans (comparisons_mono ht' _))
  intro z hz
  obtain ⟨hz',hg⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hz'
  exact ⟨(mem_inter.mp h₁).1,(mem_inter.mp h₂).1,hg⟩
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
theorem Large.outside (h : Large P.card q C) (hC : SparseCount C) :
    Supply P (Middle P (middle q)) 0 (exp (10*q)*P.card^3) := by
  refine ⟨∅,by simp,?_⟩
  intro R hr hbad
  rw [sdiff_empty] at hr
  apply (hC.outside h.const.nonneg h.middle_ge hr hbad).trans
  rw [middle,Real.log_exp]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  have := h.num
  have := h.const
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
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
variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}
-- Band
def Band (q : ℝ) (c : ℂ) : Prop :=
  ‖c‖ ≤ exp (1000*firstLevel q) ∧ 1 ≤ ‖c‖ * exp (1000*firstLevel q)
theorem Band.ne {c : ℂ} (h : Band q c) : c ≠ 0 := by
  intro he
  have hh := h.2
  norm_num [he] at hh
variable {a : Coordinate P}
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
variable {ι : Type*} [Fintype ι]
-- CommonSet
structure Family (P : Finset ℂ) (q : ℝ) (a : ι → Coordinate P)
    (S : Finset ℂ) (G : Motion → Prop) : Prop where
  sub : S ⊆ P
  bounded : ∀ i, ∀ x ∈ S, ‖(a i).val x‖ ≤ exp (400*firstLevel q)
  disk : ∀ i, ∀ y, Range q y → ∀ c : ℂ,
    ((S.filter fun x => exp (400*y)*‖(a i).val x-c‖ ≤ 1).card:ℝ) < exp (-y)*P.card
  slopes : ∀ i, ∀ y, Range q y → SlopeBound (a i) S (middle q) (precision y) (exp (-100*y))
  mid : ∀ g, G g → Middle P (middle q) g
  sep : ∀ g, G g → Function.Injective (fun i => (a i).slope g)
  band : ∀ g, G g → ∀ i, Band q ((a i).slope g)
theorem union_real {α : Type*} [DecidableEq α] (B : ι → Finset α) {x : ℝ}
    (hb : ∀ i, ((B i).card:ℝ) ≤ x) :
    ((univ.biUnion B).card:ℝ) ≤ Fintype.card ι * x := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => hb i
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
-- LinearRows
def rows (I : Finset ι) : Submodule ℂ (ι → ℂ) where
  carrier := { f | ∀ i ∉ I, f i = 0 }
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi,hy i hi]
  smul_mem' := fun c _ hx i hi => by simp [hx i hi]
omit [Fintype ι] in
theorem rows_mono {J : Finset ι} (h : I ⊆ J) : rows I ≤ rows J :=
  fun _ hf i hi => hf i (mt (@h i) hi)
omit [Fintype ι] in
theorem rows_empty (hf : f ∈ rows ∅) : f = 0 :=
  funext fun i => hf i (notMem_empty _)
omit [Fintype ι] in
theorem rows_reduce (hf : f ∈ rows (insert i I)) (hi : f i = 0) : f ∈ rows I := by
  intro j hj
  by_cases h : j = i
  · exact h.symm ▸ hi
  exact hf j (by simp [h,hj])
def moved (a : ι → Coordinate P) (g : Motion) (f : ι → ℂ) : ι → ℂ :=
  fun i => f i * (a i).slope g
omit [Fintype ι] in
theorem rows_moved (hf : f ∈ rows I) : moved a g f ∈ rows I :=
  fun i hi => by simp [moved,hf i hi]
def residual (a : ι → Coordinate P) (g : Motion) (i : ι) (f : ι → ℂ) :=
  moved a g f - (a i).slope g • f
omit [Fintype ι] in
theorem rows_residual (hf : f ∈ rows (insert i I)) : residual a g i f ∈ rows I := by
  apply rows_reduce ((rows _).sub_mem (rows_moved hf) ((rows _).smul_mem _ hf))
  simp [moved,mul_comm]
def along (a : ι → Coordinate P) (f : ι → ℂ) (x : ℂ) : ℂ :=
  f ⬝ᵥ (fun i => (a i).val x)
theorem along_add (x : ℂ) : along a (f+b) x = along a f x + along a b x := add_dotProduct ..
theorem along_sub (x : ℂ) : along a (f-b) x = along a f x - along a b x := sub_dotProduct ..
theorem along_smul (c x : ℂ) : along a (c • f) x = c * along a f x := smul_dotProduct ..
theorem along_moved {t s : Segment} (ht : t ∈ matchesOf (P ×ˢ P) g)
    (hs : s ∈ matchesOf (P ×ˢ P) g) :
    along a f t.2 - along a f s.2 = along a (moved a g f) t.1 - along a (moved a g f) s.1 := by
  simp only [along,← dotProduct_sub]
  simp only [dotProduct,Pi.sub_apply,moved]
  exact sum_congr rfl fun i _ => by rw [(a i).rel _ _ ht _ hs,mul_assoc]
theorem along_residual {t s : Segment} (ht : t ∈ matchesOf (P ×ˢ P) g)
    (hs : s ∈ matchesOf (P ×ˢ P) g) :
    along a (residual a g i f) t.1 - along a (residual a g i f) s.1 =
    (along a f t.2 - along a f s.2) - (a i).slope g * (along a f t.1 - along a f s.1) := by
  rw [along_moved ht hs,residual,along_sub,along_sub,along_smul,along_smul]
  ring
def onPairs (a : ι → Coordinate P) (S : Finset ℂ) : (ι → ℂ) →ₗ[ℂ] (S × S → ℂ) where
  toFun f := fun t => along a f t.1 - along a f t.2
  map_add' := by
    intro f b
    ext1 t
    simp only [along_add,Pi.add_apply]
    abel
  map_smul' := by
    intro c f
    ext1 t
    simp only [along_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sub]
def osc (a : ι → Coordinate P) (S : Finset ℂ) (f : ι → ℂ) := ‖onPairs a S f‖
theorem osc_nonneg (a : ι → Coordinate P) (S : Finset ℂ) (f : ι → ℂ) :
    0 ≤ osc a S f := norm_nonneg _
theorem osc_le (hu : 0 ≤ u) (h : ∀ x ∈ S, ∀ y ∈ S, ‖along a f x-along a f y‖ ≤ u) :
    osc a S f ≤ u :=
  (pi_norm_le_iff_of_nonneg hu).mpr (fun t => h _ t.1.property _ t.2.property)
theorem le_osc (a : ι → Coordinate P) (f : ι → ℂ) (hx : x ∈ S) (hy : y' ∈ S) :
    ‖along a f x-along a f y'‖ ≤ osc a S f :=
  norm_le_pi_norm (onPairs a S f) (⟨x,hx⟩,⟨y',hy⟩)
theorem osc_mono (h : U ⊆ S) : osc a U f ≤ osc a S f :=
  osc_le (osc_nonneg ..) (fun _ hx _ hy => le_osc a f (h hx) (h hy))
theorem osc_smul (a : ι → Coordinate P) (S : Finset ℂ) (c : ℂ) (f : ι → ℂ) :
    osc a S (c • f) = ‖c‖ * osc a S f := by rw [osc,osc,map_smul,norm_smul]
theorem osc_sub (a : ι → Coordinate P) (S : Finset ℂ) (f b : ι → ℂ) :
    osc a S (f-b) ≤ osc a S f + osc a S b := by simp only [osc,map_sub];exact norm_sub_le ..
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
-- Narrowest
def TopRow (I : Finset ι) (i : ι) (f : ι → ℂ) : Prop :=
  f ∈ rows (insert i I) ∧ f i = 1
set_option maxHeartbeats 1600000 in
theorem narrowest (a : ι → Coordinate P) (S : Finset ℂ) (hi : i ∉ I) :
    ∃ f, TopRow I i f ∧ ∀ b ∈ rows (insert i I), ‖b i‖ * osc a S f ≤ osc a S b := by
  let t : ι → ℂ := Pi.single i (1:ℂ)
  have ht : TopRow I i t := by
    refine ⟨fun j hj => ?_,Pi.single_eq_same ..⟩
    exact Pi.single_eq_of_ne (show j ≠ i by intro h;rw [h] at hj;exact hj (mem_insert_self ..)) _
  let R := (rows I).map (onPairs a S)
  obtain ⟨x,hx,he⟩ := R.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,R.zero_mem⟩ (onPairs a S t)
  obtain ⟨r,hr,rfl⟩ := Submodule.mem_map.mp hx
  have hu : rows I ≤ rows (insert i I) := rows_mono (subset_insert ..)
  refine ⟨t-r,⟨(rows _).sub_mem ht.1 (hu hr),by rw [Pi.sub_apply,ht.2,hr i hi,sub_zero]⟩,?_⟩
  intro b hb
  by_cases h : b i = 0
  · simpa only [h,norm_zero,zero_mul] using osc_nonneg a S b
  let c := (b i)⁻¹
  have hh : t-c • b ∈ rows I := by
    apply rows_reduce ((rows _).sub_mem ht.1 ((rows _).smul_mem _ hb))
    simp [ht.2,c,h]
  have hh' : onPairs a S (t-c • b) ∈ R := Submodule.mem_map.mpr ⟨_,hh,rfl⟩
  have hs := (le_of_eq he.symm).trans (Metric.infDist_le_dist_of_mem hh')
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,sub_sub_cancel] at hs
  change osc a S (t-r) ≤ osc a S (c • b) at hs
  rw [osc_smul,show c = (b i)⁻¹ by rfl,norm_inv] at hs
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hs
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
-- RowBasis
def samples (a : ι → Coordinate P) (w : ι → ι → ℂ) (x : ℂ) := fun j => along a (w j) x
def Describes (a : ι → Coordinate P) (w : ι → ι → ℂ) (f c : ι → ℂ) : Prop :=
  ∀ x, along a f x = c ⬝ᵥ samples a w x
def Faithful (a : ι → Coordinate P) (S : Finset ℂ) (I : Finset ι) :=
  ∀ f ∈ rows I, osc a S f = 0 → f = 0
theorem Faithful.mono (h : Faithful a S I) {J : Finset ι} (hj : J ⊆ I) :
    Faithful a S J := fun f hf => h f (rows_mono hj hf)
def Action (a : ι → Coordinate P) (S : Finset ℂ) (I : Finset ι)
    (G : Motion → Prop) (B : ℝ) :=
  ∀ g, G g → ∀ f ∈ rows I, ∀ i, osc a S (residual a g i f) ≤ B * osc a S f
structure Frame (a : ι → Coordinate P) (S : Finset ℂ) (I : Finset ι)
    (G : Motion → Prop) (B D : ℝ) (w : ι → ι → ℂ) : Prop where
  mem : ∀ j, w j ∈ rows I
  off : ∀ j ∉ I, w j = 0
  size : ∀ j, osc a S (w j) ≤ D^I.card
  expand : ∀ b ∈ rows I, ∃ c ∈ rows I, Describes a w b c ∧
    D * ‖c‖ ≤ 3^I.card * osc a S b
  near : ∀ g, G g → ∀ i, ∃ c ∈ rows I, Describes a w (residual a g i (w i)) c ∧
    D * ‖c‖ ≤ 3^I.card * B
theorem Faithful.pivot (h : Faithful a S (insert i I)) (hi : i ∉ I) :
    ∃ f ∈ rows (insert i I), osc a S f = 1 ∧
      ∀ b ∈ rows (insert i I), ∃ c : ℂ, b - c • f ∈ rows I ∧ ‖c‖ ≤ osc a S b := by
  obtain ⟨t,ht,hm⟩ := narrowest a S hi
  have hp : 0 < osc a S t := by
    apply lt_of_le_of_ne (osc_nonneg ..)
    intro he
    have hh := ht.2
    simp [h t ht.1 he.symm] at hh
  let d := (osc a S t:ℂ)
  have hd : d ≠ 0 := by unfold d;exact_mod_cast hp.ne'
  have hd' : ‖d‖ = osc a S t := by simp [d,abs_of_pos hp]
  refine ⟨d⁻¹ • t,(rows _).smul_mem _ ht.1,?_,?_⟩
  · rw [osc_smul,norm_inv,hd',inv_mul_cancel₀ hp.ne']
  intro b hb
  refine ⟨b i*d,rows_reduce ((rows _).sub_mem hb
    ((rows _).smul_mem _ ((rows _).smul_mem _ ht.1))) ?_,?_⟩
  · simp [smul_smul,ht.2,hd]
  rw [norm_mul,hd']
  exact hm b hb
def extendRows (w : ι → ι → ℂ) (f : ι → ℂ) (i : ι) (D : ℝ) (j : ι) : ι → ℂ :=
  (D:ℂ) • (if j = i then f else w j)
theorem eval_extend (h : w i = 0) (x : ℂ) :
    samples a (extendRows w f i D) x = (D:ℂ) •
      (samples a w x + (Pi.single i (along a f x) : ι → ℂ)) := by
  ext1 j
  by_cases he : j = i
  · subst j
    simp [-Complex.coe_smul,samples,extendRows,along_smul,h,show along a 0 x = 0 from zero_dotProduct _]
  simp [-Complex.coe_smul,samples,extendRows,he,along_smul]
theorem desc_extend {c : ι → ℂ} (h : Describes a w b c)
    (hw : w i = 0) (hc : c i = 0) (x : ℂ) :
    c ⬝ᵥ samples a (extendRows w f i D) x = D * along a b x := by
  rw [eval_extend hw,dotProduct_smul,dotProduct_add,dotProduct_single,hc,h]
  simp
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
omit [Fintype ι] in
-- Triangular
theorem residual_smul (a : ι → Coordinate P) (g : Motion) (i : ι)
    (c : ℂ) (f : ι → ℂ) :
    residual a g i (c • f) = c • residual a g i f := by
  ext1 j
  simp only [residual,moved,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
set_option maxHeartbeats 1600000 in
theorem Frame.extend (h : Frame a S I G B D w) (hi : i ∉ I) (hd : 1 ≤ D)
    (hb : 0 ≤ B) (ha : Action a S (insert i I) G B)
    (hf : f ∈ rows (insert i I)) (hs : osc a S f = 1)
    (ht : ∀ b ∈ rows (insert i I), ∃ c : ℂ, b - c • f ∈ rows I ∧ ‖c‖ ≤ osc a S b) :
    Frame a S (insert i I) G B D (extendRows w f i D) := by
  have hu : rows I ≤ rows (insert i I) := rows_mono (subset_insert ..)
  have hw := h.off i hi
  have hd' : 0 < D := by linarith
  have hD : ‖(D:ℂ)‖ = D := by simp [abs_of_pos hd']
  have h₀ : (D:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  constructor
  · intro j
    apply (rows _).smul_mem
    split
    · exact hf
    exact hu (h.mem _)
  · intro j hj
    obtain ⟨hj,hh⟩ := not_or.mp (mt mem_insert.mpr hj)
    simp [extendRows,hj,h.off _ hh]
  · intro j
    rw [extendRows,osc_smul,hD,card_insert_of_notMem hi,pow_succ',mul_le_mul_iff_right₀ hd']
    split
    · exact hs.le.trans (one_le_pow₀ hd)
    exact h.size _
  · intro b hbb
    obtain ⟨c,hc,hc'⟩ := ht b hbb
    obtain ⟨l,hl,he,hl'⟩ := h.expand _ hc
    let v : ι → ℂ := Pi.single i c
    have hv : v ∈ rows (insert i I) := fun j hj =>
      Pi.single_eq_of_ne (show j ≠ i by intro e;rw [e] at hj;exact hj (mem_insert_self ..)) _
    refine ⟨(D:ℂ)⁻¹ • (l+v),(rows _).smul_mem _ ((rows _).add_mem (hu hl) hv),?_,?_⟩
    · intro x
      rw [smul_dotProduct,add_dotProduct,desc_extend he hw (hl i hi),along_sub,along_smul,
        smul_eq_mul]
      have hx : v ⬝ᵥ samples a (extendRows w f i D) x = c * (D * along a f x) := by
        rw [show v = Pi.single i c by rfl,single_dotProduct]
        simp [-Complex.coe_smul,samples,extendRows,along_smul]
      rw [hx]
      field_simp
      ring
    rw [norm_smul,norm_inv,hD,← mul_assoc,mul_inv_cancel₀ hd'.ne',one_mul,
      card_insert_of_notMem hi,pow_succ]
    have hv' : ‖v‖ = ‖c‖ := Pi.norm_single _
    have h₁ := (osc_sub a S b (c • f))
    rw [osc_smul,hs,mul_one] at h₁
    have h₂ := le_mul_of_one_le_left (norm_nonneg l) hd
    have h₃ := mul_le_mul_of_nonneg_left
      (h₁.trans (add_le_add le_rfl hc')) (by positivity : 0 ≤ (3:ℝ)^I.card)
    have h₄ := le_mul_of_one_le_left (osc_nonneg a S b)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=I.card))
    linarith only [norm_add_le l v,hv',h₂,h₃,h₄,hl',hc']
  intro g hg j
  have hh : ∃ c ∈ rows I,
      Describes a w (residual a g j (if j = i then f else w j)) c ∧
      D * ‖c‖ ≤ 3^I.card * B := by
    split
    next e =>
      subst j
      obtain ⟨c,hc,he,ht⟩ := h.expand _ (rows_residual (a:=a) (g:=g) hf)
      have h₁ := ha g hg f hf i
      rw [hs,mul_one] at h₁
      exact ⟨c,hc,he,ht.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))⟩
    exact h.near g hg j
  obtain ⟨c,hc,he,hc'⟩ := hh
  refine ⟨c,hu hc,?_,hc'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (card_le_card (subset_insert i I))) hb)⟩
  intro x
  rw [desc_extend he hw (hc i hi),extendRows,residual_smul,along_smul]
theorem has_frame (h : Faithful a S I) (hd : 1 ≤ D) (hb : 0 ≤ B)
    (ha : Action a S I G B) : ∃ w, Frame a S I G B D w := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => (rows _).zero_mem,fun _ _ => rfl,?_,?_,?_⟩
    · simp [osc]
    · intro b hh
      obtain rfl := rows_empty hh
      refine ⟨0,(rows _).zero_mem,?_,?_⟩
      · intro x; simp [along]
      simp [osc]
    intro g _ i
    refine ⟨0,(rows _).zero_mem,?_,?_⟩
    · intro x
      have hh : moved a g 0 = 0 := by ext;simp [moved]
      simp [residual,hh,along]
    simp [hb]
  | @insert i I hi ih =>
    obtain ⟨w,hw⟩ := ih (h.mono (subset_insert ..))
      (fun g hg _ h' => ha g hg _ (rows_mono (subset_insert ..) h'))
    obtain ⟨f,hf,hs,ht⟩ := h.pivot hi
    exact ⟨_,hw.extend hi hd hb ha hf hs ht⟩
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
-- FrameAction
def complexAxes (ι : Type*) [Fintype ι] : Axes (ι → ℂ) (ι × Bool) where
  coord i := AddMonoidHom.mk' (fun z => Axes.plane.coord i.2 (z i.1))
    (fun _ _ => map_add _ _ _)
  proj i z := (Axes.plane.proj i.2 (z i.1)).trans (norm_le_pi_norm z _)
  norm z r hr h := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*r)).mpr
    fun i => Axes.plane.norm _ _ hr (fun j => h (i,j))
theorem dot_norm (c t : ι → ℂ) : ‖c ⬝ᵥ t‖ ≤ Fintype.card ι * ‖c‖ * ‖t‖ := by
  rw [dotProduct,mul_assoc,← card_univ,← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le ..).trans
  exact sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
theorem Coordinate.opp (a : Coordinate P) {t : Comparison} (ht : t ∈ all P) :
    a.slope (ofPair (opposite t)) = - a.slope (ofPair t) := by
  obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp (mem_comparisons.mp ht).1
  have hne : a.val t.1.1 - a.val t.1.2 ≠ 0 :=
    sub_ne_zero.mpr (fun e => hn (a.inj h₁ h₂ e))
  apply mul_right_cancel₀ hne
  rw [neg_mul,← a.eq ht,neg_sub]
  exact (a.eq (opposite_mem ht)).symm
def transform (a : ι → Coordinate P) (g : Motion) (c : ι → ι → ℂ) :
    (ι → ℂ) →+ (ι → ℂ) :=
  AddMonoidHom.mk' (fun t j => (a j).slope g * t j + c j ⬝ᵥ t) (by
    intro x y
    ext1 j
    simp only [Pi.add_apply,dotProduct_add,mul_add]
    abel)
variable {R : ℝ} {c : ι → ι → ℂ}
set_option maxHeartbeats 1600000 in
theorem transform_bounds (hr : 1 ≤ R)
    (hh : ∀ i, ‖(a i).slope g‖ ≤ R ∧ 1 ≤ ‖(a i).slope g‖ * R)
    (hc : ∀ i, Fintype.card ι * ‖c i‖ * (2*R) ≤ 1) (t : ι → ℂ) :
    ‖transform a g c t‖ ≤ 2*R*‖t‖ ∧ ‖t‖ ≤ 2*R*‖transform a g c t‖ := by
  have hr' : 0 < R := by linarith
  have he (i) : 2*R * ‖c i ⬝ᵥ t‖ ≤ ‖t‖ := by
    linarith only [mul_le_mul_of_nonneg_left (dot_norm (c i) t) (show 0 ≤ 2*R by positivity),
      mul_le_mul_of_nonneg_right (hc i) (norm_nonneg t)]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have h₁ := mul_le_mul (hh i).1 (norm_le_pi_norm t i) (norm_nonneg _) hr'.le
    have h₂ := le_mul_of_one_le_left (norm_nonneg (c i ⬝ᵥ t)) (show 1 ≤ 2*R by linarith)
    linarith only [h₁,h₂,he i,le_mul_of_one_le_left (norm_nonneg t) hr]
  have h₁ : ‖t‖ ≤ R*‖transform a g c t‖ + ‖t‖/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have h₂ := le_mul_of_one_le_left (norm_nonneg (t i)) (hh i).2
    have h₃ : ‖(a i).slope g * t i‖ ≤ ‖transform a g c t‖ + ‖c i ⬝ᵥ t‖ := by
      apply le_trans _ (add_le_add (norm_le_pi_norm (transform a g c t) i) le_rfl)
      change _ ≤ ‖(a i).slope g * t i + c i ⬝ᵥ t‖ + _
      simpa using norm_sub_le ((a i).slope g * t i + c i ⬝ᵥ t) (c i ⬝ᵥ t)
    rw [norm_mul] at h₃
    linarith only [h₂,he i,mul_le_mul_of_nonneg_left h₃ hr'.le]
  linarith
theorem transform_eq (he : ∀ i, Describes a w (residual a g i (w i)) (c i))
    {s t : Segment} (ht : t ∈ matchesOf (P ×ˢ P) g)
    (hs : s ∈ matchesOf (P ×ˢ P) g) :
    samples a w t.2 - samples a w s.2 =
      transform a g c (samples a w t.1 - samples a w s.1) := by
  ext1 i
  change along a (w i) t.2 - along a (w i) s.2 =
    (a i).slope g * (along a (w i) t.1 - along a (w i) s.1)
      + c i ⬝ᵥ (samples a w t.1 - samples a w s.1)
  rw [dotProduct_sub,← he i,← he i (s.1),along_residual ht hs]
  ring
set_option maxHeartbeats 1600000 in
theorem Frame.actions (h : Frame a S I G B D w) (hs : S ⊆ P)
    (hd : 0 < D) (hr : 1 ≤ R)
    (hh : ∀ g, G g → ∀ i, ‖(a i).slope g‖ ≤ R ∧ 1 ≤ ‖(a i).slope g‖ * R)
    (hk : Fintype.card ι * (3^I.card * B) * (2*R) ≤ D) :
    ∃ F : Motion → ((ι → ℂ) →+ (ι → ℂ)),
    ∀ t ∈ all S, G (ofPair t) →
      Axes.Acts S (samples a w) (samples a w) (ofPair t) (F (ofPair t)) (2*R) ∧
      Axes.Acts S (samples a w) (samples a w) (ofPair (opposite t)) (-(F (ofPair t))) (2*R) := by
  choose! m hm he hm' using h.near
  refine ⟨fun g => transform a g (m g),?_⟩
  intro t ht hg
  let g := ofPair t
  have hl (j) : Fintype.card ι * ‖m g j‖ * (2*R) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hd
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm' g hg j) (Nat.cast_nonneg (Fintype.card ι): (0:ℝ) ≤ _))
      (show 0 ≤ 2*R by linarith)
    linarith only [h₁,hk]
  have hb := transform_bounds hr (hh _ hg) hl
  have hu {x : Segment} {g : Motion} (hx : x ∈ matchesOf (S ×ˢ S) g) :
      x ∈ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hs hs) hx
  refine ⟨⟨by linarith,fun x => (hb x).1,fun x => (hb x).2,
    fun _ hx _ hy => transform_eq (he _ hg) (hu hx) (hu hy)⟩,by linarith,
    fun x => by rw [AddMonoidHom.neg_apply,norm_neg];exact (hb x).1,
    fun x => by rw [AddMonoidHom.neg_apply,norm_neg];exact (hb x).2,?_⟩
  intro x hx y hy
  have ht' := comparisons_mono (offDiag_mono hs) _ ht
  ext1 i
  rw [AddMonoidHom.neg_apply,Pi.neg_apply]
  change along a (w i) x.2 - along a (w i) y.2 =
    -((a i).slope g * (along a (w i) x.1 - along a (w i) y.1)
      + m g i ⬝ᵥ (samples a w x.1 - samples a w y.1))
  have hneg : moved a (ofPair (opposite t)) (w i) = -moved a g (w i) := by
    ext1 j
    simp [moved,(a j).opp ht',g]
  rw [along_moved (hu hx) (hu hy),hneg,dotProduct_sub,← he _ hg i,← he _ hg i y.1,
    residual,along_sub,along_sub,along_smul,along_smul]
  simp only [along,neg_dotProduct]
  ring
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
-- WitnessCells
def neighborhood (Y : Finset ℂ) := d.U.filter fun x => d.X x ∈ Y.image d.X
omit [DecidableEq κ] in
theorem neighborhood_size (Y : Finset ℂ) :
    ((d.neighborhood Y).card:ℝ) = ∑ i ∈ Y.image d.X, d.sizeX i := by
  have hm : Set.MapsTo d.X ↑(d.neighborhood Y) ↑(Y.image d.X) :=
    fun _ hx => (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : (d.neighborhood Y).filter (fun x => d.X x = i) = d.src i := by
    ext x
    simp only [src,neighborhood,mem_filter]
    exact ⟨fun ⟨h,h'⟩ => ⟨h.1,h'⟩,fun ⟨h,e⟩ => ⟨⟨h,e.symm ▸ hi⟩,e⟩⟩
  rw [he];rfl
variable {d} {Y : Finset ℂ}
set_option maxHeartbeats 1600000 in
theorem regular_hits (ht : 1 ≤ T) (hk : 0 < mass P g)
    (hv : d.Valence b g) (hy : Y ⊆ d.U) {R : Finset Segment} (hr : R ⊆ d.hits g)
    (hg : ∀ r ∈ R, r.1 ∈ Y ∧ d.Regular P T g (d.labels r)) :
    (R.card:ℝ) * P.card ≤ mass P g * T^3 * (b * (d.neighborhood Y).card) := by
  let A := R.image d.labels
  have ha : A ⊆ d.edges g := image_mono _ hr
  have hs : Y.image d.X ⊆ d.rows := image_mono _ hy
  have hm : ∀ c ∈ A, c.1 ∈ Y.image d.X := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact mem_image_of_mem _ (hg _ hr).1
  have hl : ∑ c ∈ A, d.sizeX c.1 ≤ b * (d.neighborhood Y).card := by
    rw [neighborhood_size]
    apply sum_weight_le (f:=Prod.fst) hm _ _ (fun i hi => (d.sizeX_pos (hs hi)).le)
    exact fun i hi => (Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ ha))).trans (hv.row i (hs hi))
  have h₀ : 0 ≤ T := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [card_eq_sum_card_fiberwise (s:=R) (t:=A) (f:=d.labels) (fun _ h => mem_image_of_mem _ h),
    Nat.cast_sum,sum_mul,mul_sum]
  apply sum_le_sum
  intro c hc
  have hh : ((R.filter fun r => d.labels r = c).card:ℝ) ≤ d.count g c := by
    unfold count pop
    rw [← hits_fiber]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hr))
  apply (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans
  have he := ha hc
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
  exact ((hg _ hr).2.compare hk ht he).2.2.1
set_option maxHeartbeats 1600000 in
theorem seen (ht : 1 ≤ T) (hk : 0 < mass P g) (hv : d.Valence b g)
    (hy : Y ⊆ d.U) {M : ℝ} (hm : 0 < M)
    (he : 2*M*(d.rejects P T g).card ≤ mass P g)
    {R : Finset Segment} (hr : R ⊆ d.hits g) (hr' : mass P g ≤ M*R.card)
    (hh : ∀ r ∈ R, r.1 ∈ Y) :
    (P.card:ℝ) ≤ 2*M*T^3*b*(d.neighborhood Y).card := by
  let A := R \ d.rejects P T g
  have h₁ : mass P g ≤ 2*M*A.card := by
    have h₂ : (R.card:ℝ) ≤ A.card + ((d.rejects P T g).card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s:=R) (t:=d.rejects P T g))
    linarith [mul_le_mul_of_nonneg_left h₂ hm.le]
  have hu : A ⊆ R := sdiff_subset
  have h₃ := regular_hits ht hk hv hy (hu.trans hr) (fun r h =>
    ⟨hh _ (hu h),by
      by_contra hn
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hr (hu h),hn⟩)⟩)
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg P.card : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left h₃ hm.le]
set_option maxHeartbeats 1600000 in
theorem reject_cost (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hg : ∀ g ∈ G, ‖g.u‖ = 1 ∧ 2 ≤ mass P g ∧ d.Ready P b T g) :
    ∑ g ∈ G, ((d.rejects P T g).card:ℝ) * mass P g * T ≤
      96 * b * C * L P.card * P.card^3 := by
  apply le_trans (b := ∑ g ∈ G, (4*b*(mass P g)^2 + P.card*d.cost g))
  · apply sum_le_sum
    intro g h
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (hg g h).2.1
    exact rejects_le ht hb hn hd hk (hg g h).2.2.1 (hg g h).2.2.2
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hl := log_scale_nonneg P.card
  have hb' : 0 ≤ b := by linarith
  have hu := fun g hg' => (hg g hg').1
  have ht₁ := hC.second hc hu (fun g h => (hg g h).2.1)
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
def factor (q : ℝ) := exp (300*q)
def Visible (P S : Finset ℂ) (q : ℝ) (g : Motion) :=
  mass P g ≤ factor q * mass S g
set_option maxHeartbeats 1600000 in
theorem Regime.rare (h : Regime P q C) (hr : R ⊆ all P)
    (hh : ∀ z ∈ R, right z ∈ S ×ˢ S ∧ ¬Visible P S q (ofPair z)) :
    (R.card:ℝ) ≤ (P.card:ℝ)^3 := by
  have hx := image_scale hr
  have hb := h.incidences.second h.const.nonneg (fun g hg => (hx g hg).1)
    (fun g hg => (hx g hg).2)
  have hf : 0 < factor q := exp_pos _
  have he := motion_fibers hr (G:=R.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => P ×ˢ P) (fun _ => S ×ˢ S)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hr hz))).1) (fun _ hz => (hh _ hz).1)
  simp_rw [pop_full] at he
  apply le_of_mul_le_mul_left _ hf
  apply (mul_le_mul_of_nonneg_left he hf.le).trans
  rw [mul_sum]
  apply le_trans _ (hb.trans ?_)
  · apply sum_le_sum
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    rw [sq,mul_left_comm]
    have hj : factor q * mass S (ofPair z) ≤ mass P (ofPair z) :=
      le_of_not_ge (hh _ hz).2
    exact mul_le_mul_of_nonneg_left hj (by unfold mass; positivity)
  rw [mul_right_comm,h.log]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold factor
  have hc := h.const
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
theorem Supply.visible (h : Supply S G u v) (hr : Regime P q C) (hs : S ⊆ P) :
    Supply S (fun g => G g ∧ Visible P S q g) u (v+P.card^3) := by
  apply h.prune
  intro R hR hh
  apply hr.rare (hR.trans (comparisons_mono (offDiag_mono hs) _))
  exact fun z hz => ⟨(mem_matchesOf.mp (right_mem (hR hz))).1,
    fun t => (hh z hz).2 ⟨(hh z hz).1,t⟩⟩
set_option maxHeartbeats 1600000 in
theorem Supply.screen {α β : Type*} [DecidableEq α] [DecidableEq β]
    {d : Cells α β} (h : Supply S G u v) (hr : Regime P q C)
    (hs : S ⊆ d.U) (hd : d.U ⊆ P) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hm : 0 < M) (he : 2*M*(96*b*C*L P.card) ≤ T)
    (hrd : ∀ z ∈ all S, G (ofPair z) → d.Ready P b T (ofPair z)) :
    Supply S (fun g => G g ∧ 2*M*(d.rejects P T g).card ≤ mass P g)
       u (v+P.card^3) := by
  apply h.prune
  intro R hR hh
  have hR' := hR.trans (comparisons_mono (offDiag_mono (hs.trans hd)) _)
  have hg (g) (hg : g ∈ R.image ofPair) : ‖g.u‖ = 1 ∧ 2 ≤ mass P g ∧ d.Ready P b T g := by
    have he := image_scale hR' g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ⟨he.1,he.2,hrd _ (hR hz) (hh z hz).1⟩
  have h₁ := Cells.reject_cost hr.incidences hr.const.nonneg ht hb hr.pos hd hg
  have ht' : 0 < T := by linarith
  apply (count_motions hR').trans
  apply le_of_mul_le_mul_right _ ht'
  rw [sum_mul]
  apply le_trans (b := 2*M*(∑ g ∈ R.image ofPair,
    ((d.rejects P T g).card:ℝ)*mass P g*T))
  · rw [mul_sum]
    apply sum_le_sum
    intro g hg'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg'
    have hh' : mass P (ofPair z) ≤ 2*M*(d.rejects P T (ofPair z)).card :=
      le_of_not_ge (fun h => (hh z hz).2 ⟨(hh z hz).1,h⟩)
    rw [sq,← mul_assoc,← mul_assoc]
    gcongr
    · unfold mass; positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,
    mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (P.card:ℝ)^3 by positivity)]
def Occurs (S : Finset ℂ) (g : Motion) := ∃ z ∈ all S, ofPair z = g
theorem Supply.occurs (h : Supply S G u v) :
    Supply S (fun g => G g ∧ Occurs S g) u v := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he,?_⟩
  intro R hR hb
  exact hr R hR fun z hz hg => hb z hz
    ⟨hg,z,comparisons_mono sdiff_subset _ (hR hz),rfl⟩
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
open scoped Pointwise
variable {α β : Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β]
    {d : Cells α β} {E : Finset ℂ} {X : ℂ → α}
-- RegularGrid
def regularSet (S : Finset ℂ) (G : Motion → Prop) :=
  (all S).filter fun z => G (ofPair z) ∧ G (ofPair (opposite z))
theorem Supply.cover (h : Supply d.U G u v)
    (he : d.Qualified P b T (regularSet d.U G)) :
    ∃ A : Finset Segment, (A.card:ℝ) ≤ 2*u ∧ d.Cover P b T A 1 (2*v) := by
  obtain ⟨A,F,ha,hf,hr⟩ := h.both
  refine ⟨A,ha,⟨{d.Y},fun _ => regularSet d.U G,F,by simp,hf,?_,?_⟩⟩
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    exact he
  intro z hz
  by_cases ht : z ∈ F
  · exact mem_union_left _ ht
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨d.Y,mem_singleton_self _,mem_filter.mpr ⟨comparisons_mono sdiff_subset _ hz,hr z hz ht⟩⟩)
structure Uniform (P S : Finset ℂ) (X : ℂ → α) (T : ℝ) : Prop where
  flat : ∀ i ∈ S.image X, ((S.image X).card:ℝ) * (S.filter fun x => X x = i).card
    ≤ T^16 * P.card
  growth : (((S.image X)-(S.image X)).card:ℝ) ≤ 64*T^80 * (S.image X).card
omit [DecidableEq β] in
theorem uniform_of_retain (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card)
    (hp : 0 < P.card) (hn : P.card ≤ 4*(d.retain P T).card) :
    Uniform P (d.retain P T) d.X T := by
  refine ⟨?_,Cells.small_doubling hd hu hp hn⟩
  intro i hi
  rw [d.retain_fiber _ _ _ hi]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact Cells.retained_upper hd hx
def Covers (P S : Finset ℂ) (X : ℂ → α) (q T : ℝ) (g : Motion) :=
  ∀ Y ⊆ S, mass P g ≤ factor q * pop (Y ×ˢ S) g →
    ((S.image X).card:ℝ) ≤ T^22 * (Y.image X).card
set_option maxHeartbeats 1600000 in
theorem covers_of_retain (ht : 2 ≤ T) (hb : b ≤ T) (hm : factor q ≤ T)
    (hd : d.U ⊆ P) (hn : 0 < P.card)
    (hg : 0 < mass P g) (hv : d.Valence b g)
    (he : 2*factor q*(d.rejects P T g).card ≤ mass P g) :
    Covers P (d.retain P T) d.X q T g := by
  intro Y hy hmass
  have ht' : 0 < T := by linarith
  have hl := d.retain_sub P T
  have hs := Cells.seen (by linarith : 1 ≤ T) hg hv (hy.trans hl)
    (show 0 < factor q from exp_pos _) he
    (filter_subset_filter _ (product_subset_product (hy.trans hl) hl)) hmass
    (fun _ hr => (mem_product.mp (mem_matchesOf.mp hr).1).1)
  have hu : d.width P T * (d.neighborhood Y).card ≤ (Y.image d.X).card * (T^16*P.card) := by
    rw [Cells.neighborhood_size,mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact Cells.retained_upper hd (hy hx)
  have ha : (P.card:ℝ) ≤ T^6 * (d.neighborhood Y).card := by
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 2*factor q*T^3*T := mul_le_mul_of_nonneg_left hb (by unfold factor; positivity)
      _ ≤ T*T*T^3*T := by gcongr; unfold factor; positivity
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
  change d.width P T * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left ha (d.width_nonneg P T),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ T^6 by positivity)]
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
-- Heights
def level (q j : ℝ) := exp (j*q/10000)
def mesh (q : ℝ) := exp (level q 22)
def growth (q : ℝ) := exp (level q 5)
def actionBound (q : ℝ) := exp (level q 16)
def detection (q : ℝ) := exp (level q 14)
def expense (q : ℝ) (P : Finset ℂ) := exp (-16*q)*P.card^2
def toll (P : Finset ℂ) := (P.card:ℝ)^3
def Limit (P : Finset ℂ) (q v : ℝ) := v ≤ exp (26*q) * toll P
theorem level_pos (q j : ℝ) : 0 < level q j := exp_pos _
theorem level_add (q i j : ℝ) : level q (i+j) = level q i * level q j := by
  unfold level;rw [← exp_add];ring_nf
variable {j k : ℝ}
theorem Large.very_small (h : Large N q C) : Cap q (q/1000000) := by
  refine ⟨h.posq.le,?_⟩
  rw [show q/1000000 = q/2000000 + q/2000000 by ring,Real.exp_add]
  have ht := Real.add_one_le_exp (q/2000000)
  nlinarith [h.size]
theorem Large.next (h : Large N q C) (j : ℝ) :
    10^12 * level q j ≤ level q (j+1) := by
  unfold level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size]
theorem Large.level_mono (h : Large N q C) (hj : j ≤ k) : level q j ≤ level q k :=
  Real.exp_le_exp.mpr (by gcongr; exact h.posq.le)
theorem Large.level_ge (h : Large N q C) (hj : 1 ≤ j) : 10^12 * q ≤ level q j := by
  apply le_trans _ (h.level_mono hj)
  have := h.very_small
  unfold level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
theorem Large.step (h : Large N q C) (hj : j+1 ≤ k) :
    10^12*level q j ≤ level q k := (h.next j).trans (h.level_mono hj)
theorem Large.level_range (h : Large N q C) (hj : 1 ≤ j) (hk : j ≤ 10000) :
    Range q (level q j) := by
  have hq := h.very_small
  constructor
  · unfold firstLevel level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.ge,h.size,mul_le_mul_of_nonneg_right hj h.posq.le]
  unfold level
  rw [exp_le_exp];linarith [mul_le_mul_of_nonneg_right hk h.posq.le]
theorem Large.first_small (h : Large N q C) : 10000*firstLevel q ≤ level q 1 := by
  have hq := h.very_small
  unfold firstLevel level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
theorem Large.growth_ge (h : Large N q C) : factor q ≤ growth q := by
  unfold growth factor
  rw [exp_le_exp]
  linarith [h.ge,h.level_ge (show (1:ℝ) ≤ 5 by norm_num)]
theorem Large.two_factor (h : Large N q C) : 2 ≤ factor q := by
  unfold factor
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.supply_small (h : Large P.card q C) (hp : ratio P ≤ 1)
    (hv : Limit P q v) (hv' : Limit P q v') :
    (P.card:ℝ) + 2*expense q P + Real.sqrt ((distinctDistances P:ℝ)*(2*v+v')) ≤
      exp (-11*q)*P.card^2 := by
  have hd := h.distances hp
  have hn := h.num
  have hh : 2*v+v' ≤ 2*(exp (26*q)*toll P) + exp (26*q)*toll P :=
    add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) hv'
  apply le_trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))))
  unfold expense toll
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.size,h.big]
theorem Supply.small (h : Supply S G (expense q P) v) (hr : Regime P q C)
    (hs : S ⊆ P) (hv : Limit P q v) (hv' : Limit P q v')
    {A : Finset Segment} (ha : A ⊆ S ×ˢ S)
    (hh : ∀ R ⊆ all S, (∀ z ∈ R, z.1 ∈ A ∧ z.2 ∈ A ∧ G (ofPair z)) → (R.card:ℝ) ≤ v') :
    (A.card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  have hn : 0 ≤ v := by
    obtain ⟨E,_,ht⟩ := h
    simpa using ht ∅ (empty_subset _) (by simp)
  apply (h.test hs ha hh).trans
  apply le_trans _ (hr.supply_small hr.ratio_le hv hv')
  have : 0 ≤ expense q P := by unfold expense;positivity
  gcongr <;> linarith
theorem Large.limit_toll (h : Large P.card q C) : Limit P q (toll P) := by
  apply le_mul_of_one_le_left (by unfold toll;positivity)
  apply Real.one_le_exp_iff.mpr
  linarith [h.ge]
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
open scoped Pointwise
variable {α β : Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β]
    {d : Cells α β} {E : Finset ℂ} {X : ℂ → α}
-- UniformCost
theorem Large.prune_cost (h : Large N q C) (hb : Cap b (level q 3)) :
    2*factor q*(96*b*C*L N) ≤ growth q := by
  have hc := h.const
  rw [h.log,growth,factor]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.ge,h.size,h.level_ge (show (1:ℝ) ≤ 3 by norm_num),
    h.step (show (3:ℝ)+1 ≤ 5 by norm_num)]
theorem Large.uniform_cost (h : Large P.card q C) (hb : Cap b (level q 3)) :
    Limit P q (1*(304*b^3*C*L P.card*P.card^3)/growth q) := by
  have hn := h.num
  have hc := h.const
  rw [h.log,Limit,toll,growth]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.ge,h.size,h.level_ge (show (1:ℝ) ≤ 3 by norm_num),
    h.step (show (3:ℝ)+1 ≤ 5 by norm_num)]
theorem Supply.poor (h : Supply d.U G (expense q P) v) (hr : Regime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G)) :
    ((d.poor P (growth q)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  obtain ⟨A,ha,hcov⟩ := h.cover he
  apply (hcov.poor_le hr.incidences hr.const.nonneg
    (by linarith [hr.two_factor,hr.growth_ge]) hb' hr.pos hd).trans
  exact (add_le_add (add_le_add le_rfl ha) le_rfl).trans
    (hr.supply_small hr.ratio_le hv (hr.uniform_cost hb))
set_option maxHeartbeats 1600000 in
theorem Supply.retain (h : Supply d.U G (expense q P) v) (hr : Regime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G))
    (hu : P.card ≤ 2*d.U.card) :
    ((d.U \ d.retain P (growth q)).card:ℝ) ≤ exp (-10*q)*P.card ∧
    Uniform P (d.retain P (growth q)) d.X (growth q) := by
  have hp := h.poor hr hd hv hb hb' he
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (d.retention_loss P (growth q))
  push_cast at hl
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hr.pos
  have hu' : (P.card:ℝ) ≤ 2*d.U.card := by exact_mod_cast hu
  have ht : ((d.U \ d.retain P (growth q)).card:ℝ) ≤ exp (-10*q)*P.card := by
    have hh : 8*exp (-11*q) ≤ exp (-10*q) := by ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [hr.size]
    apply le_of_mul_le_mul_right _ hn
    linarith only [mul_le_mul_of_nonneg_left hu'
      (Nat.cast_nonneg (d.U \ d.retain P (growth q)).card : (0:ℝ) ≤ _),
      hl,hp,mul_le_mul_of_nonneg_right hh (sq_nonneg (P.card:ℝ))]
  refine ⟨ht,uniform_of_retain hd hu hr.pos ?_⟩
  have hh : 4*exp (-10*q) ≤ 1 := by
    rw [← exp_zero];((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [hr.size]
  rw [card_sdiff_of_subset (d.retain_sub _ _),
    Nat.cast_sub (card_le_card (d.retain_sub _ _))] at ht
  have ht' : (P.card:ℝ) ≤ 4*(d.retain P (growth q)).card := by
    linarith [mul_le_mul_of_nonneg_right hh hn.le]
  exact_mod_cast ht'
set_option maxHeartbeats 1600000 in
theorem Supply.uniform (h : Supply d.U G (expense q P) v) (hr : Regime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G))
    (hu : P.card ≤ 2*d.U.card)
    (hready : ∀ z ∈ all d.U, G (ofPair z) → d.Ready P b (growth q) (ofPair z)) :
    ∃ E ⊆ d.U, ((d.U \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ Uniform P E d.X (growth q) ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g ∧ Covers P E d.X q (growth q) g ∧
        Visible P E q g) ∧ Supply E G' (expense q P) (v+2*toll P) := by
  obtain ⟨hl,hm⟩ := h.retain hr hd hv hb hb' he hu
  have ht : 2 ≤ growth q := hr.two_factor.trans hr.growth_ge
  have hm' : b ≤ growth q := hb.out (hr.level_mono (by norm_num))
  have hx := ((h.screen hr Subset.rfl hd (by linarith) hb' (exp_pos _)
    (hr.prune_cost hb) hready).occurs.mono (d.retain_sub P (growth q)) (fun _ hg => hg)
      le_rfl le_rfl).visible hr ((d.retain_sub _ _).trans hd)
  rw [show v+P.card^3+P.card^3 = v+2*toll P by unfold toll;ring] at hx
  refine ⟨_,d.retain_sub P (growth q),hl,hm,_,?_,hx⟩
  rintro g ⟨⟨⟨hg,he⟩,z,hz,rfl⟩,hh⟩
  have hk := k_ge_two (comparisons_mono (offDiag_mono hd) _ hz)
  exact ⟨hg,covers_of_retain ht hm' hr.growth_ge hd hr.pos (Nat.cast_pos.mpr (by omega))
    (hready z hz hg).1 he,hh⟩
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
-- FrameSize
def Size (q : ℝ) (ι : Type*) [Fintype ι] := Cap (Fintype.card ι) (q/10000)
set_option maxHeartbeats 1600000 in
theorem Size.sub (h : Size q ι) (I : Finset ι) : Cap I.card (q/10000) :=
  ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_univ I)).trans (Cap.le h)⟩
set_option maxHeartbeats 1600000 in
theorem Size.pow (h : Size q ι) (hl : Large N q C) (I : Finset ι)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap (x^I.card) (level q 2) := by
  have hn := h.sub I
  apply ((Cap.small hx hx').pow I.card).mono
  unfold level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [hl.size]
set_option maxHeartbeats 1600000 in
theorem Size.power (h : Size q ι) (_hl : Large N q C) (I : Finset ι) (j : ℝ) :
    Cap (exp (level q j)^I.card) (level q (j+1)) := by
  have hn := h.sub I
  apply ((Cap.unit _).pow I.card).mono
  unfold level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith
theorem Large.frame_error (h : Large N q C) (hs : Size q ι) (I : Finset ι) :
    Fintype.card ι * (3^I.card * actionBound q) * (2*exp (level q 1)) ≤ mesh q := by
  have hm := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  unfold Size at hs
  unfold actionBound mesh
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.level_mono (show (1:ℝ) ≤ 2 by norm_num),h.level_mono (show (2:ℝ) ≤ 16 by norm_num),
    h.step (show (16:ℝ)+1 ≤ 22 by norm_num)]
theorem Large.frame_radius (h : Large N q C) :
    2*(2*exp (level q 1))+4 ≤ exp (level q (3/2)) := by
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);rw [max_def]
  have ht : 1000*level q 1 ≤ level q (3/2) := by
    unfold level;((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
  split <;> linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num)]
set_option maxHeartbeats 1600000 in
theorem Size.grid_count (h : Size q ι) (hl : Large N q C) {j : ℝ} (hj : 1 ≤ j) :
    Cap (gridCount (ι × Bool) ⌈exp (level q j)⌉₊) (level q (j+3/2)) := by
  have ha := (Cap.unit (level q j)).ceil (level_pos _ _).le
  have hb : Cap (2*(⌈exp (level q j)⌉₊:ℝ)+1) (2*level q j) := by
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [hl.size,hl.level_ge hj]
  rw [gridCount,Fintype.card_prod,Fintype.card_bool]
  apply (hb.pow _).mono
  push_cast
  unfold level Size at *
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [hl.size]
set_option maxHeartbeats 1600000 in
theorem Frame.count (hf : Frame a S I G B (mesh q) w)
    (h : Large N q C) (hs : Size q ι) :
    Cap ((complexAxes ι).data S (samples a w) (samples a w)).rows.card (level q (24+3/2)) := by
  have hh := hs.grid_count h (show (1:ℝ) ≤ 24 by norm_num)
  refine ⟨Nat.cast_nonneg _,le_trans (grid_card ?_) hh.le⟩
  intro t ht s hs' j
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hs'
  apply le_trans ((complexAxes ι).gap _ _ j)
  apply le_trans _ (Nat.le_ceil _)
  have hu : ‖samples a w x - samples a w y‖ ≤ (mesh q)^I.card :=
    (pi_norm_le_iff_of_nonneg (by unfold mesh; positivity)).mpr
      fun k => (le_osc a (w k) hx hy).trans (hf.size k)
  apply (add_le_add hu le_rfl).trans
  have he : Cap ((mesh q)^I.card) (level q 23) := by
    convert hs.power h I 22 using 1
    all_goals norm_num [mesh]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_left (level_pos _ _).le]
  linarith [h.level_ge (show (1:ℝ) ≤ 23 by norm_num),h.step (show (23:ℝ)+1 ≤ 24 by norm_num),h.size]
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
-- MeshTest
def labelsOf (a : ι → Coordinate P) (w : ι → ι → ℂ) :=
  (complexAxes ι).cell ∘ samples a w
set_option maxHeartbeats 1600000 in
theorem Frame.uniform (hf : Frame a S I G (actionBound q) (mesh q) w)
    (h : Regime P q C) (hs : Size q ι) (ha : Family P q a S G)
    (hu : P.card ≤ 2*S.card) (hv : Limit P q v) (hg : Supply S G (expense q P) v) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ Uniform P E (labelsOf a w) (growth q) ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧
        Visible P E q g) ∧ Supply E G' (expense q P) (v+2*toll P) := by
  let d := (complexAxes ι).data S (samples a w) (samples a w)
  let m := ⌈exp (level q (3/2))⌉₊
  let b := gridCount (ι × Bool) m
  let J := exp (level q 1)
  have hb : Cap b (level q 3) :=
    (hs.grid_count h.toLarge (show (1:ℝ) ≤ 3/2 by norm_num)).mono
      (h.level_mono (by norm_num))
  have he := hf.count h.toLarge hs
  have hk : b*d.rows.card*growth q ≤ middle q ^ 2 := by
    unfold middle growth
    rw [← Real.exp_nat_mul]
    change Cap (d.rows.card:ℝ) (level q (24+3/2)) at he
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    have h₁ : level q (24+3/2) * 100 ≤ exp (8*q) := by
      unfold level
      ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
    linarith [h.level_mono (show (3:ℝ) ≤ 24+3/2 by norm_num),
      h.level_mono (show (5:ℝ) ≤ 24+3/2 by norm_num),level_pos q 3]
  have hh (g) (hg : G g) (i) : ‖(a i).slope g‖ ≤ J ∧ 1 ≤ ‖(a i).slope g‖ * J := by
    have hj : exp (1000*firstLevel q) ≤ J := by
      apply exp_le_exp.mpr
      linarith [h.first_small,large_level h.size (le_refl (firstLevel q)),h.ge]
    exact ⟨(ha.band _ hg i).1.trans hj,(ha.band _ hg i).2.trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg _))⟩
  have hj : 1 ≤ J := one_le_exp_iff.mpr (level_pos ..).le
  obtain ⟨F,hF⟩ := hf.actions ha.sub (exp_pos _) hj hh (h.frame_error hs _)
  have hm : 2*(2*J)+4 ≤ m := h.frame_radius.trans (Nat.le_ceil _)
  have h₀ (g) (hg : G g) := hk.trans (ha.mid g hg).2.1
  have hr (z) (hz : z ∈ all S) (hgz : G (ofPair z)) :
      d.Ready P b (growth q) (ofPair z) :=
    ⟨(hF z hz hgz).1.valence (m:=m) (complexAxes ι) (by linarith only [hm]),h₀ _ hgz⟩
  have hq : d.Qualified P b (growth q) (regularSet S G) := by
    refine Axes.grid_qualified (S:=regularSet S G) (z:=samples a w) (w:=samples a w)
      (filter_subset _ _) F
      (fun z hz => hF z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1) (complexAxes ι) hm ?_
    intro z hz g hg
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
    rcases mem_insert.mp hg with rfl|ht
    · exact h₀ _ h₁
    rw [mem_singleton.mp ht]
    exact h₀ _ h₂
  exact hg.uniform (d:=d) h ha.sub hv hb (gridCount_one _ _) hq hu hr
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
-- CellError
def Accurate {α : Type*} [Sub α] (X : ℂ → α) (z : ℂ → ℂ) :=
  ∀ x y s t : ℂ, X x - X y = X s - X t → ‖(z x - z y) - (z s - z t)‖ ≤ 1
theorem cell_error {V κ : Type*} [NormedAddCommGroup V] (e : Axes V κ)
    {x y s t : V} (h : e.cell x - e.cell y = e.cell s - e.cell t) :
    ‖(x-y) - (s-t)‖ ≤ 4 := by
  apply le_trans (e.norm _ 2 (by norm_num) ?_) (by norm_num)
  intro j
  have hj := congrFun h j
  simp only [Pi.sub_apply,Axes.cell] at hj
  have ht := congrArg (fun m : ℤ => (m:ℝ)) hj
  push_cast at ht
  simp only [map_sub,abs_le]
  constructor <;> linarith [Int.lt_floor_add_one (e.coord j y),Int.floor_le (e.coord j y),
    Int.lt_floor_add_one (e.coord j x),Int.floor_le (e.coord j x),
    Int.lt_floor_add_one (e.coord j s),Int.floor_le (e.coord j s),
    Int.lt_floor_add_one (e.coord j t),Int.floor_le (e.coord j t)]
set_option maxHeartbeats 1600000 in
theorem Frame.accurate (hf : Frame a S I G B (mesh q) w) (h : Large N q C)
    (hs : Size q ι) (hb : b ∈ rows I) (hu : osc a S b ≤ exp (level q 20)) :
    Accurate (labelsOf a w) (along a b) := by
  obtain ⟨c,_,hc,he⟩ := hf.expand _ hb
  have ht : Fintype.card ι * ‖c‖ * 4 ≤ 1 := by
    have ht : Fintype.card ι * (3^I.card * osc a S b) * 4 ≤ mesh q := by
      have h₁ := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
      have h₂ : Cap (osc a S b) (level q 20) := ⟨osc_nonneg ..,hu⟩
      unfold Size at hs
      unfold mesh
      ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
      linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
        h.level_mono (show (2:ℝ) ≤ 20 by norm_num),h.step (show (20:ℝ)+1 ≤ 22 by norm_num)]
    apply le_of_mul_le_mul_left _ (show 0 < mesh q from exp_pos _)
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _),ht]
  intro x y s t hx
  have hm : ‖(samples a w x-samples a w y)-(samples a w s-samples a w t)‖ ≤ 4 :=
    cell_error (complexAxes ι) hx
  unfold Describes at hc
  simp only [hc,← dotProduct_sub]
  exact (dot_norm ..).trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans ht)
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
open scoped Pointwise
variable {α β : Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β]
    {d : Cells α β} {E : Finset ℂ} {X : ℂ → α}
-- ProjectionCount
def squares (z : ℂ → ℂ) := Axes.plane.cell ∘ z
def occupied (S : Finset ℂ) (z : ℂ → ℂ) := ((S.image (squares z)).card:ℝ)
set_option maxHeartbeats 1600000 in
theorem Uniform.project (hh : Uniform P E X T) (h : Accurate X z)
    (hy : S ⊆ E) (F : ℂ → β) (hf : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ 2) :
    occupied E z * (S.image X).card ≤
      64*T^80*(E.image X).card*((S.image F).card:ℝ)*121 := by
  obtain ⟨A,ha,h₁,hi⟩ := representatives E (squares z)
  obtain ⟨B,hb,h₂,hj⟩ := representatives S X
  let p : Segment → α × β := fun r => (X r.1 - X r.2,F r.2)
  let D := (E.image X - E.image X) ×ˢ (S.image F)
  have hu (r) (hr : r ∈ A ×ˢ B) : p r ∈ D := by
    obtain ⟨hx,hy'⟩ := mem_product.mp hr
    exact mem_product.mpr ⟨sub_mem_sub (mem_image_of_mem X (ha hx))
      (mem_image_of_mem X (hy (hb hy'))),mem_image_of_mem F (hb hy')⟩
  unfold occupied
  rw [← h₁,← h₂,← Nat.cast_mul,← card_product]
  apply le_trans (b := (D.card:ℝ)*121)
  · apply fibers hu
    intro d _
    let Z := (A ×ˢ B).filter fun r => p r = d
    have hf' (r) (hr : r ∈ Z) (s) (hs : s ∈ Z) :
        X r.1 - X r.2 = X s.1 - X s.2 ∧ F r.2 = F s.2 :=
      Prod.mk.inj ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm : p r = p s)
    have he : Set.InjOn (Axes.plane.cell ∘ (fun r : Segment => z r.1)) ↑Z := by
      intro r hr s hs he
      obtain ⟨hx,hy'⟩ := mem_product.mp (mem_filter.mp hr).1
      obtain ⟨hx',hy''⟩ := mem_product.mp (mem_filter.mp hs).1
      have e := hi hx hx' he
      have hh := (hf' _ hr _ hs).1
      rw [e] at hh
      exact Prod.ext e (hj hy' hy'' (sub_right_injective hh))
    rw [← card_image_iff.mpr he]
    apply planar_fiber
    intro r hr s hs
    obtain ⟨h₁,h₂⟩ := hf' _ hr _ hs
    have h₃ := hf _ (hb (mem_product.mp (mem_filter.mp hr).1).2)
      _ (hb (mem_product.mp (mem_filter.mp hs).1).2) h₂
    have h₄ := h _ _ _ _ h₁
    have ht : z r.1-z s.1 = (z r.1-z r.2-(z s.1-z s.2))+(z r.2-z s.2) := by abel
    rw [ht]
    exact (norm_add_le ..).trans (by linarith)
  unfold D
  rw [card_product,Nat.cast_mul]
  gcongr
  exact hh.growth
theorem Covers.count (hh : Uniform P E X T) (he : E.Nonempty)
    (ht : 1 ≤ T) (h : Accurate X z) (hg : Covers P E X q T g)
    (hy : S ⊆ E) (hm : mass P g ≤ factor q * pop (S ×ˢ E) g)
    (F : ℂ → β) (hf : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ 2) :
    occupied E z ≤ 7744*T^102 * (S.image F).card := by
  have hx : (0:ℝ) < (E.image X).card := Nat.cast_pos.mpr (card_pos.mpr (he.image _))
  have h₁ := hg S hy hm
  have h₂ := hh.project h hy F hf
  have h₃ : 0 ≤ occupied E z := Nat.cast_nonneg _
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_left h₁ h₃,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ T^22 by positivity)]
theorem Covers.initial (hh : Uniform P E X T) (he : E.Nonempty)
    (ht : 1 ≤ T) (h : Accurate X z) (hg : Covers P E X q T g)
    (hy : S ⊆ E) (hm : mass P g ≤ factor q * pop (S ×ˢ E) g)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ‖z x-z y‖ ≤ 2) :
    occupied E z ≤ 7744*T^102 := by
  apply (hg.count hh he ht h hy hm (fun _ => ()) (fun _ hx _ hy _ => hf _ hx _ hy)).trans
  apply mul_le_of_le_one_right (by positivity)
  exact_mod_cast (card_le_univ (S.image fun _ => ()))
set_option maxHeartbeats 1600000 in
theorem Covers.step {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f : ι → ℂ}
    (hh : Uniform P E X T) (he : E.Nonempty) (hp : E ⊆ P)
    (ht : 1 ≤ T) (h : Accurate X (along a (moved a g f))) (hg : Covers P E X q T g)
    (hv : Visible P E q g) :
    occupied E (along a (moved a g f)) ≤ 7744*T^102 * occupied E (along a f) := by
  let S := domain E g
  have hs : S ⊆ E := filter_subset _ _
  have hx (x) (hx : x ∈ S) : g.act x ∈ E := (mem_filter.mp hx).2
  have hj (x) (hx' : x ∈ S) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g :=
    mem_matchesOf.mpr ⟨mem_product.mpr ⟨hp (hs hx'),hp (hx _ hx')⟩,rfl⟩
  have heq : matchesOf (S ×ˢ E) g = matchesOf (E ×ˢ E) g := by
    ext t
    simp only [mem_matchesOf,mem_product,S,domain,mem_filter]
    grind
  have hm : mass P g ≤ factor q * pop (S ×ˢ E) g := by
    rw [Visible,← pop_full E] at hv
    unfold pop; rw [heq];exact hv
  apply (hg.count hh he ht h hs hm (squares (along a f) ∘ g.act) ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Nat.cast_le.mpr
    rw [← image_image]
    exact card_le_card (image_mono _ (image_subset_iff.mpr hx))
  intro x hx' y hy' hxy
  have hu := along_moved (a:=a) (f:=f) (hj x hx') (hj y hy')
  exact hu ▸ Axes.plane.near hxy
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {α : Type*}
-- Selection
set_option maxHeartbeats 1600000 in
theorem select_rows (A : Finset α) (f : α → ι → ℂ) (I : Finset ι)
    (hf : ∀ x ∈ A, f x ∈ rows I) :
    ∃ B ⊆ A, B.card ≤ I.card ∧
      ∀ (t : ι → ℂ) (r : ℝ), 0 ≤ r → (∀ x ∈ B, ‖f x ⬝ᵥ t‖ ≤ r) →
        ∀ x ∈ A, ‖f x ⬝ᵥ t‖ ≤ 3^I.card * r := by
  induction I using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨∅,empty_subset _,le_rfl,?_⟩
    intro t r hr _ x hx
    simp [rows_empty (hf x hx),hr]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi]
    rcases eq_empty_or_nonempty A with he|hn
    · subst A;exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨p,hp,hm⟩ := A.exists_max_image (fun x => ‖f x i‖) hn
    let c := fun x => f x i / f p i
    have hb (x) (hx : x ∈ A) : ‖c x‖ ≤ 1 := by
      unfold c; rw [norm_div]
      exact div_le_one_of_le₀ (hm x hx) (norm_nonneg _)
    let g := fun x => f x - c x • f p
    have hg (x) (hx : x ∈ A) : g x ∈ rows I := by
      apply rows_reduce ((rows _).sub_mem (hf _ hx) ((rows _).smul_mem _ (hf _ hp)))
      by_cases he : f p i = 0
      · have h₀ : f x i = 0 := norm_le_zero_iff.mp (by simpa [he] using hm x hx)
        simp [he,h₀]
      simp [c,div_mul_cancel₀ _ he]
    obtain ⟨B,hB,hk,ht⟩ := ih g hg
    refine ⟨insert p B,insert_subset hp hB,(card_insert_le _ _).trans (by omega),?_⟩
    intro t r hr hs x hx
    have h₁ : ‖f p ⬝ᵥ t‖ ≤ r := hs p (mem_insert_self ..)
    have h₂ (y) (hy : y ∈ A) : ‖(c y • f p) ⬝ᵥ t‖ ≤ r := by
      rw [smul_dotProduct,norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb y hy)).trans h₁
    have h₃ : ∀ y ∈ B, ‖g y ⬝ᵥ t‖ ≤ r+r := by
      intro y hy
      unfold g; rw [sub_dotProduct]
      exact norm_sub_le_of_le (hs y (mem_insert_of_mem hy)) (h₂ y (hB hy))
    have hu := ht t (r+r) (by positivity) h₃ x hx
    have he : f x ⬝ᵥ t = g x ⬝ᵥ t + (c x • f p) ⬝ᵥ t := by
      unfold g; rw [sub_dotProduct,sub_add_cancel]
    rw [he,pow_succ]
    exact (norm_add_le ..).trans (by
      linarith only [hu,h₂ _ hx,le_mul_of_one_le_left hr
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=I.card))])
theorem select_along (a : ι → Coordinate P) (A : Finset (ι → ℂ)) (I : Finset ι)
    (hf : ∀ x ∈ A, x ∈ rows I) :
    ∃ B ⊆ A, B.card ≤ I.card ∧
      ∀ (x y : ℂ) (r : ℝ), 0 ≤ r → (∀ f ∈ B, ‖along a f x - along a f y‖ ≤ r) →
        ∀ f ∈ A, ‖along a f x - along a f y‖ ≤ 3^I.card * r := by
  obtain ⟨B,hb,hc,ht⟩ := select_rows A id I hf
  refine ⟨B,hb,hc,?_⟩
  intro x y
  simp only [along,← dotProduct_sub]
  exact ht _
theorem union_bound {β : Type*} [DecidableEq β] (A : Finset α) (F : α → Finset β)
    {r : ℝ} (h : ∀ i ∈ A, ((F i).card:ℝ) ≤ r) :
    ((A.biUnion F).card:ℝ) ≤ A.card * r := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h
def Nearly (a : ι → Coordinate P) (S : Finset ℂ) (δ u : ℝ) (f : ι → ℂ) :=
  ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ δ ∧ osc a U f ≤ u
set_option maxHeartbeats 1600000 in
theorem combine_finite (A : Finset (ι → ℂ)) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hA : ∀ f ∈ A, f ∈ rows I ∧ Nearly a S δ u f) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ I.card * δ ∧ ∀ f ∈ A, osc a U f ≤ 3^I.card * u := by
  obtain ⟨B,hb,hk,ht⟩ := select_along a A I (fun _ hf => (hA _ hf).1)
  choose! V hv hd' hu' using fun f hf => (show Nearly a S δ u f from (hA f (hb hf)).2)
  let U := S \ B.biUnion fun f => S \ V f
  have hs : U ⊆ S := sdiff_subset
  have hp (f) (hf : f ∈ B) : U ⊆ V f := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_sdiff.mp hx
    exact by_contra fun he' => he (mem_biUnion.mpr ⟨f,hf,mem_sdiff.mpr ⟨hx,he'⟩⟩)
  refine ⟨U,hs,?_,?_⟩
  · have hh : S \ U ⊆ B.biUnion (fun f => S \ V f) := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_sdiff.mp hx
      exact by_contra fun he' => he (mem_sdiff.mpr ⟨hx,he'⟩)
    exact (Nat.cast_le.mpr (card_le_card hh)).trans ((union_bound _ _ hd').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hd))
  intro f hf
  apply osc_le (by positivity)
  intro x hx y hy
  exact ht x y u hu (fun b h => (le_osc _ _ (hp b h hx) (hp b h hy)).trans (hu' b h)) _ hf
theorem combine (A : (ι → ℂ) → Prop) (hd : 0 ≤ δ) (hu : 0 ≤ u)
    (hA : ∀ f, A f → f ∈ rows I ∧ Nearly a S δ u f) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ I.card * δ ∧ ∀ f, A f → osc a U f ≤ 3^I.card * u := by
  let D := S.powerset.filter fun U => ((S \ U).card:ℝ) ≤ I.card * δ
  by_contra! h
  have he (U) (hU : U ∈ D) : ∃ f, A f ∧ 3^I.card * u < osc a U f := by
    obtain ⟨hs,hk⟩ := mem_filter.mp hU
    exact h U (mem_powerset.mp hs) hk
  choose! f hf hh using he
  have hb (b) (hb : b ∈ D.image f) : A b := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hb
    exact hf U hU
  obtain ⟨U,hU,h₁,h₂⟩ := combine_finite _ hd hu (fun b h => hA _ (hb b h))
  have ht : U ∈ D := mem_filter.mpr ⟨mem_powerset.mpr hU,h₁⟩
  exact (hh U ht).not_ge (h₂ _ (mem_image_of_mem f ht))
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- RowWords
def words (a : ι → Coordinate P) (A : Finset Motion) (f : ι → ℂ) :
    ℕ → Finset (ι → ℂ)
  | 0 => {f}
  | j+1 => words a A f j ∪ A.biUnion fun g => (words a A f j).image (moved a g)
theorem word_self (a : ι → Coordinate P) (A : Finset Motion) (f : ι → ℂ) (j : ℕ) :
    f ∈ words a A f j := by
  induction j with
  | zero => simp [words]
  | succ j ih => rw [words];exact mem_union_left _ ih
theorem word_step : b ∈ words a A f (j+1) ↔
    b ∈ words a A f j ∨ ∃ g ∈ A, ∃ u ∈ words a A f j, moved a g u = b := by
  simp only [words,mem_union,mem_biUnion,mem_image]
theorem word_support (hf : f ∈ rows I) (hb : b ∈ words a A f j) : b ∈ rows I := by
  induction j generalizing b with
  | zero => simp [words] at hb; exact hb.symm ▸ hf
  | succ j ih =>
    rcases word_step.mp hb with h|⟨g,_,t,ht,rfl⟩
    · exact ih h
    exact rows_moved (ih ht)
omit [Fintype ι] in
theorem moved_residual (a : ι → Coordinate P) (g k : Motion) (i : ι) (f : ι → ℂ) :
    moved a k (residual a g i f) = residual a g i (moved a k f) := by
  ext1 j
  simp only [moved,residual,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem word_residual (hb : b ∈ words a A (residual a g i f) j) :
    ∃ u ∈ words a A f j, residual a g i u = b := by
  induction j generalizing b with
  | zero =>
    simp only [words,mem_singleton] at hb ⊢
    exact ⟨f,rfl,hb.symm⟩
  | succ j ih =>
    rcases word_step.mp hb with h|⟨k,hk,t,ht,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := ih h
      exact ⟨u,word_step.mpr (.inl hu),rfl⟩
    obtain ⟨u,hu,rfl⟩ := ih ht
    exact ⟨moved a k u,word_step.mpr (.inr ⟨k,hk,u,hu,rfl⟩),(moved_residual ..).symm⟩
variable {α : Type*} {F : ℂ → α}
def Tracks (a : ι → Coordinate P) (E : Finset ℂ) (A : Finset Motion) (F : ℂ → α)
    (f : ι → ℂ) (j : ℕ) (D : ℝ) :=
  ∀ b ∈ words a A f j, ∀ x ∈ E, ∀ y ∈ E, F x = F y → ‖along a b x - along a b y‖ ≤ D
theorem Tracks.residual (h : Tracks a E A F f (j+1) D) (hg : g ∈ A)
    (hi : ‖(a i).slope g‖ ≤ B) :
    Tracks a E A F (Scale.residual a g i f) j ((1+B)*D) := by
  intro b hb x hx y hy he
  obtain ⟨u,hu,rfl⟩ := word_residual hb
  have h₁ := h _ (word_step.mpr (.inl hu)) _ hx _ hy he
  have h₂ := h _ (word_step.mpr (.inr ⟨g,hg,u,hu,rfl⟩)) _ hx _ hy he
  rw [Scale.residual,along_sub,along_sub,along_smul,along_smul,sub_sub_sub_comm,← mul_sub,
    add_mul,one_mul]
  exact norm_sub_le_of_le h₂ ((norm_mul ..).le.trans (mul_le_mul hi h₁ (norm_nonneg _)
    ((norm_nonneg _).trans hi)))
set_option maxHeartbeats 1600000 in
theorem track_words (h : Large N q C) (hs : Size q ι) (hf : f ∈ rows I)
    (hh : ∀ b ∈ words a A f I.card, Cap (occupied E (along a b)) (level q 8)) :
    ∃ (B : Finset (ι → ℂ)) (F : ℂ → B → Label), Cap (E.image F).card (level q 9) ∧
      Tracks a E A F f I.card (3^I.card * 2) := by
  obtain ⟨B,hB,hk,ht⟩ := select_along a _ I (fun b hb => word_support hf
    (show b ∈ words a A f I.card from hb))
  let X := fun b : B => squares (along a b.val)
  let F := fun x b => X b x
  refine ⟨B,F,?_,?_⟩
  · have hu : E.image F ⊆ Fintype.piFinset (fun b : B => E.image (X b)) := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_card hu)).trans ?_⟩
    rw [Fintype.card_piFinset,Nat.cast_prod]
    apply le_trans (b := ∏ _b : B, exp (level q 8))
    · exact prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        (fun b _ => (hh _ (hB b.property)).le)
    rw [prod_const,card_univ,Fintype.card_coe]
    apply (pow_le_pow_right₀ (one_le_exp_iff.mpr (level_pos _ _).le) hk).trans
    exact (hs.power h I 8).out (h.level_mono (by norm_num))
  intro b hb x _ y _ he
  exact ht _ _ 2 (by norm_num) (fun u hu => Axes.plane.near (congrFun he ⟨u,hu⟩)) b hb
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- WordCost
theorem Band.relax {c : ℂ} (hb : Band q c) (h : Large N q C) :
    ‖c‖ ≤ exp (level q 1) ∧ 1 ≤ ‖c‖ * exp (level q 1) := by
  have hu : exp (1000*firstLevel q) ≤ exp (level q 1) := by
    apply exp_le_exp.mpr
    linarith [h.first_small,level_pos q 1]
  exact ⟨hb.1.trans hu,hb.2.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))⟩
set_option maxHeartbeats 1600000 in
theorem Action.bound (hb : Action a S I G (actionBound q)) (h : Large N q C)
    (hh : ∀ i, Band q ((a i).slope g)) (hg : G g) (hf : f ∈ rows I) :
    osc a S (moved a g f) ≤ exp (level q 17) * osc a S f := by
  rcases eq_empty_or_nonempty I with he|⟨i,_⟩
  · subst I
    obtain rfl := rows_empty hf
    have h₀ : moved a g 0 = 0 := by ext1; simp [moved]
    simp [h₀,osc]
  have hr := hb _ hg _ hf i
  have hl := osc_nonneg a S f
  have he : osc a S (moved a g f) ≤ osc a S (residual a g i f) +
      ‖(a i).slope g‖ * osc a S f := by
    rw [← osc_smul]
    unfold osc residual
    rw [map_sub]
    exact le_trans (by rw [sub_add_cancel]) (norm_add_le
      (onPairs a S (moved a g f)-onPairs a S ((a i).slope g • f)) (onPairs a S ((a i).slope g • f)))
  apply (he.trans (add_le_add hr
    (mul_le_mul_of_nonneg_right ((hh i).relax h).1 hl))).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ hl
  unfold actionBound
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_left (h.level_mono (by norm_num))]
  linarith [h.step (show (16:ℝ)+1 ≤ 17 by norm_num),h.level_ge (show (1:ℝ) ≤ 16 by norm_num),
    h.size]
theorem word_bound {F : (ι → ℂ) → ℝ} {j : ℕ} (hk : 1 ≤ B)
    (hb : b ∈ words a A f j) (hn : ∀ c, 0 ≤ F c)
    (he : ∀ g ∈ A, ∀ c ∈ words a A f j, F (moved a g c) ≤ B*F c) :
    F b ≤ B^j * F f := by
  induction j generalizing b with
  | zero => simp [words] at hb; simp [hb]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    have ht (u) (hu : u ∈ words a A f j) :=
      ih hu fun g hg c hc => he g hg c (word_step.mpr (Or.inl hc))
    rcases word_step.mp hb with h|⟨g,hg,c,hc,rfl⟩
    · exact (le_mul_of_one_le_left (hn b) hk).trans
        (mul_le_mul_of_nonneg_left (ht b h) (by linarith))
    exact (he _ hg _ (word_step.mpr (Or.inl hc))).trans
      (mul_le_mul_of_nonneg_left (ht _ hc) (by linarith))
theorem Large.growth_cost (h : Large N q C) :
    7744*growth q^102 ≤ exp (level q 6) := by
  unfold growth
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 5 by norm_num),
    h.step (show (5:ℝ)+1 ≤ 6 by norm_num)]
set_option maxHeartbeats 1600000 in
theorem Frame.tracked (hw : Frame a S I G (actionBound q) (mesh q) w)
    (hb : Action a S I G (actionBound q)) (h : Large N q C) (hs : Size q ι)
    (ha : Family P q a S G)
    (he : E.Nonempty) (hu : E ⊆ S) (hd : Uniform P E (labelsOf a w) (growth q))
    (hg : ∀ g ∈ A, G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧ Visible P E q g)
    (hf : f ∈ rows I) (h₁ : osc a S f ≤ exp (level q 19))
    (h₂ : occupied E (along a f) ≤ exp (level q 6)) :
    ∃ (B : Finset (ι → ℂ)) (F : ℂ → B → Label), Cap (E.image F).card (level q 9) ∧
      Tracks a E A F f I.card (3^I.card * 2) := by
  have hc : 1 ≤ growth q := one_le_exp_iff.mpr (level_pos ..).le
  have hz : 1 ≤ exp (level q 6) := one_le_exp_iff.mpr (level_pos ..).le
  have hn (b) : 0 ≤ occupied E (along a b) := Nat.cast_nonneg _
  apply track_words h hs hf
  intro b ht
  refine ⟨hn _,?_⟩
  apply (word_bound (F:=fun b => occupied E (along a b)) hz ht hn ?_).trans
  · have hp := hs.power h I 6
    have hh : Cap (occupied E (along a f)) (level q 6) := ⟨hn _,h₂⟩
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.level_mono (show (6:ℝ) ≤ 6+1 by norm_num),
      h.step (show (6:ℝ)+1+1 ≤ 8 by norm_num),level_pos q 6]
  intro g hg' c hx
  have hy := (hb.bound h (ha.band _ (hg _ hg').1) (hg _ hg').1 (word_support hf hx))
  have hj : osc a S (moved a g c) ≤ exp (level q 20) := by
    apply hy.trans
    have hk : 1 ≤ exp (level q 17) := one_le_exp_iff.mpr (level_pos ..).le
    have hv := word_bound hk hx (osc_nonneg a S) (fun k ht _ hm =>
      hb.bound h (ha.band _ (hg _ ht).1) (hg _ ht).1 (word_support hf hm))
    apply (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans
    have hp := hs.power h I 17
    have hu' : Cap (osc a S f) (level q 19) := ⟨osc_nonneg ..,h₁⟩
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.level_mono (show (17:ℝ) ≤ 17+1 by norm_num),
      h.level_mono (show (17:ℝ)+1 ≤ 19 by norm_num),
      h.step (show (19:ℝ)+1 ≤ 20 by norm_num),level_pos q 19]
  have hh := hw.accurate h hs (rows_moved (word_support hf hx)) hj
  exact ((hg _ hg').2.1.step hd he (hu.trans ha.sub) hc hh (hg _ hg').2.2).trans
    (mul_le_mul_of_nonneg_right h.growth_cost (hn _))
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- LongRows
set_option maxHeartbeats 1600000 in
theorem close_ratios {x x' y y' z₁ z₂ : ℂ} {D H u L n : ℝ}
    (hl : 0 < L) (hL : L ≤ ‖x‖) (hn : 0 ≤ n)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ u) (hy : ‖y-y'‖ ≤ u)
    (h₃ : ‖z₂‖ ≤ H) (h₄ : 1 ≤ ‖z₂‖*H)
    (hk : n*H*(D+u+D+H*u) ≤ L) :
    n * ‖z₁/z₂ - 1‖ ≤ 1 := by
  have hp : 0 < ‖z₂‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro he
    rw [← he,zero_mul] at h₄
    norm_num at h₄
  have hh : 0 ≤ H := hp.le.trans h₃
  have hd : ‖z₁-z₂‖*‖x‖ ≤ D+u+D+H*u := by
    rw [← norm_mul,show (z₁-z₂)*x = ((z₁*x-y)+(y-y')) + (y'-z₂*x') - z₂*(x-x') by ring]
    rw [norm_sub_rev] at h₁
    apply norm_sub_le_of_le (by exact (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add h₁ hy)) h₂))
    rw [norm_mul]
    exact mul_le_mul h₃ hx (norm_nonneg _) hh
  have ht := (mul_le_mul_of_nonneg_left hd (mul_nonneg hn hh)).trans (hk.trans hL)
  have hu : n * ‖z₁-z₂‖ * H ≤ 1 := by
    apply le_of_mul_le_mul_right _ (hl.trans_le hL)
    linarith only [ht]
  rw [div_sub_one (norm_ne_zero_iff.mp hp.ne'),norm_div,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  apply le_of_mul_le_mul_right (hu.trans h₄)
  linarith
set_option maxHeartbeats 1600000 in
theorem Large.compare_scale (h : Large N q C) (hy : Range q y) (ht : level q 1 ≤ y) (hd : 1 ≤ D) :
    32*(precision y:ℝ)*exp (level q 1) *
      (D+2*exp y+D+exp (level q 1)*(2*exp y)) ≤ exp (1000*y)*D := by
  · have hu : 1 ≤ y := by linarith [h.size,large_level h.size hy.1]
    have he := prec_high hu
    let R := exp (level q 1)
    have h₀ : 32*(precision y:ℝ)*R*(1+2*exp y+1+R*(2*exp y)) ≤ exp (1000*y) := by
      unfold R
      ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
      simp only [max_def]
      split_ifs <;> linarith [h.size,large_level h.size hy.1]
    apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (by linarith))
    rw [mul_assoc (32*_ * R),add_mul,add_mul,add_mul,one_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (add_le_add (add_le_add le_rfl
      (le_mul_of_one_le_right (by positivity) hd)) le_rfl)
      (le_mul_of_one_le_right (by positivity) hd)
def gapFactor (q : ℝ) := exp (1000*level q 10)
theorem long_close (h : Large N q C) {x x' y y' z₁ z₂ : ℂ}
    (hd : 1 ≤ D) (hl : gapFactor q * D ≤ ‖x‖)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ 2*exp (level q 10)) (hy : ‖y-y'‖ ≤ 2*exp (level q 10))
    (h₃ : Band q z₂) :
    32*(precision (level q 10):ℝ) * ‖z₁/z₂ - 1‖ ≤ 1 :=
  close_ratios (mul_pos (exp_pos _) (by linarith)) hl (by positivity)
    h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
    (h.compare_scale (h.level_range (by norm_num) (by norm_num)) (h.level_mono (by norm_num)) hd)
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
variable {α : Type*} [DecidableEq α] {F : ℂ → α} {R : Finset Comparison}
-- LongCount
def code (F : ℂ → α) (z : Comparison) :=
  ((F z.1.1,F z.1.2),(F z.2.1,F z.2.2))
theorem code_count (hr : R ⊆ all S) (F : ℂ → α) :
    (R.image (code F)).card ≤ (S.image F).card ^ 4 := by
  let T := S.image F ×ˢ S.image F
  have hm (p) (hp : p ∈ S.offDiag) : (F p.1,F p.2) ∈ T :=
    mem_product.mpr ⟨mem_image_of_mem _ (mem_offDiag.mp hp).1,
      mem_image_of_mem _ (mem_offDiag.mp hp).2.1⟩
  have hh : R.image (code F) ⊆ T ×ˢ T := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (hr hz)
    exact mem_product.mpr ⟨hm _ h₁,hm _ h₂⟩
  apply (card_le_card hh).trans
  unfold T;rw [card_product,card_product];exact le_of_eq (by ring)
def delta (z : ℂ → ℂ) (p : Segment) := z p.1 - z p.2
omit [DecidableEq α] in
theorem delta_close {r s : Segment}
    (h : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 10))
    (hr : r ∈ S.offDiag) (hs : s ∈ S.offDiag)
    (he : (F r.1,F r.2) = (F s.1,F s.2)) :
    ‖delta z r - delta z s‖ ≤ 2*exp (level q 10) := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hr
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hs
  rw [delta,delta,sub_sub_sub_comm,two_mul]
  exact norm_sub_le_of_le (h _ hx _ hu (Prod.mk.inj he).1)
    (h _ hy _ hv (Prod.mk.inj he).2)
omit [Fintype ι] in
set_option maxHeartbeats 1600000 in
theorem Family.long_count (ha : Family P q a S G) (h : Large P.card q C)
    (hc : Cap (S.image F).card (level q 9))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 10))
    (hd : 1 ≤ D) (hr : R ⊆ all S) (hg : ∀ t ∈ R, G (ofPair t))
    (hl : ∀ t ∈ R, gapFactor q * D ≤ ‖delta z t.1‖)
    (hm : ∀ t ∈ R, ‖delta z t.2 - (a i).slope (ofPair t) * delta z t.1‖ ≤ D) :
    (R.card:ℝ) ≤ toll P := by
  let y := level q 10
  let B := R.image (code F)
  have hb : (B.card:ℝ) ≤ exp (4*y) := by
    apply (Nat.cast_le.mpr (code_count hr F)).trans
    rw [Nat.cast_pow]
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    unfold y;linarith [h.level_mono (show (9:ℝ) ≤ 10 by norm_num)]
  have hx (p) (hp : p ∈ B) :
      ((R.filter fun t => code F t = p).card:ℝ) ≤ exp (-100*y)*P.card^3 := by
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hp
    let c := (a i).slope (ofPair r)
    have he := ha.band _ (hg _ hr') i
    have hs := ha.slopes i y (h.level_range (by norm_num) (by norm_num)) c he.ne
    apply (count_motions ((filter_subset _ _).trans hr)).trans
    apply hs
    intro g hg'
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hg'
    obtain ⟨ht',h₁⟩ := mem_filter.mp ht'
    have hx := mem_comparisons.mp (hr ht')
    have hy := mem_comparisons.mp (hr hr')
    refine ⟨ha.mid _ (hg _ ht'),long_close h hd (hl _ ht') (hm _ ht') (hm _ hr')
      (delta_close ht hx.1 hy.1 (Prod.mk.inj h₁).1)
      (delta_close ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
  apply (fibers (f:=code F) (fun _ hz => mem_image_of_mem _ hz) hx).trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  linarith [show 0 < y from level_pos ..]
omit [Fintype ι] in
theorem Family.mono (ha : Family P q a S G) (hs : U ⊆ S) (hg : ∀ g, G' g → G g) :
    Family P q a U G' where
  sub := hs.trans ha.sub
  bounded := fun i _ hx => ha.bounded i _ (hs hx)
  disk := fun i y hy c => lt_of_le_of_lt (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hs))) (ha.disk i y hy c)
  slopes := fun i y hy => (ha.slopes i y hy).mono hs le_rfl
  mid := fun g h => ha.mid g (hg g h)
  sep := fun g h => ha.sep g (hg g h)
  band := fun g h => ha.band g (hg g h)
def longEdges (S : Finset ℂ) (z : ℂ → ℂ) (r : ℝ) :=
  (S ×ˢ S).filter fun p => r ≤ ‖delta z p‖
set_option maxHeartbeats 1600000 in
theorem Family.long_edges (ha : Family P q a S G) (h : Regime P q C)
    (hs : Supply S G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (S.image F).card (level q 9))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖along a f x-along a f y‖ ≤ exp (level q 10))
    (hu : U ⊆ S) (hd : 1 ≤ D) (hm : ∀ g, G g → osc a U (residual a g i f) ≤ D) :
    ((longEdges U (along a f) (gapFactor q*D)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  apply hs.small h ha.sub hv h.limit_toll ((filter_subset _ _).trans
    (product_subset_product hu hu))
  intro R hr hh
  apply ha.long_count h.toLarge hc ht hd hr (fun _ hz => (hh _ hz).2.2)
    (fun _ hz => (mem_filter.mp (hh _ hz).1).2) (i:=i)
  intro t ht
  have hz := comparisons_mono (offDiag_mono ha.sub) _ (hr ht)
  have h₁ := mem_product.mp (mem_filter.mp (hh _ ht).1).1
  change ‖(along a f (left t).2 - along a f (right t).2) -
    (a i).slope (ofPair t) * (along a f (left t).1 - along a f (right t).1)‖ ≤ _
  rw [← along_residual (left_mem hz) (right_mem hz)]
  exact (le_osc _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- Crop
theorem loss_trans {V : Finset ℂ} (hu : U ⊆ S) (hv : V ⊆ U)
    (h : ((S \ U).card:ℝ) ≤ u) (h' : ((U \ V).card:ℝ) ≤ v) :
    ((S \ V).card:ℝ) ≤ u+v := by
  have he : (S \ V).card = (S \ U).card + (U \ V).card := by
    have := card_sdiff_add_card_eq_card hu
    have := card_sdiff_add_card_eq_card hv
    have := card_sdiff_add_card_eq_card (hv.trans hu)
    omega
  rw [he,Nat.cast_add];exact add_le_add h h'
set_option maxHeartbeats 1600000 in
theorem crop (hd : 0 ≤ D) (hu : 0 ≤ u)
    (he : ((longEdges S (along a f) D).card:ℝ) ≤ u^2) :
    Nearly a S u (2*D) f := by
  by_cases hh : (S.card:ℝ) ≤ u
  · exact ⟨∅,empty_subset _,by simpa using hh,osc_le (by positivity) (by simp)⟩
  let E := longEdges S (along a f) D
  have hn : S.Nonempty := card_pos.mp (Nat.cast_pos.mp (hu.trans_lt (lt_of_not_ge hh)))
  have hm : ∀ t ∈ E, t.1 ∈ S :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  have hs : (E.card:ℝ) ≤ S.card * u :=
    he.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right (le_of_not_ge hh) hu)
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=E) (t:=S) hm,Nat.cast_sum,← nsmul_eq_mul,← sum_const] at hs
  obtain ⟨x,hx,ht⟩ := exists_le_of_sum_le hn hs
  let U := S.filter fun y => ‖along a f x - along a f y‖ < D
  refine ⟨U,filter_subset _ _,?_,osc_le (by positivity) ?_⟩
  · apply le_trans _ ht
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy,he⟩ := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,le_of_not_gt
        (fun h => he (mem_filter.mpr ⟨hy,h⟩))⟩,rfl⟩
    exact fun _ _ _ _ h => (Prod.mk.inj h).2
  intro y hy z hz
  have hy' := (mem_filter.mp hy).2.le
  have hz' := (mem_filter.mp hz).2.le
  rw [two_mul,show along a f y - along a f z =
    (along a f x - along a f z) - (along a f x - along a f y) by abel]
  exact norm_sub_le_of_le hz' hy'
theorem cropCost (q : ℝ) (P : Finset ℂ) (h : 0 ≤ q) :
    exp (-11*q)*(P.card:ℝ)^2 ≤ (exp (-5*q)*P.card)^2 := by
  rw [mul_pow,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [exp_le_exp]
  push_cast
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
variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
variable {α : Type*} [DecidableEq α] {F : ℂ → α}
-- Diameter
def multiplierCost (q : ℝ) := 1+exp (level q 1)
def diameterCost (q : ℝ) (ι : Type*) [Fintype ι] :=
  (3:ℝ)^(Fintype.card ι)*2*gapFactor q
theorem diameter_ge (q : ℝ) (ι : Type*) [Fintype ι] : 1 ≤ diameterCost q ι :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by norm_num)) (one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (level_pos ..).le))
set_option maxHeartbeats 1600000 in
theorem Family.propagate (ha : Family P q a E G) (h : Regime P q C)
    (hs : Supply E G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (E.image F).card (level q 9))
    (hh : ∀ g, G g → g ∈ A)
    (hd : 0 ≤ D) (hm : multiplierCost q ^ I.card * D ≤ exp (level q 10)) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ I.card*(Fintype.card ι * (exp (-5*q)*P.card)) ∧
      ∀ f ∈ rows I, Tracks a E A F f I.card D → osc a U f ≤ diameterCost q ι ^ I.card := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨E,Subset.rfl,by simp,?_⟩
    intro f hf _
    rw [rows_empty hf];simp [osc]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    rw [pow_succ,mul_assoc] at hm
    have hb : 1 ≤ multiplierCost q := le_add_of_nonneg_right (exp_pos _).le
    obtain ⟨U,hu,hU,hu'⟩ := ih (mul_nonneg (by linarith) hd) hm
    let Good := fun f => f ∈ rows (insert i I) ∧ Tracks a E A F f (I.card+1) D
    let d := diameterCost q ι ^ I.card
    have hd' : 1 ≤ d := one_le_pow₀ (diameter_ge ..)
    have hm' : D ≤ exp (level q 10) := by
      apply le_trans _ hm
      rw [← mul_assoc,← pow_succ]
      exact le_mul_of_one_le_left hd (one_le_pow₀ hb)
    have hrow (f) (hf : Good f) :
        f ∈ rows (insert i I) ∧ Nearly a U (exp (-5*q)*P.card) (2*(gapFactor q*d)) f := by
      have hp : 0 < gapFactor q := exp_pos _
      have hdp : 0 < d := by linarith
      refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
      apply le_trans _ (cropCost q P h.posq.le)
      apply ha.long_edges h hs hv hc _ hu hd' (i:=i)
      · intro g hg
        exact hu' _ (rows_residual hf.1)
          (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
      intro x hx y hy he
      exact (hf.2 _ (word_self ..) x hx y hy he).trans hm'
    have hgp : 0 < gapFactor q := exp_pos _
    have hd'' : 0 < d := by linarith
    obtain ⟨V,hv,hV,ht⟩ := combine Good (by positivity) (by positivity) hrow
    refine ⟨V,hv.trans hu,?_,?_⟩
    · apply (loss_trans hu hv hU hV).trans
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_univ _)) (by positivity))
    intro f hf hf'
    apply (ht _ ⟨hf,hf'⟩).trans
    rw [pow_succ']
    apply le_trans _ (le_of_eq (show (3:ℝ)^(Fintype.card ι)*(2*(gapFactor q*d)) =
      diameterCost q ι * diameterCost q ι ^ I.card by unfold d diameterCost;ring))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (by positivity)
set_option maxHeartbeats 1600000 in
theorem Size.tracking_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    multiplierCost q ^ I.card * (3^I.card * 2) ≤ exp (level q 10) := by
  have h₁ : multiplierCost q ≤ exp (level q 3) := by
    unfold multiplierCost
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_eq_right (level_pos ..).le]
    linarith [h.step (show (1:ℝ)+1 ≤ 3 by norm_num),h.size,
      h.level_ge (show (1:ℝ) ≤ 1 by norm_num)]
  have h₂ := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₃ := hs.power h I 3
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold multiplierCost; positivity) h₁ I.card) (by positivity))
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
    h.level_mono (show (2:ℝ) ≤ 3+1 by norm_num),
    h.step (show (3:ℝ)+1+1 ≤ 10 by norm_num)]
theorem Size.diameter_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    diameterCost q ι ^ I.card ≤ exp (level q 12) := by
  have h₁ : diameterCost q ι ≤ exp (level q 11) := by
    have h₂ := hs.pow h univ (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    rw [card_univ] at h₂
    unfold diameterCost gapFactor
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
      h.level_mono (show (2:ℝ) ≤ 10 by norm_num),
      h.step (show (10:ℝ)+1 ≤ 11 by norm_num)]
  exact (pow_le_pow_left₀ (zero_le_one.trans (diameter_ge ..)) h₁ I.card).trans
    ((hs.power h I 11).out (h.level_mono (by norm_num)))
theorem Size.crop_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    (I.card:ℝ)*(Fintype.card ι * (exp (-5*q)*P.card)) ≤ exp (-4*q)*P.card := by
  rw [← mul_assoc (Fintype.card ι:ℝ),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht := hs.sub I
  unfold Size at hs
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.ge]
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- RichProjection
def Probe (P E : Finset ℂ) (G : Motion → Prop) (q : ℝ) (Y : Finset ℂ) :=
  (P.card:ℝ) ≤ growth q^6 * Y.card ∨
    ∃ g, G g ∧ mass P g ≤ factor q * pop (Y ×ˢ E) g
open scoped Pointwise
set_option maxHeartbeats 1600000 in
theorem Probe.initial {α : Type*} [AddCommGroup α] [DecidableEq α] {X : ℂ → α}
    (hp : Probe P E G q U) (hh : Uniform P E X (growth q)) (he : E.Nonempty)
    (ht : 1 ≤ growth q) (hn : 0 < P.card) (h : Accurate X z)
    (hg : ∀ g, G g → Covers P E X q (growth q) g) (hy : U ⊆ E)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ‖z x-z y‖ ≤ 2) :
    occupied E z ≤ 7744*growth q^102 := by
  rcases hp with hm|⟨g,hg',hm⟩
  · have hx : (0:ℝ) < (E.image X).card := Nat.cast_pos.mpr (card_pos.mpr (he.image _))
    have h₁ : ((E.image X).card:ℝ) * U.card ≤
        (U.image X).card * (growth q^16 * P.card) := by
      rw [card_eq_sum_card_fiberwise (s:=U) (t:=U.image X) (f:=X) (fun _ h => mem_image_of_mem _ h),
        Nat.cast_sum,mul_sum,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro i hi
      apply le_trans _ (hh.flat i (image_mono _ hy hi))
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hy))) (Nat.cast_nonneg _)
    have h₂ : ((E.image X).card:ℝ) ≤ growth q^22 * (U.image X).card := by
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
      linarith only [mul_le_mul_of_nonneg_left hm hx.le,
        mul_le_mul_of_nonneg_left h₁ (show 0 ≤ growth q^6 by positivity)]
    have h₃ := hh.project h hy (fun _ => ()) (fun _ hx _ hy _ => hf _ hx _ hy)
    have h₄ : ((U.image fun _ => ()).card:ℝ) ≤ 1 := by
      exact_mod_cast (card_le_univ (U.image fun _ => ()))
    have h₅ : 0 ≤ occupied E z := Nat.cast_nonneg _
    apply le_of_mul_le_mul_right _ hx
    have hg : 0 < growth q := exp_pos _
    linarith only [mul_le_mul_of_nonneg_left h₂ h₅,
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ growth q^22 by positivity),
      mul_le_mul_of_nonneg_left h₄ (show 0 ≤ growth q^102*(E.image X).card by positivity)]
  exact (hg _ hg').initial hh he ht h hy hm hf
structure Calibrated (a : ι → Coordinate P) (I : Finset ι) (q C : ℝ)
    (S E : Finset ℂ) (G G' : Motion → Prop) (v : ℝ) (w : ι → ι → ℂ) : Prop where
  reg : Regime P q C
  dim : Size q ι
  fam : Family P q a S G
  frame : Frame a S I G (actionBound q) (mesh q) w
  act : Action a S I G (actionBound q)
  sub : E ⊆ S
  ne : E.Nonempty
  uniform : Uniform P E (labelsOf a w) (growth q)
  nice : ∀ g, G' g → G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧ Visible P E q g
  occurs : ∀ g, G' g → Occurs E g
  supply : Supply E G' (expense q P) v
  lim : Limit P q v
set_option maxHeartbeats 1600000 in
theorem Calibrated.nearly (h : Calibrated a I q C S E G G' v w) (hf : f ∈ rows I)
    (h₁ : osc a S f ≤ exp (level q 19))
    (ht : U ⊆ E) (hu : Probe P E G' q U) (h₂ : osc a U f ≤ 1) :
    Nearly a E (exp (-4*q)*P.card) (exp (level q 12)) f := by
  have hr := h.reg.toLarge
  have he := h.frame.accurate hr h.dim hf
    (h₁.trans (exp_le_exp.mpr (hr.level_mono (by norm_num))))
  have hh := hu.initial h.uniform h.ne (by linarith [hr.two_factor,hr.growth_ge])
    hr.pos he (fun _ hg => (h.nice _ hg).2.1) ht
    (fun _ hx _ hy => (le_osc a f hx hy).trans (h₂.trans (by norm_num)))
  let A := ((all E).image ofPair).filter G'
  have ha : ∀ g, G' g → g ∈ A := by
    intro g hg
    obtain ⟨z,hz,he⟩ := h.occurs _ hg
    exact mem_filter.mpr ⟨mem_image.mpr ⟨z,hz,he⟩,hg⟩
  obtain ⟨B,F,hF,hb⟩ := h.frame.tracked h.act hr h.dim h.fam h.ne h.sub h.uniform
    (A:=A) (fun _ hg => h.nice _ (mem_filter.mp hg).2) hf h₁ (hh.trans hr.growth_cost)
  have hfam := h.fam.mono h.sub (fun g hg => (h.nice g hg).1)
  obtain ⟨V,hv,hl,hh⟩ := hfam.propagate h.reg h.supply h.lim hF ha (by positivity)
    (h.dim.tracking_cost hr I)
  exact ⟨V,hv,hl.trans (h.dim.crop_cost hr I),(hh f hf hb).trans (h.dim.diameter_cost hr I)⟩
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- Detection
def Broad (a : ι → Coordinate P) (I : Finset ι) (q : ℝ) (S : Finset ℂ) :=
  ∀ U ⊆ S, P.card ≤ 2*U.card → ∀ f ∈ rows I, osc a S f ≤ actionBound q * osc a U f
def Detect (a : ι → Coordinate P) (I : Finset ι) (q : ℝ) (S : Finset ℂ)
    (G : Motion → Prop) :=
  ∀ Y ⊆ S, Probe P S G q Y → ∀ f ∈ rows I, osc a S f ≤ detection q * osc a Y f
theorem Probe.mono (h : Probe P U G' q E) (hs : U ⊆ S) (hg : ∀ g, G' g → G g) :
    Probe P S G q E := by
  rcases h with h|⟨g,hh,he⟩
  · exact Or.inl h
  exact Or.inr ⟨g,hg _ hh,he.trans (mul_le_mul_of_nonneg_left
    (pop_mono (product_subset_product Subset.rfl hs) _) (exp_pos _).le)⟩
theorem Detect.mono (h : Detect a I q S G) (hs : U ⊆ S) (hg : ∀ g, G' g → G g) :
    Detect a I q U G' := by
  intro Y hy hp f hf
  exact (osc_mono hs).trans (h Y (hy.trans hs) (hp.mono hs hg) f hf)
theorem Large.buffer (h : Large N q C) : actionBound q * detection q < exp (level q 19) := by
  unfold actionBound detection
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.level_mono (show (14:ℝ) ≤ 16 by norm_num),
    h.step (show (16:ℝ)+1 ≤ 19 by norm_num),level_pos q 16]
theorem Large.save (h : Large N q C) (hs : Size q ι) (I : Finset ι) :
    3^I.card * exp (level q 12) ≤ detection q := by
  unfold detection
  have ht := hs.pow h I (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.level_mono (show (2:ℝ) ≤ 12 by norm_num),
    h.step (show (12:ℝ)+1 ≤ 14 by norm_num),level_pos q 12]
set_option maxHeartbeats 1600000 in
theorem unscale (h : Large N q C) (hb : Broad a I q S)
    (hu : U ⊆ S) (hv : P.card ≤ 2*U.card) (hf : f ∈ rows I)
    (hh : ∀ c : ℂ, osc a S (c • f) ≤ exp (level q 19) → osc a E (c • f) ≤ 1 →
       osc a U (c • f) ≤ detection q) : osc a U f ≤ detection q * osc a E f := by
  have hn := osc_nonneg a S f
  by_cases hh' : osc a S f = 0
  · exact (osc_mono hu).trans (hh'.le.trans (mul_nonneg (exp_pos _).le (osc_nonneg ..)))
  let L := exp (level q 19)
  have hl : 0 < L := exp_pos _
  have hp : 0 < osc a S f := lt_of_le_of_ne hn (Ne.symm hh')
  let t := max (osc a E f) (osc a S f/L)
  have ht : 0 < t := lt_of_lt_of_le (div_pos hp hl) (le_max_right ..)
  have h₁ : osc a S f ≤ t * L := (div_le_iff₀ hl).mp (le_max_right ..)
  have h₂ : osc a E f ≤ t := le_max_left ..
  have he : ‖(t:ℂ)⁻¹‖ = t⁻¹ := by rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have h₃ : osc a U f ≤ t * detection q := by
    specialize hh (t:ℂ)⁻¹
    simp only [osc_smul,he,inv_mul_le_iff₀ ht,mul_one] at hh
    exact hh h₁ h₂
  rw [mul_comm]
  unfold t at h₃
  rw [max_def] at h₃
  split at h₃
  next =>
    exfalso
    have h₄ := (hb U hu hv f hf).trans (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le)
    rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hl] at h₄
    have he : actionBound q * detection q < L := h.buffer
    linarith only [h₄,mul_lt_mul_of_pos_left he hp]
  exact h₃
set_option maxHeartbeats 1600000 in
theorem Calibrated.common (h : Calibrated a I q C S E G G' v w) (hb : Broad a I q S)
    (he : 3*P.card ≤ 4*E.card) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ exp (-3*q)*P.card ∧ Detect a I q U G' := by
  let A := fun f => f ∈ rows I ∧ osc a S f ≤ exp (level q 19) ∧
    ∃ Y ⊆ E, Probe P E G' q Y ∧ osc a Y f ≤ 1
  have hh : ∀ f, A f → f ∈ rows I ∧ Nearly a E (exp (-4*q)*P.card)
      (exp (level q 12)) f := by
    rintro f ⟨hf,hs,Y,hy,hp,hu⟩
    exact ⟨hf,h.nearly hf hs hy hp hu⟩
  obtain ⟨U,hu,hl,hU⟩ := combine A (by positivity) (exp_pos _).le hh
  have h₁ : ((E \ U).card:ℝ) ≤ exp (-3*q)*P.card := by
    apply hl.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := h.dim.sub I
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast); linarith [h.reg.ge]
  have h₂ : P.card ≤ 2*U.card := by
    have he' : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast he
    have hk : 4*exp (-3*q) ≤ 1 := by rw [← exp_zero];((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.reg.size]
    have hh' : (P.card:ℝ) ≤ 2*U.card := by
      rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at h₁
      linarith only [h₁,he',mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hh'
  refine ⟨U,hu,h₁,?_⟩
  intro Y hy hp f hf
  apply unscale h.reg.toLarge hb (hu.trans h.sub) h₂ hf
  intro c hc hc'
  exact (hU (c • f) ⟨(rows _).smul_mem c hf,hc,Y,hy.trans hu,hp.mono hu (fun _ h => h),
    hc'⟩).trans (h.reg.save h.dim I)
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- Recondition
structure State (a : ι → Coordinate P) (I : Finset ι) (q : ℝ)
    (S : Finset ℂ) (G : Motion → Prop) (v : ℝ) : Prop where
  family : Family P q a S G
  supply : Supply S G (expense q P) v
  faithful : Faithful a S I
  detect : Detect a I q S G
  visible : ∀ g, G g → Visible P S q g
theorem Large.shrink (h : Large N q C) {U : Finset ℂ} (hu : U ⊆ S)
    (hs : 7*N ≤ 8*S.card) (hl : ((S \ U).card:ℝ) ≤ exp (-10*q)*N) :
    3*N ≤ 4*U.card := by
  have hs' : 7*(N:ℝ) ≤ 8*S.card := by exact_mod_cast hs
  have hk : 8*exp (-10*q) ≤ 1 := by rw [← exp_zero];((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at hl
  have hu' : 3*(N:ℝ) ≤ 4*U.card := by
    linarith only [hl,hs',mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg N : (0:ℝ) ≤ _)]
  exact_mod_cast hu'
theorem Large.probe_half (h : Large P.card q C) (hU : P.card ≤ 2*U.card) :
    Probe P S G q U := by
  left
  apply le_trans (show (P.card:ℝ) ≤ 2*U.card by exact_mod_cast hU)
  have h₂ := h.two_factor.trans h.growth_ge
  exact mul_le_mul_of_nonneg_right (h₂.trans (le_self_pow₀ (by linarith)
    (by norm_num : (6:ℕ) ≠ 0))) (Nat.cast_nonneg _)
theorem Faithful.shrink (hf : Faithful a S I) (hb : Broad a I q S)
    (hu : U ⊆ S) (hh : P.card ≤ 2*U.card) : Faithful a U I := by
  intro f h hl
  have he := hb U hu hh f h
  rw [hl,mul_zero] at he
  exact hf f h (he.antisymm (osc_nonneg ..))
set_option maxHeartbeats 1600000 in
theorem recondition (h : Regime P q C) (hs : Size q ι)
    (ha : Family P q a S G) (hg : Supply S G (expense q P) v)
    (hf : Faithful a S I) (hb : Broad a I q S) (hc : Action a S I G (actionBound q))
    (hu : 7*P.card ≤ 8*S.card) (hv : Limit P q (v+2*toll P)) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ exp (-2*q)*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧ State a I q U G' (v+3*toll P) := by
  have hl : 0 ≤ toll P := by unfold toll;positivity
  have hv' : Limit P q v := le_trans (by linarith : v ≤ v+2*toll P) hv
  obtain ⟨w,hw⟩ := has_frame hf (one_le_exp_iff.mpr (level_pos ..).le)
    (exp_pos _).le hc
  obtain ⟨E,he,hE,hd,H,hh,ht⟩ := hw.uniform h hs ha (by omega) hv' hg
  have h₁ := h.shrink he hu hE
  have hn := h.pos
  have hcal : Calibrated a I q C S E G (fun g => H g ∧ Occurs E g)
      (v+2*toll P) w :=
    ⟨h,hs,ha,hw,hc,he,card_pos.mp (by omega),hd,fun g h => hh g h.1,
      fun _ h => h.2,ht.occurs,hv⟩
  obtain ⟨U,hU,h₂,h₃⟩ := hcal.common hb h₁
  have h₄ : ((S \ U).card:ℝ) ≤ exp (-2*q)*P.card := by
    apply (loss_trans he hU hE h₂).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);rw [max_def];split <;> linarith [h.size]
  have h₅ : P.card ≤ 2*U.card := by
    have hs' : 7*(P.card:ℝ) ≤ 8*S.card := by exact_mod_cast hu
    have hk : 8*exp (-2*q) ≤ 1 := by rw [← exp_zero];((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
    rw [card_sdiff_of_subset (hU.trans he),Nat.cast_sub (card_le_card (hU.trans he))] at h₄
    have hu' : (P.card:ℝ) ≤ 2*U.card := by
      linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hu'
  have hsub := hU.trans he
  let K := fun g => (H g ∧ Occurs E g) ∧ Visible P U q g
  have hk : ∀ g, K g → G g := fun g h => (hh g h.1.1).1
  refine ⟨U,hsub,h₄,K,hk,ha.mono hsub hk,?_,hf.shrink hb hsub h₅,
    h₃.mono Subset.rfl (fun _ h => h.1),fun _ h => h.2⟩
  rw [show v+3*toll P = v+2*toll P+P.card^3 by unfold toll;ring]
  exact (hcal.supply.mono hU (fun _ hg => hg) le_rfl le_rfl).visible h (hsub.trans ha.sub)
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- Observable
def cutoff (q : ℝ) (N : ℕ) := exp (-4*q)*N
theorem Large.cutoff_gt (h : Large N q C) : 1 < cutoff q N := by
  rw [cutoff,h.card,← exp_add,one_lt_exp_iff]
  linarith [h.ge,h.big]
theorem Large.cutoff_small (h : Large N q C) (hs : N ≤ 2*S.card) :
    cutoff q N ≤ S.card := by
  have hs' : (N:ℝ) ≤ 2*S.card := by exact_mod_cast hs
  have ht : 2*exp (-4*q) ≤ 1 := by rw [← exp_zero];((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
  unfold cutoff
  linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N : (0:ℝ) ≤ _)]
theorem Large.product (h : Large N q C) (hs : cutoff q N ≤ S.card)
    (hu : cutoff q N ≤ U.card) :
    exp (-11*q)*N^2 < ((S ×ˢ U).card:ℝ) := by
  rw [card_product,Nat.cast_mul]
  apply lt_of_lt_of_le _ (mul_le_mul hs hu (zero_le_one.trans h.cutoff_gt.le)
    (Nat.cast_nonneg _))
  rw [← sq,cutoff,mul_pow,← Real.exp_nat_mul]
  apply mul_lt_mul_of_pos_right _ (by exact pow_pos (Nat.cast_pos.mpr h.pos) _)
  rw [exp_lt_exp];push_cast;linarith [h.size]
theorem Supply.observer (hs : Supply S G (expense q P) v) (h : Regime P q C)
    (hv : Limit P q v) (hp : S ⊆ P) (hu : U ⊆ S) (hh : cutoff q P.card ≤ U.card) :
    ∃ g, G g ∧ Visible P U q g := by
  by_contra! hn
  apply (h.product hh hh).not_ge
  apply hs.small h hp hv h.limit_toll (product_subset_product hu hu)
  intro R hr ht
  apply h.rare (hr.trans (comparisons_mono (offDiag_mono hp) _))
  intro z hz
  obtain ⟨h₁,h₂,hg⟩ := ht z hz
  exact ⟨mem_product.mpr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩,hn _ hg⟩
theorem Visible.domain_probe (h : Visible P U q g) (hg : G g) (hu : U ⊆ S) :
    Probe P S G q (domain U g) := by
  have hl : matchesOf (U ×ˢ U) g ⊆ matchesOf (domain U g ×ˢ S) g := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_matchesOf.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨mem_domain.mpr ⟨hx,he.symm ▸ hy⟩,hu hy⟩,he⟩
  rw [Visible,← pop_full U] at h
  exact Or.inr ⟨g,hg,h.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hl)) (exp_pos _).le)⟩
theorem osc_residual (hp : U ⊆ P) (f : ι → ℂ) (g : Motion) (i : ι) :
    osc a (domain U g) (residual a g i f) ≤ (1+‖(a i).slope g‖) * osc a U f := by
  have hn := osc_nonneg a U f
  have hm (x) (hx : x ∈ domain U g) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g := by
    obtain ⟨hx,hy⟩ := mem_domain.mp hx
    exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨hp hx,hp hy⟩,rfl⟩
  apply osc_le (by positivity)
  intro x hx y hy
  have he := along_residual (f:=f) (a:=a) (i:=i) (hm _ hx) (hm _ hy)
  obtain ⟨hx,hx'⟩ := mem_domain.mp hx
  obtain ⟨hy,hy'⟩ := mem_domain.mp hy
  rw [he,add_mul,one_mul]
  exact norm_sub_le_of_le (le_osc _ _ hx' hy') ((norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (le_osc _ _ hx hy) (norm_nonneg _)))
set_option maxHeartbeats 1600000 in
theorem State.observe (hs : State a I q S G v) (h : Large N q C)
    (hg : G g) (hu : U ⊆ S) (hv : Visible P U q g)
    (hf : f ∈ rows (insert i I)) :
    osc a S (residual a g i f) ≤ exp (2*level q 14)*osc a U f := by
  have hh := hs.detect _ ((filter_subset _ _).trans hu)
    (hv.domain_probe hg hu) _ (rows_residual (g:=g) (a:=a) hf)
  apply (hh.trans (mul_le_mul_of_nonneg_left
    (osc_residual (hu.trans hs.family.sub) _ _ _) (exp_pos _).le)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  have ht : Cap ‖(a i).slope g‖ (level q 1) :=
    ⟨norm_nonneg _,((hs.family.band _ hg i).relax h).1⟩
  unfold detection
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_right (level_pos ..).le]
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.step (show (1:ℝ)+1 ≤ 14 by norm_num)]
set_option maxHeartbeats 1600000 in
theorem State.independent (hs : State a I q S G v) (h : Regime P q C)
    (hv : Limit P q v) (hu : U ⊆ S) (hh : cutoff q P.card ≤ U.card) (i : ι) :
    Faithful a U (insert i I) := by
  obtain ⟨g,hg,hg'⟩ := hs.supply.observer h hv hs.family.sub hu hh
  have hp : 1 < U.card := by exact_mod_cast (h.cutoff_gt.trans_le hh)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hp
  intro b hb he
  have ht := hs.observe h.toLarge hg hu hg' hb
  rw [he,mul_zero] at ht
  have hr := hs.faithful _ (rows_residual (a:=a) (g:=g) hb)
    (ht.antisymm (osc_nonneg ..))
  have hu' (j) (hj : j ≠ i) : b j = 0 := by
    have hn : (a j).slope g ≠ (a i).slope g := fun e => hj (hs.family.sep _ hg e)
    have hj' := congrFun hr j
    simp only [residual,moved,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hj'
    rw [mul_comm _ (b j),← mul_sub] at hj'
    exact (mul_eq_zero.mp hj').resolve_right (sub_ne_zero.mpr hn)
  have hv' : b = Pi.single i (b i) := by
    ext1 j
    by_cases hj : j = i
    · subst j; simp
    rw [hu' _ hj,Pi.single_eq_of_ne hj]
  have hz := (le_osc a b hx hy).trans he.le
  have h₀ := norm_le_zero_iff.mp hz
  conv_lhs at h₀ => rw [hv']
  simp only [along,single_dotProduct,← mul_sub] at h₀
  have hi := (mul_eq_zero.mp h₀).resolve_right
    (sub_ne_zero.mpr fun h' => hxy ((a i).inj (hs.family.sub (hu hx)) (hs.family.sub (hu hy)) h'))
  exact funext fun j => by by_cases hj : j = i;exact hj.symm ▸ hi;exact hu' j hj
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- OuterRatio
theorem ratio_approx {x y t : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ}
    (h : 1024*(n:ℝ)*‖y-t*x‖ ≤ ‖y‖) : Approx n (y/x) t := by
  refine ⟨div_ne_zero hy hx,?_⟩
  rw [norm_sub_rev,div_sub' hx,mul_comm x t,norm_div,norm_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (norm_nonneg _)
theorem Large.outer_size (h : Large N q C) :
    1024*(precision (firstLevel q):ℝ)*
      (1 + exp (level q 1) + exp (2*level q 14)) ≤ exp (4*level q 14) := by
  have hr : Range q (firstLevel q) := ⟨le_rfl,h.first⟩
  have ht : Cap (precision (firstLevel q)) (400*firstLevel q) := by
    refine ⟨Nat.cast_nonneg _,?_⟩
    linarith [h.round hr,exp_pos (400*firstLevel q)]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.first_small,h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.step (show (1:ℝ)+1 ≤ 14 by norm_num)]
def exterior (a : ι → Coordinate P) (f : ι → ℂ) (S : Finset ℂ) (q : ℝ) (x : ℂ) (s : ℝ) :=
  S.filter fun y => exp (4*level q 14)*s ≤ ‖along a f y-along a f x‖
set_option maxHeartbeats 1600000 in
theorem State.outer (hs : State a I q S G v) (h : Large N q C)
    (hf : f ∈ rows (insert i I)) (hu : U ⊆ S) (hx : x ∈ U)
    (hp : 0 < osc a U f) {z : Comparison} (hz : z ∈ all S)
    (hg : G (ofPair z)) (hv : Visible P U q (ofPair z))
    (h₁ : z.1 ∈ exterior a f S q x (osc a U f) ×ˢ U)
    (h₂ : z.2 ∈ exterior a f S q x (osc a U f) ×ˢ U) :
    Approx (precision (firstLevel q))
      ((along a f z.2.1-along a f x)/(along a f z.1.1-along a f x)) ((a i).slope (ofPair z)) := by
  obtain ⟨h₁',h₁⟩ := mem_product.mp h₁
  obtain ⟨h₂',h₂⟩ := mem_product.mp h₂
  obtain ⟨h₁',hl⟩ := mem_filter.mp h₁'
  obtain ⟨_,hr⟩ := mem_filter.mp h₂'
  have hn := mul_pos (exp_pos (4*level q 14)) hp
  apply ratio_approx (norm_pos_iff.mp (hn.trans_le hl)) (norm_pos_iff.mp (hn.trans_le hr))
  let b := (a i).slope (ofPair z)
  let s := osc a U f
  have hm := comparisons_mono (offDiag_mono hs.family.sub) lengthOf hz
  have he := (le_osc a _ h₁' (hu h₁)).trans (hs.observe h hg hu hv hf)
  have he' := along_residual (a:=a) (i:=i) (f:=f) (left_mem hm) (right_mem hm)
  change ‖along a _ (left z).1 - along a _ (right z).1‖ ≤ _ at he
  rw [he'] at he
  have hbp : ‖b‖ ≤ exp (level q 1) := ((hs.family.band _ hg i).relax h).1
  have h₃ : ‖(along a f z.2.2-along a f x) - b * (along a f z.1.2-along a f x)‖ ≤
      (1+exp (level q 1))*s := by
    rw [add_mul,one_mul]
    exact norm_sub_le_of_le (le_osc a f h₂ hx) ((norm_mul _ _).le.trans
      (mul_le_mul hbp (le_osc _ _ h₁ hx) (norm_nonneg _) (exp_pos _).le))
  apply le_trans _ hr
  apply le_trans _ (mul_le_mul_of_nonneg_right h.outer_size hp.le)
  conv_rhs => rw [mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ ((norm_add_le ..).trans (add_le_add h₃ he))
  simp only [b,left,right]
  exact le_of_eq (congrArg norm (by ring))
set_option maxHeartbeats 1600000 in
theorem State.exterior_small (hs : State a I q S G v) (h : Regime P q C)
    (hv : Limit P q v) (hf : f ∈ rows (insert i I)) (hu : U ⊆ S)
    (hU : cutoff q P.card ≤ U.card) (hx : x ∈ U) (hp : 0 < osc a U f) :
    ((exterior a f S q x (osc a U f)).card:ℝ) < cutoff q P.card := by
  have hl := h.toLarge
  let E := exterior a f S q x (osc a U f)
  let η := exp (-100*firstLevel q)
  let J := gapCost P.card C (middle q) (exp (-200*q)) η
  have ht : Limit P q (J*P.card^3+toll P) := by
    have hj : Cap J (12*q) := by
      have hc := h.const
      unfold J η
      rw [gapCost,middle,Real.log_exp,h.log]
      ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
      simp only [max_def]
      split_ifs <;> linarith [h.size,h.ge,large_level h.size (le_refl (firstLevel q))]
    rw [Limit,toll,← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_def];split <;> linarith [h.size]
  by_contra! hh
  apply (hl.product hh hU).not_ge
  apply hs.supply.small h hs.family.sub hv ht (product_subset_product (filter_subset _ _) hu)
  intro R hr he
  rw [← card_filter_add_card_filter_not (s:=R) (fun t => Visible P U q (ofPair t)),
    Nat.cast_add]
  apply add_le_add
  · apply (hs.family.slopes i _ ⟨le_rfl,h.first⟩).approx_count
      (prec_pos _) h.incidences h.const.nonneg h.middle_ge h.pos hs.family.sub
      ((filter_subset _ _).trans hr)
      (fun t => (along a f t.2 - along a f x)/(along a f t.1 - along a f x))
      _ h.Hδ (exp_pos _) (exp_pos _).le
    intro t ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂,hg⟩ := he t ht
    exact hs.outer hl hf hu hx hp (hr ht) hg hh h₁ h₂
  apply h.rare ((filter_subset _ _).trans
    (hr.trans (comparisons_mono (offDiag_mono hs.family.sub) _)))
  intro t ht
  obtain ⟨ht,hb⟩ := mem_filter.mp ht
  obtain ⟨h₁,h₂,_⟩ := he t ht
  exact ⟨mem_product.mpr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩,hb⟩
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- Adjoin
set_option maxHeartbeats 1600000 in
theorem State.adjoin_row (hs : State a I q S G v) (h : Regime P q C) (hv : Limit P q v)
    (hf : f ∈ rows (insert i I)) (hu : U ⊆ S) (hh : P.card ≤ 2*U.card)
    (he : osc a U f ≤ 1) : Nearly a S (cutoff q P.card) (2*exp (4*level q 14)) f := by
  have hU := h.cutoff_small hh
  have ht : 1 < U.card := by exact_mod_cast (h.cutoff_gt.trans_le hU)
  by_cases hz : osc a U f = 0
  · have hf' := hs.independent h hv hu hU i f hf hz
    exact ⟨S,Subset.rfl,by simp [show 0 ≤ cutoff q P.card from zero_le_one.trans h.cutoff_gt.le],
      by simp [hf',osc];positivity⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have hp : 0 < osc a U f := lt_of_le_of_ne (osc_nonneg ..) (Ne.symm hz)
  let E := exterior a f S q x (osc a U f)
  refine ⟨S \ E,sdiff_subset,?_,osc_le (by positivity) ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self (show E ⊆ S from filter_subset _ _)]
    exact (hs.exterior_small h hv hf hu hU hx hp).le
  have hr (y) (hy : y ∈ S \ E) : ‖along a f y - along a f x‖ ≤ exp (4*level q 14) := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact (le_of_not_ge (fun he => hn (mem_filter.mpr ⟨hy,he⟩))).trans
      (mul_le_of_le_one_right (exp_pos _).le he)
  intro y hy z hz
  rw [two_mul,← sub_sub_sub_cancel_right (along a f y) (along a f z) (along a f x)]
  exact norm_sub_le_of_le (hr y hy) (hr z hz)
set_option maxHeartbeats 1600000 in
theorem State.adjoin_broad (hs : State a I q S G v) (h : Regime P q C)
    (hd : Size q ι) (hv : Limit P q v) (i : ι) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-3*q)*P.card ∧ Broad a (insert i I) q E := by
  let J := insert i I
  let A := fun f => f ∈ rows J ∧ ∃ U ⊆ S, P.card ≤ 2*U.card ∧ osc a U f ≤ 1
  have hA : ∀ f, A f → f ∈ rows J ∧ Nearly a S (cutoff q P.card)
      (2*exp (4*level q 14)) f := by
    rintro f ⟨hf,U,hU,hh,hu⟩
    exact ⟨hf,hs.adjoin_row h hv hf hU hh hu⟩
  obtain ⟨E,he,hl,hm⟩ := combine A (zero_le_one.trans h.cutoff_gt.le) (by positivity) hA
  refine ⟨E,he,?_,?_⟩
  · apply hl.trans
    rw [cutoff,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := hd.sub J
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.ge]
  intro U hu hh f hf
  by_cases hz : osc a U f = 0
  · have ht := hs.independent h hv (hu.trans he) (h.cutoff_small hh) i f hf hz
    simp [ht,osc]
  have hp := lt_of_le_of_ne (osc_nonneg a U f) (Ne.symm hz)
  let c := (osc a U f:ℂ)⁻¹
  have hc (V : Finset ℂ) : osc a V (c • f) = (osc a U f)⁻¹ * osc a V f := by
    rw [osc_smul];simp [c,abs_of_pos hp]
  have h₁ := hm (c • f) ⟨(rows _).smul_mem _ hf,U,hu.trans he,hh,
    by rw [hc,inv_mul_cancel₀ hp.ne']⟩
  rw [hc,inv_mul_le_iff₀ hp,mul_comm] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_right _ hp.le
  have ht := hd.pow h.toLarge J (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  unfold actionBound
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.level_mono (show (2:ℝ) ≤ 14 by norm_num),
    h.level_ge (show (1:ℝ) ≤ 2 by norm_num),h.size,
    h.step (show (14:ℝ)+1 ≤ 16 by norm_num)]
set_option maxHeartbeats 1600000 in
theorem State.adjoin_action (hs : State a I q S G v) (h : Large N q C)
    (he : E ⊆ S) (i : ι) :
    Action a E (insert i I) (fun g => G g ∧ Visible P E q g) (actionBound q) := by
  rintro g ⟨hg,hv⟩ f hf j
  have hu := (osc_mono he).trans (hs.observe h hg he hv hf)
  have ht (k) := ((hs.family.band _ hg k).relax h).1
  have hm : osc a E (residual a g j f) ≤ osc a E (residual a g i f) +
      ‖(a j).slope g - (a i).slope g‖ * osc a E f := by
    rw [← osc_smul]
    have heq : residual a g j f =
        residual a g i f - ((a j).slope g - (a i).slope g) • f := by
      rw [residual,residual,sub_smul];abel
    rw [heq]
    exact osc_sub ..
  apply (hm.trans (add_le_add hu (mul_le_mul_of_nonneg_right
    (norm_sub_le_of_le (ht j) (ht i)) (osc_nonneg ..)))).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  unfold actionBound
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_self,max_def]
  split <;> linarith [h.step (show (14:ℝ)+1 ≤ 16 by norm_num),h.size,
    h.level_ge (show (1:ℝ) ≤ 1 by norm_num),h.level_mono (show (1:ℝ) ≤ 14 by norm_num)]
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- Flag
def pointLoss (q : ℝ) (m : ℕ) := exp (-5*q)+2*m*exp (-2*q)
def totalCost (P : Finset ℂ) (q : ℝ) (m : ℕ) :=
  exp (24*q)*toll P + toll P + 4*m*toll P
theorem Large.point_loss (h : Large N q C) (hd : Size q ι) (I : Finset ι) :
    pointLoss q I.card ≤ exp (-q) := by
  have ht := hd.sub I
  unfold pointLoss
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]
theorem Large.total_cost (h : Large P.card q C) (hd : Size q ι) (I : Finset ι) :
    Limit P q (totalCost P q I.card+3*toll P) := by
  have ht := hd.sub I
  have hn := h.num
  unfold Limit totalCost toll
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.size]
theorem Large.retained (h : Large P.card q C) (hu : S ⊆ P)
    (he : ((P \ S).card:ℝ) ≤ exp (-q)*P.card) : 15*P.card ≤ 16*S.card := by
  have ht : 16*exp (-q) ≤ 1 := by rw [← exp_zero];((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at he
  have hh : 15*(P.card:ℝ) ≤ 16*S.card := by
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  exact_mod_cast hh
theorem Large.remaining (h : Large P.card q C) (hu : U ⊆ S)
    (he : ((S \ U).card:ℝ) ≤ exp (-3*q)*P.card) (hs : 15*P.card ≤ 16*S.card) :
    7*P.card ≤ 8*U.card := by
  have ht : 16*exp (-3*q) ≤ 1 := by rw [← exp_zero];((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
  rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at he
  have hh : 7*(P.card:ℝ) ≤ 8*U.card := by
    have hs' : 15*(P.card:ℝ) ≤ 16*S.card := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  exact_mod_cast hh
set_option maxHeartbeats 1600000 in
theorem State.extend (h : Regime P q C) (hd : Size q ι)
    (hs : State a I q S G (totalCost P q I.card))
    (hl : ((P \ S).card:ℝ) ≤ pointLoss q I.card*P.card) (hi : i ∉ I) :
    ∃ U ⊆ S, ((P \ U).card:ℝ) ≤ pointLoss q (insert i I).card*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧
        State a (insert i I) q U G' (totalCost P q (insert i I).card) := by
  have hn := h.retained hs.family.sub (hl.trans
    (mul_le_mul_of_nonneg_right (h.point_loss hd _) (Nat.cast_nonneg _)))
  have hp := h.total_cost hd I
  have ht : 0 ≤ toll P := by unfold toll;positivity
  have hv : Limit P q (totalCost P q I.card) := le_trans (le_add_of_nonneg_right
    (show 0 ≤ 3*toll P by positivity)) hp
  obtain ⟨E,he,hE,hb⟩ := hs.adjoin_broad h hd hv i
  have he' := h.remaining he hE hn
  have hf := hs.independent h hv he (h.cutoff_small (by omega)) i
  let H := fun g => G g ∧ Visible P E q g
  have hx : Family P q a E H := hs.family.mono he (fun _ h => h.1)
  have hh : Supply E H (expense q P) (totalCost P q I.card+toll P) :=
    (hs.supply.mono he (fun _ hh => hh) le_rfl le_rfl).visible h hx.sub
  have hu : Limit P q ((totalCost P q I.card+toll P)+2*toll P) := by
    rw [add_assoc,show toll P+2*toll P = 3*toll P by ring]
    exact hp
  obtain ⟨U,hU,hl',G',hg,hr⟩ := recondition h hd hx hh hf hb
    (hs.adjoin_action h.toLarge he i) he' hu
  refine ⟨U,hU.trans he,?_,G',fun _ h' => (hg _ h').1,?_⟩
  · apply (loss_trans hs.family.sub (hU.trans he) hl (loss_trans he hU hE hl')).trans
    rw [card_insert_of_notMem hi,pointLoss,pointLoss,Nat.cast_add,Nat.cast_one]
    have hm := exp_le_exp.mpr (show -3*q ≤ -2*q by linarith [h.ge])
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  rw [card_insert_of_notMem hi,show totalCost P q (I.card+1) =
      totalCost P q I.card+toll P+3*toll P by unfold totalCost; push_cast; ring]
  exact hr
set_option maxHeartbeats 1600000 in
theorem Regime.flag (h : Regime P q C) (hd : Size q ι)
    (ha : Family P q a S G)
    (hl : ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card)
    (hh : Supply S G (expense q P) (exp (24*q)*toll P)) (I : Finset ι) :
    ∃ U ⊆ S, ((P \ U).card:ℝ) ≤ pointLoss q I.card*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧
        State a I q U G' (totalCost P q I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    let H := fun g => G g ∧ Visible P S q g
    have he : ∀ g, H g → G g := fun _ h => h.1
    refine ⟨S,Subset.rfl,by simpa [pointLoss] using hl,H,he,ha.mono Subset.rfl he,
      ?_,fun _ hf _ => rows_empty hf,?_,fun _ h => h.2⟩
    · simp only [totalCost,card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero]
      exact hh.visible h ha.sub
    intro Y _ _ f hf
    simp [rows_empty hf,osc]
  | @insert i I hi ih =>
    obtain ⟨V,hv,hV,H,hh,ht⟩ := ih
    obtain ⟨U,hu,hU,H',h',ht'⟩ := ht.extend h hd hV hi
    exact ⟨U,hu.trans hv,hU,H',fun _ hh' => hh _ (h' _ hh'),ht'⟩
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
-- Simultaneous
set_option maxHeartbeats 1600000 in
theorem State.action (hs : State a I q S G v) (h : Large N q C) :
    Action a S I G (actionBound q) := by
  intro g hg f hf i
  have hu := hs.detect _ (filter_subset _ _)
    ((hs.visible g hg).domain_probe hg Subset.rfl) _ (rows_residual (a:=a) (g:=g)
      (rows_mono (subset_insert i I) hf))
  apply (hu.trans (mul_le_mul_of_nonneg_left
    (osc_residual hs.family.sub _ _ _) (exp_pos _).le)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (osc_nonneg ..)
  have ht : Cap ‖(a i).slope g‖ (level q 1) :=
    ⟨norm_nonneg _,((hs.family.band _ hg i).relax h).1⟩
  unfold actionBound detection
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_right (level_pos ..).le]
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num),
    h.level_mono (show (1:ℝ) ≤ 14 by norm_num),h.step (show (14:ℝ)+1 ≤ 16 by norm_num)]
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P S : Finset ℂ} {R : Finset Comparison} {q C v y : ℝ} {G : Motion → Prop}
    {ι : Type*} [Fintype ι] {a : ι → Coordinate P}
-- ContractingDifference
theorem Supply.rich (hs : Supply S G (expense q P) v) (h : Regime P q C)
    (hv : Limit P q v) (hp : S ⊆ P) (hh : P.card ≤ 2*S.card) :
    ∃ R ⊆ all S, (∀ z ∈ R, G (ofPair z)) ∧ toll P < (R.card:ℝ) := by
  by_contra! hn
  have hd := h.cutoff_small hh
  apply (h.product hd hd).not_ge
  apply hs.small h hp hv h.limit_toll Subset.rfl
  intro R hr ht
  exact hn _ hr (fun z hz => (ht z hz).2.2)
theorem Large.close_of_dist {u : ℂ} {g : Motion} {b : Coordinate P}
    (h : Large P.card q C) (hy : Range q y) (hu : exp (-y) ≤ ‖u‖)
    (he : ‖b.slope g - u‖ ≤ exp (-402*y)) : Close b u (precision y) g := by
  have hp := (exp_pos _).trans_le hu
  have hn := norm_pos_iff.mp hp
  have hr : 32*(precision y:ℝ) ≤ exp (400*y) := by
    linarith [h.round hy,Nat.cast_nonneg (α:=ℝ) (precision y)]
  unfold Close
  rw [div_sub_one hn, norm_div,← mul_div_assoc,div_le_iff₀ hp,one_mul]
  apply (mul_le_mul hr he (norm_nonneg _) (exp_pos _).le).trans
  rw [← Real.exp_add]
  apply le_trans _ hu
  rw [exp_le_exp]
  linarith [large_level h.size hy.1,h.size]
omit [Fintype ι] in
theorem Family.few (hf : Family P q a S G) (h : Large P.card q C) (hy : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z))
    (i : ι) (u : ℂ) (hu : exp (-y) ≤ ‖u‖)
    (he : ∀ z ∈ R, ‖(a i).slope (ofPair z) - u‖ ≤ exp (-402*y)) :
    (R.card:ℝ) ≤ exp (-100*y)*toll P := by
  have hw := motion_fibers hr (G:=R.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => S ×ˢ S) (fun _ => S ×ˢ S)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hr hz))).1)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hr hz))).1)
  simp_rw [pop_full,← sq] at hw
  apply hw.trans
  apply hf.slopes i y hy u (norm_pos_iff.mp ((exp_pos _).trans_le hu))
  rintro _ hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact ⟨hf.mid _ (hg _ hz), h.close_of_dist hy hu (he _ hz)⟩
set_option maxHeartbeats 1600000 in
theorem Family.avoid (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (hy : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z))
    (hb : exp (-10*y)*toll P < (R.card:ℝ))
    (U : ι → Finset ℂ) (hu : ∀ i, ((U i).card:ℝ) ≤ exp y)
    (hn : ∀ i, ∀ u ∈ U i, exp (-y) ≤ ‖u‖) :
    ∃ z ∈ R, ∀ i, ∀ u ∈ U i, exp (-402*y) < ‖(a i).slope (ofPair z)-u‖ := by
  let B (i : ι) (u : ℂ) :=
    R.filter fun z => ‖(a i).slope (ofPair z)-u‖ ≤ exp (-402*y)
  have hc (i) : (((U i).biUnion (B i)).card:ℝ) ≤ exp y * (exp (-100*y)*toll P) := by
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hu i) (by unfold toll; positivity))
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro u huu
    exact hf.few h hy ((filter_subset _ _).trans hr) (fun _ hz => hg _ (mem_filter.mp hz).1)
      i u (hn _ _ huu) (fun _ hz => (mem_filter.mp hz).2)
  by_contra! hh
  have hs : R ⊆ univ.biUnion (fun i => (U i).biUnion (B i)) := by
    intro z hz
    obtain ⟨i,u,hu,he⟩ := hh _ hz
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hz,he⟩⟩⟩
  apply hb.not_ge
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply (union_real _ hc).trans
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold toll; positivity)
  unfold Size at hd
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [large_level h.size hy.1,h.size]
set_option maxHeartbeats 1600000 in
theorem Family.gaps (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (hy : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z)) (hb : toll P < (R.card:ℝ)) :
    ∃ g, G g ∧ ∀ i, exp (-804*y) < ‖(a i).slope g ^ 2 - 1‖ := by
  have hy' := large_level h.size hy.1
  have ht : exp (-10*y)*toll P < (R.card:ℝ) :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by unfold toll; positivity)
      (exp_le_one_iff.mpr (by linarith [h.size]))) hb
  let U := ({1,-1} : Finset ℂ)
  have hu : (U.card:ℝ) ≤ exp y := by
    have : U.card ≤ 2 := (card_insert_le ..).trans (by simp)
    apply (Nat.cast_le.mpr this).trans
    push_cast
    linarith [h.size,Real.add_one_le_exp y]
  have hn : ∀ u ∈ U, exp (-y) ≤ ‖u‖ := by
    have hw : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith [h.size])
    intro u hm
    simp only [U,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl <;> simpa using hw
  obtain ⟨z,hz,he⟩ := hf.avoid h hd hy hr hg ht (fun _ => U) (fun _ => hu) (fun _ => hn)
  refine ⟨ofPair z,hg _ hz,fun i => ?_⟩
  have h₁ := he i 1 (by simp [U])
  have h₂ := he i (-1) (by simp [U])
  rw [sub_neg_eq_add] at h₂
  rw [show -804*y = -402*y + -402*y by ring,Real.exp_add,
    show (a i).slope (ofPair z)^2-1 =
      ((a i).slope (ofPair z)-1)*((a i).slope (ofPair z)+1) by ring, norm_mul]
  exact (mul_lt_mul_of_pos_right h₁ (exp_pos _)).trans
    (mul_lt_mul_of_pos_left h₂ ((exp_pos _).trans h₁))
end Erdos89.Scale
end
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P S : Finset ℂ} {R : Finset Comparison} {q C v y t : ℝ} {G : Motion → Prop}
    {ι : Type*} [Fintype ι] {a : ι → Coordinate P}
def bins (a : ι → Coordinate P) (t : ℝ) (z : Comparison) (i : ι × Bool) :=
  Axes.plane.cell ((exp (2*t):ℂ) * (a i.1).slope (ofPair z)) i.2
omit [Fintype ι] in
theorem bins_near {z z' : Comparison} (ht : 1 ≤ t) (hb : bins a t z = bins a t z') (i : ι) :
    ‖(a i).slope (ofPair z)-(a i).slope (ofPair z')‖ ≤ exp (-t) := by
  have he := Axes.plane.near (x:= (exp (2*t):ℂ) * (a i).slope (ofPair z))
    (y:=(exp (2*t):ℂ) * (a i).slope (ofPair z')) (funext fun b => congrFun hb (i,b))
  rw [← mul_sub,norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le] at he
  apply le_of_mul_le_mul_left _ (exp_pos (2*t))
  rw [← Real.exp_add,show 2*t + -t = t by ring]
  exact he.trans (by linarith [Real.add_one_le_exp t])
omit [Fintype ι] in
theorem Family.bin_scale (hf : Family P q a S G) (h : Large P.card q C)
    (ht : level q 1 ≤ t) {z : Comparison} (hg : G (ofPair z)) (i : ι) :
    ‖(exp (2*t):ℂ) * (a i).slope (ofPair z)‖ ≤ exp (3*t) := by
  rw [norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le]
  have hm : Cap ‖(a i).slope (ofPair z)‖ (level q 1) :=
    ⟨norm_nonneg _,((hf.band _ hg i).relax h).1⟩
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith
set_option maxHeartbeats 1600000 in
theorem Family.bins_card (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (ht : level q 1 ≤ t) (hy : 10*level q 1*t ≤ y)
    (hg : ∀ z ∈ R, G (ofPair z)) : ((R.image (bins a t)).card:ℝ) ≤ exp y := by
  let m := ⌈exp (4*t)⌉₊
  have ht' : 1000 ≤ t := by
    linarith [h.size,h.level_ge (le_refl (1:ℝ))]
  have hb : exp (3*t) + exp (3*t) + 1 ≤ m := by
    apply le_trans _ (Nat.le_ceil _)
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_self,max_eq_left (by linarith : 0 ≤ 3*t+1)]
    linarith
  apply (grid_card (m:=m) ?_).trans
  · have hc : Cap (m:ℝ) (4*t+1) := (Cap.unit _).ceil (by linarith)
    have he : 2*(m:ℝ)+1 ≤ exp (5*t) := by
      ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
      rw [max_eq_left (by linarith : 0 ≤ 100 + (4*t+1))]
      linarith
    unfold gridCount
    apply (pow_le_pow_left₀ (by positivity) he _).trans
    rw [← Real.exp_nat_mul,exp_le_exp,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,
      Nat.cast_ofNat]
    have hd' : (Fintype.card ι:ℝ) ≤ level q 1 := by simpa [level] using hd.le
    apply le_trans _ hy
    nlinarith [mul_le_mul_of_nonneg_right hd' (show 0 ≤ t by linarith)]
  intro x hx x' hx' i
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨z',hz',rfl⟩ := mem_image.mp hx'
  exact (Axes.plane.gap _ _ i.2).trans
    ((add_le_add_left (norm_sub_le_of_le (hf.bin_scale h ht (hg _ hz) i.1)
      (hf.bin_scale h ht (hg _ hz') i.1)) 1).trans hb)
theorem heavy_fiber {α β : Type*} [DecidableEq β] (f : α → β) {X : Finset α} {b K : ℝ}
    (hb : 0 ≤ b) (hc : ((X.image f).card:ℝ) ≤ K) (h : K*b < (X.card:ℝ)) :
    ∃ u, b < ((X.filter fun x => f x = u).card:ℝ) := by
  by_contra! hn
  apply h.not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hb)
  conv_lhs => rw [card_eq_sum_card_fiberwise (f:=f) (t:=X.image f)
    (fun _ hx => mem_image_of_mem _ hx), Nat.cast_sum]
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun u _ => hn u)
set_option maxHeartbeats 1600000 in
theorem Family.difference (hf : Family P q a S G) (h : Large P.card q C)
    (hd : Size q ι) (ht : level q 1 ≤ t) (hy : 10*level q 1*t ≤ y) (hy' : Range q y)
    (hr : R ⊆ all S) (hg : ∀ z ∈ R, G (ofPair z)) (hb : toll P < (R.card:ℝ)) :
    ∃ z ∈ R, ∃ z' ∈ R, ∀ i, exp (-402*y) < ‖(a i).slope (ofPair z')-(a i).slope (ofPair z)‖ ∧
      ‖(a i).slope (ofPair z')-(a i).slope (ofPair z)‖ ≤ exp (-t) := by
  have ht' : 1 ≤ t := by linarith [h.level_ge (le_refl (1:ℝ)),h.size]
  have hy₁ : level q 1 ≤ y := by nlinarith only [hy,ht',level_pos q 1]
  have hy₂ : 0 < y := (level_pos _ _).trans_le hy₁
  have he : exp y * (exp (-10*y)*toll P) < (R.card:ℝ) := by
    rw [← mul_assoc,← Real.exp_add]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by unfold toll; positivity)
      (exp_le_one_iff.mpr (by linarith))) hb
  obtain ⟨u,hu⟩ := heavy_fiber (X:=R) (b:=exp (-10*y)*toll P) (bins a t) (by unfold toll; positivity)
    (hf.bins_card h hd ht hy hg) he
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp (lt_trans
    (show (0:ℝ) < exp (-10*y)*toll P by have := h.pos; unfold toll; positivity) hu))
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  let U (i : ι) := ({(a i).slope (ofPair z)} : Finset ℂ)
  have hs (i) : ((U i).card:ℝ) ≤ exp y := by simpa [U] using Real.one_le_exp hy₂.le
  have hn (i) : ∀ w ∈ U i, exp (-y) ≤ ‖w‖ := by
    intro w hw
    obtain rfl := mem_singleton.mp hw
    apply le_of_mul_le_mul_right _ (exp_pos (level q 1))
    rw [← Real.exp_add]
    exact (exp_le_one_iff.mpr (by linarith)).trans ((hf.band _ (hg z hz) i).relax h).2
  obtain ⟨z',hz₁,hw⟩ := hf.avoid h hd hy' ((filter_subset (fun z => bins a t z = u) R).trans hr)
    (fun _ hz => hg _ (mem_filter.mp hz).1) hu U hs hn
  obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz₁
  exact ⟨z,hz,z',hz₁,fun i =>
    ⟨hw i _ (mem_singleton_self _),bins_near (a:=a) (z:=z') (z':=z) ht' (hz₂.trans hz'.symm) i⟩⟩
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Digits
open Erdos89.Additive
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Module.End ℝ V} {m N : ℕ} {A B : ℝ} {w s : ℕ → ℝ} {u : V}
-- DigitVolume
structure Relation (D : Module.End ℝ V) (m : ℕ) (w : ℕ → ℝ) (A : ℝ) : Prop where
  pos : 0 < m
  nonneg : 0 ≤ A
  coeff : ∀ j < m, |w j| ≤ A
  identity : ∀ x, x = ∑ j ∈ range m, w j • ((D ^ (j+1)) x)
def Allowed (m N : ℕ) (A : ℝ) (s : ℕ → ℝ) :=
  |s 0| ≤ N ∧ ∀ j : ℕ, 0 < j → |s j| ≤ ((m-j:ℕ):ℝ)*A
def next (w s : ℕ → ℝ) (m j : ℕ) :=
  if j < m then s (j+1) + (s 0 - (⌊s 0⌋:ℝ))*w j else 0
theorem floor_mem {t : ℝ} (ht : |t| ≤ N) : ⌊t⌋ ∈ interval N := by
  rw [interval,mem_Icc]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  constructor
  · exact Int.le_floor.mpr (by push_cast;exact h₁)
  have hh := Int.floor_le_floor h₂
  simpa using hh
theorem Allowed.bound (hs : Allowed m N A s) (hA : 0 ≤ A) (hN : (m:ℝ)*A ≤ N) (j : ℕ) :
    |s j| ≤ N := by
  by_cases hj : j = 0
  · exact hj.symm ▸ hs.1
  exact (hs.2 j (by omega)).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m j) hA).trans hN)
theorem Allowed.carry (hs : Allowed m N A s) (h : Relation D m w A) (j : ℕ) :
    |next w s m j| ≤ ((m-j:ℕ):ℝ)*A := by
  unfold next
  split_ifs with hj
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hr : |s 0 - (⌊s 0⌋:ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (s 0),Int.lt_floor_add_one (s 0)]
    have he : m-j = m-(j+1)+1 := by omega
    rw [he,Nat.cast_add,Nat.cast_one,add_mul]
    exact add_le_add (hs.2 _ (by omega))
      (mul_le_mul hr (h.coeff _ hj) (abs_nonneg _) zero_le_one)
  rw [abs_zero]
  exact mul_nonneg (Nat.cast_nonneg _) h.nonneg
theorem Allowed.step (hs : Allowed m N A s) (h : Relation D m w A) (hN : (m:ℝ)*A ≤ N) :
    Allowed m N A (next w s m) :=
  ⟨(hs.carry h 0).trans (by simpa using hN),fun j _ => hs.carry h j⟩
def value (D : Module.End ℝ V) (u : V) (m : ℕ) (s : ℕ → ℝ) :=
  ∑ j ∈ range m, s j • ((D ^ j) u)
theorem Allowed.zero_end (hs : Allowed m N A s) (hm : 0 < m) : s m = 0 := by
  have he := hs.2 m hm
  simpa using he
theorem Allowed.shift (hs : Allowed m N A s) (hm : 0 < m) (D : Module.End ℝ V) (u : V) :
    (∑ j ∈ range m, s (j+1) • ((D ^ (j+1)) u)) + s 0 • u = value D u m s := by
  have he := sum_range_succ' (fun j => s j • ((D ^ j) u)) m
  rw [sum_range_succ] at he
  simpa only [value,hs.zero_end hm,zero_smul,add_zero,pow_zero,Module.End.one_apply]
    using he.symm
theorem Allowed.decompose (hs : Allowed m N A s) (h : Relation D m w A) (u : V) :
    value D u m s = ⌊s 0⌋ • u + D (value D u m (next w s m)) := by
  have hh :
      D (value D u m (next w s m)) =
        (∑ j ∈ range m, s (j+1) • ((D ^ (j+1)) u)) + (s 0 - (⌊s 0⌋:ℝ)) • u := by
    unfold value
    rw [map_sum]
    conv_rhs =>
      rhs
      rw [h.identity u,smul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [map_smul, next, if_pos (mem_range.mp hj),add_smul,mul_smul,
      pow_succ',Module.End.mul_apply]
  rw [hh,← hs.shift h.pos D u,sub_smul,Int.cast_smul_eq_zsmul]
  abel
theorem pow_le {r : ℝ} (h : ∀ x, ‖D x‖ ≤ r * ‖x‖) (hr : 0 ≤ r)
    (j : ℕ) (u : V) : ‖(D^j) u‖ ≤ r^j * ‖u‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hr)
theorem Allowed.size (hs : Allowed m N A s) (hA : 0 ≤ A) (hN : (m:ℝ)*A ≤ N)
    (hd : ∀ x, ‖D x‖ ≤ ‖x‖) (hu : (N:ℝ)*‖u‖ ≤ B) :
    ‖value D u m s‖ ≤ m*B := by
  unfold value
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  have he (j : ℕ) : ‖(D^j) u‖ ≤ ‖u‖ := by
    simpa using pow_le (D:=D) (r:=1) (by simpa) zero_le_one j u
  apply le_trans (sum_le_card_nsmul _ _ B ?_)
  · rw [card_range]
  intro j _
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (hs.bound hA hN j) (he j) (norm_nonneg _) (Nat.cast_nonneg _)).trans hu
def segment (u : V) (N : ℕ) : Set V := {x | ∃ t : ℝ, |t| ≤ N ∧ t • u = x}
def lineBody (D : Module.End ℝ V) (u : V) (m N : ℕ) (A : ℝ) : Set V :=
  {x | ∃ s : ℕ → ℝ, Allowed m N A s ∧ value D u m s = x}
theorem Relation.segment_subset (h : Relation D m w A) :
    segment u N ⊆ lineBody D u m N A := by
  rintro _ ⟨t,ht,rfl⟩
  let s : ℕ → ℝ := fun j => if j = 0 then t else 0
  have hs : Allowed m N A s := by
    refine ⟨by simpa [s] using ht,fun j hj => ?_⟩
    simp only [s,if_neg (ne_of_gt hj),abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) h.nonneg
  refine ⟨s,hs,?_⟩
  unfold value
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h.pos)]
  · simp [s]
  intro j _ hj
  simp [s,hj]
theorem Relation.line_step (h : Relation D m w A) (hN : (m:ℝ)*A ≤ N)
    {x : V} (hx : x ∈ lineBody D u m N A) :
    ∃ i ∈ interval N, ∃ y ∈ lineBody D u m N A, x = i • u + D y := by
  obtain ⟨s,hs,rfl⟩ := hx
  exact ⟨_,floor_mem hs.1,_,⟨_,hs.step h hN,rfl⟩,hs.decompose h u⟩
end Erdos89.Digits
end
noncomputable section
open Finset Erdos89.Additive
open scoped Classical Pointwise
namespace Erdos89.Digits
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G] [DecidableEq G]
    {D : Module.End ℝ V} {m N k : ℕ} {A B : ℝ} {w : ℕ → ℝ} {u : V}
    {U F : Finset G} {K T : Set V} {φ : G →+ V}
theorem segment_eq (u : V) (N : ℕ) :
    segment u N = (LinearMap.toSpanSingleton ℝ V u) '' Set.Icc (-(N:ℝ)) N := by
  ext x
  simp [segment, Set.mem_image,abs_le]
theorem segment_convex : Convex ℝ (segment u N) := by
  rw [segment_eq]
  exact (convex_Icc _ _).linear_image _
theorem segment_compact : IsCompact (segment u N) := by
  rw [segment_eq]
  exact isCompact_Icc.image (show Continuous (fun t : ℝ => t • u) by fun_prop)
theorem segment_neg {x : V} (hx : x ∈ segment u N) : -x ∈ segment u N := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact ⟨-t,by simpa using ht,neg_smul _ _⟩
theorem segment_zero : (0:V) ∈ segment u N := ⟨0,by simp,zero_smul ..⟩
structure Body (D : Module.End ℝ V) (φ : G →+ V) (U F : Finset G)
    (K T : Set V) (b : ℝ) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  zero : 0 ∈ K
  neg : ∀ x ∈ K, -x ∈ K
  sub : K ⊆ T
  bounded : ∀ x ∈ T, ‖x‖ ≤ b
  cover : ∀ z ∈ U, ∃ f ∈ F, φ z - φ f ∈ K
  step : ∀ x ∈ T, ∃ z ∈ U, ∃ y ∈ T, x = φ z + D y
omit [DecidableEq G] in
theorem base (D : Module.End ℝ V) (φ : G →+ V) :
    Body D φ {0} {0} {0} {0} 0 := by
  exact ⟨isCompact_singleton,convex_singleton _,rfl,by simp,Set.Subset.rfl,by simp,by simp,by simp⟩
theorem Body.short (h : Body D φ U F K T B) (v : G) (n : ℕ) :
    Body D φ (extend U v n) (extend F v n) K T B := by
  refine ⟨h.compact,h.convex,h.zero,h.neg,h.sub,h.bounded,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_extend.mp hz
    obtain ⟨f,hf,he⟩ := h.cover _ ht
    exact ⟨_,mem_extend.mpr ⟨i,hi,f,hf,rfl⟩,by simpa only [map_add,add_sub_add_left_eq_sub] using he⟩
  intro x hx
  obtain ⟨z,hz,y,hy,he⟩ := h.step _ hx
  exact ⟨z,subset_extend _ _ _ hz,y,hy,he⟩
set_option maxHeartbeats 1600000 in
theorem Body.long (h : Body D φ U F K T B) (v : G) (n : ℕ) (hw : Relation D m w A)
    (hn : (m:ℝ)*A ≤ n) (hd : ∀ x, ‖D x‖ ≤ ‖x‖) {b : ℝ} (hb : (n:ℝ)*‖φ v‖ ≤ b) :
    Body D φ (extend U v n) F (segment (φ v) n + K) (lineBody D (φ v) m n A + T)
      (m*b+B) := by
  refine ⟨segment_compact.add h.compact,segment_convex.add h.convex,
    by simpa using Set.add_mem_add (segment_zero (u:=φ v) (N:=n)) h.zero,?_,
    Set.add_subset_add hw.segment_subset h.sub,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,c,hc,rfl⟩ := Set.mem_add.mp hx
    simpa only [neg_add] using Set.add_mem_add (segment_neg ha) (h.neg _ hc)
  · intro x hx
    obtain ⟨a,⟨s,hs,rfl⟩,c,hc,rfl⟩ := Set.mem_add.mp hx
    exact norm_add_le_of_le (hs.size hw.nonneg hn hd hb) (h.bounded _ hc)
  · intro z hz
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_extend.mp hz
    obtain ⟨f,hf,he⟩ := h.cover _ ht
    refine ⟨f,hf,?_⟩
    rw [map_add,map_zsmul,add_sub_assoc]
    exact Set.add_mem_add ⟨(i:ℝ),interval_abs hi,Int.cast_smul_eq_zsmul ..⟩ he
  intro x hx
  obtain ⟨a,ha,c,hc,rfl⟩ := Set.mem_add.mp hx
  obtain ⟨i,hi,l,hl,h₁⟩ := hw.line_step hn ha
  obtain ⟨z,hz,y,hy,h₂⟩ := h.step c hc
  refine ⟨_,mem_extend.mpr ⟨i,hi,z,hz,rfl⟩,_,Set.add_mem_add hl hy,?_⟩
  rw [h₁,h₂,map_add,map_add,map_zsmul]
  abel
omit [DecidableEq G] in
theorem Body.mono (h : Body D φ U F K T B) {b : ℝ} (hb : B ≤ b) :
    Body D φ U F K T b :=
  {h with bounded := fun _ hx => (h.bounded _ hx).trans hb}
set_option maxHeartbeats 1600000 in
theorem Relation.body (h : Relation D m w A) (hd : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hN : (m:ℝ)*A ≤ N) (hg : Detects G) (hu : Boxed k U) (φ : G →+ V)
    (hb : ∀ z ∈ U, ‖φ z‖ ≤ B) :
    ∃ F K T, F.card ≤ (2*N+1)^k ∧ Body D φ U F K T (k*(m:ℝ)*B) := by
  induction hu with
  | base hz hs =>
    rw [hg.singleton hz hs]
    exact ⟨{0},{0},{0},by simp,by simpa using base D φ⟩
  | @step k U v n hu _ ih =>
    obtain ⟨F,K,T,hf,ht⟩ := ih (fun z hz => hb z (subset_extend _ _ _ hz))
    have h₁ : (n:ℝ)*‖φ v‖ ≤ B := by
      have hn : (n:ℤ) ∈ interval n := by simp [interval]
      have hv := hb _ (mem_extend.mpr ⟨n,hn,0,hu.zero_mem,rfl⟩)
      simpa only [add_zero,map_zsmul,norm_zsmul ℝ,Int.cast_natCast,Real.norm_natCast] using hv
    have h₂ : 0 ≤ B := (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans h₁
    by_cases hn : N ≤ n
    · refine ⟨F,segment (φ v) n + K,lineBody D (φ v) m n A + T,hf.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)),?_⟩
      have ht' := ht.long v n h (hN.trans (Nat.cast_le.mpr hn)) hd h₁
      convert ht' using 1
      push_cast
      ring
    refine ⟨extend F v n,K,T,?_,(ht.short v n).mono ?_⟩
    · have he : (extend F v n).card ≤ (2*n+1)*F.card :=
        card_image_le.trans_eq (by rw [card_product,interval_card])
      rw [pow_succ']
      exact he.trans (Nat.mul_le_mul (by omega) hf)
    push_cast
    gcongr
    linarith
end Erdos89.Digits
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Digits
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    {D : Module.End ℝ V} {A B : ℝ} {m : ℕ}
def factor (m : ℕ) (w : ℕ → ℂ) (a : ℂ) (j : ℕ) :=
  (if j ≤ m then w j else 0) - (if j = 0 then 0 else w (j-1) * a)
theorem factor_bound {w : ℕ → ℂ} {a : ℂ} (hw : ∀ j, ‖w j‖ ≤ B) (ha : ‖a‖ ≤ A)
    (j : ℕ) : ‖factor m w a j‖ ≤ B*(1+A) := by
  have h₁ : 0 ≤ B := (norm_nonneg _).trans (hw j)
  have h₂ : 0 ≤ A := (norm_nonneg _).trans ha
  rw [mul_add,mul_one]
  apply norm_sub_le_of_le
  · split_ifs
    · exact hw _
    simpa using h₁
  split_ifs
  · simpa using mul_nonneg h₁ h₂
  rw [norm_mul]
  exact mul_le_mul (hw _) ha (norm_nonneg _) h₁
theorem factor_eval (m : ℕ) (w : ℕ → ℂ) (a z : ℂ) :
    ∑ j ∈ range (m+1+1), factor m w a j * z^j =
      (∑ j ∈ range (m+1), w j * z^j) * (1-a*z) := by
  simp only [factor,sub_mul,sum_sub_distrib,mul_sub,mul_one]
  congr 1
  · rw [sum_range_succ,if_neg (by omega : ¬m+1 ≤ m),zero_mul,add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [sum_range_succ',if_pos rfl,zero_mul,add_zero,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,pow_succ]
  ring
theorem polynomial (F : Finset ℂ)
    (hf : ∀ z ∈ F, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A) :
    ∃ w : ℕ → ℂ, w 0 = 1 ∧ (∀ j, ‖w j‖ ≤ (1+A)^F.card) ∧
      ∀ z ∈ F, (∑ j ∈ range (F.card+1), w j * z^j) = 0 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,rfl,by simp,by simp⟩
  | @insert z F hz ih =>
    obtain ⟨w,h₀,hw,he⟩ := ih fun z hz => hf z (mem_insert_of_mem hz)
    obtain ⟨hne,hz'⟩ := hf _ (mem_insert_self _ _)
    rw [card_insert_of_notMem hz]
    refine ⟨factor F.card w z⁻¹,by simp [factor,h₀],?_,?_⟩
    · intro j
      rw [pow_succ]
      exact factor_bound hw hz' _
    intro u hu
    rw [factor_eval]
    rcases mem_insert.mp hu with rfl | hu
    · rw [inv_mul_cancel₀ hne,sub_self,mul_zero]
    rw [he u hu,zero_mul]
theorem real_root {w : ℕ → ℂ} {z : ℂ}
    (h : ∑ j ∈ range (m+1), w j * z^j = 0)
    (h' : ∑ j ∈ range (m+1), w j * (conj z)^j = 0) :
    ∑ j ∈ range (m+1), ((w j).re:ℂ) * z^j = 0 := by
  have hh := congrArg (starRingEnd ℂ) h'
  simp only [map_sum,map_mul,map_pow,Complex.conj_conj,map_zero] at hh
  have he := congrArg₂ (· + ·) h hh
  rw [← sum_add_distrib,zero_add] at he
  apply (mul_right_injective₀ (show (2:ℂ) ≠ 0 by norm_num))
  dsimp only
  rw [mul_zero,← he,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc]
theorem weights (F : Finset ℂ)
    (hf : ∀ z ∈ F, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A)
    (hc : ∀ z ∈ F, conj z ∈ F) :
    ∃ w : ℕ → ℝ, (∀ j, |w j| ≤ (1+A)^F.card) ∧
      ∀ z ∈ F, (∑ j ∈ range F.card, (w j:ℂ) * z^(j+1)) = 1 := by
  obtain ⟨v,hv,hb,he⟩ := polynomial F hf
  refine ⟨fun j => -(v (j+1)).re,fun j => ?_,fun z hz => ?_⟩
  · rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (hb _)
  have hr := real_root (he z hz) (he _ (hc z hz))
  rw [sum_range_succ',hv] at hr
  simp only [Complex.one_re,Complex.ofReal_one,pow_zero,mul_one] at hr
  simp only [Complex.ofReal_neg,neg_mul,sum_neg_distrib]
  exact (neg_eq_iff_add_eq_zero.mpr hr)
structure Spectrum (D : Module.End ℝ V) (f : ι → V →ₗ[ℝ] ℂ) (e : ι → ℂ) : Prop where
  separates : ∀ x y, (∀ i, f i x = f i y) → x = y
  intertwine : ∀ i x, f i (D x) = e i * f i x
variable {f : ι → V →ₗ[ℝ] ℂ} {e : ι → ℂ}
theorem Spectrum.power (h : Spectrum D f e) (i : ι) (j : ℕ) (x : V) :
    f i ((D^j) x) = e i ^ j * f i x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,h.intertwine,ih,pow_succ',mul_assoc]
set_option maxHeartbeats 1600000 in
theorem Spectrum.relation (h : Spectrum D f e) [Fintype ι] [Nonempty ι]
    (ha : 0 ≤ A) (he : ∀ i, (e i) ≠ 0 ∧ ‖(e i)⁻¹‖ ≤ A) :
    ∃ m ≤ 2*Fintype.card ι, ∃ w, Relation D m w ((1+A)^m) := by
  let S := univ.image e
  let F := S ∪ S.image (starRingEnd ℂ)
  have hn : S.Nonempty := univ_nonempty.image e
  have hm : F.card ≤ 2*Fintype.card ι := by
    have h₁ : S.card ≤ Fintype.card ι := card_image_le.trans_eq card_univ
    have h₂ : (S.image (starRingEnd ℂ)).card ≤ S.card := card_image_le
    exact (card_union_le _ _).trans (by omega)
  have hs : ∀ z ∈ S, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact he i
  have ht : ∀ z ∈ F, z ≠ 0 ∧ ‖z⁻¹‖ ≤ A := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact hs z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    simpa [norm_inv] using hs v hv
  have hc : ∀ z ∈ F, conj z ∈ F := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact mem_union_right _ (mem_image_of_mem _ hz)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [Complex.conj_conj]
    exact mem_union_left _ hv
  obtain ⟨w,hw,hr⟩ := weights F ht hc
  refine ⟨F.card,hm,w,card_pos.mpr (hn.mono subset_union_left),by positivity,
    fun j _ => hw j,fun x => ?_⟩
  apply h.separates
  intro i
  have hi := hr (e i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  rw [map_sum]
  simp only [map_smul,Complex.real_smul,h.power,← mul_assoc,← sum_mul,hi,one_mul]
end Erdos89.Digits
end
noncomputable section
open Finset Erdos89.Additive
open scoped Classical Pointwise
namespace Erdos89.Digits
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G]
    {D : Module.End ℝ V} {m N k : ℕ} {A B r L : ℝ} {w : ℕ → ℝ}
    {X U F H : Finset G} {K T : Set V} {φ : G →+ V}
def Wide (X : Finset G) (φ : G →+ V) (L r : ℝ) :=
  ∀ f : V →L[ℝ] ℝ, ‖f‖ = 1 → ∀ C : Finset ℝ, (C.card:ℝ) ≤ L →
    ∃ x ∈ X, ∀ c ∈ C, r < |f (φ x) - c|
theorem separate {x : V} (hk : IsCompact K) (hc : Convex ℝ K)
    (hz : 0 ∈ K) (hn : ∀ y ∈ K, -y ∈ K) (hx : x ∉ K) :
    ∃ f : V →L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ y ∈ K, |f y| ≤ ‖x‖ := by
  obtain ⟨g,a,hg,ha⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hx
  have he : g ≠ 0 := by
    intro he
    have := (hg 0 hz).trans ha
    simp [he] at this
  have hp := norm_pos_iff.mpr he
  let f : V →L[ℝ] ℝ := ‖g‖⁻¹ • g
  have hf : ‖f‖ = 1 := by
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have ht (y) (hy : y ∈ K) : f y ≤ ‖x‖ := by
    have hl : f y ≤ f x :=
      mul_le_mul_of_nonneg_left ((hg _ hy).trans ha).le (inv_nonneg.mpr hp.le)
    apply hl.trans
    simpa only [hf,one_mul] using (le_abs_self (f x)).trans (f.le_opNorm x)
  refine ⟨f,hf,fun y hy => abs_le.mpr ⟨?_,ht _ hy⟩⟩
  simpa using neg_le_neg (ht _ (hn _ hy))
variable [DecidableEq G]
set_option maxHeartbeats 1600000 in
theorem Body.ball (h : Body D φ U F K T B) (hw : Wide X φ L (2*r))
    (hx : X ⊆ H + (U-U)) (hc : (H.card:ℝ) * F.card ^ 2 ≤ L) :
    Metric.closedBall 0 r ⊆ T := by
  intro x hxr
  have hx' : ‖x‖ ≤ r := by simpa using hxr
  apply h.sub
  by_contra he
  obtain ⟨f,hf,hk⟩ := separate h.compact h.convex h.zero h.neg he
  let C := (H + (F-F)).image (fun b => f (φ b))
  have hC : (C.card:ℝ) ≤ L := by
    have ht : C.card ≤ H.card * (F.card * F.card) := card_image_le.trans
      (card_add_le.trans (Nat.mul_le_mul_left _ card_sub_le))
    exact (Nat.cast_le.mpr ht).trans (by push_cast;simpa only [sq] using hc)
  obtain ⟨z,hz,hh⟩ := hw f hf C hC
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (hx hz)
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hb
  obtain ⟨i,hi,he₁⟩ := h.cover u hu
  obtain ⟨j,hj,he₂⟩ := h.cover v hv
  have ht := hh _ (mem_image_of_mem (fun b => f (φ b)) (add_mem_add ha (sub_mem_sub hi hj)))
  have h₁ := (hk _ he₁).trans hx'
  have h₂ := (hk _ he₂).trans hx'
  simp only [map_add,map_sub,add_sub_add_left_eq_sub] at ht h₁ h₂
  rw [show f (φ u) - f (φ v) - (f (φ i) - f (φ j)) =
    (f (φ u)-f (φ i)) - (f (φ v)-f (φ j)) by ring] at ht
  exact ht.not_ge ((abs_sub _ _).trans (by linarith))
theorem Relation.from_small (h : Relation D m w A) (hd : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hN : (m:ℝ)*A ≤ N) (hg : Detects G)
    (hs : Small X k) (hw : Wide X φ L (2*r))
    (hc : Real.exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z ∈ 4 • X - 4 • X, ‖φ z‖ ≤ B) (hB : 0 ≤ B) :
    ∃ T : Set V, Metric.closedBall 0 r ⊆ T ∧
      (∀ x ∈ T, ‖x‖ ≤ (rankBound k:ℝ)*m*B) ∧
      ∀ x ∈ T, ∃ z ∈ 4 • X - 4 • X, ∃ y ∈ T, x = φ z + D y := by
  obtain ⟨j,hj,U,hu,hU,_,H,_,hh,hx⟩ := hs.cover hg
  obtain ⟨F,K,T,hf,ht⟩ := h.body hd hN hg hU φ (fun z hz => hb z (hu hz))
  have hf' : (F.card:ℝ) ≤ (2*(N:ℝ)+1)^(rankBound k) := by
    exact_mod_cast hf.trans (Nat.pow_le_pow_right (by omega) hj)
  refine ⟨T,ht.ball hw hx (le_trans ?_ hc),fun x hxt => (ht.bounded _ hxt).trans ?_,?_⟩
  · gcongr
  · gcongr
  intro x hxt
  obtain ⟨z,hz,y,hy,he⟩ := ht.step _ hxt
  exact ⟨z,hu hz,y,hy,he⟩
end Erdos89.Digits
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical Pointwise
namespace Erdos89.Digits
variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G] [DecidableEq G]
    {D M M' : Module.End ℝ V} {k : ℕ} {r a b B δ : ℝ}
    {X Y : Finset G} {T : Set V} {φ : G →+ V}
def Matched (X : Finset G) (φ : G →+ V) (M : Module.End ℝ V) (a δ : ℝ) :=
  ∃ Y ⊆ X, (X.card:ℝ) ≤ exp a * Y.card ∧
    ∀ u ∈ Y, ∀ v ∈ Y, ∃ d ∈ X-X, ‖M (φ (u-v)) - φ d‖ ≤ δ
set_option maxHeartbeats 1600000 in
theorem Matched.cover (h : Matched X φ M a δ) (hs : Small X k) :
    ∃ F : Finset G, (F.card:ℝ) ≤ exp (3*k+a) ∧
      ∀ x ∈ X-X, ∃ f ∈ F, ∃ d ∈ X-X, ‖M (φ x) - (M (φ f) + φ d)‖ ≤ δ := by
  obtain ⟨Y,hy,hc,ht⟩ := h
  have hn : Y.Nonempty := by
    have h₀ : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs.nonempty)
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,mul_zero] at hc
    exact h₀.not_ge hc
  have he : ((X-X+Y).card:ℝ) ≤ exp (3*k+a) * Y.card := by
    have hi : X-X+Y ⊆ 2 • X - 1 • X := by
      intro x hx
      obtain ⟨y,hy',z,hz,rfl⟩ := mem_add.mp hx
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hy'
      rw [sub_add_eq_add_sub,two_nsmul,one_nsmul]
      exact sub_mem_sub (add_mem_add hu (hy hz)) hv
    apply (Nat.cast_le.mpr (card_le_card hi)).trans
    apply (hs.growth 2 1).trans
    rw [exp_add,mul_assoc]
    have hh : (↑(2:ℕ) + ↑(1:ℕ) : ℝ) = 3 := by norm_num
    rw [hh]
    exact mul_le_mul_of_nonneg_left hc (exp_pos _).le
  obtain ⟨F,_,hf,hu⟩ := ruzsa_covering_add hn he
  refine ⟨F,hf,fun x hx => ?_⟩
  obtain ⟨f,hf',y,hy',rfl⟩ := mem_add.mp (hu hx)
  obtain ⟨u,h₁,v,h₂,rfl⟩ := mem_sub.mp hy'
  obtain ⟨d,hd,hh⟩ := ht u h₁ v h₂
  exact ⟨f,hf',d,hd,by rw [map_add,map_add,add_sub_add_left_eq_sub];exact hh⟩
theorem sum_cover (hs : Small X k) :
    ∃ F : Finset G, (F.card:ℝ) ≤ exp (13*k) ∧ 6 • X - 6 • X ⊆ F + (X-X) := by
  have he : ((6 • X - 6 • X + X).card:ℝ) ≤ exp (13*k) * X.card := by
    have hh : 6 • X - 6 • X + X = 7 • X - 6 • X := by
      rw [sub_add_eq_add_sub,show (7:ℕ) = 6 + 1 by rfl,succ_nsmul X 6]
    rw [hh]
    convert hs.growth 7 6 using 2
    norm_num
  obtain ⟨F,_,hf,hc⟩ := ruzsa_covering_add hs.nonempty he
  exact ⟨F,hf,hc⟩
theorem sum_mem {z d e : G} (hz : z ∈ 4 • X - 4 • X) (hd : d ∈ X-X) (he : e ∈ X-X) :
    z + (d-e) ∈ 6 • X - 6 • X := by
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp he
  rw [show (6:ℕ) = 4+2 by rfl,add_nsmul,two_nsmul,
    show p-q+(u-v-(s-t)) = p+(u+t) - (q+(v+s)) by abel]
  exact sub_mem_sub (add_mem_add hp (add_mem_add hu ht)) (add_mem_add hq (add_mem_add hv hs))
def Transition (X : Finset G) (φ : G →+ V) (D : Module.End ℝ V) (b δ : ℝ) :=
  ∃ F : Finset V, (F.card:ℝ) ≤ exp b ∧
    ∀ z ∈ 4 • X - 4 • X, ∀ x ∈ X-X, ∃ f ∈ F, ∃ y ∈ X-X,
      ‖φ z + D (φ x) - (f + φ y)‖ ≤ δ
set_option maxHeartbeats 1600000 in
theorem transition (hs : Small X k) (h₁ : Matched X φ M a δ) (h₂ : Matched X φ M' a δ) :
    Transition X φ (M-M') (19*k+2*a) (2*δ) := by
  obtain ⟨F,hf,hu⟩ := h₁.cover hs
  obtain ⟨H,hh,hv⟩ := h₂.cover hs
  obtain ⟨I,hi,hw⟩ := sum_cover hs
  let p := fun s : (G × G) × G => M (φ s.1.1) - M' (φ s.1.2) + φ s.2
  refine ⟨((F ×ˢ H) ×ˢ I).image p,?_,?_⟩
  · apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    have h := mul_le_mul (mul_le_mul hf hh (Nat.cast_nonneg _) (exp_pos _).le)
      hi (Nat.cast_nonneg _) (by positivity)
    rw [← exp_add,← exp_add] at h
    exact h.trans_eq (congrArg exp (by ring))
  intro z hz x hx
  obtain ⟨f,hf',d,hd,h₁'⟩ := hu _ hx
  obtain ⟨g,hg',e,he,h₂'⟩ := hv _ hx
  obtain ⟨i,hi',y,hy,hj⟩ := mem_add.mp (hw (sum_mem hz hd he))
  refine ⟨_,mem_image_of_mem p (a:=((f,g),i)) (mem_product.mpr ⟨mem_product.mpr ⟨hf',hg'⟩,hi'⟩),y,hy,?_⟩
  have hj' := congrArg φ hj
  simp only [map_add,map_sub] at hj'
  change ‖φ z + (M (φ x) - M' (φ x)) -
    (M (φ f) - M' (φ g) + φ i + φ y)‖ ≤ _
  rw [show φ z + (M (φ x) - M' (φ x)) - (M (φ f) - M' (φ g) + φ i + φ y) =
      (M (φ x) - (M (φ f) + φ d)) - (M' (φ x) - (M' (φ g) + φ e)) by
    rw [add_assoc (M (φ f) - M' (φ g)),hj']
    abel,two_mul]
  exact norm_sub_le_of_le h₁' h₂'
set_option maxHeartbeats 1600000 in
theorem Transition.iterate (h : Transition X φ D b δ)
    (hn : X.Nonempty) (hd : ∀ x, ‖D x‖ ≤ r*‖x‖) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hδ : 0 ≤ δ) (hb : ∀ x ∈ T, ‖x‖ ≤ B)
    (ht : ∀ x ∈ T, ∃ z ∈ 4 • X - 4 • X, ∃ y ∈ T, x = φ z + D y) (n : ℕ) :
    ∃ E : Finset V, (E.card:ℝ) ≤ exp (n*b) ∧
      ∀ x ∈ T, ∃ f ∈ E, ∃ u ∈ X-X, ‖x - (f + φ u)‖ ≤ 2*δ + r^n*B := by
  obtain ⟨F,hf,hu⟩ := h
  induction n with
  | zero =>
    obtain ⟨z,hz⟩ := hn
    refine ⟨{0},by simp,fun x hx => ⟨0,mem_singleton_self _,_,sub_mem_sub hz hz,?_⟩⟩
    simp only [sub_self,map_zero,add_zero,sub_zero,pow_zero,one_mul]
    linarith [hb x hx]
  | succ n ih =>
    obtain ⟨E,he,hh⟩ := ih
    let p := fun s : V × V => s.1 + D s.2
    refine ⟨(F ×ˢ E).image p,?_,?_⟩
    · apply (Nat.cast_le.mpr card_image_le).trans
      rw [card_product,Nat.cast_mul]
      apply (mul_le_mul hf he (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
      rw [← exp_add,Nat.cast_succ]
      congr 1
      ring
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := ht _ hx
    obtain ⟨e,he',u,h₁,h₂⟩ := hh _ hy
    obtain ⟨f,hf',v,h₃,h₄⟩ := hu _ hz _ h₁
    refine ⟨_,mem_image_of_mem p (a:=(f,e)) (mem_product.mpr ⟨hf',he'⟩),v,h₃,?_⟩
    change ‖φ z + D y - (f + D e + φ v)‖ ≤ _
    rw [show φ z + D y - (f + D e + φ v) =
      φ z + D (φ u) - (f + φ v) + D (y - (e + φ u)) by rw [map_sub,map_add];abel]
    apply (norm_add_le_of_le h₄ ((hd _).trans (mul_le_mul_of_nonneg_left h₂ hr))).trans
    rw [pow_succ']
    nlinarith only [mul_le_mul_of_nonneg_right hr' hδ]
end Erdos89.Digits
end
noncomputable section
open Finset Erdos89.Additive Real MeasureTheory Metric
open scoped Classical Pointwise
namespace Erdos89.Digits
variable {G ι κ : Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι]
    {X : Finset G} {φ : G →+ (ι → ℝ)}
    {D M M' : Module.End ℝ (ι → ℝ)} {k n m N : ℕ} {w : ℕ → ℝ}
    {r a t b B A R L δ : ℝ}
set_option maxHeartbeats 1600000 in
theorem volume_bound (C : Finset (ι → ℝ)) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hc : ∀ x ∈ closedBall (0:ι → ℝ) R, ∃ y ∈ C, ‖x-y‖ ≤ δ) :
    R^(Fintype.card ι) ≤ C.card * δ^(Fintype.card ι) := by
  have hs : closedBall (0:ι → ℝ) R ⊆ ⋃ y ∈ C, closedBall y δ := by
    intro x hx
    obtain ⟨y,hy,hh⟩ := hc _ hx
    exact Set.mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (by rw [dist_eq_norm];exact hh)⟩
  have hh := (measure_mono (μ:=volume) hs).trans
    (measure_biUnion_finset_le C fun y => closedBall y δ)
  simp only [Real.volume_pi_closedBall _ hR,Real.volume_pi_closedBall _ hδ,sum_const,
    nsmul_eq_mul] at hh
  have he : (2*R)^(Fintype.card ι) ≤ (C.card:ℝ)*(2*δ)^(Fintype.card ι) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (C.card:ℝ)*(2*δ)^(Fintype.card ι)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact hh
  rw [mul_pow,mul_pow,mul_left_comm] at he
  exact le_of_mul_le_mul_left he (by positivity)
set_option maxHeartbeats 1600000 in
theorem Relation.volume (h : Relation (M-M') m w A)
    (hd : ∀ x, ‖(M-M') x‖ ≤ r*‖x‖) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hN : (m:ℝ)*A ≤ N) (hg : Detects G) (hs : Small X k)
    (h₁ : Matched X φ M a δ) (h₂ : Matched X φ M' a δ)
    (hw : Wide X φ L (2*R)) (hR : 0 ≤ R)
    (hc : exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z ∈ 4 • X - 4 • X, ‖φ z‖ ≤ B) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hn : r^n * ((rankBound k:ℝ)*m*B) ≤ δ) :
    R^(Fintype.card ι) ≤ exp (n*(19*k+2*a)+k) * X.card * (5*δ)^(Fintype.card ι) := by
  obtain ⟨T,ht,hb',he⟩ := h.from_small (fun x =>
    (hd x).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))) hN hg hs hw hc hb hB
  obtain ⟨E,hE,hh⟩ := (transition hs h₁ h₂).iterate hs.nonempty hd hr hr'
    (by positivity) hb' he n
  let p := fun u : (ι → ℝ) × G => u.1 + φ u.2
  let C := (E ×ˢ (X-X)).image p
  have hc' : (C.card:ℝ) ≤ exp (n*(19*k+2*a)+k)*X.card := by
    apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,Nat.cast_mul,exp_add,mul_assoc]
    exact mul_le_mul hE hs.diff (Nat.cast_nonneg _) (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right hc' (by positivity))
  apply volume_bound C hR (by positivity)
  intro x hx
  obtain ⟨f,hf,u,hu,hx'⟩ := hh _ (ht hx)
  exact ⟨_,mem_image_of_mem p (a:=(f,u)) (mem_product.mpr ⟨hf,hu⟩),hx'.trans (by linarith)⟩
set_option maxHeartbeats 1600000 in
theorem Spectrum.density [Fintype κ] [Nonempty κ] {f : κ → (ι → ℝ) →ₗ[ℝ] ℂ}
    {e : κ → ℂ} (h : Spectrum (M-M') f e) (ha : 0 ≤ A)
    (he : ∀ i, e i ≠ 0 ∧ ‖(e i)⁻¹‖ ≤ A)
    (hd : ∀ x, ‖(M-M') x‖ ≤ r*‖x‖) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hN : (2*(Fintype.card κ:ℝ))*(1+A)^(2*Fintype.card κ) ≤ N)
    (hg : Detects G) (hs : Small X k)
    (h₁ : Matched X φ M a δ) (h₂ : Matched X φ M' a δ)
    (hw : Wide X φ L (2*R)) (hR : 0 ≤ R)
    (hc : exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z ∈ 4 • X - 4 • X, ‖φ z‖ ≤ B) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hn : r^n * ((rankBound k:ℝ)*(2*Fintype.card κ)*B) ≤ δ)
    (ht : exp t*(5*δ) ≤ R) (hpos : 0 < δ) :
    Fintype.card ι * t ≤ log X.card + (n*(19*k+2*a)+k) := by
  obtain ⟨m,hm,w,hw'⟩ := h.relation ha he
  have hm' : (m:ℝ) ≤ 2*Fintype.card κ := by exact_mod_cast hm
  have h₃ : (m:ℝ)*(1+A)^m ≤ N := by
    apply le_trans _ hN
    exact mul_le_mul hm' (pow_le_pow_right₀ (by linarith : 1 ≤ 1+A) hm)
      (by positivity) (by positivity)
  have h₄ : r^n * ((rankBound k:ℝ)*m*B) ≤ δ := by
    apply le_trans _ hn
    gcongr
  have hh := hw'.volume hd hr hr' h₃ hg hs h₁ h₂ hw hR hc hb hB hδ h₄
  have hl := (pow_le_pow_left₀ (by positivity) ht (Fintype.card ι)).trans hh
  rw [mul_pow] at hl
  have hx : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs.nonempty)
  rw [add_comm,← exp_le_exp,exp_add,exp_nat_mul,exp_log hx]
  exact le_of_mul_le_mul_right hl (by positivity)
end Erdos89.Digits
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
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {m : ℕ}
variable {E : Finset ℂ} {A : Finset Motion} {j : ℕ}
variable {α : Type*} [DecidableEq α] {F : ℂ → α} {R : Finset Comparison}
-- TerminalGrid
def terminalGap (q : ℝ) := exp (1000*level q 160)
theorem terminal_close (h : Large N q C) {x x' y y' z₁ z₂ : ℂ}
    (hd : 1 ≤ D) (hl : terminalGap q * D ≤ ‖x‖)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ 2*exp (level q 160)) (hy : ‖y-y'‖ ≤ 2*exp (level q 160))
    (h₃ : Band q z₂) :
    32*(precision (level q 160):ℝ) * ‖z₁/z₂ - 1‖ ≤ 1 :=
  close_ratios (mul_pos (exp_pos _) (by linarith)) hl (by positivity)
    h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
    (h.compare_scale (h.level_range (by norm_num) (by norm_num)) (h.level_mono (by norm_num)) hd)
omit [DecidableEq α] in
theorem terminal_delta {r s : Segment}
    (h : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 160))
    (hr : r ∈ S.offDiag) (hs : s ∈ S.offDiag)
    (he : (F r.1,F r.2) = (F s.1,F s.2)) :
    ‖delta z r - delta z s‖ ≤ 2*exp (level q 160) := by
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hr
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp hs
  rw [delta,delta,sub_sub_sub_comm,two_mul]
  exact norm_sub_le_of_le (h _ hx _ hu (Prod.mk.inj he).1)
    (h _ hy _ hv (Prod.mk.inj he).2)
omit [Fintype ι] in
set_option maxHeartbeats 1600000 in
theorem Family.terminal_count (ha : Family P q a S G) (h : Large P.card q C)
    (hc : Cap (S.image F).card (level q 159))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 160))
    (hd : 1 ≤ D) (hr : R ⊆ all S) (hg : ∀ t ∈ R, G (ofPair t))
    (hl : ∀ t ∈ R, terminalGap q * D ≤ ‖delta z t.1‖)
    (hm : ∀ t ∈ R, ‖delta z t.2 - (a i).slope (ofPair t) * delta z t.1‖ ≤ D) :
    (R.card:ℝ) ≤ toll P := by
  let y := level q 160
  let B := R.image (code F)
  have hb : (B.card:ℝ) ≤ exp (4*y) := by
    apply (Nat.cast_le.mpr (code_count hr F)).trans
    rw [Nat.cast_pow]
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    unfold y;linarith [h.level_mono (show (159:ℝ) ≤ 160 by norm_num)]
  have hx (p) (hp : p ∈ B) :
      ((R.filter fun t => code F t = p).card:ℝ) ≤ exp (-100*y)*P.card^3 := by
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hp
    let c := (a i).slope (ofPair r)
    have he := ha.band _ (hg _ hr') i
    have hs := ha.slopes i y (h.level_range (by norm_num) (by norm_num)) c he.ne
    apply (count_motions ((filter_subset _ _).trans hr)).trans
    apply hs
    intro g hg'
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hg'
    obtain ⟨ht',h₁⟩ := mem_filter.mp ht'
    have hx := mem_comparisons.mp (hr ht')
    have hy := mem_comparisons.mp (hr hr')
    refine ⟨ha.mid _ (hg _ ht'),terminal_close h hd (hl _ ht') (hm _ ht') (hm _ hr')
      (terminal_delta ht hx.1 hy.1 (Prod.mk.inj h₁).1)
      (terminal_delta ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
  apply (fibers (f:=code F) (fun _ hz => mem_image_of_mem _ hz) hx).trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  linarith [show 0 < y from level_pos ..]
set_option maxHeartbeats 1600000 in
theorem Family.terminal_edges (ha : Family P q a S G) (h : Regime P q C)
    (hs : Supply S G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (S.image F).card (level q 159))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖along a f x-along a f y‖ ≤ exp (level q 160))
    (hu : U ⊆ S) (hd : 1 ≤ D) (hm : ∀ g, G g → osc a U (residual a g i f) ≤ D) :
    ((longEdges U (along a f) (terminalGap q*D)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  apply hs.small h ha.sub hv h.limit_toll ((filter_subset _ _).trans
    (product_subset_product hu hu))
  intro R hr hh
  apply ha.terminal_count h.toLarge hc ht hd hr (fun _ hz => (hh _ hz).2.2)
    (fun _ hz => (mem_filter.mp (hh _ hz).1).2) (i:=i)
  intro t ht
  have hz := comparisons_mono (offDiag_mono ha.sub) _ (hr ht)
  have h₁ := mem_product.mp (mem_filter.mp (hh _ ht).1).1
  change ‖(along a f (left t).2 - along a f (right t).2) -
    (a i).slope (ofPair t) * (along a f (left t).1 - along a f (right t).1)‖ ≤ _
  rw [← along_residual (left_mem hz) (right_mem hz)]
  exact (le_osc _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)
def terminalDiameter (q : ℝ) (ι : Type*) [Fintype ι] :=
  (3:ℝ)^(Fintype.card ι)*2*terminalGap q
theorem terminal_diam_ge (q : ℝ) (ι : Type*) [Fintype ι] : 1 ≤ terminalDiameter q ι :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (by norm_num)) (one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (level_pos ..).le))
set_option maxHeartbeats 1600000 in
theorem Family.terminal_propagate (ha : Family P q a E G) (h : Regime P q C)
    (hs : Supply E G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (E.image F).card (level q 159))
    (hh : ∀ g, G g → g ∈ A)
    (hd : 0 ≤ D) (hm : multiplierCost q ^ I.card * D ≤ exp (level q 160)) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ I.card*(Fintype.card ι * (exp (-5*q)*P.card)) ∧
      ∀ f ∈ rows I, Tracks a E A F f I.card D → osc a U f ≤ terminalDiameter q ι ^ I.card := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨E,Subset.rfl,by simp,?_⟩
    intro f hf _
    rw [rows_empty hf];simp [osc]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    rw [pow_succ,mul_assoc] at hm
    have hb : 1 ≤ multiplierCost q := le_add_of_nonneg_right (exp_pos _).le
    obtain ⟨U,hu,hU,hu'⟩ := ih (mul_nonneg (by linarith) hd) hm
    let Good := fun f => f ∈ rows (insert i I) ∧ Tracks a E A F f (I.card+1) D
    let d := terminalDiameter q ι ^ I.card
    have hd' : 1 ≤ d := one_le_pow₀ (terminal_diam_ge ..)
    have hm' : D ≤ exp (level q 160) := by
      apply le_trans _ hm
      rw [← mul_assoc,← pow_succ]
      exact le_mul_of_one_le_left hd (one_le_pow₀ hb)
    have hrow (f) (hf : Good f) :
        f ∈ rows (insert i I) ∧ Nearly a U (exp (-5*q)*P.card) (2*(terminalGap q*d)) f := by
      have hp : 0 < terminalGap q := exp_pos _
      have hdp : 0 < d := by linarith
      refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
      apply le_trans _ (cropCost q P h.posq.le)
      apply ha.terminal_edges h hs hv hc _ hu hd' (i:=i)
      · intro g hg
        exact hu' _ (rows_residual hf.1)
          (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
      intro x hx y hy he
      exact (hf.2 _ (word_self ..) x hx y hy he).trans hm'
    have hgp : 0 < terminalGap q := exp_pos _
    have hd'' : 0 < d := by linarith
    obtain ⟨V,hv,hV,ht⟩ := combine Good (by positivity) (by positivity) hrow
    refine ⟨V,hv.trans hu,?_,?_⟩
    · apply (loss_trans hu hv hU hV).trans
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_univ _)) (by positivity))
    intro f hf hf'
    apply (ht _ ⟨hf,hf'⟩).trans
    rw [pow_succ']
    apply le_trans _ (le_of_eq (show (3:ℝ)^(Fintype.card ι)*(2*(terminalGap q*d)) =
      terminalDiameter q ι * terminalDiameter q ι ^ I.card by unfold d terminalDiameter;ring))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (by positivity)
theorem Size.terminal_cost (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    terminalDiameter q ι ^ I.card ≤ exp (level q 162) := by
  have h₁ : terminalDiameter q ι ≤ exp (level q 161) := by
    have h₂ := hs.pow h univ (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
    rw [card_univ] at h₂
    unfold terminalDiameter terminalGap
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size,h.level_ge (show (1:ℝ) ≤ 2 by norm_num),
      h.level_mono (show (2:ℝ) ≤ 160 by norm_num),
      h.step (show (160:ℝ)+1 ≤ 161 by norm_num)]
  exact (pow_le_pow_left₀ (zero_le_one.trans (terminal_diam_ge ..)) h₁ I.card).trans
    ((hs.power h I 161).out (h.level_mono (by norm_num)))
set_option maxHeartbeats 1600000 in
theorem terminal_tracks (h : Large N q C) (hs : Size q ι) (hf : f ∈ rows I)
    (hh : ∀ b ∈ words a A f I.card, Cap (occupied E (along a b)) (level q 158)) :
    ∃ (B : Finset (ι → ℂ)) (F : ℂ → B → Label), Cap (E.image F).card (level q 159) ∧
      Tracks a E A F f I.card (3^I.card * 2) := by
  obtain ⟨B,hB,hk,ht⟩ := select_along a _ I (fun b hb => word_support hf
    (show b ∈ words a A f I.card from hb))
  let X := fun b : B => squares (along a b.val)
  let F := fun x b => X b x
  refine ⟨B,F,?_,?_⟩
  · have hu : E.image F ⊆ Fintype.piFinset (fun b : B => E.image (X b)) := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hx
    refine ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_card hu)).trans ?_⟩
    rw [Fintype.card_piFinset,Nat.cast_prod]
    apply le_trans (b := ∏ _b : B, exp (level q 158))
    · exact prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        (fun b _ => (hh _ (hB b.property)).le)
    rw [prod_const,card_univ,Fintype.card_coe]
    apply (pow_le_pow_right₀ (one_le_exp_iff.mpr (level_pos _ _).le) hk).trans
    exact (hs.power h I 158).out (h.level_mono (by norm_num))
  intro b hb x _ y _ he
  exact ht _ _ 2 (by norm_num) (fun u hu => Axes.plane.near (congrFun he ⟨u,hu⟩)) b hb
end Erdos89.Scale
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
def readRow (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (b : ι → ℂ) (x : κ → ℝ) :=
  b ⬝ᵥ fun i => e i x
structure Encoding (a : ι → Coordinate P) (I : Finset ι)
    (z : ℂ → κ → ℝ) (M : Motion → Module.End ℝ (κ → ℝ))
    (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (G : Motion → Prop) : Prop where
  complete : ∀ l : (κ → ℝ) →ₗ[ℝ] ℝ, ∃ b ∈ rows I, ∀ x, readRow e b x = (l x:ℂ)
  lifts : ∀ i ∈ I, ∀ x y, e i (z x-z y) = (a i).val x - (a i).val y
  linear : ∀ g, G g → ∀ i ∈ I, ∀ x, e i (M g x) = (a i).slope g * e i x
omit [Fintype κ] in
theorem read_sub (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (b : ι → ℂ) (x y : κ → ℝ) :
    readRow e b (x-y) = readRow e b x-readRow e b y := by
  simp only [readRow,dotProduct,map_sub,mul_sub,sum_sub_distrib]
omit [Fintype κ] in
theorem Encoding.injective (h : Encoding a I z M e G) {x y : κ → ℝ}
    (he : ∀ i ∈ I, e i x = e i y) : x = y := by
  ext j
  obtain ⟨b,hb,ht⟩ := h.complete (LinearMap.proj j)
  apply Complex.ofReal_injective
  change ((LinearMap.proj (φ:=fun _ : κ => ℝ) (R:=ℝ) j x:ℝ):ℂ) = _
  have hv : readRow e b x = readRow e b y := by
    apply sum_congr rfl
    intro i _
    dsimp only
    by_cases hi : i ∈ I
    · rw [he i hi]
    rw [hb i hi,zero_mul,zero_mul]
  exact (ht x).symm.trans (hv.trans (ht y))
omit [Fintype κ] in
theorem Encoding.along (h : Encoding a I z M e G) (hb : b ∈ rows I) (x y : ℂ) :
    readRow e b (z x-z y) = Scale.along a b x-Scale.along a b y := by
  rw [Scale.along,Scale.along,← dotProduct_sub]
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : i ∈ I
  · rw [h.lifts _ hi];rfl
  rw [hb i hi,zero_mul,zero_mul]
omit [Fintype κ] in
theorem Encoding.move (h : Encoding a I z M e G) (hb : b ∈ rows I) (hg : G g)
    (x : κ → ℝ) : readRow e (moved a g b) x = readRow e b (M g x) := by
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : i ∈ I
  · rw [h.linear _ hg _ hi]
    exact mul_assoc ..
  simp only [moved,hb i hi,zero_mul]
theorem Encoding.spectrum (h : Encoding a I z M e G) {g' : Motion} (hg : G g) (hg' : G g') :
    Digits.Spectrum (M g-M g') (fun i : I => e i.val)
      (fun i : I => (a i.val).slope g - (a i.val).slope g') where
  separates _ _ he := h.injective fun i hi => he ⟨i,hi⟩
  intertwine i x := by
    rw [LinearMap.sub_apply,map_sub,h.linear g hg _ i.property,
      h.linear g' hg' _ i.property,sub_mul]
def dilate (z : ℂ → κ → ℝ) (T : ℝ) (x : ℂ) := exp T • z x
def stamps (z : ℂ → κ → ℝ) (T : ℝ) := (Axes.realAxes κ).cell ∘ dilate z T
def distortion (q : ℝ) := 4*exp (level q 1)
theorem distortion_pos (q : ℝ) : 0 < distortion q := by unfold distortion;positivity
structure Chart (a : ι → Coordinate P) (I : Finset ι)
    (z : ℂ → κ → ℝ) (M : Motion → Module.End ℝ (κ → ℝ))
    (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (G : Motion → Prop)
    (q T : ℝ) (S : Finset ℂ) : Prop extends Encoding a I z M e G where
  size : Size q κ
  index : I.Nonempty
  low : level q 400 ≤ T
  high : T ≤ level q 9000
  bound : ∀ x ∈ S, ∀ y ∈ S, ‖z x-z y‖ ≤ exp (T / level q 100)
  thick : ∀ l : (κ → ℝ) →L[ℝ] ℝ, ‖l‖ = 1 →
    ∃ x ∈ S, ∃ y ∈ S, exp (-level q 170) ≤ |l (z x-z y)|
  upper : ∀ g, G g → ∀ x, ‖M g x‖ ≤ distortion q * ‖x‖
  lower : ∀ g, G g → ∀ x, ‖x‖ ≤ distortion q * ‖M g x‖
  close : ∀ g, G g → ∀ h, G h →
    (∀ i ∈ I, ‖(a i).slope g-(a i).slope h‖ ≤ exp (-level q 90)) →
    ∀ x, ‖(M g-M h) x‖ ≤ exp (-level q 89)*‖x‖
theorem Chart.acts (h : Chart a I z M e G q T S) (hs : S ⊆ P) (hg : G g) :
    Axes.Acts S (dilate z T) (dilate z T) g (M g).toAddMonoidHom (distortion q) := by
  refine ⟨(distortion_pos _).le,h.upper _ hg,h.lower _ hg,?_⟩
  intro x hx y hy
  change exp T • z x.2 - exp T • z y.2 = M g (exp T • z x.1 - exp T • z y.1)
  rw [← smul_sub,← smul_sub,map_smul]
  congr 1
  apply h.injective
  intro i hi
  have hu : matchesOf (S ×ˢ S) g ⊆ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hs hs)
  rw [h.lifts _ hi,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel g _ (hu hx) _ (hu hy)]
set_option maxHeartbeats 1600000 in
theorem Chart.opposite (h : Chart a I z M e G q T S) (hs : S ⊆ P)
    {p : Comparison} (hp : p ∈ all S) (hg : G (ofPair p)) :
    Axes.Acts S (dilate z T) (dilate z T) (ofPair (Erdos89.Motion.opposite p))
      (-(M (ofPair p)).toAddMonoidHom) (distortion q) := by
  refine ⟨(distortion_pos _).le,fun x => by
      rw [AddMonoidHom.neg_apply,norm_neg];exact h.upper _ hg _,
    fun x => by rw [AddMonoidHom.neg_apply,norm_neg];exact h.lower _ hg _,?_⟩
  intro x hx y hy
  change exp T • z x.2 - exp T • z y.2 =
    -(M (ofPair p) (exp T • z x.1 - exp T • z y.1))
  rw [← smul_sub,← smul_sub,map_smul,← smul_neg]
  congr 1
  apply h.injective
  intro i hi
  have hu : matchesOf (S ×ˢ S) (ofPair (Erdos89.Motion.opposite p)) ⊆
      matchesOf (P ×ˢ P) (ofPair (Erdos89.Motion.opposite p)) :=
    filter_subset_filter _ (product_subset_product hs hs)
  rw [h.lifts _ hi,map_neg,h.linear _ hg _ hi,h.lifts _ hi,(a i).rel _ _ (hu hx) _ (hu hy),
    (a i).opp (comparisons_mono (offDiag_mono hs) _ hp),neg_mul]
end Erdos89.Scale
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
theorem Size.real_count {N : ℕ} (hs : Size q κ) (h : Large N q C) {j : ℝ} (hj : 1 ≤ j) :
    Cap (gridCount κ ⌈exp (level q j)⌉₊) (level q (j+3/2)) := by
  refine ⟨zero_le_one.trans (gridCount_one _ _),
    le_trans ?_ (hs.grid_count h hj).le⟩
  unfold gridCount
  rw [Fintype.card_prod,Fintype.card_bool]
  exact pow_le_pow_right₀ (by simp) (by omega)
theorem Large.distortion {N : ℕ} (h : Large N q C) :
    2*Scale.distortion q + 4 ≤ exp (level q (3/2)) := by
  have ht : 1000*level q 1 ≤ level q (3/2) := by
    unfold level;((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
  unfold Scale.distortion
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size,h.level_ge (show (1:ℝ) ≤ 1 by norm_num)]
theorem Chart.pos (c : Chart a I z M e G q T S) : 0 < T := (level_pos ..).trans_le c.low
theorem Chart.diam (c : Chart a I z M e G q T S) (h : Large P.card q C)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖dilate z T x - dilate z T y‖ ≤ exp (2*T) := by
  unfold dilate
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (c.bound _ hx _ hy) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,two_mul]
  exact add_le_add le_rfl (div_le_self c.pos.le
    (by linarith [h.level_ge (show (1:ℝ) ≤ 100 by norm_num),h.size]))
set_option maxHeartbeats 1600000 in
theorem Chart.count (c : Chart a I z M e G q T S) (h : Large P.card q C) :
    Cap (S.image (stamps z T)).card (level q 9004) := by
  refine ⟨Nat.cast_nonneg _, le_trans (grid_card ?_)
    ((c.size.real_count h (show (1:ℝ) ≤ 9002 by norm_num)).out (h.level_mono (by norm_num)))⟩
  intro t ht u hu i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  apply ((Axes.realAxes κ).gap _ _ i).trans
  apply le_trans _ (Nat.le_ceil _)
  apply (add_le_add (c.diam h hx hy) le_rfl).trans
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_eq_left (by linarith [c.pos] : 0 ≤ 2*T)]
  linarith [h.step (show (9000:ℝ)+1 ≤ 9002 by norm_num),
    h.level_ge (show (1:ℝ) ≤ 9000 by norm_num),h.size,c.high]
structure TerminalGrid (P S E : Finset ℂ) (G : Motion → Prop)
    (A : Finset Motion) (z : ℂ → κ → ℝ) (q T v : ℝ) : Prop where
  sub : E ⊆ S
  loss : ((S \ E).card:ℝ) ≤ exp (-10*q) * P.card
  many : 3*P.card ≤ 4*E.card
  uniform : Uniform P E (stamps z T) (growth q)
  good : ∀ g ∈ A, G g
  covers : ∀ g ∈ A, Covers P E (stamps z T) q (growth q) g
  visible : ∀ g ∈ A, Visible P E q g
  supply : Supply E (· ∈ A) (expense q P) v
  limit : Limit P q v
set_option maxHeartbeats 1600000 in
theorem Chart.grid (c : Chart a I z M e G q T S) (h : Regime P q C)
    (ha : Family P q a S G) (hn : 7*P.card ≤ 8*S.card)
    (hs : Supply S G (expense q P) v) (hv : Limit P q (v + 2*toll P)) :
    ∃ E A, TerminalGrid P S E G A z q T (v+2*toll P) := by
  let d := (Axes.realAxes κ).data S (dilate z T) (dilate z T)
  let m := ⌈exp (level q (3/2))⌉₊
  let b := gridCount κ m
  have hb : Cap b (level q 3) := (c.size.real_count h.toLarge
    (show (1:ℝ) ≤ 3/2 by norm_num)).mono (h.level_mono (by norm_num))
  have he : Cap (d.rows.card:ℝ) (level q 9004) := c.count h.toLarge
  have hk : b*d.rows.card*growth q ≤ middle q ^ 2 := by
    unfold middle growth
    rw [← Real.exp_nat_mul]
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    have h₁ : level q 9004 * 100 ≤ exp (8*q) := by
      unfold level;((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
    linarith [h.level_mono (show (3:ℝ) ≤ 9004 by norm_num),
      h.level_mono (show (5:ℝ) ≤ 9004 by norm_num),level_pos q 3]
  have hm : 2*distortion q+4 ≤ m := h.distortion.trans (Nat.le_ceil _)
  have h₀ (g) (hg : G g) := hk.trans (ha.mid g hg).2.1
  have hr (p) (_hp : p ∈ all S) (hg : G (ofPair p)) :
      d.Ready P b (growth q) (ofPair p) :=
    ⟨(c.acts ha.sub hg).valence (m:=m) (Axes.realAxes κ) (by linarith only [hm]),h₀ _ hg⟩
  have hq : d.Qualified P b (growth q) (regularSet S G) := by
    refine Axes.grid_qualified (S:=regularSet S G) (z:=dilate z T) (w:=dilate z T)
      (filter_subset _ _) (fun g => (M g).toAddMonoidHom)
      (fun p hp => ⟨c.acts ha.sub (mem_filter.mp hp).2.1,
        c.opposite ha.sub (mem_filter.mp hp).1 (mem_filter.mp hp).2.1⟩)
      (Axes.realAxes κ) hm ?_
    intro p hp g hg
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
    rcases mem_insert.mp hg with rfl|ht
    · exact h₀ _ h₁
    rw [mem_singleton.mp ht]
    exact h₀ _ h₂
  have hv' : Limit P q v :=
    le_trans (le_add_of_nonneg_right (show 0 ≤ 2*toll P by unfold toll;positivity)) hv
  obtain ⟨E,he',hl,hu,H,hh,hf⟩ := hs.uniform (d:=d) h ha.sub hv' hb (gridCount_one _ _) hq
    (by change P.card ≤ 2*S.card;omega) hr
  let A := ((all E).image ofPair).filter H
  have hg (g) (hg : g ∈ A) := hh _ (mem_filter.mp hg).2
  refine ⟨E,A,he',hl,h.shrink he' hn hl,hu,fun g t => (hg _ t).1,
    fun g t => (hg _ t).2.1,fun g t => (hg _ t).2.2,?_,hv⟩
  obtain ⟨F,hF,hR⟩ := hf
  refine ⟨F,hF,fun R hR' hh' => hR _ hR' (fun p hp h₁ => hh' p hp ?_)⟩
  exact mem_filter.mpr ⟨mem_image_of_mem _ (comparisons_mono sdiff_subset _ (hR' hp)),h₁⟩
theorem TerminalGrid.nonempty (d : TerminalGrid P S E G A z q T v) (h : Large P.card q C) :
    E.Nonempty := card_pos.mp (by have := d.many; have := h.pos; omega)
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
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
-- ChartDensity
theorem Large.distortion_le {N : ℕ} (h : Large N q C) :
    Scale.distortion q ≤ exp (level q 2) := by
  unfold Scale.distortion
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.step (show (1:ℝ)+1 ≤ 2 by norm_num),h.size,h.level_ge (le_refl (1:ℝ))]
theorem Chart.word (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (hg : ∀ g ∈ A, G g) (hf : f ∈ rows I)
    (hl : ∀ x, ‖readRow e f x‖ ≤ exp (level q 190)*‖x‖)
    {j : ℕ} (hb : b ∈ words a A f j) (x : κ → ℝ) :
    ‖readRow e b x‖ ≤ exp (level q 2)^j * exp (level q 190)*‖x‖ := by
  induction j generalizing b x with
  | zero =>
    simp only [words,mem_singleton] at hb
    rw [hb,pow_zero,one_mul]
    exact hl x
  | succ j ih =>
    rcases word_step.mp hb with hb|⟨g,hg',t,ht,rfl⟩
    · apply (ih hb x).trans
      gcongr
      · exact one_le_exp_iff.mpr (level_pos ..).le
      · omega
    rw [c.move (word_support hf ht) (hg _ hg')]
    apply (ih ht (M g x)).trans
    have hm := (c.upper _ (hg _ hg') x).trans
      (mul_le_mul_of_nonneg_right h.distortion_le (norm_nonneg x))
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq
    ring
set_option maxHeartbeats 1600000 in
theorem Chart.accurate (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (hd : Size q ι) (hg : ∀ g ∈ A, G g) (hf : f ∈ rows I)
    (hl : ∀ x, ‖readRow e f x‖ ≤ exp (level q 190)*‖x‖)
    (hb : b ∈ words a A f I.card) :
    Accurate (stamps z T) (along a b) := by
  intro x y u t he
  have hh := cell_error (Axes.realAxes κ)
    (x:=dilate z T x) (y:=dilate z T y) (s:=dilate z T u) (t:=dilate z T t) he
  unfold dilate at hh
  rw [← smul_sub,← smul_sub,← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hh
  have hv := word_support hf hb
  rw [← c.along hv,← c.along hv,← read_sub]
  have hj : exp (level q 2)^I.card * exp (level q 190)*4 ≤ exp T := by
    have hp := hd.power h I 2
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.level_mono (show (2:ℝ)+1 ≤ 190 by norm_num),h.size,
      h.level_ge (show (1:ℝ) ≤ 190 by norm_num),
      h.step (show (190:ℝ)+1 ≤ 400 by norm_num),c.low]
  apply (c.word h hg hf hl hb _).trans
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans hj
set_option maxHeartbeats 1600000 in
theorem TerminalGrid.occupied_word (d : TerminalGrid P S E G A z q T v)
    (h : Large P.card q C) (hs : S ⊆ P)
    (hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b))
    {j : ℕ} (hj : j ≤ I.card) (hb : b ∈ words a A f j) :
    occupied E (along a b) ≤ exp (level q 6)^j * occupied E (along a f) := by
  have hx (j k : ℕ) (hk : j ≤ k) : words a A f j ⊆ words a A f k := by
    induction k, hk using Nat.le_induction with
    | base => exact Subset.rfl
    | succ _ _ ih => exact fun _ hu => word_step.mpr (Or.inl (ih hu))
  induction j generalizing b with
  | zero =>
    simp only [words,mem_singleton] at hb
    rw [hb,pow_zero,one_mul]
  | succ j ih =>
    have he := hw b (hx _ _ hj hb)
    have hj' := Nat.le_of_succ_le hj
    rw [pow_succ',mul_assoc]
    rcases word_step.mp hb with hb|⟨g,hg,u,hu,rfl⟩
    · apply (ih hj' hb).trans
      exact le_mul_of_one_le_left (by unfold occupied;positivity)
        (one_le_exp_iff.mpr (level_pos ..).le)
    have ht : 1 ≤ growth q := one_le_exp_iff.mpr (level_pos ..).le
    apply ((d.covers _ hg).step d.uniform (d.nonempty h) (d.sub.trans hs)
      ht he (d.visible _ hg)).trans
    exact mul_le_mul h.growth_cost (ih hj' hu) (Nat.cast_nonneg _) (exp_pos _).le
set_option maxHeartbeats 1600000 in
theorem TerminalGrid.projected (d : TerminalGrid P S E G A z q T v)
    (h : Regime P q C) (ha : Family P q a S G)
    (hd : Size q ι) (he : Detect a univ q S G)
    (hf : f ∈ rows I) (hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b))
    (ho : occupied E (along a f) ≤ exp (level q 156)) :
    osc a S f ≤ exp (level q 163) := by
  have hx (b) (hb : b ∈ words a A f I.card) :
      Cap (occupied E (along a b)) (level q 158) := by
    refine ⟨Nat.cast_nonneg _,(d.occupied_word h.toLarge ha.sub hw le_rfl hb).trans ?_⟩
    have ht : Cap (occupied E (along a f)) (level q 156) := ⟨Nat.cast_nonneg _,ho⟩
    have hp := hd.power h.toLarge I 6
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.level_mono (show (6:ℝ)+1 ≤ 156 by norm_num),
      h.step (show (156:ℝ)+1 ≤ 158 by norm_num),level_pos q 156]
  obtain ⟨B,F,hc,ht⟩ := terminal_tracks h.toLarge hd hf hx
  have ha' := ha.mono d.sub d.good
  have hm := (hd.tracking_cost h.toLarge I).trans (exp_le_exp.mpr
    (h.level_mono (show (10:ℝ) ≤ 160 by norm_num)))
  obtain ⟨U,hu,hU,hf'⟩ := ha'.terminal_propagate h d.supply d.limit hc
    (fun _ hg => hg) (by positivity) hm
  have hb := hU.trans (hd.crop_cost h.toLarge I)
  have hp : P.card ≤ 2*U.card := by
    have ht : 4*exp (-4*q) ≤ 1 := by rw [← exp_zero];((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
    have hh : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast d.many
    have hu' : (P.card:ℝ) ≤ 2*U.card := by
      linarith [loss_card hu,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hu'
  have hv := he _ (hu.trans d.sub) (h.probe_half hp) _ (rows_mono (subset_univ _) hf)
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left ((hf' f hf ht).trans (hd.terminal_cost h.toLarge I))
    (show 0 ≤ detection q from (exp_pos _).le)).trans
  unfold detection
  rw [← exp_add,exp_le_exp]
  linarith [h.level_mono (show (14:ℝ) ≤ 162 by norm_num),
    h.step (show (162:ℝ)+1 ≤ 163 by norm_num),level_pos q 162]
end Erdos89.Scale
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
def corner (κ : Type*) : (κ → ℤ) →+ (κ → ℝ) :=
  AddMonoidHom.mk' (fun x i => (x i:ℝ)) (by simp [funext_iff])
theorem corner_bound (z : ℂ → κ → ℝ) (T : ℝ) (x : ℂ) :
    ‖dilate z T x - corner κ (stamps z T x)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change ‖dilate z T x i - (⌊dilate z T x i⌋:ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Int.floor_le (dilate z T x i),Int.lt_floor_add_one (dilate z T x i)]
theorem corner_diff (z : ℂ → κ → ℝ) (T : ℝ) (x y : ℂ) :
    ‖dilate z T x - dilate z T y - corner κ (stamps z T x - stamps z T y)‖ ≤ 2 := by
  rw [map_sub,sub_sub_sub_comm]
  exact (norm_sub_le_of_le (corner_bound z T x) (corner_bound z T y)).trans (by norm_num)
theorem occupied_intervals {α : Type*} {F : Finset α} {p : ℂ → α → Prop}
    (Z : ℂ → ℂ) (hc : ∀ x ∈ E, ∃ i ∈ F, p x i)
    (hp : ∀ i ∈ F, ∀ x ∈ E, p x i → ∀ y ∈ E, p y i → ‖Z x-Z y‖ ≤ 4) :
    occupied E Z ≤ F.card * (121:ℝ) := by
  let X (i : F) := (E.filter fun x => p x i.val).image (squares Z)
  have hs : E.image (squares Z) ⊆ univ.biUnion X := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,he⟩ := hc x hx
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨hx,he⟩)⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  rw [← Fintype.card_coe F]
  apply union_real X
  intro i
  apply planar_fiber
  intro x hx y hy
  exact hp i i.property x (mem_filter.mp hx).1 (mem_filter.mp hx).2 y (mem_filter.mp hy).1
    (mem_filter.mp hy).2
set_option maxHeartbeats 1600000 in
theorem Chart.near_projection (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (l : (κ → ℝ) →L[ℝ] ℝ) (hl : ‖l‖ = 1) (x y : ℂ) (w : ℝ)
    (hx : |l (corner κ (stamps z T x)) - w| ≤ 2 * exp (T-level q 200))
    (hy : |l (corner κ (stamps z T y)) - w| ≤ 2 * exp (T-level q 200)) :
    exp (level q 190) * |l (z x-z y)| ≤ 4 := by
  have he (x) : |l (dilate z T x)-l (corner κ (stamps z T x))| ≤ 1 := by
    rw [← map_sub,← Real.norm_eq_abs]
    apply (l.le_opNorm _).trans
    rw [hl,one_mul]
    exact corner_bound ..
  have hp : 1 ≤ exp (T-level q 200) := one_le_exp_iff.mpr
    (sub_nonneg.mpr ((h.level_mono (by norm_num)).trans c.low))
  have ht : |l (dilate z T x) - l (dilate z T y)| ≤ 6 * exp (T-level q 200) := by
    have h₁ := he x
    have h₂ := he y
    rw [abs_le] at hx hy h₁ h₂ ⊢
    constructor <;> linarith
  unfold dilate at ht
  rw [← map_sub,← smul_sub,map_smul,smul_eq_mul,abs_mul,abs_of_pos (exp_pos _)] at ht
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans
  have hh : exp (level q 190) * (6 * exp (T-level q 200)) ≤ exp T := by
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.level_ge (show (1:ℝ) ≤ 190 by norm_num),h.size,
      h.step (show (190:ℝ)+1 ≤ 200 by norm_num)]
  exact hh.trans (le_mul_of_one_le_right (exp_pos _).le (by norm_num))
set_option maxHeartbeats 1600000 in
theorem Chart.wide (c : Chart a I z M e G q T S)
    (d : TerminalGrid P S E G A z q T v) (h : Regime P q C)
    (ha : Family P q a S G) (hd : Size q ι) (he : Detect a univ q S G) :
    Digits.Wide (E.image (stamps z T)) (corner κ) (exp (level q 155))
      (2 * exp (T-level q 200)) := by
  intro l hl F hF
  by_contra! hn
  let p := fun x w => |l (corner κ (stamps z T x)) - w| ≤ 2 * exp (T-level q 200)
  have hp (x) (hx : x ∈ E) : ∃ i ∈ F, p x i := hn _ (mem_image_of_mem _ hx)
  obtain ⟨f,hf,ht⟩ := c.complete (exp (level q 190) • l.toLinearMap)
  have hu (x) : ‖readRow e f x‖ = exp (level q 190) * |l x| := by
    rw [ht,Complex.norm_real,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    rfl
  have hw : ∀ b ∈ words a A f I.card, Accurate (stamps z T) (along a b) := by
    intro b hb
    apply c.accurate h.toLarge hd d.good hf _ hb
    intro x
    rw [hu,← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((l.le_opNorm _).trans_eq (by rw [hl,one_mul])) (exp_pos _).le
  have ho : occupied E (along a f) ≤ exp (level q 156) := by
    apply (occupied_intervals (along a f) hp ?_).trans
    · apply (mul_le_mul_of_nonneg_right hF (by norm_num : (0:ℝ) ≤ 121)).trans
      ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
      linarith [h.level_ge (show (1:ℝ) ≤ 155 by norm_num),h.size,
        h.step (show (155:ℝ)+1 ≤ 156 by norm_num)]
    intro i _ x _ hx y _ hy
    rw [← c.along hf,hu]
    exact c.near_projection h.toLarge l hl x y i hx hy
  obtain ⟨x,hx,y,hy,hh⟩ := c.thick l hl
  have hl' := (le_osc a f hx hy).trans (d.projected h ha hd he hf hw ho)
  rw [← c.along hf,hu] at hl'
  have h₁ := (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans hl'
  rw [← exp_add,exp_le_exp] at h₁
  linarith [h.level_mono (show (163:ℝ) ≤ 170 by norm_num),
    h.step (show (170:ℝ)+1 ≤ 190 by norm_num),level_pos q 170]
end Erdos89.Scale
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
open scoped Pointwise
def terminalDoubling (q : ℝ) := ⌈level q 6⌉₊
theorem TerminalGrid.small (d : TerminalGrid P S E G A z q T v)
    (h : Large P.card q C) : Small (E.image (stamps z T)) (terminalDoubling q) := by
  refine ⟨Nat.ceil_pos.mpr (level_pos ..),(d.nonempty h).image _,?_⟩
  apply d.uniform.growth.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_trans _ (exp_le_exp.mpr (Nat.le_ceil (level q 6)))
  unfold growth
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size,h.level_ge (show (1:ℝ) ≤ 5 by norm_num),
    h.step (show (5:ℝ)+1 ≤ 6 by norm_num)]
theorem diff_bound {V W : Type*} [AddCommGroup V] [DecidableEq V] [NormedAddCommGroup W]
    (φ : V →+ W) {X : Finset V} {B : ℝ} (h : ∀ x ∈ X, ∀ y ∈ X, ‖φ (x-y)‖ ≤ B)
    (n : ℕ) : ∀ x ∈ n • X - n • X, ‖φ x‖ ≤ n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hx
    obtain ⟨u,hu,a,ha,rfl⟩ := mem_add.mp hp
    obtain ⟨v,hv,b,hb,rfl⟩ := mem_add.mp hq
    rw [add_sub_add_comm,map_add,Nat.cast_succ,add_mul,one_mul]
    exact norm_add_le_of_le (ih _ (sub_mem_sub hu hv)) (h a ha b hb)
theorem Chart.digit_bound (c : Chart a I z M e G q T S) (h : Large P.card q C)
    (hs : E ⊆ S) :
    let X := E.image (stamps z T)
    ∀ u ∈ 4 • X - 4 • X, ‖corner κ u‖ ≤ exp (3*T) := by
  intro X u hu
  have hb (x) (hx : x ∈ X) (y) (hy : y ∈ X) :
      ‖corner κ (x-y)‖ ≤ exp (2*T) + 2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨s,ht,rfl⟩ := mem_image.mp hy
    have hh := norm_sub_le_of_le (c.diam h (hs hp) (hs ht)) (corner_diff z T p s)
    simpa using hh
  apply (diff_bound (corner κ) hb 4 _ hu).trans
  push_cast
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [c.low,h.level_ge (show (1:ℝ) ≤ 400 by norm_num),h.size]
set_option maxHeartbeats 1600000 in
theorem Chart.matched (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : Large P.card q C) (hs : S ⊆ P) (hg : g ∈ A) :
    Digits.Matched (E.image (stamps z T)) (corner κ) (M g) (level q 6) (exp (level q 2)) := by
  have hx := d.good g hg
  have hd := d.visible _ hg
  rw [Visible,← pop_full E] at hd
  have he : matchesOf (domain E g ×ˢ E) g = matchesOf (E ×ˢ E) g := by
    ext t
    simp only [mem_matchesOf,mem_product,domain,mem_filter]
    grind
  have hh : mass P g ≤ factor q * pop (domain E g ×ˢ E) g := by
    unfold pop;rw [he];exact hd
  have hu : domain E g ⊆ E := filter_subset _ _
  refine ⟨(domain E g).image (stamps z T),image_mono _ hu,?_,?_⟩
  · apply (d.covers _ hg _ hu hh).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold growth
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.step (show (5:ℝ)+1 ≤ 6 by norm_num),level_pos q 5]
  intro u hu' t ht'
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hu'
  obtain ⟨y,hy',rfl⟩ := mem_image.mp ht'
  have ht (x) (h : x ∈ domain E g) : (x,g.act x) ∈ matchesOf (S ×ˢ S) g :=
    mem_matchesOf.mpr ⟨mem_product.mpr ⟨d.sub (hu h),d.sub (mem_domain.mp h).2⟩,rfl⟩
  refine ⟨_,sub_mem_sub (mem_image_of_mem _ (mem_domain.mp hx').2)
    (mem_image_of_mem _ (mem_domain.mp hy').2),?_⟩
  have h₁ := (c.upper _ hx _).trans (mul_le_mul_of_nonneg_left (corner_diff z T x y)
    (distortion_pos q).le)
  have h₂ := corner_diff z T (g.act x) (g.act y)
  have heq : dilate z T (g.act x) - dilate z T (g.act y) =
      M g (dilate z T x - dilate z T y) := (c.acts hs hx).diff _ (ht _ hx') _ (ht _ hy')
  rw [map_sub] at h₁
  rw [heq] at h₂
  have hw := norm_sub_le_of_le h₂ h₁
  rw [sub_sub_sub_cancel_left] at hw
  have hm := exp_le_exp.mpr (h.level_mono (show (3:ℝ)/2 ≤ 2 by norm_num))
  exact hw.trans (by linarith [h.distortion])
theorem TerminalGrid.difference (d : TerminalGrid P S E G A z q T v) (h : Regime P q C)
    (ha : Family P q a S G) (hd : Size q ι) :
    ∃ g ∈ A, ∃ g' ∈ A, ∀ i,
      exp (-level q 94) < ‖(a i).slope g-(a i).slope g'‖ ∧
      ‖(a i).slope g-(a i).slope g'‖ ≤ exp (-level q 90) := by
  have he : 10*level q 1*level q 90 ≤ level q 93 := by
    rw [mul_assoc,← level_add]
    linarith [h.step (show (1:ℝ)+90+1 ≤ 93 by norm_num),level_pos q (1+90)]
  obtain ⟨R,hr,hg,hb⟩ := d.supply.rich h d.limit (d.sub.trans ha.sub) (by have := d.many;omega)
  obtain ⟨x,hx,y,hy,hu⟩ := (ha.mono d.sub d.good).difference h.toLarge hd
    (h.level_mono (by norm_num)) he (h.level_range (by norm_num) (by norm_num)) hr hg hb
  refine ⟨_,hg _ hy,_,hg _ hx,fun i => ?_⟩
  exact ⟨lt_of_le_of_lt (exp_le_exp.mpr (by
    linarith [h.step (show (93:ℝ)+1 ≤ 94 by norm_num),level_pos q 93])) (hu i).1,(hu i).2⟩
end Erdos89.Scale
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
variable {N : ℕ}
def sideCut (q : ℝ) := ⌈exp (level q 100)⌉₊
def repeats (q T : ℝ) := ⌈4*T/level q 89⌉₊
theorem Large.tall (h : Large N q C) {j : ℝ} (hj : 1 ≤ j) : 10^20 ≤ level q j := by
  linarith [h.level_ge hj,h.size]
set_option maxHeartbeats 1600000 in
theorem Large.terminal_k (h : Large N q C) : Cap (terminalDoubling q) (7*q/10000) := by
  exact ((Cap.unit _).ceil (show 0 ≤ 6*q/10000 by linarith [h.size])).mono
    (by linarith [h.size])
theorem Large.terminal_rank (h : Large N q C) :
    Cap (rankBound (terminalDoubling q)) (30*q/10000) := by
  have := h.terminal_k
  unfold rankBound
  push_cast
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size]
theorem Large.terminal_loss (h : Large N q C) :
    9*(terminalDoubling q:ℝ) + loss (terminalDoubling q) ≤ level q 62 := by
  have := h.terminal_k
  have := h.terminal_rank
  unfold loss level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.side_budget (h : Large N q C) :
    exp (9*(terminalDoubling q:ℝ) + loss (terminalDoubling q)) *
    ((2*(sideCut q:ℝ)+1)^rankBound (terminalDoubling q))^2 ≤ exp (level q 155) := by
  have he : 2*(sideCut q:ℝ)+1 ≤ exp (level q 101) := by
    have hh : Cap (sideCut q:ℝ) (level q 100+1) := (Cap.unit _).ceil (level_pos ..).le
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.tall (show (1:ℝ) ≤ 100 by norm_num),h.step (show (100:ℝ)+1 ≤ 101 by norm_num)]
  have hr : Cap ((2*(sideCut q:ℝ)+1)^rankBound (terminalDoubling q)) (level q 132) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp]
    have := h.terminal_rank
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.terminal_loss,h.level_mono (show (62:ℝ) ≤ 132 by norm_num),
    h.step (show (132:ℝ)+1 ≤ 155 by norm_num), level_pos q 132]
set_option maxHeartbeats 1600000 in
theorem Size.side_cut (hs : Size q ι) (h : Large N q C) (I : Finset ι) :
    2*(I.card:ℝ) * (1+exp (level q 94))^(2*I.card) ≤ sideCut q := by
  have he : 1+exp (level q 94) ≤ exp (level q 95) := by
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_eq_right (level_pos ..).le]
    linarith [h.tall (show (1:ℝ) ≤ 94 by norm_num),h.step (show (94:ℝ)+1 ≤ 95 by norm_num)]
  have hi := hs.sub I
  have hr : Cap ((1+exp (level q 94))^(2*I.card)) (level q 97) := by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
  apply le_trans _ (Nat.le_ceil _)
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.level_ge (show (1:ℝ) ≤ 97 by norm_num),h.size,
    h.step (show (97:ℝ)+1 ≤ 100 by norm_num)]
theorem Large.rate_half (h : Large N q C) : exp (-level q 89) ≤ 1/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← exp_zero]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.tall (show (1:ℝ) ≤ 89 by norm_num)]
theorem Size.final_error (hs : Size q ι) (h : Large N q C) (I : Finset ι)
    (ht : level q 400 ≤ T) :
    exp (-level q 89)^repeats q T *
      ((rankBound (terminalDoubling q):ℝ)*(2*I.card)*exp (3*T)) ≤ exp (level q 2) := by
  have he : 4*T ≤ (repeats q T:ℝ)*level q 89 :=
    (div_le_iff₀ (level_pos _ _)).mp (Nat.le_ceil _)
  have := h.terminal_rank
  have := hs.sub I
  rw [← Real.exp_nat_mul]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.level_ge (show (1:ℝ) ≤ 400 by norm_num),h.size,level_pos q 2]
theorem Large.resolution (h : Large N q C) (T : ℝ) :
    exp (T-level q 201)*(5*exp (level q 2)) ≤ exp (T-level q 200) := by
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.tall (show (1:ℝ) ≤ 200 by norm_num),
    h.level_mono (show (2:ℝ) ≤ 200 by norm_num),h.step (show (200:ℝ)+1 ≤ 201 by norm_num)]
theorem Large.repeats_bound (h : Large N q C) (ht : level q 400 ≤ T) :
    (repeats q T:ℝ)*level q 89 ≤ 5*T := by
  have hp := (level_pos q 400).trans_le ht
  have hh := Nat.ceil_lt_add_one (show 0 ≤ 4*T/level q 89 from
    div_nonneg (by positivity) (level_pos ..).le)
  have he := mul_lt_mul_of_pos_right hh (level_pos q 89)
  rw [add_mul,div_mul_cancel₀ _ (level_pos q 89).ne'] at he
  unfold repeats
  linarith [h.level_mono (show (89:ℝ) ≤ 400 by norm_num)]
set_option maxHeartbeats 1600000 in
theorem Size.deficit (hs : Size q κ) (h : Large N q C) (ht : level q 400 ≤ T) :
    Fintype.card κ * level q 201 + ((repeats q T:ℝ) *
      (19*terminalDoubling q + 2*level q 6) + terminalDoubling q) ≤ T / level q 60 := by
  have hc : Fintype.card κ * level q 201 * level q 60 ≤ level q 262 := by
    unfold Size at hs
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
  have hu : (19*(terminalDoubling q:ℝ) + 2*level q 6)*level q 60 ≤ level q 68 := by
    have := h.terminal_k
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.size]
  have hb : (terminalDoubling q:ℝ)*level q 60 ≤ level q 68 := by
    have := h.terminal_k
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
  have hd : 100*level q 68 ≤ level q 89 := by
    linarith [h.step (show (68:ℝ)+1 ≤ 89 by norm_num),level_pos q 68]
  rw [le_div_iff₀ (level_pos _ _),add_mul,add_mul,mul_assoc (repeats q T:ℝ)]
  apply le_trans (add_le_add hc (add_le_add
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hb))
  have hh := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (repeats q T) : (0:ℝ) ≤ _)
  linarith [h.repeats_bound ht,h.step (show (262:ℝ)+1 ≤ 400 by norm_num),
    h.level_mono (show (68:ℝ) ≤ 262 by norm_num),level_pos q 262]
end Erdos89.Scale
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U : Finset ℂ} {G H : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I : Finset ι} {f b : ι → ℂ}
    {A : Finset Motion} {g : Motion}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}
    {e : ι → (κ → ℝ) →ₗ[ℝ] ℂ}
set_option maxHeartbeats 1600000 in
theorem Chart.density (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : Regime P q C) (ha : Family P q a S G) (hd : Size q ι)
    (he : Detect a univ q S G) :
    Fintype.card κ * T - T/level q 60 ≤ log (E.image (stamps z T)).card := by
  have : Nonempty I := c.index.to_subtype
  obtain ⟨g,hg,g',hg',hu⟩ := d.difference h ha hd
  have hm := c.spectrum (d.good g hg) (d.good g' hg')
  have hf (i : I) : (a i.val).slope g - (a i.val).slope g' ≠ 0 ∧
      ‖((a i.val).slope g - (a i.val).slope g')⁻¹‖ ≤ exp (level q 94) := by
    have hp := (exp_pos _).trans (hu i).1
    refine ⟨norm_pos_iff.mp hp,?_⟩
    rw [norm_inv,inv_le_iff_one_le_mul₀ hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hu i).1.le (exp_pos _).le)
    rw [← Real.exp_add,add_neg_cancel,exp_zero]
  have hx := c.close g (d.good _ hg) g' (d.good _ hg') (fun i _ => (hu i).2)
  have hc := hd.side_cut h.toLarge I
  have hn := hd.final_error h.toLarge I c.low
  rw [← Fintype.card_coe I] at hc hn
  have h₁ := c.matched d h.toLarge ha.sub hg
  have h₂ := c.matched d h.toLarge ha.sub hg'
  have hl := hm.density (exp_pos _).le hf hx (exp_pos _).le h.rate_half hc
    (detects_grid _) (d.small h.toLarge) h₁ h₂ (c.wide d h ha hd he)
    (exp_pos _).le h.side_budget (c.digit_bound h.toLarge d.sub)
    (exp_pos _).le (exp_pos _).le hn (h.resolution T) (exp_pos _)
  linarith only [hl,c.size.deficit h.toLarge c.low]
set_option maxHeartbeats 1600000 in
theorem Chart.population (c : Chart a I z M e G q T S) (d : TerminalGrid P S E G A z q T v)
    (h : Regime P q C) (ha : Family P q a S G) (hd : Size q ι)
    (he : Detect a univ q S G) (t : κ → ℤ) :
    ((E.filter fun x => stamps z T x = t).card:ℝ) ≤
      exp (2*(T/level q 60) - Fintype.card κ * T) * P.card := by
  by_cases ht : t ∈ E.image (stamps z T)
  · have h₁ := c.density d h ha hd he
    have h₂ : 0 < ((E.image (stamps z T)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨t,ht⟩)
    have h₃ : 16*level q 5 ≤ T/level q 60 := by
      rw [le_div_iff₀ (level_pos ..),mul_assoc,← level_add]
      linarith [h.step (show (5:ℝ)+60+1 ≤ 400 by norm_num),level_pos q (5+60),c.low]
    apply le_of_mul_le_mul_left _ h₂
    apply (d.uniform.flat _ ht).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold growth
    rw [← exp_nat_mul,← exp_log h₂,← exp_add,exp_le_exp]
    push_cast
    linarith
  have hz : E.filter (fun x => stamps z T x = t) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun x hx => ht (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  rw [hz,card_empty,Nat.cast_zero]
  positivity
variable {K : Subfield ℂ} {B : Finset (K →+* ℂ)} {a' : B → Coordinate P}
    {J : Finset B} {e' : B → (κ → ℝ) →ₗ[ℝ] ℂ}
end Erdos89.Scale
end
end
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}
variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}
variable {I : Finset (Finset Label)} {X Y : Finset Label}
open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}
-- WidePlane
abbrev Board := Bool → ℝ
def pack : ℂ →ₗ[ℝ] Board where
  toFun x j := if j then x.re else x.im
  map_add' x y := by ext i; cases i <;> simp
  map_smul' r x := by ext i; cases i <;> simp
def unpack : Board →ₗ[ℝ] ℂ where
  toFun x := x true + x false * Complex.I
  map_add' x y := by simp; ring
  map_smul' r x := by simp [Complex.real_smul]; ring
@[simp] theorem unpack_pack (x : ℂ) : unpack (pack x) = x := by
  simp [pack,unpack]
@[simp] theorem pack_unpack (x : Board) : pack (unpack x) = x := by
  ext i; cases i <;> simp [pack,unpack]
theorem pack_le (x : ℂ) : ‖pack x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  cases i
  · exact Complex.abs_im_le_norm x
  · exact Complex.abs_re_le_norm x
theorem unpack_le (x : Board) : ‖unpack x‖ ≤ 2*‖x‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  simpa [unpack] using add_le_add (norm_le_pi_norm x true) (norm_le_pi_norm x false)
theorem via_unpack (x : Board) : ‖x‖ ≤ ‖unpack x‖ := by
  simpa using pack_le (unpack x)
def turn (c : ℂ) : Module.End ℝ Board where
  toFun x := pack (c * unpack x)
  map_add' x y := by rw [map_add,mul_add,map_add]
  map_smul' r x := by rw [map_smul,mul_smul_comm,map_smul]; rfl
@[simp] theorem unpack_turn (c : ℂ) (x : Board) : unpack (turn c x) = c * unpack x :=
  unpack_pack _
theorem turn_le (c : ℂ) (x : Board) : ‖turn c x‖ ≤ 2*‖c‖*‖x‖ := by
  apply (via_unpack _).trans
  rw [unpack_turn,norm_mul]
  linarith only [mul_le_mul_of_nonneg_left (unpack_le x) (norm_nonneg c)]
theorem turn_sub (c d : ℂ) : turn c - turn d = turn (c-d) := by
  apply LinearMap.ext
  intro x
  change pack (c*unpack x) - pack (d*unpack x) = pack ((c-d)*unpack x)
  rw [sub_mul,map_sub]
theorem stamp_plane (T : ℝ) (x : ℂ) :
    stamps pack T x = label (exp T)⁻¹ x := by
  ext i
  cases i <;> simp [stamps,dilate,label,Axes.plane,Axes.cell,Axes.realAxes,pack,-Complex.ofReal_exp]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}
variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}
variable {I : Finset (Finset Label)} {X Y : Finset Label}
open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}
theorem rect_decomp (x : ℂ) : pack x = x.re • pack 1 + x.im • pack Complex.I := by
  rw [← map_smul,← map_smul,← map_add]
  simp [Complex.real_smul]
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}
variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}
variable {I : Finset (Finset Label)} {X Y : Finset Label}
open Scale Digits
variable {T q : ℝ} {a' b' c' d' : Label}
-- PlaneBlocked
def spreadF (q : ℝ) := exp (level q 450)
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale.Physical
open Motion Spatial
variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}
-- PhysicalChart
def natural (P : Finset ℂ) : Coordinate P where
  val x := x
  inj _ _ _ _ he := he
  slope := Motion.u
  rel g p hp t ht := by
    rw [← (mem_matchesOf.mp hp).2,← (mem_matchesOf.mp ht).2]
    simp [Motion.act,mul_sub]
def reflect (a : Coordinate P) : Coordinate P where
  val x := conj (a.val x)
  inj _ hx _ hy he := a.inj hx hy ((starRingEnd ℂ).injective he)
  slope g := conj (a.slope g)
  rel g p hp t ht := by rw [← map_sub,a.rel _ _ hp _ ht,map_mul,map_sub]
def pair (a : Coordinate P) (i : Bool) := if i then a else reflect a
theorem unit_size (h : Large n q C) : Size q Unit := by
  refine ⟨by positivity,?_⟩
  simpa using Real.one_le_exp_iff.mpr (show 0 ≤ q/10000 by linarith [h.size])
theorem pair_size (h : Large n q C) : Size q Bool := by
  refine ⟨by positivity,?_⟩
  rw [Fintype.card_bool,Nat.cast_ofNat]
  linarith [Real.add_one_le_exp (q/10000),h.size]
theorem magnitude (h : Large n q C) (hx : ‖x‖ = 1) : Band q x := by
  have hp : 0 < firstLevel q := by unfold firstLevel; have := h.posq; positivity
  unfold Band
  rw [hx,one_mul]
  exact ⟨Real.one_le_exp (by positivity),Real.one_le_exp (by positivity)⟩
theorem simple (h : Large P.card q C) (ha : Normalized a q S) (he : a.slope = Motion.u) :
    Family P q (fun _ : Unit => a) S (Middle P (middle q)) where
  sub := ha.sub
  bounded _ := ha.bounded
  disk _ := ha.disk
  slopes _ := ha.slopes
  mid _ hg := hg
  sep _ _ _ _ _ := rfl
  band g hg _ := magnitude h (by rw [he]; exact hg.1)
theorem normalized_reflect (ha : Normalized a q S) : Normalized (reflect a) q S where
  sub := ha.sub
  loss := ha.loss
  bounded x hx := by simpa [reflect] using ha.bounded x hx
  disk r hr c := by
    apply lt_of_le_of_lt _ (ha.disk r hr (conj c))
    apply Nat.cast_le.mpr
    exact card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,by
      rw [← Complex.norm_conj (a.val x - conj c),map_sub,starRingEnd_self_apply]
      exact (mem_filter.mp hx).2⟩
  slopes r hr u hu G hg := by
    refine ha.slopes r hr (conj u) (by simpa) _ (fun g h => ⟨(hg g h).1,?_⟩)
    have hh := (hg g h).2
    unfold Close at hh ⊢
    rw [← Complex.norm_conj (a.slope g / conj u - 1),map_sub,map_div₀,map_one,starRingEnd_self_apply]
    exact hh
theorem pair_family (h : Large P.card q C) (ha : Normalized a q S)
    (he : a.slope = Motion.u)
    (hm : ∀ g, G g → Middle P (middle q) g ∧ g.u ≠ conj g.u) :
    Family P q (pair a) S G := by
  have h₁ (i) : Normalized (pair a i) q S := by
    cases i
    · exact normalized_reflect ha
    · exact ha
  refine ⟨ha.sub,fun i => (h₁ i).bounded,fun i => (h₁ i).disk,fun i => (h₁ i).slopes,
    fun g hg => (hm g hg).1,?_,?_⟩
  · intro g hg i j h'
    have h₀ := (hm g hg).2
    cases i <;> cases j <;> simp [pair,reflect,he,h₀,h₀.symm] at *
  · intro g hg i
    apply magnitude h
    cases i <;> simp [pair,reflect,he,(hm g hg).1.1]
end Erdos89.Scale.Physical
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale.Physical
open Motion Spatial
variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}
theorem sq_gap {z : ℂ} (hu : ‖z‖ = 1) : ‖z^2-1‖ = ‖z - conj z‖ := by
  have hh : z*conj z = 1 := by rw [Complex.mul_conj,← Complex.sq_norm,hu]; norm_num
  rw [sq,← hh,← mul_sub,norm_mul,hu,one_mul]
theorem discard_real (h : Large P.card q C) (ha : Normalized a q S) (he : a.slope = Motion.u)
    {R : Finset Comparison} (hr : R ⊆ all S)
    (hg : ∀ z ∈ R, Middle P (middle q) (ofPair z) ∧
      ¬(Middle P (middle q) (ofPair z) ∧ (ofPair z).u ≠ conj (ofPair z).u)) :
    (R.card:ℝ) ≤ toll P := by
  by_contra! h₀
  have hr' : ∀ z ∈ R, Middle P (middle q) (ofPair z) ∧
      (ofPair z).u = conj (ofPair z).u := fun z hz =>
    ⟨(hg z hz).1,Classical.byContradiction fun h' => (hg z hz).2 ⟨(hg z hz).1,h'⟩⟩
  let G := fun g : Motion => Middle P (middle q) g ∧ g.u = conj g.u
  have hf := (simple h ha he).mono (G':=G) (Subset.rfl : S ⊆ S) (fun _ h => h.1)
  obtain ⟨g,hg',hgap⟩ := hf.gaps h (unit_size h)
    (h.level_range (j:=1) (by norm_num) (by norm_num)) hr hr' h₀
  have ht := hgap ()
  rw [he,sq_gap hg'.1.1,sub_eq_zero.mpr hg'.2,norm_zero] at ht
  exact (exp_pos _).not_gt ht
structure Data (P S : Finset ℂ) (a : Coordinate P) (q : ℝ) (G : Motion → Prop) : Prop where
  affine : ∃ d c : ℂ, d ≠ 0 ∧ ∀ x, a.val x = d*x+c
  slope : a.slope = Motion.u
  loss : ((P \ S).card:ℝ) ≤ exp (-q)*P.card
  state : State (pair a) univ q S G (totalCost P q (Fintype.card Bool))
set_option maxHeartbeats 1600000 in
theorem get_data (h : Regime P q C) (hnorm : ∃ b : Coordinate P, ∃ S, Normalized b q S ∧ b.slope = Motion.u ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (x-c)/r) : ∃ S a G, Data P S a q G := by
  obtain ⟨b,S,hb,he,r,hr,c,hv⟩ := hnorm
  change b.slope = Motion.u at he
  let G := fun g : Motion => Middle P (middle q) g ∧ g.u ≠ conj g.u
  have hG : Supply S G (expense q P) (exp (24*q)*toll P) := by
    have h₁ : 0 ≤ expense q P := by unfold expense; positivity
    have hs := (h.outside h.incidences).mono hb.sub (fun _ h => h) h₁ le_rfl
    have hs' := hs.prune (G':=G) (fun _ => discard_real h.toLarge hb he)
    apply hs'.mono Subset.rfl (fun _ h => h) le_rfl
    unfold toll
    rw [← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [h.size] : 0 ≤ 10*q)]
    linarith [h.size]
  have hl := hb.loss.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith [h.size] : -6*q ≤ -5*q)) (Nat.cast_nonneg _))
  have hd := pair_size h.toLarge
  obtain ⟨U,-,hu,H,-,hH⟩ := h.flag hd (pair_family h.toLarge hb he (G:=G) fun _ t => t)
    hl hG univ
  rw [card_univ] at hH
  refine ⟨U,b,H,⟨(r:ℂ)⁻¹,-c/r,by exact inv_ne_zero (by exact_mod_cast hr.ne'),?_⟩,
    he,hu.trans (mul_le_mul_of_nonneg_right (h.point_loss hd _) (Nat.cast_nonneg _)),hH⟩
  intro x
  rw [hv]
  change (x-c)/↑r = _
  ring
end Erdos89.Scale.Physical
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale.Physical
open Motion Spatial
variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}
def projector (j : Bool) : Board →ₗ[ℝ] ℂ :=
  if j then unpack else Complex.conjAe.toLinearEquiv.toLinearMap.comp unpack
def planeZ (a : Coordinate P) (x : ℂ) := pack (a.val x)
def action (g : Motion) := turn g.u
def readCoef (l : Board →ₗ[ℝ] ℝ) : ℂ :=
  (l (pack 1) - l (pack Complex.I)*Complex.I)/2
def coeff (l : Board →ₗ[ℝ] ℝ) (i : Bool) : ℂ :=
  if i then readCoef l else conj (readCoef l)
theorem read_formula (l : Board →ₗ[ℝ] ℝ) (x : Board) :
    readRow projector (coeff l) x = l x := by
  obtain ⟨x,rfl⟩ : ∃ z, pack z = x := ⟨unpack x,pack_unpack _⟩
  unfold readRow dotProduct
  rw [Fintype.sum_bool]
  change readCoef l * unpack (pack x) + conj (readCoef l)*conj (unpack (pack x)) =
    (l (pack x) : ℂ)
  have he : l (pack x) = x.re*l (pack 1)+x.im*l (pack Complex.I) := by
    rw [rect_decomp,map_add,map_smul,map_smul]; rfl
  rw [he,unpack_pack]
  simp only [readCoef,map_div₀,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat]
  nth_rw 1 [← Complex.re_add_im x]
  rw [show conj x = (x.re:ℂ) - x.im*Complex.I by simp [Complex.ext_iff]]
  push_cast
  ring_nf
  simp [Complex.I_sq]
theorem read_big {l : Board →L[ℝ] ℝ} (hl : ‖l‖ = 1) :
    1 ≤ 4 * ‖readCoef l.toLinearMap‖ := by
  rw [← hl]
  apply l.opNorm_le_bound (by positivity)
  intro x
  rw [← Complex.norm_real]
  change ‖((l.toLinearMap x : ℝ) : ℂ)‖ ≤ _
  rw [← read_formula]
  unfold readRow dotProduct
  rw [Fintype.sum_bool]
  change ‖readCoef l.toLinearMap * unpack x +
    conj (readCoef l.toLinearMap) * conj (unpack x)‖ ≤ _
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  linarith only [mul_le_mul_of_nonneg_left (unpack_le x) (norm_nonneg (readCoef l.toLinearMap))]
theorem full_row (f : Bool → ℂ) : f ∈ rows univ :=
  fun i hi => False.elim (hi (mem_univ i))
theorem encoding (a : Coordinate P) (he : a.slope = Motion.u) (G : Motion → Prop) :
    Encoding (pair a) univ (planeZ a) action projector G where
  complete l := ⟨_,full_row _,read_formula l⟩
  lifts i _ x y := by
    cases i
    · change conj (unpack (pack (a.val x) - pack (a.val y))) = conj (a.val x) - conj (a.val y)
      rw [map_sub,unpack_pack,unpack_pack,map_sub]
    · change unpack (pack (a.val x) - pack (a.val y)) = _
      rw [map_sub,unpack_pack,unpack_pack]
      rfl
  linear g _ i _ x := by
    cases i
    · change conj (unpack (turn g.u x)) = conj (a.slope g) * conj (unpack x)
      rw [he,unpack_turn,map_mul]
    · change unpack (turn g.u x) = a.slope g * unpack x
      rw [he,unpack_turn]
end Erdos89.Scale.Physical
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale.Physical
open Motion Spatial
variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}
theorem Data.limit (_d : Data P S a q G) (h : Regime P q C) :
    Limit P q (totalCost P q (Fintype.card Bool) + 2*toll P) := by
  have h₀ := h.total_cost (pair_size h.toLarge) univ
  rw [card_univ] at h₀
  apply le_trans _ h₀
  gcongr
  · unfold toll; positivity
  · norm_num
theorem Data.retained (d : Data P S a q G) (h : Regime P q C) :
    15*P.card ≤ 16*S.card := h.retained d.state.family.sub d.loss
theorem Data.spin (d : Data P S a q G) (h : Regime P q C) :
    ∃ g, G g ∧ exp (-804*level q 1) < ‖g.u-conj g.u‖ := by
  have hs : Limit P q (totalCost P q (Fintype.card Bool)) :=
    le_trans (le_add_of_nonneg_right (by unfold toll; positivity)) (d.limit h)
  obtain ⟨R,hr,hg,hb⟩ := d.state.supply.rich h hs d.state.family.sub
    (by have := d.retained h; omega)
  obtain ⟨g,hg,ht⟩ := d.state.family.gaps h.toLarge (pair_size h.toLarge)
    (h.level_range (j:=1) (by norm_num) (by norm_num)) hr hg hb
  refine ⟨g,hg,?_⟩
  have h₁ : exp (-804*level q 1) < ‖a.slope g^2-1‖ := ht true
  rwa [d.slope,sq_gap (d.state.family.mid _ hg).1] at h₁
set_option maxHeartbeats 1600000 in
theorem Data.far (d : Data P S a q G) (h : Regime P q C) :
    ∃ x ∈ S, ∃ y ∈ S, 1 < exp (400*level q 1)*‖a.val x - a.val y‖ := by
  have hs := d.retained h
  have hp := h.pos
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
  have hx : (P.card:ℝ) ≤ 2*S.card := by exact_mod_cast (by omega : P.card ≤ 2*S.card)
  have he : 2*exp (-level q 1) ≤ 1 := by
    conv_rhs => rw [← exp_zero]
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.level_ge (le_refl (1:ℝ)),h.size]
  have hd := d.state.family.disk true _ (h.level_range (j:=1) (by norm_num) (by norm_num))
    (a.val y)
  by_contra! h'
  simp only [pair,if_true] at hd
  rw [filter_true_of_mem (fun x hm => h' x hm y hy)] at hd
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) P.card)]
theorem residual_size (d : Data P S a q G) (h : Regime P q C)
    (hg : G g) (hx : x ∈ S) (hy : y ∈ S) (l : Board →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ‖g.u-conj g.u‖ * ‖a.val x-a.val y‖ ≤
      4 * (actionBound q * osc (pair a) S (coeff l.toLinearMap)) := by
  let f := coeff l.toLinearMap
  let r := Scale.residual (pair a) g false f
  have hc := (le_osc (pair a) r hx hy).trans
    (d.state.action h.toLarge g hg f (full_row f) false)
  have he (z : ℂ) : along (pair a) r z =
      readCoef l.toLinearMap * (g.u-conj g.u) * a.val z := by
    simp [along,dotProduct,r,Scale.residual,moved,pair,reflect,f,coeff,d.slope]
    ring
  rw [he,he,← mul_sub,norm_mul,norm_mul] at hc
  apply le_trans (le_mul_of_one_le_left (by positivity) (read_big hl))
  linarith only [hc]
set_option maxHeartbeats 1600000 in
theorem Data.thick (d : Data P S a q G) (h : Regime P q C)
    (l : Board →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ∃ x ∈ S, ∃ y ∈ S, exp (-level q 170) ≤ |l (planeZ a x - planeZ a y)| := by
  obtain ⟨g,hg,h₁⟩ := d.spin h
  obtain ⟨x,hx,y,hy,h₂⟩ := d.far h
  have hc := residual_size d h hg hx hy l hl
  by_contra! h₀
  have ho : osc (pair a) S (coeff l.toLinearMap) ≤ exp (-level q 170) := by
    apply osc_le (exp_pos _).le
    intro x hx y hy
    rw [← (encoding _ d.slope G).along (full_row _),read_formula,Complex.norm_real,Real.norm_eq_abs]
    exact (h₀ x hx y hy).le
  have hd : exp (400*level q 1)*(4*(actionBound q*exp (-level q 170))) ≤
      exp (-804*level q 1) := by
    unfold actionBound; ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.step (show (16:ℝ)+1 ≤ 170 by norm_num),
      h.level_mono (show (1:ℝ) ≤ 16 by norm_num),h.level_ge (le_refl (1:ℝ)),h.size]
  have hh := hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ho
    (show 0 ≤ actionBound q from (exp_pos _).le)) (by norm_num))
  have h₃ := (mul_le_mul_of_nonneg_left hh (exp_pos (400*level q 1)).le).trans hd
  linarith only [h₁,h₃,mul_lt_mul_of_pos_left h₂ ((exp_pos _).trans h₁)]
end Erdos89.Scale.Physical
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale.Physical
open Motion Spatial
variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}
set_option maxHeartbeats 1600000 in
theorem Data.chart (d : Data P S a q G) (h : Regime P q C)
    (ht : level q 400 ≤ T) (ht' : T ≤ level q 9000) :
    Chart (pair a) univ (planeZ a) action projector G q T S where
  toEncoding := encoding _ d.slope G
  size := pair_size h.toLarge
  index := univ_nonempty
  low := ht
  high := ht'
  bound x hx y hy := by
    have hd (z) (hz : z ∈ S) : ‖planeZ a z‖ ≤ exp (400*firstLevel q) :=
      (pack_le _).trans (d.state.family.bounded true z hz)
    apply ((norm_sub_le ..).trans (add_le_add (hd x hx) (hd y hy))).trans
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_self,le_div_iff₀ (level_pos ..)]
    have hh : 400*firstLevel q+1 ≤ level q 1 := by
      linarith [h.first_small,h.tall (le_refl (1:ℝ))]
    refine le_trans (mul_le_mul_of_nonneg_right hh (level_pos ..).le) ?_
    rw [← level_add]
    exact (h.level_mono (by norm_num)).trans ht
  thick := d.thick h
  upper g hg x := by
    apply (turn_le _ x).trans
    rw [(d.state.family.mid _ hg).1]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold distortion
    linarith [one_le_exp (level_pos q 1).le]
  lower g hg x := by
    have h₁ := unpack_le (action g x)
    rw [action,unpack_turn,norm_mul,(d.state.family.mid _ hg).1,one_mul] at h₁
    apply ((via_unpack x).trans h₁).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold distortion
    linarith [one_le_exp (level_pos q 1).le]
  close g _ k _ ht x := by
    have h₀ : ‖g.u-k.u‖ ≤ exp (-level q 90) := by
      simpa [pair,d.slope] using ht true (mem_univ _)
    rw [action,action,turn_sub]
    apply (turn_le _ x).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2))
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.step (show (89:ℝ)+1 ≤ 90 by norm_num),h.level_ge (show (1:ℝ) ≤ 89 by norm_num),h.size]
set_option maxHeartbeats 1600000 in
theorem Data.pop (d : Data P S a q G) (h : Regime P q C)
    (ht : level q 400 ≤ T) (ht' : T ≤ level q 9000) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ ∀ t : Label,
      ((E.filter fun x => label (exp T)⁻¹ (a.val x) = t).card:ℝ) ≤ exp (-1.9*T)*P.card := by
  have c := d.chart h ht ht'
  obtain ⟨E,A,he⟩ := c.grid h d.state.family (by have := d.retained h; omega)
    d.state.supply (d.limit h)
  refine ⟨E,he.sub,he.loss,fun t => ?_⟩
  have hh := c.population he h d.state.family (pair_size h.toLarge) d.state.detect t
  have hs (x) : stamps (planeZ a) T x = label (exp T)⁻¹ (a.val x) := stamp_plane T _
  simp only [hs,Fintype.card_bool,Nat.cast_ofNat] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  have h₂ : T/level q 60 ≤ T/20 := div_le_div_of_nonneg_left ((level_pos ..).le.trans ht)
    (by norm_num) (by linarith [h.tall (show (1:ℝ) ≤ 60 by norm_num)])
  linarith
end Erdos89.Scale.Physical
end
end
section
noncomputable section
open Finset Filter NumberField
open scoped Classical nonZeroDivisors
namespace Erdos89
-- Integral
def direct (u v : ℂ) (x : ℂ) := u*x + v
end Erdos89
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale.Physical
open Motion Spatial
variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}
-- LastScale
def Test (a : Coordinate P) (q : ℝ) (E : Finset ℂ) :=
  ∀ j : ℕ, level q 400 ≤ j → (j:ℝ) ≤ level q 8000 → ∀ t : Label,
    ((E.filter fun x => label (exp j)⁻¹ (a.val x) = t).card:ℝ) ≤ exp (-1.9*j)*P.card
set_option maxHeartbeats 1600000 in
theorem Data.collect (d : Data P S a q G) (h : Regime P q C) :
    ∃ E ⊆ S, ((P \ E).card:ℝ) ≤ 2*exp (-q)*P.card ∧ Test a q E := by
  let J := (range (⌊level q 8000⌋₊ + 1)).filter fun j : ℕ => level q 400 ≤ j
  have hJ (j : ℕ) : j ∈ J ↔ level q 400 ≤ j ∧ (j:ℝ) ≤ level q 8000 := by
    simp only [J,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (level_pos ..).le,and_comm]
  have h₀ : (J.card:ℝ) ≤ exp (2*q) := by
    apply le_trans (Nat.cast_le.mpr (card_filter_le ..))
    rw [card_range,Nat.cast_add,Nat.cast_one]
    apply le_trans (add_le_add (Nat.floor_le (level_pos q 8000).le) le_rfl)
    unfold level; ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [h.size] : 0 ≤ 8000*q/10000)]
    linarith [h.size]
  choose! B hb hl hc using fun j (hj : j ∈ J) => d.pop h ((hJ j).mp hj).1
    (((hJ j).mp hj).2.trans (h.level_mono (by norm_num)))
  let D := J.biUnion (fun j => S \ B j)
  let E := S \ D
  have he : E ⊆ S := sdiff_subset
  refine ⟨E,he,?_,?_⟩
  · have h₁ : (D.card:ℝ) ≤ exp (-q)*P.card := by
      apply (Nat.cast_le.mpr card_biUnion_le).trans
      rw [Nat.cast_sum]
      apply (sum_le_sum hl).trans
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]; linarith [h.size]
    have h₂ : S \ E ⊆ D := fun x hx => by
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h' => h₄ (mem_sdiff.mpr ⟨h₃,h'⟩)
    have hs := d.state.family.sub
    linarith [loss_card hs,loss_card he,loss_card (he.trans hs),d.loss,
      (Nat.cast_le.mpr (card_le_card h₂)).trans h₁]
  · intro j hj hj' t
    have hJ' := (hJ j).mpr ⟨hj,hj'⟩
    have h₂ : E ⊆ B j := by
      intro x hx
      obtain ⟨hx,hd⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h' => hd (mem_biUnion.mpr
        ⟨j,hJ',mem_sdiff.mpr ⟨hx,h'⟩⟩)
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h₂))).trans (hc j hJ' t)
end Erdos89.Scale.Physical
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale.Physical
open Motion Spatial
variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}
variable {r : ℝ}
def sh (q : ℝ) := 400*firstLevel q
set_option maxHeartbeats 1600000 in
theorem select_index (h : Large n q C) (hr : exp (-level q 8000) ≤ r)
    (hs : r < exp (-level q 410)) :
    ∃ j : ℕ, level q 400 ≤ j ∧ (j:ℝ) ≤ level q 8000 ∧ exp (sh q)*r ≤ (exp j)⁻¹ ∧
      49*exp (-1.9*j) ≤ r^(1.75:ℝ) := by
  have hp := (exp_pos _).trans_le hr
  have ha := (le_log_iff_exp_le hp).mpr hr
  have hb := (log_lt_iff_lt_exp hp).mpr hs
  have hd : 0 < sh q := by
    have := h.posq
    unfold sh firstLevel
    positivity
  have hd' : sh q ≤ level q 400 := by
    unfold sh
    linarith [h.first_small,h.level_mono (show (1:ℝ) ≤ 400 by norm_num),level_pos q 400]
  have hh := h.step (show (400:ℝ)+1 ≤ 410 by norm_num)
  have ht := h.tall (show (1:ℝ) ≤ 400 by norm_num)
  let j := ⌊-log r-sh q⌋₊
  have h₁ : (j:ℝ) ≤ -log r-sh q := Nat.floor_le (by linarith)
  have h₂ : -log r-sh q < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨j,by linarith,by linarith,?_,?_⟩
  · rw [← Real.exp_neg,← Real.log_le_iff_le_exp (by positivity),log_mul (exp_pos _).ne' hp.ne',
      log_exp]
    linarith
  · have hc : (49:ℝ) ≤ exp (level q 400) := by linarith [Real.add_one_le_exp (level q 400)]
    apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
    rw [← Real.exp_add,Real.rpow_def_of_pos hp,exp_le_exp]
    linarith
set_option maxHeartbeats 1600000 in
theorem Test.spread (hE : Test a q E) (h : Regime P q C) (hs : E ⊆ P)
    {f : ℂ → ℂ} (hf : ∀ x, a.val x = (exp (sh q)) • f x) :
    Spatial.Spread (E.image f) (P.card * spreadF q) (exp (-level q 8000)) 1.75 := by
  intro x r hr
  have hp := (exp_pos _).trans_le hr
  by_cases h₀ : exp (-level q 410) ≤ r
  · have hh : 1 ≤ spreadF q*r^(1.75:ℝ) := by
      rw [spreadF,Real.rpow_def_of_pos hp,← Real.exp_add,Real.one_le_exp_iff]
      linarith [(le_log_iff_exp_le hp).mpr h₀,h.step (show (410:ℝ)+1 ≤ 450 by norm_num),
        level_pos q 410]
    rw [mul_assoc]
    exact le_trans (Nat.cast_le.mpr ((card_filter_le ..).trans
      (card_image_le.trans (card_le_card hs)))) (le_mul_of_one_le_right (by positivity) hh)
  obtain ⟨j,hj,hj',hjr,hk⟩ := select_index h.toLarge hr (not_le.mp h₀)
  let D := E.filter fun y => ‖f y - x‖ ≤ r
  have hd : disk (E.image f) x r ⊆ D.image f := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,hz'⟩)
  let v := (exp j)⁻¹
  have ht : ((D.image (fun z => label v (a.val z))).card:ℝ) ≤ 49 := by
    apply le_trans (cells_few a.val (m:=2) (by unfold v; positivity) ?_) (by norm_num)
    intro y hy z hz
    rw [hf,hf,← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    have h₁ := (mem_filter.mp hy).2
    have h₂ := (mem_filter.mp hz).2
    have h₃ : ‖f y - f z‖ ≤ 2*r := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (f y) x (f z),norm_sub_rev x (f z)]
    push_cast
    unfold v
    linarith [mul_le_mul_of_nonneg_left h₃ (exp_pos (sh q)).le]
  have h₁ : (D.card:ℝ) ≤ 49*(exp (-1.9*j)*P.card) := by
    refine occupancy ht (by positivity) (fun y _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
        (show D ⊆ E from filter_subset ..)))).trans (hE j hj hj' _))
  apply (Nat.cast_le.mpr ((card_le_card hd).trans card_image_le)).trans
  apply h₁.trans
  have h₂ : 1 ≤ spreadF q := Real.one_le_exp (level_pos ..).le
  rw [← mul_assoc,mul_comm _ (P.card:ℝ)]
  exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₂) (by positivity))
end Erdos89.Scale.Physical
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Scale.Physical
open Motion Spatial
variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}
set_option maxHeartbeats 1600000 in
theorem initial (h : Regime P q C) (hnorm : ∃ b : Coordinate P, ∃ S, Normalized b q S ∧ b.slope = Motion.u ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (x-c)/r) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ 2*exp (-q)*P.card ∧
      ∃ d c : ℂ, d ≠ 0 ∧ (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spatial.Spread (E.image (direct d c)) (P.card * spreadF q)
          (exp (-level q 8000)) 1.75 := by
  obtain ⟨S,a,G,hS⟩ := get_data h hnorm
  obtain ⟨E,he,hl,hE⟩ := hS.collect h
  obtain ⟨d,c,hd,ha⟩ := hS.affine
  let v : ℂ := exp (sh q)
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have hf (x) : a.val x = exp (sh q) • direct (d/v) (c/v) x := by
    rw [ha,Complex.real_smul,direct]
    change _ = v * _
    field_simp
  have he' := he.trans hS.state.family.sub
  refine ⟨E,he',hl,d/v,c/v,div_ne_zero hd hv,?_,hE.spread h he' hf⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have hb : ‖a.val y‖ ≤ exp (sh q) := hS.state.family.bounded true y (he hy)
  rw [hf,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hb
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (exp_pos (sh q))
end Erdos89.Scale.Physical
end
end

open Finset Filter Erdos89 Erdos89.Scale
open scoped Classical
set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hs hn
  obtain ⟨C,hc,hC⟩ := Motion.sparse_of_pairs hs
  filter_upwards [Scale.eventually_large C (by linarith),hn] with n h h₀
  rintro P rfl hp
  apply Scale.Physical.initial (C:=C) (q:=W P.card/100) ⟨h,hp,hC⟩
  obtain ⟨S,hS,hl,r,hr,c,hb,hh⟩ := h₀ P rfl hp id Prod.fst (fun _ _ _ _ h => h)
    (by intros; dsimp; ring)
  let b : Coordinate P := {
    val := fun x => (x-c)/r
    inj := by
      intro x _ y _ he
      exact sub_left_inj.mp ((div_left_inj' (Complex.ofReal_ne_zero.mpr hr.ne')).mp he)
    slope := Motion.u
    rel := by
      intro g x hx y hy
      rw [← (Motion.mem_matchesOf.mp hx).2,← (Motion.mem_matchesOf.mp hy).2]
      unfold Motion.act
      ring }
  refine ⟨b,S,⟨hS,hl,hb,?_,?_⟩,rfl,r,hr,c,fun _ => rfl⟩
  · exact fun y hy => (hh y hy.1 hy.2).1
  intro y hy u hu G hg
  let p (g : Motion) := (g.u,g.v)
  have hi : Function.Injective p := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact congrArg₂ Motion.mk (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hG := (hh y hy.1 hy.2).2 u hu (G.image p) (by
    intro g he
    obtain ⟨m,hm,rfl⟩ := mem_image.mp he
    exact hg m hm)
  rw [sum_image hi.injOn] at hG
  exact hG
