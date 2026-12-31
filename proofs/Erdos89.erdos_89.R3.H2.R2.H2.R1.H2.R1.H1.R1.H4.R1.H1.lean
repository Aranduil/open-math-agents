import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib
/-!
大剩余特征下的两组仿射坐标。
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
theorem pop_nonneg (E : Finset Segment) (g : Motion) : 0 ≤ pop E g := Nat.cast_nonneg _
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
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ}
-- StripCut
def twist (i : Bool) (x : ℂ) := if i then conj x else x
@[simp] theorem twist_neg (i : Bool) (x : ℂ) : twist (!i) x = conj (twist i x) := by
  cases i <;> simp [twist]
@[simp] theorem twist_norm (i : Bool) (x : ℂ) : ‖twist i x‖ = ‖x‖ := by
  cases i <;> simp [twist]
theorem twist_sub (i : Bool) (x y : ℂ) : twist i (x-y) = twist i x - twist i y := by
  cases i <;> simp [twist]
theorem twist_iso (i : Bool) : Isometry (twist i) := by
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
theorem orient_mem (i : Bool) (hr : r ∈ All P) : orient i r ∈ All (pool i P) := by
  obtain ⟨hs,ht,he⟩ := mem_comparisons.mp hr
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
  refine mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨mem_union_right _ (mem_image_of_mem _ hx),
    mem_union_right _ (mem_image_of_mem _ hy),(twist_iso i).injective.ne hne⟩,
    offDiag_mono (subset_union_left) ht,((twist_iso i).dist_eq ..).trans he⟩
theorem unit_move (i : Bool) (hr : r ∈ All P) : ‖(move i r).u‖ = 1 :=
  Motion.unit (orient_mem i hr)
theorem send_fst (i : Bool) (r : Comparison) : send i (move i r) r.1.1 = r.2.1 :=
  Motion.first (orient i r)
theorem send_snd (i : Bool) (hr : r ∈ All P) : send i (move i r) r.1.2 = r.2.2 :=
  Motion.second (vec_ne_zero (mem_comparisons.mp (orient_mem i hr)).1)
theorem fst_mem (i : Bool) (hr : r ∈ All P) : r.1.1 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).1,by
    rw [send_fst]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).1⟩
theorem snd_mem (i : Bool) (hr : r ∈ All P) : r.1.2 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).2.1,by
    rw [send_snd i hr]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).2.1⟩
theorem freq_two (i : Bool) (hr : r ∈ All P) : 2 ≤ freq i P (move i r) :=
  one_lt_card.mpr ⟨_,fst_mem i hr,_,snd_mem i hr,(mem_offDiag.mp (mem_comparisons.mp hr).1).2.2⟩
end Erdos89.Spin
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
end Erdos89
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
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
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}
theorem swap_counts {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → Prop) :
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
variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}
variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}
variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
-- SwapBudget
theorem pay_count {α β γ : Type*} [DecidableEq γ] (A : Finset α) (I : Finset β)
    (f : α → γ) (p : α → β → Prop) (B C : ℝ)
    (hb : ∀ x ∈ A, B ≤ ((I.filter (p x)).card:ℝ))
    (hc : ∀ y ∈ I, ∀ T ⊆ A, Set.InjOn f T → (∀ x ∈ T, p x y) → (T.card:ℝ) ≤ C) :
    (A.image f).card * B ≤ I.card*C := by
  obtain ⟨D,hd,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=f) (A : Set α) (A.image f)
    (fun _ h => by simpa using h)
  rw [← he,card_image_iff.mpr hi,← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun _ h => hb _ (hd h)).trans
  rw [swap_counts,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => hc y hy _ (fun _ h => hd (mem_filter.mp h).1)
    (hi.mono (filter_subset ..)) (fun _ h => (mem_filter.mp h).2)
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}
variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}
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
theorem image_by (g : α → γ) (h : ((T.image f).card:ℝ) ≤ d) (hm : 0 ≤ M)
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
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Cells
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] 
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}
variable {H : ℝ}
-- Unequal
def flip (x : Comparison) := backwards (opposite x)
theorem flip_inj : Function.Injective flip := backwards_injective.comp opposite_injective
variable {S : Finset Comparison}
end Cells
end Erdos89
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
end Erdos89.Additive
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
-- TwoRoutes
def weight (P : Finset ℂ) (H : ℝ) (E : Finset Segment) := √E.card + 2*(P.card/H)
def paid (P : Finset ℂ) (H : ℝ) (E : Finset Segment) (g : Motion) :=
  if H ≤ pop E g then pop E g ^ 2 / weight P H E else 0
theorem weight_pos (hn : 0 < P.card) (hH : 0 < H) (E : Finset Segment) :
    0 < weight P H E := by unfold weight; positivity
theorem paid_nn (hn : 0 < P.card) (hH : 0 < H) (E : Finset Segment) (g : Motion) :
    0 ≤ paid P H E g := by
  unfold paid
  have := weight_pos hn hH E
  split <;> positivity
theorem paid_sum (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) (he : E ⊆ P ×ˢ P) :
    ∑ g ∈ G, paid P H E g ≤ 16*C*L P.card*E.card := by
  unfold paid
  rw [← sum_filter,← sum_div,div_le_iff₀ (weight_pos hn (by linarith : 0 < H) _)]
  apply le_trans (hC.middle_high hc hH
    (fun _ h => hg _ (mem_filter.mp h).1) he (fun _ h => (mem_filter.mp h).2))
  unfold weight
  exact le_of_eq (by ring)
def bin (D : Finset Segment) (f : Segment → ι) (i : ι) :=
  D.filter fun x => f x = i
theorem pay_total (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) (he : D ⊆ P ×ˢ P) (f : Segment → ι) :
    ∑ g ∈ G, ∑ i ∈ D.image f, paid P H (bin D f i) g ≤ 16*C*L P.card*P.card^2 := by
  rw [sum_comm]
  refine (sum_le_sum fun i hi => paid_sum hC hc hn hH hg
    (show bin D f i ⊆ P ×ˢ P from (filter_subset ..).trans he)).trans ?_
  rw [← mul_sum,← Nat.cast_sum]
  have hl := log_scale_nonneg P.card
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold bin
  rw [← card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem f hx)]
  exact (Nat.cast_le.mpr (card_le_card he)).trans_eq (by rw [card_product,Nat.cast_mul,sq])
set_option maxHeartbeats 1600000 in
theorem pay_motion (hn : 0 < P.card) (hH : 2 ≤ H) (hg : Middle P H g)
    (f : Segment → ι) {I : Finset ι} (hi : I ⊆ D.image f)
    (hw : ∑ i ∈ I, weight P H (bin D f i) ≤ δ*P.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    (∑ i ∈ I, pop (bin D f i) g)^2 ≤
      2*δ*(mass P g^2 + P.card * ∑ i ∈ D.image f, paid P H (bin D f i) g) := by
  have hp : 0 < H := by linarith
  let J := I.filter fun i => H ≤ pop (bin D f i) g
  let K := I.filter fun i => ¬H ≤ pop (bin D f i) g
  let w := fun i => weight P H (bin D f i)
  let y := fun i => paid P H (bin D f i) g
  have hw' (i) : 0 ≤ w i := (weight_pos hn hp _).le
  have hy' (i) : 0 ≤ y i := paid_nn hn hp _ _
  have hh : (∑ i ∈ J, pop (bin D f i) g)^2 ≤
      δ*P.card * ∑ i ∈ D.image f, y i := by
    have hd₀ : (∑ i ∈ J, w i) ≤ δ * P.card :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hw' _)).trans hw
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul J (fun _ _ => hw' _)
      (fun _ _ => hy' _) ?_) (mul_le_mul hd₀ (sum_le_sum_of_subset_of_nonneg
        ((filter_subset ..).trans hi) (fun _ _ _ => hy' _))
        (sum_nonneg (fun _ _ => hy' _)) (by positivity))
    intro i h
    unfold y paid w
    rw [if_pos (mem_filter.mp h).2,mul_div_cancel₀ _ (weight_pos hn hp _).ne']
  have hK : (K.card:ℝ)*H ≤ δ*mass P g := by
    have h₁ : ∑ _ ∈ K, (P.card:ℝ)/H ≤ δ*P.card := by
      refine le_trans (sum_le_sum (g:=w) ?_) ((sum_le_sum_of_subset_of_nonneg
        (show K ⊆ I from filter_subset ..) (fun _ _ _ => hw' _)).trans hw)
      intro i hi
      unfold w weight
      linarith [Real.sqrt_nonneg (↑(bin D f i).card),show (0:ℝ) ≤ P.card/H by positivity]
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hp] at h₁
    have h₂ : (K.card:ℝ) ≤ δ*H := le_of_mul_le_mul_right
      (by rwa [mul_right_comm δ] at h₁) (Nat.cast_pos.mpr hn)
    exact (mul_le_mul_of_nonneg_right h₂ hp.le).trans
      (by rw [mul_assoc,← sq]; exact mul_le_mul_of_nonneg_left hg.2.1 hd)
  have hs : (∑ i ∈ K, pop (bin D f i) g)^2 ≤ δ * mass P g^2 := by
    have h₃ : ∑ i ∈ K, pop (bin D f i) g ≤ δ*mass P g := by
      apply le_trans _ hK
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun _ h => le_of_not_ge (mem_filter.mp h).2
    apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => pop_nonneg ..) h₃ 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [← sum_filter_add_sum_filter_not I (fun i => H ≤ pop (bin D f i) g)]
  change ((∑ i ∈ J, pop (bin D f i) g) + ∑ i ∈ K, pop (bin D f i) g)^2 ≤
    2*δ*(mass P g^2+P.card * ∑ i ∈ D.image f, y i)
  linarith only [hh,hs,sq_nonneg ((∑ i ∈ J, pop (bin D f i) g) -
    ∑ i ∈ K, pop (bin D f i) g)]
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
def scale (P : Finset ℂ) (C : ℝ) := C * L P.card * P.card^3
theorem scale_nn (P : Finset ℂ) (hc : 0 ≤ C) : 0 ≤ scale P C := by
  have := log_scale_nonneg P.card
  unfold scale; positivity
def part (D : Finset Segment) (f : Segment → ι) (I : Finset ι) :=
  D.filter fun p => f p ∈ I
set_option maxHeartbeats 1600000 in
theorem part_cost (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) (he : D ⊆ P ×ˢ P)
    (f : Segment → ι) (I : Motion → Finset ι) (hi : ∀ g ∈ G, I g ⊆ D.image f)
    (hw : ∀ g ∈ G, ∑ i ∈ I g, weight P H (bin D f i) ≤ δ*P.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    ∑ g ∈ G, pop (part D f (I g)) g ^2 ≤ 64*δ*scale P C := by
  have hs := hC.second hc (fun _ h => (hg _ h).1)
    (fun _ h => (hH.trans (middle_num hH (hg _ h)).1).trans (hg _ h).2.1)
  have ht := pay_total hC hc hn hH hg he f
  calc
    _ ≤ ∑ g ∈ G, 2*δ*(mass P g^2 + P.card * ∑ i ∈ D.image f, paid P H (bin D f i) g) := by
      refine sum_le_sum fun g h => ?_
      have eq : pop (part D f (I g)) g = ∑ i ∈ I g, pop (bin D f i) g := by
        unfold pop
        rw [card_eq_sum_card_fiberwise (s:=matchesOf (part D f (I g)) g)
          (t:=I g) (f:=f) (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2),Nat.cast_sum]
        apply sum_congr rfl
        intro i hi
        congr 2
        ext p
        simp only [matchesOf,bin,part,mem_filter]
        grind
      rw [eq]
      exact pay_motion hn hH (hg _ h) f (hi _ h) (hw _ h) hd hd'
    _ = 2*δ*((∑ g ∈ G, mass P g^2) +
        P.card * ∑ g ∈ G, ∑ i ∈ D.image f, paid P H (bin D f i) g) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum]
    _ ≤ 2*δ*(16*C*P.card^3*L P.card+P.card*(16*C*L P.card*P.card^2)) := by gcongr
    _ = _ := by unfold scale; ring
def marked (A : Finset Comparison) (f : Segment → ι) (g : Motion) :=
  (A.filter fun z => ofPair z = g).image (fun z => f (left z))
set_option maxHeartbeats 1600000 in
theorem marked_cost (hC : SparseCount C) (hc : 0 ≤ C) (hn : 0 < P.card) (hH : 2 ≤ H)
    (ha : A ⊆ all P) (hg : ∀ z ∈ A, Middle P H (ofPair z)) (he : D ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D) (f : Segment → ι)
    (hw : ∀ g ∈ A.image ofPair, ∑ i ∈ marked A f g, weight P H (bin D f i) ≤ δ^2*P.card)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) : (A.card:ℝ) ≤ 32*δ*scale P C := by
  let G := A.image ofPair
  have hG (g) (h : g ∈ G) : Middle P H g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hg z hz
  have hi (g) (_ : g ∈ G) : marked A f g ⊆ D.image f := by
    intro i h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (hl z (mem_filter.mp hz).1)
  have h₀ := part_cost hC hc hn hH hG he f (marked A f) hi hw (sq_nonneg _) (by nlinarith)
  have hs := hC.second hc (fun _ h => (hG _ h).1)
    (fun _ h => (hH.trans (middle_num hH (hG _ h)).1).trans (hG _ h).2.1)
  have hm := motion_fibers (G:=G) ha (fun _ h => mem_image_of_mem _ h)
    (fun g => part D f (marked A f g)) (fun _ => P ×ˢ P)
    (fun z hz => mem_filter.mpr ⟨hl z hz,mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩,rfl⟩⟩)
    (fun _ h => (mem_matchesOf.mp (right_mem (ha h))).1)
  simp_rw [pop_full] at hm
  have hs' := scale_nn P hc
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply (pow_le_pow_left₀ (by positivity) hm 2).trans
  apply (sum_mul_sq_le_sq_mul_sq G _ _).trans
  exact (mul_le_mul h₀ hs (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
    (by unfold scale; ring)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
theorem freq_sum_le {X : Type*} {U : Finset X} {f : X → ι}
    (I : Finset α) {u : α → ι} (hi : Set.InjOn u I) :
    ∑ i ∈ I, freq U f (u i) ≤ U.card := by
  rw [← sum_image hi]
  unfold freq
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_filter_le ..)
theorem sqrt_sum_le {T : Finset α} {x y : α → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∑ i ∈ T, x i ≤ B) (ht : ∑ i ∈ T, y i ≤ R) :
    ∑ i ∈ T, √(x i*y i) ≤ √B*√R := by
  simp_rw [sqrt_mul (hx _)]
  exact (Real.sum_sqrt_mul_sqrt_le _ hx hy).trans (by gcongr)
theorem weight_sum (P : Finset ℂ) (hH : 2 ≤ H) {f : Segment → α} {I : Finset α}
    (h₀ : ∑ i ∈ I, √(freq D f i) ≤ δ^2*P.card)
    (h₁ : 2*(I.card:ℝ) ≤ δ^2*H) :
    ∑ i ∈ I, weight P H (bin D f i) ≤ (2*δ)^2*P.card := by
  have hp : 0 < H := by linarith
  have h₂ : (I.card:ℝ) * (2*(P.card/H)) ≤ δ^2 * P.card := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
  unfold weight
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  change (∑ i ∈ I, √(freq D f i)) + _ ≤ _
  linarith only [h₀,h₂,show 0 ≤ δ^2*P.card by positivity]
def aligned (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) :=
  ∀ z ∈ A, ∀ t ∈ A, ofPair z = ofPair t → (X z.1.1 = X t.1.1 ↔ Y z.2.1 = Y t.2.1)
variable {X : ℂ → ι} {Y : ℂ → κ}
theorem aligned.mono (h : aligned A X Y) {A' : Finset Comparison} (ha : A' ⊆ A) :
    aligned A' X Y := fun _ hx _ hy => h _ (ha hx) _ (ha hy)
def joint (X : ℂ → ι) (Y : ℂ → κ) (k : Segment → α) (p : Segment) :=
  ((X p.1,Y p.2),k p)
theorem marked_iff {f : Segment → α} {i : α} :
    i ∈ marked A f g ↔ ∃ z ∈ A, ofPair z = g ∧ f (left z) = i := by
  simp [marked, and_assoc]
theorem aligned.injections (h : aligned A X Y) (k : Segment → α)
    (hk : ∀ z ∈ A, ∀ t ∈ A, ofPair z = ofPair t → X z.1.1 = X t.1.1 → k (left z) = k (left t))
    (g : Motion) :
    let I := marked A (joint X Y k) g
    Set.InjOn (fun i => i.1.1) (I:Set ((ι × κ) × α)) ∧
    Set.InjOn (fun i => i.1.2) (I:Set ((ι × κ) × α)) := by
  dsimp only
  constructor <;> intro i hi j hj he <;>
    obtain ⟨z,hz,rfl,rfl⟩ := marked_iff.mp hi <;>
    obtain ⟨t,ht,ht',rfl⟩ := marked_iff.mp hj
  · exact Prod.ext (Prod.ext he ((h _ hz _ ht ht'.symm).mp he)) (hk _ hz _ ht ht'.symm he)
  · have hh := (h _ hz _ ht ht'.symm).mpr he
    exact Prod.ext (Prod.ext hh he) (hk _ hz _ ht ht'.symm hh)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
structure Regular (P : Finset ℂ) (C H : ℝ) : Prop where
  sparse : SparseCount C
  pos : 0 ≤ C
  nonempty : 0 < P.card
  size : 2 ≤ H
structure Good (P : Finset ℂ) (H : ℝ) (A : Finset Comparison) : Prop where
  all : A ⊆ Motion.all P
  mid : ∀ z ∈ A, Middle P H (ofPair z)
theorem Good.mono (h : Good P H A) {A' : Finset Comparison} (ha : A' ⊆ A) : Good P H A' :=
  ⟨ha.trans h.all,fun _ hz => h.mid _ (ha hz)⟩
theorem Good.mid_image (h : Good P H A) (g : Motion) (hg : g ∈ A.image ofPair) :
    Middle P H g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact h.mid _ hz
theorem weights_add (r : Regular P C H) {f : Segment → α} {I : Finset α}
    (h₀ : ∑ i ∈ I, √(freq D f i) ≤ δ*P.card)
    (h₁ : 2*(I.card:ℝ) ≤ δ*H) :
    ∑ i ∈ I, weight P H (bin D f i) ≤ (2*δ)*P.card := by
  have hp : 0 < H := by linarith [r.size]
  have h₂ : (I.card:ℝ) * (2*(P.card/H)) ≤ δ * P.card := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) P.card)]
  unfold weight
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  change (∑ i ∈ I, √(freq D f i)) + _ ≤ _
  linarith only [h₀,h₂]
theorem joint_le {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    (i : (ι × κ) × α) :
    freq (U ×ˢ V) (joint X Y k) i ≤ freq U X i.1.1 * freq V Y i.1.2 := by
  unfold freq
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr (card_le_card _)
  intro p hp
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
  have h₂ := mem_product.mp h₀
  subst i
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h₂.1,rfl⟩,mem_filter.mpr ⟨h₂.2,rfl⟩⟩
theorem few_rows {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
    {I : Finset ((ι × κ) × α)}
    (hu : U ⊆ P) (hv : V ⊆ P)
    (hi : Set.InjOn (fun i => i.1.1) (↑I : Set ((ι × κ) × α)))
    (hj : Set.InjOn (fun i => i.1.2) (↑I : Set ((ι × κ) × α)))
    (he : (I.card:ℝ) * B ≤ δ^2 * P.card)
    (hx : ∀ i ∈ I, freq U X i.1.1 ≤ B) (hd : 0 ≤ δ) :
    ∑ i ∈ I, √(freq (U ×ˢ V) (joint X Y k) i) ≤ δ*P.card := by
  have hs := sqrt_sum_le (T:=I) (x:=fun i => freq U X i.1.1)
    (y:=fun i => freq V Y i.1.2) (fun _ => freq_nonneg ..) (fun _ => freq_nonneg ..)
    ((sum_le_sum hx).trans ((show ∑ _ ∈ I, B = (I.card:ℝ)*B by simp).le.trans he))
    ((freq_sum_le I hj).trans (Nat.cast_le.mpr (card_le_card hv)))
  rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd,mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  exact le_trans (sum_le_sum fun _ _ => Real.sqrt_le_sqrt (joint_le _)) hs
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X : ℂ → ι} {Y : ℂ → κ}
abbrev table (X : ℂ → ι) (Y : ℂ → κ) := joint X Y (fun _ => ())
theorem aligned.table_inj (h : aligned A X Y) (g : Motion) :
    let I := marked A (table X Y) g
    Set.InjOn (fun i => i.1.1) (I:Set ((ι × κ) × Unit)) ∧
    Set.InjOn (fun i => i.1.2) (I:Set ((ι × κ) × Unit)) :=
  h.injections _ (by intros; rfl) g
structure Sides (P U V : Finset ℂ) (A : Finset Comparison) : Prop where
  src : U ⊆ P
  tgt : V ⊆ P
  inside : ∀ z ∈ A, z.1.1 ∈ U ∧ z.2.1 ∈ V
theorem Sides.mono (h : Sides P U V A) {A' : Finset Comparison} (ha : A' ⊆ A) :
    Sides P U V A' := ⟨h.src,h.tgt,fun _ hz => h.inside _ (ha hz)⟩
theorem Sides.left_mem (h : Sides P U V A) (z) (hz : z ∈ A) : left z ∈ U ×ˢ V :=
  mem_product.mpr (h.inside z hz)
theorem Sides.sub (h : Sides P U V A) : U ×ˢ V ⊆ P ×ˢ P :=
  product_subset_product h.src h.tgt
def skew (δ x y : ℝ) : Prop := x ≤ δ^4 * y ∨ y ≤ δ^4 * x
theorem skew.sqrt {x y : ℝ} (h : skew δ x y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x*y) ≤ δ^2 * (x+y) := by
  rcases h with h|h
  · apply le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h hy))
    rw [mul_assoc,← sq,show δ^4 = (δ^2)^2 by ring,← mul_pow,
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) hy)]
    gcongr
    exact le_add_of_nonneg_left hx
  · apply le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hx))
    rw [mul_comm x, mul_assoc,← sq,show δ^4 = (δ^2)^2 by ring,← mul_pow,
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) hx)]
    gcongr
    exact le_add_of_nonneg_right hy
set_option maxHeartbeats 1600000 in
theorem skew_cost (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hm : ∀ z ∈ A, skew δ (freq U X (X z.1.1)) (freq V Y (Y z.2.1)))
    (he : ∀ z ∈ A, 2*(P.card/H) ≤ δ^2 * (freq U X (X z.1.1) + freq V Y (Y z.2.1))) :
    (A.card:ℝ) ≤ 64*δ*scale P C := by
  rw [show 64*δ = 32*(2*δ) by ring]
  apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
    _ (by positivity) hd'
  intro g _
  let I := marked A (table X Y) g
  have hs := (freq_sum_le I (U:=U) (f:=X) (b.table_inj g).1).trans
    (Nat.cast_le.mpr (card_le_card s.src))
  have ht := (freq_sum_le I (U:=V) (f:=Y) (b.table_inj g).2).trans
    (Nat.cast_le.mpr (card_le_card s.tgt))
  calc
    _ ≤ ∑ i ∈ I, 2*δ^2*(freq U X i.1.1 + freq V Y i.1.2) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hi
      let j := table X Y (left z)
      have h := (Real.sqrt_le_sqrt (joint_le (U:=U) (V:=V) (X:=X) (Y:=Y)
        (k:=fun _ => ()) j)).trans ((hm z hz).sqrt (freq_nonneg ..) (freq_nonneg ..))
      change √(freq (U ×ˢ V) (table X Y) j) + _ ≤ 2*δ^2*(freq U X (X z.1.1)+freq V Y (Y z.2.1))
      rw [mul_assoc, two_mul (δ^2 * _)]
      exact add_le_add h (he _ hz)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (add_le_add hs ht) (by positivity : 0 ≤ 2*δ^2)).trans_eq
        (by ring)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
structure Route (G : Finset Motion) (U V : Finset ℂ) (X : ℂ → ι) (Y : ℂ → κ)
    (k : Segment → α) : Prop where
  equiv : ∀ g ∈ G, ∀ x ∈ U, g.act x ∈ V → ∀ y ∈ U, g.act y ∈ V →
    (X x = X y ↔ Y (g.act x) = Y (g.act y))
  fixed : ∀ g ∈ G, ∀ x ∈ U, g.act x ∈ V → ∀ y ∈ U, g.act y ∈ V →
    X x = X y → k (x,g.act x) = k (y,g.act y)
def used (U V : Finset ℂ) (f : Segment → α) (g : Motion) :=
  (matchesOf (U ×ˢ V) g).image f
theorem used_iff {f : Segment → α} {i : α} :
    i ∈ used U V f g ↔ ∃ x ∈ U, g.act x ∈ V ∧ f (x,g.act x) = i := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_matchesOf.mp hx
    dsimp at h₂
    subst y
    exact ⟨x,(mem_product.mp h₁).1,(mem_product.mp h₁).2,rfl⟩
  · rintro ⟨x,hx,hy,rfl⟩
    exact mem_image.mpr ⟨_, mem_matchesOf.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩,rfl⟩
theorem Route.injections (b : Route G U V X Y k) (hg : g ∈ G) :
    let I := used U V (joint X Y k) g
    Set.InjOn (fun i => i.1.1) (I:Set ((ι × κ) × α)) ∧
    Set.InjOn (fun i => i.1.2) (I:Set ((ι × κ) × α)) := by
  dsimp only
  constructor <;> intro i hi j hj he <;>
    obtain ⟨x,hx,hx',rfl⟩ := used_iff.mp hi <;> obtain ⟨y,hy,hy',rfl⟩ := used_iff.mp hj
  · exact Prod.ext (Prod.ext he ((b.equiv _ hg _ hx hx' _ hy hy').mp he))
      (b.fixed _ hg _ hx hx' _ hy hy' he)
  · have hh := (b.equiv _ hg _ hx hx' _ hy hy').mpr he
    exact Prod.ext (Prod.ext hh he) (b.fixed _ hg _ hx hx' _ hy hy' hh)
theorem Route.rows (b : Route G U V X Y k) (hg : g ∈ G) :
    (used U V (joint X Y k) g).card ≤ (U.image X).card := by
  rw [← card_image_iff.mpr (b.injections hg).1]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨x,hx,-,rfl⟩ := used_iff.mp hj
  exact mem_image_of_mem _ hx
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
structure EndCost (P : Finset ℂ) (C : ℝ) (A : Finset Comparison)
    (f : Comparison → Segment) (δ : ℝ) : Prop where
  pay : ∃ D : Finset Segment, (∀ z ∈ A, f z ∈ D) ∧
    ∑ g ∈ A.image ofPair, pop D g^2 ≤ 128*δ*scale P C
variable {f : Comparison → Segment} {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
theorem Good.full_cost (r : Regular P C H) (a : Good P H A)
    (h : ∀ z ∈ A, f z ∈ P ×ˢ P) : EndCost P C A f 1 := by
  refine ⟨_,h,?_⟩
  simp_rw [pop_full]
  have hs := r.sparse.second r.pos (fun _ h => (a.mid_image _ h).1)
    (fun _ h => (r.size.trans (middle_num r.size (a.mid_image _ h)).1).trans (a.mid_image _ h).2.1)
  have hp := scale_nn P r.pos
  unfold scale at *
  linarith only [hs,hp]
theorem cost_pair (r : Regular P C H) (a : Good P H A)
    (h : EndCost P C A left R) (h' : EndCost P C A right T)
    (hr : 0 ≤ R) (hd : 0 ≤ δ) (hδ : R*T ≤ δ^2) :
    (A.card:ℝ) ≤ 128*δ*scale P C := by
  obtain ⟨E,he,hs⟩ := h.pay
  obtain ⟨F,hf,ht⟩ := h'.pay
  have hb := scale_nn P r.pos
  have hm := motion_fibers (G:=A.image ofPair) a.all (fun _ h => mem_image_of_mem _ h)
    (fun _ => E) (fun _ => F) he hf
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply (pow_le_pow_left₀ (by positivity) hm 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact (mul_le_mul hs ht (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    (by linarith only [mul_le_mul_of_nonneg_right hδ (sq_nonneg (scale P C))])
theorem cost_first (r : Regular P C H) (a : Good P H A)
    (h : EndCost P C A left (δ^2)) (hd : 0 ≤ δ) :
    (A.card:ℝ) ≤ 128*δ*scale P C :=
  cost_pair r a h (a.full_cost r (fun _ hz => (mem_matchesOf.mp (right_mem (a.all hz))).1))
    (sq_nonneg _) hd (by rw [mul_one])
theorem cost_both (r : Regular P C H) (a : Good P H A)
    (h : EndCost P C A left δ) (h' : EndCost P C A right δ) (hd : 0 ≤ δ) :
    (A.card:ℝ) ≤ 128*δ*scale P C :=
  cost_pair r a h h' hd hd (by rw [sq])
end Erdos89.Local
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {f : Segment → ι} {I : Finset ι}
-- LabelAction
theorem bins_pop (hi : I ⊆ D.image f) (g : Motion) :
    ∑ i ∈ I, pop (bin D f i) g ≤ pop D g := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => pop_nonneg _ g)) ?_
  unfold pop
  rw [card_eq_sum_card_fiberwise (s:=matchesOf D g) (t:=D.image f)
    (f:=f) (fun _ h => mem_image_of_mem f (mem_filter.mp h).1),Nat.cast_sum]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card
    (fun _ h => by simpa [matchesOf,bin,and_assoc,and_left_comm,and_comm] using h))
theorem square_cell (r : Regular P C H) (hb : 1 ≤ B * H)
    (he : √(E.card) ≤ B*P.card) (g : Motion) :
    pop E g^2 ≤ 3*B*P.card * paid P H E g + H*pop E g := by
  have hp : 0 < H := by linarith [r.size]
  have hn := pop_nonneg E g
  have hh : (P.card:ℝ)/H ≤ B*P.card := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) P.card)]
  unfold paid
  split
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have h : weight P H E ≤ 3*B*P.card := by unfold weight; linarith
    nth_rw 1 [← mul_div_cancel₀ (pop E g^2) (weight_pos r.nonempty hp E).ne']
    exact mul_le_mul_of_nonneg_right h (div_nonneg (sq_nonneg _) (weight_pos r.nonempty hp E).le)
  · rw [mul_zero,zero_add,sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hn
def cells_sq (D : Finset Segment) (f : Segment → ι) (I : Finset ι) (g : Motion) :=
  ∑ i ∈ I, pop (bin D f i) g ^2
theorem cells_sq_nn (D : Finset Segment) (f : Segment → ι) (I : Finset ι) (g : Motion) :
    0 ≤ cells_sq D f I g := sum_nonneg fun _ _ => sq_nonneg _
set_option maxHeartbeats 1600000 in
theorem square_bins (r : Regular P C H) (hb : 1 ≤ B * H)
    (hd : D ⊆ P ×ˢ P) (hi : I ⊆ D.image f)
    (he : ∀ i ∈ I, √(freq D f i) ≤ B*P.card) (hg : Middle P H g) :
    cells_sq D f I g ≤ 3*B*(P.card * (∑ i ∈ D.image f, paid P H (bin D f i) g) + mass P g^2) := by
  have hp : 0 < H := by linarith [r.size]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ B*H) hp
  have hm : H ≤ B * mass P g := by
    linarith only [mul_le_mul_of_nonneg_right hb hp.le, mul_le_mul_of_nonneg_left hg.2.1 hB]
  have hl := (bins_pop hi g).trans ((pop_mono hd g).trans_eq (pop_full ..))
  unfold cells_sq
  refine le_trans (sum_le_sum fun i h => square_cell (E:=bin D f i) r hb (he _ h) g) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,mul_add,← mul_assoc]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hi
      (fun _ _ _ => paid_nn r.nonempty hp _ _)) (by positivity)
  · have ht := (mul_le_mul_of_nonneg_left hl hp.le).trans
      (mul_le_mul_of_nonneg_right hm (by unfold mass; positivity))
    linarith only [ht, mul_nonneg hB (sq_nonneg (mass P g))]
set_option maxHeartbeats 1600000 in
theorem square_total (r : Regular P C H) (hb : 1 ≤ B * H)
    (hd : D ⊆ P ×ˢ P) (I : Motion → Finset ι)
    (hG : ∀ g ∈ G, Middle P H g) (hi : ∀ g ∈ G, I g ⊆ D.image f)
    (he : ∀ g ∈ G, ∀ i ∈ I g, √(freq D f i) ≤ B*P.card) :
    ∑ g ∈ G, cells_sq D f (I g) g ≤ 96*B*scale P C := by
  have hp : 0 < H := by linarith [r.size]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ B*H) hp
  have hs := r.sparse.second r.pos (fun _ h => (hG _ h).1)
    (fun _ h => (r.size.trans (middle_num r.size (hG _ h)).1).trans (hG _ h).2.1)
  have ht := pay_total r.sparse r.pos r.nonempty r.size hG hd f
  refine (sum_le_sum fun g h => square_bins r hb hd (hi _ h) (he _ h) (hG _ h)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht
    (Nat.cast_nonneg P.card)) hs) (by positivity : 0 ≤ 3*B)).trans_eq (by unfold scale; ring)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
def groupAt (A : Finset Comparison) (g : Motion) := A.filter fun z => ofPair z = g
def patterns (A : Finset Comparison) (g : Motion) (f : Segment → ι) (k : Segment → κ) :=
  (groupAt A g).image fun z => (f (left z),k (right z))
variable {f : Segment → ι} {k : Segment → κ}
set_option maxHeartbeats 1600000 in
theorem pattern_cost (a : A ⊆ Motion.all P)
    (hl : ∀ z ∈ A, left z ∈ D) (hr : ∀ z ∈ A, right z ∈ E) (g : Motion) :
    ((groupAt A g).card:ℝ)^2 ≤ (patterns A g f k).card *
    (cells_sq D f (marked A f g) g *
      cells_sq E k ((groupAt A g).image fun z => k (right z)) g) := by
  let I := marked A f g
  let J := (groupAt A g).image fun z => k (right z)
  let F := fun z => (f (left z),k (right z))
  let M := patterns A g f k
  have h₀ : M ⊆ I ×ˢ J := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_image_of_mem (fun z => f (left z)) hz,mem_image_of_mem _ hz⟩
  have h₁ : ((groupAt A g).card:ℝ) ≤
      ∑ i ∈ M, pop (bin D f i.1) g * pop (bin E k i.2) g := by
    rw [card_eq_sum_card_fiberwise (s:=groupAt A g) (t:=M) (f:=F)
      (fun _ h => mem_image_of_mem F h),Nat.cast_sum]
    apply sum_le_sum
    intro i hi
    unfold pop
    rw [← Nat.cast_mul,← card_product]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (left z,right z))
    · intro z hz
      obtain ⟨hz₀,hz₁⟩ := mem_filter.mp hz
      obtain ⟨hz₂,rfl⟩ := mem_filter.mp hz₀
      subst i
      exact mem_product.mpr
        ⟨mem_matchesOf.mpr ⟨mem_filter.mpr ⟨hl _ hz₂,rfl⟩,(mem_matchesOf.mp (left_mem (a hz₂))).2⟩,
         mem_matchesOf.mpr ⟨mem_filter.mpr ⟨hr _ hz₂,rfl⟩,(mem_matchesOf.mp (right_mem (a hz₂))).2⟩⟩
    · intro z _ w _ he
      simp only [left,right,Prod.mk.injEq] at he
      exact Prod.ext (Prod.ext he.1.1 he.2.1) (Prod.ext he.1.2 he.2.2)
  have h₂ := sum_sq_le_sum_mul_sum_of_sq_le_mul M
    (r:=fun i => pop (bin D f i.1) g * pop (bin E k i.2) g)
    (f:=fun _ => (1:ℝ)) (g:=fun i => pop (bin D f i.1) g^2 * pop (bin E k i.2) g^2)
    (fun _ _ => zero_le_one) (fun _ _ => by positivity) (fun _ _ => by rw [one_mul,mul_pow])
  rw [sum_const,nsmul_eq_mul,mul_one] at h₂
  refine ((pow_le_pow_left₀ (by positivity) h₁ 2).trans h₂).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold cells_sq
  rw [sum_mul_sum,← sum_product']
  exact sum_le_sum_of_subset_of_nonneg h₀ (fun _ _ _ => by positivity)
set_option maxHeartbeats 1600000 in
theorem patterns_cost (r : Regular P C H) (a : Good P H A)
    (hb : 1 ≤ B * H) (hd : 0 ≤ δ)
    (hs : D ⊆ P ×ˢ P) (ht : E ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D) (hr : ∀ z ∈ A, right z ∈ E)
    (he : ∀ z ∈ A, √(freq D f (f (left z))) ≤ B*P.card)
    (he' : ∀ z ∈ A, √(freq E k (k (right z))) ≤ B*P.card)
    (hm : ∀ g ∈ A.image ofPair, ((patterns A g f k).card:ℝ) * B^2 ≤ δ^2) :
    (A.card:ℝ) ≤ 96*δ*scale P C := by
  have hp : 0 < H := by linarith [r.size]
  have hB : 0 < B := pos_of_mul_pos_left (by linarith : 0 < B*H) hp.le
  let G := A.image ofPair
  let I := marked A f
  let J := fun g => (groupAt A g).image fun z => k (right z)
  let X := fun g => cells_sq D f (I g) g
  let Y := fun g => cells_sq E k (J g) g
  have h₀ : ∑ g ∈ G, X g ≤ 96*B*scale P C := by
    apply square_total r hb hs I a.mid_image
    · intro g _ i hi
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hi
      exact mem_image_of_mem _ (hl z hz)
    · intro g _ i hi
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hi
      exact he z hz
  have h₁ : ∑ g ∈ G, Y g ≤ 96*B*scale P C := by
    apply square_total r hb ht J a.mid_image
    · intro g _ i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_image_of_mem _ (hr z (mem_filter.mp hz).1)
    · intro g _ i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact he' z (mem_filter.mp hz).1
  have hn := scale_nn P r.pos
  have h₂ : (A.card:ℝ)^2 ≤ (∑ g ∈ G, δ^2/B^2 * X g) * ∑ g ∈ G, Y g := by
    rw [card_eq_sum_card_fiberwise (s:=A) (f:=ofPair) (t:=G)
      (fun _ h => mem_image_of_mem _ h),Nat.cast_sum]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun _ _ => mul_nonneg (by positivity) (cells_sq_nn ..)) (fun _ _ => cells_sq_nn ..)
    intro g hg
    rw [mul_assoc]
    exact (pattern_cost (f:=f) (k:=k) a.all hl hr g).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity : 0 < B^2)).mpr (hm _ hg))
      (mul_nonneg (cells_sq_nn ..) (cells_sq_nn ..)))
  rw [← mul_sum] at h₂
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply h₂.trans
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by positivity)) h₁
    (sum_nonneg fun _ _ => cells_sq_nn ..) (by positivity)).trans_eq (by field_simp)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
theorem retain {β : Type*} {F : Finset β} {d : ℝ} (p : β → Prop)
    (h : ∀ B ⊆ F, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p z) ∧ (F.card:ℝ) ≤ B.card + d := by
  refine ⟨F.filter p,filter_subset ..,fun _ hz => (mem_filter.mp hz).2,?_⟩
  have hs := h (F.filter fun z => ¬p z) (filter_subset ..) fun _ hz => (mem_filter.mp hz).2
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_filter_add_card_filter_not (s:=F) p)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add le_rfl hs)
theorem retain_image {β γ : Type*} [DecidableEq γ] {F : Finset β} {d : ℝ}
    {φ : β → γ} (hi : Function.Injective φ) (p : γ → Prop)
    (h : ∀ B ⊆ F.image φ, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p (φ z)) ∧ (F.card:ℝ) ≤ B.card + d := by
  apply retain
  intro B hb hp
  rw [← card_image_of_injective B hi]
  apply h _ (image_mono _ hb)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact hp _ hy
theorem Good.back (h : Good P H A) : Good P H (A.image backwards) := by
  constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  · exact backwards_mem (h.all ht)
  · rw [backwards_motion (h.all ht)]
    exact h.mid _ ht
theorem Good.sides (h : Good P H A) : Sides P P P A :=
  ⟨Subset.rfl,Subset.rfl,fun _ hz => mem_product.mp (mem_matchesOf.mp (left_mem (h.all hz))).1⟩
def comparable (Z a b : ℝ) := a ≤ Z^4*b ∧ b ≤ Z^4*a
theorem skew_of_not_comparable {x y : ℝ} (h : ¬comparable Z x y) (hz : 0 < Z) :
    skew Z⁻¹ x y := by
  unfold skew
  rw [inv_pow]
  by_cases h₀ : x ≤ Z^4 * y
  · exact Or.inl ((le_inv_mul_iff₀ (by positivity)).mpr (le_of_not_ge fun h₁ => h ⟨h₀,h₁⟩))
  · exact Or.inr ((le_inv_mul_iff₀ (by positivity)).mpr (le_of_not_ge h₀))
theorem allowance {x y m : ℝ} (r : Regular P C H) (hz : 0 < Z)
    (he : 2*P.card*Z^2 ≤ H*m) (hm : m ≤ x+y) :
    2*(P.card/H) ≤ (Z⁻¹)^2 * (x+y) := by
  have hp : 0 < H := by linarith [r.size]
  rw [inv_pow,le_inv_mul_iff₀ (by positivity),← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [he,mul_le_mul_of_nonneg_left hm hp.le]
theorem Zsmall (hz : 2 ≤ Z) : 2*Z⁻¹ ≤ 1 := by
  have : 0 < Z := by linarith
  rwa [← div_eq_mul_inv,div_le_iff₀ this,one_mul]
variable {X : ℂ → ι} {Y : ℂ → κ}
def fit (U V : Finset ℂ) (X : ℂ → ι) (Y : ℂ → κ) (Z : ℝ) (z : Comparison) :=
  comparable Z (freq U X (X z.1.1)) (freq V Y (Y z.2.1))
theorem fit_exceptions (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y) (hz : 2 ≤ Z)
    (hm : ∀ z ∈ A, 2*P.card*Z^2 ≤ H * freq U X (X z.1.1))
    (he : ∀ z ∈ A, ¬fit U V X Y Z z) :
    (A.card:ℝ) ≤ 64*Z⁻¹*scale P C := by
  have hp : 0 < Z := by linarith
  exact skew_cost r a s b (by positivity) (Zsmall hz)
    (fun _ h => skew_of_not_comparable (he _ h) hp)
    (fun _ h => allowance r hp (hm _ h) (le_add_of_nonneg_right (freq_nonneg ..)))
theorem trim_fit (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y) (hz : 2 ≤ Z)
    (hm : ∀ z ∈ A, 2*P.card*Z^2 ≤ H * freq U X (X z.1.1)) :
    ∃ D ⊆ A, (∀ z ∈ D, fit U V X Y Z z) ∧ (A.card:ℝ) ≤ D.card + 64*Z⁻¹*scale P C :=
  retain _ fun _ h => fit_exceptions r (a.mono h) (s.mono h) (b.mono h) hz (fun _ t => hm _ (h t))
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
structure Range (P : Finset ℂ) (H R Z : ℝ) : Prop where
  base : 2 ≤ Z
  pos : 0 < R
  size : 2*R*Z^3 ≤ H
  card : 0 < P.card
def balanced (R Z n a : ℝ) : Prop := n ≤ a*(R*Z) ∧ R*a ≤ n*Z
variable {X : ℂ → ι} {Y : ℂ → κ}
theorem Range.zpos (h : Range P H R Z) : 0 < Z := by linarith [h.base]
theorem Range.alloc (h : Range P H R Z) {x : ℝ} (hx : balanced R Z P.card x) :
    2*P.card*Z^2 ≤ H * x := by
  have hr := h.pos
  have hz := h.zpos
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hx.1) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hx.1 (sq_nonneg Z),
    mul_le_mul_of_nonneg_right h.size hx']
theorem Range.transfer (h : Range P H R Z) {x y : ℝ} (hx : balanced R Z P.card x)
    (he : comparable Z x y) : balanced R (Z^5) P.card y := by
  have hr := h.pos
  have hz := h.zpos
  constructor
  · linarith only [hx.1,mul_le_mul_of_nonneg_right he.1 (by positivity : 0 ≤ R*Z)]
  · linarith only [mul_le_mul_of_nonneg_left he.2 hr.le,
      mul_le_mul_of_nonneg_right hx.2 (by positivity : 0 ≤ Z^4)]
theorem Range.cell_small (h : Range P H R Z) (h₀ : balanced R Z P.card (freq U X (X z.1.1)))
    (he : fit U V X Y Z z) :
    √(freq (U ×ˢ V) (table X Y) (table X Y (left z))) ≤ Z^5/R * P.card := by
  have hz := h.zpos
  have hr := h.pos
  have h₁ := h.transfer h₀ he
  have hx : ∀ {a}, R*a ≤ (P.card:ℝ)*Z^5 → a ≤ Z^5/R * P.card := by
    intro a ha
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith
  apply le_trans (Real.sqrt_le_sqrt (joint_le _))
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [sq]
  exact mul_le_mul (hx (h₀.2.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by linarith [h.base] : 1 ≤ Z) (by decide)) (Nat.cast_nonneg _)))) (hx h₁.2)
    (freq_nonneg ..) (by positivity)
theorem Range.bins (h : Range P H R Z) : 1 ≤ Z^5/R * H := by
  have hr := h.pos
  have hz := h.zpos
  have h₂ : R ≤ H := by
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [h.base] : 1 ≤ Z) (n:=3)) hr.le,
      h.size]
  rw [div_mul_eq_mul_div,one_le_div hr]
  exact h₂.trans (le_mul_of_one_le_left (hr.le.trans h₂)
    (one_le_pow₀ (by linarith [h.base] : 1 ≤ Z)))
set_option maxHeartbeats 1600000 in
theorem Range.thin (h : Range P H R Z)
    (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hm : ∀ z ∈ A, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ g ∈ A.image ofPair, ((marked A (table X Y) g).card:ℝ) * Z^5 ≤ R) :
    (A.card:ℝ) ≤ 64*Z⁻¹*scale P C := by
  have hr := h.pos
  have hz := h.zpos
  have hp := h.base
  rw [show 64*Z⁻¹ = 32*(2*Z⁻¹) by ring]
  apply marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid s.sub s.left_mem (table X Y)
    _ (by positivity) (Zsmall hp)
  intro g hg
  obtain ⟨i,j⟩ := b.table_inj g
  have ht := he g hg
  apply weight_sum P r.size
  · refine few_rows (B:=P.card*Z/R) s.src s.tgt i j ?_ ?_ (sq_nonneg Z⁻¹)
    · rw [← pow_mul,inv_pow,← mul_div_assoc,le_inv_mul_iff₀ (by positivity),← mul_div_assoc,
        div_le_iff₀ hr]
      norm_num
      linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) P.card)]
    · intro l hl
      obtain ⟨z,hz,-,rfl⟩ := marked_iff.mp hl
      apply (le_div_iff₀ hr).mpr
      rw [mul_comm]
      exact (hm _ hz).2
  · rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith : 1 ≤ Z) (show (2:ℕ) ≤ 5 by decide))
      (Nat.cast_nonneg (α:=ℝ) (marked A (table X Y) g).card)
    linarith [h.size, mul_le_mul_of_nonneg_left (one_le_pow₀
      (by linarith : 1 ≤ Z) (n:=3)) hr.le]
theorem Range.dense (h : Range P H R Z)
    (r : Regular P C H) (a : Good P H A)
    (s : Sides P U V A) (b : aligned A X Y)
    (hm : ∀ z ∈ A, balanced R Z P.card (freq U X (X z.1.1))) :
    ∃ D ⊆ A, (∀ z ∈ D, R ≤ ((marked A (table X Y) (ofPair z)).card:ℝ) * Z^5) ∧
      (A.card:ℝ) ≤ D.card + 64*Z⁻¹*scale P C := by
  apply retain
  intro B hb he
  apply h.thin r (a.mono hb) (s.mono hb) (b.mono hb) (fun _ hx => hm _ (hb hx))
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  have := h.zpos
  apply le_trans _ (le_of_not_ge (he z hz))
  gcongr
  exact image_mono _ (filter_subset_filter _ hb)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
theorem supported_card {β : Type*} {F : Finset β} {f : β → ι} {J : Finset ι} {N : ℝ}
    (hn : 0 < N) (hF : (F.card:ℝ) ≤ N) (hr : 0 ≤ R)
    (he : ∀ i ∈ J, N ≤ freq F f i * R) :
    (J.card:ℝ) ≤ R := by
  apply le_of_mul_le_mul_right _ hn
  have h := (freq_sum_le (U:=F) (f:=f) J (u:=id) (by exact Set.injOn_id _)).trans hF
  have hs := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,← sum_mul] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_right h hr).trans_eq (mul_comm _ _))
theorem priced_image {β γ : Type*} {F : Finset β} {i : β → ι} {keys : β → Finset γ}
    {J : Finset γ} (h : ∀ x ∈ F, keys x ⊆ J) (h₁ : ∀ x ∈ F, B ≤ ((keys x).card:ℝ))
    (h₂ : ∀ x ∈ F, ∀ y ∈ F, ∀ k ∈ keys x, k ∈ keys y → i x = i y) :
    ((F.image i).card:ℝ) * B ≤ J.card := by
  rw [← mul_one (J.card:ℝ)]
  let p := fun x k => k ∈ keys x
  apply Spatial.pay_count F J i p
  · intro x hx
    refine (h₁ _ hx).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro k hk
    exact (@mem_filter _ (p x) (fun a => Classical.propDecidable _) J k).mpr ⟨h _ hx hk,hk⟩
  · intro k _ T ht hin ho
    exact_mod_cast card_le_one.mpr (fun x hx y hy => hin hx hy
      (h₂ x (ht hx) y (ht hy) k (ho _ hx) (ho _ hy)))
variable {X : ℂ → ι} {Y : ℂ → κ}
def available (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) :=
  A.image (fun z => table X Y (left z))
theorem marked.available (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) (g : Motion) :
    marked A (table X Y) g ⊆ Local.available A X Y := image_mono _ (filter_subset ..)
set_option maxHeartbeats 1600000 in
theorem Range.support (h : Range P H R Z) (s : Sides P U V A)
    (hm : ∀ z ∈ A, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ z ∈ A, fit U V X Y Z z) :
    ((available A X Y).card:ℝ) ≤ (R*Z)*(R*Z^5) := by
  let I := A.image (fun z => X z.1.1)
  let J := A.image (fun z => Y z.2.1)
  have hr := h.pos
  have hz := h.zpos
  have hI : (I.card:ℝ) ≤ R*Z := by
    apply supported_card (f:=X) (Nat.cast_pos.mpr h.card)
      (Nat.cast_le.mpr (card_le_card s.src)) (by positivity)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (hm _ hz).1
  have hJ : (J.card:ℝ) ≤ R*Z^5 := by
    apply supported_card (f:=Y) (Nat.cast_pos.mpr h.card)
      (Nat.cast_le.mpr (card_le_card s.tgt)) (by positivity)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact (h.transfer (hm _ hz) (he _ hz)).1
  have hv : available A X Y ⊆ (I ×ˢ J) ×ˢ {()} := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hz,mem_image_of_mem _ hz⟩,
      mem_singleton_self _⟩
  apply (Nat.cast_le.mpr (card_le_card hv)).trans
  rw [card_product,card_product,card_singleton,mul_one,Nat.cast_mul]
  gcongr
def assigns (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ)
    (t : Comparison → α) : Prop :=
  ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w →
    ∀ a ∈ A, ofPair (opposite a) = ofPair (opposite z) →
    ∀ b ∈ A, ofPair (opposite b) = ofPair (opposite w) →
    X a.1.1 = X b.1.1 → Y a.2.2 = Y b.2.2 → t z = t w
set_option maxHeartbeats 1600000 in
theorem Range.keys (h : Range P H R Z)
    {F D : Finset Comparison} {t : Comparison → α}
    (s : Sides P U V D) (d : D ⊆ A.image opposite)
    (hm : ∀ z ∈ D, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ z ∈ D, fit U V X Y Z z)
    (ht : assigns A X Y t) (hf : F ⊆ A)
    (hg : ∀ z ∈ F, ∀ w ∈ F, ofPair z = ofPair w)
    (hh : ∀ z ∈ F, R ≤ ((marked D (table X Y) (ofPair (opposite z))).card:ℝ) * Z^5) :
    ((F.image t).card:ℝ) ≤ R*Z^11 := by
  have hr := h.pos
  have hz := h.zpos
  have hp : ((F.image t).card:ℝ) * (R/Z^5) ≤ (R*Z)*(R*Z^5) := by
    apply le_trans _ (h.support s hm he)
    apply priced_image (keys:=fun z => marked D (table X Y) (ofPair (opposite z)))
      (fun _ _ => marked.available ..) (fun _ hx => (div_le_iff₀ (by positivity)).mpr (hh _ hx))
    intro z h₀ w h₁ i hi hj
    obtain ⟨a,ha,h₂,rfl⟩ := marked_iff.mp hi
    obtain ⟨b,hb,h₃,h₄⟩ := marked_iff.mp hj
    obtain ⟨a',ha',rfl⟩ := mem_image.mp (d ha)
    obtain ⟨b',hb',rfl⟩ := mem_image.mp (d hb)
    exact ht _ (hf h₀) _ (hf h₁) (hg _ h₀ _ h₁) _ ha' h₂ _ hb' h₃
      (congrArg (fun i => i.1.1) h₄.symm) (congrArg (fun i => i.1.2) h₄.symm)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hp
  exact le_of_mul_le_mul_right (by linarith only [hp]) hr
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X : ℂ → ι} {Y : ℂ → κ}
structure Both (P : Finset ℂ) (H : ℝ) (A : Finset Comparison) : Prop where
  direct : Good P H A
  other : Good P H (A.image opposite)
theorem Both.mono (b : Both P H A) {F} (hf : F ⊆ A) : Both P H F :=
  ⟨b.direct.mono hf,b.other.mono (image_mono _ hf)⟩
theorem Both.flip (b : Both P H A) : Good P H (A.image Cells.flip) := by
  rw [show A.image Cells.flip = (A.image opposite).image backwards by rw [image_image]; rfl]
  exact b.other.back
structure Link (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) : Prop where
  direct : aligned A X Y
  back : aligned (A.image backwards) X Y
  other : aligned (A.image opposite) X Y
  flip : aligned (A.image Cells.flip) X Y
set_option maxHeartbeats 1600000 in
theorem Link.inj (b : Link A X Y) (ha : A ⊆ Motion.all P)
    {F : Finset Comparison} (hf : F ⊆ A)
    (hg : ∀ z ∈ F, ∀ w ∈ F, ofPair z = ofPair w) :
    (F.image (fun z => (table X Y (left z), table X Y (right z)))).card ≤
      (F.image (fun z => (X z.1.1,X z.1.2))).card := by
  apply card_le_card_of_injOn (fun i => (i.1.1.1,i.2.1.1))
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ hz
  · intro i hi j hj he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    change (X z.1.1,X z.1.2) = (X w.1.1,X w.1.2) at he
    obtain ⟨ex,ey⟩ := Prod.mk.inj he
    have h₀ := (b.direct _ (hf hz) _ (hf hw) (hg _ hz _ hw)).mp ex
    have h₁ := (b.back _ (mem_image_of_mem _ (hf hz)) _ (mem_image_of_mem _ (hf hw))
      (by rw [backwards_motion (ha (hf hz)),backwards_motion (ha (hf hw)),hg _ hz _ hw])).mp
      ey
    exact Prod.ext (Prod.ext (Prod.ext ex h₀) rfl)
      (Prod.ext (Prod.ext ey h₁) rfl)
def rare (A : Finset Comparison) (X : ℂ → ι) (t : Comparison → α) (M : ℝ) :=
  ∀ F ⊆ A, (∀ x ∈ F, ∀ y ∈ F, t x = t y) →
    ((F.image (fun z => (X z.1.1,X z.1.2))).card:ℝ) ≤ M
set_option maxHeartbeats 1600000 in
theorem Range.patterns (h : Range P H R Z) (a : Good P H A)
    {F D : Finset Comparison} {t : Comparison → α} (b : Link A X Y)
    (s : Sides P U V D) (d : D ⊆ A.image opposite)
    (hm : ∀ z ∈ D, balanced R Z P.card (freq U X (X z.1.1)))
    (he : ∀ z ∈ D, fit U V X Y Z z)
    (ht : assigns A X Y t) (hf : F ⊆ A)
    (hh : ∀ z ∈ F, R ≤ ((marked D (table X Y) (ofPair (opposite z))).card:ℝ) * Z^5)
    (hw : rare A X t (R/Z^23)) (g : Motion) :
    ((Local.patterns F g (table X Y) (table X Y)).card:ℝ) * (Z^5/R)^2 ≤ (Z⁻¹)^2 := by
  have hr := h.pos
  have hz := h.zpos
  let J := groupAt F g
  have hj : J ⊆ A := (filter_subset ..).trans hf
  have h₁ : ∀ z ∈ J, ∀ w ∈ J, ofPair z = ofPair w :=
    fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hi := h.keys s d hm he ht hj h₁ (fun _ hz => hh _ (mem_filter.mp hz).1)
  have hk := Spatial.image_by (fun z => (X z.1.1,X z.1.2)) hi (by positivity : 0 ≤ R/Z^23)
    (fun T hT => hw T (hT.trans hj))
  have hl := (Nat.cast_le.mpr (b.inj a.all hj h₁)).trans hk
  apply le_trans (mul_le_mul_of_nonneg_right hl (sq_nonneg (Z^5/R)))
  exact le_of_eq (by field_simp)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X : ℂ → ι} {Y : ℂ → κ}
theorem retain_sub {β γ : Type*} [DecidableEq γ] {F : Finset β} {J : Finset γ} {d : ℝ}
    {φ : β → γ} (hi : Function.Injective φ) (hj : J ⊆ F.image φ)
    (hb : ((F.image φ).card:ℝ) ≤ J.card + d) :
    ∃ T ⊆ F, (∀ z ∈ T, φ z ∈ J) ∧ (F.card:ℝ) ≤ T.card + d := by
  refine ⟨F.filter fun x => φ x ∈ J,filter_subset ..,fun _ hz => (mem_filter.mp hz).2,?_⟩
  rw [← card_image_of_injective F hi]
  apply hb.trans
  rw [← card_image_of_injective _ hi]
  gcongr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hj hy)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
set_option maxHeartbeats 1600000 in
theorem Range.rare_cost (h : Range P H R Z) (r : Regular P C H)
    (a : Both P H A) (b : Link A X Y)
    (hl : ∀ z ∈ A, balanced R Z P.card (freq P X (X z.1.1)))
    (hr : ∀ z ∈ A, balanced R Z P.card (freq P X (X z.1.2)))
    {t : Comparison → α} (ht : assigns A X Y t) (hw : rare A X t (R/Z^23)) :
    (A.card:ℝ) ≤ 352*Z⁻¹*scale P C := by
  have hz := h.zpos
  obtain ⟨D,hd,he,h₀⟩ := trim_fit r a.other a.other.sides b.other h.base
    (fun z hz => by
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact h.alloc (hl w hw))
  have hm : ∀ z ∈ D, balanced R Z P.card (freq P X (X z.1.1)) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (hd hz)
    exact hl w hw
  obtain ⟨J,hj,hh,h₁⟩ := h.dense r (a.other.mono hd) (a.other.sides.mono hd) (b.other.mono hd) hm
  obtain ⟨T,hT,ht',h₂⟩ := retain_sub opposite_injective (hj.trans hd) (h₀.trans ((add_le_add h₁ le_rfl).trans_eq (add_assoc ..)))
  obtain ⟨E,hE,h₃,h₄⟩ := trim_fit r (a.direct.mono hT) (a.direct.sides.mono hT)
    (b.direct.mono hT) h.base (fun _ hx => h.alloc (hl _ (hT hx)))
  have ha := a.direct.mono (hE.trans hT)
  obtain ⟨F,hF,h₅,h₆⟩ := retain_image (F:=E) backwards_injective (fit P P X Y Z)
    (d:=64*Z⁻¹*scale P C) fun _ hs =>
      fit_exceptions r (ha.back.mono hs) (ha.back.sides.mono hs)
        (b.back.mono (hs.trans (image_mono _ (hE.trans hT)))) h.base (by
          intro z hz
          obtain ⟨w,hw,rfl⟩ := mem_image.mp (hs hz)
          exact h.alloc (hr _ (hT (hE hw))))
  have hf := hF.trans (hE.trans hT)
  have h₇ : (F.card:ℝ) ≤ 96*Z⁻¹*scale P C := by
    have h₈ := (ha.mono hF).sides
    apply patterns_cost (f:=table X Y) (k:=table X Y) r (ha.mono hF) h.bins (by positivity)
      h₈.sub h₈.sub h₈.left_mem (fun _ hx =>
        (mem_matchesOf.mp (right_mem (a.direct.all (hf hx)))).1)
    · exact fun _ hx => h.cell_small (hl _ (hf hx)) (h₃ _ (hF hx))
    · exact fun z hx => h.cell_small (z:=backwards z) (hr _ (hf hx)) (h₅ _ hx)
    · exact fun g _ => h.patterns a.direct b (a.other.sides.mono hd) hd hm he ht hf
        (fun _ hx => hh _ (ht' _ (hE (hF hx)))) hw g
  linarith only [h₂,h₄,h₆,h₇]
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable [AddCommGroup ι] {X Y : ℂ → ι}
structure Affine (A : Finset Comparison) (X Y : ℂ → ι) where
  linear : Motion → ι ≃+ ι
  shift : Motion → ι
  first : ∀ z ∈ A, Y z.2.1 = linear (ofPair z) (X z.1.1) + shift (ofPair z)
  last : ∀ z ∈ A, Y z.2.2 = linear (ofPair z) (X z.1.2) + shift (ofPair z)
  across : ∀ z ∈ A, Y z.2.2 = -linear (ofPair z) (X z.1.1) + shift (ofPair (opposite z))
  cross : ∀ z ∈ A, Y z.2.1 = -linear (ofPair z) (X z.1.2) + shift (ofPair (opposite z))
  same : ∀ z ∈ A, ∀ w ∈ A, ofPair (opposite z) = ofPair (opposite w) →
    linear (ofPair z) = linear (ofPair w)
set_option maxHeartbeats 1600000 in
theorem Affine.link (a : Affine A X Y) (h : A ⊆ Motion.all P) : Link A X Y := by
  constructor
  · intro z hz w hw he
    rw [a.first _ hz,a.first _ hw,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rw [backwards_motion (h hx),backwards_motion (h hy)] at he
    change X x.1.2 = X y.1.2 ↔ Y x.2.2 = Y y.2.2
    rw [a.last _ hx,a.last _ hy,he,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    change X x.1.1 = X y.1.1 ↔ Y x.2.2 = Y y.2.2
    rw [a.across _ hx,a.across _ hy,a.same _ hx _ hy he,he,add_left_inj,
      neg_inj,EmbeddingLike.apply_eq_iff_eq]
  · intro z hz w hw he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rw [Cells.flip,Cells.flip,backwards_motion (opposite_mem (h hx)),
      backwards_motion (opposite_mem (h hy))] at he
    change X x.1.2 = X y.1.2 ↔ Y x.2.1 = Y y.2.1
    rw [a.cross _ hx,a.cross _ hy,a.same _ hx _ hy he,he,add_left_inj,
      neg_inj,EmbeddingLike.apply_eq_iff_eq]
def sumLabel (X : ℂ → ι) (z : Comparison) := X z.1.1 + X z.1.2
theorem Affine.sum (a : Affine A X Y) (hz : z ∈ A) :
    a.linear (ofPair z) (sumLabel X z) =
      a.shift (ofPair (opposite z)) - a.shift (ofPair z) := by
  unfold sumLabel
  rw [map_add]
  have h := (a.first _ hz).symm.trans (a.cross _ hz)
  linear_combination (norm:=abel) h
theorem Affine.assigned (a : Affine A X Y) : assigns A X Y (sumLabel X) := by
  intro z hz w hw he u hu hu' v hv hv' hx hy
  rw [a.across _ hu,a.across _ hv,a.same _ hu _ hz hu',a.same _ hv _ hw hv',hu',hv',he,hx,
    add_right_inj] at hy
  apply (a.linear (ofPair z)).injective
  rw [a.sum hz,he,a.sum hw,hy]
def popular (D E : Finset ι) (M : ℝ) :=
  (D + E).filter fun t => M ≤ freq (D ×ˢ E) (fun p => p.1+p.2) t
theorem rare_of_avoids {D E : Finset ι} {M : ℝ}
    (hx : ∀ z ∈ A, X z.1.1 ∈ D) (hy : ∀ z ∈ A, X z.1.2 ∈ E)
    (ht : ∀ z ∈ A, sumLabel X z ∉ popular D E M) (hm : 0 ≤ M) :
    rare A X (sumLabel X) M := by
  intro F hf h
  rcases F.eq_empty_or_nonempty with hF|⟨z,hz⟩
  · simpa [hF]
  have hh : freq (D ×ˢ E) (fun p => p.1+p.2) (sumLabel X z) ≤ M :=
    le_of_not_ge fun he => ht _ (hf hz) (mem_filter.mpr ⟨add_mem_add (hx _ (hf hz))
      (hy _ (hf hz)),he⟩)
  apply le_trans _ hh
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hx _ (hf hw),hy _ (hf hw)⟩,h _ hw _ hz⟩
end Erdos89.Local
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
-- PopulationBand
inductive Tiled : Finset Segment → ℝ → Prop where
  | rect (U V : Finset ℂ) : Tiled (U ×ˢ V) 1
  | empty : Tiled ∅ 0
  | join {D E : Finset Segment} {x y : ℝ} :
      Tiled D x → Tiled E y → Disjoint D E → Tiled (D ∪ E) (x+y)
  | mono {D : Finset Segment} {x y : ℝ} : Tiled D x → x ≤ y → Tiled D y
variable {M K Q W d J : ℝ} {I : Finset ι} {F : ι → Finset Segment}
theorem Tiled.biUnion (ho : (I:Set ι).PairwiseDisjoint F)
    (h : ∀ i ∈ I, Tiled (F i) K) : Tiled (I.biUnion F) (I.card*K) := by
  induction I using Finset.induction_on with
  | empty => simpa using Tiled.empty
  | @insert i I hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply Tiled.join (h i (mem_insert_self ..))
      (ih (fun _ hx _ hy => ho (mem_insert_of_mem hx) (mem_insert_of_mem hy)) (fun _ hx => h _ (mem_insert_of_mem hx)))
    rw [disjoint_biUnion_right]
    exact fun j hj => ho (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
theorem Tiled.by_first (X : ℂ → ι) (p : ι → ℂ → Prop) :
    Tiled ((U ×ˢ V).filter fun t => p (X t.1) t.2) (U.image X).card := by
  let F := fun i => (U.filter fun u => X u = i) ×ˢ V.filter (p i)
  have ho : (U.image X : Set ι).PairwiseDisjoint F := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro t ht ht'
    exact hij (((mem_filter.mp (mem_product.mp ht).1).2).symm.trans
      (mem_filter.mp (mem_product.mp ht').1).2)
  have he : ((U ×ˢ V).filter fun t => p (X t.1) t.2) = (U.image X).biUnion F := by
    ext t
    simp only [F,mem_filter,mem_product,mem_biUnion]
    exact ⟨fun h => ⟨_,mem_image_of_mem _ h.1.1,⟨h.1.1,rfl⟩,h.1.2,h.2⟩,
      by rintro ⟨i,-,⟨hx,rfl⟩,hy,hp⟩; exact ⟨⟨hx,hy⟩,hp⟩⟩
  rw [he]
  simpa only [mul_one] using Tiled.biUnion ho (fun _ _ => Tiled.rect _ _)
def Many (P : Finset ℂ) (H d : ℝ) (D E : Finset Segment) :=
  ∃ A : Finset Comparison, Both P H A ∧ (∀ z ∈ A, z.1 ∈ D) ∧
    (∀ z ∈ A, z.2 ∈ E) ∧ d < A.card
def RectLaw (P : Finset ℂ) (H K W d : ℝ) : Prop :=
  ∀ D ⊆ P ×ˢ P, Tiled D K → (P.card:ℝ)^2 ≤ W * D.card → Many P H d D D
def Tests (P : Finset ℂ) (H K Q d : ℝ) (D : Finset Segment)
    (I : Finset ι) (F : ι → Finset Segment) :=
  ∀ E ⊆ D, Tiled E K → (D.card:ℝ) ≤ Q * E.card → ∃ j ∈ I, Many P H d E (F j)
theorem Both.target (b : Both P H A) {E F : Finset Segment}
    (hs : ∀ z ∈ A, z.1 ∈ E) (ht : ∀ z ∈ A, z.2 ∈ F)
    (h : ¬Many P H d E F) : (A.card:ℝ) ≤ d :=
  le_of_not_gt fun he => h ⟨A,b,hs,ht,he⟩
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {M K Q W d J : ℝ} {I : Finset ι} {F F' : ι → Finset Segment}
theorem cover_cost {β : Type*} {T : Finset β}
    (p : ι → β → Prop) (hi : ∀ x ∈ T, ∃ i ∈ I, p i x)
    (he : ∀ i ∈ I, ∀ E ⊆ T, (∀ x ∈ E, p i x) → (E.card:ℝ) ≤ d) :
    (T.card:ℝ) ≤ I.card * d := by
  let G i := T.filter (p i)
  have hs : T ⊆ I.biUnion G := by
    intro x hx
    obtain ⟨i,hj,hk⟩ := hi x hx
    exact mem_biUnion.mpr ⟨i,hj,mem_filter.mpr ⟨hx,hk⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i h => he i h _ (filter_subset ..) (fun _ ht => (mem_filter.mp ht).2)
theorem Many.localize (h : Many P H M (I.biUnion F) (I.biUnion F'))
    (hm : (I.card:ℝ)^2 * d ≤ M) :
    ∃ i ∈ I, ∃ j ∈ I, Many P H d (F i) (F' j) := by
  obtain ⟨A,a,hs,ht,ha⟩ := h
  by_contra! h
  apply ha.not_ge
  apply le_trans _ hm
  rw [sq,mul_assoc]
  apply cover_cost (fun i z => z.1 ∈ F i) (fun _ hz => mem_biUnion.mp (hs _ hz))
  intro i hi B hb he
  apply cover_cost (fun j z => z.2 ∈ F' j) (fun _ hz => mem_biUnion.mp (ht _ (hb hz)))
  intro j hj E hE h'
  exact (a.mono (hE.trans hb)).target (fun _ hz => he _ (hE hz)) h' (h _ hi _ hj)
set_option maxHeartbeats 1600000 in
theorem RectLaw.select (l : RectLaw P H K W M)
    (ho : (I:Set ι).PairwiseDisjoint F)
    (hu : ∀ i ∈ I, F i ⊆ P ×ˢ P)
    (hd : 0 ≤ d) (hk : 0 ≤ J) (hw : 0 ≤ W) (hq : 0 < Q)
    (h₁ : (I.card:ℝ)^2 * d ≤ M) (h₂ : (I.card:ℝ)*J ≤ K)
    (hm : 0 ≤ B)
    (h₃ : (P.card:ℝ)^2 * Q ≤ W * (∑ i ∈ I, ((F i).card:ℝ)) - W*I.card*B) :
    ∃ i ∈ I, B ≤ (F i).card ∧ Tests P H J Q d (F i) I F := by
  by_contra! h
  have h₀ : ∀ i ∈ I, ∃ E ⊆ F i, Tiled E J ∧ (↑(F i).card:ℝ) ≤ Q * E.card+B ∧
      ∀ j ∈ I, ¬Many P H d E (F j) := by
    intro i hi
    by_cases hb : B ≤ (F i).card
    · have hh := h i hi hb
      unfold Tests at hh
      push Not at hh
      obtain ⟨E,hE,ht,he,hj⟩ := hh
      exact ⟨E,hE,ht,he.trans (le_add_of_nonneg_right hm),hj⟩
    · refine ⟨∅,empty_subset _,Tiled.empty.mono hk,by simpa using (le_of_not_ge hb),?_⟩
      rintro j _ ⟨A,-,he,-,hA⟩
      have := eq_empty_of_forall_notMem (s:=A) fun z hz => notMem_empty _ (he z hz)
      rw [this,card_empty,Nat.cast_zero] at hA
      exact hd.not_gt hA
  choose! E he ht ha hj using h₀
  have ho' : (I:Set ι).PairwiseDisjoint E := ho.mono_on fun _ hi => he _ hi
  have hs : I.biUnion E ⊆ P ×ˢ P :=
    biUnion_subset.mpr fun _ hi => (he _ hi).trans (hu _ hi)
  have hx := l _ hs ((Tiled.biUnion ho' ht).mono h₂)
  have ha' := sum_le_sum ha
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at ha'
  have hf : (P.card:ℝ)^2 ≤ W*(I.biUnion E).card := by
    rw [card_biUnion ho',Nat.cast_sum]
    exact le_of_mul_le_mul_right (by linarith only [h₃,mul_le_mul_of_nonneg_left ha' hw]) hq
  have hl : Many P H M (I.biUnion E) (I.biUnion F) := by
    obtain ⟨A,a,hu,hv,hA⟩ := hx hf
    exact ⟨A,a,hu,fun _ hz => biUnion_mono he (hv _ hz),hA⟩
  obtain ⟨i,hi,j,hj',hij⟩ := hl.localize h₁
  exact hj i hi j hj' hij
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {M K Q W d J : ℝ}
theorem Regular.trim (r : Regular P C H) (ha : A ⊆ Motion.all P) :
    ∃ B ⊆ A, Both P H B ∧ (A.card:ℝ) ≤ B.card + 128*C*P.card^3*log H := by
  obtain ⟨F,hf,hf',hf''⟩ := retain (F:=A) (fun z => Middle P H (ofPair z))
    (d:=64*C*P.card^3*log H) fun _ h => r.sparse.outside r.pos r.size (h.trans ha)
  obtain ⟨B,hb,hb',hb''⟩ := retain_image (F:=F) opposite_injective
    (fun z => Middle P H (ofPair z)) (d:=64*C*P.card^3*log H)
    (fun _ h => r.sparse.outside r.pos r.size
      (fun _ hz => by obtain ⟨z,hz',rfl⟩ := mem_image.mp (h hz); exact opposite_mem (ha (hf hz'))))
  refine ⟨B,hb.trans hf,⟨⟨(hb.trans hf).trans ha,fun _ h => hf' _ (hb h)⟩,?_⟩,
    by linarith only [hf'',hb'']⟩
  constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  · exact opposite_mem (ha (hf (hb ht)))
  · exact hb' _ ht
def Inner (P : Finset ℂ) (D : Finset Segment) := D ∩ P.offDiag
theorem many_of_bound (r : Regular P C H)
    (h : d + 128*C*P.card^3*log H < (comparisons (Inner P D) lengthOf).card) :
    Many P H d D D := by
  obtain ⟨A,ha,hb,hs⟩ := r.trim (comparisons_mono (inter_subset_right (s₁:=D) (s₂:=P.offDiag)) _)
  exact ⟨A,hb,fun _ hz => (mem_inter.mp (mem_comparisons.mp (ha hz)).1).1,
    fun _ hz => (mem_inter.mp (mem_comparisons.mp (ha hz)).2.1).1,by unfold Inner at h; linarith⟩
theorem card_inner (hs : D ⊆ P ×ˢ P) :
    (D.card:ℝ) ≤ (Inner P D).card + P.card := by
  have hh : D \ P.offDiag ⊆ P.diag := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (hs hp)
    exact mem_diag.mpr ⟨hx,by_contra fun he => hn (mem_offDiag.mpr ⟨hx,hy,he⟩)⟩
  have h := card_le_card hh
  rw [diag_card] at h
  unfold Inner
  have he := card_sdiff_add_card_inter D P.offDiag
  exact_mod_cast (show D.card ≤ (D ∩ P.offDiag).card + P.card by omega)
set_option maxHeartbeats 1600000 in
theorem rectangle_cs (hn : 0 < P.card) (hp : ratio P ≤ 1)
    (hs : D ⊆ P ×ˢ P) (hw : 0 ≤ W)
    (ha : (P.card:ℝ)^2 ≤ W * D.card) (hb : 2*W ≤ P.card) :
    (P.card:ℝ)^3 * √(L P.card) ≤ 4*W^2*(comparisons (Inner P D) lengthOf).card := by
  have h₀ : (P.card:ℝ)^2 ≤ 2*W*(Inner P D).card := by
    linarith only [ha,mul_le_mul_of_nonneg_left (card_inner hs) hw,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) P.card)]
  have h₁ := comparisons_cs (S:=Inner P D) (f:=lengthOf) (B:=distanceSet P)
    fun p h => mem_image_of_mem _ (mem_inter.mp h).2
  have h₂ : ((Inner P D).card:ℝ)^2 ≤
      distinctDistances P * (comparisons (Inner P D) lengthOf).card := by exact_mod_cast h₁
  unfold ratio at hp
  rw [div_le_iff₀ (by positivity),one_mul] at hp
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h₀ 2) (sqrt_nonneg (L P.card))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ W^2*√(L P.card)),
    mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ W^2*(comparisons (Inner P D) lengthOf).card)]
theorem Regular.first (r : Regular P C H) (hp : ratio P ≤ 1)
    (hw : 0 ≤ W) (hb : 2*W ≤ P.card)
    (he : 4*W^2*(d+128*C*P.card^3*log H) < (P.card:ℝ)^3 * √(L P.card)) :
    RectLaw P H K W d := by
  intro D hs _ ha
  apply many_of_bound r
  exact lt_of_mul_lt_mul_left (he.trans_le (rectangle_cs r.nonempty hp hs hw ha hb)) (by positivity)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X : ℂ → ι} {Y : ℂ → κ} {x y t v d : ℝ}
def shield (P : Finset ℂ) (H Z x y : ℝ) :=
  2*P.card*Z^2 ≤ H*(x+y) → comparable Z x y
def near (P : Finset ℂ) (H Z x y : ℝ) :=
  2*P.card*Z^6 ≤ H*x → x ≤ Z^8 * y
theorem shield.near (r : Regular P C H) (hz : 2 ≤ Z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (h : shield P H Z x t) (h' : shield P H Z y t) : near P H Z x y := by
  have hp : 0 < Z := by linarith
  have hh : 0 < H := by linarith [r.size]
  intro ha
  have h₁ := (h (by
    linarith only [ha,mul_nonneg hh.le ht,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ Z) (show (2:ℕ) ≤ 6 by decide))
        (Nat.cast_nonneg (α:=ℝ) P.card)])).1
  have h₂ := (h' (by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < Z^4)
    linarith only [ha,mul_le_mul_of_nonneg_left h₁ hh.le,
      mul_nonneg (by positivity : 0 ≤ Z^4 * H) hy])).2
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ Z^4)]
def protect (P : Finset ℂ) (H Z : ℝ) (X : ℂ → ι) (Y : ℂ → κ) (z : Comparison) :=
  shield P H Z (freq P X (X z.1.1)) (freq P Y (Y z.2.1))
theorem protection_cost (r : Regular P C H) (a : Good P H A)
    (b : aligned A X Y) (hz : 2 ≤ Z)
    (he : ∀ z ∈ A, ¬protect P H Z X Y z) :
    (A.card:ℝ) ≤ 64*Z⁻¹*scale P C := by
  have hp : 0 < Z := by linarith
  apply skew_cost r a a.sides b (by positivity) (Zsmall hz)
  · exact fun _ hx => skew_of_not_comparable (fun h => he _ hx (fun _ => h)) hp
  · intro z hx
    apply allowance r hp _ le_rfl
    exact of_not_not fun h => he _ hx fun hc => False.elim (h hc)
def close (P : Finset ℂ) (H Z : ℝ) (X : ℂ → ι) (p : Segment) :=
  near P H Z (freq P X (X p.1)) (freq P X (X p.2)) ∧
  near P H Z (freq P X (X p.2)) (freq P X (X p.1))
theorem some_close (r : Regular P C H) (a : Both P H A) (b : Link A X Y)
    (hz : 2 ≤ Z) (h : 128*Z⁻¹*scale P C < A.card) :
    ∃ z ∈ A, close P H Z X z.1 := by
  obtain ⟨F,hF,he,h₀⟩ := retain (protect P H Z X Y) (F:=A)
    (d:=64*Z⁻¹*scale P C) fun _ hs =>
      protection_cost r (a.direct.mono hs) (b.direct.mono hs) hz
  obtain ⟨B,hB,hf,h₁⟩ := retain_image
    (F:=F) Cells.flip_inj (protect P H Z X Y)
    (d:=64*Z⁻¹*scale P C) fun _ hs => protection_cost r
      (a.flip.mono (hs.trans (image_mono _ hF))) (b.flip.mono (hs.trans (image_mono _ hF))) hz
  have hp : 0 < (B.card:ℝ) := by linarith only [h,h₀,h₁]
  obtain ⟨z,hz'⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨z,hF (hB hz'),shield.near r hz (freq_nonneg ..) (freq_nonneg ..) (freq_nonneg ..)
    (he _ (hB hz')) (hf _ hz'),shield.near r hz (freq_nonneg ..) (freq_nonneg ..)
      (freq_nonneg ..) (hf _ hz') (he _ (hB hz'))⟩
variable {K Q : ℝ} {I : Finset α} {F : α → Finset Segment}
def AlignedOn (P : Finset ℂ) (H : ℝ) (D : Finset Segment) (X : ℂ → ι)
    (I : Finset α) (F : α → Finset Segment) :=
  ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ D) →
    (∀ z ∈ A, z.2 ∈ F i) → ∃ Y : ℂ → ι, Link A X Y
theorem Tests.near (r : Regular P C H) (test : Tests P H K Q d D I F)
    (hb : AlignedOn P H D X I F) (hz : 2 ≤ Z) (h : 128*Z⁻¹*scale P C ≤ d)
    (he : E ⊆ D) (ht : Tiled E K) (ha : (D.card:ℝ) ≤ Q * E.card) :
    ∃ p ∈ E, close P H Z X p := by
  obtain ⟨i,hi,A,a,hl,hr,h₀⟩ := test E he ht ha
  obtain ⟨Y,b⟩ := hb i hi A a (fun _ hx => he (hl _ hx)) hr
  obtain ⟨z,hz,hc⟩ := some_close r a b hz (h.trans_lt h₀)
  exact ⟨_,hl _ hz,hc⟩
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {K Q M d x : ℝ} {f : ι → ℝ} {I J : Finset ι}
structure Median (I : Finset ι) (f : ι → ℝ) (x : ℝ) : Prop where
  value : x ∈ I.image f
  below : (I.card:ℝ) ≤ 2*((I.filter fun i => f i ≤ x).card:ℝ)
  above : (I.card:ℝ) ≤ 2*((I.filter fun i => x ≤ f i).card:ℝ)
set_option maxHeartbeats 1600000 in
theorem exists_median (hi : I.Nonempty) (f : ι → ℝ) : ∃ x, Median I f x := by
  let T := I.filter fun i => (I.card:ℝ) ≤ 2*((I.filter fun j => f i ≤ f j).card:ℝ)
  have ht : T.Nonempty := by
    obtain ⟨a,ha,h⟩ := I.exists_min_image f hi
    exact ⟨a,mem_filter.mpr ⟨ha,by rw [filter_true_of_mem h]; linarith [Nat.cast_nonneg (α:=ℝ) I.card]⟩⟩
  obtain ⟨a,ha,h⟩ := T.exists_max_image f ht
  refine ⟨f a,mem_image_of_mem _ (mem_filter.mp ha).1,?_,(mem_filter.mp ha).2⟩
  by_contra! h'
  let J := I.filter fun i => ¬f i ≤ f a
  have hj : (I.card:ℝ) < 2*(J.card:ℝ) := by
    have he := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=I) fun i => f i ≤ f a)
    rw [Nat.cast_add] at he
    unfold J
    linarith
  have hp : 0 < (J.card:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) I.card]
  obtain ⟨b,hb,h₀⟩ := J.exists_min_image f (card_pos.mp (Nat.cast_pos.mp hp))
  apply (mem_filter.mp hb).2
  apply h
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp hb).1,hj.le.trans ?_⟩
  gcongr
  exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,h₀ _ hj⟩
def Few (I : Finset ι) (Q M : ℝ) (p : ι → Prop) :=
  ∀ J ⊆ I, (∀ i ∈ J, p i) → Q*J.card ≤ M*I.card
def Most (I : Finset ι) (Q M : ℝ) (p : ι → Prop) :=
  Few I Q M (fun i => ¬p i)
variable {p₁ p₂ : ι → Prop}
theorem Few.mono (h : Few I Q M p₁) (he : ∀ i ∈ I, p₂ i → p₁ i) : Few I Q M p₂ :=
  fun J hj ht => h J hj fun i hi => he i (hj hi) (ht i hi)
theorem Most.mono (h : Most I Q M p₁) (he : ∀ i ∈ I, p₁ i → p₂ i) : Most I Q M p₂ :=
  Few.mono h fun i hi hn h => hn (he _ hi h)
theorem Few.union (h : Few I Q M p₁) (h' : Few I Q K p₂) :
    Few I Q (M+K) (fun i => p₁ i ∨ p₂ i) := by
  intro J hj h₀
  have ha := h _ ((filter_subset p₁ J).trans hj) fun _ hx => (mem_filter.mp hx).2
  have hb := h' _ ((filter_subset (fun i => ¬p₁ i) J).trans hj)
    fun _ hx => (h₀ _ (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
  rw [← card_filter_add_card_filter_not (s:=J) p₁,Nat.cast_add,mul_add,add_mul]
  exact add_le_add ha hb
theorem Most.inter (h : Most I Q M p₁) (h' : Most I Q K p₂) :
    Most I Q (M+K) (fun i => p₁ i ∧ p₂ i) :=
  (Few.union h h').mono fun _ _ hn => or_iff_not_imp_left.mpr fun he h' => hn ⟨of_not_not he,h'⟩
theorem Most.size (h : Most I Q M p₁) [DecidablePred p₁] :
    (Q-M) * I.card ≤ Q*(I.filter p₁).card := by
  have hb := h _ (filter_subset (fun i => ¬p₁ i) I) fun _ hx => (mem_filter.mp hx).2
  have hh := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=I) p₁)
  rw [Nat.cast_add] at hh
  linarith only [hb,congrArg (Q * ·) hh]
theorem Most.half (h : Most I Q M p₁) [DecidablePred p₁] (hq : 0 < Q) (he : 2*M ≤ Q) :
    (I.card:ℝ) ≤ 2*((I.filter p₁).card:ℝ) :=
  le_of_mul_le_mul_left (by linarith only [h.size,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) I.card)]) hq
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {f : ℂ → ℝ} {K Q d x v y : ℝ} {X : ℂ → ι} {I : Finset α} {F : α → Finset Segment}
def hits (P U V : Finset ℂ) (H Z Q : ℝ) (f : ℂ → ℝ) :=
  ∀ E ⊆ U, (U.card:ℝ) ≤ Q*E.card →
    ∀ T ⊆ V, (V.card:ℝ) ≤ Q*T.card →
    ∃ u ∈ E, ∃ v ∈ T, near P H Z (f u) (f v) ∧ near P H Z (f v) (f u)
def loads (P : Finset ℂ) (X : ℂ → ι) (x : ℂ) := freq P X (X x)
theorem Tests.hits (r : Regular P C H) (test : Tests P H K (Q^2) d (U ×ˢ V) I F)
    (hb : AlignedOn P H (U ×ˢ V) X I F) (hz : 2 ≤ Z) (h : 128*Z⁻¹*scale P C ≤ d)
    (hk : 1 ≤ K) (hq : 0 ≤ Q) :
    Local.hits P U V H Z Q (loads P X) := by
  intro E he he' T ht ht'
  have ha : ((U ×ˢ V).card:ℝ) ≤ Q^2*(E ×ˢ T).card := by
    simp only [card_product,Nat.cast_mul]
    exact (mul_le_mul he' ht' (by positivity) (by positivity)).trans_eq (by ring)
  obtain ⟨⟨x,y⟩,hp,hc⟩ := test.near r hb hz h (product_subset_product he ht)
    ((Tiled.rect E T).mono hk) ha
  exact ⟨x,(mem_product.mp hp).1,y,(mem_product.mp hp).2,hc⟩
theorem hits.symm (h : hits P U V H Z Q f) : hits P V U H Z Q f := by
  intro E he he' T ht ht'
  obtain ⟨x,hx,y,hy,h₀,h₁⟩ := h T ht ht' E he he'
  exact ⟨y,hy,x,hx,h₁,h₀⟩
def Band (Z v x : ℝ) := v ≤ Z*x ∧ x ≤ Z*v
set_option maxHeartbeats 1600000 in
theorem hits.limits (h : hits P U V H Z Q f) (hh : 0 < H)
    {E T : Finset ℂ} (he : E ⊆ U) (he' : (U.card:ℝ) ≤ Q*E.card)
    (ht : T ⊆ U) (ht' : (U.card:ℝ) ≤ Q*T.card)
    (hx : ∀ u ∈ E, f u ≤ x) (hy : ∀ u ∈ T, y ≤ f u)
    (hy' : 2*P.card*Z^6 ≤ H*y) (hx' : 2*P.card*Z^6 ≤ H*(Z^8*x)) :
    Most V Q 2 (fun u => y ≤ Z^8*f u ∧ f u ≤ Z^8*x) := by
  have ha : Most V Q 1 (fun u => y ≤ Z^8*f u) := by
    intro D hd hd'
    rw [one_mul]
    by_contra! ha
    obtain ⟨a,ha,b,hb,h₁,-⟩ := h T ht ht' D hd ha.le
    have h₂ := hy _ ha
    exact hd' _ hb (h₂.trans (h₁ (hy'.trans (mul_le_mul_of_nonneg_left h₂ hh.le))))
  have hb : Most V Q 1 (fun u => f u ≤ Z^8*x) := by
    intro D hd hd'
    rw [one_mul]
    by_contra! hb
    obtain ⟨a,ha,b,hb,-,h₁⟩ := h E he he' D hd hb.le
    have h₂ := le_of_not_ge (hd' _ hb)
    exact hd' _ hb ((h₁ (hx'.trans (mul_le_mul_of_nonneg_left h₂ hh.le))).trans
      (mul_le_mul_of_nonneg_left (hx _ ha) (by positivity)))
  simpa only [one_add_one_eq_two] using ha.inter hb
set_option maxHeartbeats 1600000 in
theorem hits.bands (h : hits P U V H Z Q f) (hh : 0 < H) (hz : 2 ≤ Z)
    (hq : 4 ≤ Q) (hf : Median U f v) (hv : 2*P.card*Z^14 ≤ H*v) :
    Most U Q 2 (fun u => Band (Z^16) v (f u)) ∧
    Most V Q 2 (fun u => Band (Z^16) v (f u)) := by
  have hp : 0 < Z := by linarith
  have hv' : 0 ≤ v := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2*P.card*Z^14).trans hv) hh
  have hz' : 1 ≤ Z := by linarith
  have hx : 2*P.card*Z^6 ≤ H*v := le_trans (by gcongr; norm_num) hv
  have ht : ∀ (k : ℕ), 2*P.card*Z^6 ≤ H*(Z^k*v) := fun k =>
    hx.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv' (one_le_pow₀ hz')) hh.le)
  have he : Most V Q 2 (fun u => Band (Z^8) v (f u)) :=
    h.limits hh (filter_subset ..)
      (hf.below.trans (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (Nat.cast_nonneg _)))
      (filter_subset ..) (hf.above.trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (Nat.cast_nonneg _)))
      (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp hx).2) hx (ht 8)
  have hV := (he.half (by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ Q) (Nat.cast_nonneg _))
  have hx' : 2*P.card*Z^6 ≤ H*(v/Z^8) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [hv]
  have ht' : 2*P.card*Z^6 ≤ H*(Z^8*(Z^8*v)) := by rw [← mul_assoc (Z^8),← pow_add]; exact ht _
  have h' := h.symm.limits hh (filter_subset ..) hV (filter_subset ..) hV
    (fun _ hx => (mem_filter.mp hx).2.2)
    (fun _ hx => (div_le_iff₀ (by positivity : 0 < Z^8)).mpr
      (by rw [mul_comm]; exact (mem_filter.mp hx).2.1)) hx' ht'
  constructor
  · apply h'.mono
    intro u _ hu
    exact ⟨by linarith only [(div_le_iff₀ (by positivity : 0 < Z^8)).mp hu.1],
      by linarith only [hu.2]⟩
  · apply he.mono
    intro u _ hu
    have hp' := pow_le_pow_right₀ hz' (show (8:ℕ) ≤ 16 by decide)
    have hn := nonneg_of_mul_nonneg_right (hv'.trans hu.1) (by positivity : 0 < Z^8)
    exact ⟨hu.1.trans (mul_le_mul_of_nonneg_right hp' hn),
      hu.2.trans (mul_le_mul_of_nonneg_right hp' hv')⟩
end Erdos89.Local
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}
-- WideSteps
def valid (A B : Finset G) (h : G → ℝ) (k : ℕ) (t : ℝ) :=
  accurate (fun x : B => centered A h x) k t A.card
theorem valid_card (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (ht : 0 < t) (hu : t ≤ 1)
    (hd : 4 * B.card * Real.exp (-(k:ℝ)*t^2/4) ≤ t*A.card) :
    A.card ^ k ≤ 2 * (valid A B h k t).card := by
  have hv := accurate_card (f:=fun x : B => centered A h x) (fun _ => centered_abs ha hh _)
    (fun _ => centered_sum ha _ _) ht hu (Nat.cast_pos.mpr (card_pos.mpr ha))
    (k:=k) (by rw [Fintype.card_coe]; exact hd)
  rw [Fintype.card_coe] at hv
  exact hv
set_option maxHeartbeats 1600000 in
theorem valid_error (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hb : ∀ x ∉ B, ∀ a ∈ A, h (x-a) = 0)
    (ht : 0 < t) {w : Fin k → A} (hw : w ∈ valid A B h k t)
    {S : Finset G} (hS : S.card = A.card) :
    |∑ x ∈ S, err (centered A h) w x| ≤ 2*k*t*A.card := by
  let f : B → A → ℝ := fun x => centered A h x
  let J := badArgs f t w
  let U := J.image Subtype.val
  have hu : (U.card:ℝ) ≤ t*A.card := by
    unfold U
    rw [card_image_of_injective _ Subtype.val_injective]
    exact (mem_filter.mp hw).2
  have he (x : G) : |err (centered A h) w x| ≤ k*t + (if x ∈ U then (k:ℝ) else 0) := by
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_card_nsmul univ (fun i => |centered A h x (w i)|) 1
        (fun _ _ => centered_abs ha hh _ _)
    · rename_i hx
      rw [add_zero]
      by_cases hx' : x ∈ B
      · exact le_of_not_gt fun h' => hx (mem_image.mpr
          ⟨⟨x,hx'⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩)
      · have hh : ∀ a : A, centered A h x a = 0 := by
          intro a
          unfold centered
          rw [hb _ hx' _ a.property,sum_eq_zero (fun a ha => hb _ hx' a ha)]
          simp
        simp only [err,hh,sum_const_zero,abs_zero]
        positivity
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => he x)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hS,← sum_filter,sum_const,nsmul_eq_mul]
  have hle : S.filter (fun x => x ∈ U) ⊆ U := fun _ h => (mem_filter.mp h).2
  linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hle)).trans hu)
    (Nat.cast_nonneg k)]
theorem local_probe (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hb : ∀ x ∉ B, ∀ a ∈ A, h (x-a) = 0)
    (ht : 0 < t) {w : Fin k → A} (hw : w ∈ valid A B h k t) (x : G) :
    |probeSum h w x - k * correlate A h x / A.card| ≤ 2*k*t*A.card := by
  let f := fun a => x+a
  have hi : Function.Injective f := fun _ _ e => add_left_cancel e
  have h' := valid_error ha hh hb ht hw (card_image_of_injective A hi)
  rw [sum_image hi.injOn] at h'
  rw [← sum_err]
  exact h'
set_option maxHeartbeats 1600000 in
theorem local_shift (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hb : ∀ x ∉ B, ∀ a ∈ A, h (x-a) = 0) (hk : 0 < k) (ht : 0 < t)
    {v w : Fin k → A} (hv : v ∈ valid A B h k t) (hw : w ∈ valid A B h k t)
    {u : G} (hu : ∀ i, (w i:G) = (v i:G)+u) (x : G) :
    correlate A h x ≤ correlate A h (x+u) + 4*t*A.card^2 := by
  have h₀ := local_probe ha hh hb ht hv x
  have h₁ := local_probe ha hh hb ht hw (x+u)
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
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}
theorem pool {α β : Type*} [DecidableEq β] {D : Finset α} {I : Finset β}
    (f : α → β) (hi : I.Nonempty) (hf : ∀ x ∈ D, f x ∈ I) :
    ∃ F ⊆ D, D.card ≤ F.card*I.card ∧ ∀ x ∈ F, ∀ y ∈ F, f x = f y := by
  obtain ⟨y,_,hy⟩ := I.exists_max_image (fun y => (D.filter fun x => f x = y).card) hi
  exact ⟨_,filter_subset ..,card_le_mul_card_image_of_maps_to hf _ hy,
    fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm⟩
set_option maxHeartbeats 1600000 in
theorem common_translates (ha : A.Nonempty) (W : Finset (Fin k → A)) :
    ∃ T ⊆ A, W.card * A.card ≤ T.card * (A+A).card^k ∧
    ∀ x ∈ T, ∀ y ∈ T, ∃ v ∈ W, ∃ w ∈ W, ∀ i, (w i : G) = (v i : G) + (x-y) := by
  let f := fun z : (Fin k → A) × G => fun i => (z.1 i : G) + z.2
  let D := W ×ˢ A
  let I := Fintype.piFinset fun _ : Fin k => A+A
  have hi : I.Nonempty := by
    obtain ⟨x,hx⟩ := ha
    exact ⟨fun _ => x+x,Fintype.mem_piFinset.mpr fun _ => add_mem_add hx hx⟩
  have hf : ∀ x ∈ D, f x ∈ I := fun z hz => Fintype.mem_piFinset.mpr fun i =>
    add_mem_add (z.1 i).property (mem_product.mp hz).2
  obtain ⟨F,hF,hs,he⟩ := pool f hi hf
  have hin : Set.InjOn Prod.snd (↑F : Set ((Fin k → A) × G)) := by
    intro x hx y hy h
    refine Prod.ext ?_ h
    funext i
    apply Subtype.ext
    have hh := congrFun (he x hx y hy) i
    simp only [f,h] at hh
    exact add_right_cancel hh
  refine ⟨F.image Prod.snd,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun _ h => (mem_product.mp (hF h)).2
  · rw [card_image_iff.mpr hin]
    simpa [D,I,Fintype.card_piFinset] using hs
  · intro x hx y hy
    obtain ⟨⟨v,x⟩,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨w,y⟩,hw,rfl⟩ := mem_image.mp hy
    refine ⟨v,(mem_product.mp (hF hv)).1,w,(mem_product.mp (hF hw)).1,?_⟩
    intro i
    have h : (w i : G) + y = (v i : G) + x := congrFun (he _ hw _ hv) i
    change (w i : G) = (v i : G) + (x-y)
    rw [← add_sub_assoc,← h,add_sub_cancel_right]
set_option maxHeartbeats 1600000 in
theorem double_step (ha : A.Nonempty) (ht : T ⊆ A) (he : E ⊆ A) :
    ∃ D ⊆ T, T.card * E.card ≤ D.card * (A+A-A).card ∧
    ∀ x ∈ D, ∀ y ∈ D, ∃ a ∈ E, ∃ b ∈ E, (2:ℕ) • (x-y) = a-b := by
  let f := fun z : G × G => z.1+z.1-z.2
  have hf : ∀ x ∈ T ×ˢ E, f x ∈ A+A-A := fun z hz =>
    sub_mem_sub (add_mem_add (ht (mem_product.mp hz).1) (ht (mem_product.mp hz).1))
      (he (mem_product.mp hz).2)
  obtain ⟨F,hF,hs,hq⟩ := pool f ((ha.add ha).sub ha) hf
  have hin : Set.InjOn Prod.fst (↑F : Set (G × G)) := by
    intro x hx y hy h
    refine Prod.ext h ?_
    have he := hq _ hx _ hy
    simpa only [f,h,sub_right_inj] using he
  refine ⟨F.image Prod.fst,image_subset_iff.mpr (fun _ h => (mem_product.mp (hF h)).1),?_,?_⟩
  · rw [card_image_iff.mpr hin]
    rwa [card_product] at hs
  · intro x hx y hy
    obtain ⟨⟨x,a⟩,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨y,b⟩,hb,rfl⟩ := mem_image.mp hy
    refine ⟨a,(mem_product.mp (hF ha)).2,b,(mem_product.mp (hF hb)).2,?_⟩
    have hh : x+x-a = y+y-b := hq _ ha _ hb
    simp only [two_smul]
    linear_combination (norm:=abel) hh
end Erdos89.Additive
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}
def steps (A : Finset G) (h : G → ℝ) (T : Finset G) (t : ℝ) (m : ℕ) :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ i : ℕ, i < 2^m → ∀ x : G,
    correlate A h x ≤ correlate A h (x + i • (a-b)) + m*(4*t*A.card^2)
theorem steps_succ (ht : 0 ≤ t)
    (hs : ∀ a ∈ T, ∀ b ∈ T, ∀ x, correlate A h x ≤ correlate A h (x+(a-b)) + 4*t*A.card^2)
    (he : steps A h E t m) (hd : B ⊆ T)
    (hd' : ∀ x ∈ B, ∀ y ∈ B, ∃ a ∈ E, ∃ b ∈ E, (2:ℕ) • (x-y) = a-b) :
    steps A h B t (m+1) := by
  intro a ha b hb i hi x
  obtain ⟨u,hu,v,hv,h⟩ := hd' a ha b hb
  rw [pow_succ] at hi
  have h₀ := he _ hu _ hv (i/2) (by omega) x
  rw [← h,smul_smul] at h₀
  rw [Nat.cast_add,Nat.cast_one]
  rcases (show i = i/2*2 ∨ i = i/2*2+1 by omega) with h₁|h₁
  · rw [← h₁] at h₀
    linarith only [h₀,mul_nonneg ht (sq_nonneg (A.card:ℝ))]
  · have h₂ : x + i • (a-b) = x + (i/2*2) • (a-b) + (a-b) := by
      nth_rw 1 [h₁]
      rw [add_smul,one_smul,add_assoc]
    rw [h₂]
    linarith only [h₀,hs _ (hd ha) _ (hd hb) (x+(i/2*2) • (a-b))]
set_option maxHeartbeats 1600000 in
theorem binary_periods (ha : A.Nonempty)
    (ht : 0 ≤ t) (hk : 1 ≤ K)
    (hs : T ⊆ A) (hc : (A.card:ℝ) ≤ K*T.card)
    (hd : ((A+A-A).card:ℝ) ≤ K*A.card)
    (he : ∀ a ∈ T, ∀ b ∈ T, ∀ x, correlate A h x ≤ correlate A h (x+(a-b)) + 4*t*A.card^2)
    (m : ℕ) :
    ∃ E ⊆ A, (A.card:ℝ) ≤ K^(2*m) * E.card ∧ steps A h E t m := by
  induction m with
  | zero =>
    refine ⟨A,Subset.rfl,by simp,?_⟩
    intro a _ b _ i hi x
    simp only [pow_zero,Nat.lt_one_iff] at hi
    simp [hi]
  | succ m ih =>
    obtain ⟨E,hE,hm,he'⟩ := ih
    obtain ⟨D,hD,h₀,h₁⟩ := double_step ha hs hE
    refine ⟨D,hD.trans hs,?_,steps_succ ht he he' hD h₁⟩
    have hpos := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
    have hK : 0 < K := by linarith
    have h₂ : (E.card:ℝ) ≤ K^2*D.card := by
      apply le_of_mul_le_mul_left _ hpos
      have hh : (T.card:ℝ)*E.card ≤ D.card*(A+A-A).card := by exact_mod_cast h₀
      apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) E.card)).trans
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hd
        (Nat.cast_nonneg D.card))) hK.le).trans_eq
      ring
    exact hm.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ K^(2*m))).trans_eq (by
      rw [Nat.mul_succ,pow_add]; ring))
def halo (A : Finset G) (x : G) : ℝ := if x ∈ A-A then 1 else 0
theorem halo_bound (A : Finset G) (x : G) : 0 ≤ halo A x ∧ halo A x ≤ 1 := by
  unfold halo
  split <;> norm_num
theorem halo_support (A : Finset G) (x : G) (hx : x ∉ A+A-A)
    (a : G) (ha : a ∈ A) : halo A (x-a) = 0 := by
  apply if_neg
  rintro h
  obtain ⟨u,hu,v,hv,h⟩ := mem_sub.mp h
  exact hx (mem_sub.mpr ⟨_,add_mem_add hu ha,v,hv,by linear_combination (norm:=abel) h⟩)
theorem halo_zero (A : Finset G) : correlate A (halo A) 0 = (A.card:ℝ)^2 := by
  have hh (a) (ha : a ∈ A) : (∑ b ∈ A, halo A (0+a-b)) = (A.card:ℝ) := by
    rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun b hb => if_pos (by rw [zero_add]; exact sub_mem_sub ha hb)
  unfold correlate
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,sq]
theorem halo_mem {x : G} (h : 0 < correlate A (halo A) x) : x ∈ (A+A)-(A+A) := by
  by_contra hn
  apply h.ne'
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  apply if_neg
  intro h
  obtain ⟨u,hu,v,hv,h⟩ := mem_sub.mp h
  exact hn (mem_sub.mpr ⟨_,add_mem_add hu hb,_,add_mem_add hv ha,
    by linear_combination (norm:=abel) h⟩)
end Erdos89.Additive
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}
def tolerance (m : ℕ) := (8*(m:ℝ)^2)⁻¹
def samples (m : ℕ) := 4096*m^5
theorem tolerance_pos (hm : 1 ≤ m) : 0 < tolerance m := by
  unfold tolerance
  have : 0 < m := by omega
  positivity
theorem tolerance_cost (hm : 1 ≤ m) :
    tolerance m ≤ 1 ∧ 4*exp m * exp (-(samples m:ℝ)*(tolerance m)^2/4) ≤ tolerance m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  unfold tolerance
  constructor
  · exact inv_le_one_of_one_le₀ (by nlinarith)
  have he : -(samples m:ℝ)*((8*(m:ℝ)^2)⁻¹)^2/4 = -16*(m:ℝ) := by
    unfold samples
    push_cast
    field_simp
    <;> ring
  rw [he,mul_assoc,← Real.exp_add,show (m:ℝ)+ -16*m = -(15*m) by ring,Real.exp_neg,
    ← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₀ : 6*(m:ℝ) ≤ exp (7*m) := by linarith [add_one_le_exp (7*m)]
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [sq (exp _),← Real.exp_add] at h₁
  exact le_trans (by nlinarith) (Real.exp_le_exp.mpr (show 7*(m:ℝ)+7*m ≤ 15*m by linarith))
set_option maxHeartbeats 1600000 in
theorem sampled (ha : A.Nonempty) (hm : 1 ≤ m)
    (hc : ((A+A).card:ℝ) ≤ exp m * A.card)
    (hd : ((A+A-A).card:ℝ) ≤ exp m * A.card) :
    ∃ T ⊆ A, (A.card:ℝ) ≤ exp (m*((samples m:ℝ)+1))*T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ x, correlate A (halo A) x ≤
        correlate A (halo A) (x+(a-b)) + 4*tolerance m*A.card^2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 < samples m := by unfold samples; exact Nat.mul_pos (by decide) (pow_pos hm _)
  have hp : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  let W := valid A (A+A-A) (halo A) (samples m) (tolerance m)
  obtain ⟨hu,he⟩ := tolerance_cost hm
  have hs : A.card ^ samples m ≤ 2 * W.card := by
    apply valid_card ha (halo_bound A) (tolerance_pos hm) hu
    have hh := mul_le_mul_of_nonneg_right hd
      (exp_pos (-(samples m:ℝ)*(tolerance m)^2/4)).le
    linarith only [hh,mul_le_mul_of_nonneg_right he hp.le]
  obtain ⟨T,hT,h₁,h₂⟩ := common_translates ha W
  refine ⟨T,hT,?_,?_⟩
  · have hs' : (A.card:ℝ)^samples m ≤ 2*(W.card:ℝ) := by exact_mod_cast hs
    have ht' : (W.card:ℝ)*A.card ≤ T.card*((A+A).card:ℝ)^samples m := by exact_mod_cast h₁
    have hl : 2 ≤ exp m := by linarith [add_one_le_exp m]
    have hn := ht'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hc _) (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (A.card:ℝ)^samples m)
    calc
      _ ≤ 2 * (W.card * (A.card:ℝ)) := by rw [← mul_assoc]; gcongr
      _ ≤ exp m * (T.card * (exp m * A.card)^samples m) := by gcongr
      _ = _ := by rw [mul_pow,mul_add,mul_one,mul_comm _ (samples m:ℝ),
        Real.exp_add,Real.exp_nat_mul]; ring
  · intro a ha' b hb x
    obtain ⟨v,hv,w,hw,h⟩ := h₂ _ ha' _ hb
    exact local_shift ha (halo_bound A) (halo_support A) hk (tolerance_pos hm) hv hw h x
end Erdos89.Additive
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}
def binaryLoss (m : ℕ) := 2*(m:ℝ)^2*((samples m:ℝ)+1)
theorem steps.total (hs : steps A h E t m)
    {ι : Type*} {I : Finset ι} {g : ι → G} {c : ι → ℕ}
    (hg : ∀ i ∈ I, g i ∈ E-E) (hc : ∀ i ∈ I, c i < 2^m) :
    correlate A h 0 ≤ correlate A h (∑ i ∈ I, c i • g i) +
      I.card*(m*(4*t*A.card^2)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have he := ih (fun _ hj => hg _ (mem_insert_of_mem hj)) (fun _ hj => hc _ (mem_insert_of_mem hj))
    obtain ⟨a,ha,b,hb,h₁⟩ := mem_sub.mp (hg _ (mem_insert_self ..))
    have hv := hs a ha b hb _ (hc _ (mem_insert_self ..)) (∑ j ∈ I, c j • g j)
    rw [h₁,add_comm _ (c i • g i)] at hv
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [he,hv]
theorem steps.long (ha : A.Nonempty) (hm : 1 ≤ m)
    (hs : steps A (halo A) E (tolerance m) m)
    {ι : Type*} {I : Finset ι} {g : ι → G} {c : ι → ℕ} (hi : I.card ≤ m)
    (hg : ∀ i ∈ I, g i ∈ E-E) (hc : ∀ i ∈ I, c i < 2^m) :
    ∑ i ∈ I, c i • g i ∈ (A+A)-(A+A) := by
  have he := hs.total hg hc
  rw [halo_zero] at he
  have hp := tolerance_pos hm
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hh : (I.card:ℝ)*(m*(4*tolerance m*A.card^2)) ≤ (A.card:ℝ)^2/2 := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
      (by positivity : 0 ≤ m*(4*tolerance m*A.card^2))).trans_eq
    unfold tolerance
    field_simp
    <;> ring
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  apply halo_mem
  linarith only [he,hh,sq_pos_of_pos hn]
set_option maxHeartbeats 1600000 in
theorem Small.local_steps (h : Small A k) (hm : 3*k ≤ m) :
    ∃ E ⊆ A, (A.card:ℝ) ≤ exp (binaryLoss m)*E.card ∧
      steps A (halo A) E (tolerance m) m := by
  have hp := h.pos
  have hm' : 1 ≤ m := by omega
  have h₀ : ((A+A-A).card:ℝ) ≤ exp m * A.card := by
    have he := h.growth 2 1
    rw [two_nsmul,one_nsmul] at he
    push_cast at he
    apply he.trans
    gcongr
    exact_mod_cast (show (2+1)*k ≤ m by omega)
  have h₁ : ((A+A).card:ℝ) ≤ exp m * A.card := by
    obtain ⟨x,hx⟩ := h.nonempty
    apply le_trans _ h₀
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn (fun a => a-x) (fun _ ha => sub_mem_sub ha hx)
      (fun _ _ _ _ e => sub_left_inj.mp e)
  obtain ⟨T,hT,h₂,h₃⟩ := sampled h.nonempty hm' h₁ h₀
  have h₄ : exp m ≤ exp (m*((samples m:ℝ)+1)) := by
    gcongr
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) (samples m)])
  obtain ⟨E,hE,hc,he⟩ := binary_periods h.nonempty (tolerance_pos hm').le
    (Real.one_le_exp_iff.mpr (by positivity)) hT h₂
    (h₀.trans (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _))) h₃ m
  refine ⟨E,hE,hc.trans_eq ?_,he⟩
  rw [← Real.exp_nat_mul]
  unfold binaryLoss
  push_cast
  ring_nf
end Erdos89.Additive
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}
theorem reps {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty α]
    (A : Finset α) (f : α → β) :
    ∃ T ⊆ A, T.card = (A.image f).card ∧ Set.InjOn f (T : Set α) := by
  have hh : ∀ y ∈ A.image f, ∃ x ∈ A, f x = y := fun _ h => mem_image.mp h
  choose! g hg he using hh
  let T := (A.image f).image g
  have eq : T.image f = A.image f := by
    unfold T
    rw [image_image]
    exact (image_congr (g:=id) (fun y hy => he y hy)).trans image_id
  have hc : T.card = (A.image f).card :=
    le_antisymm card_image_le (eq ▸ card_image_le (s:=T) (f:=f))
  exact ⟨T,image_subset_iff.mpr hg,hc,card_image_iff.mp (eq ▸ hc.symm)⟩
variable {L : Type*} [AddCommGroup L] [DecidableEq L]
theorem diff_fiber (f : G →+ L) (h : ∀ x ∈ E, ∀ y ∈ E, f x = f y) :
    (A.image f).card * E.card ≤ (A-E).card := by
  obtain ⟨T,ht,he,hi⟩ := reps A f
  rw [← he,← card_product]
  apply card_le_card_of_injOn (fun p => p.1-p.2)
  · intro p hp
    exact sub_mem_sub (ht (mem_product.mp hp).1) (mem_product.mp hp).2
  · intro p hp q hq he
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp hq
    have h₀ := congrArg f he
    simp only [map_sub,h _ b _ d,sub_left_inj] at h₀
    have h₁ := hi a c h₀
    simp only [h₁,sub_right_inj] at he
    exact Prod.ext h₁ he
theorem Small.visible (h : Small A k) (f : G →+ L)
    (hE : E ⊆ A) (hc : (A.card:ℝ) ≤ exp (binaryLoss m)*E.card)
    (hh : exp (binaryLoss m+k) < (A.image f).card) :
    ∃ a ∈ E-E, f a ≠ 0 := by
  by_contra! hf
  have he := diff_fiber (A:=A) f (E:=E) (fun _ ha _ hb =>
    sub_eq_zero.mp ((map_sub f _ _).symm.trans (hf _ (sub_mem_sub ha hb))))
  have hs : ((A.image f).card:ℝ)*E.card ≤ exp k * A.card := by
    apply le_trans _ h.diff
    exact_mod_cast he.trans (card_le_card (Finset.sub_subset_sub Subset.rfl hE))
  have hn : (0:ℝ) < E.card := pos_of_mul_pos_right
    ((Nat.cast_pos.mpr (card_pos.mpr h.nonempty)).trans_le hc) (exp_pos _).le
  rw [Real.exp_add] at hh
  linarith only [hs,mul_lt_mul_of_pos_right hh hn,mul_le_mul_of_nonneg_left hc (exp_pos k).le]
theorem steps.single (ha : A.Nonempty) (hm : 1 ≤ m)
    (hs : steps A (halo A) E (tolerance m) m) {x : G} (hx : x ∈ E-E)
    (i : ℕ) (hi : i < 2^m) :
    i • x ∈ (A+A)-(A+A) := by
  simpa using hs.long ha hm (I:={0}) (g:=fun _ : ℕ => x) (c:=fun _ => i)
    (by simpa) (fun _ _ => hx) (fun _ _ => hi)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {U' V' : Finset ℂ} {X : ℂ → ι} {f : ℂ → ℂ → Prop} {J : Finset ι}
-- UnitRoute
def miss (U V : Finset ℂ) (f : ℂ → ℂ → Prop) :=
  (U ×ˢ V).filter fun t => ¬f t.1 t.2
def keep (U V : Finset ℂ) (f : ℂ → ℂ → Prop) :=
  U.filter fun x => 3*V.card ≤ 4 * (V.filter (f x)).card
theorem miss_symm (U V : Finset ℂ) (f : ℂ → ℂ → Prop) :
    (miss V U (fun y x => f x y)).card = (miss U V f).card := by
  apply card_bij' (fun p _ => p.swap) (fun p _ => p.swap) <;> simp [miss,and_comm]
set_option maxHeartbeats 1600000 in
theorem keep_size (h : 16*(miss U V f).card < U.card*V.card) :
    3*U.card ≤ 4*(keep U V f).card := by
  let bad := U \ keep U V f
  have hb : bad.card * V.card ≤ 4*(miss U V f).card := by
    have h₀ : ∀ x ∈ bad, V.card ≤ 4*(V.filter fun y => ¬f x y).card := by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
      have h₁ : ¬ 3*V.card ≤ 4 * (V.filter (f x)).card :=
        fun hh => hx₂ (mem_filter.mpr ⟨hx₁,hh⟩)
      have := card_filter_add_card_filter_not (s:=V) (f x)
      omega
    have h₁ : (∑ x ∈ U, (V.filter fun y => ¬f x y).card) = (miss U V f).card := by
      unfold miss
      simp_rw [card_filter]
      rw [sum_product]
    have he := sum_le_sum h₀
    rw [sum_const,smul_eq_mul,← mul_sum] at he
    rw [← h₁]
    exact he.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (sdiff_subset)))
  have hc : bad.card+(keep U V f).card = U.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  have hd : 4*bad.card < U.card := lt_of_mul_lt_mul_right
    (by linarith only [hb,h] : 4*bad.card*V.card < U.card*V.card) (Nat.zero_le _)
  omega
theorem kept_many {x : ℂ} (h : x ∈ keep U V f) :
    3*V.card ≤ 4*(V.filter (f x)).card := by
  have he := (mem_filter.mp h).2
  omega
theorem overlap {B D E : Finset ℂ} (hb : B ⊆ E) (hd : D ⊆ E)
    (h : 3*E.card ≤ 4*B.card) (h' : 3*E.card ≤ 4*D.card) :
    E.card ≤ 2*(B ∩ D).card := by
  have := card_union_add_card_inter B D
  have := card_le_card (union_subset hb hd)
  omega
set_option maxHeartbeats 1600000 in
theorem many_partners (h : 16*(miss U V f).card < U.card*V.card) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, U.card ≤ 2*U'.card ∧ V.card ≤ 2*V'.card ∧
      (∀ x ∈ U', ∀ y ∈ U', ∃ J ⊆ V, V.card ≤ 2*J.card ∧ ∀ z ∈ J, f x z ∧ f y z) ∧
      (∀ z ∈ V', ∃ J ⊆ U', U.card ≤ 2*J.card ∧ ∀ x ∈ J, f x z) := by
  have he := keep_size h
  have h' : 16*(miss V U (fun y x => f x y)).card < V.card*U.card := by
    rw [miss_symm, mul_comm V.card]; exact h
  have he' := keep_size h'
  refine ⟨keep U V f,filter_subset ..,keep V U (fun y x => f x y),filter_subset ..,by omega,
    by omega,?_,?_⟩
  · intro x hx y hy
    exact ⟨_,inter_subset_left.trans (filter_subset ..),
      overlap (filter_subset ..) (filter_subset ..) (kept_many hx) (kept_many hy),
      fun _ hz => ⟨(mem_filter.mp (mem_inter.mp hz).1).2,(mem_filter.mp (mem_inter.mp hz).2).2⟩⟩
  · intro z hz
    exact ⟨_,inter_subset_left,overlap (filter_subset ..) (filter_subset ..) he (kept_many hz),
      fun _ hx => (mem_filter.mp (mem_inter.mp hx).2).2⟩
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
structure Side (P U : Finset ℂ) (R Z : ℝ) (X : ℂ → ι) : Prop where
  sub : U ⊆ P
  mass : (P.card:ℝ) ≤ Z*U.card
  bal : ∀ x ∈ U, balanced R Z P.card (loads P X x)
variable {X : ℂ → ι} {U' : Finset ℂ}
theorem Side.support (r : Range P H R Z) (a : Side P U R Z X) :
    ((U.image X).card:ℝ) ≤ R*Z := by
  have := r.pos
  have := r.zpos
  apply supported_card (f:=X) (Nat.cast_pos.mpr r.card)
    (le_refl (P.card:ℝ)) (mul_nonneg r.pos.le r.zpos.le)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact (a.bal _ hx).1
theorem Side.fiber (a : Side P U R Z X) {i : ι} (hi : i ∈ U.image X)
    (hs : U' ⊆ P) (hr : 0 ≤ R) : R*freq U' X i ≤ P.card*Z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ hs))) hr) (a.bal _ hx).2
theorem Side.many (r : Range P H R Z) (a : Side P U R Z X)
    (hs : U' ⊆ U) (hm : U.card ≤ 2*U'.card) :
    R ≤ Z^3*(U'.image X).card := by
  have hp := r.pos
  have hz := r.zpos
  have hb : R*U'.card ≤ ((U'.image X).card:ℝ) * (P.card*Z) := by
    rw [← freq_sum (show ∀ x ∈ U', X x ∈ U'.image X from fun _ hx => mem_image_of_mem _ hx),
      mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ h => a.fiber (image_mono _ hs h) (hs.trans a.sub) hp.le
  have hm' : (U.card:ℝ) ≤ 2*U'.card := by exact_mod_cast hm
  have ha : (P.card:ℝ) ≤ Z^2*U'.card := a.mass.trans (by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm'.trans (mul_le_mul_of_nonneg_right r.base
      (Nat.cast_nonneg _))) hz.le)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr r.card : (0:ℝ) < P.card)
  linarith only [mul_le_mul_of_nonneg_left ha hp.le,mul_le_mul_of_nonneg_left hb (sq_nonneg Z)]
variable [AddCommGroup ι] {A B T D : Finset ι} {M : ℝ}
theorem reps_bound {β : Type*} {E : Finset β} {f : β → ι} (h : ∀ x ∈ A, M ≤ freq E f x) :
    (A.card:ℝ)*M ≤ E.card := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans (freq_sum_le _ (u:=id) (Set.injOn_id _))
theorem popular_small (r : Range P H R Z) (hs : ((A.card:ℝ)) ≤ R*Z)
    (ht : (B.card:ℝ) ≤ R*Z) :
    ((popular A B (R/Z^23)).card:ℝ) ≤ R * Z^25 := by
  have hp := r.pos
  have hz := r.zpos
  have he := reps_bound (A:=popular A B (R/Z^23)) (E:=A ×ˢ B)
    (f:=fun p => p.1+p.2) (M:=R/Z^23) fun _ h => (mem_filter.mp h).2
  rw [card_product,Nat.cast_mul,← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hv := mul_le_mul hs ht (Nat.cast_nonneg _) (by positivity)
  exact le_of_mul_le_mul_right
    (by linarith only [he,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ Z^23)]) hp
def linked (X : ℂ → ι) (T : Finset ι) (x y : ℂ) := X x + X y ∈ T
structure Links (A B T : Finset ι) (M : ℝ) : Prop where
  pair : ∀ a ∈ A, ∀ b ∈ A, ∃ J : Finset ι, M ≤ J.card ∧
    ∀ y ∈ J, a+y ∈ T ∧ b+y ∈ T
  cross : ∀ b ∈ B, ∃ J ⊆ A, M ≤ J.card ∧ ∀ x ∈ J, x+b ∈ T
set_option maxHeartbeats 1600000 in
theorem obtain_links (r : Range P H R Z) (a : Side P U R Z X) (b : Side P V R Z X)
    (h : 16*(miss U V (linked X T)).card < U.card*V.card) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, U.card ≤ 2*U'.card ∧ V.card ≤ 2*V'.card ∧
      Links (U'.image X) (V'.image X) T (R/Z^3) := by
  have hz := r.zpos
  obtain ⟨U',hu,V',hv,h₀,h₁,h₂,h₃⟩ := many_partners h
  refine ⟨_,hu,_,hv,h₀,h₁,⟨?_,?_⟩⟩
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨J,hJ,hs,he⟩ := h₂ x hx y hy
    refine ⟨J.image X,(div_le_iff₀' (by positivity)).mpr (b.many r hJ hs),?_⟩
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact he _ hz
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨J,hJ,hs,he⟩ := h₃ y hy
    refine ⟨J.image X,image_mono _ hJ,
      (div_le_iff₀' (by positivity)).mpr (a.many r (hJ.trans hu) hs),?_⟩
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact he _ hx
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable [AddCommGroup ι] {D E T : Finset ι} {M : ℝ}
theorem Links.differences (h : Links D E T M) :
    ((D-D).card:ℝ) * M ≤ (T.card:ℝ) * T.card := by
  rw [← Nat.cast_mul,← card_product]
  apply reps_bound (f:=fun p => p.1-p.2)
  intro i hi
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hi
  obtain ⟨J,hJ,he⟩ := h.pair _ ha _ hb
  apply hJ.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => (a+y,b+y))
  · exact fun y hy => mem_filter.mpr ⟨mem_product.mpr (he _ hy),add_sub_add_right_eq_sub ..⟩
  · exact fun _ _ _ _ e => add_left_cancel (congrArg Prod.fst e)
theorem Links.sums (h : Links D E T M) :
    ((E+D).card:ℝ) * M ≤ (T.card:ℝ) * (D-D).card := by
  rw [← Nat.cast_mul,← card_product]
  apply reps_bound (f:=fun p => p.1+p.2)
  intro i hi
  obtain ⟨b,hb,a,ha,rfl⟩ := mem_add.mp hi
  obtain ⟨J,hJ,hJ',he⟩ := h.cross _ hb
  apply hJ'.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun x => (x+b,a-x))
  · exact fun x hx => mem_filter.mpr
      ⟨mem_product.mpr ⟨he x hx,sub_mem_sub ha (hJ hx)⟩,show x+b+(a-x) = b+a by abel⟩
  · exact fun _ _ _ _ e => add_right_cancel (congrArg Prod.fst e)
theorem combine_loss {c d a b : ℝ} {i j : ℕ}
    (hr : 0 < R) (hz : 0 < Z) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hd : R ≤ Z^3*d) (ha : a ≤ R*Z^i) (hb' : b ≤ R*Z^j) (he : c*d ≤ a*b) :
    c ≤ R*Z^(i+j+3) := by
  have hh := he.trans (mul_le_mul ha hb' hb (by positivity))
  rw [pow_add,pow_add]
  exact le_of_mul_le_mul_right
    (by linarith only [mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ Z^3)]) hr
set_option maxHeartbeats 1600000 in
theorem Links.union_diff (h : Links D E T (R/Z^3))
    (hr : 0 < R) (hz : 2 ≤ Z) (ht : (T.card:ℝ) ≤ R*Z^25) (hd : R ≤ Z^3*D.card) :
    (((D ∪ E)-(D ∪ E)).card:ℝ) ≤ R*Z^279 := by
  have hp : 0 < Z := by linarith
  have hl : R ≤ Z^3*(R/Z^3) := (mul_div_cancel₀ R (by positivity : Z^3 ≠ 0)).symm.le
  have h₀ : ((D-D).card:ℝ) ≤ R*Z^53 :=
    combine_loss hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ht ht h.differences
  have h₁ : ((E+D).card:ℝ) ≤ R*Z^81 :=
    combine_loss hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ht h₀ h.sums
  have h₂ : ((E-D).card:ℝ) ≤ R*Z^137 := by
    apply combine_loss (i:=81) (j:=53) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd h₁ h₀
    exact_mod_cast ruzsa_triangle_inequality_sub_add_sub E D D
  have h₃ : (((D ∪ E)-D).card:ℝ) ≤ R*Z^138 := by
    rw [union_sub]
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,pow_succ Z 137]
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ Z)
      (show (53:ℕ) ≤ 137 by decide)) hr.le
    linarith only [h₀,h₂,hx,mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ R*Z^137)]
  apply combine_loss (i:=138) (j:=138) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd h₃ h₃
  exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub (D ∪ E) D (D ∪ E)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q d : ℝ} [AddCommGroup ι]
    {X : ℂ → ι} {U₀ V₀ : Finset ℂ} {T : Finset ι}
def compatible (P : Finset ℂ) (H : ℝ) (D : Finset Segment) (X : ℂ → ι)
    (I : Finset α) (F : α → Finset Segment) :=
  ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ D) →
    (∀ z ∈ A, z.2 ∈ F i) → ∃ Y : ℂ → ι, Nonempty (Affine A X Y)
theorem compatible.aligned (h : compatible P H D X I F) : AlignedOn P H D X I F := by
  intro i hi A a hs ht
  obtain ⟨Y,⟨b⟩⟩ := h i hi A a hs ht
  exact ⟨Y,b.link a.direct.all⟩
set_option maxHeartbeats 1600000 in
theorem Tests.popular (r : Regular P C H) (h : Range P H R Z)
    (test : Tests P H K (Q^2) d (U ×ˢ V) I F)
    (hb : compatible P H (U ×ˢ V) X I F)
    (hk : R*Z ≤ K) (hq : 8 ≤ Q) (hc : 352*Z⁻¹*scale P C ≤ d)
    (u : U₀ ⊆ U) (v : V₀ ⊆ V)
    (hu : (U.card:ℝ) ≤ 2*U₀.card) (hv : (V.card:ℝ) ≤ 2*V₀.card)
    (a : Side P U₀ R Z X) (b : Side P V₀ R Z X) :
    16*(miss U₀ V₀ (linked X (Local.popular (U₀.image X) (V₀.image X) (R/Z^23)))).card <
      U₀.card*V₀.card := by
  let T := Local.popular (U₀.image X) (V₀.image X) (R/Z^23)
  let E := miss U₀ V₀ (linked X T)
  have hs : E ⊆ U ×ˢ V := (filter_subset ..).trans (product_subset_product u v)
  have ht : Tiled E K := by
    convert (Tiled.by_first (U:=U₀) (V:=V₀) X
      (fun i y => ¬ (i + X y ∈ T))).mono ((a.support h).trans hk) using 1
    ext t
    simp only [E,miss,mem_filter,linked]
    refine @mem_filter _ (fun t : Segment => X t.1 + X t.2 ∉ T) ?_ (U₀ ×ˢ V₀) t
  by_contra! hn
  have he : (U₀.card:ℝ)*V₀.card ≤ 16*E.card := by exact_mod_cast hn
  have ha : ((U ×ˢ V).card:ℝ) ≤ Q^2*E.card := by
    rw [card_product,Nat.cast_mul]
    have hh := mul_le_mul hu hv (Nat.cast_nonneg _) (by positivity)
    linarith only [hh,he,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hq 2) (Nat.cast_nonneg (α:=ℝ) E.card)]
  obtain ⟨i,hi,A,ha,hl,hr,hd⟩ := test _ hs ht ha
  obtain ⟨Y,⟨c⟩⟩ := hb i hi A ha (fun _ hz => hs (hl _ hz)) hr
  have hz := h.zpos
  have hR := h.pos
  have hv (z) (hz : z ∈ A) := mem_product.mp (mem_filter.mp (hl z hz)).1
  apply hd.not_ge
  apply le_trans _ hc
  exact h.rare_cost r ha (c.link ha.direct.all)
    (fun _ hx => a.bal _ (hv _ hx).1) (fun _ hx => b.bal _ (hv _ hx).2) c.assigned
    (rare_of_avoids (fun _ hx => mem_image_of_mem _ (hv _ hx).1)
      (fun _ hx => mem_image_of_mem _ (hv _ hx).2)
      (fun _ hx => (mem_filter.mp (hl _ hx)).2) (by positivity))
structure Patch (P U V : Finset ℂ) (R Z : ℝ) (X : ℂ → ι) (T : Finset ι) : Prop where
  sub : U ∪ V ⊆ P
  used : (U ∪ V).image X ⊆ T
  lower : R ≤ Z^3*T.card
  upper : (T.card:ℝ) ≤ R*Z^2
  diff : ((T-T).card:ℝ) ≤ R*Z^279
  heavy : ∀ i ∈ T, balanced R Z P.card (freq P X i)
set_option maxHeartbeats 1600000 in
theorem Tests.patch (r : Regular P C H) (h : Range P H R Z)
    (test : Tests P H K (Q^2) d (U ×ˢ V) I F)
    (hb : compatible P H (U ×ˢ V) X I F)
    (hk : R*Z ≤ K) (hq : 8 ≤ Q) (hc : 352*Z⁻¹*scale P C ≤ d)
    (u : U₀ ⊆ U) (v : V₀ ⊆ V)
    (hu : (U.card:ℝ) ≤ 2*U₀.card) (hv : (V.card:ℝ) ≤ 2*V₀.card)
    (a : Side P U₀ R Z X) (b : Side P V₀ R Z X) :
    ∃ U' ⊆ U₀, ∃ V' ⊆ V₀, U₀.card ≤ 2*U'.card ∧ V₀.card ≤ 2*V'.card ∧
      Patch P U' V' R Z X ((U' ∪ V').image X) := by
  obtain ⟨D,hD,E,hE,hl,hr,hL⟩ := obtain_links h a b (test.popular r h hb hk hq hc u v hu hv a b)
  have h₀ := a.many h hD hl
  have hp := h.pos
  have hz := h.zpos
  refine ⟨D,hD,E,hE,hl,hr,union_subset (hD.trans a.sub) (hE.trans b.sub),Subset.rfl,?_,?_,?_,?_⟩
  · apply h₀.trans
    gcongr
    exact subset_union_left
  · rw [image_union]
    have h₁ := (Nat.cast_le.mpr (card_le_card (image_mono X hD))).trans (a.support h)
    have h₂ := (Nat.cast_le.mpr (card_le_card (image_mono X hE))).trans (b.support h)
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h.base (by positivity : 0 ≤ R*Z)]
  · rw [image_union]
    exact hL.union_diff hp h.base (popular_small h (a.support h) (b.support h)) h₀
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_union.mp hx).elim (fun he => a.bal x (hD he)) (fun he => b.bal x (hE he))
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}
def capAt (U V : Finset ℂ) (X : ℂ → ι) (k : Segment → α) (B : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ V, freq U (fun a => (X a,k (a,y))) (X x,k (x,y)) ≤ B
theorem capAt.of_child {γ : Type*} [DecidableEq γ] {child : ℂ → γ}
    (hd : ∀ x ∈ U, freq U child (child x) ≤ B)
    (hf : ∀ x ∈ U, ∀ z ∈ U, ∀ y ∈ V, X x = X z → k (x,y) = k (z,y) → child x = child z) :
    capAt U V X k B := by
  intro x hx y hy
  apply le_trans _ (hd x hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz',he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz',hf _ hz' _ hx _ hy (congrArg Prod.fst he) (congrArg Prod.snd he)⟩
set_option maxHeartbeats 1600000 in
theorem capAt.small (h : capAt U V X k B) (hd : 0 ≤ B) (Y : ℂ → κ) (i : (ι × κ) × α) :
    freq (U ×ˢ V) (joint X Y k) i ≤ B * freq V Y i.1.2 := by
  have hpos := freq_nonneg U X i.1.1
  rw [mul_comm]
  apply Spatial.count_by (f:=Prod.snd) (I:=V.filter fun y => Y y = i.1.2)
    _ le_rfl (by positivity)
  · intro T ht e
    rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · simp only [card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hm,hp'⟩ := mem_filter.mp (ht hp)
    subst i
    apply le_trans _ (h _ (mem_product.mp hm).1 _ (mem_product.mp hm).2)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      obtain ⟨ha,hb⟩ := mem_filter.mp (ht hq)
      have hy := e q hq p hp
      refine mem_filter.mpr ⟨(mem_product.mp ha).1,Prod.ext (congrArg (fun u => u.1.1) hb) ?_⟩
      dsimp only
      rw [show (q.1,p.2) = q from Prod.ext rfl hy.symm]
      exact congrArg Prod.snd hb
    · intro x hx y hy he
      exact Prod.ext he (e x hx y hy)
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    subst i
    exact mem_filter.mpr ⟨(mem_product.mp ha).2,rfl⟩
theorem Route.light (b : Route G U V X Y k) (hg : g ∈ G)
    (hv : V ⊆ P) (d : capAt U V X k B)
    (hd : 0 ≤ δ) (hb : 0 ≤ B) (hc : ((U.image X).card:ℝ)*B ≤ δ^2*P.card) :
    let f := joint X Y k
    ∑ i ∈ used U V f g, √(freq (U ×ˢ V) f i) ≤ δ*P.card := by
  let I := used U V (joint X Y k) g
  have ht : ∑ _ ∈ I, B ≤ δ^2*P.card := by
    rw [sum_const,nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b.rows hg)) hb) hc
  have hs := sqrt_sum_le (T:=I) (x:=fun _ => B)
    (y:=fun i => freq V Y i.1.2) (fun _ => hb) (fun _ => freq_nonneg ..)
    ht ((freq_sum_le I (b.injections hg).2).trans (Nat.cast_le.mpr (card_le_card hv)))
  rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd,mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  exact le_trans (sum_le_sum fun _ _ => Real.sqrt_le_sqrt (d.small hb Y _)) hs
set_option maxHeartbeats 1600000 in
theorem Route.absolute (r : Regular P C H) (hG : ∀ g ∈ G, Middle P H g)
    (hu : U ⊆ P) (hv : V ⊆ P) (b : Route G U V X Y k) (d : capAt U V X k B)
    (hb : 0 ≤ B) (hc : ((U.image X).card:ℝ)*B ≤ δ^2*P.card)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    ∑ g ∈ G, pop (U ×ˢ V) g ^2 ≤ 128*δ*scale P C := by
  let f := joint X Y k
  have hi (g) (_ : g ∈ G) : used U V f g ⊆ (U ×ˢ V).image f :=
    image_mono _ (filter_subset ..)
  have he (g) : pop (part (U ×ˢ V) f (used U V f g)) g = pop (U ×ˢ V) g := by
    unfold pop
    congr 2
    ext p
    simp only [mem_matchesOf, part, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mem_image_of_mem f (mem_matchesOf.mpr h)⟩,h.2⟩⟩
  simp_rw [← he]
  rw [show 128*δ = 64*(2*δ) by ring]
  apply part_cost r.sparse r.pos r.nonempty r.size hG (product_subset_product hu hv)
    _ _ hi _ (by positivity) hd'
  intro g hg
  exact weights_add r (b.light hg hv d hd hb hc)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (b.rows hg)) (by norm_num : (0:ℝ) ≤ 2)).trans hl)
theorem Route.endpoint {f : Comparison → Segment}
    (r : Regular P C H) (a : Good P H A)
    (hu : U ⊆ P) (hv : V ⊆ P) (hf : ∀ z ∈ A, f z ∈ U ×ˢ V)
    (b : Route (A.image ofPair) U V X Y k) (d : capAt U V X k B)
    (hb : 0 ≤ B) (hc : ((U.image X).card:ℝ)*B ≤ δ^2*P.card)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    EndCost P C A f δ :=
  ⟨_,hf, b.absolute r a.mid_image hu hv d hb hc hd hd' hl⟩
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable [AddCommGroup ι] {X Y : ℂ → ι} {φ : Motion → ι ≃+ ι}
    [AddCommGroup κ] [AddCommGroup α] {pr : ι →+ κ} {q : ι →+ α}
def transports (G : Finset Motion) (U V : Finset ℂ) (X Y : ℂ → ι) (φ : Motion → ι ≃+ ι) :=
  ∀ g ∈ G, ∀ x ∈ U, g.act x ∈ V → ∀ y ∈ U, g.act y ∈ V →
    Y (g.act x) - Y (g.act y) = φ g (X x-X y)
def keeps (s : ι ≃+ ι) (pr : ι →+ κ) :=
  ∀ x, pr (s x) = 0 ↔ pr x = 0
def agrees (pr : ι →+ κ) (q : ι →+ α) (s t : ι ≃+ ι) :=
  ∀ x, pr x = 0 → q (s x) = q (t x)
def digit (X Y : ℂ → ι) (q : ι →+ α) (s : ι ≃+ ι) (p : Segment) :=
  q (Y p.2) - q (s (X p.1))
theorem transports.route (h : transports G U V X Y φ) (s : ι ≃+ ι)
    (hk : ∀ g ∈ G, keeps (φ g) pr) (hd : ∀ g ∈ G, agrees pr q (φ g) s) :
    Route G U V (pr ∘ X) (pr ∘ Y) (digit X Y q s) := by
  constructor
  · intro g hg x hx hx' y hy hy'
    simp only [Function.comp_apply]
    rw [← sub_eq_zero (a:=pr (Y _)),← map_sub, h _ hg _ hx hx' _ hy hy',hk _ hg,map_sub,sub_eq_zero]
  · intro g hg x hx hx' y hy hy' he
    have ht := hd _ hg (X x-X y) (by rw [map_sub,sub_eq_zero]; exact he)
    rw [← h _ hg _ hx hx' _ hy hy',map_sub,map_sub s,map_sub] at ht
    unfold digit
    dsimp only
    linear_combination (norm:=abel) ht
theorem capAt.digit_cap {s : ι ≃+ ι} (hs : keeps s q)
    (hd : ∀ x ∈ U, freq U (q ∘ X) (q (X x)) ≤ B) :
    capAt U V (pr ∘ X) (digit X Y q s) B := by
  apply capAt.of_child (child:=q ∘ X) hd
  intro x hx z hz y hy _ he
  unfold digit at he
  dsimp only at he ⊢
  rw [sub_right_inj,← sub_eq_zero,← map_sub,← map_sub,hs] at he
  exact sub_eq_zero.mp ((map_sub q _ _).symm.trans he)
structure TestWindow (P U : Finset ℂ) (H δ : ℝ) (X : ℂ → ι) (pr : ι →+ κ)
    (q : ι →+ α) : Prop where
  small : 2*((U.image (pr ∘ X)).card:ℝ) ≤ δ*H
  thin : ∀ x ∈ U, ((U.image (pr ∘ X)).card:ℝ)*freq U (q ∘ X) (q (X x)) ≤ δ^2*P.card
set_option maxHeartbeats 1600000 in
theorem TestWindow.cost {f : Comparison → Segment}
    (r : Regular P C H) (a : Good P H A)
    (hu : U ⊆ P) (hv : V ⊆ P) (hf : ∀ z ∈ A, f z ∈ U ×ˢ V)
    (h : transports (A.image ofPair) U V X Y φ)
    {s : ι ≃+ ι} (hs : keeps s q)
    (hk : ∀ g ∈ A.image ofPair, keeps (φ g) pr)
    (ha : ∀ g ∈ A.image ofPair, agrees pr q (φ g) s)
    (w : TestWindow P U H δ X pr q) (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) :
    EndCost P C A f δ := by
  rcases U.eq_empty_or_nonempty with hu'|hu'
  · have he : A = ∅ := eq_empty_of_forall_notMem fun z hz => by
      have hh := hf z hz
      simp [hu'] at hh
    refine ⟨∅,by simp [he],?_⟩
    have := scale_nn P r.pos
    simp only [he,image_empty,sum_empty]; positivity
  obtain ⟨x,hx,he⟩ := U.exists_max_image (fun x => freq U (q ∘ X) (q (X x))) hu'
  exact (h.route s hk ha).endpoint r a hu hv hf (capAt.digit_cap hs he)
    (freq_nonneg ..) (w.thin _ hx) hd hd' w.small
end Erdos89.Local
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X : ℂ → ι} {Y : ℂ → κ} {tag : Motion → α} {N : ℝ}
-- DepthSelection
def determined (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) (tag : Motion → α) :=
  ∀ z ∈ A, ∀ w ∈ A, X z.1.1 = X w.1.1 → X z.1.2 = X w.1.2 →
    Y z.2.1 = Y w.2.1 → Y z.2.2 = Y w.2.2 → tag (ofPair z) = tag (ofPair w)
def weighty (P : Finset ℂ) (X : ℂ → ι) (N : ℝ) (x : ℂ) :=
  (P.card:ℝ) ≤ loads P X x * N
def occupied (P : Finset ℂ) (X : ℂ → ι) (N : ℝ) :=
  (P.image X).filter fun i => (P.card:ℝ) ≤ freq P X i * N
theorem occupied_card (hn : 0 < P.card) (X : ℂ → ι) (hN : 0 ≤ N) :
    ((occupied P X N).card:ℝ) ≤ N :=
  supported_card (Nat.cast_pos.mpr hn) le_rfl hN (fun _ hi => (mem_filter.mp hi).2)
theorem weighty.mem {x : ℂ} (h : weighty P X N x) (hx : x ∈ P) :
    X x ∈ occupied P X N := mem_filter.mpr ⟨mem_image_of_mem _ hx,h⟩
theorem weighty.mono {x : ℂ} (h : weighty P X N x) (he : N ≤ B) :
    weighty P X B x :=
  le_trans h (mul_le_mul_of_nonneg_left he (freq_nonneg ..))
set_option maxHeartbeats 1600000 in
theorem codes (hn : 0 < P.card) (a : A ⊆ Motion.all P)
    (t : determined A X Y tag) (hN : 0 ≤ N)
    (hf : ∀ z ∈ A, weighty P X N z.1.1 ∧ weighty P X N z.1.2 ∧
      weighty P Y N z.2.1 ∧ weighty P Y N z.2.2) :
    ((A.image fun z => tag (ofPair z)).card:ℝ) ≤ N^4 := by
  let f := fun z : Comparison => ((X z.1.1,X z.1.2),(Y z.2.1,Y z.2.2))
  let U := occupied P X N
  let V := occupied P Y N
  have hh : A.image f ⊆ (U ×ˢ U) ×ˢ (V ×ˢ V) := by
    apply image_subset_iff.mpr
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hf z hz
    obtain ⟨hs,ht,_⟩ := mem_comparisons.mp (a hz)
    obtain ⟨hs₁,hs₂,-⟩ := mem_offDiag.mp hs
    obtain ⟨ht₁,ht₂,-⟩ := mem_offDiag.mp ht
    exact mem_product.mpr ⟨mem_product.mpr ⟨h₁.mem hs₁,h₂.mem hs₂⟩,
      mem_product.mpr ⟨h₃.mem ht₁,h₄.mem ht₂⟩⟩
  have hx : ((A.image f).card:ℝ) ≤ N^4 := by
    apply (Nat.cast_le.mpr (card_le_card hh)).trans
    simp only [card_product,Nat.cast_mul]
    rw [show N^4=N*N*(N*N) by ring]
    have := occupied_card hn X hN
    have := occupied_card hn Y hN
    exact mul_le_mul (mul_le_mul (occupied_card hn X hN) (occupied_card hn X hN)
      (Nat.cast_nonneg _) hN) (mul_le_mul (occupied_card hn Y hN) (occupied_card hn Y hN)
      (Nat.cast_nonneg _) hN) (by positivity) (by positivity)
  rw [← mul_one (N^4)]
  apply Spatial.image_by _ hx zero_le_one
  intro T ht he
  suffices (T.image fun z => tag (ofPair z)).card ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
  have e := he z hz w hw
  simp only [f,Prod.mk.injEq] at e
  exact t _ (ht hz) _ (ht hw) e.1.1 e.1.2 e.2.1 e.2.2
theorem weighty.alloc {x : ℂ} (h : weighty P X N x) (h₀ : 2*N*Z^2 ≤ H) :
    2*P.card*Z^2 ≤ H*loads P X x := by
  linarith only [mul_le_mul_of_nonneg_right (show (P.card:ℝ) ≤ loads P X x * N from h)
    (sq_nonneg Z),mul_le_mul_of_nonneg_right h₀ (show 0 ≤ loads P X x from freq_nonneg ..)]
theorem weighty.fit {x y : ℂ} (h : weighty P X N x) (hN : 0 ≤ N)
    (e : comparable Z (loads P X x) (loads P Y y)) :
    weighty P Y (N*Z^4) y := by
  unfold weighty at *
  linarith only [h,mul_le_mul_of_nonneg_right e.1 hN]
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {X : ℂ → ι} {Y : ℂ → κ} {tag : Motion → α} {N : ℝ}
theorem weighty.move {x y : ℂ} (r : Regular P C H)
    (h : weighty P X N x) (hN : 0 ≤ N) (h₀ : 2*N*Z^2 ≤ H)
    (e : shield P H Z (loads P X x) (loads P Y y)) :
    weighty P Y (N*Z^4) y :=
  h.fit hN (e ((h.alloc h₀).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (freq_nonneg ..)) (by linarith [r.size] : 0 ≤ H))))
theorem shield.symm {a b : ℝ} (h : shield P H Z a b) : shield P H Z b a := by
  intro he
  rw [add_comm] at he
  exact ⟨(h he).2,(h he).1⟩
set_option maxHeartbeats 1600000 in
theorem tag_bound (r : Regular P C H) (a : Both P H A) (b : Link A X Y)
    (t : determined A X Y tag) (hz : 2 ≤ Z) (hN : 0 ≤ N)
    (h₀ : 2*N*Z^6 ≤ H) (hs : ∀ z ∈ A, weighty P X N z.1.1) :
    ∃ F ⊆ A, (A.card:ℝ) ≤ F.card + 192*Z⁻¹*scale P C ∧
      ((F.image fun z => tag (ofPair z)).card:ℝ) ≤ (N*Z^8)^4 := by
  have hp : 0 < Z := by linarith
  have h₁ : 2*N*Z^2 ≤ H := le_trans (by gcongr; linarith; norm_num) h₀
  have h₂ : 2*(N*Z^4)*Z^2 ≤ H := by linarith only [h₀]
  have h₃ : N ≤ N*Z^8 := le_mul_of_one_le_right hN (one_le_pow₀ (by linarith))
  have h₄ : N*Z^4 ≤ N*Z^8 := by gcongr; linarith; norm_num
  obtain ⟨D,hd,he,he'⟩ := retain (protect P H Z X Y) (F:=A)
    (d:=64*Z⁻¹*scale P C) fun _ hs =>
      protection_cost r (a.direct.mono hs) (b.direct.mono hs) hz
  obtain ⟨E,ht,hf,hf'⟩ := retain_image (F:=D) opposite_injective (protect P H Z X Y)
    (d:=64*Z⁻¹*scale P C) fun _ hs => protection_cost r
      (a.other.mono (hs.trans (image_mono _ hd))) (b.other.mono (hs.trans (image_mono _ hd))) hz
  obtain ⟨F,hu,hg,hg'⟩ := retain_image (F:=E) Cells.flip_inj (protect P H Z X Y)
    (d:=64*Z⁻¹*scale P C) fun _ hs => protection_cost r
      (a.flip.mono (hs.trans (image_mono _ (ht.trans hd))))
      (b.flip.mono (hs.trans (image_mono _ (ht.trans hd)))) hz
  have hv := hu.trans (ht.trans hd)
  refine ⟨F,hv,by linarith only [he',hf',hg'],?_⟩
  apply codes r.nonempty (hv.trans a.direct.all)
    (show determined F X Y tag from fun _ h _ h' => t _ (hv h) _ (hv h')) (by positivity)
  intro z hz
  have hx := hs _ (hv hz)
  have hh : weighty P Y (N*Z^4) z.2.1 := hx.move r hN h₁ (he _ (ht (hu hz)))
  have hi : weighty P Y (N*Z^4) z.2.2 := hx.move r hN h₁ (hf _ (hu hz))
  refine ⟨hx.mono h₃,?_,hh.mono h₄,hi.mono h₄⟩
  rw [show N*Z^8 = N*Z^4*Z^4 by ring]
  exact hh.move r (by positivity) h₂ (shield.symm (hg _ hz))
theorem tag_cost (r : Regular P C H) (a : Both P H A) (b : Link A X Y)
    (t : determined A X Y tag) (hz : 2 ≤ Z) (hN : 0 ≤ N)
    (h₀ : 2*N*Z^6 ≤ H) (hs : ∀ z ∈ A, weighty P X N z.1.1)
    (hd : 0 ≤ δ)
    (hm : ∀ F ⊆ A, (∀ z ∈ F, ∀ w ∈ F, tag (ofPair z) = tag (ofPair w)) →
      (F.card:ℝ) ≤ δ) :
    (A.card:ℝ) ≤ (N*Z^8)^4 * δ + 192*Z⁻¹*scale P C := by
  obtain ⟨F,hF,h₁,h₂⟩ := tag_bound r a b t hz hN h₀ hs
  exact h₁.trans (add_le_add (Spatial.count_by (f:=fun z => tag (ofPair z))
    (fun _ hx => mem_image_of_mem (fun z => tag (ofPair z)) hx) h₂ hd (fun _ he => hm _ (he.trans hF))) le_rfl)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
def threshold (P : Finset ℂ) (C Z : ℝ) := 1024*Z⁻¹*scale P C
structure Bed (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (C H K Q Z : ℝ) : Prop extends Regular P C H where
  side₁ : U ⊆ P
  side₂ : V ⊆ P
  base : 1024 ≤ Z
  broad : 256 ≤ Q
  big₁ : 2*(P.card:ℝ) ≤ Z*U.card
  big₂ : 2*(P.card:ℝ) ≤ Z*V.card
  room : K^2 ≤ H
  cap : K ≤ P.card
  tests : Tests P H K (Q^2) (threshold P C Z) (U ×ˢ V) I F
structure Room (K Z B : ℝ) : Prop where
  base : 1024 ≤ Z
  large : Z^1000 ≤ B
  space : B^512 ≤ K
theorem Room.zpos (h : Room K Z B) : 0 < Z := by linarith [h.base]
theorem Room.pow (h : Room K Z B) {i : ℕ} (hi : i ≤ 1000) : Z^i ≤ B :=
  (pow_le_pow_right₀ (by linarith [h.base] : 1 ≤ Z) hi).trans h.large
theorem Room.ge (h : Room K Z B) : Z ≤ B := by simpa using h.pow (i:=1) (by decide)
theorem Room.bpos (h : Room K Z B) : 0 < B := h.zpos.trans_le h.ge
theorem Room.ble (h : Room K Z B) : 1024 ≤ B := h.base.trans h.ge
theorem Room.out (h : Room K Z B) {i : ℕ} (hi : i ≤ 512) : B^i ≤ K :=
  (pow_le_pow_right₀ (by linarith [h.ble] : 1 ≤ B) hi).trans h.space
theorem Room.top (h : Room K Z B) : B ≤ K := by simpa using h.out (i:=1) (by decide)
theorem Room.kpos (h : Room K Z B) : 0 < K := h.bpos.trans_le h.top
variable (a : Bed P U V I F C H K Q Z)
theorem Bed.zpos (a : Bed P U V I F C H K Q Z) : 0 < Z := by linarith [a.base]
theorem Bed.npos (a : Bed P U V I F C H K Q Z) : (0:ℝ) < P.card :=
  Nat.cast_pos.mpr a.nonempty
theorem Bed.first (a : Bed P U V I F C H K Q Z) : U.Nonempty := by
  apply card_pos.mp
  exact Nat.cast_pos.mp (pos_of_mul_pos_right
    ((by linarith [a.npos] : (0:ℝ) < 2*P.card).trans_le a.big₁) a.zpos.le)
theorem Bed.large (a : Bed P U V I F C H K Q Z) (h : Room K Z B) :
    K ≤ H := (le_self_pow₀ (by linarith [h.ble,h.top] : 1 ≤ K) (by decide)).trans a.room
theorem Bed.lowCost (a : Bed P U V I F C H K Q Z) {M : ℝ} (hm : M ≤ 1024) :
    M*Z⁻¹*scale P C ≤ threshold P C Z :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (inv_nonneg.mpr a.zpos.le)) (scale_nn P a.pos)
set_option maxHeartbeats 1600000 in
theorem Bed.mass (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    {X : ℂ → ι} {v : ℝ} (hb : AlignedOn P H (U ×ˢ V) X I F)
    (hv : Median U (loads P X) v) (hm : (P.card:ℝ)*Z^16 ≤ K*v) :
    Most U Q 2 (fun x => Band (Z^16) v (loads P X x)) ∧
    Most V Q 2 (fun x => Band (Z^16) v (loads P X x)) := by
  have hz := h.zpos
  have hp : 0 < v := pos_of_mul_pos_right
    ((mul_pos a.npos (pow_pos hz 16)).trans_le hm) h.kpos.le
  have hh := a.tests.hits a.toRegular hb (by linarith [a.base]) (a.lowCost (by norm_num))
    (by linarith [h.ble,h.top]) (by linarith [a.broad])
  apply hh.bands (by linarith [a.size]) (by linarith [a.base]) (by linarith [a.broad]) hv
  apply le_trans _ (hm.trans (mul_le_mul_of_nonneg_right (a.large h) hp.le))
  rw [show (16:ℕ) = 2+14 by decide,pow_add,← mul_assoc]
  have : 2 ≤ Z^2 := by nlinarith [a.base]
  linarith only [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ P.card*Z^14)]
theorem Bed.fire (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    {U' V' : Finset ℂ} (hu : U' ⊆ U) (hv : V' ⊆ V)
    (hs : U.card ≤ 256*U'.card) (ht : V.card ≤ 256*V'.card) :
    ∃ i ∈ I, Many P H (threshold P C Z) (U' ×ˢ V') (F i) := by
  apply a.tests _ (product_subset_product hu hv) ((Tiled.rect _ _).mono (by linarith [h.ble,h.top]))
  have h₁ : (U.card:ℝ) ≤ 256*U'.card := by exact_mod_cast hs
  have h₂ : (V.card:ℝ) ≤ 256*V'.card := by exact_mod_cast ht
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,sq,mul_mul_mul_comm]
  exact mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg _)))
    (h₂.trans (mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    (mul_nonneg (by linarith [a.broad]) (Nat.cast_nonneg _))
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable [AddCommGroup ι] [AddCommGroup κ] {X Y : ℂ → ι}
    {pr q : ι →+ κ} {φ : Motion → ι ≃+ ι} {N : ℝ}
theorem transports.mono (h : transports G U V X Y φ) {G' : Finset Motion} {U' V' : Finset ℂ}
    (hg : G' ⊆ G) (hu : U' ⊆ U) (hv : V' ⊆ V) : transports G' U' V' X Y φ :=
  fun _ g _ x h₁ _ y h₂ => h _ (hg g) _ (hu x) (hv h₁) _ (hu y) (hv h₂)
theorem TestWindow.fixed (r : Regular P C H) (a : Good P H A) (w : TestWindow P U H (δ^2) X pr q)
    (hu : U ⊆ P) (hf : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : ∀ g ∈ A.image ofPair, keeps (φ g) pr)
    (hk' : ∀ g ∈ A.image ofPair, keeps (φ g) q)
    (ha : ∀ z ∈ A, ∀ y ∈ A, agrees pr q (φ (ofPair z)) (φ (ofPair y)))
    (hd : 0 ≤ δ) (hd' : 2*δ^2 ≤ 1) :
    (A.card:ℝ) ≤ 128*δ*scale P C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · have := scale_nn P r.pos
    simp only [card_empty,Nat.cast_zero]; positivity
  apply cost_first r a _ hd
  apply w.cost (f:=left) r a hu Subset.rfl
    (fun _ hz => mem_product.mpr ⟨hf _ hz,(a.sides.inside _ hz).2⟩)
    h (hk' _ (mem_image_of_mem _ hy)) hk _ (sq_nonneg _) hd'
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ha _ hz _ hy
variable {X₀ Y₀ : ℂ → κ} {tag : Motion → α}
set_option maxHeartbeats 1600000 in
theorem TestWindow.tagged (r : Regular P C H) (a : Both P H A) (w : TestWindow P U H (δ^2) X pr q)
    (hu : U ⊆ P) (hf : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : ∀ g ∈ A.image ofPair, keeps (φ g) pr)
    (hk' : ∀ g ∈ A.image ofPair, keeps (φ g) q)
    (b : Link A X₀ Y₀) (t : determined A X₀ Y₀ tag)
    (ha : ∀ z ∈ A, ∀ y ∈ A, tag (ofPair z) = tag (ofPair y) →
      agrees pr q (φ (ofPair z)) (φ (ofPair y)))
    (hz : 2 ≤ Z) (hN : 0 ≤ N) (h₀ : 2*N*Z^6 ≤ H)
    (hs : ∀ z ∈ A, weighty P X₀ N z.1.1)
    (hd : 0 ≤ δ) (hd' : 2*δ^2 ≤ 1) :
    (A.card:ℝ) ≤ (N*Z^8)^4 * (128*δ*scale P C) + 192*Z⁻¹*scale P C := by
  have := scale_nn P r.pos
  apply tag_cost r a b t hz hN h₀ hs (by positivity)
  intro F hF he
  have hh := image_mono ofPair hF
  exact w.fixed r (a.direct.mono hF) hu (fun _ hz => hf _ (hF hz))
    (h.mono hh Subset.rfl Subset.rfl) (fun _ hg => hk _ (hh hg))
    (fun _ hg => hk' _ (hh hg)) (fun _ hx _ hy => ha _ (hF hx) _ (hF hy) (he _ hx _ hy)) hd hd'
structure Ladder (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (H B : ℝ) (X : ℕ → ℂ → ι) (pr : ι →+ ι) : Prop where
  step : ∀ m, pr ∘ X (m+1) = X m
  first : ((U.image (X 1)).card:ℝ) ≤ B
  deep : ∀ᶠ m : ℕ in Filter.atTop, Set.InjOn (X m) (P : Set ℂ)
  align : ∀ m, AlignedOn P H (U ×ˢ V) (X m) I F
  angles : ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ U ×ˢ V) →
    (∀ z ∈ A, z.2 ∈ F i) → ∀ m : ℕ, ∃ (Y W : ℂ → ι) (φ : Motion → ι ≃+ ι)
      (tag : Motion → ι → ι), Link A (X 1) Y ∧ determined A (X 1) Y tag ∧
      transports (A.image ofPair) U P (X (m+1)) W φ ∧
      (∀ g ∈ A.image ofPair, keeps (φ g) pr) ∧
      ∀ z ∈ A, ∀ y ∈ A, tag (ofPair z) = tag (ofPair y) →
        agrees pr (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair y))
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable {N : ℝ} {U' : Finset ℂ} {X : ℂ → ι}
theorem sum_loads (hu : U ⊆ P) (hn : 0 ≤ N)
    (he : ∀ x ∈ U, loads P X x*N ≤ B) :
    (U.card:ℝ)*N ≤ (U.image X).card * B := by
  rw [← freq_sum (show ∀ x ∈ U, X x ∈ U.image X from fun _ h => mem_image_of_mem _ h),
    sum_mul,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))) hn) (he _ hx)
theorem Bed.many_heavy (a : Bed P U V I F C H K Q Z) (hn : 0 < N)
    (he : 8*Z*(U.image X).card ≤ N) : Most U 16 1 (weighty P X N) := by
  intro E hE hh
  have hz := a.zpos
  have hc := sum_loads (X:=X) (hE.trans a.side₁) hn.le
    (B:=P.card) (fun _ h => le_of_not_ge (hh _ h))
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (image_mono X hE))
  rw [one_mul]
  apply le_of_mul_le_mul_right _ hn
  linarith only [hc,mul_le_mul_of_nonneg_right a.big₁ (Nat.cast_nonneg (α:=ℝ) (U.image X).card),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) U.card),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) P.card)]
theorem last_index (p : ℕ → Prop) (h : p 1) (he : ∀ᶠ m : ℕ in Filter.atTop, ¬p m) :
    ∃ m : ℕ, 1 ≤ m ∧ p m ∧ ¬p (m+1) := by
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp he
  let n := b+1
  have hn : 1 ≤ n := by omega
  refine ⟨Nat.findGreatest p n,Nat.le_findGreatest hn h,Nat.findGreatest_spec hn h,?_⟩
  by_cases hc : Nat.findGreatest p n+1 ≤ n
  · exact Nat.findGreatest_is_greatest (by omega) hc
  · exact hb _ (by omega)
theorem Bed.median_min (a : Bed P U V I F C H K Q Z) {v : ℝ}
    (he : Most U 16 1 (weighty P X N)) (hn : 0 ≤ N)
    (hv : Median U (loads P X) v) : (P.card:ℝ) ≤ v*N := by
  by_contra! hs
  have hh := he _ (filter_subset (fun i => loads P X i ≤ v) U)
    (fun _ hx => not_le.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mem_filter.mp hx).2 hn) hs))
  have := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr a.first)
  linarith only [hv.below,hh,this]
variable [AddCommGroup ι] {X : ℕ → ℂ → ι} {pr : ι →+ ι}
theorem Ladder.light (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) : Most U 16 1 (weighty P (X 1) (B^2)) := by
  have hp := h.bpos
  apply a.many_heavy (by positivity)
  rw [sq B]
  exact mul_le_mul ((by linarith [h.base,mul_le_mul_of_nonneg_left h.base h.zpos.le] : 8*Z ≤ Z^2).trans
    (h.pow (by decide))) l.first (Nat.cast_nonneg _) hp.le
set_option maxHeartbeats 1600000 in
theorem Ladder.last (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ v w : ℝ, Median U (loads P (X m)) v ∧
      Median U (loads P (X (m+1))) w ∧ (P.card:ℝ) ≤ v*B^256 ∧ w*B^256 < P.card := by
  have hp := h.bpos
  let p := fun m => ∃ v, Median U (loads P (X m)) v ∧ (P.card:ℝ) ≤ v*B^256
  have h₁ : p 1 := by
    obtain ⟨v,hv⟩ := exists_median a.first (loads P (X 1))
    have hh := a.median_min (l.light a h) (sq_nonneg _) hv
    have hv' : 0 ≤ v := nonneg_of_mul_nonneg_left (a.npos.le.trans hh) (by positivity)
    exact ⟨_,hv,hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith [h.ble] : 1 ≤ B) (by decide)) hv')⟩
  have he : ∀ᶠ m : ℕ in Filter.atTop, ¬p m := by
    filter_upwards [l.deep] with m hm
    rintro ⟨v,hv,hv'⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv.value
    have ht : loads P (X m) x ≤ 1 := by
      unfold loads freq
      rw [Nat.cast_le_one]
      exact card_le_one.mpr fun y hy z hz => hm (mem_filter.mp hy).1 (mem_filter.mp hz).1
        ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    have hh : B^256 < B^512 :=
      pow_lt_pow_right₀ (by linarith [h.ble]) (by decide)
    linarith only [hv',hh,h.space,a.cap,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ B^256)]
  obtain ⟨m,hm,⟨v,hv,hv'⟩,hh⟩ := last_index p h₁ he
  obtain ⟨w,hw⟩ := exists_median a.first (loads P (X (m+1)))
  exact ⟨m,hm,v,w,hv,hw,hv',lt_of_not_ge fun ht => hh ⟨_,hw,ht⟩⟩
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable {v w : ℝ} {m : ℕ} {U' : Finset ℂ} {X : ℕ → ℂ → ι}
    [AddCommGroup ι] {pr : ι →+ ι}
theorem Bed.margin (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hv : (P.card:ℝ) ≤ v*B^256) : (P.card:ℝ)*Z^16 ≤ K*v := by
  have hp := h.bpos
  have h₀ : 0 ≤ v := nonneg_of_mul_nonneg_left (a.npos.le.trans hv) (by positivity)
  calc
    _ ≤ v*B^256*B := mul_le_mul hv (h.pow (by decide)) (by positivity) (by positivity)
    _ = B^257*v := by rw [show (257:ℕ)=256+1 by decide,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.out (by decide)) h₀
set_option maxHeartbeats 1600000 in
theorem Ladder.jump_set (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) (hv : Median U (loads P (X m)) v)
    (hw : Median U (loads P (X (m+1))) w) (hx : (P.card:ℝ) ≤ v*B^256)
    (hy : w*B^256 < P.card) (hz : (P.card:ℝ) ≤ v*B^128) :
    ∃ D ⊆ U, U.card ≤ 4*D.card ∧ (∀ x ∈ D, weighty P (X 1) (B^2) x) ∧
      (∀ x ∈ D, weighty P (X m) (B^129) x) ∧
      (∀ x ∈ D, loads P (X (m+1)) x * B^256 ≤ P.card) := by
  have hp := h.bpos
  have hm := (a.mass h (l.align _) hv (a.margin h hx)).1
  have ht : Most U 16 1 (weighty P (X m) (B^129)) := by
    intro D hd he
    have h₀ := hm D hd (by
      intro x hx' hb
      apply he _ hx'
      apply le_trans hz
      have h₁ := hb.1.trans (mul_le_mul_of_nonneg_right (h.pow (by decide))
        (show 0 ≤ loads P (X m) x from freq_nonneg ..))
      rw [show (129:ℕ)=128+1 by decide,pow_succ]
      exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ B^128)).trans_eq (by ring))
    linarith only [h₀,mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg (α:=ℝ) D.card),
      Nat.cast_nonneg (α:=ℝ) D.card]
  let E := U.filter fun x => loads P (X (m+1)) x ≤ w
  let good := fun x => weighty P (X 1) (B^2) x ∧ weighty P (X m) (B^129) x
  let D := E.filter good
  have h₁ : D ⊆ U := (filter_subset ..).trans (filter_subset ..)
  have h₂ (x) (hx : x ∈ D) : good x := (mem_filter.mp hx).2
  refine ⟨D,h₁,?_,fun _ hx => (h₂ _ hx).1,fun _ hx => (h₂ _ hx).2,?_⟩
  · have hh := ((l.light a h).inter ht) _ (sdiff_subset.trans (filter_subset _ U) : E \ D ⊆ U)
      fun x hx hg => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hg⟩)
    have he : (U.card:ℝ) ≤ 2*E.card := hw.below
    have hd := card_sdiff_add_card_eq_card (filter_subset good E)
    have h₃ : ((E \ D).card:ℝ) + D.card = E.card := by exact_mod_cast hd
    suffices (U.card:ℝ) ≤ 4*D.card by exact_mod_cast this
    linarith only [hh,he,h₃,Nat.cast_nonneg (α:=ℝ) U.card]
  · intro x hx
    exact (mul_le_mul_of_nonneg_right (mem_filter.mp (mem_filter.mp hx).1).2
      (by positivity : 0 ≤ B^256)).trans hy.le
set_option maxHeartbeats 1600000 in
theorem Ladder.window (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) (hs : U' ⊆ U)
    (hx : ∀ x ∈ U', weighty P (X m) (B^129) x)
    (hy : ∀ x ∈ U', loads P (X (m+1)) x * B^256 ≤ P.card) :
    TestWindow P U' H ((B^16)⁻¹^2) (X (m+1)) pr (AddMonoidHom.id ι) := by
  have hp := h.bpos
  have hb : 1 ≤ B := by linarith [h.ble]
  have h₁ : ((U'.image (X m)).card:ℝ) ≤ B^129 := by
    apply supported_card (f:=X m) a.npos le_rfl (by positivity)
    intro i hi
    obtain ⟨x,hh,rfl⟩ := mem_image.mp hi
    exact hx _ hh
  constructor <;> rw [l.step]
  · rw [inv_pow,← pow_mul,le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ B^32*(B*B^129) := by gcongr <;> norm_num <;> linarith [h.ble]
      _ = B^162 := by ring
      _ ≤ H := (h.out (by decide)).trans (a.large h)
  · intro x h'
    have hv : freq U' ((AddMonoidHom.id ι) ∘ X (m+1)) ((AddMonoidHom.id ι) (X (m+1) x)) ≤
        loads P (X (m+1)) x := by
      change freq U' (X (m+1)) _ ≤ _
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hs.trans a.side₁)))
    rw [← pow_mul,inv_pow,← pow_mul,le_inv_mul_iff₀ (by positivity)]
    apply le_trans _ (hy x h')
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul h₁ hv (freq_nonneg ..)
      (by positivity)) (by positivity : 0 ≤ B^(16*(2*2))))
    rw [← mul_assoc,← pow_add,mul_comm _ (loads _ _ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (freq_nonneg ..)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
theorem Room.cost (h : Room K Z B) (hs : 0 ≤ s) :
    (B^2*Z^8)^4 * (128*(B^16)⁻¹*s) + 192*Z⁻¹*s ≤ 1024*Z⁻¹*s := by
  have hp := h.bpos
  have hz := h.zpos
  have he : (B^2*Z^8)^4 * (B^16)⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) hz,one_mul]
    calc
      _ ≤ (B^2*B)^4*B := by
        have : Z^8 ≤ B := h.pow (by decide)
        have := h.ge
        gcongr
      _ = B^13 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith [h.ble]) (by decide)
  linarith only [mul_le_mul_of_nonneg_right he hs,mul_nonneg (inv_nonneg.mpr hz.le) hs]
variable {m : ℕ} {v w : ℝ} {X : ℕ → ℂ → ι}
    [AddCommGroup ι] {pr : ι →+ ι}
set_option maxHeartbeats 1600000 in
theorem Ladder.smooth (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) (hv : Median U (loads P (X m)) v)
    (hw : Median U (loads P (X (m+1))) w) (hx : (P.card:ℝ) ≤ v*B^256)
    (hy : w*B^256 < P.card) : v*B^128 < P.card := by
  by_contra! hz
  obtain ⟨D,hd,h₁,h₂,h₃,h₄⟩ := l.jump_set a h hv hw hx hy hz
  have hp := h.bpos
  obtain ⟨i,hi,A,b,hs,ht,hA⟩ := a.fire h hd (show V ⊆ V from Subset.rfl) (by omega) (by omega)
  obtain ⟨Y,W,φ,t,hl,he,hf,hk,hh⟩ := l.angles _ hi A b
    (fun _ hz => product_subset_product hd Subset.rfl (hs _ hz)) ht m
  have hf' (z) (hz : z ∈ A) := (mem_product.mp (hs z hz)).1
  have h₀ : 2*B^2*Z^6 ≤ H := calc
    _ ≤ B*B^2*B := by
      have : Z^6 ≤ B := h.pow (by decide)
      have : 2 ≤ B := by linarith [h.ble]
      gcongr
    _ = B^4 := by ring
    _ ≤ _ := (h.out (by decide)).trans (a.large h)
  have hv' : 2*((B^16)⁻¹)^2 ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,← pow_mul]
    exact le_trans (by linarith [h.ble] : 2 ≤ B)
      (le_self_pow₀ (by linarith [h.ble]) (by decide))
  have ht' := (l.window a h hd h₃ h₄).tagged a.toRegular b (hd.trans a.side₁) hf'
    (hf.mono Subset.rfl hd Subset.rfl) hk
    (fun g _ x => (map_eq_zero_iff (φ g) (φ g).injective)) hl he hh
    (by linarith [a.base]) (sq_nonneg B) h₀ (fun _ hz => h₂ _ (hf' _ hz)) (by positivity) hv'
  exact hA.not_ge (ht'.trans (h.cost (scale_nn P a.pos)))
def depthRange (P : Finset ℂ) (B : ℝ) (X : ℂ → ι) (x : ℂ) :=
  weighty P X (B^257) x ∧ loads P X x * B^127 ≤ P.card
set_option maxHeartbeats 1600000 in
theorem Ladder.depth (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) :
    ∃ m : ℕ, 1 ≤ m ∧ Most U Q 2 (depthRange P B (X m)) := by
  obtain ⟨m,hm,v,w,hv,hw,hx,hy⟩ := l.last a h
  have h₀ := l.smooth a h hv hw hx hy
  have hp := h.bpos
  have hz := h.zpos
  have hv' : 0 ≤ v := nonneg_of_mul_nonneg_left (a.npos.le.trans hx) (by positivity)
  refine ⟨_,hm,((a.mass h (l.align _) hv (a.margin h hx)).1).mono ?_⟩
  intro x _ hh
  have hn : 0 ≤ loads P (X m) x := freq_nonneg ..
  constructor
  · have ht := hh.1.trans (mul_le_mul_of_nonneg_right (h.pow (by decide)) hn)
    apply le_trans hx
    exact (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ B^256)).trans_eq (by ring)
  · have ht := hh.2.trans (mul_le_mul_of_nonneg_right (h.pow (by decide)) hv')
    exact (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ B^127)).trans ((by ring : B*v*B^127 = v*B^128).le.trans h₀.le)
end Erdos89.Local
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable {N M : ℝ} {J : Finset κ} {X : ℂ → ι} {v : ℝ}
-- BurstCount
set_option maxHeartbeats 1600000 in
theorem Bed.joint_min (a : Bed P U V I F C H K Q Z)
    (hv : Median U (loads P X) v)
    (h : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N) :
    (P.card:ℝ) ≤ 2*Z*N*v := by
  obtain ⟨D,hd,he,hh⟩ := h
  let T := U.filter fun i => loads P X i ≤ v
  have ht : T ⊆ U := filter_subset ..
  have hs : T \ D ⊆ U \ D := sdiff_subset_sdiff ht Subset.rfl
  have he' := card_le_card hs
  have hl : (U.card:ℝ) ≤ 4*(T ∩ D).card := by
    have ht' : U.card ≤ 2*T.card := by exact_mod_cast hv.below
    have hc := card_sdiff_add_card_inter T D
    exact_mod_cast (show U.card ≤ 4*(T ∩ D).card by omega)
  have hn : 0 ≤ v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv.value
    exact freq_nonneg ..
  have hp := a.zpos
  have hc := sum_loads (X:=X) ((inter_subset_left (s₂:=D)).trans (ht.trans a.side₁))
    (N:=1) zero_le_one (B:=v)
    (fun _ hx => by rw [mul_one]; exact (mem_filter.mp (mem_inter.mp hx).1).2)
  have hy := (Nat.cast_le.mpr (card_le_card (image_mono X (inter_subset_right (s₁:=T))))).trans hh
  rw [mul_one] at hc
  have h' := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hy hn))
    (by norm_num : (0:ℝ) ≤ 4)
  linarith only [a.big₁,mul_le_mul_of_nonneg_left (hl.trans h') hp.le]
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable {β : Type*} [Fintype β] [DecidableEq β] {G : β → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, DecidableEq (G i)] {X : ℂ → ∀ i, G i}
set_option maxHeartbeats 1600000 in
theorem joint_wide (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    {Y : ℂ → ι} (hY : Most U Q 2 (depthRange P B Y))
    {D : Finset ℂ} (hd : D ⊆ U) (he : U.card ≤ 4*D.card) :
    B^125 ≤ (D.image Y).card := by
  let E := D.filter (depthRange P B Y)
  have h₀ := hY (D \ E) (sdiff_subset.trans hd) fun _ hx hp =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
  have h₁ : (U.card:ℝ) ≤ 8*E.card := by
    have h₂ : ((D \ E).card:ℝ)+E.card = D.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show E ⊆ D from filter_subset ..)
    have h₃ : (U.card:ℝ) ≤ 4*D.card := by exact_mod_cast he
    linarith only [h₀,h₂,h₃,Nat.cast_nonneg (α:=ℝ) U.card,
      mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg (α:=ℝ) (D \ E).card)]
  have hz := h.zpos
  have hp := h.bpos
  have h₂ := sum_loads (X:=Y) ((show E ⊆ D from filter_subset ..).trans
    (hd.trans a.side₁)) (B:=P.card) (N:=B^127) (by positivity)
    (fun _ hx => (mem_filter.mp hx).2.2)
  have h₃ : (P.card:ℝ) ≤ E.card*B^2 := by
    have h₄ : 4*Z ≤ B^2 := by nlinarith [h.ge,h.base]
    linarith only [a.big₁,mul_le_mul_of_nonneg_left h₁ hz.le,
      mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) E.card)]
  have h₅ : ((E.image Y).card:ℝ) ≤ (D.image Y).card :=
    Nat.cast_le.mpr (card_le_card (image_mono _ (filter_subset ..)))
  exact le_of_mul_le_mul_right (by
    linarith only [h₂,mul_le_mul_of_nonneg_right h₅ a.npos.le,
      mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ B^125)]) a.npos
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable {N v : ℝ} {X : ℂ → ι} {D : Finset ℂ}
theorem Room.median_room (h : Room K Z B) (hn : 0 ≤ N) (hs : B*N ≤ K)
    (hr : R ≤ 2*Z*N) {i : ℕ} (hi : i ≤ 998) :
    Z^i*R ≤ K := by
  have hz := h.zpos
  have he : 2*Z^i*Z ≤ B := by
    calc
      _ ≤ Z*Z^i*Z := by
        have : 2 ≤ Z := by linarith [h.base]
        gcongr
      _ = Z^(i+2) := by rw [pow_add]; ring
      _ ≤ _ := h.pow (by omega)
  exact (mul_le_mul_of_nonneg_left hr (pow_nonneg hz.le i)).trans
    (by linarith only [mul_le_mul_of_nonneg_right he hn,hs])
theorem Room.range (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hn : 0 ≤ N) (hs : B*N ≤ K) (hp : 0 < R) (hr : R ≤ 2*Z*N) :
    Range P H R (Z^16) := by
  have hz := h.zpos
  have hz' : 2 ≤ Z := by linarith [h.base]
  refine ⟨hz'.trans (le_self_pow₀ (by linarith) (by decide)),hp,?_,a.nonempty⟩
  calc
    _ ≤ Z*R*(Z^16)^3 := by gcongr
    _ = Z^49*R := by ring
    _ ≤ _ := (h.median_room hn hs hr (by decide)).trans (a.large h)
theorem Band.balanced (h : Band (Z^16) v s) (hv : 0 < v) :
    Local.balanced (P.card/v) (Z^16) P.card s := by
  unfold Local.balanced
  rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hv,div_mul_eq_mul_div,div_le_iff₀ hv]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) P.card)],
    by linarith only [mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) P.card)]⟩
theorem band_side (h : Room K Z B) (hv : 0 < v)
    (hu : D ⊆ P) (hs : 2*(P.card:ℝ) ≤ Z*D.card)
    (he : Most D Q 2 (fun x => Band (Z^16) v (loads P X x))) (hq : 256 ≤ Q) :
    ∃ E ⊆ D, (D.card:ℝ) ≤ 2*E.card ∧ Side P E (P.card/v) (Z^16) X := by
  have hz := h.zpos
  have h₀ := he.half (by linarith) (by linarith)
  refine ⟨_,filter_subset ..,h₀,(filter_subset ..).trans hu,?_,
    fun _ hx => (mem_filter.mp hx).2.balanced hv⟩
  have hh := mul_le_mul_of_nonneg_left h₀ hz.le
  exact le_trans (by linarith only [hs,hh]) (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith [h.base] : 1 ≤ Z) (show (16:ℕ) ≠ 0 by decide)) (Nat.cast_nonneg _))
variable [AddCommGroup ι]
set_option maxHeartbeats 1600000 in
theorem Bed.patch (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hb : compatible P H (U ×ˢ V) X I F)
    (h₀ : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N)
    (hn : 0 ≤ N) (hs : B*N ≤ K) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, ∃ R : ℝ, U.card ≤ 4*U'.card ∧ V.card ≤ 4*V'.card ∧
      R ≤ 2*Z*N ∧ Range P H R (Z^16) ∧
      Patch P U' V' R (Z^16) X ((U' ∪ V').image X) := by
  obtain ⟨v,hv⟩ := exists_median a.first (loads P X)
  have hz := h.zpos
  have hx := a.joint_min hv h₀
  have hp : 0 < v := pos_of_mul_pos_right (a.npos.trans_le hx) (by positivity)
  have hr := (div_le_iff₀ hp).mpr hx
  have hR := h.range a hn hs (div_pos a.npos hp) hr
  have hm : (P.card:ℝ)*Z^16 ≤ K*v := by
    have he := h.median_room hn hs hr (show 16 ≤ 998 by decide)
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (Z^16)] at he
    exact he
  obtain ⟨hU,hV⟩ := a.mass h hb.aligned hv hm
  obtain ⟨U₀,hu,hu',cu⟩ := band_side h hp a.side₁ a.big₁ hU a.broad
  obtain ⟨V₀,hv,hv',cv⟩ := band_side h hp a.side₂ a.big₂ hV a.broad
  have hcost : 352*(Z^16)⁻¹*scale P C ≤ threshold P C Z := by
    apply le_trans _ (a.lowCost (M:=352) (by norm_num))
    have := scale_nn P a.pos
    gcongr
    exact le_self_pow₀ (by linarith [a.base]) (by decide)
  obtain ⟨D,hd,E,he,hl,ht,hp'⟩ := a.tests.patch a.toRegular hR hb (by rw [mul_comm]; exact h.median_room hn hs hr (by decide)) (by linarith [a.broad]) hcost hu hv hu' hv' cu cv
  have hh : U.card ≤ 2*U₀.card := by exact_mod_cast hu'
  have hh' : V.card ≤ 2*V₀.card := by exact_mod_cast hv'
  exact ⟨D,hd.trans hu,E,he.trans hv,_,by omega,by omega,hr,hR,hp'⟩
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable [AddCommGroup ι] {X : ℂ → ι} {T : Finset ι} {M N : ℝ}
structure Cloud (P U : Finset ℂ) (X : ℂ → ι) (T : Finset ι) (K D : ℝ) : Prop where
  large : 2 ≤ D
  nonempty : T.Nonempty
  size : (T.card:ℝ) ≤ K
  sub : U ⊆ P
  cover : U.image X ⊆ T
  diff : ((T-T).card:ℝ) ≤ D*T.card
  cap : ∀ i ∈ T, freq P X i * T.card ≤ D*P.card
set_option maxHeartbeats 1600000 in
theorem Patch.cloud (h : Room K Z B) (r : Range P H R (Z^16))
    (a : Patch P U V R (Z^16) X T)
    (hn : 0 ≤ N) (hs : B*N ≤ K) (hr : R ≤ 2*Z*N) :
    Cloud P (U ∪ V) X T K (Z^5000) := by
  have hd := h.zpos
  have hz : 1 ≤ Z := by linarith [h.base]
  have h₀ := a.lower
  have h₁ := a.upper
  rw [← pow_mul] at h₀ h₁
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right (r.pos.trans_le h₀) (by positivity)
  refine ⟨le_trans (by linarith [h.base] : 2 ≤ Z) (le_self_pow₀ hz (by decide)),
    card_pos.mp (Nat.cast_pos.mp ht),h₁.trans ?_,a.sub,a.used,?_,?_⟩
  · rw [mul_comm]
    exact h.median_room hn hs hr (by decide)
  · apply a.diff.trans
    rw [← pow_mul]
    apply (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans
    rw [mul_right_comm,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by decide)) ht.le
  · intro i hi
    apply (mul_le_mul_of_nonneg_left h₁ (freq_nonneg P X i)).trans
    rw [← mul_assoc,mul_comm _ R]
    apply (mul_le_mul_of_nonneg_right (a.heavy i hi).2 (by positivity)).trans
    rw [mul_assoc,← pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by decide)) (Nat.cast_nonneg _)
theorem Cloud.small (c : Cloud P U X T K M) {k : ℕ}
    (hk : 0 < k) (hm : M ≤ exp k) : Additive.Small T k :=
  ⟨hk,c.nonempty,c.diff.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))⟩
theorem Cloud.scalar (c : Cloud P U X T K M) (i : ι) :
    freq U X i * T.card ≤ M*P.card := by
  by_cases hi : i ∈ T
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ c.sub))) (Nat.cast_nonneg _)) (c.cap _ hi)
  have he : U.filter (fun x => X x = i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hi (c.cover (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
  have hm : 0 ≤ M := by linarith [c.large]
  simp only [freq,he,card_empty,Nat.cast_zero,zero_mul]
  positivity
theorem Cloud.condense (c : Cloud P U X T K M) {W : Finset ℂ} (hw : W ⊆ U)
    {J : Finset ι} (ha : W.image X ⊆ J) :
    (W.card:ℝ)*T.card ≤ J.card*(M*P.card) := by
  rw [← freq_sum (show ∀ x ∈ W, X x ∈ J from fun _ hx => ha (mem_image_of_mem _ hx)),
    sum_mul,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hw))) (Nat.cast_nonneg _)).trans (c.scalar _)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable [AddCommGroup ι] {X : ℂ → ι} {T : Finset ι} {M N : ℝ} {φ : ι ≃+ ι}
def Mixed (T : Finset ι) (M : ℝ) (φ : ι ≃+ ι) :=
  ((T-T.image φ).card:ℝ) ≤ M^3*T.card
def block (T : Finset ι) := (T+T)-(T+T)
def spanTwo (T : Finset ι) (φ : ι ≃+ ι) := block T + (block T).image φ
theorem Cloud.mixed_one (c : Cloud P U X T K M) : Mixed T M (AddEquiv.refl ι) := by
  have he : T.image (AddEquiv.refl ι) = T := image_id
  unfold Mixed
  rw [he]
  exact c.diff.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith [c.large]) (by decide)) (Nat.cast_nonneg _))
theorem block.subset (h : T.Nonempty) (φ : ι ≃+ ι) :
    block T ⊆ spanTwo T φ := by
  obtain ⟨x,hx⟩ := h
  have he : (0:ι) ∈ block T := mem_sub.mpr
    ⟨_,add_mem_add hx hx,_,add_mem_add hx hx,sub_self _⟩
  intro y hy
  exact mem_add.mpr ⟨y,hy,φ 0,mem_image_of_mem _ he,by rw [map_zero,add_zero]⟩
set_option maxHeartbeats 1600000 in
theorem spanTwo.subset (T : Finset ι) (φ : ι ≃+ ι) :
    let W := T ∪ T.image φ
    T + spanTwo T φ - T ⊆ 5 • W - 5 • W := by
  intro W z hz
  obtain ⟨w,hw,b,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨a,ha,v,hv,rfl⟩ := mem_add.mp hw
  obtain ⟨u,hu,s,hs,rfl⟩ := mem_add.mp hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp ht
  have h₀ : ∀ d ∈ T, ∀ e ∈ T+T, ∀ f ∈ T+T, d + (e + φ f) ∈ 5 • W := by
    intro d hd e he f hf
    have he' : e ∈ W+W := add_subset_add subset_union_left subset_union_left he
    have hf' : φ f ∈ W+W := by
      have hh := mem_image_of_mem φ hf
      rw [Finset.image_add] at hh
      exact add_subset_add subset_union_right subset_union_right hh
    rw [show (5:ℕ) = 1+(2+2) by rfl,add_smul,add_smul,one_smul,two_nsmul]
    exact add_mem_add (mem_union_left _ hd) (add_mem_add he' hf')
  exact mem_sub.mpr ⟨_,h₀ a ha x hx i hi,_,h₀ b hb y hy j hj,by rw [map_sub]; abel⟩
set_option maxHeartbeats 1600000 in
theorem Cloud.growth (c : Cloud P U X T K M) (h : Mixed T M φ) :
    ((T + spanTwo T φ - T).card:ℝ) ≤ M^40*T.card := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.nonempty)
  have hm : 1 ≤ M := by linarith [c.large]
  let W := T ∪ T.image φ
  have hb : ((T-W).card:ℝ) ≤ M^4*T.card := by
    unfold W
    rw [sub_union]
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    have h₀ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm (show (3:ℕ) ≠ 0 by decide)) hp.le
    unfold Mixed at h
    linarith only [h₀,h,c.diff,mul_le_mul_of_nonneg_right c.large
      (mul_nonneg (pow_nonneg (zero_le_one.trans hm) 3) hp.le)]
  have hh := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub c.nonempty W 5 5)
  push_cast at hh
  apply (Nat.cast_le.mpr (card_le_card (spanTwo.subset T φ))).trans
  apply hh.trans
  rw [show M^40 = (M^4)^(5+5) by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ hp).mpr hb) _) hp.le
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable [AddCommGroup ι] [AddCommGroup κ] {X : ℂ → ι} {T J : Finset ι} {M N : ℝ}
    {pr q : ι →+ κ}
def refines (q pr : ι →+ κ) := ∀ x y, q x = q y → pr x = pr y
structure Burst (T : Finset ι) (M : ℝ) (pr q : ι →+ κ) (N : ℝ) : Prop where
  ref : refines q pr
  dirs : ∃ φ : ι ≃+ ι, Mixed T M φ ∧ ∃ D ⊆ spanTwo T φ, N ≤ D.card ∧
    (∀ x ∈ D, pr x = 0) ∧ Set.InjOn q (D:Set ι)
theorem additive_inj (h : refines q pr) {D E : Finset ι}
    (hd : ∀ x ∈ D, pr x = 0) (hi : Set.InjOn q (D:Set ι))
    (he : Set.InjOn pr (E:Set ι)) (hj : ∀ x ∈ J, ∀ y ∈ J, q x = q y) :
    Set.InjOn (fun z => z.1+z.2.1-z.2.2)
      (E ×ˢ D ×ˢ J : Set (ι × ι × ι)) := by
  rintro ⟨u,x,a⟩ hu ⟨v,y,b⟩ hv e
  obtain ⟨hu,hx,ha⟩ := hu
  obtain ⟨hv,hy,hb⟩ := hv
  dsimp only at hu hx ha hv hy hb
  change u+x-a = v+y-b at e
  have hh := hj _ ha _ hb
  have hv' := congrArg pr e
  rw [map_sub,map_sub,map_add,map_add,hd _ hx,hd _ hy,h _ _ hh,add_zero,add_zero,sub_left_inj] at hv'
  have huv := he hu hv hv'
  subst v
  have he' := congrArg q e
  rw [map_sub,map_sub,map_add,map_add,hh,sub_left_inj,add_right_inj] at he'
  have hxy := hi hx hy he'
  subst y
  rw [sub_right_inj] at e
  rw [e]
theorem Burst.fiber (c : Cloud P U X T K M) (b : Burst T M pr q N)
    (hJ : J ⊆ T) (hj : ∀ x ∈ J, ∀ y ∈ J, q x = q y) :
    ((T.image pr).card:ℝ)*N*J.card ≤ M^40*T.card := by
  obtain ⟨φ,hφ,D,hd,hN,hx,hi⟩ := b.dirs
  obtain ⟨E,he,hh,hr⟩ := Additive.reps T pr
  have h₀ : (E ×ˢ D ×ˢ J).card ≤ (T + spanTwo T φ - T).card := by
    apply card_le_card_of_injOn (fun z => z.1+z.2.1-z.2.2)
    · intro z hz
      obtain ⟨u,s⟩ := mem_product.mp hz
      obtain ⟨v,w⟩ := mem_product.mp s
      exact sub_mem_sub (add_mem_add (he u) (hd v)) (hJ w)
    · simpa only [coe_product] using additive_inj b.ref hx hi hr hj
  rw [card_product,card_product,hh,← mul_assoc] at h₀
  apply le_trans _ (c.growth hφ)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast h₀
set_option maxHeartbeats 1600000 in
theorem Burst.points (c : Cloud P U X T K M) (b : Burst T M pr q N)
    (hN : 0 ≤ N) (x : ℂ) :
    ((U.image (pr ∘ X)).card:ℝ) * freq U (q ∘ X) (q (X x)) * N ≤ M^41*P.card := by
  let J := T.filter fun z => q z = q (X x)
  have hh := b.fiber c (show J ⊆ T from filter_subset ..)
    fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  let D := U.filter fun y => (q ∘ X) y = q (X x)
  have hs : D.image X ⊆ J := by
    apply image_subset_iff.mpr
    intro y hy
    exact mem_filter.mpr ⟨c.cover (mem_image_of_mem _ (mem_filter.mp hy).1),(mem_filter.mp hy).2⟩
  have h₁ := c.condense (show D ⊆ U from filter_subset ..) hs
  have ht : (0:ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr c.nonempty)
  have hm : 0 < M := by linarith [c.large]
  have h₂ : U.image (pr ∘ X) ⊆ T.image pr := by rw [← image_image]; exact image_mono _ c.cover
  change _ * (D.card:ℝ) * N ≤ _
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card h₂)) (Nat.cast_nonneg _)) hN)
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ M*P.card),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (T.image pr).card*N)]
theorem Burst.window (c : Cloud P U X T K M) (b : Burst T M pr q (N^2))
    (hN : 0 < N) (hH : 2*K*N ≤ H) :
    TestWindow P U H (M^21/N) X pr q := by
  have hm : 1 ≤ M := by linarith [c.large]
  have hk : 0 ≤ K := (Nat.cast_nonneg _).trans c.size
  have hp : 0 ≤ H := (by positivity : 0 ≤ 2*K*N).trans hH
  constructor
  · have h₁ : ((U.image (pr ∘ X)).card:ℝ) ≤ K := by
      rw [← image_image]
      exact (Nat.cast_le.mpr (card_image_le.trans (card_le_card c.cover))).trans c.size
    rw [div_mul_eq_mul_div,le_div_iff₀ hN]
    exact le_trans (by gcongr : _ ≤ 2*K*N) (hH.trans (le_mul_of_one_le_left hp (one_le_pow₀ hm)))
  · intro x hx
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← pow_mul]
    apply (b.points c (sq_nonneg _) x).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by decide)) (Nat.cast_nonneg _)
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable [AddCommGroup ι] [AddCommGroup κ] {X Y : ℂ → ι} {T : Finset ι} {M N : ℝ}
    {pr q : ι →+ κ} {φ : Motion → ι ≃+ ι}
theorem Good.trivial (r : Regular P C H) (a : Good P H A) :
    (A.card:ℝ) ≤ 128*scale P C := by
  simpa using cost_first r a (δ:=1) (by
    rw [one_pow]
    exact a.full_cost r a.sides.left_mem) zero_le_one
structure Permitted (G : Finset Motion) (φ : Motion → ι ≃+ ι)
    (pr q : ι →+ κ) : Prop where
  parent : ∀ g ∈ G, keeps (φ g) pr
  child : ∀ g ∈ G, keeps (φ g) q
def sameDigit (A : Finset Comparison) (φ : Motion → ι ≃+ ι) (pr q : ι →+ κ) :=
  ∀ z ∈ A, ∀ w ∈ A, agrees pr q (φ (ofPair z)) (φ (ofPair w))
set_option maxHeartbeats 1600000 in
theorem TestWindow.both (r : Regular P C H) (a : Good P H A)
    (w : TestWindow P U H δ X pr q)
    (hu : U ⊆ P) (hf : ∀ z ∈ A, z.1 ∈ U ×ˢ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : Permitted (A.image ofPair) φ pr q)
    (ha : sameDigit A φ pr q) (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) :
    (A.card:ℝ) ≤ 128*δ*scale P C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · have := scale_nn P r.pos
    simp only [card_empty,Nat.cast_zero]; positivity
  have he : ∀ g ∈ A.image ofPair, agrees pr q (φ g) (φ (ofPair y)) := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ha _ hz _ hy
  have hs := hk.child _ (mem_image_of_mem ofPair hy)
  apply cost_both r a _ _ hd
  · exact w.cost (f:=left) r a hu Subset.rfl (fun _ hz => mem_product.mpr
      ⟨(mem_product.mp (hf _ hz)).1,(a.sides.inside _ hz).2⟩) h hs hk.parent he hd hd'
  · exact w.cost (f:=right) r a hu Subset.rfl (fun _ hz => mem_product.mpr
      ⟨(mem_product.mp (hf _ hz)).2,(mem_offDiag.mp (mem_comparisons.mp (a.all hz)).2.1).2.1⟩)
      h hs hk.parent he hd hd'
theorem Burst.cost (r : Regular P C H) (a : Good P H A)
    (c : Cloud P U X T K M) (hf : ∀ z ∈ A, z.1 ∈ U ×ˢ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : Permitted (A.image ofPair) φ pr q)
    (b : Burst T M pr q (N^2)) (hN : 0 < N) (hH : 2*K*N ≤ H)
    (ha : sameDigit A φ pr q) :
    (A.card:ℝ)*N ≤ 256*M^21*scale P C := by
  have hs := scale_nn P r.pos
  have hm : 0 < M := by linarith [c.large]
  by_cases hd : 2*(M^21/N) ≤ 1
  · have he := (b.window c hN hH).both r a c.sub hf h hk ha (by positivity) hd
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hN] at he
    linarith only [he,show 0 ≤ M^21*scale P C by positivity]
  · rw [← mul_div_assoc,div_le_iff₀ hN,one_mul] at hd
    exact (mul_le_mul (a.trivial r) (le_of_not_ge hd) hN.le (by positivity)).trans_eq (by ring)
theorem Burst.fraction (r : Regular P C H) (a : Good P H A)
    (c : Cloud P U X T K M) (hf : ∀ z ∈ A, z.1 ∈ U ×ˢ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : Permitted (A.image ofPair) φ pr q)
    (b : Burst T M pr q (N^2)) (hN : 0 < N) (hH : 2*K*N ≤ H)
    (ha : sameDigit A φ pr q) :
    (A.card:ℝ) ≤ 256*M^21*scale P C/N :=
  (le_div_iff₀ hN).mpr (b.cost r a c hf h hk hN hH ha)
end Erdos89.Local
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
open Additive
-- ScalarTest
structure Reserves (K Z B M : ℝ) (k m : ℕ) : Prop extends Room K Z B where
  extra : Z^5000 ≤ M
  head : M ≤ exp k
  start : 0 < k
  span : 3*k ≤ m
  spanLarge : M^50 ≤ (2:ℝ)^m
  spanSmall : (2:ℝ)^m ≤ B
  slack : exp (binaryLoss m + k) ≤ B
variable {k m : ℕ} {M N : ℝ}
    {X : ℂ → ι} [AddCommGroup ι] {T E : Finset ι} {U' V' : Finset ℂ}
theorem Reserves.zle (h : Reserves K Z B M k m) {i : ℕ} (hi : i ≤ 5000) : Z^i ≤ M :=
  (pow_le_pow_right₀ (by linarith [h.base] : 1 ≤ Z) hi).trans h.extra
theorem Reserves.medium (h : Reserves K Z B M k m) : Z ≤ M := by
  simpa using h.zle (i:=1) (by decide)
theorem Reserves.huge (h : Reserves K Z B M k m) : 1024 ≤ M := h.base.trans h.medium
theorem Reserves.mpos (h : Reserves K Z B M k m) : 0 < M := h.zpos.trans_le h.medium
theorem Reserves.admits (h : Reserves K Z B M k m) {i : ℕ} (hi : i ≤ 50) : M^i ≤ B :=
  (pow_le_pow_right₀ (by linarith [h.huge] : 1 ≤ M) hi).trans (h.spanLarge.trans h.spanSmall)
theorem Reserves.cutoff (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m) (hn : N ≤ B) : 2*K*N ≤ H := by
  have ht := h.kpos
  have hp := h.bpos
  have hh : 2*B ≤ K := by
    apply le_trans _ (h.out (show 2 ≤ 512 by decide))
    nlinarith [h.ble]
  linarith only [a.room,mul_le_mul_of_nonneg_right hn ht.le,mul_le_mul_of_nonneg_left hh ht.le]
theorem Reserves.pos (h : Reserves K Z B M k m) : 1 ≤ m := by
  have := h.span
  have := h.start
  omega
structure Chosen (P U V U' V' : Finset ℂ) (K Z M B H : ℝ) (k m : ℕ)
    (X : ℂ → ι) (T E : Finset ι) (R : ℝ) : Prop where
  sub₁ : U' ⊆ U
  sub₂ : V' ⊆ V
  large₁ : U.card ≤ 4*U'.card
  large₂ : V.card ≤ 4*V'.card
  whole : T = (U' ∪ V').image X
  bound : Range P H R (Z^16)
  patch : Patch P U' V' R (Z^16) X T
  scale : Reserves K Z B M k m
  cloud : Cloud P (U' ∪ V') X T K M
  small : Small T k
  subset : E ⊆ T
  loss : (T.card:ℝ) ≤ exp (binaryLoss m)*E.card
  long : steps T (halo T) E (tolerance m) m
theorem Bed.choose_labels (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m)
    (hb : compatible P H (U ×ˢ V) X I F)
    (h₀ : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N)
    (hn : 0 ≤ N) (hs : B*N ≤ K) :
    ∃ U' V' T E R, Chosen P U V U' V' K Z M B H k m X T E R := by
  obtain ⟨U',hu,V',hv,R,hl,hr,he,hR,hP⟩ := a.patch h.toRoom hb h₀ hn hs
  let T := (U' ∪ V').image X
  have c := hP.cloud h.toRoom hR hn hs he
  have hd : Cloud P (U' ∪ V') X T K M := ⟨c.large.trans h.extra,c.nonempty,c.size,c.sub,c.cover,
    c.diff.trans (mul_le_mul_of_nonneg_right h.extra (Nat.cast_nonneg _)),
    fun _ hi => (c.cap _ hi).trans (mul_le_mul_of_nonneg_right h.extra (Nat.cast_nonneg _))⟩
  have hh := hd.small h.start h.head
  obtain ⟨E,hE,hc,hs'⟩ := hh.local_steps h.span
  exact ⟨U',V',T,E,R,hu,hv,hl,hr,rfl,hR,hP,h,hd,hh,hE,hc,hs'⟩
theorem Chosen.visible (c : Chosen P U V U' V' K Z M B H k m X T E R)
    (a : Bed P U V I F C H K Q Z) [AddCommGroup κ] (p : ι →+ κ)
    (hp : Most U Q 2 (depthRange P B (p ∘ X))) :
    ∃ d ∈ E-E, p d ≠ 0 := by
  have h := c.scale
  have hw := joint_wide a h.toRoom hp c.sub₁ c.large₁
  rw [← image_image] at hw
  have ht : U'.image X ⊆ T := by rw [c.whole]; exact image_mono X subset_union_left
  apply c.small.visible p c.subset c.loss
  exact (h.slack.trans_lt (lt_self_pow₀ (by linarith [h.ble] : 1 < B)
    (show 1 < (125:ℕ) by decide))).trans_le
      (hw.trans (Nat.cast_le.mpr (card_le_card (image_mono _ ht))))
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable [AddCommGroup ι] {p : ι →+ ι} {φ : ι ≃+ ι} {d : ι} {T E : Finset ι}
def drop (p : ι →+ ι) : ℕ → (ι →+ ι)
  | 0 => AddMonoidHom.id _
  | n+1 => p.comp (drop p n)
theorem drop_succ (p : ι →+ ι) (n : ℕ) (x : ι) :
    drop p (n+1) x = p (drop p n x) := rfl
theorem drop_add (p : ι →+ ι) (m n : ℕ) (x : ι) :
    drop p (m+n) x = drop p m (drop p n x) := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,drop_succ,ih,drop_succ]
theorem drop_vanish (h : drop p n d = 0) {m : ℕ} (hm : n ≤ m) :
    drop p m d = 0 := by
  rw [← Nat.sub_add_cancel hm,drop_add,h,map_zero]
def commutes (p : ι →+ ι) (φ : ι ≃+ ι) := ∀ x, p (φ x) = φ (p x)
theorem commutes.iter (h : commutes p φ) (j : ℕ) : commutes (drop p j) φ := by
  intro x
  induction j with
  | zero => rfl
  | succ j ih => rw [drop_succ,drop_succ,ih,h]
theorem commutes.keeps (h : commutes p φ) : keeps φ p := by
  intro x
  rw [h,map_eq_zero_iff φ φ.injective]
theorem commutes.digit (h : commutes p φ) {ψ : ι ≃+ ι} (h' : commutes p ψ)
    (ha : agrees p (AddMonoidHom.id _) φ ψ) (j : ℕ) :
    agrees (drop p (j+1)) (drop p j) φ ψ := by
  intro x hx
  rw [h.iter,h'.iter]
  exact ha _ hx
theorem depth_vanish {X : ℕ → ℂ → ι} (step : ∀ i, p ∘ X (i+1) = X i)
    (x : ℂ) (h : X 0 x = 0) (j : ℕ) :
    drop p j (X j x) = 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have hh : p (X (j+1) x) = X j x := congrFun (step j) x
    rw [drop_add,show drop p 1 (X (j+1) x) = X j x from hh,ih]
theorem active_layer (p : ι →+ ι)
    (ht : ∀ x ∈ E, drop p n x = 0) (hv : ∃ d ∈ E-E, d ≠ 0) :
    ∃ j : ℕ, (∀ x ∈ E-E, drop p (j+1) x = 0) ∧ ∃ d ∈ E-E, drop p j d ≠ 0 := by
  let Q := fun j => ∃ d ∈ E-E, drop p j d ≠ 0
  have hh : Q 0 := hv
  let j := Nat.findGreatest Q n
  have hj : Q j := Nat.findGreatest_spec (Nat.zero_le _) hh
  refine ⟨j,?_,hj⟩
  intro x hx
  by_cases h : j+1 ≤ n
  · exact of_not_not fun h' =>
      Nat.findGreatest_is_greatest (Nat.lt_succ_self j) h ⟨x,hx,h'⟩
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    exact drop_vanish (n:=n) (by rw [map_sub,ht a ha,ht b hb,sub_self]) (by omega)
def primeOrder (p : ι →+ ι) (l : ℕ) :=
  ∀ d, p d = 0 → d ≠ 0 → ∀ a b : ℕ, a < l → b < l → a • d = b • d → a = b
set_option maxHeartbeats 1600000 in
theorem digits_many {m l j : ℕ} (hp : primeOrder p l)
    (ht : drop p (j+1) d = 0) (hn : drop p j d ≠ 0) :
    let A := (range (min l (2^m))).image (fun i => i • d)
    A.card = min l (2^m) ∧ (∀ x ∈ A, drop p (j+1) x = 0) ∧ Set.InjOn (drop p j) (A:Set ι) := by
  have h₀ : ∀ a ∈ range (min l (2^m)), ∀ b ∈ range (min l (2^m)),
      drop p j (a • d) = drop p j (b • d) → a = b := by
    intro a ha b hb h
    rw [map_nsmul,map_nsmul] at h
    exact hp _ ht hn _ _ (lt_of_lt_of_le (mem_range.mp ha) (min_le_left _ _))
      (lt_of_lt_of_le (mem_range.mp hb) (min_le_left _ _)) h
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact (card_image_iff.mpr (fun _ ha _ hb e => h₀ _ ha _ hb (congrArg _ e))).trans (card_range _)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [map_nsmul,ht,smul_zero]
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [h₀ a ha b hb he]
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable [AddCommGroup ι] {p : ι →+ ι} {X : ℕ → ℂ → ι}
    {m l k : ℕ} {T E : Finset ι} {U' V' : Finset ℂ} {M : ℝ}
structure ScalarData (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (H B : ℝ) (X : ℕ → ℂ → ι) (p : ι →+ ι) : Prop where
  step : ∀ j, p ∘ X (j+1) = X j
  deep : ∀ᶠ j : ℕ in Filter.atTop, Set.InjOn (X j) (P : Set ℂ)
  base : ∀ x ∈ U ∪ V, X 0 x = 0
  first : ((U.image (X 1)).card:ℝ) ≤ B
  affine : ∀ j, compatible P H (U ×ˢ V) (X j) I F
  action : ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ U ×ˢ V) →
    (∀ z ∈ A, z.2 ∈ F i) → ∃ (Y : ℕ → ℂ → ι) (φ : Motion → ι ≃+ ι) (tag : Motion → ι → ι),
      Link A (X 1) (Y 1) ∧ determined A (X 1) (Y 1) tag ∧
      (∀ j, transports (A.image ofPair) (U ∪ V) P (X j) (Y j) φ) ∧
      (∀ g ∈ A.image ofPair, commutes p (φ g)) ∧
      ∀ z ∈ A, ∀ w ∈ A, tag (ofPair z) = tag (ofPair w) →
        agrees p (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair w))
theorem ScalarData.ladder (s : ScalarData P U V I F H B X p) :
    Ladder P U V I F H B X p := by
  refine ⟨s.step,s.first,s.deep,fun j => (s.affine j).aligned,?_⟩
  intro i hi A a hs ht m
  obtain ⟨Y,φ,t,h₁,h₂,h₃,h₄,h₅⟩ := s.action _ hi _ a hs ht
  exact ⟨Y 1,Y (m+1),φ,t,h₁,h₂,(h₃ _).mono Subset.rfl subset_union_left Subset.rfl,
    fun _ hg => (h₄ _ hg).keeps,h₅⟩
set_option maxHeartbeats 1600000 in
theorem ScalarData.extract (a : Bed P U V I F C H K Q Z) (h : Reserves K Z B M k m)
    (s : ScalarData P U V I F H B X p) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ U' V' T E R,
      Chosen P U V U' V' K Z M B H k m (X j) T E R ∧ ∃ d ∈ E-E, d ≠ 0 := by
  obtain ⟨j,hj,he⟩ := s.ladder.depth a h.toRoom
  let D := U.filter (depthRange P B (X j))
  have h₀ : 4*(U \ D).card ≤ U.card := by
    have hh := he (U \ D) sdiff_subset fun _ hx hp =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
    suffices (4:ℝ)*(U \ D).card ≤ U.card by exact_mod_cast this
    linarith only [hh,mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg (α:=ℝ) (U \ D).card),
      Nat.cast_nonneg (α:=ℝ) (U \ D).card]
  have hp := h.bpos
  have hh : ((D.image (X j)).card:ℝ) ≤ B^257 := by
    apply supported_card (f:=X j) a.npos le_rfl (by positivity)
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hx).2.1
  have hs : B*B^257 ≤ K := by rw [← pow_succ']; exact h.out (by decide)
  obtain ⟨U',V',T,E,R,c⟩ := a.choose_labels h (s.affine j) ⟨D,filter_subset ..,h₀,hh⟩
    (by positivity) hs
  exact ⟨_,hj,U',V',T,E,R,c,c.visible a (AddMonoidHom.id ι) he⟩
set_option maxHeartbeats 1600000 in
theorem ScalarData.burst (h : Reserves K Z B M k m)
    (s : ScalarData P U V I F H B X p)
    (c : Chosen P U V U' V' K Z M B H k m (X n) T E R) (hv : ∃ d ∈ E-E, d ≠ 0)
    (hp : primeOrder p l) (hl : M^50 ≤ l) :
    ∃ j, Burst T M (drop p (j+1)) (drop p j) ((M^25)^2) := by
  have ht : ∀ x ∈ E, drop p n x = 0 := by
    intro x hx
    have hh := c.subset hx
    rw [c.whole] at hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    exact depth_vanish s.step u (s.base _ (union_subset_union c.sub₁ c.sub₂ hu)) n
  obtain ⟨j,hj,d,hd,he⟩ := active_layer p ht hv
  obtain ⟨h₁,h₂,h₃⟩ := digits_many (m:=m) hp (hj d hd) he
  refine ⟨j,⟨?_,AddEquiv.refl ι,c.cloud.mixed_one,_,?_,?_,h₂,h₃⟩⟩
  · intro x y h
    rw [drop_succ,drop_succ,h]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact block.subset c.small.nonempty _ (c.long.single c.small.nonempty h.pos hd i
      (lt_of_lt_of_le (mem_range.mp hi) (min_le_right _ _)))
  · rw [h₁,Nat.cast_min,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    exact le_min hl h.spanLarge
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}
variable [AddCommGroup ι] {p : ι →+ ι} {X : ℕ → ℂ → ι}
    {m l k : ℕ} {T E : Finset ι} {U' V' : Finset ℂ} {M N : ℝ}
theorem Reserves.tag_room (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m) (hn : N ≤ K) :
    2*N*Z^6 ≤ H := by
  have ht := h.bpos
  have hm : 0 < K := h.kpos
  have he : 2*Z^6 ≤ K := by
    apply le_trans _ h.top
    apply le_trans _ (h.pow (show (7:ℕ) ≤ 1000 by decide))
    rw [pow_succ' Z 6]
    exact mul_le_mul_of_nonneg_right (by linarith [h.base]) (pow_nonneg h.zpos.le _)
  linarith only [a.room,mul_le_mul_of_nonneg_left he hm.le,mul_le_mul_of_nonneg_right hn
    (pow_nonneg h.zpos.le 6)]
theorem Reserves.scalar_cost (h : Reserves K Z B M k m) (hs : 0 ≤ s) :
    (Z*Z^8)^4 * (256*M^21*s/M^25) + 192*Z⁻¹*s ≤ 1024*Z⁻¹*s := by
  have hp := h.mpos
  have hz := h.zpos
  have hm : 1 ≤ M := by linarith [h.huge]
  have ht : (Z*Z^8)^4 * M^21*Z ≤ M^25 := by
    rw [← pow_succ',← pow_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (h.zle (by decide)) (by positivity))
      h.medium hz.le (by positivity)).trans ((by ring : M*M^21*M = M^23).le.trans
        (pow_le_pow_right₀ hm (by decide)))
  have he : (Z*Z^8)^4 * (256*M^21*s/M^25) ≤ 256*Z⁻¹*s := by
    rw [← mul_div_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) hz]
    linarith only [mul_le_mul_of_nonneg_right ht hs]
  linarith only [he,mul_nonneg (inv_nonneg.mpr hz.le) hs]
set_option maxHeartbeats 1600000 in
theorem ScalarData.characteristic (a : Bed P U V I F C H K Q Z) (h : Reserves K Z B M k m)
    (s : ScalarData P U V I F H B X p) (hp : primeOrder p l)
    (hx : ∀ x ∈ U, ∀ y ∈ U, X 1 x = X 1 y) :
    (l:ℝ) < M^50 := by
  by_contra! hl
  obtain ⟨n,hn,U',V',T,E,R,c,hv⟩ := s.extract a h
  obtain ⟨j,b⟩ := s.burst h c hv hp hl
  have hm := h.mpos
  have hz := h.zpos
  have he := scale_nn P a.pos
  obtain ⟨i,hi,A,ha,hs,ht,hA⟩ := a.fire h.toRoom c.sub₁ c.sub₂
    (by have := c.large₁; omega) (by have := c.large₂; omega)
  obtain ⟨Y,φ,t,h₁,h₂,h₃,h₄,h₅⟩ := s.action _ hi _ ha
    (fun _ hx => product_subset_product c.sub₁ c.sub₂ (hs _ hx)) ht
  have hh : ∀ z ∈ A, weighty P (X 1) Z z.1.1 := by
    intro z hz'
    have hu := c.sub₁ (mem_product.mp (hs _ hz')).1
    have hl : U ⊆ P.filter fun x => X 1 x = X 1 z.1.1 := fun x hx' =>
      mem_filter.mpr ⟨a.side₁ hx',hx x hx' _ hu⟩
    unfold weighty loads freq
    rw [mul_comm]
    exact le_trans (by linarith [a.big₁,a.npos] : (P.card:ℝ) ≤ Z*U.card)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hl)) hz.le)
  apply hA.not_ge
  apply le_trans _ (h.scalar_cost he)
  apply tag_cost a.toRegular ha h₁ h₂ (by linarith [a.base]) hz.le
    (h.tag_room a (h.ge.trans h.top)) hh (by positivity)
  intro D hd he'
  have hg := image_mono ofPair hd
  have hk (g) (h' : g ∈ D.image ofPair) := h₄ g (hg h')
  have ht' : Permitted (D.image ofPair) φ (drop p (j+1)) (drop p j) :=
    ⟨fun _ hx => ((hk _ hx).iter _).keeps,fun _ hx => ((hk _ hx).iter _).keeps⟩
  have hs' : ∀ z ∈ D, z.1 ∈ (U' ∪ V') ×ˢ (U' ∪ V') :=
    fun _ hx => product_subset_product subset_union_left subset_union_right (hs _ (hd hx))
  exact b.fraction a.toRegular (ha.direct.mono hd) c.cloud hs'
    ((h₃ n).mono hg (union_subset_union c.sub₁ c.sub₂) Subset.rfl) ht'
    (by positivity) (h.cutoff a (h.admits (by decide)))
    (fun z hz w hw => (hk _ (mem_image_of_mem _ hz)).digit (hk _ (mem_image_of_mem _ hw))
      (h₅ _ (hd hz) _ (hd hw) (he' _ hz _ hw)) _)
end Erdos89.Local
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Local
open Motion
variable {β : Type} [DecidableEq β] [Fintype β]
-- DoubleDigit
structure Digits (β : Type) where
  G : β → Type
  R : β → Type
  [group : ∀ i, AddCommGroup (G i)]
  [field : ∀ i, Field (R i)]
  p : β → ℕ
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  [char : ∀ i, CharP (R i) (p i)]
  step : ∀ i, G i →+ G i
  digit : ∀ i, G i → R i
  zero : ∀ i, digit i 0 = 0
  add : ∀ i x y, step i x = 0 → step i y = 0 → digit i (x+y) = digit i x + digit i y
  faithful : ∀ i x, step i x = 0 → digit i x = 0 → x = 0
instance (d : Digits β) (i : β) : AddCommGroup (d.G i) := d.group i
instance (d : Digits β) (i : β) : Field (d.R i) := d.field i
instance (d : Digits β) (i : β) : CharP (d.R i) (d.p i) := d.char i
namespace Digits
variable (d : Digits β)
theorem read_mul (i : β) {x : d.G i} (hx : d.step i x = 0) (n : ℕ) :
    d.digit i (n • x) = n * d.digit i x := by
  induction n with
  | zero => rw [zero_smul,d.zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [succ_nsmul,d.add _ _ _ (by rw [map_nsmul,hx,smul_zero]) hx,ih,Nat.cast_succ,add_mul,one_mul]
theorem order (i : β) : primeOrder (d.step i) (d.p i) := by
  intro x hx hn a b ha hb he
  have e := congrArg (d.digit i) he
  rw [d.read_mul _ hx,d.read_mul _ hx] at e
  exact CharP.natCast_injOn_Iio (d.R i) (d.p i) (show a < d.p i from ha)
    (show b < d.p i from hb) (mul_right_cancel₀ (fun h => hn (d.faithful _ _ hx h)) e)
end Digits
end Erdos89.Local
end
end
section
noncomputable section
open Finset NumberField IsDedekindDomain
open scoped Classical
namespace Erdos89.Lattice
variable {K : Type} [Field K] [NumberField K]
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
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
-- LocalDigits
abbrev val (v : Place 𝕜) := v.valuation 𝕜
abbrev O (v : Place 𝕜) := (val v).valuationSubring
abbrev Res (v : Place 𝕜) := IsLocalRing.ResidueField (O v)
theorem integer (v : Place 𝕜) (x : 𝓞 𝕜) : val v (algebraMap _ 𝕜 x) ≤ 1 :=
  (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)
def inc (v : Place 𝕜) : 𝓞 𝕜 →+* O v :=
  (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x => integer v x)
theorem residue_eq {a b : O v} :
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
theorem onto (v : Place 𝕜) : Function.Surjective (reduce v) := by
  intro r
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective r
  have ha : val v a ≤ 1 := a.property
  obtain ⟨x,hx⟩ := v.exists_valuation_sub_lt_of_integer ha 1
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  change IsLocalRing.residue _ (inc v x) = IsLocalRing.residue _ a
  rw [residue_eq]
  exact hx
theorem card_res (v : Place 𝕜) : Nat.card (Res v) = Ideal.absNorm v.asIdeal := by
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective, onto v⟩).symm
instance resFinite (v : Place 𝕜) : Finite (Res v) :=
  Nat.finite_of_card_ne_zero (by rw [card_res]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
abbrev prime (v : Place 𝕜) := ringChar (Res v)
theorem natPrime (v : Place 𝕜) : Nat.Prime (prime v) :=
  CharP.char_is_prime (Res v) _
def red (v : Place 𝕜) (x : 𝕜) : Res v :=
  if h : val v x ≤ 1 then IsLocalRing.residue _ (⟨x,h⟩ : O v) else 0
theorem red_eq (hx : val v x ≤ 1) :
    red v x = IsLocalRing.residue _ (⟨x,hx⟩ : O v) := dif_pos hx
theorem red_zero_iff (hx : val v x ≤ 1) : red v x = 0 ↔ val v x < 1 := by
  rw [red_eq hx,IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem red_ne (hx : val v x = 1) : red v x ≠ 0 :=
  mt (red_zero_iff hx.le).mp hx.not_lt
theorem red_iff (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v x = red v y ↔ val v (x-y) < 1 := by
  rw [red_eq hx,red_eq hy,residue_eq]
theorem red_add (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v (x+y) = red v x + red v y := by
  rw [red_eq ((Valuation.map_add _ _ _).trans (max_le hx hy)),red_eq hx,red_eq hy,← map_add]
  rfl
theorem red_mul (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v (x*y) = red v x * red v y := by
  rw [red_eq (show val v (x*y) ≤ 1 by rw [map_mul]; exact mul_le_one₀ hx zero_le hy),
      red_eq hx,red_eq hy]
  exact map_mul (IsLocalRing.residue (O v)) (⟨x,hx⟩ : O v) (⟨y,hy⟩ : O v)
@[simp] theorem red_zero (v : Place 𝕜) : red v 0 = 0 := by
  rw [red_eq (show val v 0 ≤ 1 by simp)]
  exact map_zero (IsLocalRing.residue (O v))
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
def uniform (v : Place 𝕜) : 𝕜 := algebraMap _ 𝕜 v.intValuation_exists_uniformizer.choose
theorem val_uniform (v : Place 𝕜) : val v (uniform v) = WithZero.exp (-1 : ℤ) :=
  (v.valuation_of_algebraMap _).trans v.intValuation_exists_uniformizer.choose_spec
theorem upos (v : Place 𝕜) : 0 < val v (uniform v) :=
  (val_uniform v).symm ▸ WithZero.exp_pos
theorem une (v : Place 𝕜) : uniform v ≠ 0 := (val v).ne_zero_iff.mp (upos v).ne'
theorem ult (v : Place 𝕜) : val v (uniform v) < 1 := by
  rw [val_uniform,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
  decide
theorem val_lt_one : val v x < 1 ↔ val v x ≤ val v (uniform v) := by
  by_cases h : val v x = 0
  · rw [h]; exact iff_of_true zero_lt_one (upos v).le
  rw [val_uniform,← WithZero.exp_log h,← WithZero.exp_zero (M := ℤ),
    WithZero.exp_lt_exp,WithZero.exp_le_exp]
  omega
theorem val_uniform_mul : val v (uniform v*x) < 1 ↔ val v x ≤ 1 := by
  rw [val_lt_one,map_mul, mul_le_iff_le_one_right (upos v)]
abbrev lattice (v : Place 𝕜) := (O v).toSubring.toAddSubgroup
abbrev Coset (v : Place 𝕜) := 𝕜 ⧸ lattice v
def cls (v : Place 𝕜) : 𝕜 →+ Coset v := QuotientAddGroup.mk' _
theorem reps (v : Place 𝕜) : Function.Surjective (cls v) :=
  QuotientAddGroup.mk'_surjective _
@[simp] theorem cls_zero : cls v x = 0 ↔ val v x ≤ 1 :=
  QuotientAddGroup.eq_zero_iff _
theorem cls_eq : cls v x = cls v y ↔ val v (x-y) ≤ 1 := by
  rw [← sub_eq_zero,← map_sub,cls_zero]
def times (h : val v u ≤ 1) : Coset v →+ Coset v :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft u) (by
    intro x hx
    change val v (u*x) ≤ 1
    rw [map_mul]
    exact mul_le_one₀ h zero_le hx)
@[simp] theorem times_cls (h : val v u ≤ 1) (x : 𝕜) :
    times h (cls v x) = cls v (u*x) := rfl
def step (v : Place 𝕜) := times (ult v).le
@[simp] theorem step_cls (v : Place 𝕜) (x : 𝕜) :
    step v (cls v x) = cls v (uniform v*x) := rfl
theorem times_commute (h : val v u ≤ 1) (x : Coset v) :
    step v (times h x) = times h (step v x) := by
  obtain ⟨x,rfl⟩ := reps v x
  simp only [step_cls,times_cls,mul_left_comm (uniform v) u]
def repr (v : Place 𝕜) (x : Coset v) : 𝕜 := (reps v x).choose
@[simp] theorem cls_repr (v : Place 𝕜) (x : Coset v) : cls v (repr v x) = x :=
  (reps v x).choose_spec
def digit (v : Place 𝕜) (x : Coset v) : Res v := red v (uniform v * repr v x)
theorem digit_cls (hx : val v (uniform v*x) ≤ 1) :
    digit v (cls v x) = red v (uniform v*x) := by
  have hr : val v (uniform v * repr v (cls v x)) ≤ 1 := by
    rw [← cls_zero,← step_cls,cls_repr,step_cls,cls_zero]
    exact hx
  apply (red_iff hr hx).mpr
  rw [← mul_sub,val_uniform_mul,← cls_eq,cls_repr]
@[simp] theorem digit_zero (v : Place 𝕜) : digit v 0 = 0 := by
  simpa using digit_cls (v := v) (x := 0) (by simp)
theorem digit_add (v : Place 𝕜) (a b : Coset v) (ha : step v a = 0) (hb : step v b = 0) :
    digit v (a+b) = digit v a + digit v b := by
  obtain ⟨x,rfl⟩ := reps v a
  obtain ⟨y,rfl⟩ := reps v b
  rw [step_cls,cls_zero] at ha hb
  rw [← map_add,digit_cls (by rw [mul_add]; exact (Valuation.map_add _ _ _).trans (max_le ha hb)),digit_cls ha,digit_cls hb,mul_add,red_add ha hb]
theorem faithful (v : Place 𝕜) (a : Coset v) (ha : step v a = 0) (h : digit v a = 0) :
    a = 0 := by
  obtain ⟨x,rfl⟩ := reps v a
  rw [step_cls,cls_zero] at ha
  rwa [digit_cls ha,red_zero_iff ha,val_uniform_mul,← cls_zero] at h
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
theorem val_ne (h : val v u = 1) : u ≠ 0 :=
  (val v).ne_zero_iff.mp (h.trans_ne one_ne_zero)
theorem times_bijective (h : val v u = 1) : Function.Bijective (times h.le) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨x,rfl⟩ := reps v a
    rwa [times_cls,cls_zero,map_mul,h,one_mul,← cls_zero] at ha
  · intro a
    obtain ⟨x,rfl⟩ := reps v a
    exact ⟨cls v (x/u),by rw [times_cls,mul_div_cancel₀ _ (val_ne h)]⟩
def action (v : Place 𝕜) (u : 𝕜) : Coset v ≃+ Coset v :=
  if hu : val v u = 1 then AddEquiv.ofBijective _ (times_bijective hu) else AddEquiv.refl _
theorem action_apply (hu : val v u = 1) (a : Coset v) :
    action v u a = times hu.le a := by rw [action,dif_pos hu]; rfl
theorem action_cls (hu : val v u = 1) (x : 𝕜) :
    action v u (cls v x) = cls v (u*x) := by rw [action_apply hu,times_cls]
theorem action_commutes (hu : val v u = 1) : commutes (step v) (action v u) := by
  intro a
  rw [action_apply hu,action_apply hu,times_commute]
theorem action_digit (hu : val v u = 1) {a : Coset v} (ha : step v a = 0) :
    digit v (action v u a) = red v u * digit v a := by
  obtain ⟨x,rfl⟩ := reps v a
  rw [step_cls,cls_zero] at ha
  have h : val v (uniform v*(u*x)) ≤ 1 := by
    rw [mul_left_comm,map_mul,hu,one_mul]
    exact ha
  rw [action_cls hu,digit_cls h,digit_cls ha,mul_left_comm,red_mul hu.le ha]
theorem digit_eq {a b : Coset v} (ha : step v a = 0) (hb : step v b = 0)
    (he : digit v a = digit v b) : a = b := by
  apply sub_eq_zero.mp
  apply faithful v _ (by rw [map_sub,ha,hb,sub_self])
  have ht := digit_add v (a-b) b (by rw [map_sub,ha,hb,sub_self]) hb
  rw [sub_add_cancel,he] at ht
  exact (add_right_cancel (ht.symm.trans (zero_add _).symm))
theorem action_agrees (hu : val v u = 1) (hw : val v w = 1) (he : red v u = red v w) :
    agrees (step v) (AddMonoidHom.id _) (action v u) (action v w) := by
  intro a ha
  change action v u a = action v w a
  apply digit_eq
  · rw [action_commutes hu _,ha,map_zero]
  · rw [action_commutes hw _,ha,map_zero]
  · rw [action_digit hu ha,action_digit hw ha,he]
def code (v : Place 𝕜) (i : ℕ) : 𝕜 →+ Coset v :=
  (cls v).comp (AddMonoidHom.mulRight (uniform v ^ i)⁻¹)
theorem code_eq (v : Place 𝕜) (i : ℕ) (x : 𝕜) :
    code v i x = cls v (x/uniform v^i) := by rw [div_eq_mul_inv]; rfl
theorem code_step (v : Place 𝕜) (i : ℕ) (x : 𝕜) :
    step v (code v (i+1) x) = code v i x := by
  rw [code_eq,code_eq,step_cls,pow_succ']
  congr 1
  have h := une v
  field_simp
theorem code_scale (hu : val v u = 1) (i : ℕ) (x : 𝕜) :
    code v i (u*x) = action v u (code v i x) := by
  rw [code_eq,code_eq,action_cls hu,mul_div_assoc]
@[simp] theorem code_base (v : Place 𝕜) (x : 𝕜) : code v 0 x = cls v x := by simp [code_eq]
theorem code_one (hx : val v x ≤ 1) : digit v (code v 1 x) = red v x := by
  rw [code_eq,pow_one,digit_cls (by rw [mul_div_cancel₀ _ (une v)];exact hx),
    mul_div_cancel₀ _ (une v)]
theorem one_iff : code v 1 x = code v 1 y ↔ val v (x-y) < 1 := by
  rw [← sub_eq_zero,← map_sub,code_eq,pow_one,cls_zero,Valuation.map_div,
    div_le_one₀ (upos _),val_lt_one]
theorem one_res (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    code v 1 x = code v 1 y ↔ red v x = red v y := one_iff.trans (red_iff hx hy).symm
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Filter
theorem deep_ne (v : Place 𝕜) (hx : x ≠ 0) : ∀ᶠ i in atTop, code v i x ≠ 0 := by
  have h := (val v).ne_zero_iff.mpr hx
  filter_upwards [eventually_ge_atTop ((val v x).log.natAbs + 1)] with i hi
  rw [code_eq,Ne,cls_zero,Valuation.map_div, map_pow,
    div_le_one₀ (pow_pos (upos _) _),val_uniform,← WithZero.exp_nsmul,← WithZero.exp_log h,
    WithZero.exp_le_exp,nsmul_eq_mul]
  omega
theorem separate {α : Type*} {P : Finset α} {X : α → 𝕜} (v : Place 𝕜)
    (hx : Set.InjOn X P) :
    ∀ᶠ i : ℕ in atTop, Set.InjOn (code v i ∘ X) P := by
  suffices h : ∀ᶠ i : ℕ in atTop, ∀ x ∈ P, ∀ y ∈ P, code v i (X x) = code v i (X y) → x = y
    from h.mono fun _ hi _ ha _ hb => hi _ ha _ hb
  apply (eventually_all_finset P).mpr
  intro x ha
  apply (eventually_all_finset P).mpr
  intro y hb
  by_cases h : x = y
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [deep_ne v (sub_ne_zero.mpr (mt (hx ha hb) h))] with i hi
  rw [map_sub,Ne,sub_eq_zero] at hi
  exact fun e => (hi e).elim
theorem digit_order (v : Place 𝕜) : primeOrder (step v) (prime v) := by
  let d : Digits Unit :=
    { G := fun _ => Coset v
      R := fun _ => Res v
      p := fun _ => prime v
      prime := fun _ => natPrime v
      inj := fun _ _ _ => Subsingleton.elim _ _
      step := fun _ => step v
      digit := fun _ => digit v
      zero := fun _ => digit_zero v
      add := fun _ => digit_add v
      faithful := fun _ => faithful v }
  exact d.order ()
variable {β : Type} [DecidableEq β] [Fintype β]
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
-- PairReading
structure Axis (P : Finset ℂ) (F : StableField) (b : Bool) where
  atPt : ℂ → F.K
  ratio : ℂ
  nz : ratio ≠ 0
  sub : ∀ x ∈ P, ∀ y ∈ P, ((atPt x - atPt y : F.K) : ℂ) = ratio * twist b (x-y)
def asField (F : StableField) (z : ℂ) : F.K := if h : z ∈ F.K then ⟨z,h⟩ else 0
theorem asField_coe (h : x ∈ F.K) : ((asField F x : F.K) : ℂ) = x := by
  rw [asField,dif_pos h]
theorem twist_mul (b : Bool) (x y : ℂ) : twist b (x*y) = twist b x * twist b y := by
  cases b <;> simp [twist]
def side (o b : Bool) := if o then !b else b
theorem twist_xor (b o : Bool) (x : ℂ) : twist (side o b) (twist o x) = twist b x := by
  cases b <;> cases o <;> simp [twist,side]
namespace Axis
variable (X : Axis P F b) (Y : Axis P F (side o b))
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
def adjust (u w : F.K) (hu : u ≠ 0) : Axis P F b where
  atPt x := u * X.atPt x + w
  ratio := u * X.ratio
  nz := mul_ne_zero (by exact_mod_cast hu) X.nz
  sub := by
    intro x hx y hy
    rw [add_sub_add_right_eq_sub,← mul_sub]
    change (u:ℂ) * ((X.atPt x - X.atPt y : F.K) : ℂ) = _
    rw [X.sub _ hx _ hy,mul_assoc]
theorem inj : Set.InjOn X.atPt P := by
  intro x hx y hy he
  have h := X.sub x hx y hy
  rw [he,sub_self] at h
  have hh : twist b (x-y) = 0 := (mul_eq_zero.mp h.symm).resolve_left X.nz
  exact sub_eq_zero.mp ((twist_iso b).injective (hh.trans (by cases b <;> simp [twist])))
def delta (s : Segment) := X.atPt s.2 - X.atPt s.1
theorem delta_ne {s : Segment} (hs : s ∈ P.offDiag) : X.delta s ≠ 0 :=
  sub_ne_zero.mpr (X.inj.ne (mem_offDiag.mp hs).2.1 (mem_offDiag.mp hs).1
    (mem_offDiag.mp hs).2.2.symm)
def factor (g : Motion) : ℂ := Y.ratio / X.ratio * twist (side o b) g.u
theorem scale_eq (hx : x ∈ dom o P g) (hy : y ∈ dom o P g) :
    ((Y.atPt (send o g x) - Y.atPt (send o g y) : F.K) : ℂ) =
    X.factor Y g * ((X.atPt x - X.atPt y : F.K) : ℂ) := by
  rw [Y.sub _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2,
    X.sub _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1]
  unfold send Motion.act factor
  rw [add_sub_add_right_eq_sub,← mul_sub,← twist_sub,twist_mul,twist_xor]
  field_simp [X.nz]
theorem valid (hg : 2 ≤ Spin.freq o P g) : X.factor Y g ∈ F.K := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hg
  have h := X.scale_eq Y hx hy
  have hx' := (mem_filter.mp hx).1
  have hy' := (mem_filter.mp hy).1
  have hn : ((X.atPt x - X.atPt y : F.K) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (X.inj.ne hx' hy' hne))
  rw [← (div_eq_iff hn).mpr h]
  exact F.K.div_mem (Subtype.property _) (Subtype.property _)
def slope (g : Motion) : F.K := asField F (X.factor Y g)
theorem slope_coe (hg : 2 ≤ Spin.freq o P g) : (X.slope Y g : ℂ) = X.factor Y g :=
  asField_coe (X.valid Y hg)
theorem scale (hg : 2 ≤ Spin.freq o P g) (hx : x ∈ dom o P g) (hy : y ∈ dom o P g) :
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
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
namespace Axis
variable (X : Axis P F b) (Y : Axis P F (side o b))
theorem moved (hz : z ∈ all P) :
    Y.delta z.2 = X.slope Y (move o z) * X.delta z.1 := by
  have h := X.scale Y (freq_two o hz) (snd_mem o hz) (fst_mem o hz)
  rw [send_snd o hz,send_fst] at h
  exact h
theorem slope_ne (hz : z ∈ all P) : X.slope Y (move o z) ≠ 0 := by
  intro he
  have h := X.moved Y hz
  rw [he,zero_mul] at h
  exact Y.delta_ne (mem_comparisons.mp hz).2.1 h
theorem prod_factor (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1) :
    X.factor Y g * X'.factor Y' g = Y.ratio/X.ratio * (Y'.ratio/X'.ratio) := by
  have he : side o (!b) = !(side o b) := by cases b <;> cases o <;> rfl
  have hh : twist (side o b) g.u * twist (side o (!b)) g.u = 1 := by
    rw [he,twist_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,twist_norm,hg]
    norm_num
  unfold factor
  rw [mul_mul_mul_comm,hh,mul_one]
theorem prod_slope (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1)
    (hg' : 2 ≤ Spin.freq o P g) :
    ((X.slope Y g * X'.slope Y' g : F.K) : ℂ) = Y.ratio/X.ratio * (Y'.ratio/X'.ratio) := by
  change (X.slope Y g : ℂ) * (X'.slope Y' g : ℂ) = _
  rw [X.slope_coe Y hg',X'.slope_coe Y' hg',X.prod_factor Y X' Y' hg]
def anchor (P : Finset ℂ) (o : Bool) (g : Motion) :=
  if h : (dom o P g).Nonempty then h.choose else 0
def trans (g : Motion) :=
  Y.atPt (send o g (anchor P o g)) - X.slope Y g * X.atPt (anchor P o g)
theorem formula (hg : 2 ≤ Spin.freq o P g) (hx : x ∈ dom o P g) :
    Y.atPt (send o g x) = X.slope Y g * X.atPt x + X.trans Y g := by
  have ha : anchor P o g ∈ dom o P g := by
    have hh : (dom o P g).Nonempty := ⟨x,hx⟩
    rw [anchor,dif_pos hh]
    exact hh.choose_spec
  have he := X.scale Y hg hx ha
  unfold trans
  linear_combination he
variable (Y : Axis P F b)
abbrev coeff := X.slope (o := false) Y
abbrev shift := X.trans (o := false) Y
theorem opposite_coeff (hz : z ∈ all P) :
    X.coeff Y (ofPair (opposite z)) = - X.coeff Y (ofPair z) := by
  have h₁ := X.moved (o := false) Y hz |>.symm
  have h₂ := X.moved (o := false) Y (opposite_mem hz) |>.symm
  apply mul_right_cancel₀ (X.delta_ne (mem_comparisons.mp hz).1)
  rw [neg_mul]
  change X.coeff Y (ofPair (opposite z)) * X.delta z.1 = Y.delta (opposite z).2 at h₂
  change X.coeff Y (ofPair z) * X.delta z.1 = Y.delta z.2 at h₁
  rw [h₂,h₁]
  exact (neg_sub _ _).symm
theorem coeff_unit (hz : z ∈ all P) (hs : val p (X.delta z.1) = 1)
    (ht : val p (Y.delta z.2) = 1) : val p (X.coeff Y (ofPair z)) = 1 := by
  have h : Y.delta z.2 = X.coeff Y (ofPair z) * X.delta z.1 := X.moved (o := false) Y hz
  rw [h,map_mul,hs,mul_one] at ht
  exact ht
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
namespace Axis
variable (X Y : Axis P F b)
theorem first (hz : z ∈ all P) :
    Y.atPt z.2.1 = X.coeff Y (ofPair z) * X.atPt z.1.1 + X.shift Y (ofPair z) := by
  have h := X.formula (o := false) Y (freq_two _ hz) (fst_mem _ hz)
  rw [send_fst] at h
  exact h
theorem last (hz : z ∈ all P) :
    Y.atPt z.2.2 = X.coeff Y (ofPair z) * X.atPt z.1.2 + X.shift Y (ofPair z) := by
  have h := X.formula (o := false) Y (freq_two _ hz) (snd_mem _ hz)
  rw [send_snd _ hz] at h
  exact h
def labels (p : Place F.K) (n : ℕ) := code p n ∘ X.atPt
def linear (p : Place F.K) (g : Motion) := action p (X.coeff Y g)
def tag (p : Place F.K) (g : Motion) := red p (X.coeff Y g)
structure UnitPair (p : Place F.K) (A : Finset Comparison) : Prop where
  sub : A ⊆ all P
  src : ∀ z ∈ A, val p (X.delta z.1) = 1
  tgt : ∀ z ∈ A, val p (Y.delta z.2) = 1
namespace UnitPair
variable {X Y : Axis P F b} (h : X.UnitPair Y p A)
include h in
theorem unit (hz : z ∈ A) : val p (X.coeff Y (ofPair z)) = 1 :=
  X.coeff_unit Y (h.sub hz) (h.src z hz) (h.tgt z hz)
include h in
theorem unit' (hg : g ∈ A.image ofPair) : val p (X.coeff Y g) = 1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact h.unit hz
set_option maxHeartbeats 1600000 in
def affine (h : X.UnitPair Y p A) (n : ℕ) :
    Affine A (X.labels p n) (Y.labels p n) where
  linear := X.linear Y p
  shift := code p n ∘ X.shift Y
  first := by
    intro z hz
    simp only [linear,labels,Function.comp_apply,X.first Y (h.sub hz),
      map_add,code_scale (h.unit hz)]
  last := by
    intro z hz
    simp only [linear,labels,Function.comp_apply,X.last Y (h.sub hz),
      map_add,code_scale (h.unit hz)]
  across := by
    intro z hz
    have he := X.first Y (opposite_mem (h.sub hz))
    rw [X.opposite_coeff Y (h.sub hz),neg_mul] at he
    change code p n (Y.atPt (opposite z).2.1) = _
    rw [he,map_add,map_neg,code_scale (h.unit hz)]
    rfl
  cross := by
    intro z hz
    have he := X.last Y (opposite_mem (h.sub hz))
    rw [X.opposite_coeff Y (h.sub hz),neg_mul] at he
    change code p n (Y.atPt (opposite z).2.2) = _
    rw [he,map_add,map_neg,code_scale (h.unit hz)]
    rfl
  same := by
    intro z hz w hw he
    have hh := congrArg (X.coeff Y) he
    rw [X.opposite_coeff Y (h.sub hz),X.opposite_coeff Y (h.sub hw),neg_inj] at hh
    rw [linear,linear,hh]
include h
theorem travel (hu : U ⊆ P) (n : ℕ) :
    transports (A.image ofPair) U P (X.labels p n) (Y.labels p n) (X.linear Y p) := by
  intro g hg x hx hx' y hy hy'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  have he : Y.atPt ((ofPair z).act x) - Y.atPt ((ofPair z).act y) =
      X.coeff Y (ofPair z) * (X.atPt x - X.atPt y) :=
    X.scale (o := false) Y (freq_two false (h.sub hz))
      (mem_filter.mpr ⟨hu hx,hx'⟩) (mem_filter.mpr ⟨hu hy,hy'⟩)
  simp only [linear,labels,Function.comp_apply,← map_sub,he,code_scale (h.unit hz)]
set_option maxHeartbeats 1600000 in
theorem determined :
    Local.determined A (X.labels p 1) (Y.labels p 1) (X.tag Y p) := by
  intro z hz w hw h₁ h₂ h₃ h₄
  have hs : red p (X.delta z.1) = red p (X.delta w.1) := by
    apply (one_res (h.src _ hz).le (h.src _ hw).le).mp
    unfold labels at h₁ h₂
    simp only [Function.comp_apply] at h₁ h₂
    rw [delta,delta,map_sub,map_sub,h₁,h₂]
  have ht : red p (Y.delta z.2) = red p (Y.delta w.2) := by
    apply (one_res (h.tgt _ hz).le (h.tgt _ hw).le).mp
    unfold labels at h₃ h₄
    simp only [Function.comp_apply] at h₃ h₄
    rw [delta,delta,map_sub,map_sub,h₃,h₄]
  have hh (z) (hz : z ∈ A) :
      red p (Y.delta z.2) = X.tag Y p (ofPair z) * red p (X.delta z.1) := by
    rw [show Y.delta z.2 = X.coeff Y (ofPair z) * X.delta z.1 from
      X.moved (o := false) Y (h.sub hz)]
    exact red_mul (h.unit hz).le (h.src _ hz).le
  rw [hh _ hz,hh _ hw,hs] at ht
  exact mul_right_cancel₀ (red_ne (h.src _ hw)) ht
end UnitPair
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
namespace Axis
variable (X : Axis P F b)
def residue (p : Place F.K) (x : ℂ) := red p (X.atPt x)
def inside (p : Place F.K) (U : Finset ℂ) := ∀ x ∈ U, val p (X.atPt x) ≤ 1
def units (p : Place F.K) (D : Finset Segment) := ∀ s ∈ D, val p (X.delta s) = 1
structure Normal (p : Place F.K) (U V : Finset ℂ) : Prop where
  bounded : X.inside p (U ∪ V)
  cut : X.units p (U ×ˢ V)
variable {X} {Y : Axis P F b}
theorem inside.labels_iff (h : X.inside p U) (hx : x ∈ U) (hy : y ∈ U) :
    X.labels p 1 x = X.labels p 1 y ↔ X.residue p x = X.residue p y :=
  one_res (h _ hx) (h _ hy)
theorem inside.count (h : X.inside p U) :
    (U.image (X.labels p 1)).card = (U.image (X.residue p)).card := by
  have hi : Set.InjOn (digit p) (U.image (X.labels p 1)) := by
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    apply (h.labels_iff ha hb).mpr
    exact (code_one (h a ha)).symm.trans (he.trans (code_one (h b hb)))
  rw [← card_image_of_injOn hi,image_image]
  exact congrArg card (image_congr (fun x hx => code_one (h _ hx)))
set_option maxHeartbeats 1600000 in
theorem Normal.scalar (h : X.Normal p U V) (hu : U ⊆ P) (hv : V ⊆ P)
    (he : ((U.image (X.residue p)).card:ℝ) ≤ B)
    (ht : ∀ i ∈ I, ∃ Y : Axis P F b, Y.units p (G i)) :
    ScalarData P U V I G H B (X.labels p) (step p) := by
  refine ⟨fun i => funext (fun x => code_step p i (X.atPt x)), separate p X.inj, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [labels,Function.comp_apply,code_base,cls_zero]
    exact h.bounded x hx
  · rw [inside.count (X := X) (p := p) (U := U)
        (fun _ hx => h.bounded _ (mem_union_left _ hx))]
    exact he
  · intro n i hi A ha hs hg
    obtain ⟨Y,hh⟩ := ht _ hi
    have a : X.UnitPair Y p A :=
      ⟨ha.direct.all,fun _ hx => h.cut _ (hs _ hx),fun _ hx => hh _ (hg _ hx)⟩
    exact ⟨_,⟨a.affine n⟩⟩
  · intro i hi A ha hs hg
    obtain ⟨Y,hh⟩ := ht _ hi
    have a : X.UnitPair Y p A :=
      ⟨ha.direct.all,fun _ hx => h.cut _ (hs _ hx),fun _ hx => hh _ (hg _ hx)⟩
    refine ⟨Y.labels p,X.linear Y p,(fun g x => if step p x = 0 then X.linear Y p g x else 0),
      (a.affine 1).link ha.direct.all,?_,a.travel (union_subset hu hv),fun _ hg => action_commutes (a.unit' hg),?_⟩
    · intro z hz w hw h₁ h₂ h₃ h₄
      have hh := action_agrees (a.unit hz) (a.unit hw) (a.determined _ hz _ hw h₁ h₂ h₃ h₄)
      funext x
      dsimp only
      split
      · exact hh x (by assumption)
      · rfl
    · intro z hz w hw he x hx
      simpa only [hx,if_true,AddMonoidHom.id_apply] using congrFun he x
theorem Normal.characteristic (a : Bed P U V I G C H K Q Z) (r : Reserves K Z B M k m)
    (h : X.Normal p U V)
    (hc : ∀ x ∈ U, ∀ y ∈ U, X.residue p x = X.residue p y)
    (ht : ∀ i ∈ I, ∃ Y : Axis P F b, Y.units p (G i)) :
    (prime p:ℝ) < M^50 := by
  have hh : X.inside p U := fun _ hx => h.bounded _ (mem_union_left _ hx)
  have he : ((U.image (X.residue p)).card:ℝ) ≤ B := by
    have h₁ : (U.image (X.residue p)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact hc _ hu _ hv
    exact le_trans (by exact_mod_cast h₁ : ((U.image (X.residue p)).card:ℝ) ≤ 1)
      (by linarith [r.base,r.ge])
  exact (h.scalar (H := H) a.side₁ a.side₂ he ht).characteristic a r
    (digit_order p) (fun _ hx _ hy => (hh.labels_iff hx hy).mpr (hc _ hx _ hy))
end Axis
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}
-- HeavyRows
structure Stage (P : Finset ℂ) (C H R Y J N K Q Z : ℝ) : Prop extends Regular P C H where
  base : 1024 ≤ Y
  broad : 256 ≤ Q
  small : 1 ≤ R
  density : R ≤ Y
  rows : Y^110 ≤ J
  tests : J*K ≤ N
  units : J^2*1024*Y ≤ Z
  sides : 4*R*J ≤ Z
  room : K^2 ≤ H
  cap : K ≤ P.card
  cut : Y^100 ≤ H
  law : RectLaw P H N (2*R*Q^2) (scale P C/Y)
namespace Stage
variable (a : Stage P C H R Y J N K Q Z)
include a
theorem yp : 0 < Y := by linarith [a.base]
theorem rp : 0 < R := by linarith [a.small]
theorem qp : 0 < Q := by linarith [a.broad]
theorem nn : 0 ≤ scale P C := scale_nn P a.pos
theorem np : 0 < (P.card:ℝ) := Nat.cast_pos.mpr a.nonempty
theorem yp₁ : 1 ≤ Y := by linarith [a.base]
theorem toJ {n : ℕ} (hn : n ≤ 110) : Y^n ≤ J :=
  (pow_le_pow_right₀ a.yp₁ hn).trans a.rows
theorem large : 1 ≤ J := by simpa using a.toJ (n := 0) (by decide)
theorem jp : 0 < J := one_pos.trans_le a.large
theorem zp : 0 < Z := by have := a.yp; have := a.jp; exact lt_of_lt_of_le (by positivity) a.units
theorem spend (hi : (I.card:ℝ) ≤ J) :
    (I.card:ℝ)^2 * threshold P C Z ≤ scale P C/Y := by
  have hz := a.zp
  have hp := a.yp
  have h : (I.card:ℝ)^2 * 1024 * Y ≤ Z := by apply le_trans _ a.units; gcongr
  rw [threshold,← div_eq_mul_inv,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ hz hp]
  linarith only [mul_le_mul_of_nonneg_right h a.nn]
theorem sum_ok (hi : (I.card:ℝ) ≤ J)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, ((F i).card : ℝ)) :
    (P.card:ℝ)^2 * Q^2 ≤ 2*R*Q^2 * (∑ i ∈ I, ((F i).card : ℝ)) -
      (2*R*Q^2) * I.card * (2*(P.card:ℝ)^2 / Z) := by
  have hr := a.rp
  have hi' : 4*R*I.card ≤ Z := (mul_le_mul_of_nonneg_left hi (by positivity)).trans a.sides
  have hq := a.qp
  have hz := a.zp
  have hl : (2*R*Q^2)*I.card*(2*(P.card:ℝ)^2 / Z) ≤ (P.card:ℝ)^2 * Q^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right hi' (show 0 ≤ (P.card:ℝ)^2 * Q^2 by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_right hs (sq_nonneg Q)]
set_option maxHeartbeats 1600000 in
theorem select (h : Room K Z B) (hi : (I.card:ℝ) ≤ J)
    (ho : (I : Set α).PairwiseDisjoint fun i => X i ×ˢ X' i)
    (hu : ∀ i ∈ I, X i ⊆ P) (hv : ∀ i ∈ I, X' i ⊆ P)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, (((X i).card : ℝ) * (X' i).card)) :
    ∃ i ∈ I, Bed P (X i) (X' i) I (fun i => X i ×ˢ X' i) C H K Q Z := by
  have hr := a.rp
  have hq := a.qp
  have hn := a.nn
  have hz := a.zp
  have hk := h.kpos
  have hp := a.np
  obtain ⟨i,hi,hb,he⟩ := a.law.select ho (fun _ hx => product_subset_product (hu _ hx) (hv _ hx))
    (by unfold threshold; positivity) hk.le (by positivity) (by positivity) (a.spend hi)
    ((mul_le_mul_of_nonneg_right hi hk.le).trans a.tests)
    (by positivity) (a.sum_ok hi (by simpa only [card_product,Nat.cast_mul] using hs))
  rw [card_product,Nat.cast_mul,div_le_iff₀ hz] at hb
  refine ⟨i,hi,a.toRegular,hu i hi,hv i hi,h.base,a.broad,?_,?_,a.room,a.cap,he⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hb,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hv i hi))) (show 0 ≤ Z*(X i).card by positivity)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hb,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hu i hi))) (show 0 ≤ Z*(X' i).card by positivity)]
theorem compare (ht : Tiled D N) (hd : D ⊆ P ×ˢ P) (hs : (P.card:ℝ)^2 ≤ R*D.card) :
    Many P H (scale P C/Y) D D := by
  apply a.law D hd ht
  apply hs.trans
  have hr := a.rp
  have hq : 1 ≤ Q^2 := one_le_pow₀ (by linarith [a.broad])
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hr,mul_le_mul_of_nonneg_left hq hr.le]) (Nat.cast_nonneg _)
end Stage
end Erdos89.Local
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
theorem restrict_bed (a : Bed P U V I G C H K Q Z) {G' : α → Finset Segment}
    (h : ∀ i ∈ I, ∀ z ∈ all P, z.1 ∈ U ×ˢ V → z.2 ∈ G i → z.2 ∈ G' i) :
    Bed P U V I G' C H K Q Z := by
  refine {a with tests := ?_}
  intro D hd ht hs
  obtain ⟨i,hi,A,ha,h₁,h₂,he⟩ := a.tests D hd ht hs
  exact ⟨i,hi,A,ha,h₁,fun _ hz => h i hi _ (ha.direct.all hz) (hd (h₁ _ hz)) (h₂ _ hz),he⟩
def FixedFirst (P U V : Finset ℂ) (F : StableField) (I : Finset α)
    (G : α → Finset Segment) (M : ℝ) : Prop :=
  ∃ (p : Place F.K) (b : Bool) (X : Axis P F b),
    M^50 ≤ (prime p:ℝ) ∧ X.Normal p U V ∧
    (∀ x ∈ U, ∀ y ∈ U, X.residue p x = X.residue p y) ∧
    ∀ i ∈ I, ∃ Y : Axis P F b, ∀ z ∈ all P, z.1 ∈ U ×ˢ V → z.2 ∈ G i →
      val p (Y.delta z.2) = 1
theorem FixedFirst.impossible (a : Bed P U V I G C H K Q Z) (r : Reserves K Z B M k m)
    (f : FixedFirst P U V F I G M) : False := by
  obtain ⟨p,b,X,hp,hx,hc,ht⟩ := f
  let Y (i : α) : Axis P F b := if hi : i ∈ I then (ht i hi).choose else X
  have hy (i : α) (hi : i ∈ I) :
      ∀ z ∈ all P, z.1 ∈ U ×ˢ V → z.2 ∈ G i → val p ((Y i).delta z.2) = 1 := by
    simp only [Y, dif_pos hi]
    exact (ht i hi).choose_spec
  let G' := fun i => (G i).filter fun s => val p ((Y i).delta s) = 1
  have a' : Bed P U V I G' C H K Q Z := restrict_bed a
    (fun i hi z hz hu hv => mem_filter.mpr ⟨hv,hy i hi z hz hu hv⟩)
  exact hp.not_gt (hx.characteristic a' r hc
    (fun i _ => ⟨Y i,fun _ hs => (mem_filter.mp hs).2⟩))
theorem small_family {R Y J N : ℝ} {L T : α → Finset ℂ}
    (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hi : (I.card:ℝ) ≤ J)
    (ho : (I : Set α).PairwiseDisjoint fun i => L i ×ˢ T i)
    (hu : ∀ i ∈ I, L i ⊆ P) (hv : ∀ i ∈ I, T i ⊆ P)
    (hf : ∀ i ∈ I, FixedFirst P (L i) (T i) F I (fun j => L j ×ˢ T j) M) :
    R * ∑ i ∈ I, (((L i).card : ℝ) * (T i).card) < (P.card:ℝ)^2 := by
  by_contra! h
  obtain ⟨i,hi,b⟩ := a.select r.toRoom hi ho hu hv h
  exact (hf _ hi).impossible b r
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}
set_option maxHeartbeats 1600000 in
theorem one_mark (r : Regular P C H) (a : Good P H A) (he : D ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D) (f : Segment → ι)
    (hf : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w → f (left z) = f (left w))
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hc : ∀ i, ((bin D f i).card:ℝ) * Z^8 ≤ (P.card:ℝ)^2) :
    (A.card:ℝ) ≤ scale P C / Z := by
  have hp : 0 < Z := by linarith
  have hr : 1 ≤ Z := by linarith
  have hn := scale_nn P r.pos
  have hs : 2 / Z^2 ≤ 1 := (div_le_one (by positivity)).mpr
    ((by linarith : 2 ≤ Z).trans (le_self_pow₀ hr (by decide)))
  refine (marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid he hl f ?_
    (by positivity) hs).trans ?_
  · intro g hg
    have hcnt : (marked A f g).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨z,hz,ez,rfl⟩ := marked_iff.mp hi
      obtain ⟨w,hw,ew,rfl⟩ := marked_iff.mp hj
      exact hf _ hz _ hw (ez.trans ew.symm)
    refine (sum_le_card_nsmul _ _ (((2:ℝ)/Z^2)^2 * P.card) ?_).trans ?_
    · intro i _
      have h₁ : √((bin D f i).card:ℝ) ≤ P.card / Z^4 := by
        refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
        rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
        exact hc i
      have h₂ : (P.card:ℝ)/H ≤ P.card/Z^4 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hh
      rw [weight,div_pow,← pow_mul,div_mul_eq_mul_div,mul_div_assoc,show 2*2 = (4:ℕ) by rfl]
      linarith only [h₁,h₂,show 0 ≤ (P.card:ℝ) / Z^4 by positivity]
    · rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcnt)
  · rw [← mul_div_assoc,div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp]
    have he' : 64*Z ≤ Z^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right he' hn]
theorem single_part (r : Regular P C H) (a : Good P H A) (he : D ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hc : (D.card:ℝ) * Z^8 ≤ (P.card:ℝ)^2) :
    (A.card:ℝ) ≤ scale P C / Z := by
  apply one_mark r a he hl (fun _ => ()) (by intros; rfl) hz hh
  intro i
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ D)))
    (by positivity)).trans hc
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}
set_option maxHeartbeats 1600000 in
theorem rare_cost [AddCommGroup ι] (r : Regular P C H) (a : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (f : ℂ → ι) (hl : ∀ z ∈ A, ¬weighty P f (Z^8) z.1.1)
    (hf : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w →
      f z.2.1 - f z.1.1 = f w.2.1 - f w.1.1) :
    (A.card:ℝ) ≤ scale P C / Z := by
  let U := P.filter fun x => ¬weighty P f (Z^8) x
  have hs : ∀ z ∈ A, left z ∈ U ×ˢ P := by
    intro z h
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (a.all h)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_offDiag.mp h₁).1,hl _ h⟩,
      (mem_offDiag.mp h₂).1⟩
  have hp : 0 < Z := by linarith
  apply one_mark r a (product_subset_product (filter_subset _ _) Subset.rfl) hs
    (fun p => f p.2 - f p.1) hf hz hh
  intro i
  rw [← le_div_iff₀ (by positivity : 0 < Z^8)]
  rw [sq,mul_div_assoc]
  apply Spatial.count_by (I := P) (f := Prod.snd) _ le_rfl (by positivity)
  · intro B hb he
    rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp only [card_empty,Nat.cast_zero]; positivity
    have h₁ : ¬weighty P f (Z^8) x.1 :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp (hb hx)).1).1).2
    unfold weighty loads at h₁
    apply le_trans _ ((le_div_iff₀ (by positivity)).mpr (le_of_not_ge h₁))
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro y hy
      obtain ⟨h',hf'⟩ := mem_filter.mp (hb hy)
      refine mem_filter.mpr ⟨(mem_filter.mp (mem_product.mp h').1).1,?_⟩
      have hh : f y.2 - f y.1 = f x.2 - f x.1 :=
        hf'.trans (mem_filter.mp (hb hx)).2.symm
      rw [show y.2 = x.2 from he _ hy _ hx] at hh
      exact sub_right_inj.mp hh
    · exact fun _ ha _ hb h => Prod.ext h (he _ ha _ hb)
  · exact fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}
structure Separate (P : Finset ℂ) (I : Finset α) (U V : α → Finset ℂ) : Prop where
  sub : ∀ i ∈ I, U i ⊆ P
  sub' : ∀ i ∈ I, V i ⊆ P
  disj : (I : Set α).PairwiseDisjoint U
  key : ∀ i ∈ I, ∀ j ∈ I, ∀ z ∈ all P, z.1 ∈ U i ×ˢ V i → z.2 ∈ U j ×ˢ V j → i = j
namespace Separate
variable (a : Stage P C H R Y J N K Q Z) (h : Separate P I X X')
include h
theorem sum : ∑ i ∈ I, ((X i).card : ℝ) ≤ P.card := by
  rw [← Nat.cast_sum,← card_biUnion h.disj]
  exact Nat.cast_le.mpr (card_le_card (biUnion_subset.mpr h.sub))
theorem trim {I' : Finset α} (hi : I' ⊆ I) {W : α → Finset ℂ} (hw : ∀ i ∈ I', W i ⊆ X i) :
    Separate P I' W X' where
  sub i h := (hw i h).trans (Separate.sub (by assumption) i (hi h))
  sub' i ht := h.sub' i (hi ht)
  disj := fun _ ha _ hb he => (h.disj (hi ha) (hi hb) he).mono (hw _ ha) (hw _ hb)
  key i ha j hb z hz hs ht := h.key _ (hi ha) _ (hi hb) z hz
    (product_subset_product (hw i ha) Subset.rfl hs)
    (product_subset_product (hw j hb) Subset.rfl ht)
include a
set_option maxHeartbeats 1600000 in
theorem collect (hi : (I.card:ℝ) ≤ N)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card)) :
    ∃ A : Finset Comparison, Both P H A ∧
    (∀ z ∈ A, ∃ i ∈ I, z.1 ∈ X i ×ˢ X' i ∧ z.2 ∈ X i ×ˢ X' i) ∧
    scale P C / Y < A.card := by
  let F := fun i => X i ×ˢ X' i
  have ho : (I:Set α).PairwiseDisjoint F := fun _ hx _ hy he =>
    disjoint_product.mpr (Or.inl (h.disj hx hy he))
  have ht : Tiled (I.biUnion F) N :=
    (Tiled.biUnion ho (fun _ _ => Tiled.rect _ _)).mono (by simpa using hi)
  obtain ⟨A,ha,h₁,h₂,he⟩ := a.compare ht (biUnion_subset.mpr
    (fun _ hx => product_subset_product (h.sub _ hx) (h.sub' _ hx)))
    (by rw [card_biUnion ho,Nat.cast_sum];simpa only [F,card_product,Nat.cast_mul] using hs)
  refine ⟨A,ha,?_,he⟩
  intro z hz
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (h₁ _ hz)
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp (h₂ _ hz)
  have he := h.key _ hi _ hj _ (ha.direct.all hz) hx hy
  subst j
  exact ⟨i,hi,hx,hy⟩
set_option maxHeartbeats 1600000 in
theorem light (hi : (I.card:ℝ) ≤ N)
    (hl : ∀ i ∈ I, ((X i).card:ℝ)*Y^8 ≤ P.card) :
    R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) < (P.card:ℝ)^2 := by
  by_contra! hs
  obtain ⟨A,ha,hb,he⟩ := h.collect a hi hs
  let D := I.biUnion fun i => X i ×ˢ X i
  apply he.not_ge
  have hy := a.yp
  refine single_part a.toRegular ha.direct (D := D) (biUnion_subset.mpr
    fun _ hx => product_subset_product (h.sub _ hx) (h.sub _ hx)) ?_ a.base
    ((pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) ?_
  · intro z hz
    obtain ⟨i,hi,h₁,h₂⟩ := hb _ hz
    exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1⟩⟩
  · apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity))
    rw [Nat.cast_sum,sum_mul,sq]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.sum (Nat.cast_nonneg P.card))
    rw [sum_mul]
    apply sum_le_sum
    intro i h'
    rw [card_product,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl _ h') (Nat.cast_nonneg _)
end Separate
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}
theorem Stage.budget (a : Stage P C H R Y J N K Q Z) (h : Room K Z B) : J ≤ N := by
  have hk : 1 ≤ K := by linarith [h.ble,h.top]
  exact (le_mul_of_one_le_right a.jp.le hk).trans a.tests
set_option maxHeartbeats 1600000 in
theorem rare_sum [AddCommGroup ι] (a : Stage P C H R Y J N K Q Z)
    (h : Separate P I X X') (hi : (I.card:ℝ) ≤ N) (hi' : (I.card:ℝ) ≤ Y^8)
    (f : α → ℂ → ι)
    (hl : ∀ i ∈ I, ∀ x ∈ X i, ¬weighty P (f i) (Y^80) x)
    (hf : ∀ i ∈ I, ∃ m : Motion → ι, ∀ z ∈ all P, z.1 ∈ X i ×ˢ X' i →
      z.2 ∈ X i ×ˢ X' i → f i z.2.1 - f i z.1.1 = m (ofPair z)) :
    R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) < (P.card:ℝ)^2 := by
  by_contra! hs
  obtain ⟨A,ha,hb,he⟩ := h.collect a hi hs
  have hp := a.yp
  have hn := a.nn
  have hz : 1024 ≤ Y^10 := a.base.trans (le_self_pow₀ a.yp₁ (by decide))
  apply he.not_ge
  have hh : (I.card:ℝ)*(scale P C/Y^10) ≤ scale P C/Y := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    have : (I.card:ℝ) * Y ≤ Y^10 :=
      (mul_le_mul_of_nonneg_right hi' hp.le).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ a.yp₁ (by decide))
    linarith only [mul_le_mul_of_nonneg_right this hn]
  apply le_trans _ hh
  apply cover_cost (fun i z => z.1 ∈ X i ×ˢ X' i ∧ z.2 ∈ X i ×ˢ X' i) hb
  intro i hm D hd hc
  obtain ⟨u,hu⟩ := hf _ hm
  apply rare_cost a.toRegular (ha.direct.mono hd) hz
    (by rw [← pow_mul]; exact (pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) (f i)
  · rw [← pow_mul]
    exact fun _ hx => hl _ hm _ (mem_product.mp (hc _ hx).1).1
  · intro z hz w hw hh'
    rw [hu _ (ha.direct.all (hd hz)) (hc _ hz).1 (hc _ hz).2,
      hu _ (ha.direct.all (hd hw)) (hc _ hw).1 (hc _ hw).2,hh']
set_option maxHeartbeats 1600000 in
theorem Separate.reduce [AddCommGroup ι] (a : Stage P C H R Y J N K Q Z)
    (h : Separate P I X X') (hi : (I.card:ℝ) ≤ N) (f : α → ℂ → ι)
    (hf : ∀ i ∈ I, ∃ m : Motion → ι, ∀ z ∈ all P, z.1 ∈ X i ×ˢ X' i →
      z.2 ∈ X i ×ˢ X' i → f i z.2.1 - f i z.1.1 = m (ofPair z)) :
    ∃ I' ⊆ I, (I'.card:ℝ) ≤ Y^8 ∧
      R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) ≤
      R * (∑ i ∈ I', (((X i).filter (weighty P (f i) (Y^80))).card:ℝ) * (X' i).card)
        + 2*(P.card:ℝ)^2 := by
  let I' := I.filter fun i => (P.card:ℝ) ≤ (X i).card * Y^8
  have hs : I' ⊆ I := filter_subset _ _
  have hp := a.yp
  have hn := a.np
  have h' : Separate P I' X X' := h.trim hs (fun _ _ => Subset.rfl)
  have hc : (I'.card:ℝ) ≤ Y^8 := by
    apply le_of_mul_le_mul_right _ hn
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun i (hi : i ∈ I') => (mem_filter.mp hi).2))
    rw [← sum_mul,mul_comm (Y^8)]
    exact mul_le_mul_of_nonneg_right h'.sum (by positivity)
  have h₁ := (h.trim (show I \ I' ⊆ I from sdiff_subset) (fun _ _ => Subset.rfl)).light a
    ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hi) (by
      intro i hx
      obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
      exact le_of_not_ge (fun hc => hv (mem_filter.mpr ⟨hu,hc⟩)))
  let D := fun i => (X i).filter fun x => ¬ weighty P (f i) (Y^80) x
  have hd : ∀ i, D i ⊆ X i := fun _ => filter_subset _ _
  have h₂ := rare_sum a (h.trim hs (fun _ _ => hd _))
    ((Nat.cast_le.mpr (card_le_card hs)).trans hi) hc f (fun _ _ _ hx => (mem_filter.mp hx).2)
    (fun i hi => by
      obtain ⟨u,hu⟩ := hf _ (hs hi)
      exact ⟨u,fun z hz hu' hv' => hu _ hz (product_subset_product (hd _) Subset.rfl hu')
        (product_subset_product (hd _) Subset.rfl hv')⟩)
  refine ⟨I',hs,hc,?_⟩
  have he : (∑ i ∈ I', (((X i).filter (weighty P (f i) (Y^80))).card:ℝ)*(X' i).card) +
      (∑ i ∈ I', ((D i).card:ℝ)*(X' i).card) =
      ∑ i ∈ I', ((X i).card:ℝ)*(X' i).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    rw [← add_mul,← Nat.cast_add,card_filter_add_card_filter_not]
  have ht := sum_sdiff (f := fun i => ((X i).card:ℝ)*(X' i).card) hs
  linarith only [h₁,h₂,congrArg (R * ·) ht,congrArg (R * ·) he]
end Erdos89.Local
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
namespace Axis
variable (X : Axis P F b)
-- ExteriorBound
def shell (p : Place F.K) (x : ℂ) := (val p (X.atPt x)).log
theorem shell_val (hx : 1 < val p (X.atPt x)) :
    val p (X.atPt x) = WithZero.exp (X.shell p x) :=
  (WithZero.exp_log (zero_lt_one.trans hx).ne').symm
theorem outer {s : Segment} (h₁ : 1 < val p (X.atPt s.1)) (h₂ : val p (X.atPt s.2) ≤ 1) :
    val p (X.delta s) = val p (X.atPt s.1) :=
  (val p).map_sub_eq_of_lt_right (h₂.trans_lt h₁)
theorem outer_mark (hz : z ∈ all P) (h₁ : 1 < val p (X.atPt z.1.1))
    (h₂ : val p (X.atPt z.1.2) ≤ 1) (h₃ : 1 < val p (X.atPt z.2.1))
    (h₄ : val p (X.atPt z.2.2) ≤ 1) :
    X.shell p z.2.1 - X.shell p z.1.1 = (val p (X.coeff X (ofPair z))).log := by
  have he : X.delta z.2 = X.coeff X (ofPair z) * X.delta z.1 :=
    X.moved (o := false) X hz
  have hh := congrArg (val p) he
  rw [map_mul,X.outer h₁ h₂,X.outer h₃ h₄] at hh
  have hn : val p (X.coeff X (ofPair z)) ≠ 0 :=
    (val p).ne_zero_iff.mpr (X.slope_ne (o := false) X hz)
  rw [shell,shell,hh,WithZero.log_mul hn (zero_lt_one.trans h₁).ne',add_sub_cancel_right]
set_option maxHeartbeats 1600000 in
theorem constant_outer (hu : U.Nonempty) (hu' : ∀ x ∈ U, 1 < val p (X.atPt x))
    (hv : X.inside p V) (hc : ∀ x ∈ U, X.shell p x = q) :
    ∃ W : Axis P F b, W.Normal p V U ∧ ∀ x ∈ V, ∀ y ∈ V, W.residue p x = W.residue p y := by
  obtain ⟨x,hx⟩ := hu
  have hp := hu' x hx
  have hp' := zero_lt_one.trans hp
  have hn : X.atPt x ≠ 0 := (val p).ne_zero_iff.mp hp'.ne'
  let W := X.adjust (X.atPt x)⁻¹ 0 (inv_ne_zero hn)
  have hc' (y) (hy : y ∈ U) : val p (X.atPt y) = val p (X.atPt x) := by
    rw [X.shell_val (hu' _ hy),X.shell_val hp,hc _ hx,hc _ hy]
  have h₁ (y) (hy : y ∈ V) : val p (W.atPt y) < 1 := by
    change val p ((X.atPt x)⁻¹*X.atPt y + 0) < 1
    rw [add_zero,map_mul,map_inv₀,inv_mul_lt_iff₀ hp',mul_one]
    exact (hv y hy).trans_lt hp
  have h₂ (y) (hy : y ∈ U) : val p (W.atPt y) = 1 := by
    change val p ((X.atPt x)⁻¹*X.atPt y + 0) = 1
    rw [add_zero,map_mul,map_inv₀,hc' _ hy,inv_mul_cancel₀ hp'.ne']
  refine ⟨W,⟨?_,?_⟩,?_⟩
  · intro y hy
    exact (mem_union.mp hy).elim (fun h => (h₁ y h).le) (fun h => (h₂ y h).le)
  · intro s hs
    obtain ⟨ha,hb⟩ := mem_product.mp hs
    exact ((val p).map_sub_eq_of_lt_left ((h₁ _ ha).trans_eq (h₂ _ hb).symm)).trans (h₂ _ hb)
  · intro y hy z hz
    exact ((red_zero_iff (h₁ _ hy).le).mpr (h₁ _ hy)).trans
      ((red_zero_iff (h₁ _ hz).le).mpr (h₁ _ hz)).symm
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
structure Exterior (P : Finset ℂ) (F : StableField) (I : Finset α)
    (U V : α → Finset ℂ) (M : ℝ) : Prop where
  sep : Separate P I U V
  out : ∀ i ∈ I, ∃ (p : Place F.K) (b : Bool) (X : Axis P F b),
    M^50 ≤ (prime p:ℝ) ∧ (∀ x ∈ U i, 1 < val p (X.atPt x)) ∧ X.inside p (V i)
variable {ι : Type*} [DecidableEq ι] {f : α → ℂ → ι}
set_option maxHeartbeats 1600000 in
theorem shell_split (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (s : Separate P I U' V') (hi : (I.card:ℝ) ≤ Y^8)
    (hb : ∀ i ∈ I, (((U' i).image (f i)).card : ℝ) ≤ Y^80)
    (hf : ∀ i ∈ I, ∃ (p : Place F.K) (b : Bool), M^50 ≤ (prime p:ℝ) ∧
      ∀ j ∈ (U' i).image (f i), ∃ X : Axis P F b,
      X.Normal p (V' i) ((U' i).filter (fun x => f i x = j)) ∧
      ∀ x ∈ V' i, ∀ y ∈ V' i, X.residue p x = X.residue p y) :
    R * ∑ i ∈ I, (((U' i).card:ℝ)*(V' i).card) < (P.card:ℝ)^2 := by
  let T := fun i => (U' i).image (f i)
  let L := I.sigma (α := fun _ => ι) T
  let W := fun j : (Σ _ : α, ι) => (U' j.1).filter (fun x => f j.1 x = j.2)
  let D := fun j : (Σ _ : α, ι) => V' j.1
  have hc : (L.card : ℝ) ≤ J := by
    rw [show L.card = ∑ i ∈ I, (T i).card from card_sigma _ _,Nat.cast_sum]
    apply le_trans (sum_le_card_nsmul _ _ _ hb)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ Y^80)).trans
      (by rw [← pow_add]; exact a.toJ (by decide))
  have hw : ∀ j, W j ⊆ U' j.1 := fun _ => filter_subset _ _
  have ho : (L:Set (Σ _ : α, ι)).PairwiseDisjoint W := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj hne
    by_cases h : i = j
    · subst j
      apply disjoint_left.mpr
      intro u hx hy
      have hxy : x = y := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
      exact hne (by rw [hxy])
    · exact (s.disj (mem_sigma.mp hi).1 (mem_sigma.mp hj).1 h).mono (hw _) (hw _)
  have h₁ : ∀ j ∈ L, W j ⊆ P :=
    fun j hj => (hw j).trans (s.sub _ (mem_sigma.mp hj).1)
  have h₂ : ∀ j ∈ L, D j ⊆ P := fun j hj => s.sub' _ (mem_sigma.mp hj).1
  have he : (∑ j ∈ L, ((D j).card:ℝ)*(W j).card) =
      ∑ i ∈ I, ((U' i).card:ℝ)*(V' i).card := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro i _
    dsimp only [D,W,T]
    rw [← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem (fun _ hx => mem_image_of_mem _ hx),mul_comm]
  rw [← he]
  apply small_family (F := F) a r hc (fun _ hx _ hy he =>
    disjoint_product.mpr (Or.inr (ho hx hy he))) h₂ h₁
  intro i hi
  obtain ⟨p,b,hp,hh⟩ := hf _ (mem_sigma.mp hi).1
  obtain ⟨X,hx,hc⟩ := hh _ (mem_sigma.mp hi).2
  refine ⟨p,b,X,hp,hx,hc,?_⟩
  intro j hj
  by_cases he : i.1 = j.1
  · obtain ⟨A,ha,_⟩ := hh _ (he.symm ▸ (mem_sigma.mp hj).2 :
      j.2 ∈ (U' i.1).image (f i.1))
    refine ⟨A,fun _ _ _ ht => ha.cut _ ?_⟩
    change _ ∈ (V' j.1) ×ˢ (U' j.1).filter (fun x => f j.1 x = j.2) at ht
    rw [← he] at ht
    exact ht
  · refine ⟨X,fun z hz hu hv => (he ?_).elim⟩
    apply s.key _ (mem_sigma.mp hi).1 _ (mem_sigma.mp hj).1 _ (backwards_mem hz)
    · exact mem_product.mpr ⟨hw _ (mem_product.mp hu).2,(mem_product.mp hu).1⟩
    · exact mem_product.mpr ⟨hw _ (mem_product.mp hv).2,(mem_product.mp hv).1⟩
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
set_option maxHeartbeats 1600000 in
theorem Exterior.area (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (h : Exterior P F I U' V' M) (hi : (I.card:ℝ) ≤ N) :
    R * ∑ i ∈ I, (((U' i).card:ℝ)*(V' i).card) < 3 * (P.card:ℝ)^2 := by
  have hr : ∀ i ∈ I, ∃ f : ℂ → ℤ,
      (∃ m : Motion → ℤ, ∀ z ∈ all P, z.1 ∈ U' i ×ˢ V' i → z.2 ∈ U' i ×ˢ V' i →
        f z.2.1 - f z.1.1 = m (ofPair z)) ∧
      ∃ (p : Place F.K) (b : Bool), M^50 ≤ (prime p:ℝ) ∧
        ∀ W ⊆ U' i, W.Nonempty → (∀ x ∈ W, ∀ y ∈ W, f x = f y) →
        ∃ X : Axis P F b, X.Normal p (V' i) W ∧
          ∀ x ∈ V' i, ∀ y ∈ V' i, X.residue p x = X.residue p y := by
    intro i hi
    obtain ⟨p,b,X,hp,hu,hv⟩ := h.out i hi
    refine ⟨X.shell p,⟨fun g => (val p (X.coeff X g)).log,?_⟩,p,b,hp,?_⟩
    · intro z hz h₁ h₂
      exact X.outer_mark hz (hu _ (mem_product.mp h₁).1) (hv _ (mem_product.mp h₁).2)
        (hu _ (mem_product.mp h₂).1) (hv _ (mem_product.mp h₂).2)
    · intro W hw hn he
      obtain ⟨x,hx⟩ := hn
      exact X.constant_outer ⟨x,hx⟩ (fun _ hy => hu _ (hw hy)) hv (fun y hy => he y hy x hx)
  choose! f hf hs using hr
  obtain ⟨L,hl,hc,he⟩ := h.sep.reduce a hi f hf
  let D := fun i => (U' i).filter (weighty P (f i) (Y^80))
  have hd (i) : D i ⊆ U' i := filter_subset _ _
  have H₁ := h.sep.trim hl (fun i _ => hd i)
  have h₂ : ∀ i ∈ L, (((D i).image (f i)).card:ℝ) ≤ Y^80 := by
    intro i hx
    apply le_trans _ (occupied_card a.nonempty (f i) (pow_nonneg a.yp.le 80))
    apply Nat.cast_le.mpr
    refine card_le_card (image_subset_iff.mpr (fun x hx' => ?_))
    exact (mem_filter.mp hx').2.mem (h.sep.sub i (hl hx) (hd _ hx'))
  have hh : R * ∑ i ∈ L, ((D i).card:ℝ)*(V' i).card < (P.card:ℝ)^2 := by
    apply shell_split a r H₁ hc h₂
    intro i hi
    obtain ⟨p,b,hp,hx⟩ := hs _ (hl hi)
    refine ⟨p,b,hp,?_⟩
    intro j hj
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hj
    exact hx _ ((filter_subset _ _).trans (hd _)) ⟨x,mem_filter.mpr ⟨hx',rfl⟩⟩
      (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  apply he.trans_lt
  change R * ∑ i ∈ L, ((D i).card:ℝ)*(V' i).card + 2*(P.card:ℝ)^2 < _
  linarith only [hh]
theorem isolated_area (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (X : Axis P F b) (hp : M^50 ≤ (prime p:ℝ)) (hu : U ⊆ P) (hv : V ⊆ P)
    (hu' : ∀ x ∈ U, 1 < val p (X.atPt x)) (hv' : X.inside p V) :
    R * (U.card:ℝ) * V.card < 3*(P.card:ℝ)^2 := by
  have h : Exterior P F {()} (fun _ => U) (fun _ => V) M :=
    ⟨⟨fun _ _ => hu,fun _ _ => hv,
      fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim,fun _ _ _ _ _ _ _ _ =>
        Subsingleton.elim _ _⟩,
      fun _ _ => ⟨p,b,X,hp,hu',hv'⟩⟩
  have hh := h.area a r (by simpa using a.large.trans (a.budget r.toRoom))
  simpa [mul_assoc] using hh
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
namespace Axis
-- EveryPlace
def interior (X : Axis P F b) (p : Place F.K) (U : Finset ℂ) :=
  U.filter fun x => val p (X.atPt x) ≤ 1
theorem inside_interior (X : Axis P F b) (p : Place F.K) (U : Finset ℂ) :
    X.inside p (X.interior p U) := fun _ hx => (mem_filter.mp hx).2
theorem outside {X : Axis P F b} (hx : x ∈ U \ X.interior p U) : 1 < val p (X.atPt x) :=
  lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
theorem inside.unit {X : Axis P F b} (h : X.inside p U) {s : Segment}
    (ha : s.1 ∈ U) (hb : s.2 ∈ U) (he : X.residue p s.1 ≠ X.residue p s.2) :
    val p (X.delta s) = 1 := by
  apply le_antisymm ((Valuation.map_sub _ _ _).trans (max_le (h _ hb) (h _ ha)))
  exact le_of_not_gt fun hc => he (((red_iff (h _ hb) (h _ ha)).mpr hc).symm)
def radius (X : Axis P F b) (p : Place F.K) (s : Segment) := val p (X.delta s)
set_option maxHeartbeats 1600000 in
theorem scale_to (X : Axis P F b) (p : Place F.K) {s : Segment}
    (hs : 0 < X.radius p s) :
    ∃ Z : Axis P F b,
      (∀ x, val p (Z.atPt x) ≤ 1 ↔ X.radius p (s.1,x) ≤ X.radius p s) ∧
      ∀ t, val p (Z.delta t) < 1 ↔ X.radius p t < X.radius p s := by
  have hn := (val p).ne_zero_iff.mp (show val p (X.delta s) ≠ 0 from hs.ne')
  let u := (X.delta s)⁻¹
  let Z := X.adjust u (-(u * X.atPt s.1)) (inv_ne_zero hn)
  refine ⟨Z,?_,?_⟩
  · intro x
    change val p (u * _ + - _) ≤ 1 ↔ _
    rw [← sub_eq_add_neg,← mul_sub,map_mul]
    change (val p (X.delta s)⁻¹ * X.radius p (s.1,x) ≤ 1) ↔ _
    rw [map_inv₀,inv_mul_le_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
    rfl
  · intro t
    change val p ((u*_ + _) - (u*_ + _)) < 1 ↔ _
    rw [add_sub_add_right_eq_sub,← mul_sub,map_mul]
    change (val p (X.delta s)⁻¹ * X.radius p t < 1) ↔ _
    rw [map_inv₀,inv_mul_lt_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
    rfl
theorem large_pair {r : ℝ} (X : Axis P F b) (p : Place F.K)
    (hu : U ⊆ P) (hr : 1 < r) (hc : r ≤ U.card) :
    ∃ s ∈ U ×ˢ U, 0 < X.radius p s ∧ ∀ t ∈ U ×ˢ U, X.radius p t ≤ X.radius p s := by
  have hh : 1 < U.card := by exact_mod_cast (hr.trans_le hc)
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hh
  have ht : (x,y) ∈ U ×ˢ U := mem_product.mpr ⟨hx,hy⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image _ (X.radius p) ⟨_,ht⟩
  refine ⟨s,hs,lt_of_lt_of_le ?_ (hmax _ ht),hmax⟩
  exact lt_of_le_of_ne zero_le ((val p).ne_zero_iff.mpr (X.delta_ne
    (mem_offDiag.mpr ⟨hu hx,hu hy,hne⟩ : (x,y) ∈ P.offDiag))).symm
set_option maxHeartbeats 1600000 in
theorem ball {r : ℝ} (X : Axis P F b) (p : Place F.K)
    (hu : U ⊆ P) (hr : 1 < r) (hc : r ≤ U.card) :
    ∃ Z : Axis P F b, r ≤ (Z.interior p U).card ∧
      ∀ i, Erdos89.freq (Z.interior p U) (Z.residue p) i < r := by
  let good := fun s => 0 < X.radius p s ∧
    r ≤ ((U.filter fun x => X.radius p (s.1,x) ≤ X.radius p s).card : ℝ)
  have hn : ((U ×ˢ U).filter good).Nonempty := by
    obtain ⟨s,hs,hp,hmax⟩ := X.large_pair p hu hr hc
    refine ⟨s,mem_filter.mpr ⟨hs,hp,?_⟩⟩
    rw [filter_true_of_mem (fun x hx => hmax (s.1,x) (mem_product.mpr ⟨(mem_product.mp hs).1,hx⟩))]
    exact hc
  obtain ⟨s,hs,hmin⟩ := exists_min_image _ (X.radius p) hn
  obtain ⟨Z,hz,hz'⟩ := X.scale_to p (mem_filter.mp hs).2.1
  refine ⟨Z,?_,?_⟩
  · simpa only [interior,hz] using (mem_filter.mp hs).2.2
  intro i
  by_contra! hh
  let D := (Z.interior p U).filter fun x => Z.residue p x = i
  have hd : D ⊆ Z.interior p U := filter_subset _ _
  have hd' : D ⊆ U := hd.trans (filter_subset _ _)
  obtain ⟨t,ht,hp,hmax⟩ := X.large_pair p (hd'.trans hu) hr hh
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  have he : good t :=
    ⟨hp,le_trans hh (Nat.cast_le.mpr (card_le_card (show D ⊆ _ from
      fun x hx => mem_filter.mpr ⟨hd' hx,hmax _ (mem_product.mpr ⟨h₁,hx⟩)⟩)))⟩
  apply (hmin t (mem_filter.mpr ⟨product_subset_product hd' hd' ht,he⟩)).not_gt
  apply (hz' t).mp
  exact (red_iff (mem_filter.mp (hd h₂)).2 (mem_filter.mp (hd h₁)).2).mp
    ((mem_filter.mp h₂).2.trans (mem_filter.mp h₁).2.symm)
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}
set_option maxHeartbeats 1600000 in
theorem disjoint_parts (I : Finset α) (G : α → Finset ι) :
    ∃ D : α → Finset ι, (I : Set α).PairwiseDisjoint D ∧
      (∀ i ∈ I, D i ⊆ G i) ∧ (I.biUnion D) = I.biUnion G ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (G j) ∨ Disjoint (D j) (G i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨G,by simp,fun _ _ => Subset.rfl,rfl,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨D,ho,hs,he,hp⟩ := ih
    let D' := Function.update D i (G i \ I.biUnion G)
    have h₁ : D' i = G i \ I.biUnion G := Function.update_self ..
    have h₂ {j} (hj : j ∈ I) : D' j = D j :=
      Function.update_of_ne (show j ≠ i from by rintro rfl; exact hi hj) ..
    have h₃ (j) (hj : j ∈ I) : Disjoint (D' i) (G j) := by
      rw [h₁]
      exact disjoint_left.mpr fun _ hx hy =>
        (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,hj,hy⟩)
    refine ⟨D',?_,?_,?_,?_⟩
    · rw [coe_insert]
      have hd : (I : Set α).PairwiseDisjoint D' := by
        intro j hj k hk h
        change Disjoint (D' j) (D' k)
        rw [h₂ hj,h₂ hk]
        exact ho hj hk h
      apply hd.insert
      intro j hj _
      rw [h₂ hj]
      exact (h₃ _ hj).mono_right (hs _ hj)
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [h₁]; exact sdiff_subset
      · rw [h₂ hj]; exact hs _ hj
    · have hh : I.biUnion D' = I.biUnion D := biUnion_congr rfl (fun j hj => h₂ hj)
      rw [biUnion_insert,biUnion_insert,hh,he,h₁,sdiff_union_self_eq_union]
    · intro j hj k hk hne
      rcases mem_insert.mp hj with rfl | hj'
      · exact Or.inl (h₃ _ ((mem_insert.mp hk).resolve_left hne.symm))
      rcases mem_insert.mp hk with rfl | hk
      · exact Or.inr (h₃ _ hj')
      rw [h₂ hj',h₂ hk]
      exact hp _ hj' _ hk hne
set_option maxHeartbeats 1600000 in
theorem quarter_cut (G : α → Finset ι) (I : Finset α)
    (hc : ∀ i ∈ I, 4*(G i).card ≤ (I.biUnion G).card) :
    ∃ J ⊆ I, (I.biUnion G).card ≤ 4*(J.biUnion G).card ∧
      2*(J.biUnion G).card ≤ (I.biUnion G).card := by
  let p := fun J : Finset α => (I.biUnion G).card ≤ 4*(J.biUnion G).card
  have hh : (I.powerset.filter p).Nonempty :=
    ⟨I,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by unfold p; omega⟩⟩
  obtain ⟨J,hj,hmin⟩ := exists_min_image _ Finset.card hh
  obtain ⟨hs,hp⟩ := mem_filter.mp hj
  have he := mem_powerset.mp hs
  refine ⟨J,he,hp,?_⟩
  rcases J.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  have hn : ¬p (J.erase i) := fun h => (card_erase_lt_of_mem hi).not_ge
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans he),h⟩))
  have ht : (J.biUnion G).card ≤ (G i).card + ((J.erase i).biUnion G).card := by
    simpa only [← biUnion_insert,insert_erase hi] using card_union_le (G i) ((J.erase i).biUnion G)
  unfold p at hn
  have := hc _ (he hi)
  omega
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}
set_option maxHeartbeats 1600000 in
theorem distinct_labels {D E : Finset ι} (f : ι → α)
    (h : ∀ i, 4*(E.filter (fun x => f x = i)).card ≤ E.card) :
    ∃ S ⊆ D, ∃ T ⊆ E, D.card ≤ 2*S.card ∧ E.card ≤ 4*T.card ∧
      ∀ x ∈ S, ∀ y ∈ T, f x ≠ f y := by
  let G := fun i => E.filter fun x => f x = i
  have he : (E.image f).biUnion G = E := by
    ext x
    exact ⟨fun h => by obtain ⟨_,_,hx⟩ := mem_biUnion.mp h;exact (mem_filter.mp hx).1,
      fun hx => mem_biUnion.mpr ⟨f x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩⟩
  obtain ⟨J,hj,h₁,h₂⟩ := quarter_cut G (E.image f) (by
    rw [he];exact fun i _ => h i)
  rw [he] at h₁ h₂
  have h₃ : J.biUnion G ⊆ E := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have ht : ∀ x ∈ J.biUnion G, f x ∈ J := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hx).2.symm ▸ hi
  have hu : ∀ y ∈ E \ J.biUnion G, f y ∉ J := by
    intro y hy hi
    obtain ⟨hy,hh⟩ := mem_sdiff.mp hy
    exact hh (mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨hy,rfl⟩⟩)
  let S := D.filter fun x => f x ∈ J
  have hs : S ⊆ D := filter_subset _ _
  have hd := card_sdiff_add_card_eq_card hs
  have hv := card_sdiff_add_card_eq_card h₃
  by_cases hl : D.card ≤ 2*S.card
  · exact ⟨S,hs,_,sdiff_subset,hl,by omega,fun _ hx _ hy he =>
      hu _ hy (he ▸ (mem_filter.mp hx).2)⟩
  exact ⟨D \ S,sdiff_subset,_,h₃,by omega,h₁,fun _ hx _ hy he =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he.symm ▸ ht _ hy⟩)⟩
theorem large_one {D : Finset ι} (p : ι → Prop) [DecidablePred p] :
    ∃ S ⊆ D, D.card ≤ 2*S.card ∧ ((∀ x ∈ S, p x) ∨ ∀ x ∈ S, ¬ p x) := by
  have h := card_filter_add_card_filter_not (s := D) p
  by_cases hc : D.card ≤ 2*(D.filter p).card
  · exact ⟨_,filter_subset _ _,hc,Or.inl fun _ hx => (mem_filter.mp hx).2⟩
  exact ⟨D.filter (fun x => ¬p x),filter_subset _ _,by omega,
    Or.inr fun _ hx => (mem_filter.mp hx).2⟩
end Erdos89.Local
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
abbrev Pair (P : Finset ℂ) (F : StableField) := (b : Bool) → Axis P F b
namespace Pair
variable (X : Pair P F)
def product (p : Place F.K) (s : Segment) :=
  val p ((X false).delta s) * val p ((X true).delta s)
theorem both (p : Place F.K) (b : Bool) (s : Segment) :
    product X p s = val p ((X b).delta s) * val p ((X (!b)).delta s) := by
  cases b
  · rfl
  · exact mul_comm _ _
theorem product_eq (p : Place F.K) (hz : z ∈ all P) :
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
def bad (p : Place F.K) (S : Finset ℂ) := S \ common X p S
variable {X}
theorem common_iff : x ∈ common X p U ↔ x ∈ U ∧ ∀ b, val p ((X b).atPt x) ≤ 1 :=
  mem_filter
theorem bad_iff : x ∈ bad X p U ↔ x ∈ U ∧ ∃ b, 1 < val p ((X b).atPt x) := by
  simp only [bad,mem_sdiff,common_iff,not_and,not_forall,not_le]
  exact ⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩
theorem within (h : U ⊆ common X p P) (b : Bool) : (X b).inside p U :=
  fun _ hx => (common_iff.mp (h hx)).2 b
theorem bound (h : U ⊆ common X p P) (b : Bool) {s : Segment}
    (hs : s ∈ U ×ˢ U) : val p ((X b).delta s) ≤ 1 :=
  (Valuation.map_sub _ _ _).trans (max_le
    (within h b _ (mem_product.mp hs).2) (within h b _ (mem_product.mp hs).1))
theorem product_le {s : Segment} (hs : s ∈ common X p P ×ˢ common X p P) :
    product X p s ≤ 1 :=
  mul_le_one₀ (bound Subset.rfl _ hs) zero_le (bound Subset.rfl _ hs)
theorem is_unit (b : Bool) (hz : z ∈ all P) (hu : z.2 ∈ common X p P ×ˢ common X p P)
    (hs : product X p z.1 = 1) : val p ((X b).delta z.2) = 1 := by
  have h := bound Subset.rfl b hu
  have ht := bound Subset.rfl (!b) hu
  rw [product_eq X p hz,both X p b] at hs
  exact le_antisymm h (hs.ge.trans (mul_le_of_le_one_right zero_le ht))
structure Balanced (X : Pair P F) (p : Place F.K) : Prop where
  near : 16 * (bad X p P).card ≤ P.card
  small : ∀ b i, 16 * (((X b).interior p P).filter (fun x => (X b).residue p x = i)).card ≤ P.card
theorem Balanced.shrink (h : Balanced X p) (hu : U ⊆ common X p P) (b : Bool) (i) :
    16 * (U.filter (fun x => (X b).residue p x = i)).card ≤ P.card := by
  apply le_trans _ (h.small b i)
  gcongr
  exact fun _ hx => mem_filter.mpr ⟨(common_iff.mp (hu hx)).1,within hu b _ hx⟩
end Pair
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
namespace Pair
set_option maxHeartbeats 1600000 in
theorem balance (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (hn : 16 < (P.card:ℝ))
    (h : Realization P F) (hp : M^50 ≤ (prime p:ℝ)) :
    ∃ X : Pair P F, Balanced X p := by
  have hr : 1 < (P.card:ℝ)/16 := by linarith
  have hc : (P.card:ℝ)/16 ≤ P.card := by linarith
  choose X hm hs using fun b =>
    (Axis.original h b).ball p (Subset.refl P) hr hc
  refine ⟨X,?_,?_⟩
  · let D := fun b => P \ (X b).interior p P
    have ht (b : Bool) : 32 * (D b).card ≤ P.card := by
      have hy := isolated_area (V := (X b).interior p P) a r (X b) hp sdiff_subset (filter_subset _ P)
        (U := D b) (fun _ hx => Axis.outside hx) ((X b).inside_interior p P)
      have hv : (32:ℝ) * (D b).card ≤ P.card := by
        have hu := a.rp
        apply le_of_mul_le_mul_right _ a.np
        have h' := mul_le_mul_of_nonneg_left (hm b)
          (show 0 ≤ R*(D b).card by positivity)
        have h'' := mul_le_mul_of_nonneg_right hR
          (show 0 ≤ (D b).card*(P.card:ℝ) by positivity)
        linarith only [hy,h',h'',sq_nonneg (P.card:ℝ)]
      exact_mod_cast hv
    have he : bad X p P ⊆ D false ∪ D true := by
      intro x hx
      obtain ⟨h₁,b,h₂⟩ := bad_iff.mp hx
      have h₃ : x ∈ D b := mem_sdiff.mpr ⟨h₁,fun h => h₂.not_ge (mem_filter.mp h).2⟩
      cases b
      · exact mem_union_left _ h₃
      · exact mem_union_right _ h₃
    have := (card_le_card he).trans (card_union_le ..)
    have := ht true
    have := ht false
    omega
  · intro b i
    have hh := hs b i
    unfold Erdos89.freq at hh
    have : (16:ℝ)*(((X b).interior p P).filter (fun x => (X b).residue p x = i)).card ≤
        P.card := by linarith only [hh]
    exact_mod_cast this
variable {X : Pair P F}
theorem Balanced.partner (h : Balanced X p) (hv : V ⊆ common X p P)
    (hl : P.card ≤ 4*V.card) (b : Bool) (U : Finset ℂ) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 2*S.card ∧ V.card ≤ 4*T.card ∧
      ∀ x ∈ S, ∀ y ∈ T, 1 ≤ val p ((X b).atPt y - (X b).atPt x) := by
  have ht (i) : 4*(V.filter fun x => (X b).residue p x = i).card ≤ V.card := by
    have := h.shrink hv b i
    omega
  obtain ⟨S,hs,T,ht,ha,hc,he⟩ := distinct_labels (D := U) _ ht
  refine ⟨S,hs,T,ht,ha,hc,?_⟩
  intro x hx y hy
  have hh := within hv b y (ht hy)
  rcases le_or_gt (val p ((X b).atPt x)) 1 with hi|hi
  · exact le_of_not_gt fun h => he _ hx _ hy (((red_iff hh hi).mpr h).symm)
  · rw [(val p).map_sub_eq_of_lt_right (hh.trans_lt hi)]
    exact hi.le
set_option maxHeartbeats 1600000 in
theorem Balanced.out_partner (h : Balanced X p) (hu : U ⊆ bad X p P)
    (hv : V ⊆ common X p P) (hl : P.card ≤ 2*V.card) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 4*S.card ∧ P.card ≤ 8*T.card ∧
      (∀ s ∈ S ×ˢ T, 1 < product X p s) ∧
      ∃ b, (∀ x ∈ S, 1 < val p ((X b).atPt x)) ∧ (X b).inside p T := by
  have hh : ∃ b, ∃ D ⊆ U, U.card ≤ 2*D.card ∧ ∀ x ∈ D, 1 < val p ((X b).atPt x) := by
    obtain ⟨D,hd,hl,hf⟩ := large_one (D := U) fun x => 1 < val p ((X false).atPt x)
    rcases hf with hf|hf
    · exact ⟨false,D,hd,hl,hf⟩
    refine ⟨true,D,hd,hl,?_⟩
    intro x hx
    obtain ⟨b,hb⟩ := (bad_iff.mp (hu (hd hx))).2
    cases b
    · exact (hf x hx hb).elim
    · exact hb
  obtain ⟨b,D,hd,hd',hd''⟩ := hh
  obtain ⟨S,hs,T,ht,ha,hc,he⟩ := h.partner hv (by omega) (!b) D
  refine ⟨S,hs.trans hd,T,ht,by omega,by omega,?_,b,fun _ hx => hd'' _ (hs hx),
    within (ht.trans hv) b⟩
  intro s hst
  obtain ⟨hx,hy⟩ := mem_product.mp hst
  rw [both X p b,(X b).outer (hd'' _ (hs hx)) (within hv b _ (ht hy))]
  exact one_lt_mul_of_lt_of_le (hd'' _ (hs hx)) (he _ hx _ hy)
end Pair
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}
set_option maxHeartbeats 1600000 in
theorem area_charge (a : Stage P C H R Y J N K Q Z)
    {D U V : α → Finset ℂ} (hc : ∀ i ∈ I, (D i).card ≤ 4*(U i).card)
    (hd : ∀ i ∈ I, P.card ≤ 8*(V i).card)
    (he : R * ∑ i ∈ I, (((U i).card:ℝ)*(V i).card) < 3*(P.card:ℝ)^2) :
    R * ((I.biUnion D).card:ℝ) < 96 * P.card := by
  have hr := a.rp
  have hn := a.np
  apply lt_of_mul_lt_mul_right _ hn.le
  rw [mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr card_biUnion_le) hn.le) hr.le)
  rw [Nat.cast_sum,sum_mul]
  have hh : ∑ i ∈ I, ((D i).card:ℝ)*P.card ≤
      32 * ∑ i ∈ I, (((U i).card:ℝ)*(V i).card) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h₁ : ((D i).card:ℝ) ≤ 4*(U i).card := by exact_mod_cast hc _ hi
    have h₂ : (P.card:ℝ) ≤ 8*(V i).card := by exact_mod_cast hd _ hi
    exact (mul_le_mul h₁ h₂ hn.le (by positivity)).trans_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_left hh hr.le,he]
namespace Pair
theorem inside_avoid {S : Finset ℂ} {X : Pair P F} (hs : S ⊆ P)
    (h : Disjoint S (bad X p P)) : S ⊆ common X p P := by
  intro x hx
  exact of_not_not fun he => disjoint_left.mp h hx (mem_sdiff.mpr ⟨hs hx,he⟩)
def removed (P : Finset ℂ) (I : Finset α) (ps : α → Place F.K) (axes : α → Pair P F) :=
  I.biUnion fun i => bad (axes i) (ps i) P
set_option maxHeartbeats 1600000 in
theorem integral_loss (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i))
    (hc : P.card ≤ 2*(P \ removed P I ps axes).card) :
    R * ((removed P I ps axes).card:ℝ) < 96 * P.card := by
  let G := fun i => bad (axes i) (ps i) P
  let V := P \ removed P I ps axes
  have ht (i) (hi : i ∈ I) : V ⊆ common (axes i) (ps i) P :=
    inside_avoid sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,hy⟩)))
  obtain ⟨D,ho,hs,he,hd⟩ := disjoint_parts I G
  choose! U h₁ T h₂ h₃ h₄ ha hb using fun i hi =>
    (hh i hi).out_partner (hs i hi) (ht i hi) hc
  have hu (i) (hi : i ∈ I) : U i ⊆ P := ((h₁ i hi).trans (hs i hi)).trans sdiff_subset
  have hv (i) (hi : i ∈ I) : T i ⊆ P := (h₂ i hi).trans sdiff_subset
  have hl (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hx : Disjoint (D j) (G i))
      {s : Segment} (hs : s ∈ U j ×ˢ T j) : product (axes i) (ps i) s ≤ 1 :=
    product_le (product_subset_product
      (inside_avoid (hu j hj) (hx.mono_left (h₁ j hj))) ((h₂ j hj).trans (ht i hi)) hs)
  have hf : Exterior P F I U T M := by
    refine ⟨⟨hu,hv,ho.mono_on (fun i hi => h₁ i hi),?_⟩,?_⟩
    · intro i hi j hj z hz hx hy
      by_contra hne
      rcases hd i hi j hj hne with ht|ht
      · have he' := hl j hj i hi ht hx
        rw [product_eq _ _ hz] at he'
        exact (ha _ hj _ hy).not_ge he'
      · have he' := hl i hi j hj ht hy
        rw [← product_eq _ _ hz] at he'
        exact (ha _ hi _ hx).not_ge he'
    · intro i hi
      obtain ⟨b,hb⟩ := hb _ hi
      exact ⟨ps i,b,axes i b,hp i hi,hb⟩
  have hy := area_charge a h₃ h₄ (hf.area a r hi)
  rw [he] at hy
  exact hy
end Pair
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}
namespace Pair
set_option maxHeartbeats 1600000 in
theorem integral_all (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i)) :
    R * ((removed P I ps axes).card:ℝ) < 96 * P.card := by
  induction I using Finset.induction_on with
  | empty => simpa [removed] using a.np
  | @insert i I h ih =>
    have hc := ih ((Nat.cast_le.mpr (card_le_card (subset_insert i I))).trans hi)
      (fun _ hj => hp _ (mem_insert_of_mem hj)) (fun _ hj => hh _ (mem_insert_of_mem hj))
    have hl : 16*(removed P I ps axes).card ≤ P.card := by
      have : (16:ℝ)*(removed P I ps axes).card ≤ P.card := by
        linarith only [hc,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg
          (removed P I ps axes).card)]
      exact_mod_cast this
    apply integral_loss a r hi hp hh
    have ht := (hh i (mem_insert_self ..)).near
    have he : (removed P (insert i I) ps axes).card ≤
        (bad (axes i) (ps i) P).card + (removed P I ps axes).card := by
      unfold removed;rw [biUnion_insert];exact card_union_le ..
    have := card_le_card_sdiff_add_card (s := P) (t := removed P (insert i I) ps axes)
    omega
set_option maxHeartbeats 1600000 in
theorem integral (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i)) :
    ∃ S ⊆ P, R*((P \ S).card:ℝ) < 96 * P.card ∧ P.card ≤ 2*S.card ∧
      ∀ i ∈ I, S ⊆ common (axes i) (ps i) P := by
  have hc := integral_all a r hR hi hp hh
  refine ⟨P \ removed P I ps axes,sdiff_subset,?_,?_,?_⟩
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (show P \ (P \ removed P I ps axes) ⊆ removed P I ps axes by
        intro x hx
        exact of_not_not (fun h => (mem_sdiff.mp hx).2
          (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))))) a.rp.le) hc
  · have hn : 2*(removed P I ps axes).card ≤ P.card := by
      have : (2:ℝ)*(removed P I ps axes).card ≤ P.card := by
        linarith only [hc,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg
          (removed P I ps axes).card)]
      exact_mod_cast this
    have := card_le_card_sdiff_add_card (s := P) (t := removed P I ps axes)
    omega
  · intro i hm
    exact inside_avoid sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hm,hy⟩)))
end Pair
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]
variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}
-- NormalizePlaces
set_option maxHeartbeats 1600000 in
theorem pack_forbidden (hP : 0 < P.card) (hu : U ⊆ P) (hJ : 0 ≤ J)
    (q : Finset ℂ → Prop) (hc : ∀ D ⊆ U, q D → (P.card:ℝ) ≤ J*D.card) :
    ∃ L : Finset (Finset ℂ), (L.card:ℝ) ≤ J ∧
      (L:Set (Finset ℂ)).PairwiseDisjoint id ∧ (∀ D ∈ L, D ⊆ U ∧ q D) ∧
      ∀ D ⊆ U \ L.biUnion id, ¬ q D := by
  let p := fun L : Finset (Finset ℂ) =>
    (L:Set (Finset ℂ)).PairwiseDisjoint id ∧ ∀ D ∈ L, q D
  have hn : (U.powerset.powerset.filter p).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [p]⟩⟩
  obtain ⟨L,hL,hmax⟩ := exists_max_image _ Finset.card hn
  obtain ⟨hs,ho,hq⟩ := mem_filter.mp hL
  have hd : ∀ D ∈ L, D ⊆ U := fun _ h => mem_powerset.mp (mem_powerset.mp hs h)
  have hp : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP
  refine ⟨L,?_,ho,fun _ hx => ⟨hd _ hx,hq _ hx⟩,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun i (hi : i ∈ L) => hc i (hd _ hi) (hq _ hi)))
    rw [← mul_sum,← Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ hJ
    apply Nat.cast_le.mpr
    rw [show (∑ i ∈ L, i.card) = (L.biUnion id).card from (card_biUnion ho).symm]
    exact card_le_card ((biUnion_subset.mpr hd).trans hu)
  · intro D he h
    have he' : D ⊆ U := he.trans sdiff_subset
    have h₁ : ∀ E ∈ L, Disjoint D E := fun _ hx => disjoint_left.mpr fun x hm hy =>
      (mem_sdiff.mp (he hm)).2 (mem_biUnion.mpr ⟨_,hx,hy⟩)
    have h₂ : D ∉ L := by
      intro hh
      have hm := hc _ he' h
      rw [disjoint_self.mp (h₁ _ hh),bot_eq_empty,card_empty,Nat.cast_zero,mul_zero] at hm
      exact hp.not_ge hm
    have h₃ : insert D L ∈ U.powerset.powerset.filter p := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr he')
        (mem_powerset.mp hs)),?_,?_⟩
      · rw [coe_insert]
        exact ho.insert (fun _ hx _ => h₁ _ hx)
      · intro E hE
        rcases mem_insert.mp hE with rfl|he
        · exact h
        · exact hq _ he
    have hm := hmax _ h₃
    rw [card_insert_of_notMem h₂] at hm
    omega
end Erdos89.Local
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}
namespace Pair
variable {X : Pair P F}
set_option maxHeartbeats 1600000 in
theorem Balanced.fixed_partner (h : Balanced X p) (hu : U ⊆ common X p P)
    (hl : 3*P.card ≤ 4*U.card) (hv : V ⊆ U) (b : Bool) (i : Res p)
    (hc : ∀ x ∈ V, (X b).residue p x = i) :
    ∃ S ⊆ V, ∃ T ⊆ U, V.card ≤ 2*S.card ∧ P.card ≤ 8*T.card ∧
      (X b).Normal p S T ∧ ∀ s ∈ S ×ˢ T, product X p s = 1 := by
  let D := U.filter fun y => ¬ (X b).residue p y = i
  have hd : D ⊆ U := filter_subset _ _
  have hh : P.card ≤ 2*D.card := by
    have := h.shrink hu b i
    have := card_filter_add_card_filter_not (s := U) (fun x => (X b).residue p x = i)
    unfold D
    omega
  obtain ⟨S,hs,T,ht,he,hm,hn⟩ := h.partner (hd.trans hu) (by omega) (!b) V
  have hl' := union_subset (hs.trans hv) (ht.trans hd)
  have hs' : S ×ˢ T ⊆ U ×ˢ U := product_subset_product (hs.trans hv) (ht.trans hd)
  have hu' := within hu b
  have ha : (X b).units p (S ×ˢ T) := by
    intro s hst
    obtain ⟨hx,hy⟩ := mem_product.mp hst
    exact hu'.unit (hv (hs hx)) (hd (ht hy)) (fun h =>
      (mem_filter.mp (ht hy)).2 (h.symm.trans (hc _ (hs hx))))
  refine ⟨S,hs,T,ht.trans hd,he,by omega,⟨within (hl'.trans hu) b,ha⟩,?_⟩
  intro s hst
  rw [both X p b,ha s hst,one_mul]
  exact le_antisymm (bound hu _ (hs' hst))
    (hn _ (mem_product.mp hst).1 _ (mem_product.mp hst).2)
set_option maxHeartbeats 1600000 in
theorem clean (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i))
    (hu : U ⊆ P) (hl : 3*P.card ≤ 4*U.card)
    (hs : ∀ i ∈ I, U ⊆ common (axes i) (ps i) P) :
    ∃ S ⊆ U, R*((U \ S).card:ℝ) < 96*P.card ∧
      ∀ i ∈ I, ∀ b t, Erdos89.freq S ((axes i b).residue (ps i)) t * J < P.card := by
  let q := fun D : Finset ℂ => (P.card:ℝ) ≤ J*D.card ∧
    ∃ i ∈ I, ∃ b t, ∀ x ∈ D, (axes i b).residue (ps i) x = t
  obtain ⟨L,hL,ho,hd,he⟩ := pack_forbidden a.nonempty hu a.jp.le q (fun _ _ h => h.1)
  have hc : ∀ D ∈ L, ∃ S ⊆ D, ∃ T ⊆ U, D.card ≤ 2*S.card ∧ P.card ≤ 8*T.card ∧
      ∃ (p : Place F.K) (b : Bool) (A : Axis P F b), M^50 ≤ (prime p:ℝ) ∧ A.Normal p S T ∧
      (∀ x ∈ S, ∀ y ∈ S, A.residue p x = A.residue p y) ∧
      ∀ z ∈ all P, z.1 ∈ S ×ˢ T → z.2 ∈ U ×ˢ U → val p (A.delta z.2) = 1 := by
    intro D h
    obtain ⟨hD,_,i,hi,b,t,ht⟩ := hd D h
    obtain ⟨S,hs',T,ht',hx,hy,hn,hp'⟩ :=
      (hh i hi).fixed_partner (hs i hi) hl hD b t ht
    refine ⟨S,hs',T,ht',hx,hy,ps i,b,axes i b,hp i hi,hn,
      fun _ hu _ hv => (ht _ (hs' hu)).trans (ht _ (hs' hv)).symm,?_⟩
    exact fun _ hz h₁ h₂ => is_unit b hz (product_subset_product (hs i hi) (hs i hi) h₂)
      (hp' _ h₁)
  choose! S h₁ T h₂ h₃ h₄ h₅ using hc
  have hu' : ∀ i ∈ L, S i ⊆ U := fun i hi => (h₁ i hi).trans (hd _ hi).1
  have hb : R * ∑ i ∈ L, (((S i).card:ℝ)*(T i).card) < (P.card:ℝ)^2 := by
    apply small_family (F := F) a r hL
    · intro i hi j hj hne
      exact disjoint_product.mpr (Or.inl ((ho hi hj hne).mono (h₁ i hi) (h₁ j hj)))
    · exact fun i hi => (hu' i hi).trans hu
    · exact fun i hi => (h₂ i hi).trans hu
    · intro i hi
      obtain ⟨p,b,A,hp,hn,ht,hg⟩ := h₅ i hi
      exact ⟨p,b,A,hp,hn,ht,fun j hj => ⟨A,fun z hz hsrc htgt =>
        hg z hz hsrc (product_subset_product (hu' j hj) (h₂ j hj) htgt)⟩⟩
  have hc' := area_charge (D := id) (U := S) a
    (fun D h => (h₃ D h).trans (Nat.mul_le_mul_right _ (by decide))) h₄
    (hb.trans_le (by nlinarith [sq_nonneg (P.card:ℝ)]))
  refine ⟨U \ L.biUnion id,sdiff_subset,?_,?_⟩
  · apply lt_of_le_of_lt _ hc'
    apply mul_le_mul_of_nonneg_left _ a.rp.le
    apply Nat.cast_le.mpr
    exact card_le_card (fun _ hx => of_not_not fun h => (mem_sdiff.mp hx).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  · intro i hi b t
    by_contra! h
    rw [mul_comm] at h
    exact he _ (filter_subset ..) ⟨h,i,hi,b,t,fun _ hx => (mem_filter.mp hx).2⟩
end Pair
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
open Spin
variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}
variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}
variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}
variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}
structure Normalized (P S : Finset ℂ) (I : Finset α) (ps : α → Place F.K)
    (axes : α → Pair P F) (J : ℝ) : Prop where
  sub : S ⊆ P
  bounded : ∀ i ∈ I, S ⊆ Pair.common (axes i) (ps i) P
  diffuse : ∀ i ∈ I, ∀ b t, Erdos89.freq S ((axes i b).residue (ps i)) t * J < P.card
set_option maxHeartbeats 1600000 in
theorem normalize_places (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (h : Realization P F) (hi : (I.card:ℝ) ≤ N)
    (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ)) :
    ∃ (S : Finset ℂ) (axes : α → Pair P F),
      R*((P \ S).card:ℝ) < 192*P.card ∧ Normalized P S I ps axes J := by
  have hn : 16 < (P.card:ℝ) := by linarith [r.ble,r.top,a.cap]
  let _ : Nonempty (Pair P F) := ⟨Axis.original h⟩
  choose! X hx using fun i hi => Pair.balance a r hR hn h (hp i hi)
  obtain ⟨U,hu,h₁,_,h₂⟩ := Pair.integral a r hR hi hp hx
  have hl : 3*P.card ≤ 4*U.card := by
    have ht : 4*(P \ U).card ≤ P.card := by
      have : (4:ℝ)*(P \ U).card ≤ P.card := by
        linarith only [h₁,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (P \ U).card)]
      exact_mod_cast this
    have := card_sdiff_add_card_eq_card hu
    omega
  obtain ⟨S,hs,h₃,h₄⟩ := Pair.clean a r hp hx hu hl h₂
  refine ⟨S,X,?_,hs.trans hu,fun _ hm => hs.trans (h₂ _ hm),h₄⟩
  have he : (P \ S).card = (P \ U).card + (U \ S).card := by
    have := card_sdiff_add_card_eq_card hu
    have := card_sdiff_add_card_eq_card hs
    have := card_sdiff_add_card_eq_card (hs.trans hu)
    omega
  rw [he,Nat.cast_add,mul_add]
  linarith only [h₁,h₃]
end Erdos89.FinitePlace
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
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}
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
theorem big_one (a x : ℝ) : 1 ≤ big a x := one_le_exp_iff.mpr (exp_pos _).le
def bins (c x : ℝ) := ⌈c*x⌉₊
set_option maxHeartbeats 1600000 in
theorem bins_rate (c : ℝ) : Rate (fun x => (bins c x : ℝ)) 0 :=
  Rate.ceil (by exact Rate.mul (Rate.const c) Rate.self |>.mono (by simp))
set_option maxHeartbeats 1600000 in
theorem slack_rate (c : ℝ) : Rate (fun x =>
    Additive.binaryLoss (200*bins c x) + bins c x) 0 := by
  unfold Additive.binaryLoss Additive.samples
  push_cast
  apply Rate.mono
  repeat' first | exact bins_rate c | apply Rate.const | apply Rate.mul | apply Rate.add | apply Rate.pow
  norm_num
set_option maxHeartbeats 1600000 in
theorem bin_choices (hc : 0 < c) (hd : 0 < δ) (n : ℕ) :
    ∀ᶠ x in atTop, 0 < bins c x ∧ 2*n ≤ 200*bins c x ∧
      exp (c*x) ≤ exp (bins c x) ∧ exp (c*x) ^ 50 ≤ 2 ^ (200*bins c x) ∧
      (2:ℝ) ^ (200*bins c x) ≤ big δ x ∧
      exp (Additive.binaryLoss (200*bins c x) + bins c x) ≤ big δ x := by
  have hm : ∀ᶠ x in atTop, ((200:ℝ)*bins c x) * log 2 ≤ exp (δ*x) := by
    apply Rate.le
    · exact ((Rate.const 200 |>.mul (bins_rate c)).mul (Rate.const _))
    · simpa
  filter_upwards [hm,(slack_rate c).le hd,
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop (2*(n:ℝ))),
    eventually_gt_atTop (0:ℝ)] with x h₁ h₂ h₃ hx
  have hk : c*x ≤ bins c x := Nat.le_ceil _
  have h₄ : 2*(n:ℝ) ≤ bins c x := le_trans h₃ hk
  have h₅ : 2*n ≤ bins c x := by exact_mod_cast h₄
  have h₆ : 0 < c*x := mul_pos hc hx
  have he : (2:ℝ) ^ (200*bins c x) = exp ((200*bins c x)*log 2) := by
    rw [← Nat.cast_ofNat (n := 200) (R := ℝ), ← Nat.cast_mul,exp_nat_mul,exp_log (by norm_num)]
  refine ⟨Nat.ceil_pos.mpr h₆, by omega, exp_le_exp.mpr hk,?_,?_,exp_le_exp.mpr h₂⟩
  · rw [he,← exp_nat_mul,exp_le_exp]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (bins c x) : (0:ℝ) ≤ _)]
  · rw [he]
    exact exp_le_exp.mpr h₁
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}
structure Space (K Q Z B M t : ℝ) (n : ℕ) (k m : ℕ) extends Reserves K Z B M k m where
  size : 2 * n ≤ m
  signs : (4:ℝ) ^ n ≤ M
  primes : t ^ n ≤ 2 ^ m
  sample : 8 * ((n:ℝ)*2) ≤ Q
  pack : B * (B ^ 257) ^ (n * 2) ≤ K
set_option maxHeartbeats 1600000 in
theorem space_choice (hd : 0 < δ) (hz : 0 < a) (hb : 5000*a ≤ b) (A : ℝ) (n : ℕ) :
    ∀ᶠ x in atTop, ∃ k m, Space (big (δ/2) x) (exp (0.001*x)) (exp (a*x))
      (big (δ/4) x) (exp (b*x)) (exp (A*x)) n k m := by
  let c := max b (n*A)
  have hc : b ≤ c := le_max_left _ _
  have hc' : n*A ≤ c := le_max_right _ _
  have hb' : 0 < b := by linarith
  have hd' : 0 < δ/4 := by positivity
  have hd'' : δ/4 < δ/2 := by linarith
  filter_upwards [bin_choices (hb'.trans_le hc) hd' n,
    grows hz 1024, grows hb' (4^n),grows (show (0:ℝ) < 0.001 by norm_num) (8*(n*2)),
    (Rate.pow (Rate.power a) 1000).subpower hd',
    big_pow hd'' 512,big_pow hd'' (1+257*(n*2)),eventually_ge_atTop 0]
    with x h h₁ h₂ h₃ h₄ h₅ h₆ hx
  obtain ⟨hk,hl,he,hs,hu,hd⟩ := h
  have hm : exp (b*x) ≤ exp (c*x) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hx)
  refine ⟨bins c x, 200*bins c x,
    ⟨⟨⟨h₁,h₄,h₅⟩,?_,hm.trans he,hk,by omega,(pow_le_pow_left₀ (exp_pos _).le hm _).trans hs,
      hu,hd⟩,hl,h₂,?_,h₃,?_⟩⟩
  · rw [pow_scale,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by norm_num; exact hb) hx
  · apply le_trans _ hs
    rw [pow_scale,pow_scale,exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ hx
    push_cast
    linarith
  · rwa [pow_add,pow_one,pow_mul] at h₆
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}
structure Region (P : Finset ℂ) (C H N δ x : ℝ) extends Regular P C H where
  one : 1 ≤ C
  cap : H ≤ P.card
  space : big δ x ≤ H
  many : big δ x ≤ N
  law : RectLaw P H N (2 * exp (0.001*x) * exp (0.001*x)^2)
    (Local.scale P C / exp (0.7*x))
set_option maxHeartbeats 1600000 in
theorem stage_choice (hd : 0 < δ) (hj : 100 ≤ j) :
    ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      Stage P C H (exp (0.001*x)) (exp (0.7*x)) (exp (j*x)) N
        (big (δ/2) x) (exp (0.001*x)) (exp ((2*j+10)*x)) := by
  have hs : ∀ᶠ x in atTop, exp (j*x)^2 * 1024 * exp (0.7*x) ≤ exp ((2*j+10)*x) := by
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have ht : ∀ᶠ x in atTop, 4 * exp (0.001*x) * exp (j*x) ≤ exp ((2*j+10)*x) := by
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have hr : ∀ᶠ x in atTop, exp (0.7*x)^110 ≤ exp (j*x) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have hl : ∀ᶠ x in atTop, exp (0.001*x) ≤ exp (0.7*x) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hs,ht,hr,hl,
    grows (show (0:ℝ) < 0.7 by norm_num) 1024, grows (show (0:ℝ) < 0.001 by norm_num) 4096,
    big_pow (show δ/2 < δ by linarith) 2,big_bound (half_pos hd) j,
    (Rate.pow (Rate.power 0.7) 100).subpower hd]
    with x hs ht hr hl hy hq hk hj' hu P C H N h
  have h₁ := big_one (δ/2) x
  have h₂ := (le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans hk
  refine ⟨h.toRegular,hy,by linarith,by linarith,hl,hr,?_,hs,ht,hk.trans h.space,
    (h₂.trans h.space).trans h.cap,hu.trans h.space,h.law⟩
  apply le_trans _ (hk.trans h.many)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hj' (by linarith)
set_option maxHeartbeats 1600000 in
theorem region_first (C : ℝ) (hc : 1 ≤ C) (hC : SparseCount C) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
      ∀ N, big 0.1 (W n) ≤ N → Region P C (big 0.15 (W n)) N 0.1 (W n) := by
  have he : ∀ᶠ x in atTop, 4 * (2*exp (0.001*x)*exp (0.001*x)^2)^2 *
      (C * exp (1*x) / exp (0.7*x) + 128*C*exp (0.15*x)) < exp (0.5*x) := by
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have hu : ∀ᶠ x in atTop, 2 * (2*exp (0.001*x)*exp (0.001*x)^2) ≤ big 0.15 x := by
    apply Rate.subpower
    · (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)
    · norm_num
  have hn : ∀ᶠ x in atTop, 2 * big 0.15 x ≤ big 1 x := by
    filter_upwards [big_ge (show (0:ℝ) < 0.15 by norm_num) 2,
      big_pow (show (0.15:ℝ) < 1 by norm_num) 2] with x hx hy
    exact le_trans (by rw [sq]; gcongr) hy
  filter_upwards [tendsto_W.eventually he,tendsto_W.eventually hu,
    tendsto_W.eventually hn,tendsto_W.eventually (big_ge (show (0:ℝ) < 0.15 by norm_num) 2),
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n he hu hn h₂ hx h₁ P hP hp N hN
  subst n
  have hw : exp (W P.card) = L P.card := exp_log (L_pos h₁)
  have hn' : big 0.15 (W P.card) ≤ P.card := by
    have h : big 1 (W P.card) = 2 * (P.card:ℝ) := by
      rw [big,one_mul,hw,L,exp_log (by positivity)]
    rw [h] at hn
    linarith
  have hr : Regular P C (big 0.15 (W P.card)) := ⟨hC,by linarith,h₁,h₂⟩
  refine ⟨hr,hc,hn',big_mono hx (by norm_num),hN,hr.first hp (by positivity) (hu.trans hn') ?_⟩
  rw [one_mul,hw,show (0.5:ℝ)*W P.card = W P.card / 2 by ring,Real.exp_half,hw] at he
  unfold Local.scale big
  rw [log_exp]
  convert mul_lt_mul_of_pos_left he (by positivity : 0 < (P.card:ℝ)^3) using 1
  · rfl
  · ring
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}
theorem all_normal (hd : 0 < δ) (hj : 100 ≤ j) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      ∀ {F}, Realization P F → ∀ (I : Finset (Place F.K)), (I.card : ℝ) ≤ N →
      (∀ i ∈ I, exp (A*x) ≤ (prime i : ℝ)) →
      ∃ U axes, ((P \ U).card:ℝ) ≤ 192 * P.card / exp (0.001*x) ∧
        Normalized P U I id axes (exp (j*x)) := by
  let z := 2*j+10
  let b := 5000*z
  have hz : 0 < z := by unfold z; linarith
  refine ⟨50*b, by unfold b z; linarith, ?_⟩
  filter_upwards [stage_choice hd hj,space_choice hd hz (le_refl b) 1 1,
    grows (show (0:ℝ) < 0.001 by norm_num) 4096] with x hs hr hR P C H N h F r I hi hp
  obtain ⟨k,m,hr⟩ := hr
  obtain ⟨U,axes,hl,hu⟩ := normalize_places (ps := id) (hs h) hr.toReserves hR r hi
    (fun i hi => by rw [pow_scale]; norm_num; exact hp i hi)
  exact ⟨U,axes,(le_div_iff₀ (exp_pos _)).mpr (by rw [mul_comm]; exact hl.le),hu⟩
end Erdos89.Growth
end
end

open Filter Finset Real Erdos89 Erdos89.Local Erdos89.FinitePlace Erdos89.Motion Erdos89.Growth Erdos89.Lattice
open scoped Classical ComplexConjugate
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro hs j hj
  obtain ⟨C,hc,hC⟩ := Motion.sparse_of_pairs hs
  obtain ⟨A,hA,h⟩ := all_normal (show (0:ℝ)<0.1 by norm_num) hj
  refine ⟨A,hA,?_⟩
  filter_upwards [region_first C hc hC,tendsto_W.eventually h] with n hr h
  rintro P rfl hp K nf hk u v hu hv I hi
  let N := max (big 0.1 (W P.card)) (I.card:ℝ)
  let F : StableField := ⟨K,hk⟩
  let a : Realization P F := ⟨u,v,hu,hv⟩
  obtain ⟨U,B,hl,hh⟩ := h (hr P rfl hp N (le_max_left _ _)) a I (le_max_right _ _) hi
  refine ⟨U,hh.sub,hl,fun i b => (B i b).atPt,?_,?_⟩
  · exact fun i b => ⟨_,(B i b).nz,(B i b).sub⟩
  intro i h
  dsimp only
  intro b
  exact ⟨fun x hx => (mem_filter.mp (hh.bounded i h hx)).2 b,hh.diffuse i h b⟩
