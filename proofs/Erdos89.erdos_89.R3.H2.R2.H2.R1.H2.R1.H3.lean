import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1
import Mathlib
/-!
从两组赋值界推出首次差集界。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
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
namespace Erdos89
open Motion
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
-- LabelWeights
def freq (A : Finset α) (f : α → β) (y : β) : ℝ := (A.filter fun x => f x = y).card
theorem freq_sum {A : Finset α} {B : Finset β} {f : α → β}
    (h : ∀ x ∈ A, f x ∈ B) : ∑ y ∈ B, freq A f y = (A.card:ℝ) := by
  unfold freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise h]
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
theorem opposite_mem {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    opposite z ∈ all P := by
  obtain ⟨ha,hb,he⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hb
  exact mem_comparisons.mpr ⟨ha,mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,he.trans (dist_comm _ _)⟩
theorem opposite_injective : Function.Injective opposite :=
  Function.LeftInverse.injective (f := opposite) (g := opposite) (fun _ => rfl)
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
end Erdos89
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
variable {X : ℂ → ι} {Y : ℂ → κ}
theorem marked_iff {f : Segment → α} {i : α} :
    i ∈ marked A f g ↔ ∃ z ∈ A, ofPair z = g ∧ f (left z) = i := by
  simp [marked, and_assoc]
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
structure Sides (P U V : Finset ℂ) (A : Finset Comparison) : Prop where
  src : U ⊆ P
  tgt : V ⊆ P
  inside : ∀ z ∈ A, z.1.1 ∈ U ∧ z.2.1 ∈ V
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
-- LabelAction
theorem Good.sides (h : Good P H A) : Sides P P P A :=
  ⟨Subset.rfl,Subset.rfl,fun _ hz => mem_product.mp (mem_matchesOf.mp (left_mem (h.all hz))).1⟩
variable {X : ℂ → ι} {Y : ℂ → κ}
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
variable {X : ℂ → ι} {Y : ℂ → κ}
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
def Many (P : Finset ℂ) (H d : ℝ) (D E : Finset Segment) :=
  ∃ A : Finset Comparison, Both P H A ∧ (∀ z ∈ A, z.1 ∈ D) ∧
    (∀ z ∈ A, z.2 ∈ E) ∧ d < A.card
def RectLaw (P : Finset ℂ) (H K W d : ℝ) : Prop :=
  ∀ D ⊆ P ×ˢ P, Tiled D K → (P.card:ℝ)^2 ≤ W * D.card → Many P H d D D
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
def loads (P : Finset ℂ) (X : ℂ → ι) (x : ℂ) := freq P X (X x)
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
def weighty (P : Finset ℂ) (X : ℂ → ι) (N : ℝ) (x : ℂ) :=
  (P.card:ℝ) ≤ loads P X x * N
def occupied (P : Finset ℂ) (X : ℂ → ι) (N : ℝ) :=
  (P.image X).filter fun i => (P.card:ℝ) ≤ freq P X i * N
theorem occupied_card (hn : 0 < P.card) (X : ℂ → ι) (hN : 0 ≤ N) :
    ((occupied P X N).card:ℝ) ≤ N :=
  supported_card (Nat.cast_pos.mpr hn) le_rfl hN (fun _ hi => (mem_filter.mp hi).2)
end Erdos89.Local
end
end
section
noncomputable section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
variable {K : Type} [Field K] [NumberField K]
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
theorem sub_box {x y : 𝓞 K} {R S : ℝ} (hx : x ∈ box K R) (hy : y ∈ box K S) :
    x-y ∈ box K (R+S) := by
  refine mem_box.mpr fun σ => ?_
  rw [map_sub]
  exact (norm_sub_le ..).trans (add_le_add (mem_box.mp hx σ) (mem_box.mp hy σ))
theorem reduction_injective {A : Finset (𝓞 K)} {R : ℝ} (h : A ⊆ box K R)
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
theorem card_box_nat {R : ℝ} (K : Type) [Field K] [NumberField K]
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
theorem card_box (K : Type) [Field K] [NumberField K] {R : ℝ} (hr : 0 ≤ R) :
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
variable (Y : Axis P F b)
abbrev coeff := X.slope (o := false) Y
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
-- EveryPlace
abbrev Pair (P : Finset ℂ) (F : StableField) := (b : Bool) → Axis P F b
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
variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}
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
variable {d t N r R W X : ℝ} {m n p k : ℕ} {S : Finset ℕ}
variable {ι α : Type*} [DecidableEq ι] {I J : Finset ι} {A : Finset α}
    {f : ι → ℕ} {w : ι → ℝ} {q : α → ι → Prop}
-- Agreements
def Multiplicity (I : Finset ι) (f : ι → ℕ) (d : ℝ) :=
  ∀ p, ((I.filter fun i => f i = p).card:ℝ) ≤ d
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}
open FinitePlace Erdos89.Lattice
variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}
variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}
variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}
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
variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}
open FinitePlace Erdos89.Lattice
variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}
variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}
variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}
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
variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}
open FinitePlace Erdos89.Lattice
variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}
variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}
variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}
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
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}
open FinitePlace Erdos89.Lattice
variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}
variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}
variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}
variable {live : Finset ℝ}
variable {j : Piece}
def shortLists {α : Type*} [DecidableEq α] (S : Finset α) (R : ℝ) :=
  (range (⌊R⌋₊+1)).biUnion fun i => powersetCard i S
lemma mem_shortLists {α : Type*} [DecidableEq α] {K S : Finset α}
    (hs : K ⊆ S) (hr : (K.card:ℝ) ≤ R) : K ∈ shortLists S R :=
  mem_biUnion.mpr ⟨K.card,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr)),
    mem_powersetCard.mpr ⟨hs,rfl⟩⟩
lemma card_shortLists {α : Type*} [DecidableEq α] {S : Finset α}
    (h1 : 1 ≤ N) (hs : (S.card:ℝ) ≤ N) (R : ℝ) :
    ((shortLists S R).card:ℝ) ≤ (⌊R⌋₊+1:ℕ)*N^⌊R⌋₊ := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul]
  nth_rw 2 [← card_range (⌊R⌋₊+1)]
  rw [← sum_const]
  apply sum_le_sum
  intro i hi
  rw [card_powersetCard]
  refine (Nat.cast_le.mpr (Nat.choose_le_pow _ _)).trans ?_
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs _).trans
    (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ (mem_range.mp hi)))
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
variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}
open FinitePlace Erdos89.Lattice
variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}
variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}
variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}
variable {live : Finset ℝ}
variable {j : Piece}
variable {C₀ F₀ : ℝ} {cap : ℕ} {A₀ : Finset Comparison}
variable {S T₀ : Finset Segment} {ρ : Type*} [DecidableEq ρ] {f : Segment → ρ}
-- LargeOrders
def PerLength (D : Finset Segment) (f : Segment → ρ) (X : ℝ) :=
  ∀ S ⊆ D, ∀ x : ℝ, (∀ s ∈ S, lengthOf s = x) → ((S.image f).card:ℝ) ≤ X
lemma PerLength.sub (h : PerLength D f X) (hs : S ⊆ D) : PerLength S f X :=
  fun _ ht => h _ (ht.trans hs)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}
open FinitePlace Erdos89.Lattice
variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}
variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}
variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}
variable {live : Finset ℝ}
variable {j : Piece}
variable {C₀ F₀ : ℝ} {cap : ℕ} {A₀ : Finset Comparison}
variable {S T₀ : Finset Segment} {ρ : Type*} [DecidableEq ρ] {f : Segment → ρ}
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
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}
-- FreePartners
lemma loss_trans {α : Type} [DecidableEq α] {X Y Z : Finset α}
    (hx : ((X \ Y).card:ℝ) ≤ u) (hy : ((Y \ Z).card:ℝ) ≤ v) :
    ((X \ Z).card:ℝ) ≤ u+v := by
  have h : X \ Z ⊆ (X \ Y) ∪ (Y \ Z) := by
    intro x hx
    simp only [Finset.mem_union,Finset.mem_sdiff] at *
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
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}
variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}
-- ListPatterns
def RareAt (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι)
    (Λ : ι → WithZero (Multiplicative ℤ)) (d : ℝ) (s : Segment) :=
  ∃ J ⊆ I, (J.card:ℝ) ≤ d ∧ ∀ i ∈ I, i ∉ J → val (ps i) (X.delta s) = Λ i
def MostlyFixed (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι)
    (E : Finset Segment) (u d : ℝ) :=
  ∃ D ⊆ E, ((E \ D).card:ℝ) ≤ u ∧ ∃ Λ, ∀ s ∈ D, RareAt X ps I Λ d s
end Erdos89.Small
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}
variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}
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
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}
variable {r d t : ℝ} {Λ : ι → WithZero (Multiplicative ℤ)}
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
def patternLimit (u d B : ℝ) := ((⌊d⌋₊+1:ℕ):ℝ)*u^⌊d⌋₊*B^⌊d⌋₊
set_option maxHeartbeats 1600000 in
lemma sparse_count (hb : 1 ≤ B) (hu : 1 ≤ u) (hi : (I.card:ℝ) ≤ u)
    (hs : ∀ s ∈ D, RareAt X ps I Λ d s)
    (h : ∀ i ∈ I, ((D.image fun s => val (ps i) (X.delta s)).card:ℝ) ≤ B) :
    ((D.image (Classes.valuations X ps I)).card:ℝ) ≤ patternLimit u d B := by
  let f (s : Segment) (i : ι) := val (ps i) (X.delta s)
  let S (s : Segment) := I.filter (fun i => f s i ≠ Λ i)
  have he (s) (h : s ∈ D) : S s ⊆ I ∧ ((S s).card:ℝ) ≤ d := by
    obtain ⟨J,_,hc,hJ⟩ := hs _ h
    have hh : S s ⊆ J := by
      intro i hi
      obtain ⟨hi',hi''⟩ := mem_filter.mp hi
      exact Classical.byContradiction (fun hn => hi'' (hJ i hi' hn))
    exact ⟨filter_subset ..,(Nat.cast_le.mpr (card_le_card hh)).trans hc⟩
  have hh : D.image S ⊆ Classes.shortLists I d := by
    intro J hj
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hj
    exact Classes.mem_shortLists (he s hs').1 (he s hs').2
  have hm := (Nat.cast_le.mpr (card_le_card hh)).trans (Classes.card_shortLists hu hi d)
  have hb₀ := zero_lt_one.trans_le hb
  apply Spatial.image_by _ hm (by positivity : 0 ≤ B^⌊d⌋₊)
  intro W hw he'
  obtain rfl|⟨z,hz⟩ := eq_empty_or_nonempty W
  · rw [image_empty,card_empty,Nat.cast_zero]; positivity
  have h' (i) (hi : i ∈ S z) : ((W.image fun s => f s i).card:ℝ) ≤ B :=
    (Nat.cast_le.mpr (card_le_card (image_subset_image hw))).trans (h _ ((he _ (hw hz)).1 hi))
  have hn := Nat.le_floor (he _ (hw hz)).2
  apply le_trans _ ((tuple_bound (f:=f) hb₀.le h').trans (pow_le_pow_right₀ hb hn))
  apply Nat.cast_le.mpr
  apply Classes.image_refine (f:=fun s => fun i : S z => f s i)
  intro s hs t ht heq
  funext i
  by_cases hi : i.val ∈ S z
  · exact congrFun heq ⟨_,hi⟩
  have hf (s) (hs : s ∈ W) : f s i = Λ i := Classical.byContradiction fun h =>
    hi ((he' s hs z hz) ▸ (show i.val ∈ S s from mem_filter.mpr ⟨i.property,h⟩))
  exact (hf s hs).trans (hf t ht).symm
theorem MostlyFixed.patterns (h : MostlyFixed X ps I E v d) (hb : 1 ≤ B) (hu : 1 ≤ u)
    (hi : (I.card:ℝ) ≤ u)
    (hc : ∀ i ∈ I, ((D.image fun s => val (ps i) (X.delta s)).card:ℝ) ≤ B) :
    ∃ W ⊆ E, ((E \ W).card:ℝ) ≤ v ∧
      (((D ∩ W).image (Classes.valuations X ps I)).card:ℝ) ≤ patternLimit u d B := by
  obtain ⟨W,hw,hl,Λ,hs⟩ := h
  exact ⟨W,hw,hl,sparse_count hb hu hi (fun s h => hs s (mem_inter.mp h).2)
    (fun i hi => (Nat.cast_le.mpr (card_le_card (image_subset_image inter_subset_left))).trans
      (hc i hi))⟩
end Erdos89.Small
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
-- LevelLists
set_option maxHeartbeats 1600000 in
lemma greedy {α β : Type*} (f : α → ℤ) (B : α → Finset β) (I : Finset α) :
    ∃ O ⊆ I, (O : Set α).PairwiseDisjoint B ∧
      ∀ i ∈ I, ∃ j ∈ O, f j ≤ f i ∧ ¬ Disjoint (B i) (B j) ∨ i ∈ O ∧ j = i := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    obtain rfl|hne := eq_empty_or_nonempty I
    · exact ⟨∅,Subset.refl _,by simp,by simp⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image I f hne
    let J := I.filter fun j => j ≠ i ∧ Disjoint (B j) (B i)
    have hs : J ⊂ I := ⟨filter_subset ..,fun h => (mem_filter.mp (h hi)).2.1 rfl⟩
    obtain ⟨O,ho,hd,he⟩ := ih J hs
    refine ⟨insert i O,insert_subset hi (ho.trans hs.1),?_,?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl|hx'
      · rcases mem_insert.mp hy with rfl|hy
        · exact (hxy rfl).elim
        · exact (mem_filter.mp (ho hy)).2.2.symm
      rcases mem_insert.mp hy with rfl|hy
      · exact (mem_filter.mp (ho hx')).2.2
      exact hd hx' hy hxy
    intro z hz
    by_cases h : z = i
    · subst z
      exact ⟨i,mem_insert_self ..,Or.inr ⟨mem_insert_self ..,rfl⟩⟩
    by_cases hg : Disjoint (B z) (B i)
    · obtain ⟨j,hj,hj'⟩ := he z (mem_filter.mpr ⟨hz,h,hg⟩)
      exact ⟨j,mem_insert_of_mem hj,hj'.imp_right fun h' => ⟨mem_insert_of_mem h'.1,h'.2⟩⟩
    exact ⟨i,mem_insert_self ..,Or.inl ⟨hmin _ hz,hg⟩⟩
structure Gauge (P : Finset ℂ) where
  level : Segment → ℤ
  drift : Motion → ℤ
  symm : ∀ x y, level (x,y) = level (y,x)
  triangle : ∀ x ∈ P, ∀ y ∈ P, ∀ a ∈ P, x ≠ y → x ≠ a → y ≠ a →
    level (x,y) ≤ max (level (x,a)) (level (y,a)) + 2
  shift : ∀ z ∈ all P, level z.1 + drift (ofPair z) - 2 ≤ level z.2 ∧
    level z.2 ≤ level z.1 + drift (ofPair z) + 2
namespace Gauge
variable (q : Gauge P)
def Near (x y : ℂ) (r : ℤ) := x = y ∨ q.level (x,y) ≤ r
def ball (s : Segment) := P.filter fun x => q.Near s.1 x (q.level s)
lemma Near.inc {q : Gauge P} (h : q.Near x y r) (hr : r ≤ j) : q.Near x y j :=
  h.imp_right fun h => h.trans hr
lemma Near.symm {q : Gauge P} (h : q.Near x y r) : q.Near y x r :=
  h.imp Eq.symm fun h => (q.symm y x).le.trans h
lemma join (hx : x ∈ P) (hy : y ∈ P) (ha : a ∈ P)
    (h₁ : q.Near x a j) (h₂ : q.Near y a j) : q.Near x y (j+2) := by
  by_cases he : x = y
  · exact Or.inl he
  by_cases hf : x = a
  · subst a
    exact h₂.symm.inc (by omega)
  by_cases hg : y = a
  · subst a
    exact h₁.inc (by omega)
  have h := q.triangle x hx y hy a ha he hf hg
  have he' := max_le (h₁.resolve_left hf) (h₂.resolve_left hg)
  exact Or.inr (by omega)
def Good (a : ℂ) (s : Segment) :=
  q.level s - 2 ≤ q.level (s.1,a) ∧ q.level (s.1,a) ≤ q.level s + 4
def Seen (U : Finset ℂ) (s : Segment) :=
  ∃ a ∈ U, q.Good a s ∨ q.Good a s.swap
set_option maxHeartbeats 1600000 in
lemma seen_near (hs : s ∈ P.offDiag) (ha : a ∈ U) (ha' : a ∈ P)
    (h : q.Near s.1 a (q.level s+2)) : q.Seen U s := by
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hs
  have h' : q.Near s.2 a (q.level s+2+2) :=
    q.join hy ha' hx (Near.symm (Or.inr (by change q.level s ≤ _; omega) : q.Near s.1 s.2 (q.level s+2))) h.symm
  have he : q.level s.swap = q.level s := q.symm _ _
  refine ⟨a,ha,?_⟩
  by_cases h₁ : s.1 = a
  · subst a
    right
    unfold Good
    rw [he]
    have := q.symm s.2 s.1
    change q.level s - 2 ≤ q.level (s.2,s.1) ∧ q.level (s.2,s.1) ≤ _
    exact ⟨by simpa only [Prod.swap] using (show q.level s - 2 ≤ q.level s.swap by omega),
      by change q.level s.swap ≤ _;omega⟩
  by_cases h₂ : s.2 = a
  · subst a
    left
    change q.level s - 2 ≤ q.level s ∧ q.level s ≤ q.level s + 4
    omega
  have ht : q.level s ≤ max (q.level (s.1,a)) (q.level (s.2,a)) + 2 :=
    q.triangle _ hx _ hy _ ha' hne h₁ h₂
  have he₁ := h.resolve_left h₁
  have he₂ := h'.resolve_left h₂
  unfold Good
  rw [he]
  simp only [Prod.fst_swap]
  omega
end Gauge
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
namespace Gauge
variable {q : Gauge P}
structure Net (q : Gauge P) (U : Finset ℂ) (M : ℝ) : Prop where
  size : (U.card:ℝ) ≤ M
  cover : ∀ s ∈ P.offDiag, P.card/M ≤ (q.ball s).card → q.Seen U s
set_option maxHeartbeats 1600000 in
lemma net (q : Gauge P) (hm : 0 < M) (hp : 0 < (P.card:ℝ)) :
    ∃ U, Net q U M := by
  let S := P.offDiag.filter fun s => P.card/M ≤ (q.ball s).card
  obtain ⟨E,he,hd,hg⟩ := greedy q.level q.ball S
  have h₁ (s) (hs : s ∈ E) := (mem_filter.mp (he hs)).1
  have h₂ : (E.biUnion q.ball) ⊆ P := by
    intro a ha
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp h).1
  have h₃ : (E.card:ℝ)*(P.card/M) ≤ P.card := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (g:=fun s => ((q.ball s).card:ℝ))
      (fun s hs => (mem_filter.mp (he hs)).2)).trans
    rw [← Nat.cast_sum,← card_biUnion hd]
    exact Nat.cast_le.mpr (card_le_card h₂)
  refine ⟨E.image Prod.fst,?_,?_⟩
  · apply (Nat.cast_le.mpr card_image_le).trans
    apply le_of_mul_le_mul_right _ (show 0 < (P.card:ℝ)/M by positivity)
    exact h₃.trans_eq (by field_simp)
  intro s hs hh
  obtain ⟨p,hp',he'⟩ := hg s (mem_filter.mpr ⟨hs,hh⟩)
  have hx := (mem_offDiag.mp hs).1
  have ha := (mem_offDiag.mp (h₁ _ hp')).1
  apply q.seen_near hs (mem_image_of_mem _ hp') ha
  rcases he' with ⟨hl,hc⟩|⟨_,rfl⟩
  · obtain ⟨a,h₁,h₂⟩ := not_disjoint_iff.mp hc
    obtain ⟨ha',ha''⟩ := mem_filter.mp h₁
    exact q.join hx ha ha' ha'' (Near.inc (mem_filter.mp h₂).2 hl)
  exact Or.inl rfl
lemma Net.missed (h : Net q U M) (hm : 0 < M)
    (hd : D ⊆ P.offDiag) (hx : ∀ s ∈ D, ¬q.Seen U s) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/M := by
  rw [sq,mul_div_assoc]
  apply Spatial.count_by (f:=Prod.fst) (I:=P)
    (fun s hs => (mem_offDiag.mp (hd hs)).1) le_rfl (by positivity)
  intro B hb hf
  obtain rfl|hne := eq_empty_or_nonempty B
  · rw [card_empty,Nat.cast_zero]; positivity
  obtain ⟨s,hs,hmax⟩ := exists_max_image B q.level hne
  have hh : ((q.ball s).card:ℝ) ≤ P.card/M :=
    le_of_not_ge fun h' => hx _ (hb hs) (h.cover _ (hd (hb hs)) h')
  apply le_trans _ hh
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    refine mem_filter.mpr ⟨(mem_offDiag.mp (hd (hb hp))).2.1,Or.inr ?_⟩
    rw [hf _ hs _ hp]
    exact hmax p hp
  exact fun _ hx _ hy he => Prod.ext (hf _ hx _ hy) he
def shell (q : Gauge P) (a : ℂ) (x : ℂ) := q.level (x,a)
def Light (q : Gauge P) (U : Finset ℂ) (Z : ℝ) (s : Segment) :=
  ∃ a ∈ U, q.Good a s ∧ ¬weighty P (q.shell a) (Z^8) s.1
lemma Seen.swap (h : q.Seen U s) : q.Seen U s.swap := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha,he.symm⟩
def band : Finset ℤ := Icc (-4) 4
lemma band_size : (band.card:ℝ) = 9 := by rw [show band.card = 9 by decide]; norm_num
def regular (q : Gauge P) (U : Finset ℂ) (Z : ℝ) :=
  (U.biUnion fun a => occupied P (q.shell a) (Z^8)) + band
lemma regular_mem (h : q.Seen U s) (hl : ¬q.Light U Z s) (hl' : ¬q.Light U Z s.swap)
    (hs : s ∈ P.offDiag) : q.level s ∈ q.regular U Z := by
  have he (s : Segment) (hs : s.1 ∈ P) (h : ¬q.Light U Z s)
      (a : ℂ) (ha : a ∈ U) (hg : q.Good a s) : q.level s ∈ q.regular U Z := by
    have hw : weighty P (q.shell a) (Z^8) s.1 :=
      Classical.byContradiction fun h' => h ⟨a,ha,hg,h'⟩
    have ho : q.shell a s.1 ∈ occupied P (q.shell a) (Z^8) :=
      mem_filter.mpr ⟨mem_image_of_mem _ hs,hw⟩
    apply Finset.mem_add.mpr
    refine ⟨_,mem_biUnion.mpr ⟨a,ha,ho⟩,q.level s-q.shell a s.1,?_,by abel⟩
    apply mem_Icc.mpr
    unfold shell
    unfold Good at hg
    omega
  obtain ⟨a,ha,hg|hg⟩ := h
  · exact he s (mem_offDiag.mp hs).1 hl a ha hg
  · rw [show q.level s = q.level s.swap from q.symm _ _]
    exact he s.swap (mem_offDiag.mp hs).2.1 hl' a ha hg
lemma Net.regular_size (h : Net q U M) (hp : 0 < P.card) (Z : ℝ) :
    ((q.regular U Z).card:ℝ) ≤ M*Z^8*9 := by
  unfold regular
  apply (Nat.cast_le.mpr (Finset.card_add_le ..)).trans
  rw [Nat.cast_mul,band_size]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun a _ => occupied_card hp (q.shell a) (by positivity : 0 ≤ Z^8))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.size (by positivity)
end Gauge
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
namespace Gauge
variable {q : Gauge P}
set_option maxHeartbeats 1600000 in
lemma light_pair (r : Regular P C H) (h : Local.Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) (f f' : ℂ → ℤ)
    (hl : ∀ z ∈ A, ¬weighty P f (Z^8) z.1.1)
    (he : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w →
      f' z.2.1 - f z.1.1 = f' w.2.1 - f w.1.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  let W := P.filter fun x => ¬weighty P f (Z^8) x
  have hs (z) (hz : z ∈ A) : left z ∈ W ×ˢ P := mem_product.mpr
    ⟨mem_filter.mpr ⟨(h.sides.inside z hz).1,hl z hz⟩,(h.sides.inside z hz).2⟩
  apply one_mark r h (product_subset_product (filter_subset ..) (Subset.refl _)) hs
    (fun s => f' s.2 - f s.1) he hz hh
  intro i
  have hz' : 0 < Z := by linarith
  rw [← le_div_iff₀ (by positivity : 0 < Z^8),sq,mul_div_assoc]
  apply Spatial.count_by (f:=Prod.snd) (I:=P)
    (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2) le_rfl (by positivity)
  intro B hb hf
  obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty B
  · rw [card_empty,Nat.cast_zero]; positivity
  have hx := (mem_filter.mp (mem_product.mp (mem_filter.mp (hb hs)).1).1).2
  apply le_trans _ ((le_div_iff₀ (by positivity)).mpr (le_of_not_ge hx))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro y hy
    obtain ⟨hy',he'⟩ := mem_filter.mp (hb hy)
    refine mem_filter.mpr ⟨(mem_filter.mp (mem_product.mp hy').1).1,?_⟩
    have hh := he'.trans (mem_filter.mp (hb hs)).2.symm
    dsimp only at hh
    rw [hf y hy s hs] at hh
    exact sub_right_inj.mp hh
  exact fun _ ha _ hb' he => Prod.ext he (hf _ ha _ hb')
def error (q : Gauge P) (x y : ℂ) (z : Comparison) :=
  q.shell y z.2.1 - q.shell x z.1.1 - q.drift (ofPair z)
def errors : Finset ℤ := Icc (-10) 10
lemma error_mem (hz : z ∈ all P) (hx : q.Good x z.1) (hy : q.Good y z.2) :
    q.error x y z ∈ errors := by
  apply mem_Icc.mpr
  have hh := q.shift _ hz
  unfold Good at *
  unfold error shell
  omega
set_option maxHeartbeats 1600000 in
lemma one_net (r : Regular P C H) (h : Local.Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hn : q.Net U M) (hs : ∀ z ∈ A, q.Light U Z z.1 ∧ ∃ a ∈ U, q.Good a z.2) :
    (A.card:ℝ) ≤ M^2*21*(Local.scale P C/Z) := by
  let J := (U ×ˢ U) ×ˢ errors
  have hc : (J.card:ℝ) ≤ M^2*21 := by
    simp only [J,card_product,Nat.cast_mul,show errors.card = 21 by decide,Nat.cast_ofNat]
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn.size _) (by norm_num)
  have hu := scale_nn P r.pos
  have hz' : 0 < Z := by linarith
  apply (Classes.by_options (D:=A) (I:=J) (X:=Local.scale P C/Z)
    (fun z i => ¬weighty P (q.shell i.1.1) (Z^8) z.1.1 ∧
      q.error i.1.1 i.1.2 z = i.2) ?_ ?_).trans
  · exact mul_le_mul_of_nonneg_right hc (by positivity)
  · intro z hz
    obtain ⟨⟨x,hx,h₁,h₂⟩,y,hy,h₃⟩ := hs z hz
    exact ⟨((x,y),_),mem_product.mpr
      ⟨mem_product.mpr ⟨hx,hy⟩,error_mem (h.all hz) h₁ h₃⟩,h₂,rfl⟩
  intro i _ B hb h'
  apply light_pair r (h.mono hb) hz hh (q.shell i.1.1) (q.shell i.1.2) (fun z hz => (h' z hz).1)
  intro z hz w hw he
  have hm := (h' z hz).2.trans (h' w hw).2.symm
  unfold error at hm
  rw [he] at hm
  exact sub_left_inj.mp hm
lemma net_cost (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hn : q.Net U M) (hs : ∀ z ∈ A, q.Light U Z z.1 ∧ q.Seen U z.2) :
    (A.card:ℝ) ≤ 2*(M^2*21*(Local.scale P C/Z)) := by
  let p (s : Segment) := ∃ a ∈ U, q.Good a s
  have he (z) (hz : z ∈ A) : p z.2 ∨ p (opposite z).2 := by
    obtain ⟨a,ha,hg|hg⟩ := (hs z hz).2
    · exact Or.inl ⟨a,ha,hg⟩
    · exact Or.inr ⟨a,ha,hg⟩
  rw [two_mul]
  apply Classes.card_or _ _ he
  · exact fun B hb ht => one_net r (h.direct.mono hb) hz hh hn
      (fun z hz => ⟨(hs _ (hb hz)).1,ht z hz⟩)
  intro B hb ht
  rw [← card_image_of_injective _ opposite_injective]
  apply one_net r (h.mono hb).other hz hh hn
  intro z hz
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  exact ⟨(hs z (hb hz')).1,ht z hz'⟩
end Gauge
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
variable {q : ι → Gauge P} {U₀ : ι → Finset ℂ}
def price (P : Finset ℂ) (C H B M Z : ℝ) :=
  128*C*P.card^3*Real.log H + B*(2*(M^2*21*(Local.scale P C/Z)))
def loss (P : Finset ℂ) (C H B M Z : ℝ) :=
  B*((P.card:ℝ)^2/M) + 2*√(distinctDistances P * price P C H B M Z)
def Shown (q : ι → Gauge P) (U₀ : ι → Finset ℂ) (I : Finset ι) (s : Segment) :=
  ∀ i ∈ I, (q i).Seen (U₀ i) s
def Defect (q : ι → Gauge P) (U₀ : ι → Finset ℂ) (I : Finset ι) (Z : ℝ) (s : Segment) :=
  Shown q U₀ I s ∧ ∃ i ∈ I, (q i).Light (U₀ i) Z s
lemma Shown.swap (h : Shown q U₀ I s) : Shown q U₀ I s.swap :=
  fun i hi => (h i hi).swap
lemma not_shown (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hm : 0 < M)
    (hd : D ⊆ P.offDiag) (h : ∀ s ∈ D, ¬Shown q U₀ I s) :
    (D.card:ℝ) ≤ B*((P.card:ℝ)^2/M) := by
  apply (Classes.by_options (D:=D) (I:=I) (X:=(P.card:ℝ)^2/M)
    (fun s i => ¬(q i).Seen (U₀ i) s) ?_ ?_).trans
  · exact mul_le_mul_of_nonneg_right hi (by positivity)
  · intro s hs
    exact Classical.byContradiction fun he => h _ hs fun i hi =>
      Classical.byContradiction fun he' => he ⟨i,hi,he'⟩
  exact fun i h B hb => (hn i h).missed hm (hb.trans hd)
set_option maxHeartbeats 1600000 in
lemma defect_energy (a : Regular P C H) (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hd : D ⊆ P.offDiag) (h : ∀ s ∈ D, Defect q U₀ I Z s) :
    ((comparisons D lengthOf).card:ℝ) ≤ price P C H B M Z := by
  obtain ⟨F,hf,he⟩ := end_cost (P:=P) a.sparse a.pos a.size
  let E := comparisons D lengthOf
  have hs : E ⊆ all P := comparisons_mono hd lengthOf
  have hA : Both P H (E \ F) := by
    have hc (z) (hz : z ∈ E \ F) := he _ (hs (mem_sdiff.mp hz).1) (mem_sdiff.mp hz).2
    refine ⟨⟨sdiff_subset.trans hs,fun z hz => (hc _ hz).1⟩,?_,?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact opposite_mem (hs (mem_sdiff.mp hw).1)
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (hc _ hw).2
  have h₁ : ((E \ F).card:ℝ) ≤ B*(2*(M^2*21*(Local.scale P C/Z))) := by
    have := scale_nn P a.pos
    have hz' : 0 < Z := by linarith
    apply (Classes.by_options (D:=E \ F) (I:=I) (X:=2*(M^2*21*(Local.scale P C/Z)))
      (fun z i => (q i).Light (U₀ i) Z z.1) ?_ ?_).trans
    · exact mul_le_mul_of_nonneg_right hi (by positivity)
    · exact fun z hz => (h _ (mem_comparisons.mp (mem_sdiff.mp hz).1).1).2
    intro i hi A ha ht
    apply Gauge.net_cost a (hA.mono ha) hz hh (hn _ hi)
    exact fun z hz => ⟨ht z hz,(h _ (mem_comparisons.mp (mem_sdiff.mp (ha hz)).1).2.1).1 i hi⟩
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr (card_le_card_sdiff_add_card (s:=E) (t:=F))
  rw [Nat.cast_add] at h₂
  exact h₂.trans ((add_le_add h₁ hf).trans_eq (add_comm ..))
lemma defect_count (a : Regular P C H) (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hd : D ⊆ P.offDiag) (h : ∀ s ∈ D, Defect q U₀ I Z s) :
    (D.card:ℝ) ≤ √(distinctDistances P * price P C H B M Z) := by
  have he : D.card^2 ≤ distinctDistances P * (comparisons D lengthOf).card :=
    comparisons_cs (B:=distanceSet P) (fun s hs => mem_image_of_mem _ (hd hs))
  apply Real.le_sqrt_of_sq_le
  apply le_trans _ (mul_le_mul_of_nonneg_left (defect_energy a hn hi hz hh hd h)
    (Nat.cast_nonneg _))
  exact_mod_cast he
set_option maxHeartbeats 1600000 in
lemma exclusions (a : Regular P C H) (hn : ∀ i ∈ I, (q i).Net (U₀ i) M)
    (hi : (I.card:ℝ) ≤ B) (hm : 0 < M) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hd : D ⊆ P.offDiag)
    (h : ∀ s ∈ D, ¬∀ i ∈ I, (q i).level s ∈ (q i).regular (U₀ i) Z) :
    (D.card:ℝ) ≤ loss P C H B M Z := by
  unfold loss
  rw [two_mul]
  apply Classes.card_or (fun s => ¬Shown q U₀ I s) (Shown q U₀ I) (fun s _ => or_comm.mp (Classical.em _))
  · exact fun _ he => not_shown hn hi hm (he.trans hd)
  intro E he hf
  have ho (s) (hs : s ∈ E) : Defect q U₀ I Z s ∨ Defect q U₀ I Z s.swap := by
    have hh := hf s hs
    by_contra! hc
    apply h s (he hs)
    intro i hi
    exact Gauge.regular_mem (hh _ hi) (fun h' => hc.1 ⟨hh,i,hi,h'⟩)
      (fun h' => hc.2 ⟨hh.swap,i,hi,h'⟩) (hd (he hs))
  apply Classes.card_or _ _ ho
  · exact fun _ hs => defect_count a hn hi hz hh (hs.trans (he.trans hd))
  intro S hS h'
  rw [← card_image_of_injective _ Prod.swap_injective]
  apply defect_count a hn hi hz hh
  · intro s hs
    obtain ⟨s,hs',rfl⟩ := mem_image.mp hs
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (hd (he (hS hs')))
    exact mem_offDiag.mpr ⟨hy,hx,hne.symm⟩
  intro s hs
  obtain ⟨s,hs',rfl⟩ := mem_image.mp hs
  exact h' _ hs'
theorem levels (a : Regular P C H) (q : ι → Gauge P)
    (hi : (I.card:ℝ) ≤ B) (hm : 0 < M) (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) :
    ∃ D ⊆ P.offDiag, ((P.offDiag \ D).card:ℝ) ≤ loss P C H B M Z ∧
      ∀ i ∈ I, ((D.image (q i).level).card:ℝ) ≤ M*Z^8*9 := by
  choose U hU using fun i => (q i).net hm (by exact_mod_cast a.nonempty)
  let D := P.offDiag.filter fun s => ∀ i ∈ I, (q i).level s ∈ (q i).regular (U i) Z
  refine ⟨D,filter_subset ..,?_,?_⟩
  · apply exclusions a (fun i _ => hU i) hi hm hz hh sdiff_subset
    exact fun _ hs h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
  intro i hi
  have hs : D.image (q i).level ⊆ (q i).regular (U i) Z :=
    image_subset_iff.mpr fun s hs => (mem_filter.mp hs).2 i hi
  exact (Nat.cast_le.mpr (card_le_card hs)).trans ((hU i).regular_size a.nonempty Z)
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
lemma reverse_delta (X : Axis P F b) (x y : ℂ) :
    X.delta (x,y) = -X.delta (y,x) := by simp [Axis.delta]
lemma three_delta (X : Axis P F b) (x y a : ℂ) :
    X.delta (x,y) = X.delta (x,a) - X.delta (y,a) := by
  simp [Axis.delta]
lemma direct (X : Axis P F b) (hz : z ∈ all P) :
    X.delta z.2 = X.coeff X (ofPair z)*X.delta z.1 := X.moved (o:=false) X hz
lemma coeff_ne (X : Axis P F b) (hz : z ∈ all P) :
    X.coeff X (ofPair z) ≠ 0 := X.slope_ne (o:=false) X hz
def finiteLevel (X : Axis P F b) (p : Place F.K) (s : Segment) :=
  WithZero.log (val p (X.delta s))
lemma val_ne (X : Axis P F b) (p : Place F.K) (hs : s ∈ P.offDiag) :
    val p (X.delta s) ≠ 0 := (val p).ne_zero_iff.mpr (X.delta_ne hs)
set_option maxHeartbeats 1600000 in
def finite (X : Axis P F b) (p : Place F.K) : Gauge P where
  level := finiteLevel X p
  drift g := WithZero.log (val p (X.coeff X g))
  symm x y := by unfold finiteLevel; rw [reverse_delta,Valuation.map_neg]
  triangle x hx y hy a ha hxy hxa hya := by
    have hx₀ := val_ne X p (s:=(x,a)) (mem_offDiag.mpr ⟨hx,ha,hxa⟩)
    have hy₀ := val_ne X p (s:=(y,a)) (mem_offDiag.mpr ⟨hy,ha,hya⟩)
    have hs := val_ne X p (s:=(x,y)) (mem_offDiag.mpr ⟨hx,hy,hxy⟩)
    unfold finiteLevel
    rcases le_total (val p (X.delta (x,a))) (val p (X.delta (y,a))) with h|h
    · have he : val p (X.delta (x,y)) ≤ val p (X.delta (y,a)) := by
        rw [three_delta X x y a]; exact (val p).map_sub_le h le_rfl
      have := (WithZero.log_le_log hs hy₀).mpr he
      omega
    · have he : val p (X.delta (x,y)) ≤ val p (X.delta (x,a)) := by
        rw [three_delta X x y a]; exact (val p).map_sub_le le_rfl h
      have := (WithZero.log_le_log hs hx₀).mpr he
      omega
  shift z hz := by
    have hc := (val p).ne_zero_iff.mpr (coeff_ne X hz)
    have hs := val_ne X p (mem_comparisons.mp hz).1
    unfold finiteLevel
    rw [direct X hz,map_mul,WithZero.log_mul hc hs]
    omega
abbrev Emb (F : StableField) := F.K →+* ℂ
def archLevel (X : Axis P F b) (σ : Emb F) (s : Segment) :=
  ⌊Real.log ‖σ (X.delta s)‖⌋
lemma arch_pos (X : Axis P F b) (σ : Emb F) (hs : s ∈ P.offDiag) :
    0 < ‖σ (X.delta s)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (X.delta_ne hs))
lemma floor_mul (hu : 0 < u) (hv : 0 < v) :
    ⌊log u⌋ + ⌊log v⌋ - 2 ≤ ⌊log (v*u)⌋ ∧ ⌊log (v*u)⌋ ≤ ⌊log u⌋ + ⌊log v⌋ + 2 := by
  rw [log_mul hv.ne' hu.ne']
  have h₁ : ((⌊log u⌋ + ⌊log v⌋ - 2 : ℤ) : ℝ) ≤ ⌊log v + log u⌋ := by
    push_cast
    linarith [Int.floor_le (log u),Int.floor_le (log v),Int.lt_floor_add_one (log v + log u)]
  have h₂ : (⌊log v + log u⌋ : ℝ) ≤ ((⌊log u⌋ + ⌊log v⌋ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.lt_floor_add_one (log u),Int.lt_floor_add_one (log v),Int.floor_le (log v + log u)]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
lemma floor_twice (hu : 0 < u) (hv : 0 < v) (h : u ≤ 2*v) :
    ⌊log u⌋ ≤ ⌊log v⌋ + 2 := by
  have he := log_le_log hu h
  rw [log_mul (by norm_num) hv.ne'] at he
  have ht : (⌊log u⌋ : ℝ) ≤ ((⌊log v⌋+2 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.floor_le (log u),Int.lt_floor_add_one (log v),log_two_lt_d9]
  exact_mod_cast ht
set_option maxHeartbeats 1600000 in
def arch (X : Axis P F b) (σ : Emb F) : Gauge P where
  level := archLevel X σ
  drift g := ⌊Real.log ‖σ (X.coeff X g)‖⌋
  symm x y := by unfold archLevel; rw [reverse_delta,map_neg,norm_neg]
  triangle x hx y hy a ha hxy hxa hya := by
    have hx₀ := arch_pos X σ (s:=(x,a)) (mem_offDiag.mpr ⟨hx,ha,hxa⟩)
    have hy₀ := arch_pos X σ (s:=(y,a)) (mem_offDiag.mpr ⟨hy,ha,hya⟩)
    have hs := arch_pos X σ (s:=(x,y)) (mem_offDiag.mpr ⟨hx,hy,hxy⟩)
    have ht : ‖σ (X.delta (x,y))‖ ≤ ‖σ (X.delta (x,a))‖ + ‖σ (X.delta (y,a))‖ := by
      rw [three_delta X x y a,map_sub]; exact norm_sub_le ..
    unfold archLevel
    rcases le_total ‖σ (X.delta (x,a))‖ ‖σ (X.delta (y,a))‖ with h|h
    · have := floor_twice hs hy₀ (by linarith)
      omega
    · have := floor_twice hs hx₀ (by linarith)
      omega
  shift z hz := by
    have hc := norm_pos_iff.mpr ((map_ne_zero σ).mpr (coeff_ne X hz))
    have hs := arch_pos X σ (mem_comparisons.mp hz).1
    unfold archLevel
    rw [direct X hz,map_mul,norm_mul]
    exact floor_mul hs hc
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
def archVector (X : Axis P F b) (s : Segment) (σ : Emb F) := archLevel X σ s
structure Lists (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι)
    (D : Finset Segment) (B : ℝ) : Prop where
  off : D ⊆ P.offDiag
  finite : ∀ i ∈ I, ((D.image fun s => val (ps i) (X.delta s)).card:ℝ) ≤ B
  arch : ((D.image (archVector X)).card:ℝ) ≤ B^(Module.finrank ℚ F.K)
variable {ps : ι → Place F.K}
lemma Lists.sub (h : Lists X ps I D B) (hs : E ⊆ D) : Lists X ps I E B :=
  ⟨hs.trans h.off,fun _ hi =>
    (Nat.cast_le.mpr (card_le_card (image_subset_image hs))).trans (h.finite _ hi),
    (Nat.cast_le.mpr (card_le_card (image_subset_image hs))).trans h.arch⟩
set_option maxHeartbeats 1600000 in
theorem simultaneous (r : Regular P C H) (X : Axis P F b) (ps : ι → Place F.K)
    (hi : (I.card:ℝ) + Module.finrank ℚ F.K ≤ B) (hm : 0 < M) (hz : 1024 ≤ Z)
    (hh : Z^4 ≤ H) :
    ∃ D, Lists X ps I D (M*Z^8*9) ∧ ((P.offDiag \ D).card:ℝ) ≤ loss P C H B M Z := by
  let J := I.disjSum (univ : Finset (Emb F))
  let q : ι ⊕ Emb F → Gauge P := Sum.elim (fun i => finite X (ps i)) (arch X)
  have hj : (J.card:ℝ) ≤ B := by
    unfold J
    rw [card_disjSum,card_univ,Nat.cast_add]
    simpa only [Emb,NumberField.Embeddings.card] using hi
  obtain ⟨D,hd,he,hb⟩ := levels r q hj hm hz hh
  refine ⟨D,⟨hd,?_,?_⟩,he⟩
  · intro i hi
    have hc := hb _ (inl_mem_disjSum.mpr hi)
    refine le_trans (Nat.cast_le.mpr (Classes.image_refine
      (f:=(q (Sum.inl i)).level) ?_)) hc
    intro s hs z hz' he
    change finiteLevel X (ps i) s = finiteLevel X (ps i) z at he
    exact (WithZero.exp_log (val_ne X (ps i) (hd hs))).symm.trans
      ((congrArg WithZero.exp he).trans (WithZero.exp_log (val_ne X (ps i) (hd hz'))))
  · have ha (σ : Emb F) (_ : σ ∈ univ) :
        ((D.image fun s => archVector X s σ).card:ℝ) ≤ M*Z^8*9 :=
      hb _ (inr_mem_disjSum.mpr (mem_univ σ))
    have hc := Small.tuple_bound (f:=archVector X) (by positivity) ha
    rw [card_univ,show Fintype.card (Emb F) = _ from NumberField.Embeddings.card F.K ℂ] at hc
    exact (Nat.cast_le.mpr (Classes.image_refine
      (f:=fun s => fun i : (univ : Finset (Emb F)) => archVector X s i)
      (fun _ _ _ _ hh => funext fun σ => congrFun hh ⟨σ, mem_univ _⟩))).trans hc
lemma embedding_ratio (X : Axis P F b) (hs : s ∈ P.offDiag) (hp : p ∈ P.offDiag)
    (he : archVector X s = archVector X p) (σ : Emb F) :
    ‖σ (X.delta s / X.delta p)‖ ≤ Real.exp 1 := by
  have he' : ⌊log ‖σ (X.delta s)‖⌋ = ⌊log ‖σ (X.delta p)‖⌋ := congrFun he σ
  have hh := Int.lt_floor_add_one (log ‖σ (X.delta s)‖)
  rw [he'] at hh
  have ha := arch_pos X σ hs
  have hb := arch_pos X σ hp
  rw [map_div₀,norm_div]
  apply le_of_lt
  rw [← log_lt_iff_lt_exp (by positivity),log_div ha.ne' hb.ne']
  linarith [Int.floor_le (log ‖σ (X.delta p)‖)]
end Erdos89.Levels
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}
-- OrderLayers
def Covers (X : Axis P F b) (ps : ι → Place F.K) (I : Finset ι) :=
  ∀ s ∈ P.offDiag, ∀ p ∈ P.offDiag,
    (∀ i ∈ I, val (ps i) (X.delta s) = val (ps i) (X.delta p)) →
    ∃ a : 𝓞 F.K, algebraMap _ F.K a = X.delta s / X.delta p
lemma cover_all (X : Axis P F b) : ∃ I : Finset (Place F.K), Covers X id I := by
  let T (z : Comparison) := HeightOneSpectrum.Support (𝓞 F.K) (X.delta z.1 / X.delta z.2)
  have hf (z : Comparison) : (T z).Finite := HeightOneSpectrum.Support.finite ..
  let I := (P.offDiag ×ˢ P.offDiag).biUnion fun z => (hf z).toFinset
  refine ⟨I,?_⟩
  intro s hs p hp h
  have he (v : Place F.K) : val v (X.delta s / X.delta p) ≤ 1 := by
    by_contra! h'
    have hv : v ∈ I := mem_biUnion.mpr
      ⟨(s,p),mem_product.mpr ⟨hs,hp⟩,(Set.Finite.mem_toFinset _).mpr h'⟩
    have he : val v (X.delta s) = val v (X.delta p) := h _ hv
    rw [map_div₀,he, div_self (val_ne X v hp)] at h'
    exact lt_irrefl _ h'
  exact HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F.K) F.K _ he
def unitLimit (F : StableField) := (2*exp 1+1)^Module.finrank ℚ F.K
lemma unitLimit_pos (F : StableField) : 0 < unitLimit F := by unfold unitLimit; positivity
set_option maxHeartbeats 1600000 in
lemma ratio_count (h : Covers X ps I) (hd : D ⊆ P.offDiag)
    (hf : ∀ s ∈ D, ∀ p ∈ D, ∀ i ∈ I, val (ps i) (X.delta s) = val (ps i) (X.delta p))
    (he : ∀ s ∈ D, ∀ p ∈ D, archVector X s = archVector X p) :
    ((D.image X.delta).card:ℝ) ≤ unitLimit F := by
  obtain rfl|⟨p,hp⟩ := eq_empty_or_nonempty D
  · rw [image_empty,card_empty,Nat.cast_zero]; exact (unitLimit_pos _).le
  have hs : D.image X.delta ⊆ (Lattice.box F.K (exp 1)).image
      (fun u => algebraMap _ F.K u * X.delta p) := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨a,ha⟩ := h _ (hd hs) _ (hd hp) (hf s hs p hp)
    refine mem_image.mpr ⟨a,Lattice.mem_box.mpr ?_,?_⟩
    · intro σ
      change ‖σ (algebraMap _ F.K a)‖ ≤ _
      rw [ha]
      exact embedding_ratio X (hd hs) (hd hp) (he s hs p hp) σ
    · rw [ha,div_mul_cancel₀ _ (X.delta_ne (hd hp))]
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans
    (Lattice.card_box _ (by positivity))
lemma vector_count (h : Covers X ps I) (hd : D ⊆ P.offDiag)
    (hf : ∀ s ∈ D, ∀ p ∈ D, ∀ i ∈ I, val (ps i) (X.delta s) = val (ps i) (X.delta p))
    (he : ∀ s ∈ D, ∀ p ∈ D, archVector X s = archVector X p) :
    ((D.image vec).card:ℝ) ≤ unitLimit F := by
  apply le_trans _ (ratio_count h hd hf he)
  apply Nat.cast_le.mpr
  apply Classes.image_refine
  intro s hs p hp he
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (hd hs)
  obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp (hd hp)
  have he' := congrArg (fun x : F.K => (x:ℂ)) he
  change (↑(X.atPt s.2 - X.atPt s.1) : ℂ) = (↑(X.atPt p.2 - X.atPt p.1) : ℂ) at he'
  rw [X.sub _ h₂ _ h₁,X.sub _ h₄ _ h₃] at he'
  have hm := mul_left_cancel₀ X.nz he'
  cases b
  · exact hm
  · exact (starRingEnd ℂ).injective hm
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}
variable {T₀ : Finset ι}
set_option maxHeartbeats 1600000 in
theorem vectors (h : Covers X ps T₀) (hi : T₀ ⊆ I ∪ O) (hd : D ⊆ P.offDiag)
    (h₁ : ((D.image (Classes.valuations X ps I)).card:ℝ) ≤ u)
    (h₂ : Classes.PerLength D (Classes.valuations X ps O) v)
    (h₃ : ((D.image (archVector X)).card:ℝ) ≤ d) :
    ((D.image vec).card:ℝ) ≤ distinctDistances P * (v*(u*(d*unitLimit F))) := by
  have hu := (Nat.cast_nonneg _).trans h₁
  have hd' := (Nat.cast_nonneg _).trans h₃
  have hv := (Nat.cast_nonneg _).trans (h₂ ∅ (empty_subset _) 0 (by simp))
  have hL : ((D.image lengthOf).card:ℝ) ≤ distinctDistances P :=
    Nat.cast_le.mpr (card_le_card (image_subset_image hd))
  have hh := unitLimit_pos F
  apply Spatial.image_by _ hL (by positivity)
  intro B hb he
  have hB : ((B.image (Classes.valuations X ps O)).card:ℝ) ≤ v := by
    obtain rfl|⟨s,hs⟩ := eq_empty_or_nonempty B
    · simp [hv]
    exact h₂ B hb _ (fun p hp => he p hp s hs)
  apply Spatial.image_by _ hB (by positivity)
  intro C hc hco
  have hC := (Nat.cast_le.mpr (card_le_card (image_subset_image (hc.trans hb)))).trans h₁
  apply Spatial.image_by _ hC (by positivity)
  intro E he hei
  have hE := (Nat.cast_le.mpr (card_le_card (image_subset_image (he.trans (hc.trans hb))))).trans h₃
  apply Spatial.image_by _ hE hh.le
  intro W hw hw'
  apply vector_count h (hw.trans (he.trans (hc.trans (hb.trans hd)))) _ hw'
  intro s hs p hp i hi'
  rcases mem_union.mp (hi hi') with hm|hm
  · exact congrFun (hei _ (hw hs) _ (hw hp)) ⟨i,hm⟩
  exact congrFun (hco _ (he (hw hs)) _ (he (hw hp))) ⟨i,hm⟩
lemma labels_lower {α β : Type*} [DecidableEq β] {A : Finset α} {J : Finset β} {f : α → β}
    (h : ∀ i ∈ J, u ≤ freq A f i) : J.card*u ≤ (A.card:ℝ) := by
  have he : J ⊆ J ∪ A.image f := subset_union_left
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg he
    (fun _ _ _ => Nat.cast_nonneg _)).trans_eq (freq_sum (fun x hx =>
      mem_union_right _ (mem_image_of_mem _ hx))))
lemma many_steps (hs : ∀ x ∈ V, ∀ y ∈ V,
      P.card/2 ≤ ((P.filter fun z => (x,z) ∈ D ∧ (y,z) ∈ D).card:ℝ)) :
    ((V - V).card:ℝ)*P.card ≤ 2*((D.image vec).card:ℝ)^2 := by
  let S := D.image vec
  have hf (w) (hw : w ∈ V - V) : P.card/2 ≤ freq (S ×ˢ S) vec w := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hw
    apply (hs _ hx _ hy).trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (z-x,z-y))
    · intro z hz
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem vec h₁,mem_image_of_mem vec h₂⟩,
        by simp [vec]⟩
    · exact fun _ _ _ _ h => sub_left_inj.mp (congrArg Prod.fst h)
  have he := labels_lower hf
  rw [card_product,Nat.cast_mul] at he
  unfold S at he
  linarith
set_option maxHeartbeats 1600000 in
lemma neighbor_subset (P : Finset ℂ) (D : Finset Segment) :
    ∃ V ⊆ P, ((P \ V).card:ℝ)*P.card ≤ 4*((P ×ˢ P \ D).card:ℝ) ∧
      ((V - V).card:ℝ)*P.card ≤ 2*((D.image vec).card:ℝ)^2 := by
  let B := P ×ˢ P \ D
  let V := P.filter fun x => freq B Prod.fst x ≤ (P.card:ℝ)/4
  have h (x) (hx : x ∈ P \ V) : (P.card:ℝ)/4 ≤ freq B Prod.fst x :=
    le_of_not_ge fun h' => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h'⟩)
  refine ⟨V,filter_subset ..,by change _ ≤ 4*(B.card:ℝ); linarith [labels_lower h],many_steps ?_⟩
  intro x hx y hy
  let W := P.filter fun z => (x,z) ∈ D ∧ (y,z) ∈ D
  have hb (x) (hx : x ∈ V) (A : Finset ℂ) (ha : A ⊆ P \ W)
      (he : ∀ z ∈ A, (x,z) ∉ D) : (A.card:ℝ) ≤ P.card/4 := by
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    apply le_trans _ hg
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z => (x,z))
    · exact fun z hz => mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_product.mpr ⟨hx,(mem_sdiff.mp (ha hz)).1⟩,he z hz⟩,rfl⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
  have he : ((P \ W).card:ℝ) ≤ P.card/4 + P.card/4 := by
    apply Classes.card_or (fun z => (x,z) ∉ D) (fun z => (y,z) ∉ D) _ (hb _ hx) (hb _ hy)
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact not_and_or.mp (fun h => hz' (mem_filter.mpr ⟨hz,h⟩))
  have hv : ((P \ W).card:ℝ) + W.card = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show W ⊆ P from filter_subset ..)
  change _ ≤ (W.card:ℝ)
  linarith
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}
variable {T₀ : Finset ι} {L₁ L₂ L₃ : ℝ}
lemma loss_inter {α : Type} [DecidableEq α] {A B C D : Finset α}
    (ha : ((A \ B).card:ℝ) ≤ u) (hb : B ⊆ C) (hc : ((C \ D).card:ℝ) ≤ v) :
    ((A \ (B ∩ D)).card:ℝ) ≤ u+v := by
  apply Small.loss_trans ha
  rw [sdiff_inter_self_left]
  exact (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff hb (Subset.refl _)))).trans hc
set_option maxHeartbeats 1600000 in
theorem doubling_step (h : Covers X ps T₀) (hi : T₀ ⊆ I ∪ O)
    (hl : Lists X ps I D B) (hB : 1 ≤ B) (h₁ : ((P.offDiag \ D).card:ℝ) ≤ L₁)
    (hs : Small.MostlyFixed X ps I P.offDiag L₂ d) (hM : 1 ≤ M) (hi' : (I.card:ℝ) ≤ M)
    (ho : Classes.PerLength E (Classes.valuations X ps O) v)
    (he : E ⊆ P.offDiag) (h₃ : ((P ×ˢ P \ E).card:ℝ) ≤ L₃) :
    ∃ V ⊆ P, ((P \ V).card:ℝ)*P.card ≤ 4*(L₃+(L₁+L₂)) ∧
      ((V - V).card:ℝ)*P.card ≤
        2*(distinctDistances P * (v*(Small.patternLimit M d B *
          (B^(Module.finrank ℚ F.K)*unitLimit F))))^2 := by
  obtain ⟨W,hw,h₂,hcount⟩ := hs.patterns hB hM hi' hl.finite
  let A := E ∩ (D ∩ W)
  have hA : A ⊆ E := inter_subset_left
  have hD : A ⊆ D ∩ W := inter_subset_right
  have hm := loss_inter h₃ he (loss_inter h₁ hl.off h₂)
  have ha := vectors h hi (hA.trans he)
    ((Nat.cast_le.mpr (card_le_card (image_subset_image hD))).trans hcount)
    (ho.sub hA) (hl.sub (hD.trans inter_subset_left)).arch
  obtain ⟨V,hv,h₁,h₂⟩ := neighbor_subset P A
  exact ⟨V,hv,h₁.trans (mul_le_mul_of_nonneg_left hm (by norm_num)),
    h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ha _) (by norm_num))⟩
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool} {X : Axis P F b}
open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
theorem prime_le_norm (p : Place 𝕜) : prime p ≤ Ideal.absNorm p.asIdeal := by
  let _ : Fact (prime p).Prime := ⟨natPrime p⟩
  let f := ZMod.castHom (dvd_refl (prime p)) (Res p)
  have h := Nat.card_le_card_of_injective f f.injective
  rwa [FinitePlace.card_res, Nat.card_eq_fintype_card, ZMod.card] at h
theorem dvd_char (p : Place 𝕜) :
    p.asIdeal ∣ Ideal.span {(prime p : 𝓞 𝕜)} := by
  let _ : p.asIdeal.IsMaximal := p.isMaximal
  let _ := Ideal.Quotient.field p.asIdeal
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  apply (reduce p).injective
  rw [map_natCast, map_natCast, map_zero, CharP.cast_eq_zero (Res p)]
theorem multiplicity (I : Finset (Place 𝕜)) :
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
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}
def big (δ x : ℝ) := exp (exp (δ*x))
set_option maxHeartbeats 1600000 in
theorem big_ge (hd : 0 < δ) (C : ℝ) : ∀ᶠ x in atTop, C ≤ big δ x :=
  (Rate.const C).subpower hd
theorem big_pow (ha : a < b) (n : ℕ) :
    ∀ᶠ x in atTop, big a x ^ n ≤ big b x := double ha n
theorem big_one (a x : ℝ) : 1 ≤ big a x := one_le_exp_iff.mpr (exp_pos _).le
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
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}
open Classes Levels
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
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}
open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}
def Listed (P : Finset ℂ) (A γ : ℝ) :=
  ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*(W P.card)^3 →
    ∀ I : Finset (Place F.K), (∀ i ∈ I, exp (A*W P.card) ≤ (prime i:ℝ)) →
    ∀ {i : Bool} (X : Axis P F i), ∃ D ⊆ P.offDiag,
      ((P ×ˢ P \ D).card:ℝ) ≤ exp (-0.0005*W P.card)*P.card^2 ∧
      PerLength D (valuations X id I) (big (6*γ) (W P.card))
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f g : ℝ → ℝ} {a b c d : ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}
open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}
-- FirstDoubling
set_option maxHeartbeats 1600000 in
theorem price_estimate (C : ℝ) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n →
      Levels.price P C (exp (10*b*W n)^4) (exp (b*W n)) (exp (2*b*W n)) (exp (10*b*W n))
        ≤ exp (0.1*W n)*n^3 := by
  have hr : ∀ᶠ x in atTop,
      128*C*(4*(10*b*x)) + exp (b*x)*(2*(exp (2*b*x)^2*21*(C*exp (1*x)/exp (10*b*x))))
        ≤ exp (0.1*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,eventually_ge_atTop 1] with n hr hn P hP
  subst n
  rw [one_mul,expW hn] at hr
  unfold Levels.price Local.scale
  rw [log_pow,log_exp]
  push_cast
  convert mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ (P.card:ℝ)^3) using 1 <;>
    first | rfl | ring
set_option maxHeartbeats 1600000 in
theorem loss_estimate (C : ℝ) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
      Levels.loss P C (exp (10*b*W n)^4) (exp (b*W n)) (exp (2*b*W n)) (exp (10*b*W n))
        ≤ exp (-0.1*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, exp (b*x) / exp (2*b*x) + 2*exp (-0.2*x) ≤ exp (-0.1*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,price_estimate C hb,
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n hr hc hx hn P hP hp
  subst n
  have he := root_price (b := 0.2) hn hp (hc P rfl) hx (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (sq_nonneg (P.card:ℝ)))
  unfold Levels.loss
  rw [add_mul,mul_assoc 2 (exp (-0.2*W P.card))]
  exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
set_option maxHeartbeats 1600000 in
theorem small_lists (hA : 1 ≤ A) (hC : SparseCount C) (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ {P : Finset ℂ}, P.card = n → ratio P ≤ 1 →
      ∀ {F : StableField}, (Module.finrank ℚ F.K:ℝ) ≤ 100*(W n)^3 →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*W n)) →
      (I.card:ℝ) ≤ exp ((A+1)*W n) ∧
      ∀ {i : Bool} (X : Axis P F i), ∃ D, Lists X id I D (exp (83*(A+1)*W n)) ∧
        ((P.offDiag \ D).card:ℝ) ≤ exp (-0.1*W n)*n^2 := by
  have hb : 1 ≤ A+1 := by linarith
  have hi : ∀ᶠ x in atTop, (exp (A*x)+1)*(100*x^3)+100*x^3 ≤ exp ((A+1)*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hl : ∀ᶠ x in atTop, exp (2*(A+1)*x)*exp (10*(A+1)*x)^8*9 ≤ exp (83*(A+1)*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hi,tendsto_W.eventually hl,
    tendsto_W.eventually (grows (by linarith : 0 < 10*(A+1)) 1024),
    loss_estimate C hb,eventually_ge_atTop 1] with n hi hl hz he hn P hP hp F hf I hu
  subst n
  have h₁ := Small.small_size (multiplicity I) (by positivity) hu (exp_pos _).le
  have h₂ : (I.card:ℝ) + Module.finrank ℚ F.K ≤ exp ((A+1)*W P.card) :=
    le_trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hf (by positivity))) hf) hi
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans h₂,?_⟩
  intro i X
  have hr : Regular P C (exp (10*(A+1)*W P.card)^4) :=
    ⟨hC,hc,hn,le_trans (by norm_num : (2:ℝ) ≤ 1024^4)
      (pow_le_pow_left₀ (by norm_num) hz _)⟩
  obtain ⟨D,hD,h⟩ := simultaneous hr X id h₂ (exp_pos (2*(A+1)*W P.card)) hz le_rfl
  exact ⟨D,⟨hD.off,fun i hi => (hD.finite i hi).trans hl,
    hD.arch.trans (pow_le_pow_left₀ (by positivity) hl _)⟩,h.trans (he P rfl hp)⟩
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
open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}
set_option maxHeartbeats 1600000 in
theorem list_power (hg : 0 < γ) (ha : 0 < a) :
    ∀ᶠ x in atTop, ∀ m : ℕ, (m:ℝ) ≤ exp (2*γ*x) →
      exp (a*x)^m ≤ big (6*γ) x := by
  have hr : ∀ᶠ x in atTop, exp (2*γ*x) * (a*x) ≤ exp (6*γ*x) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with x hx hx' m hm
  rw [big,← exp_nat_mul,exp_le_exp]
  exact le_trans (mul_le_mul_of_nonneg_right hm (by positivity)) hx
def vectorCount (F : StableField) (a γ x : ℝ) :=
  big (6*γ) x * (Small.patternLimit (exp (a*x)) (exp (2*γ*x)) (exp (83*a*x)) *
    (exp (83*a*x)^Module.finrank ℚ F.K * unitLimit F))
set_option maxHeartbeats 1600000 in
theorem vector_power (hg : 0 < γ) (ha : 0 < a) (hb : 6*γ < b) :
    ∀ᶠ x in atTop, ∀ F : StableField, (Module.finrank ℚ F.K : ℝ) ≤ 100*x^3 →
      2 * vectorCount F a γ x ^ 2 ≤ big b x := by
  have hr : ∀ᶠ x in atTop, 100*x^3 ≤ exp (2*γ*x) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hs : ∀ᶠ x in atTop, exp (2*γ*x)+1 ≤ exp (6*γ*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals constructor <;> linarith
  filter_upwards [list_power hg ha,list_power hg (show 0 < 83*a by positivity),hr,hs,
    grows (show 0 < 83*a by positivity) (2*exp 1+1),big_ge (show 0 < 6*γ by positivity) 2,
    big_pow hb 13] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ F hf
  have hq := Nat.floor_le (exp_pos (2*γ*x)).le
  have h₈ : (↑(⌊exp (2*γ*x)⌋₊+1) : ℝ) ≤ big (6*γ) x := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left hq 1).trans
      (h₄.trans (by unfold big; linarith [add_one_le_exp (exp (6*γ*x))]))
  have h₉ := h₂ _ (hf.trans h₃)
  have hu : unitLimit F ≤ big (6*γ) x :=
    (pow_le_pow_left₀ (by positivity) h₅ _).trans h₉
  have hb' : 0 ≤ big (6*γ) x := (big_one _ _).trans' zero_le_one
  apply le_trans _ h₇
  let T := big (6*γ) x
  have ht : T^13 = T * (T * (T*T*T * (T*T)))^2 := by ring
  rw [ht]
  unfold vectorCount Small.patternLimit
  exact mul_le_mul h₆ (pow_le_pow_left₀ (by unfold unitLimit big; positivity)
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul (mul_le_mul h₈ (h₁ _ hq) (by positivity) hb')
        (h₂ _ hq) (by positivity) (mul_nonneg hb' hb'))
        (mul_le_mul h₉ hu (by unfold unitLimit; positivity) hb') (by unfold unitLimit; positivity)
        (mul_nonneg (mul_nonneg hb' hb') hb')) hb') _) (sq_nonneg _) hb'
set_option maxHeartbeats 1600000 in
theorem deletion_power (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x in atTop, ∀ n : ℝ,
      4 * (exp (-0.0005*x)*n^2 + (exp (-0.1*x)*n^2 + exp (-e*x)*n^2)) ≤
      exp (-d*x)*n*n := by
  let d := min 0.0001 (e/2)
  have hd : d ≤ 0.0001 := min_le_left _ _
  have hd' : d ≤ e/2 := min_le_right _ _
  have hr : ∀ᶠ x in atTop, 4*(exp (-0.0005*x)+(exp (-0.1*x)+exp (-e*x))) ≤ exp (-d*x) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals repeat' first | constructor | linarith
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [hr] with x h n
  convert mul_le_mul_of_nonneg_right h (sq_nonneg n) using 1 <;> first | rfl | ring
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
open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}
open scoped Pointwise
end Erdos89.Growth
end
end
open Filter Finset Erdos89 Erdos89.Growth Erdos89.Local Erdos89.FinitePlace Erdos89.Motion Erdos89.Levels Erdos89.Lattice Real
open scoped Classical Pointwise ComplexConjugate
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1.H3 := by
  intro hsparse all_large all_small b hb
  have aux :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*(W n)^3 →
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ exp (-d*W n)*n ∧ ((V - V).card:ℝ) ≤ n * big b (W n) := by
    let γ := min 0.001 (b/7)
    have hg : 0 < γ := by unfold γ; positivity
    have hu : 6*γ < b := by linarith [show γ ≤ b/7 from min_le_right _ _]
    obtain ⟨C,hc,hC⟩ := Motion.sparse_of_pairs hsparse
    obtain ⟨A,hA,hl⟩ := all_large γ hg (min_le_left _ _)
    obtain ⟨e,he,hs⟩ := all_small A γ hA hg
    obtain ⟨d,hd,hloss⟩ := deletion_power he
    have ha : 0 < A+1 := by linarith
    refine ⟨d,hd,?_⟩
    filter_upwards [hl,hs,
      small_lists hA hC (by linarith),tendsto_W.eventually hloss,
      tendsto_W.eventually (vector_power hg ha hu),tendsto_W.eventually (eventually_ge_atTop 0),
      eventually_ge_atTop 1] with n hl hs hi hloss hv hw hn P hP hp F hF hf
    subst n
    let X := Axis.original hF false
    obtain ⟨G,hG⟩ := cover_all X
    let I := G.filter fun i => (prime i:ℝ) ≤ exp (A*W P.card)
    let O := G.filter fun i => ¬(prime i:ℝ) ≤ exp (A*W P.card)
    have hO : ∀ i ∈ O, exp (A*W P.card) ≤ (prime i:ℝ) := fun i h =>
      (not_le.mp (mem_filter.mp h).2).le
    have hI : ∀ i ∈ I, (prime i:ℝ) ≤ exp (A*W P.card) := fun i h => (mem_filter.mp h).2
    have hc : G ⊆ I ∪ O := le_of_eq (filter_union_filter_not_eq _ _).symm
    have heq : ∀ x ∈ P, (X.atPt x:ℂ) = hF.u*x+hF.v :=
      fun x hx => asField_coe (hF.image x hx)
    obtain ⟨E,hE,h₃,ho⟩ := hl P rfl hp F.K F.stable hf hF.u hF.v hF.hu X.atPt heq O hO
    obtain ⟨hu,hi⟩ := hi rfl hp hf I hI
    obtain ⟨D,hD,h₁⟩ := hi X
    have hf' := hs P rfl hp F.K F.stable hf hF.u hF.v hF.hu X.atPt heq I hI
    obtain ⟨V,hV,hv₁,hv₂⟩ := doubling_step hG hc hD (one_le_exp_iff.mpr (by positivity))
      h₁ hf' (one_le_exp_iff.mpr (by positivity)) hu ho hE h₃
    have hpos : (0:ℝ) < P.card := by positivity
    refine ⟨V,hV,(mul_le_mul_iff_left₀ hpos).mp (hv₁.trans (hloss _)),
      (mul_le_mul_iff_left₀ hpos).mp (hv₂.trans ?_)⟩
    have hd' : (distinctDistances P:ℝ) ≤ P.card := (count_dist hn hp).trans
      (div_le_self hpos.le (one_le_exp_iff.mpr (by positivity)))
    change 2 * ((distinctDistances P:ℝ) * vectorCount F (A+1) γ (W P.card)) ^ 2 ≤ _
    rw [mul_pow]
    calc
      _ ≤ 2 * ((P.card:ℝ)^2 * vectorCount F (A+1) γ (W P.card)^2) := by gcongr
      _ = 2 * vectorCount F (A+1) γ (W P.card)^2 * (P.card:ℝ)^2 := by ring
      _ ≤ big b (W P.card) * (P.card:ℝ)^2 := mul_le_mul_of_nonneg_right (hv F hf) (by positivity)
      _ = _ := by ring
  obtain ⟨d,hd,aux⟩ := aux
  refine ⟨d,hd,?_⟩
  filter_upwards [aux] with n hn P hp hr hf
  obtain ⟨K,nf,hs,hk,u,v,hu,h⟩ := hf
  exact hn P hp hr (F:=⟨K,hs⟩) ⟨u,v,hu,h⟩ hk
