import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-!
由矩形并集的距离能量界导出双向边集。基于 Liam Price 的 Planar89，Apache-2.0。
https://github.com/Leeham06972452/erdos-89
-/
section
open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate
def Erdos89.RectClaims : Prop :=
  let L (n:ℕ):= log (2*(n:ℝ))
  let ready (P:Finset ℂ) (K:Subfield ℂ) [NumberField K] (t:ℝ):=
    let d:ℝ:= Module.finrank ℚ K
    let H:= exp (3*t)
    (∀ z ∈ K,conj z ∈ K)∧(∃ z ∈ K,conj z ≠ z)∧d≤t^3∧
    2≤P.card∧exp (1000000000000*t)≤L P.card∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card≤1∧
    log |(discr K:ℝ)|≤H∧
    (∀ x ∈ P,∃ m:ℕ,0 < m∧(m:ℝ)≤exp H∧IsIntegral ℤ ((m:ℂ)*x))∧
    ∀ x ∈ P,∃ z:K,(z:ℂ) = x∧∀ σ:K→+* ℂ,‖σ z‖≤exp (H+L P.card/d)
  (∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ)(K:Subfield ℂ)[NumberField K],ready P K t→
    ∀ E⊆P ×ˢ P,exp (-(1000000*t))*P.card^2≤(E.card:ℝ)→
    (∀ T:Finset (ℂ × ℂ)→ℝ→Prop,(∀ U V,T (U ×ˢ V) 1)→ T ∅ 0→
      (∀ A B x y,T A x→ T B y→ Disjoint A B→ T (A∪B) (x+y))→
      (∀ A x y,T A x→ x≤y→ T A y)→ T E (exp (exp (200*t))))→
    let W:=E∩P.offDiag
    L P.card*P.card^3*exp (-(60000000*t))<
      (((W ×ˢ W).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2).card:ℝ))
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
lemma comparisons_mono {S T : Finset α} (h : S ⊆ T) (f : α → β) :
    comparisons S f ⊆ comparisons T f := by
  intro z hz
  obtain ⟨hx,hy,e⟩ := mem_comparisons.mp hz
  exact mem_comparisons.mpr ⟨h hx,h hy,e⟩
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
def domain (P : Finset ℂ) (g : Motion) : Finset ℂ :=
  P.filter fun z => g.act z ∈ P
def k (P : Finset ℂ) (g : Motion) : ℕ := (domain P g).card
lemma mem_domain {P : Finset ℂ} {g : Motion} {z : ℂ} :
    z ∈ domain P g ↔ z ∈ P ∧ g.act z ∈ P := mem_filter
lemma k_le (P : Finset ℂ) (g : Motion) : k P g ≤ P.card :=
  card_le_card (filter_subset ..)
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
lemma source_matches {P : Finset ℂ} {z : Comparison}
    (h : z ∈ comparisons P.offDiag lengthOf) :
    z.1 ∈ (domain P (ofPair z)).offDiag := by
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h₁
  obtain ⟨hx',hy',_⟩ := mem_offDiag.mp h₂
  rw [mem_offDiag,mem_domain,mem_domain,first,second (vec_ne_zero h₁)]
  exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
lemma k_ge_two {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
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
lemma mass_le (P : Finset ℂ) (g : Motion) : mass P g ≤ (P.card:ℝ) := Nat.cast_le.mpr (k_le ..)
lemma pop_full (P : Finset ℂ) (g : Motion) : pop (P ×ˢ P) g = mass P g := by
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
lemma dyadic_aux (ha : 0 ≤ A) (hl : 0 < l)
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
lemma dyadic (ha : 0 ≤ A) (hl : 0 < l) (hu : l ≤ u)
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
lemma SparseCount.full_band (hC : SparseCount C) (hc : 0 ≤ C)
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
variable {H: ℝ} {P: Finset ℂ}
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
variable {P: Finset ℂ} {S: Finset Comparison} {G: Finset Motion} {C H: ℝ}
lemma left_mem {z : Comparison} (h : z ∈ all P) :
    left z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).1,(mem_offDiag.mp h₂).1⟩,first z⟩
lemma right_mem {z : Comparison} (h : z ∈ all P) :
    right z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).2.1,(mem_offDiag.mp h₂).2.1⟩,
    second (vec_ne_zero h₁)⟩
set_option maxHeartbeats 1600000 in
lemma motion_fibers (hs : S ⊆ all P) (hg : ∀ z ∈ S, ofPair z ∈ G)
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
lemma count_motions (hs : S ⊆ all P) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, mass P g ^ 2 := by
  have h := motion_fibers hs (G:=S.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => P ×ˢ P) (fun _ => P ×ˢ P)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hs hz))).1)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hs hz))).1)
  simpa only [pop_full,sq] using h
lemma image_scale (hs : S ⊆ all P) (g) (hg : g ∈ S.image ofPair) :
    ‖g.u‖ = 1 ∧ 2 ≤ mass P g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ⟨unit (hs hz),by unfold mass; exact_mod_cast k_ge_two (hs hz)⟩
lemma SparseCount.cost_band (hC : SparseCount C) (hc : 0 ≤ C)
    (hs : S ⊆ all P) {l u : ℝ} (hl : 2 ≤ l) (hu : l ≤ u)
    (hg : ∀ z ∈ S, l ≤ mass P (ofPair z) ∧ mass P (ofPair z) ≤ u) :
    (S.card:ℝ) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l) := by
  apply (count_motions hs).trans
  apply (hC.full_band hc (fun g h => (image_scale hs g h).1) hl hu _).1
  intro g h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact hg z hz
set_option maxHeartbeats 1600000 in
lemma SparseCount.outside (hC : SparseCount C) (hc : 0 ≤ C)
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
open Finset
open scoped Classical
namespace Erdos89
open Motion
namespace Motion
-- Rejected
def opposite (z : Comparison) : Comparison := (z.1,z.2.swap)
lemma opposite_mem {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    opposite z ∈ all P := by
  obtain ⟨ha,hb,he⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hb
  exact mem_comparisons.mpr ⟨ha,mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,he.trans (dist_comm _ _)⟩
lemma opposite_injective : Function.Injective opposite :=
  Function.LeftInverse.injective (f := opposite) (g := opposite) (fun _ => rfl)
end Motion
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
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P: Finset ℂ} {C: ℝ}
-- TwoRoutes
def scale (P : Finset ℂ) (C : ℝ) := C * L P.card * P.card^3
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P: Finset ℂ} {C H: ℝ} {z: Comparison} {A: Finset Comparison}
structure Regular (P : Finset ℂ) (C H : ℝ) : Prop where
  sparse : SparseCount C
  pos : 0 ≤ C
  nonempty : 0 < P.card
  size : 2 ≤ H
structure Good (P : Finset ℂ) (H : ℝ) (A : Finset Comparison) : Prop where
  all : A ⊆ Motion.all P
  mid : ∀ z ∈ A, Middle P H (ofPair z)
end Erdos89.Local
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
lemma retain {β : Type*} {F : Finset β} {d : ℝ} (p : β → Prop)
    (h : ∀ B ⊆ F, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p z) ∧ (F.card:ℝ) ≤ B.card + d := by
  refine ⟨F.filter p,filter_subset ..,fun _ hz => (mem_filter.mp hz).2,?_⟩
  have hs := h (F.filter fun z => ¬p z) (filter_subset ..) fun _ hz => (mem_filter.mp hz).2
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_filter_add_card_filter_not (s:=F) p)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add le_rfl hs)
lemma retain_image {β γ : Type*} [DecidableEq γ] {F : Finset β} {d : ℝ}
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
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P: Finset ℂ} {H: ℝ} {A: Finset Comparison}
structure Both (P : Finset ℂ) (H : ℝ) (A : Finset Comparison) : Prop where
  direct : Good P H A
  other : Good P H (A.image opposite)
end Erdos89.Local
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P U V: Finset ℂ} {H: ℝ} {z: Comparison} {D E: Finset Segment} {A: Finset Comparison}
-- PopulationBand
inductive Tiled : Finset Segment → ℝ → Prop where
  | rect (U V : Finset ℂ) : Tiled (U ×ˢ V) 1
  | empty : Tiled ∅ 0
  | join {D E : Finset Segment} {x y : ℝ} :
      Tiled D x → Tiled E y → Disjoint D E → Tiled (D ∪ E) (x+y)
  | mono {D : Finset Segment} {x y : ℝ} : Tiled D x → x ≤ y → Tiled D y
variable {K W d: ℝ}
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
variable {P: Finset ℂ} {C H B: ℝ} {z: Comparison} {D: Finset Segment} {A: Finset Comparison}
variable {d: ℝ}
lemma Regular.trim (r : Regular P C H) (ha : A ⊆ Motion.all P) :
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
lemma many_of_bound (r : Regular P C H)
    (h : d + 128*C*P.card^3*log H < (comparisons (Inner P D) lengthOf).card) :
    Many P H d D D := by
  obtain ⟨A,ha,hb,hs⟩ := r.trim (comparisons_mono (inter_subset_right (s₁:=D) (s₂:=P.offDiag)) _)
  exact ⟨A,hb,fun _ hz => (mem_inter.mp (mem_comparisons.mp (ha hz)).1).1,
    fun _ hz => (mem_inter.mp (mem_comparisons.mp (ha hz)).2.1).1,by unfold Inner at h; linarith⟩
end Erdos89.Local
end
end
section
noncomputable section
open Finset NumberField
open scoped Classical
namespace Erdos89.StableField
variable (F: StableField)
-- Conjugation
def conjHom : F.K →+* F.K := (starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
  (fun z => F.stable z z.property)
lemma conjHom_inv : Function.Involutive F.conjHom := by
  intro z
  exact Subtype.ext (Complex.conj_conj (z : ℂ))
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
open Local Motion NumberField
variable {x δ: ℝ}
def big (δ x : ℝ) := exp (exp (δ*x))
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
open Local Motion NumberField
variable {P: Finset ℂ} {x C H N δ: ℝ}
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
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
open Motion
variable {x z: ℂ} {H K: ℝ} {F: StableField}
open Polynomial
-- ScaleTuple
def Capped (F : StableField) (x : ℂ) (H : ℝ) :=
  ∃ z : F.K, (z:ℂ) = x ∧ ∀ σ : F.K →+* ℂ, ‖σ z‖ ≤ H
end Erdos89.Progress
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {K: ℝ} {F: StableField}
open NumberField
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
end
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
open Motion Progress
variable {K: ℝ}
open NumberField
open scoped nonZeroDivisors
namespace Descent
open scoped IntermediateField
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
-- ScaleWeight
def delta (K : Type) [Field K] [NumberField K] := log |(NumberField.discr K:ℝ)|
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
variable {F: StableField}
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
variable {M₀ Λ: ℝ}
-- BoxSpectrum
def stretch (F : StableField) (Λ : ℝ) := Λ / F.degree
def radius (F : StableField) (M₀ Λ : ℝ) := exp (M₀ + stretch F Λ)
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
variable {P: Finset ℂ} {x: ℂ} {H K: ℝ} {n: ℕ} {F: StableField}
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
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
lemma exp_length (hn : 0 < n) : exp (L n) = 2*n :=
  exp_log (by positivity)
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
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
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
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
namespace Terminal
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
lemma Conditions.Lpos (ctx : Conditions P F θ) : 0 < L P.card :=
  (exp_pos _).trans_le ctx.space
lemma Conditions.npos (ctx : Conditions P F θ) : 0 < (P.card:ℝ) :=
  by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ctx.many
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
variable {P: Finset ℂ} {D: Finset Segment}
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
namespace Terminal
variable {θ: ℝ}
namespace Weighted
-- EnergyFloor
structure LargeFamily (P : Finset ℂ) (θ : ℝ) (D : Finset Segment) : Prop where
  sub : D ⊆ P ×ˢ P
  tiled : Local.Tiled D (big 200 θ)
  area : exp (-(1000000*θ))*P.card^2 ≤ D.card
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
variable {P: Finset ℂ} {D: Finset Segment}
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
namespace Terminal
namespace Weighted
-- DomainBound
def raw (P : Finset ℂ) (D : Finset Segment) := comparisons (D ∩ P.offDiag) lengthOf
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
variable {P: Finset ℂ}
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
namespace Terminal
namespace Weighted
namespace Tilted
-- ExceptionalDomains
def base (P : Finset ℂ) := L P.card * P.card^3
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
variable {P V U: Finset ℂ} {D: Finset Segment} {S: Finset Comparison} {x t z: ℂ} {R K: ℝ} {F: StableField}
variable {e h T: ℝ}
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
namespace Terminal
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Weighted
open Tilted
-- ManyRectangles
set_option maxHeartbeats 1600000 in
lemma rectangle_bound [Fact Erdos89.RectClaims] :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField} {D : Finset Segment},
      Conditions P F t → LargeFamily P t D →
      Tilted.base P * exp (-(60000000*t)) < (raw P D).card := by
  filter_upwards [(Fact.out : Erdos89.RectClaims)] with t h P F D ctx hd
  have hn : ∃ z ∈ F.K, conj z ≠ z := by
    by_contra! e
    apply ctx.nonreal
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext (e x x.2)
  have hp := h P F.K ⟨F.stable,hn,ctx.deg,ctx.many,ctx.space,ctx.few,ctx.room.disc,
    fun x hx => ⟨ctx.room.den x,ctx.room.pos x hx,ctx.room.den_le x hx,ctx.room.ok x hx⟩,
    ctx.room.cap⟩
  refine hp D hd.sub hd.area ?_
  intro T hr he hj hm
  have aux : ∀ {S:Finset Segment} {R:ℝ}, Local.Tiled S R → T S R := by
    intro S R ht
    induction ht with
    | rect U V => exact hr U V
    | empty => exact he
    | join _ _ h ha hb => exact hj _ _ _ _ ha hb h
    | mono _ h ha => exact hm _ _ _ ha h
  exact aux hd.tiled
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
variable {P: Finset ℂ} {D: Finset Segment} {t: ℂ} {C: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
namespace Terminal
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Weighted
open Tilted
-- BoxRegion
lemma room_scale :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      2 ≤ big 150 t ∧ big 150 t ≤ P.card := by
  have h : ∀ᶠ t : ℝ in atTop, exp (150*t)+1 ≤ exp (1000000000000*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with t h ht P F ctx
  have hp := one_le_exp_iff.mpr (show 0 ≤ 150*t by positivity)
  refine ⟨by unfold big; linarith [add_one_le_exp (exp (150*t))],?_⟩
  have hh := exp_le_exp.mpr (h.trans ctx.space)
  rw [exp_add,exp_length (le_trans (by decide : 1 ≤ 2) ctx.many)] at hh
  unfold big
  nlinarith [add_one_le_exp 1,exp_pos (exp (150*t))]
lemma large_area (ht : 1 ≤ θ)
    (hh : (P.card:ℝ)^2 ≤ 2*exp (0.001*(100000000*θ))*exp (0.001*(100000000*θ))^2 * D.card) :
    exp (-(1000000*θ)) * (P.card:ℝ)^2 ≤ D.card := by
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [mul_assoc,sq,← exp_add,← exp_add]
  refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]; linarith
set_option maxHeartbeats 1600000 in
lemma middle_margin (_hc : 1 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      Local.scale P C / exp (0.7*(100000000*t)) + 128*C*P.card^3*log (big 150 t) ≤
        Tilted.base P * exp (-(60000000*t)) := by
  have h : ∀ᶠ t : ℝ in atTop, 2*C ≤ exp (10000000*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have h' : ∀ᶠ t : ℝ in atTop, 256*C*exp (150*t)*exp (60000000*t) ≤
      exp (1000000000000*t) := by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h,h'] with t h h' P F ctx
  have hh : 2*C*exp (60000000*t) ≤ exp (0.7*(100000000*t)) := by
    apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith
  rw [Local.scale,Tilted.base,big,log_exp,exp_neg,← div_eq_mul_inv]
  have h₁ : 2 * (C * L P.card * P.card^3 / exp (0.7*(100000000*t))) ≤
      L P.card * P.card^3 / exp (60000000*t) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right hh
      (mul_nonneg ctx.Lpos.le (pow_nonneg ctx.npos.le 3))]
  have h₂ : 2 * (128*C*P.card^3*exp (150*t)) ≤ L P.card * P.card^3 / exp (60000000*t) := by
    rw [le_div_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right (h'.trans ctx.space) (pow_nonneg ctx.npos.le 3)]
  linarith only [h₁,h₂]
end Weighted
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
variable {P: Finset ℂ} {D: Finset Segment} {t: ℂ} {C: ℝ} {F: StableField}
variable {h: ℝ}
open NumberField
open scoped nonZeroDivisors
namespace Signal
open Descent
namespace Wide
open Growth
namespace Terminal
variable {θ: ℝ}
variable {ctx: Conditions P F θ}
namespace Weighted
open Tilted
lemma box_region [Fact Erdos89.RectClaims] (hC : SparseCount C) (hc : 1 ≤ C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      Region P C (big 150 t) (big 200 t) 0.000001 (100000000*t) := by
  filter_upwards [room_scale,middle_margin hc,rectangle_bound,eventually_ge_atTop (1:ℝ)]
    with t h hm hr ht P F ctx
  obtain ⟨hl,hu⟩ := h ctx
  have reg : Local.Regular P C (big 150 t) :=
    ⟨hC,by linarith,le_trans (by decide : 1 ≤ 2) ctx.many,hl⟩
  refine ⟨reg,hc,hu,?_,?_,?_⟩
  · unfold big; rw [exp_le_exp,exp_le_exp]; linarith
  · unfold big; rw [exp_le_exp,exp_le_exp]; linarith
  intro D hs hT hD
  exact Local.many_of_bound reg ((hm ctx).trans_lt (hr ctx ⟨hs,hT,large_area ht hD⟩))
end Weighted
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

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1]
  intro C hc sparse hr
  letI : Fact Erdos89.RectClaims := ⟨hr⟩
  have sp : Motion.SparseCount C := by
    intro Q E h G t m ht hm hq he hu hg
    let f : Motion → ℂ × ℂ := fun g => (g.u,g.v)
    have hi : Function.Injective f := by
      rintro ⟨x,y⟩ ⟨v,w⟩ h
      exact congrArg₂ Motion.mk (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hh := sparse Q E h (G.image f) t m ht hm hq he
      (by rintro p h₀; obtain ⟨g,hg₀,rfl⟩ := mem_image.mp h₀; exact hu g hg₀)
      (by rintro p h₀; obtain ⟨g,hg₀,rfl⟩ := mem_image.mp h₀; exact hg g hg₀)
    rwa [card_image_of_injective _ hi] at hh

  filter_upwards [Weighted.box_region sp hc,eventually_ge_atTop (100:ℝ)] with t h ht P K nf hready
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

  have reg := h ctx
  refine ⟨reg.cap,?_⟩
  intro E hE hm hT
  obtain ⟨A,ha,hs,ht',hsize⟩ := reg.law E hE (hT Local.Tiled Local.Tiled.rect
    Local.Tiled.empty (fun _ _ _ _ a b h => Local.Tiled.join a b h)
    (fun _ _ _ a h => Local.Tiled.mono a h)) hm
  refine ⟨A,?_,hsize⟩
  intro z hz
  obtain ⟨h1,h2,h3⟩ := mem_comparisons.mp (ha.direct.all hz)
  exact ⟨hs _ hz,ht' _ hz,h1,h2,h3,ha.direct.mid _ hz,
    ha.other.mid _ (mem_image_of_mem _ hz)⟩
