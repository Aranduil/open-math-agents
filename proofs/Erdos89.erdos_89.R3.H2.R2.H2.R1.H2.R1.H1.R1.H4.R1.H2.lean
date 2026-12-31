import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib
/-!
由剩余类的分散性和运动计数控制赋值向量数。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
section
namespace OMA
open Finset MvPolynomial
open scoped Classical
-- External/GuthKatz
private def partitionDegree:ℕ → ℕ
  | 0=> 0
  | j+1=> partitionDegree j + 3 * 2^(j/3+1)
end OMA
end
section
noncomputable section
open Filter Finset Asymptotics
open scoped Classical
namespace Erdos89
variable {X: Type*} [MetricSpace X]
-- Basic
theorem mem_distanceSet {P:Finset X} {r:ℝ} :
    r ∈ distanceSet P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r:= by
  constructor
  · intro hr
    obtain ⟨⟨x,y⟩, hp, e⟩:= mem_image.mp hr
    obtain ⟨hx,hy,h⟩:= mem_offDiag.mp hp
    exact ⟨x,hx,y,hy,h,e⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,h⟩, rfl⟩
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
variable {α β: Type*} [DecidableEq β]
-- Comparisons
def comparisons (S:Finset α) (f:α → β):Finset (α × α) :=
  (S ×ˢ S).filter fun z=> f z.1 = f z.2
theorem mem_comparisons {S:Finset α} {f:α → β} {z:α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2:= by
  simp only [comparisons, mem_filter, mem_product, and_assoc]
theorem comparisons_mono {S T:Finset α} (h:S ⊆ T) (f:α → β) :
    comparisons S f ⊆ comparisons T f:= by
  intro z hz
  obtain ⟨hx,hy,e⟩:= mem_comparisons.mp hz
  exact mem_comparisons.mpr ⟨h hx,h hy,e⟩
theorem comparisons_fiber (S:Finset α) (f:α → β) (b:β) :
    ((comparisons S f).filter fun z=> f z.1 = b) =
      (S.filter (fun x=> f x = b)) ×ˢ (S.filter (fun x=> f x = b)):= by
  ext z
  simp only [mem_filter,mem_comparisons,mem_product]
  exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩=> ⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
    fun ⟨⟨hx,h⟩,hy,h'⟩=> ⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
theorem comparisons_card {S:Finset α} {f:α → β} {B:Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    (comparisons S f).card = ∑ b ∈ B, (S.filter fun x=> f x = b).card ^ 2:= by
  rw [card_eq_sum_card_fiberwise (f:= fun z=> f z.1) (t:= B)
    (s:= comparisons S f) (fun z hz=> h z.1 (mem_comparisons.mp hz).1)]
  exact sum_congr rfl fun b _=> by rw [comparisons_fiber, card_product, sq]
theorem comparisons_cs {S:Finset α} {f:α → β} {B:Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    S.card ^ 2 ≤ B.card * (comparisons S f).card:= by
  rw [comparisons_card h, card_eq_sum_card_fiberwise (f:= f) (s:= S) (t:= B) h]
  exact sq_sum_le_card_mul_sum_sq
section Distances
variable {X: Type*} [MetricSpace X]
def lengthOf (p:X × X):ℝ:= dist p.1 p.2
def energy (P:Finset X):ℕ:= (comparisons P.offDiag lengthOf).card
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
abbrev Segment:= ℂ × ℂ
abbrev Comparison:= Segment × Segment
def vec (p:Segment):ℂ:= p.2 - p.1
@[simp] theorem norm_vec (p:Segment) : ‖vec p‖ = lengthOf p :=
  (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
theorem vec_ne_zero {P:Finset ℂ} {p:Segment} (hp:p ∈ P.offDiag):vec p ≠ 0 :=
  sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm
structure Motion where
  u:ℂ
  v:ℂ
  deriving DecidableEq
namespace Motion
def act (g:Motion) (z:ℂ):ℂ:= g.u * z + g.v
def domain (P:Finset ℂ) (g:Motion):Finset ℂ :=
  P.filter fun z=> g.act z ∈ P
def k (P:Finset ℂ) (g:Motion):ℕ:= (domain P g).card
theorem mem_domain {P:Finset ℂ} {g:Motion} {z:ℂ} :
    z ∈ domain P g ↔ z ∈ P ∧ g.act z ∈ P:= mem_filter
theorem k_le (P:Finset ℂ) (g:Motion):k P g ≤ P.card :=
  card_le_card (filter_subset ..)
theorem isometry {g:Motion} (hu : ‖g.u‖ = 1):Isometry g.act:= by
  apply Isometry.of_dist_eq
  intro x y
  change dist (g.u*x + g.v) (g.u*y + g.v) = dist x y
  rw [dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hu, one_mul, dist_eq_norm]
theorem eq_of_agree {g h:Motion} {x y:ℂ} (hxy:x ≠ y)
    (hx:g.act x = h.act x) (hy:g.act y = h.act y):g = h:= by
  have du:g.u = h.u:= by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [mul_sub,mul_sub]
    unfold act at hx hy
    linear_combination hx - hy
  have dv:g.v = h.v:= by
    unfold act at hx
    rw [du] at hx
    exact add_left_cancel hx
  cases g
  cases h
  exact Motion.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩
def ofPair (z:Comparison):Motion :=
  ⟨vec z.2 / vec z.1, z.2.1 - (vec z.2 / vec z.1) * z.1.1⟩
theorem first (z:Comparison):(ofPair z).act z.1.1 = z.2.1:= by
  unfold act ofPair
  simp
theorem second {z:Comparison} (h:vec z.1 ≠ 0):(ofPair z).act z.1.2 = z.2.2:= by
  have he:= div_mul_cancel₀ (vec z.2) h
  change vec z.2 / vec z.1 * z.1.2 + (z.2.1 - vec z.2 / vec z.1 * z.1.1) = _
  unfold vec at he ⊢
  linear_combination he
theorem unit {P:Finset ℂ} {z:Comparison} (h:z ∈ comparisons P.offDiag lengthOf) :
    ‖(ofPair z).u‖ = 1:= by
  obtain ⟨h₁,h₂,e⟩:= mem_comparisons.mp h
  have hp:lengthOf z.1 ≠ 0:= by rw [← norm_vec]; exact norm_ne_zero_iff.mpr (vec_ne_zero h₁)
  change ‖vec z.2 / vec z.1‖ = 1
  rw [norm_div, norm_vec, norm_vec, ← e, div_self hp]
theorem source_matches {P:Finset ℂ} {z:Comparison}
    (h:z ∈ comparisons P.offDiag lengthOf) :
    z.1 ∈ (domain P (ofPair z)).offDiag:= by
  obtain ⟨h₁,h₂,_⟩:= mem_comparisons.mp h
  obtain ⟨hx,hy,hne⟩:= mem_offDiag.mp h₁
  obtain ⟨hx',hy',_⟩:= mem_offDiag.mp h₂
  rw [mem_offDiag,mem_domain,mem_domain,first,second (vec_ne_zero h₁)]
  exact ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,hne⟩
theorem k_ge_two {P:Finset ℂ} {z:Comparison} (h:z ∈ comparisons P.offDiag lengthOf) :
    2 ≤ k P (ofPair z):= by
  obtain ⟨hx,hy,hne⟩:= mem_offDiag.mp (source_matches h)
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
def matchesOf (E:Finset Segment) (g:Motion):= E.filter fun a=> g.act a.1 = a.2
def pop (E:Finset Segment) (g:Motion):ℝ:= (matchesOf E g).card
def mass (P:Finset ℂ) (g:Motion):ℝ:= k P g
@[simp] theorem mem_matchesOf {E:Finset Segment} {g:Motion} {a:Segment} :
    a ∈ matchesOf E g ↔ a ∈ E ∧ g.act a.1 = a.2:= mem_filter
theorem mass_le (P:Finset ℂ) (g:Motion):mass P g ≤ (P.card:ℝ):= Nat.cast_le.mpr (k_le ..)
theorem pop_full (P:Finset ℂ) (g:Motion):pop (P ×ˢ P) g = mass P g:= by
  have he:matchesOf (P ×ˢ P) g = (domain P g).image (fun x=> (x,g.act x)):= by
    ext a
    simp only [mem_matchesOf,mem_product,mem_image,mem_domain]
    constructor
    · rintro ⟨⟨hx,hy⟩,ha⟩
      exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨hx,hy⟩,rfl⟩
  unfold pop
  rw [he,card_image_of_injective _ (fun x y h=> congrArg Prod.fst h)]
  rfl
def SparseCount (C:ℝ):Prop :=
  ∀ P:Finset ℂ, ∀ E ⊆ P ×ˢ P, ∀ (G:Finset Motion) (t N:ℝ),
    2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.u‖ = 1) → (∀ g ∈ G, t ≤ pop E g) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card
theorem sparse_of_pairs (h :
    ∃ C:ℝ, 1 ≤ C ∧ ∀ P:Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G:Finset (ℂ × ℂ)) (t N:ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p=> g.1*p.1+g.2 = p.2).card:ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) : ∃ C:ℝ, 1 ≤ C ∧ SparseCount C:= by
  obtain ⟨C,hC,h⟩:= h
  refine ⟨C,hC,?_⟩
  intro P E hE G t N ht hn hp he hu hg
  let f (g:Motion):= (g.u,g.v)
  have inj:Function.Injective f:= by
    rintro ⟨u,v⟩ ⟨u',v'⟩ e
    cases (Prod.mk.inj e).1
    cases (Prod.mk.inj e).2
    rfl
  rw [← card_image_of_injective G inj]
  apply h P E hE _ t N ht hn hp he
  · intro g hmem
    obtain ⟨a,ha,rfl⟩:= mem_image.mp hmem
    exact hu a ha
  intro g hmem
  obtain ⟨a,ha,rfl⟩:= mem_image.mp hmem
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
def L (n:ℕ):ℝ:= Real.log (2 * (n:ℝ))
def W (n:ℕ):ℝ:= Real.log (L n)
def ratio (P:Finset ℂ):ℝ :=
  (distinctDistances P:ℝ) * Real.sqrt (L P.card) / P.card
structure StableField where
  K:Subfield ℂ
  [nf:NumberField K]
  stable : ∀ z ∈ K, conj z ∈ K
instance (F:StableField):NumberField F.K:= F.nf
structure Realization (P:Finset ℂ) (F:StableField) where
  u:ℂ
  v:ℂ
  hu:u ≠ 0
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
variable {α: Type*} {G: Finset α} {f: α → ℝ} {A l u: ℝ}
-- Dyadic
set_option maxHeartbeats 1600000 in
theorem dyadic_aux (ha:0 ≤ A) (hl:0 < l)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (m:ℕ) (hg : ∀ g ∈ G, l ≤ f g ∧ f g < l*2^m) :
    (∑ g ∈ G, f g ^ 2) ≤ 4*A*m ∧ (∑ g ∈ G, f g)*l ≤ 4*A:= by
  induction m generalizing G l with
  | zero =>
    have:G = ∅:= eq_empty_iff_forall_notMem.mpr fun g h=> by
      have he:= hg g h
      simp only [pow_zero,mul_one] at he
      exact he.2.not_ge he.1
    simp [this,ha]
  | succ m ih =>
    let H:= G.filter fun g=> f g < l*2
    let J:= G.filter fun g=> ¬f g < l*2
    have hl' : l ≤ l*2:= by linarith
    have hn:= h H (filter_subset _ _) l le_rfl (fun g h=> (hg g (mem_filter.mp h).1).1)
    have hm (g) (hh:g ∈ H):= (mem_filter.mp hh).2.le
    have hp:= sum_le_card_nsmul H (fun g=> f g ^ 2) ((l*2)^2)
      (fun g hh=> pow_le_pow_left₀ (hl.le.trans (hg g (mem_filter.mp hh).1).1) (hm g hh) 2)
    have hq:= sum_le_card_nsmul H f (l*2) hm
    rw [nsmul_eq_mul] at hp hq
    have hsub:J ⊆ G:= filter_subset ..
    obtain ⟨h₁,h₂⟩:= ih (G:=J) (l:=l*2) (hl.trans_le hl')
      (fun K hK t ht=> h _ (hK.trans hsub) t (hl'.trans ht)) (by
        intro g hj
        refine ⟨le_of_not_gt (mem_filter.mp hj).2,?_⟩
        apply (hg g (hsub hj)).2.trans_eq
        rw [pow_succ]
        ring)
    have he (v:α → ℝ) : ∑ g ∈ G, v g = ∑ g ∈ H, v g + ∑ g ∈ J, v g :=
      (sum_filter_add_sum_filter_not ..).symm
    constructor
    · rw [he,Nat.cast_succ]
      linarith only [hp,h₁,hn]
    · rw [he]
      linarith only [mul_le_mul_of_nonneg_right hq hl.le,h₂,hn]
set_option maxHeartbeats 1600000 in
theorem dyadic (ha:0 ≤ A) (hl:0 < l) (hu:l ≤ u)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → t ≤ u → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (hg : ∀ g ∈ G, l ≤ f g ∧ f g ≤ u) :
    (∑ g ∈ G, f g ^ 2) ≤ 8*A*(1 + Real.log u - Real.log l) ∧
    (∑ g ∈ G, f g)*l ≤ 4*A:= by
  have h₂:= Real.log_two_gt_d9
  have hu':= hl.trans_le hu
  let m:= ⌊(Real.log u - Real.log l)/Real.log 2⌋₊ + 1
  have hlog:= Real.log_le_log hl hu
  have hm:(m:ℝ) ≤ 2*(1+Real.log u-Real.log l):= by
    have hfloor:= Nat.floor_le (show 0 ≤ (Real.log u - Real.log l)/Real.log 2 from
      div_nonneg (sub_nonneg.mpr hlog) (by linarith))
    have he:(Real.log u - Real.log l)/Real.log 2 ≤ 2*(Real.log u-Real.log l):= by
      rw [div_le_iff₀ (by linarith:0 < Real.log 2)]
      nlinarith
    unfold m
    push_cast
    linarith
  have hmu:u < l*2^m:= by
    rw [← Real.log_lt_log_iff hu' (by positivity),Real.log_mul hl.ne' (by positivity),
      Real.log_pow]
    have he:(Real.log u-Real.log l)/Real.log 2 < (m:ℝ):= by
      unfold m
      push_cast
      exact Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ (by linarith:0 < Real.log 2)).mp he]
  have h' (H) (hh:H ⊆ G) (t) (ht:l ≤ t) (ht' : ∀ g ∈ H, t ≤ f g) :
      (H.card:ℝ)*t^2 ≤ A:= by
    obtain he|⟨g,hg'⟩:= H.eq_empty_or_nonempty
    · simpa [he] using ha
    exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
  obtain ⟨h₁,h₂⟩:= dyadic_aux ha hl h' m
    (fun g hh=> ⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity:0 ≤ 4*A)).trans_eq
    (by ring)),h₂⟩
end Sum
variable {C: ℝ} {G: Finset Motion} {P: Finset ℂ} {E: Finset Segment} {l u: ℝ}
theorem SparseCount.at_scale (hC:SparseCount C) (hE:E ⊆ P ×ˢ P)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) {t N:ℝ} (ht:2 ≤ t) (htn:t ≤ N)
    (hn:(P.card:ℝ) ≤ N*t) (hg : ∀ g ∈ G, t ≤ pop E g) :
    (G.card:ℝ)*t^2 ≤ C*(N+Real.sqrt E.card)*E.card:= by
  have ht' : 0 ≤ t:= by linarith
  have hn':= ht'.trans htn
  apply hC _ _ hE _ _ _ ht (htn.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))) _ _ hu hg
  · exact hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ht')
  · exact (Real.sq_sqrt (Nat.cast_nonneg E.card)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left hn') 2)
theorem SparseCount.band (hC:SparseCount C) (hc:0 ≤ C) (hE:E ⊆ P ×ˢ P)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hl:2 ≤ l) (hlu:l ≤ u)
    (hg : ∀ g ∈ G, l ≤ pop E g ∧ pop E g ≤ u) :
    let D:= C*(u + P.card/l + Real.sqrt E.card)*E.card
    (∑ g ∈ G, pop E g ^ 2) ≤ 8*D*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, pop E g)*l ≤ 4*D:= by
  have hl' : 0 < l:= by linarith
  have hu':= hl'.trans_le hlu
  apply dyadic (by positivity) hl' hlu _ hg
  intro H hH t ht ht' hG
  apply hC.at_scale hE (fun _ h=> hu _ (hH h)) (hl.trans ht)
    (ht'.trans (le_add_of_nonneg_right (by positivity))) _ hG
  exact (div_le_iff₀ (hl'.trans_le ht)).mp
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl' ht).trans (le_add_of_nonneg_left hu'.le))
theorem SparseCount.full_band (hC:SparseCount C) (hc:0 ≤ C)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hl:2 ≤ l) (hlu:l ≤ u)
    (hg : ∀ g ∈ G, l ≤ mass P g ∧ mass P g ≤ u) :
    (∑ g ∈ G, mass P g ^ 2) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, mass P g)*l ≤ 4*(C*P.card^3):= by
  apply dyadic (by positivity) (by linarith:0 < l) hlu _ hg
  intro H hH t ht _ hG
  obtain he|⟨g,hg'⟩:= H.eq_empty_or_nonempty
  · simp only [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have ht' : 1 ≤ t:= by linarith
  have hh:= hC P (P ×ˢ P) (Subset.refl _) H t P.card (hl.trans ht)
    ((hG g hg').trans (mass_le ..)) (le_mul_of_one_le_right (Nat.cast_nonneg _) ht')
    (by rw [card_product,Nat.cast_mul,sq]) (fun _ h=> hu _ (hH h))
    (fun g h=> (hG g h).trans_eq (pop_full P g).symm)
  rw [card_product,Nat.cast_mul] at hh
  exact hh.trans_eq (by ring)
set_option maxHeartbeats 1600000 in
theorem SparseCount.second (hC:SparseCount C) (hc:0 ≤ C)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hg : ∀ g ∈ G, 2 ≤ mass P g) :
    (∑ g ∈ G, mass P g ^ 2) ≤ 16*C*P.card^3 * L P.card:= by
  obtain he|⟨g,hg'⟩:= G.eq_empty_or_nonempty
  · rw [he,sum_empty]
    by_cases h:P.card = 0
    · simp [h]
    have hl:0 ≤ L P.card:= Real.log_nonneg (by
      have:(1:ℝ) ≤ P.card:= by exact_mod_cast Nat.pos_of_ne_zero h
      linarith)
    positivity
  have hn:= (hg g hg').trans (mass_le ..)
  have hn' : 0 < (P.card:ℝ):= by linarith
  have h:= (hC.full_band hc hu le_rfl hn (fun g h=> ⟨hg g h,mass_le ..⟩)).1
  apply h.trans
  have hh:1+Real.log P.card-Real.log 2 ≤ 2*L P.card:= by
    rw [L,Real.log_mul (by norm_num) hn'.ne']
    linarith [Real.log_two_gt_d9,Real.log_nonneg (show (1:ℝ) ≤ P.card by linarith)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity:0 ≤ 8*(C*(P.card:ℝ)^3))).trans_eq (by ring)
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i: Bool} {P: Finset ℂ} {g h: Motion} {x y u: ℂ} {r z: Comparison}
-- StripCut
def twist (i:Bool) (x:ℂ):= if i then conj x else x
@[simp] theorem twist_twice (i:Bool) (x:ℂ):twist i (twist i x) = x:= by
  cases i <;> simp [twist]
@[simp] theorem twist_neg (i:Bool) (x:ℂ):twist (!i) x = conj (twist i x):= by
  cases i <;> simp [twist]
@[simp] theorem twist_norm (i:Bool) (x:ℂ) : ‖twist i x‖ = ‖x‖:= by
  cases i <;> simp [twist]
theorem twist_sub (i:Bool) (x y:ℂ):twist i (x-y) = twist i x - twist i y:= by
  cases i <;> simp [twist]
theorem twist_iso (i:Bool):Isometry (twist i):= by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,← twist_sub,twist_norm,dist_eq_norm]
def reflect (i:Bool) (v:Segment):Segment:= (twist i v.1,twist i v.2)
def orient (i:Bool) (r:Comparison):Comparison:= (reflect i r.1,r.2)
def move (i:Bool) (r:Comparison):Motion:= ofPair (orient i r)
def send (i:Bool) (g:Motion) (x:ℂ):= g.act (twist i x)
def pool (i:Bool) (P:Finset ℂ):= P ∪ P.image (twist i)
def dom (i:Bool) (P:Finset ℂ) (g:Motion):= P.filter fun z=> send i g z ∈ P
def freq (i:Bool) (P:Finset ℂ) (g:Motion):= (dom i P g).card
abbrev All (P:Finset ℂ):= comparisons P.offDiag lengthOf
@[simp] theorem send_dist (i:Bool) {g:Motion} (h : ‖g.u‖ = 1) (x y:ℂ) :
    dist (send i g x) (send i g y) = dist x y :=
  ((Motion.isometry h).comp (twist_iso i)).dist_eq ..
theorem orient_mem (i:Bool) (hr:r ∈ All P):orient i r ∈ All (pool i P):= by
  obtain ⟨hs,ht,he⟩:= mem_comparisons.mp hr
  obtain ⟨hx,hy,hne⟩:= mem_offDiag.mp hs
  refine mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨mem_union_right _ (mem_image_of_mem _ hx),
    mem_union_right _ (mem_image_of_mem _ hy),(twist_iso i).injective.ne hne⟩,
    offDiag_mono (subset_union_left) ht,((twist_iso i).dist_eq ..).trans he⟩
theorem unit_move (i:Bool) (hr:r ∈ All P) : ‖(move i r).u‖ = 1 :=
  Motion.unit (orient_mem i hr)
theorem send_fst (i:Bool) (r:Comparison):send i (move i r) r.1.1 = r.2.1 :=
  Motion.first (orient i r)
theorem send_snd (i:Bool) (hr:r ∈ All P):send i (move i r) r.1.2 = r.2.2 :=
  Motion.second (vec_ne_zero (mem_comparisons.mp (orient_mem i hr)).1)
theorem fst_mem (i:Bool) (hr:r ∈ All P):r.1.1 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).1,by
    rw [send_fst]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).1⟩
theorem snd_mem (i:Bool) (hr:r ∈ All P):r.1.2 ∈ dom i P (move i r) :=
  mem_filter.mpr ⟨(mem_offDiag.mp (mem_comparisons.mp hr).1).2.1,by
    rw [send_snd i hr]; exact (mem_offDiag.mp (mem_comparisons.mp hr).2.1).2.1⟩
theorem freq_two (i:Bool) (hr:r ∈ All P):2 ≤ freq i P (move i r) :=
  one_lt_card.mpr ⟨_,fst_mem i hr,_,snd_mem i hr,(mem_offDiag.mp (mem_comparisons.mp hr).1).2.2⟩
theorem pool_size (i:Bool) (P:Finset ℂ):(pool i P).card ≤ 2*P.card :=
  (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {P: Finset ℂ} {x: ℂ} {B: ℕ}
def Joined (p:Segment) (x:ℂ):Prop:= ∃ t:ℝ, x - p.1 = t*vec p
def LineCap (P:Finset ℂ) (B:ℕ) (p:Segment):Prop :=
  (P.filter (Joined p)).card ≤ B
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i: Bool} {P: Finset ℂ} {r z: Comparison}
theorem move_ext (i:Bool) (hr:r ∈ All P) (hz:z ∈ All P)
    (hm:move i r = move i z) (hx:r.1.1 = z.1.1) (hy:r.1.2 = z.1.2):r = z:= by
  exact Prod.ext (Prod.ext hx hy) (Prod.ext
    (by rw [← send_fst i r,← send_fst i z,hm,hx])
    (by rw [← send_snd i hr,← send_snd i hz,hm,hy]))
end Erdos89.Spin
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i: Bool} {P: Finset ℂ} {g h: Motion} {u: ℂ} {A: Finset Comparison} {r z: Comparison}
-- FullCut
def fiber (i:Bool) (A:Finset Comparison) (g:Motion) :=
  A.filter fun r=> move i r = g
theorem mem_fiber:r ∈ fiber i A g ↔ r ∈ A ∧ move i r = g:= mem_filter
theorem source_fiber (ha:A ⊆ All P) (hi:r ∈ fiber i A g) :
    r.1 ∈ (dom i P g).offDiag:= by
  obtain ⟨hr,rfl⟩:= mem_fiber.mp hi
  exact mem_offDiag.mpr ⟨fst_mem i (ha hr),snd_mem i (ha hr),
    (mem_offDiag.mp (mem_comparisons.mp (ha hr)).1).2.2⟩
theorem source_inj (ha:A ⊆ All P) (i:Bool) (g:Motion) :
    Set.InjOn Prod.fst (↑(fiber i A g):Set Comparison):= by
  intro r hr z hz e
  obtain ⟨hr,he⟩:= mem_fiber.mp hr
  obtain ⟨hz,hg⟩:= mem_fiber.mp hz
  exact move_ext i (ha hr) (ha hz) (he.trans hg.symm) (congrArg Prod.fst e) (congrArg Prod.snd e)
def twin (i:Bool) (g:Motion) (p:Segment):Segment :=
  (send i g p.1,send i g p.2)
theorem twin_mem {p:Segment} (hp:p ∈ (dom i P g).offDiag) (hg : ‖g.u‖ = 1) :
    (p,twin i g p) ∈ fiber i (All P) g:= by
  obtain ⟨hx,hy,hne⟩:= mem_offDiag.mp hp
  obtain ⟨hx,hx'⟩:= mem_filter.mp hx
  obtain ⟨hy,hy'⟩:= mem_filter.mp hy
  have hm:(p,twin i g p) ∈ All P :=
    mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hne⟩,mem_offDiag.mpr
      ⟨hx',hy',((Motion.isometry hg).comp (twist_iso i)).injective.ne hne⟩,
      (send_dist _ hg _ _).symm⟩
  exact mem_fiber.mpr ⟨hm, Motion.eq_of_agree ((twist_iso i).injective.ne hne)
    (send_fst i _) (send_snd i hm)⟩
theorem fiber_source (P:Finset ℂ) (i:Bool) (hg : ‖g.u‖ = 1) :
    (fiber i (All P) g).image Prod.fst = (dom i P g).offDiag:= by
  ext p
  exact ⟨fun h=> by
    obtain ⟨r,hr,rfl⟩:= mem_image.mp h
    exact source_fiber Subset.rfl hr, fun h=> mem_image.mpr ⟨_,twin_mem h hg,rfl⟩⟩
theorem fiber_count (P:Finset ℂ) (i:Bool) (hg : ‖g.u‖ = 1) :
    (fiber i (All P) g).card = freq i P g * (freq i P g - 1):= by
  rw [← card_image_iff.mpr (source_inj (P:= P) Subset.rfl i g),fiber_source P i hg,
    offDiag_card, Nat.mul_sub, Nat.mul_one, freq]
theorem fiber_sq (P:Finset ℂ) (i:Bool) (hg : ‖g.u‖ = 1) (h:2 ≤ freq i P g) :
    (freq i P g:ℝ)^2 ≤ 2*(fiber i (All P) g).card:= by
  rw [fiber_count P i hg]
  exact_mod_cast (show freq i P g ^ 2 ≤ 2*(freq i P g*(freq i P g-1)) by
    rw [sq]
    nlinarith only [Nat.mul_le_mul_left (freq i P g) (show freq i P g ≤ 2*(freq i P g-1) by omega)])
end Erdos89.Spin
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
variable {H: ℝ} {P: Finset ℂ}
-- Selective
def Middle (P:Finset ℂ) (H:ℝ) (g:Motion):Prop :=
  ‖g.u‖ = 1 ∧ H^2 ≤ mass P g ∧ mass P g ≤ P.card/H^2
theorem log_scale {n:ℕ} (hn:(1:ℝ) ≤ n):1/2 ≤ L n:= by
  rw [L,Real.log_mul (by norm_num) (by linarith:(n:ℝ) ≠ 0)]
  linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
theorem log_scale_nonneg (n:ℕ):0 ≤ L n:= by
  by_cases hn:n = 0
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
abbrev all (P:Finset ℂ):= comparisons P.offDiag lengthOf
def left (z:Comparison):= (z.1.1,z.2.1)
def right (z:Comparison):= (z.1.2,z.2.2)
variable {P: Finset ℂ} {S: Finset Comparison} {G: Finset Motion} {C H: ℝ}
theorem left_mem {z:Comparison} (h:z ∈ all P) :
    left z ∈ matchesOf (P ×ˢ P) (ofPair z):= by
  obtain ⟨h₁,h₂,-⟩:= mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).1,(mem_offDiag.mp h₂).1⟩,first z⟩
theorem right_mem {z:Comparison} (h:z ∈ all P) :
    right z ∈ matchesOf (P ×ˢ P) (ofPair z):= by
  obtain ⟨h₁,h₂,-⟩:= mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).2.1,(mem_offDiag.mp h₂).2.1⟩,
    second (vec_ne_zero h₁)⟩
set_option maxHeartbeats 1600000 in
theorem motion_fibers (hs:S ⊆ all P) (hg : ∀ z ∈ S, ofPair z ∈ G)
    (E F:Motion → Finset Segment) (he : ∀ z ∈ S, left z ∈ E (ofPair z))
    (hf : ∀ z ∈ S, right z ∈ F (ofPair z)) :
    (S.card:ℝ) ≤ ∑ g ∈ G, pop (E g) g * pop (F g) g:= by
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  unfold pop
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z=> (left z,right z))
  · intro z hz
    obtain ⟨hz',rfl⟩:= mem_filter.mp hz
    have hz:z ∈ S:= hz'
    exact mem_product.mpr ⟨mem_matchesOf.mpr ⟨he z hz,(mem_matchesOf.mp (left_mem (hs hz))).2⟩,
      mem_matchesOf.mpr ⟨hf z hz,(mem_matchesOf.mp (right_mem (hs hz))).2⟩⟩
  · intro z _ w _ h
    obtain ⟨h₁,h₂⟩:= Prod.mk.inj h
    obtain ⟨ha,hb⟩:= Prod.mk.inj h₁
    obtain ⟨hc,hd⟩:= Prod.mk.inj h₂
    exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
theorem count_motions (hs:S ⊆ all P) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, mass P g ^ 2:= by
  have h:= motion_fibers hs (G:=S.image ofPair) (fun _ hz=> mem_image_of_mem _ hz)
    (fun _=> P ×ˢ P) (fun _=> P ×ˢ P)
    (fun _ hz=> (mem_matchesOf.mp (left_mem (hs hz))).1)
    (fun _ hz=> (mem_matchesOf.mp (right_mem (hs hz))).1)
  simpa only [pop_full,sq] using h
theorem image_scale (hs:S ⊆ all P) (g) (hg:g ∈ S.image ofPair) :
    ‖g.u‖ = 1 ∧ 2 ≤ mass P g:= by
  obtain ⟨z,hz,rfl⟩:= mem_image.mp hg
  exact ⟨unit (hs hz),by unfold mass; exact_mod_cast k_ge_two (hs hz)⟩
theorem SparseCount.energy_le (hC:SparseCount C) (hc:0 ≤ C) (P:Finset ℂ) :
    (energy P:ℝ) ≤ 16*C*P.card^3*L P.card:= by
  have ht:= image_scale (Subset.refl (all P))
  exact (count_motions (Subset.refl (all P))).trans
    (hC.second hc (fun _ h=> (ht _ h).1) (fun _ h=> (ht _ h).2))
theorem SparseCount.cost_band (hC:SparseCount C) (hc:0 ≤ C)
    (hs:S ⊆ all P) {l u:ℝ} (hl:2 ≤ l) (hu:l ≤ u)
    (hg : ∀ z ∈ S, l ≤ mass P (ofPair z) ∧ mass P (ofPair z) ≤ u) :
    (S.card:ℝ) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l):= by
  apply (count_motions hs).trans
  apply (hC.full_band hc (fun g h=> (image_scale hs g h).1) hl hu _).1
  intro g h
  obtain ⟨z,hz,rfl⟩:= mem_image.mp h
  exact hg z hz
set_option maxHeartbeats 1600000 in
theorem SparseCount.outside (hC:SparseCount C) (hc:0 ≤ C)
    (hH:2 ≤ H) (hs:S ⊆ all P) (hg : ∀ z ∈ S, ¬Middle P H (ofPair z)) :
    (S.card:ℝ) ≤ 64*C*P.card^3*Real.log H:= by
  have hh:0 < H:= by linarith
  have hl:= (Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hH))
  obtain he|⟨z,hz⟩:= S.eq_empty_or_nonempty
  · have:0 ≤ Real.log H:= by linarith
    rw [he,card_empty,Nat.cast_zero]
    positivity
  have hk (w) (hw:w ∈ S):2 ≤ mass P (ofPair w):= by
    unfold mass
    exact_mod_cast k_ge_two (hs hw)
  have hn:= (hk z hz).trans (mass_le ..)
  have hn' : 0 < (P.card:ℝ):= by linarith
  let B (w:Comparison):= mass P (ofPair w) < H^2
  let l:= max 2 ((P.card:ℝ)/H^2)
  have hl' : 2 ≤ l:= le_max_left ..
  have hln:l ≤ P.card:= max_le hn (div_le_self hn'.le (by nlinarith))
  have h1:= hC.cost_band hc ((filter_subset B S).trans hs) le_rfl
    (show 2 ≤ H^2 by nlinarith) (fun w h=> ⟨hk w (mem_filter.mp h).1,(mem_filter.mp h).2.le⟩)
  have h2:= hC.cost_band hc ((filter_subset (fun w=> ¬B w) S).trans hs) hl' hln (by
    intro w hw
    obtain ⟨hw',hb⟩:= mem_filter.mp hw
    refine ⟨max_le (hk _ hw') (le_of_not_ge fun he=> ?_),mass_le ..⟩
    exact hg w hw' ⟨unit (hs hw'),le_of_not_gt hb,he⟩)
  have h3:= Real.log_le_log (show 0 < (P.card:ℝ)/H^2 by positivity)
    (show (P.card:ℝ)/H^2 ≤ l from le_max_right ..)
  rw [Real.log_div hn'.ne' (by positivity),Real.log_pow] at h3
  rw [Real.log_pow] at h1
  push_cast at h1 h3
  rw [← card_filter_add_card_filter_not (s:=S) B,Nat.cast_add]
  apply (add_le_add h1 h2).trans
  have h4:(1+2*Real.log H-Real.log 2)+(1+Real.log P.card-Real.log l) ≤ 8*Real.log H :=
    by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left h4 (by positivity:0 ≤ 8*(C*P.card^3))]
end Erdos89.Motion
end
end
section
noncomputable section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace Erdos89
-- Asymptotics
theorem L_pos {n:ℕ} (hn:1 ≤ n):0 < L n:= by
  apply Real.log_pos
  have:1 ≤ (n:ℝ):= by exact_mod_cast hn
  linarith
theorem L_mono {n m:ℕ} (hn:1 ≤ n) (h:n ≤ m):L n ≤ L m:= by
  unfold L
  apply Real.log_le_log (by positivity)
  gcongr
theorem tendsto_L:Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
theorem tendsto_W:Tendsto W atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_L
theorem ratio_le_iff {P:Finset ℂ} (hp:1 ≤ P.card) (b:ℝ) :
    ratio P ≤ b ↔ (distinctDistances P:ℝ) ≤ b * P.card / Real.sqrt (L P.card):= by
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
variable {A B P: Finset ℂ} {G: Finset Motion} {C: ℝ}
-- CrossEnergy
def cross (A B:Finset ℂ):Finset Comparison :=
  (A.offDiag ×ˢ B.offDiag).filter fun z=> lengthOf z.1 = lengthOf z.2
theorem mem_cross {z:Comparison} :
    z ∈ cross A B ↔ z.1 ∈ A.offDiag ∧ z.2 ∈ B.offDiag ∧ lengthOf z.1 = lengthOf z.2:= by
  simp [cross,and_assoc]
theorem cross_cs (A B:Finset ℂ) :
    (cross A B).card ^ 2 ≤ energy A * energy B:= by
  let S:= distanceSet A ∪ distanceSet B
  have ha : ∀ p ∈ A.offDiag, lengthOf p ∈ S :=
    fun _ h=> mem_union_left _ (mem_image_of_mem _ h)
  have hb : ∀ p ∈ B.offDiag, lengthOf p ∈ S :=
    fun _ h=> mem_union_right _ (mem_image_of_mem _ h)
  let f:= fun z:Comparison=> lengthOf z.1
  have hf:Set.MapsTo f ↑(cross A B) (↑S:Set ℝ):= fun _ h=> ha _ (mem_cross.mp h).1
  have he (d:ℝ):((cross A B).filter (fun z=> f z = d)) =
      (A.offDiag.filter (fun p=> lengthOf p = d)) ×ˢ
        B.offDiag.filter (fun p=> lengthOf p = d):= by
    ext z
    simp only [mem_filter,mem_cross,mem_product,f]
    grind
  unfold energy
  rw [comparisons_card ha,comparisons_card hb,card_eq_sum_card_fiberwise hf]
  simp_rw [he,card_product]
  exact sum_mul_sq_le_sq_mul_sq S _ _
set_option maxHeartbeats 1600000 in
theorem matches_cross (A B:Finset ℂ) (g:Motion) (hg : ‖g.u‖ = 1) :
    (matchesOf (A ×ˢ B) g).offDiag.card ≤
      ((cross A B).filter fun z=> ofPair z = g).card:= by
  apply card_le_card_of_injOn (fun z=> (left z,right z))
  · rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hz
    obtain ⟨h₁,h₂,hne⟩:= mem_offDiag.mp hz
    obtain ⟨h₁,e₁⟩:= mem_matchesOf.mp h₁
    obtain ⟨h₂,e₂⟩:= mem_matchesOf.mp h₂
    change g.act x = u at e₁
    change g.act y = v at e₂
    subst u v
    have hx:x ≠ y:= fun h=> hne (by simp [h])
    have hxy:(x,y) ∈ A.offDiag :=
      mem_offDiag.mpr ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1,hx⟩
    apply mem_filter.mpr
    refine ⟨mem_cross.mpr ⟨hxy,mem_offDiag.mpr ⟨(mem_product.mp h₁).2,
      (mem_product.mp h₂).2,(isometry hg).injective.ne hx⟩,(isometry hg).dist_eq x y |>.symm⟩,?_⟩
    apply eq_of_agree hx
    · exact first ((x,y),(g.act x,g.act y))
    · exact second (z:=((x,y),(g.act x,g.act y))) (vec_ne_zero hxy)
  · intro z _ w _ h
    exact congrArg (fun z=> (left z,right z)) h
set_option maxHeartbeats 1600000 in
theorem cross_moment (A B:Finset ℂ) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, if 2 ≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g ^ 2 else 0) ≤
      2 * ((cross A B).card:ℝ):= by
  have ht:= card_eq_sum_card_fiberwise (s:= cross A B) (f:= ofPair)
    (t:= G ∪ (cross A B).image ofPair) (fun z h=> mem_union_right _ (mem_image_of_mem _ h))
  rw [ht,Nat.cast_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:= (cross A B).image ofPair))
    (fun _ _ _=> by positivity))
  apply sum_le_sum
  intro g h
  have h':= matches_cross A B g (hu g h)
  rw [offDiag_card] at h'
  unfold pop
  split
  · rename_i hj
    have hj' : 2 ≤ (matchesOf (A ×ˢ B) g).card:= by exact_mod_cast hj
    exact_mod_cast (show (matchesOf (A ×ˢ B) g).card ^ 2 ≤
      2 * ((cross A B).filter fun z=> ofPair z = g).card by
        rw [sq]
        have hm:= Nat.mul_le_mul_left (matchesOf (A ×ˢ B) g).card hj'
        omega)
  positivity
theorem SparseCount.energy_sub (hC:SparseCount C) (hc:0 ≤ C) (ha:A ⊆ P) :
    (energy A:ℝ) ≤ 16*C*A.card^3*L P.card:= by
  apply (hC.energy_le hc A).trans
  by_cases h:1 ≤ A.card
  · exact mul_le_mul_of_nonneg_left (L_mono h (card_le_card ha)) (by positivity)
  have h' : A.card = 0:= by omega
  simp [h']
theorem SparseCount.cross_bound (hC:SparseCount C) (hc:0 ≤ C)
    (ha:A ⊆ P) (hb:B ⊆ P) :
    ((cross A B).card:ℝ) ≤
      16*C*L P.card * ((A.card:ℝ)*B.card) * Real.sqrt ((A.card:ℝ)*B.card):= by
  have hl:= log_scale_nonneg P.card
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:(2:ℕ) ≠ 0)).mp
  apply le_trans (b:= (energy A:ℝ) * energy B)
  · exact_mod_cast cross_cs A B
  apply (mul_le_mul (hC.energy_sub hc ha) (hC.energy_sub hc hb) (by positivity) (by positivity)).trans_eq
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  ring
def charge (A B:Finset ℂ) (g:Motion):ℝ :=
  (if 2 ≤ pop (A ×ˢ B) g then pop (A ×ˢ B) g ^ 2 else 0) /
    Real.sqrt ((A.card:ℝ)*B.card)
theorem charge_nonneg (A B:Finset ℂ) (g:Motion):0 ≤ charge A B g:= by
  unfold charge
  split <;> positivity
theorem SparseCount.charge_le (hC:SparseCount C) (hc:0 ≤ C)
    (ha:A ⊆ P) (hb:B ⊆ P) (hu : ∀ g ∈ G, ‖g.u‖ = 1) :
    (∑ g ∈ G, charge A B g) ≤ 32*C*L P.card * ((A.card:ℝ)*B.card):= by
  unfold charge
  rw [← sum_div]
  have hl:= log_scale_nonneg P.card
  by_cases h:(A.card:ℝ) * B.card = 0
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
variable {α β: Type*} [DecidableEq β]
-- LabelWeights
def freq (A:Finset α) (f:α → β) (y:β):ℝ:= (A.filter fun x=> f x = y).card
theorem freq_sum {A:Finset α} {B:Finset β} {f:α → β}
    (h : ∀ x ∈ A, f x ∈ B) : ∑ y ∈ B, freq A f y = (A.card:ℝ):= by
  unfold freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise h]
theorem freq_nonneg (A:Finset α) (f:α → β) (y:β):0 ≤ freq A f y :=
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
def opposite (z:Comparison):Comparison:= (z.1,z.2.swap)
theorem opposite_mem {P:Finset ℂ} {z:Comparison} (h:z ∈ all P) :
    opposite z ∈ all P:= by
  obtain ⟨ha,hb,he⟩:= mem_comparisons.mp h
  obtain ⟨hx,hy,hn⟩:= mem_offDiag.mp hb
  exact mem_comparisons.mpr ⟨ha,mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,he.trans (dist_comm _ _)⟩
theorem opposite_injective:Function.Injective opposite :=
  Function.LeftInverse.injective (f:= opposite) (g:= opposite) (fun _=> rfl)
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
variable {P: Finset ℂ} {u s v H: ℝ} {x y: ℂ}
-- TwoCheap
def disk (P:Finset ℂ) (x:ℂ) (u:ℝ):= P.filter fun y=> ‖y-x‖ ≤ u
def Spread (P:Finset ℂ) (H v s:ℝ):Prop :=
  ∀ x:ℂ, ∀ u:ℝ, v ≤ u → ((disk P x u).card:ℝ) ≤ H*u^s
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
theorem occupancy (hf:((T.image f).card:ℝ) ≤ b) (hc:0 ≤ c)
    (h : ∀ x ∈ T, ((T.filter fun y=> f y = f x).card:ℝ) ≤ c) :
    (T.card:ℝ) ≤ b*c:= by
  have he:= card_eq_sum_card_fiberwise (s:=T) (t:=T.image f) (f:=f)
    (fun x hx=> mem_image_of_mem _ hx)
  rw [he,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hf hc)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy=> by
    obtain ⟨x,hx,rfl⟩:= mem_image.mp hy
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
theorem swap_counts {α β:Type*} (A:Finset α) (B:Finset β) (f:α → β → Prop) :
    (∑ x ∈ A, ((B.filter fun y=> f x y).card:ℝ)) =
    ∑ y ∈ B, ((A.filter fun x=> f x y).card:ℝ):= by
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
variable {P E: Finset ℂ} {a: ℝ} {x: ℂ}
variable {i: Bool} {g h: Motion} {p: Segment} {z: Comparison}
-- LowAndMiddle
def flipX (i:Bool) (a:Segment):Segment:= (twist i a.1,a.2)
theorem flip_inj (i:Bool):Function.Injective (flipX i) :=
  Function.LeftInverse.injective (g:=flipX i) (fun a=> by simp [flipX])
def mass (i:Bool) (P:Finset ℂ) (g:Motion):ℝ:= Spin.freq i P g
theorem mass_ub (i:Bool) (P:Finset ℂ) (g:Motion):mass i P g ≤ P.card :=
  Nat.cast_le.mpr (card_filter_le ..)
theorem mass_ge (i:Bool) (hz:z ∈ All P):2 ≤ mass i P (move i z) :=
  by unfold mass; exact_mod_cast freq_two i hz
theorem cluster_pop {E:Finset Segment} (he:E ⊆ P ×ˢ P)
    (h : ∀ x ∈ dom i P g, (x,send i g x) ∈ E) :
    pop (E.image (flipX i)) g = mass i P g:= by
  unfold pop mass Spin.freq
  congr 1
  apply card_bij' (fun a _=> twist i a.1)
    (fun x _=> (twist i x,send i g x))
  · intro a ha
    obtain ⟨ha,he'⟩:= mem_matchesOf.mp ha
    obtain ⟨p,hp,rfl⟩:= mem_image.mp ha
    have hm:= mem_product.mp (he hp)
    simp only [flipX,twist_twice]
    have e:send i g p.1 = p.2:= he'
    exact mem_filter.mpr ⟨hm.1,e.symm ▸ hm.2⟩
  · intro x hx
    exact mem_matchesOf.mpr ⟨mem_image_of_mem (flipX i) (h x hx),rfl⟩
  · intro a ha
    simp only [twist_twice,send,(mem_matchesOf.mp ha).2]
  · exact fun x _=> twist_twice i x
theorem pool_sub (i:Bool) (h:E ⊆ P) :
    E.image (twist i) ⊆ pool i P:= (image_mono _ h).trans subset_union_right
theorem cluster_sub {T:Finset Segment} (i:Bool) (he:T ⊆ P ×ˢ P) :
    T.image (flipX i) ⊆ pool i P ×ˢ pool i P:= by
  intro a ha
  obtain ⟨p,hp,rfl⟩:= mem_image.mp ha
  obtain ⟨hx,hy⟩:= mem_product.mp (he hp)
  exact mem_product.mpr ⟨pool_sub i Subset.rfl (mem_image_of_mem _ hx),mem_union_left _ hy⟩
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace Erdos89.Beck
variable {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
-- Shrink
theorem det_update (x:V) (f:V →ₗ[ℂ] ℂ) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x:= by
  let b:= Module.finBasis ℂ V
  let u:= fun i=> b.repr x i
  let v:= fun i=> f (b i)
  have he:LinearMap.toMatrix b b (f.smulRight x) =
      Matrix.replicateCol Unit u * Matrix.replicateRow Unit v:= by
    ext i j
    simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
  have h:v ⬝ᵥ u = f x:= by
    have h':= congrArg f (b.sum_repr x)
    rw [map_sum] at h'
    simpa [v,u,dotProduct,mul_comm] using h'
  rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
    Matrix.det_one_add_replicateCol_mul_replicateRow,h]
def shrink (x:V):V →ₗ[ℂ] V:= LinearMap.id +
  (innerₛₗ ℂ x).smulRight ((-1/2:ℂ) • x)
theorem det_shrink {x:V} (hx : ‖x‖ = 1) :
    LinearMap.det (shrink x) = 1/2:= by
  rw [shrink,det_update,map_smul,smul_eq_mul]
  change 1 + -1 / 2 * inner ℂ x x = (1:ℂ) / 2
  rw [inner_self_eq_norm_sq_to_K,hx]
  norm_num
omit [FiniteDimensional ℂ V] in
theorem shrink_norm {x:V} (hx : ‖x‖ = 1) (y:V) :
    ‖shrink x y‖^2 = ‖y‖^2 - 3/4 * ‖inner ℂ x y‖^2:= by
  have he:shrink x y = y - (inner ℂ x y / 2) • x:= by
    change y + inner ℂ x y • ((-1/2:ℂ) • x) = _
    rw [smul_smul,sub_eq_add_neg,← neg_smul,show inner ℂ x y * (-1/2) =
      -(inner ℂ x y/2) by ring]
  rw [he,norm_sub_sq (𝕜:=ℂ),inner_smul_right,← inner_conj_symm y x,norm_smul,hx,mul_one,
    div_mul_eq_mul_div,RCLike.mul_conj,norm_div]
  simp [← Complex.ofReal_pow]
  ring
def rescale (d:ℕ):ℝ:= 2 ^ ((d:ℝ)⁻¹)
theorem rescale_one (d:ℕ):1 ≤ rescale d :=
  Real.one_le_rpow (by norm_num) (by positivity)
def step (x:V):V →ₗ[ℂ] V:= (rescale (Module.finrank ℂ V):ℂ) • shrink x
theorem step_det {x:V} (hx : ‖x‖ = 1) (hd:0 < Module.finrank ℂ V) :
    LinearMap.det (step x) = 1:= by
  rw [step,LinearMap.det_smul,det_shrink hx,← Complex.ofReal_pow,rescale,
    Real.rpow_inv_natCast_pow (by norm_num) hd.ne']
  norm_num
def direction (y:V):= ((‖y‖:ℂ)⁻¹) • y
omit [FiniteDimensional ℂ V] in
theorem norm_direction {y:V} (hy:1 ≤ ‖y‖) : ‖direction y‖ = 1:= by
  rw [direction,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (one_pos.trans_le hy).ne']
def cost (y:V):= Real.log (1 + ‖y‖^2)
omit [FiniteDimensional ℂ V] [InnerProductSpace ℂ V] in
theorem cost_nonneg (y:V):0 ≤ cost y :=
  Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
omit [FiniteDimensional ℂ V] in
theorem shrink_cost {x:V} (hx : ‖x‖ = 1) (y:V) :
    cost (shrink x y) - cost y ≤
      -(if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4:= by
  unfold cost
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [shrink_norm hx,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  split
  · rename_i hy
    have hy':= one_pos.trans_le hy
    rw [direction,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    field_simp
    nlinarith only [sq_nonneg ‖inner ℂ x y‖,
      mul_nonneg (show 0 ≤ ‖y‖^2-1 by nlinarith) (sq_nonneg ‖inner ℂ x y‖)]
  · linarith [sq_nonneg ‖inner ℂ x y‖]
omit [FiniteDimensional ℂ V] in
set_option maxHeartbeats 1600000 in
theorem step_cost {x:V} (hx : ‖x‖ = 1) (y:V) :
    cost (step x y) - cost y ≤ 2 / (Module.finrank ℂ V:ℝ) -
      (if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4:= by
  let d:= Module.finrank ℂ V
  have r:= rescale_one d
  have hr:= one_pos.trans_le r
  have hh:cost (step x y) ≤ 2/(d:ℝ) + cost (shrink x y):= by
    have h₁:1 + ‖step x y‖^2 ≤ (rescale d)^2 * (1 + ‖shrink x y‖^2):= by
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
variable {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
omit [FiniteDimensional ℂ V] in
-- Isotropy
theorem bounded_in_span {S:Set V} {x:V} (h:x ∈ Submodule.span ℂ S) :
    ∃ R:ℝ, ∀ A:V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → ‖A x‖ ≤ R:= by
  induction h using Submodule.span_induction with
  | mem x hx=> exact ⟨1,fun _ ha=> ha x hx⟩
  | zero=> exact ⟨0,fun _ _=> by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩:= hx
    obtain ⟨b,hb⟩:= hy
    refine ⟨a+b,fun A hA=> ?_⟩
    rw [map_add]
    exact (norm_add_le ..).trans (add_le_add (ha _ hA) (hb _ hA))
  | smul c x _ hx =>
    obtain ⟨a,ha⟩:= hx
    refine ⟨‖c‖*a,fun A hA=> ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (ha A hA) (norm_nonneg _)
set_option maxHeartbeats 1600000 in
theorem det_bound (S:Set V) :
    ∃ R:ℝ, ∀ A:V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → Submodule.span ℂ S = ⊤ →
    ‖LinearMap.det A‖ ≤ R:= by
  by_cases hs:Submodule.span ℂ S = ⊤
  · let b:= stdOrthonormalBasis ℂ V
    have h (i):b i ∈ Submodule.span ℂ S:= by rw [hs]; exact Submodule.mem_top
    choose f hf using fun i=> bounded_in_span (h i)
    obtain ⟨R,hR⟩:= Finite.exists_le f
    refine ⟨(Fintype.card (Fin (Module.finrank ℂ V))).factorial • R^Fintype.card
      (Fin (Module.finrank ℂ V)),fun A ha _=> ?_⟩
    rw [← LinearMap.det_toMatrix b.toBasis]
    apply Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ)
    intro i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
    change ‖inner ℂ (b i) (A (b j))‖ ≤ R
    apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
    rw [b.norm_eq_one,one_mul]
    exact (hf j A ha).trans (hR j)
  · exact ⟨0,fun _ _ h=> (hs h).elim⟩
variable {ι: Type}
theorem exceptional_bound (P:Finset ι) (v:ι → V) :
    ∃ R:ℝ, ∀ A:V →ₗ[ℂ] V, R < ‖LinearMap.det A‖ →
    Submodule.span ℂ (v '' (↑(P.filter fun i=> ¬1 ≤ ‖A (v i)‖):Set ι)) ≠ ⊤:= by
  choose f hf using (fun Q : ↥P.powerset=> det_bound (v '' (Q.val:Set ι)))
  obtain ⟨R,hR⟩:= Finite.exists_le f
  refine ⟨R,?_⟩
  intro A ha hs
  let Q : ↥P.powerset:= ⟨P.filter (fun i=> ¬1 ≤ ‖A (v i)‖),mem_powerset.mpr (filter_subset ..)⟩
  apply ha.not_ge
  apply le_trans _ (hR Q)
  apply hf Q A _ hs
  rintro _ ⟨i,hi,rfl⟩
  exact le_of_not_ge (mem_filter.mp hi).2
set_option maxHeartbeats 1600000 in
theorem radial (P:Finset ι) (v:ι → V) (hd:0 < Module.finrank ℂ V)
    (hp:P.Nonempty) :
    ∃ (A:V →ₗ[ℂ] V) (G:Finset ι), G ⊆ P ∧
      Submodule.span ℂ (v '' (↑(P \ G):Set ι)) ≠ ⊤ ∧
      (∀ i ∈ G, ‖direction (A (v i))‖ = 1) ∧
      ∀ x:V, ‖x‖ = 1 → (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2) ≤
        12 * P.card / (Module.finrank ℂ V:ℝ):= by
  let d:= Module.finrank ℂ V
  obtain ⟨R,hR⟩:= exceptional_bound P v
  let Φ (A:V →ₗ[ℂ] V):= ∑ i ∈ P, cost (A (v i))
  let S:= Φ '' {A | R < ‖LinearMap.det A‖}
  have he:S.Nonempty:= by
    let r:= max R 1 + 1
    have hr:1 ≤ r:= by unfold r; linarith [le_max_right R 1]
    refine ⟨_,⟨(r:ℂ) • LinearMap.id,?_,rfl⟩⟩
    change R < ‖LinearMap.det ((r:ℂ) • LinearMap.id:V →ₗ[ℂ] V)‖
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hr)]
    have hr' : R < r:= by unfold r; linarith [le_max_left R 1]
    exact hr'.trans_le (by simpa using pow_le_pow_right₀ hr (show 1 ≤ Module.finrank ℂ V from hd))
  have hb:BddBelow S:= by
    refine ⟨0,?_⟩
    rintro _ ⟨A,_,rfl⟩
    exact sum_nonneg (fun i _=> cost_nonneg _)
  have hε:0 < (P.card:ℝ) / d:= div_pos (Nat.cast_pos.mpr (card_pos.mpr hp)) (Nat.cast_pos.mpr hd)
  obtain ⟨_,⟨A,ha,rfl⟩,hA⟩:= exists_lt_of_csInf_lt he (lt_add_of_pos_right _ hε)
  let G:= P.filter fun i=> 1 ≤ ‖A (v i)‖
  refine ⟨A,G,filter_subset ..,?_,fun _ hi=> norm_direction (mem_filter.mp hi).2,?_⟩
  · have h:P \ G = P.filter fun i=> ¬1 ≤ ‖A (v i)‖:= by
      ext i
      simp [G]
      tauto
    rw [h]
    exact hR A ha
  intro x hx
  let B:= (step x).comp A
  have hB:sInf S ≤ Φ B:= by
    apply csInf_le hb
    refine ⟨B,?_,rfl⟩
    change R < ‖LinearMap.det ((step x).comp A)‖
    rw [LinearMap.det_comp,step_det hx hd,one_mul]
    exact ha
  have hh:= sum_le_sum (s:=P) (fun i _=> step_cost hx (A (v i)))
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
variable {V: Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {ι: Type}
-- Welch
def frame (S:Finset ι) (v:ι → V) (x:V):V :=
  ∑ i ∈ S, inner ℂ (v i) x • v i
omit [FiniteDimensional ℂ V] in
theorem mul_inner (x y:V):inner ℂ x y * inner ℂ y x = (‖inner ℂ x y‖:ℂ)^2:= by
  rw [← inner_conj_symm y x,RCLike.mul_conj]
  rfl
omit [FiniteDimensional ℂ V] in
theorem frame_diag (S:Finset ι) (v:ι → V) (x:V) :
    ‖inner ℂ (frame S v x) x‖ = ∑ i ∈ S, ‖inner ℂ (v i) x‖^2:= by
  have he:inner ℂ (frame S v x) x = (↑(∑ i ∈ S, ‖inner ℂ (v i) x‖^2):ℂ):= by
    rw [frame,sum_inner,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [inner_smul_left,inner_conj_symm,mul_comm,mul_inner,Complex.ofReal_pow]
  rw [he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _=> sq_nonneg _)]
omit [FiniteDimensional ℂ V] in
theorem frame_sum (S:Finset ι) (v:ι → V) {α:Type} [Fintype α]
    (b:OrthonormalBasis α ℂ V) :
    (∑ j, ‖frame S v (b j)‖^2) = ∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2:= by
  apply Complex.ofReal_injective
  have hn (x:V):(‖x‖:ℂ)^2 = inner ℂ x x:= (inner_self_eq_norm_sq_to_K x).symm
  simp_rw [Complex.ofReal_sum,Complex.ofReal_pow,hn]
  simp_rw [frame,sum_inner,inner_sum,inner_smul_right,inner_smul_left,inner_conj_symm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  calc
    _ = (∑ j, inner ℂ (v k) (b j) * inner ℂ (b j) (v i)) * inner ℂ (v i) (v k):= by
      rw [sum_mul]
      exact sum_congr rfl fun j _=> by ring
    _ = _:= by rw [b.sum_inner_mul_inner,mul_comm,mul_inner]
theorem welch (S:Finset ι) (v:ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ V:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2):= by
  let b:= stdOrthonormalBasis ℂ V
  have ht:(S.card:ℝ) = ∑ j, ‖inner ℂ (frame S v (b j)) (b j)‖:= by
    simp_rw [frame_diag]
    rw [sum_comm]
    simp_rw [b.sum_sq_norm_inner_left]
    rw [sum_congr rfl (g:= fun _=> (1:ℝ)) (fun i hi=> by rw [hv i hi,one_pow])]
    simp
  conv_lhs=> rw [ht]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [card_univ,Fintype.card_fin,← frame_sum S v b]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun j _=> pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one,mul_one])) 2
theorem welch_subspace (S:Finset ι) (v:ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W:Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) :
    (S.card:ℝ)^2 ≤ (Module.finrank ℂ W:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2):= by
  let u:ι → W:= fun i=> if h:i ∈ S then ⟨v i,hw i h⟩ else 0
  have he (i) (hi:i ∈ S):(u i:V) = v i:= by simp [u,hi]
  have hh:= welch S u (fun i hi=> by change ‖(u i:V)‖ = _; rw [he i hi,hv i hi])
  apply hh.trans_eq
  congr 1
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  change ‖inner ℂ (u i:V) (u k:V)‖^2 = _
  rw [he i hi,he k hk]
def correlation (v:ι → V) (a:ι × ι):ℝ:= ‖inner ℂ (v a.1) (v a.2)‖^2
set_option maxHeartbeats 1600000 in
theorem welch_pairs (S:Finset ι) (v:ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    (W:Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) {r:ℕ}
    (hr:Module.finrank ℂ W ≤ r) (hs:2*r ≤ S.card) :
    (S.card:ℝ)^2 ≤ 2*r*∑ a ∈ S.offDiag, correlation v a:= by
  have h₁:= welch_subspace S v hv W hw
  have he:(∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
      S.card + ∑ a ∈ S.offDiag, correlation v a:= by
    have he' : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
        ∑ a ∈ S ×ˢ S, correlation v a:= (sum_product S S (correlation v)).symm
    rw [he',← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag]
    congr 1
    rw [sum_congr rfl (g:=fun _=> (1:ℝ)) (by
      intro i hi
      simp [correlation,inner_self_eq_norm_sq_to_K,hv i hi])]
    simp
  have h₂:= h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hr)
    (sum_nonneg (fun i _=> sum_nonneg (fun k _=> sq_nonneg _))))
  rw [he] at h₂
  have hs' : 2*(r:ℝ) ≤ S.card:= by exact_mod_cast hs
  linarith only [h₂,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg S.card)]
omit [FiniteDimensional ℂ V] in
theorem correlation_total (S:Finset ι) (v:ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
    {c:ℝ} (h : ∀ x:V, ‖x‖ = 1 → (∑ i ∈ S, ‖inner ℂ x (v i)‖^2) ≤ c) :
    ∑ a ∈ S ×ˢ S, correlation v a ≤ S.card * c:= by
  rw [sum_product]
  exact (sum_le_card_nsmul S _ c (fun i hi=> h _ (hv _ hi))).trans_eq (nsmul_eq_mul ..)
end Erdos89.Beck
end
end
section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Erdos89.Beck
-- Lift
abbrev Idx (t:ℕ):= Fin t × Fin t
abbrev Space (t:ℕ):= EuclideanSpace ℂ (Idx t)
variable {t: ℕ}
def basis (t:ℕ):= (EuclideanSpace.basisFun (Idx t) ℂ).toBasis
theorem dim_space (t:ℕ):Module.finrank ℂ (Space t) = t^2:= by
  rw [Module.finrank_eq_card_basis (basis t)]
  simp [Idx,sq]
def lift (t:ℕ) (x y:ℂ):Space t :=
  ∑ i:Idx t, (x^i.1.val * y^i.2.val) • basis t i
def linePoly (g:Motion) (i:Idx t):ℂ[X]:= X^i.1.val * (C g.u * X+C g.v)^i.2.val
theorem line_degree (g:Motion) (i:Idx t):(linePoly g i).natDegree < 2*t:= by
  have h:(C g.u * X+C g.v).natDegree ≤ 1:= by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_mul_le.trans
      simp
    · simp
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_X_pow,natDegree_pow]
  have:= Nat.mul_le_mul_left i.2.val h
  omega
@[simp] theorem line_eval (g:Motion) (i:Idx t) (x:ℂ) :
    (linePoly g i).eval x = x^i.1.val * (g.act x)^i.2.val:= by
  simp [linePoly,Motion.act]
def col (t:ℕ) (g:Motion) (k:ℕ):Space t :=
  ∑ i:Idx t, (linePoly g i).coeff k • basis t i
theorem expand (g:Motion) (x:ℂ) :
    lift t x (g.act x) = ∑ k ∈ range (2*t), x^k • col t g k:= by
  unfold col lift
  simp_rw [Finset.smul_sum]
  rw [sum_comm (s:=range (2*t))]
  apply sum_congr rfl
  intro i _
  rw [← line_eval,eval_eq_sum_range' (line_degree g i),sum_smul]
  apply sum_congr rfl
  intro k _
  rw [smul_smul,mul_comm]
theorem line_space (A:Space t →ₗ[ℂ] Space t) (g:Motion) :
    ∃ W:Submodule ℂ (Space t), Module.finrank ℂ W ≤ 2*t ∧
      ∀ x:ℂ, direction (A (lift t x (g.act x))) ∈ W:= by
  let S:= (range (2*t)).image (fun k=> A (col t g k))
  let W:= Submodule.span ℂ (S:Set (Space t))
  have hs:S.card ≤ 2*t:= card_image_le.trans (card_range _).le
  refine ⟨W,(finrank_span_finset_le_card _).trans hs,?_⟩
  intro x
  unfold direction
  apply W.smul_mem
  rw [expand,map_sum]
  apply W.sum_mem
  intro k hk
  rw [map_smul]
  exact W.smul_mem _ (Submodule.subset_span (mem_image_of_mem _ hk))
def testPoly (a:Space t →ₗ[ℂ] ℂ) (g:Motion) :=
  ∑ i:Idx t, C (a (basis t i)) * linePoly g i
theorem test_degree (a:Space t →ₗ[ℂ] ℂ) (g:Motion) (ht:0 < t) :
    (testPoly a g).natDegree < 2*t:= by
  apply lt_of_le_of_lt (b:=2*t-1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  have:= line_degree g i
  omega
theorem test_eval (a:Space t →ₗ[ℂ] ℂ) (g:Motion) (x:ℂ) :
    (testPoly a g).eval x = a (lift t x (g.act x)):= by
  simp [testPoly,lift,eval_finsetSum,mul_comm]
theorem identically_zero (a:Space t →ₗ[ℂ] ℂ) (g:Motion)
    {S:Finset ℂ} (h:2*t < S.card) (ht:0 < t)
    (hS : ∀ x ∈ S, a (lift t x (g.act x)) = 0) (z:ℂ):a (lift t z (g.act z)) = 0:= by
  have he:= eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (testPoly a g) S
    (fun x hx=> by rw [test_eval,hS x hx]) ((test_degree a g ht).trans h)
  rw [← test_eval,he,eval_zero]
def series (f:Fin t → ℂ):ℂ[X]:= ∑ i, C (f i) * X^i.val
theorem series_degree (f:Fin t → ℂ):(series f).natDegree ≤ t:= by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,natDegree_X_pow]
  exact i.isLt.le
theorem series_coeff {f:Fin t → ℂ} (h:series f = 0) (i:Fin t):f i = 0:= by
  have hh:= congrArg (fun p:ℂ[X]=> p.coeff i.val) h
  simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
    if_neg (fun e=> hji (Fin.ext e.symm))),if_pos rfl] at hh
  exact hh
def rowPoly (a:Space t →ₗ[ℂ] ℂ) (j:Fin t):ℂ[X] :=
  series (fun i=> a (basis t (i,j)))
def vertical (a:Space t →ₗ[ℂ] ℂ) (x:ℂ):ℂ[X] :=
  series (fun j=> (rowPoly a j).eval x)
theorem vertical_eval (a:Space t →ₗ[ℂ] ℂ) (x y:ℂ) :
    (vertical a x).eval y = a (lift t x y):= by
  simp only [vertical,rowPoly,series,lift,eval_finsetSum,eval_mul,eval_C,eval_pow,
    eval_X,map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
  rw [sum_comm (f:= fun i:Fin t=> fun j:Fin t =>
    x^i.val * y^j.val * a (basis t (i,j)))]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun i _=> by ring
set_option maxHeartbeats 1600000 in
theorem few_lines_through (a:Space t →ₗ[ℂ] ℂ) (ha:a ≠ 0)
    {x y:ℂ} (G:Finset Motion) (hg : ∀ g ∈ G, g.act x = y)
    (hz : ∀ g ∈ G, ∀ z, a (lift t z (g.act z)) = 0):G.card ≤ t:= by
  by_contra! ht
  have hv (z:ℂ) (hzx:z ≠ x):vertical a z = 0:= by
    let f (g:G):= g.val.act z
    have hinj:Function.Injective f:= by
      intro g h he
      exact Subtype.ext (Motion.eq_of_agree hzx he
        ((hg g.val g.property).trans (hg h.val h.property).symm))
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
    · intro g
      rw [vertical_eval]
      exact hz _ g.property z
    · rw [Fintype.card_coe]
      exact lt_of_le_of_lt (series_degree _) ht
  have hr (j:Fin t):rowPoly a j = 0:= by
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
def sectionOf (P:Finset ℂ) (f:ℂ → ℂ) (g:Motion) :=
  P.filter fun x=> g.act x = f x
variable {P G: Finset ℂ} {f: ℂ → ℂ} {g: Motion} {x: ℂ} {t m: ℕ}
@[simp] theorem mem_section {x} : x ∈ sectionOf P f g ↔ x ∈ P ∧ g.act x = f x:= mem_filter
set_option maxHeartbeats 1600000 in
theorem many_good (A:Space t →ₗ[ℂ] Space t)
    (h : ∀ x ∈ G, ‖direction (A (lift t x (f x)))‖ = 1)
    (hsize:8*t ≤ (sectionOf P f g).card)
    (hb:(sectionOf (P \ G) f g).card ≤ 2*t) :
    ((sectionOf P f g).card:ℝ)^2 ≤ 16*t * ∑ a ∈ (sectionOf G f g).offDiag,
      correlation (fun x=> direction (A (lift t x (f x)))) a:= by
  have hh:sectionOf P f g ⊆ sectionOf (P \ G) f g ∪ sectionOf G f g:= by
    intro x hx
    obtain ⟨hx,he⟩:= mem_section.mp hx
    by_cases hg:x ∈ G
    · exact mem_union_right _ (mem_section.mpr ⟨hg,he⟩)
    exact mem_union_left _ (mem_section.mpr ⟨mem_sdiff.mpr ⟨hx,hg⟩,he⟩)
  have hc:= (card_le_card hh).trans (card_union_le ..)
  have hs:((sectionOf P f g).card:ℝ) ≤ 2*(sectionOf G f g).card:= by
    exact_mod_cast (show (sectionOf P f g).card ≤ 2*(sectionOf G f g).card by omega)
  obtain ⟨W,hw,hmem⟩:= line_space A g
  let u (x:ℂ):= direction (A (lift t x (f x)))
  have he (x) (hx:x ∈ sectionOf G f g):u x ∈ W:= by
    unfold u
    rw [← (mem_section.mp hx).2]
    exact hmem x
  have hp:= welch_pairs (sectionOf G f g) u (fun x hx=> h _ (mem_section.mp hx).1)
    W he hw (by omega)
  push_cast at hp
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
  unfold u at hp
  linarith only [hp]
theorem line_sums (U:Finset Motion) (G:Finset ℂ) (f:ℂ → ℂ)
    (w:Segment → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ g ∈ U, ∑ a ∈ (sectionOf G f g).offDiag, w a) ≤ ∑ a ∈ G ×ˢ G, w a:= by
  have hd:(U:Set Motion).PairwiseDisjoint (fun g=> (sectionOf G f g).offDiag):= by
    intro g _ h _ hne
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨hx,hy,hne'⟩:= mem_offDiag.mp ha
    obtain ⟨hx',hy',-⟩:= mem_offDiag.mp ha'
    exact hne (Motion.eq_of_agree hne'
      ((mem_section.mp hx).2.trans (mem_section.mp hx').2.symm)
      ((mem_section.mp hy).2.trans (mem_section.mp hy').2.symm))
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _=> hw a)
  apply biUnion_subset.mpr
  intro g _ a ha
  obtain ⟨hx,hy,-⟩:= mem_offDiag.mp ha
  exact mem_product.mpr ⟨(mem_section.mp hx).1,(mem_section.mp hy).1⟩
set_option maxHeartbeats 1600000 in
theorem bad_sums (U:Finset Motion) (ht:0 < t)
    (a:Space t →ₗ[ℂ] ℂ) (ha:a ≠ 0) (hz : ∀ x ∈ P \ G, a (lift t x (f x)) = 0)
    (hu : ∀ g ∈ U, 2*t < (sectionOf (P \ G) f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, (sectionOf P f g).card ^ 2) ≤ m * (P.card * t):= by
  have hzero (g) (hg:g ∈ U) (z):a (lift t z (g.act z)) = 0:= by
    apply identically_zero a g (hu g hg) ht _ z
    intro y hy
    obtain ⟨hy,he⟩:= mem_section.mp hy
    rw [he]
    exact hz y hy
  have hn : ∑ g ∈ U, (sectionOf P f g).card ≤ P.card*t:= by
    unfold sectionOf
    simp_rw [card_filter]
    rw [sum_comm]
    apply (sum_le_card_nsmul P _ t ?_).trans_eq (smul_eq_mul ..)
    intro x _
    rw [← card_filter]
    exact few_lines_through a ha _ (fun _ h=> (mem_filter.mp h).2)
      (fun _ h=> hzero _ (mem_filter.mp h).1)
  apply le_trans _ (Nat.mul_le_mul_left m hn)
  rw [mul_sum]
  exact sum_le_sum fun g hg=> by rw [sq]; exact Nat.mul_le_mul_right _ (hm g hg)
set_option maxHeartbeats 1600000 in
theorem rich_lines (hp:P.Nonempty) (ht:0 < t) (U:Finset Motion)
    (hu : ∀ g ∈ U, 8*t ≤ (sectionOf P f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, ((sectionOf P f g).card:ℝ)^2) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t):= by
  obtain ⟨A,G,hG,hbad,h₁,h₂⟩:= radial P (fun x=> lift t x (f x))
    (by rw [dim_space]; positivity) hp
  let d (g:Motion):= (sectionOf (P \ G) f g).card ≤ 2*t
  let I:= U.filter d
  let J:= U.filter (fun g=> ¬d g)
  let u (x):= direction (A (lift t x (f x)))
  have hi : ∑ g ∈ I, ((sectionOf P f g).card:ℝ)^2 ≤ 192 * P.card^2 / t:= by
    have hw:= correlation_total G u h₁ h₂
    rw [dim_space,Nat.cast_pow] at hw
    have hle:(G.card:ℝ) ≤ P.card:= Nat.cast_le.mpr (card_le_card hG)
    have ht' : 0 < (t:ℝ):= by exact_mod_cast ht
    calc
      _ ≤ ∑ g ∈ I, 16*t * ∑ a ∈ (sectionOf G f g).offDiag, correlation u a :=
        sum_le_sum fun g h=> many_good A h₁ (hu g (mem_filter.mp h).1) (mem_filter.mp h).2
      _ ≤ 16*t * ((G.card:ℝ) * (12*P.card/(t:ℝ)^2)):= by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((line_sums I G f _ (fun _=> sq_nonneg _)).trans hw) (by positivity)
      _ ≤ _:= by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle
          (by positivity:0 ≤ 12*P.card/(t:ℝ)^2)) (by positivity:0 ≤ 16*(t:ℝ))).trans_eq
        field_simp
        ring
  obtain ⟨a,ha,hker⟩:= Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hbad)
  have hj : ∑ g ∈ J, ((sectionOf P f g).card:ℝ)^2 ≤ m * ((P.card:ℝ)*t):= by
    have hj' : ∑ g ∈ J, (sectionOf P f g).card^2 ≤ m * (P.card*t) :=
      bad_sums (G:=G) J ht a ha (fun x hx=> hker (Submodule.subset_span ⟨x,hx,rfl⟩))
        (fun g h=> lt_of_not_ge (mem_filter.mp h).2) (fun g h=> hm g (mem_filter.mp h).1)
    exact_mod_cast hj'
  rw [← sum_filter_add_sum_filter_not U d]
  exact add_le_add hi hj
def join (f:ℂ → ℂ) (p:Segment):= Motion.ofPair (p,(f p.1,f p.2))
theorem join_hits {p:Segment} (h:p ∈ P.offDiag) (f:ℂ → ℂ) :
    p ∈ (sectionOf P f (join f p)).offDiag:= by
  obtain ⟨hx,hy,hxy⟩:= mem_offDiag.mp h
  exact mem_offDiag.mpr ⟨mem_section.mpr ⟨hx,Motion.first (p,(f p.1,f p.2))⟩,
    mem_section.mpr ⟨hy,Motion.second (z:=(p,(f p.1,f p.2))) (vec_ne_zero h)⟩,hxy⟩
set_option maxHeartbeats 1600000 in
theorem rich_pairs (hp:P.Nonempty) (ht:0 < t)
    (hm : ∀ g, (sectionOf P f g).card ≤ m) :
    (((P.offDiag.filter fun p=> 8*t ≤ (sectionOf P f (join f p)).card).card):ℝ) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t):= by
  let S:= P.offDiag.filter fun p=> 8*t ≤ (sectionOf P f (join f p)).card
  let U:= S.image (join f)
  have hu (g) (hg:g ∈ U):8*t ≤ (sectionOf P f g).card:= by
    obtain ⟨p,hp,rfl⟩:= mem_image.mp hg
    exact (mem_filter.mp hp).2
  apply le_trans _ (rich_lines hp ht U hu (fun g _=> hm g))
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=U) (f:=join f)
    (fun _ h=> mem_image_of_mem _ h),Nat.cast_sum]
  apply sum_le_sum
  intro g _
  have he:S.filter (fun p=> join f p = g) ⊆ (sectionOf P f g).offDiag:= by
    intro p h
    obtain ⟨hp,rfl⟩:= mem_filter.mp h
    exact join_hits (mem_filter.mp hp).1 f
  have hc:= card_le_card he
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
open Motion Spin
variable {P: Finset ℂ} {u a v: ℝ} {x y: ℂ}
variable {g h: Motion} {p: Segment}
open Beck
-- MassMismatch
theorem joined_le (hp:p ∈ P.offDiag) :
    P.filter (Spin.Joined p) ⊆ sectionOf P conj (Beck.join conj p):= by
  have ht:= Beck.join_hits hp (conj:ℂ → ℂ)
  obtain ⟨ha,hb,_⟩:= mem_offDiag.mp ht
  let g:= Beck.join conj p
  have h₁:g.u*p.1+g.v = conj p.1:= (mem_section.mp ha).2
  have h₂:g.u*p.2+g.v = conj p.2:= (mem_section.mp hb).2
  intro x hx
  obtain ⟨hx,t,he⟩:= mem_filter.mp hx
  have he' : x = (t:ℂ)*(p.2-p.1)+p.1:= sub_eq_iff_eq_add.mp he
  apply mem_section.mpr
  refine ⟨hx,?_⟩
  change g.u*x+g.v = conj x
  rw [he',map_add,map_mul,map_sub,Complex.conj_ofReal]
  linear_combination (1-(t:ℂ))*h₁ + t*h₂
theorem section_sq {a:ℂ} (hx:x ∈ sectionOf P conj g)
    (ha:a ∈ sectionOf P conj g) :
    g.u*(x-a)^2 = ((dist x a:ℝ):ℂ)^2:= by
  have h₁:= (mem_section.mp hx).2
  have h₂:= (mem_section.mp ha).2
  unfold act at h₁ h₂
  rw [dist_eq_norm,← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,map_sub]
  linear_combination (x-a)*h₁ - (x-a)*h₂
set_option maxHeartbeats 1600000 in
theorem section_size (P:Finset ℂ) (g:Motion) :
    (sectionOf P conj g).card ≤ 2*distinctDistances P + 2:= by
  let T:= sectionOf P conj g
  obtain he | ⟨a,ha⟩:= T.eq_empty_or_nonempty
  · exact le_trans (le_of_eq (show T.card = 0 by simp [he])) (Nat.zero_le _)
  have he:T.image (fun x=> dist x a) ⊆ insert 0 (distanceSet P):= by
    intro d hd
    obtain ⟨x,hx,rfl⟩:= mem_image.mp hd
    by_cases h:x = a
    · simp [h]
    exact mem_insert_of_mem (mem_distanceSet.mpr
      ⟨x,(mem_section.mp hx).1,a,(mem_section.mp ha).1,h,rfl⟩)
  have ht:((T.image (fun x=> dist x a)).card:ℝ) ≤ (distinctDistances P:ℝ)+1 :=
    by exact_mod_cast (card_le_card he).trans (card_insert_le ..)
  have hs:(T.card:ℝ) ≤ (distinctDistances P+1:ℝ)*2:= by
    refine occupancy ht (by norm_num) fun x hx=> ?_
    have hd:T.filter (fun y=> dist y a = dist x a) ⊆ {x,a+a-x}:= by
      intro y hy
      obtain ⟨hy,he⟩:= mem_filter.mp hy
      rw [mem_insert,mem_singleton]
      by_cases hu:g.u = 0
      · apply Or.inl
        apply (starRingEnd ℂ).injective
        have h₁:= (mem_section.mp hx).2
        have h₂:= (mem_section.mp hy).2
        simp only [act,hu,zero_mul,zero_add] at h₁ h₂
        exact h₂.symm.trans h₁
      have hh:(y-a)^2 = (x-a)^2:= by
        apply mul_left_cancel₀ hu
        rw [section_sq hy ha,section_sq hx ha,he]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
      · exact Or.inl (sub_left_inj.mp h)
      exact Or.inr (by linear_combination h)
    exact_mod_cast (card_le_card hd).trans ((card_insert_le ..).trans (by simp :
      ({a+a-x}:Finset ℂ).card+1 ≤ 2))
  have:T.card ≤ (distinctDistances P+1)*2:= by exact_mod_cast hs
  exact this.trans_eq (by ring)
theorem line_saving (P:Finset ℂ) {b:ℕ} (hb:0 < b) :
    ((P.offDiag.filter fun p=> ¬ LineCap P (8*b) p).card:ℝ) ≤
      192*P.card^2/b + (2*distinctDistances P+2:ℝ)*(P.card*(b:ℝ)):= by
  obtain he | hp:= P.eq_empty_or_nonempty
  · simp [he]
  have hs:= rich_pairs hp hb (section_size P)
  push_cast at hs
  apply le_trans _ hs
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp,h⟩:= mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,(lt_of_not_ge h).le.trans (card_le_card (joined_le hp))⟩
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P: Finset ℂ} {s H: ℝ}
variable {i: Bool} {g h: Motion} {z: Comparison} {A: Finset Comparison}
theorem spin_sum (i:Bool) (ha:A ⊆ All P) :
    ∑ g ∈ A.image (move i), mass i P g ^2 ≤ 2*((All P).card:ℝ):= by
  let H:= (All P).image (move i)
  have hG:A.image (move i) ⊆ H:= image_mono _ ha
  apply (sum_le_sum_of_subset_of_nonneg hG (fun _ _ _=> sq_nonneg _)).trans
  rw [card_eq_sum_card_fiberwise (s:=All P) (t:=H) (f:=move i)
    (fun _ h=> mem_image_of_mem _ h),Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro g hg
  obtain ⟨z,hz,rfl⟩:= mem_image.mp hg
  exact fiber_sq P i (unit_move i hz) (freq_two i hz)
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {u v: ℝ} {y: ℂ}
variable {i: Bool} {g: Motion}
-- SwapBudget
def inverse (i:Bool) (g:Motion) (y:ℂ):= twist i (g.u⁻¹ * (y - g.v))
theorem undo (i:Bool) (hg : ‖g.u‖ = 1) (y:ℂ):inverse i g (send i g y) = y:= by
  have hu:g.u ≠ 0:= norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)
  simp [inverse,send,act,hu]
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
variable {h: Motion}
variable {S: Finset Segment} {M: ℝ}
section Generic
variable {α β: Type*} [DecidableEq β] {T: Finset α} {f: α → β} {d M: ℝ}
-- RegularStamps
def atKey (T:Finset α) (f:α → β) (a:β):= T.filter fun x=> f x = a
theorem count_popular {U:Finset β} (h : ∀ y ∈ U, d ≤ ((atKey T f y).card:ℝ)) :
    U.card*d ≤ (T.card:ℝ):= by
  let S:= T.filter fun x=> f x ∈ U
  have hs : ∀ x ∈ S, f x ∈ U:= fun x hx=> (mem_filter.mp hx).2
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum h).trans
  apply le_trans _ (Nat.cast_le.mpr (card_le_card (show S ⊆ T from filter_subset ..)))
  rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum]
  exact sum_le_sum fun a ha=> Nat.cast_le.mpr (card_le_card fun x hx =>
    mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.symm ▸ ha⟩,
      (mem_filter.mp hx).2⟩)
theorem count_by {I:Finset β} (h : ∀ x ∈ T, f x ∈ I) (hi:(I.card:ℝ) ≤ d)
    (hm:0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → (B.card:ℝ) ≤ M) :
    (T.card:ℝ) ≤ d*M:= by
  have he:T.image f ⊆ I:= by
    intro a ha
    obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
    exact h x hx
  exact occupancy ((Nat.cast_le.mpr (card_le_card he)).trans hi) hm fun x _ =>
    ht _ (filter_subset ..) (fun _ ha _ hb=> (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
end Generic
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Spatial
namespace BSG
variable {α β: Type*} [DecidableEq α] [DecidableEq β]
variable {X: Finset α} {Y: Finset β} {R: Finset (α × β)} {K M: ℝ}
-- LumpCover
def left (R:Finset (α × β)) (X:Finset α) (y:β) :=
  X.filter fun x=> (x,y) ∈ R
def common (R:Finset (α × β)) (Y:Finset β) (p:α × α) :=
  Y.filter fun y=> (p.1,y) ∈ R ∧ (p.2,y) ∈ R
def bad (R:Finset (α × β)) (Y:Finset β) (t:ℝ) (p:α × α) :=
  ((common R Y p).card:ℝ) < t
def faults (R:Finset (α × β)) (X:Finset α) (Y:Finset β) (t:ℝ) :=
  (X ×ˢ X).filter (bad R Y t)
theorem left_sum (hr:R ⊆ X ×ˢ Y) :
    ∑ y ∈ Y, ((left R X y).card:ℝ) = R.card:= by
  have he:(X ×ˢ Y).filter (· ∈ R) = R:= by
    ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h=> hr h
  conv_rhs=> rw [← he]
  simp only [left,card_filter,Nat.cast_sum]
  rw [sum_product_right]
theorem fault_sum {t:ℝ} (R:Finset (α × β)) (X:Finset α) (Y:Finset β) (ht:0 ≤ t) :
    ∑ y ∈ Y, ((faults R (left R X y) Y t).card:ℝ) ≤ (X.card:ℝ)^2*t:= by
  let S:= faults R X Y t
  have he (y:β):faults R (left R X y) Y t =
      S.filter (fun p=> (p.1,y) ∈ R ∧ (p.2,y) ∈ R):= by
    ext p; simp only [faults,S,left,mem_filter,mem_product]; tauto
  have hh:(∑ y ∈ Y, ((faults R (left R X y) Y t).card:ℝ)) =
      ∑ p ∈ S, ((common R Y p).card:ℝ):= by
    simp only [he,common,card_filter,Nat.cast_sum]
    rw [sum_comm]
  rw [hh]
  apply (sum_le_card_nsmul S _ t (fun p hp=> le_of_lt (mem_filter.mp hp).2)).trans
  rw [nsmul_eq_mul]
  have hs:S.card ≤ X.card^2:= (card_filter_le ..).trans_eq (by rw [card_product,sq])
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ht
set_option maxHeartbeats 1600000 in
theorem neighborhood (hm:0 < M) (hk:10 ≤ K)
    (hx:(X.card:ℝ) ≤ M*K) (hy:(Y.card:ℝ) ≤ M*K) (hr:R ⊆ X ×ˢ Y)
    (he:M^2/K ≤ R.card) :
    ∃ U ⊆ X, M/K^3 ≤ U.card ∧ ((faults R U Y (M/K^10)).card:ℝ) ≤ (U.card:ℝ)^2/100:= by
  have hk' : 0 < K:= by linarith
  let t:= M/K^10
  let d:= M/K^3
  have hd:0 < d:= by unfold d; positivity
  have ht:0 < t:= by unfold t; positivity
  let U:= left R X
  let E (y):ℝ:= (faults R (U y) Y t).card
  have hE (y):0 ≤ E y:= Nat.cast_nonneg _
  have hh : ∑ y ∈ Y, (d + 100*E y/d) < ∑ y ∈ Y, ((U y).card:ℝ):= by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_div,← mul_sum]
    apply lt_of_lt_of_le _ (he.trans_eq (left_sum hr).symm)
    calc
      _ ≤ M*K*d + 100*((M*K)^2*t)/d:= by
        have hs:(∑ y ∈ Y, E y) ≤ (M*K)^2*t :=
          (fault_sum R X Y ht.le).trans (by gcongr)
        gcongr
      _ = M^2/K * (1/K+100/K^4):= by unfold d t; field_simp
      _ < M^2/K:= by
        apply mul_lt_of_lt_one_right (by positivity)
        have hh₁:= div_le_div_of_nonneg_left zero_le_one (by norm_num) hk
        have hh₂:= div_le_div_of_nonneg_left (by norm_num:(0:ℝ) ≤ 100)
          (by norm_num) (pow_le_pow_left₀ (by norm_num) hk 4)
        norm_num at hh₁ hh₂ ⊢
        linarith
  obtain ⟨y,hy',h⟩:= exists_lt_of_sum_lt hh
  have h₁:d ≤ ((U y).card:ℝ):= le_trans
    (le_add_of_nonneg_right (by have:= hE y; positivity)) h.le
  refine ⟨U y,filter_subset ..,h₁,?_⟩
  have h₂:100*E y/d ≤ ((U y).card:ℝ):= by linarith
  rw [le_div_iff₀ (by norm_num),mul_comm,sq]
  exact ((div_le_iff₀ hd).mp h₂).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
end BSG
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Spatial
namespace BSG
variable {α β: Type*} [DecidableEq α] [DecidableEq β]
variable {X: Finset α} {Y: Finset β} {R: Finset (α × β)}
def damaged (R:Finset (α × β)) (U:Finset α) (Y:Finset β) (t:ℝ) (x:α) :=
  U.filter fun z=> bad R Y t (x,z)
theorem fault_rows (R:Finset (α × β)) (U:Finset α) (Y:Finset β) (t:ℝ) :
    ∑ x ∈ U, ((damaged R U Y t x).card:ℝ) = (faults R U Y t).card:= by
  simp only [damaged,faults,card_filter,Nat.cast_sum,sum_product]
set_option maxHeartbeats 1600000 in
theorem core {t:ℝ} (hu:((faults R X Y t).card:ℝ) ≤ (X.card:ℝ)^2/100)
    (hx:0 < (X.card:ℝ)) :
    ∃ A ⊆ X, (X.card:ℝ)/2 ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A,
      ∃ Z ⊆ X, (X.card:ℝ)/2 ≤ Z.card ∧
        ∀ z ∈ Z, t ≤ ((common R Y (x,z)).card:ℝ) ∧ t ≤ ((common R Y (y,z)).card:ℝ):= by
  let D:= damaged R X Y t
  let A:= X.filter fun x=> ((D x).card:ℝ) ≤ (X.card:ℝ)/4
  have ha (x) (h:x ∈ A):((D x).card:ℝ) ≤ (X.card:ℝ)/4:= (mem_filter.mp h).2
  refine ⟨A,filter_subset ..,?_,?_⟩
  · have hd:((X\A).card:ℝ)*(X.card/4:ℝ) ≤ (X.card:ℝ)^2/100:= by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans _ ((fault_rows R X Y t).le.trans hu)
      refine le_trans (b:= ∑ x ∈ X\A, ((D x).card:ℝ)) (sum_le_sum fun x h =>
        le_of_not_ge fun he=> (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩)) ?_
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=> Nat.cast_nonneg _)
    have hh:(X.card:ℝ) ≤ ((X\A).card:ℝ)+A.card :=
      by exact_mod_cast (card_le_card_sdiff_add_card (s:=X) (t:=A))
    apply le_of_mul_le_mul_left _ hx
    linarith [mul_le_mul_of_nonneg_left hh hx.le,sq_nonneg (X.card:ℝ)]
  intro x hx y hy
  let B:= D x ∪ D y
  have hh:(X.card:ℝ) ≤ ((X\B).card:ℝ)+(D x).card+(D y).card:= by
    rw [add_assoc]
    exact_mod_cast (card_le_card_sdiff_add_card (s:=X) (t:=B)).trans
      (Nat.add_le_add_left (card_union_le ..) _)
  refine ⟨X\B,sdiff_subset,by linarith [ha x hx,ha y hy],?_⟩
  intro z hz
  obtain ⟨hz,hb⟩:= mem_sdiff.mp hz
  exact ⟨le_of_not_gt fun h=> hb (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)),
    le_of_not_gt fun h=> hb (mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))⟩
end BSG
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {q: ℝ}
-- Heights
def level (q j:ℝ):= exp (j*q/10000)
end Erdos89.Scale
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {κ: Type*} [Fintype κ]
-- ChartDensity
def corner (κ:Type*):(κ → ℤ) →+ (κ → ℝ) :=
  AddMonoidHom.mk' (fun x i=> (x i:ℝ)) (by simp [funext_iff])
end Erdos89.Scale
end
end
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
open Scale
variable {q: ℝ}
-- PlaneBlocked
def spreadF (q:ℝ):= exp (level q 450)
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Filter NumberField
open scoped Classical nonZeroDivisors
namespace Erdos89
-- Integral
def direct (u v:ℂ) (x:ℂ):= u*x + v
end Erdos89
end
end
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {E: Finset ℂ} {r F: ℝ} {n: ℕ}
variable {i: Bool} {A: Finset Comparison}
variable {M: ℝ}
open Scale
-- SpreadResult
def LowOn (E:Finset ℂ) (n:ℕ) (F M:ℝ) :=
  ∀ U ⊆ E, ∀ (A:Finset Comparison) (B:ℕ), A ⊆ All U →
    (∀ r ∈ A, LineCap U B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i U (move i r):ℝ) ≤ √n * F^50) →
    (A.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3
open Filter
def fieldSpread (n:ℕ):= spreadF (W n / 100)
end Erdos89.Spatial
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
def scale (P:Finset ℂ) (C:ℝ):= C * L P.card * P.card^3
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P: Finset ℂ} {C H: ℝ} {z: Comparison} {A: Finset Comparison}
structure Regular (P:Finset ℂ) (C H:ℝ):Prop where
  sparse:SparseCount C
  pos:0 ≤ C
  nonempty:0 < P.card
  size:2 ≤ H
structure Good (P:Finset ℂ) (H:ℝ) (A:Finset Comparison):Prop where
  all:A ⊆ Motion.all P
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
theorem retain {β:Type*} {F:Finset β} {d:ℝ} (p:β → Prop)
    (h : ∀ B ⊆ F, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p z) ∧ (F.card:ℝ) ≤ B.card + d:= by
  refine ⟨F.filter p,filter_subset ..,fun _ hz=> (mem_filter.mp hz).2,?_⟩
  have hs:= h (F.filter fun z=> ¬p z) (filter_subset ..) fun _ hz=> (mem_filter.mp hz).2
  have he:= congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_filter_add_card_filter_not (s:=F) p)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add le_rfl hs)
theorem retain_image {β γ:Type*} [DecidableEq γ] {F:Finset β} {d:ℝ}
    {φ:β → γ} (hi:Function.Injective φ) (p:γ → Prop)
    (h : ∀ B ⊆ F.image φ, (∀ z ∈ B, ¬p z) → (B.card:ℝ) ≤ d) :
    ∃ B ⊆ F, (∀ z ∈ B, p (φ z)) ∧ (F.card:ℝ) ≤ B.card + d:= by
  apply retain
  intro B hb hp
  rw [← card_image_of_injective B hi]
  apply h _ (image_mono _ hb)
  intro z hz
  obtain ⟨y,hy,rfl⟩:= mem_image.mp hz
  exact hp _ hy
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P: Finset ℂ} {H: ℝ} {A: Finset Comparison}
structure Both (P:Finset ℂ) (H:ℝ) (A:Finset Comparison):Prop where
  direct:Good P H A
  other:Good P H (A.image opposite)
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
inductive Tiled:Finset Segment → ℝ → Prop where
  | rect (U V:Finset ℂ):Tiled (U ×ˢ V) 1
  | empty:Tiled ∅ 0
  | join {D E:Finset Segment} {x y:ℝ} :
      Tiled D x → Tiled E y → Disjoint D E → Tiled (D ∪ E) (x+y)
  | mono {D:Finset Segment} {x y:ℝ} : Tiled D x → x ≤ y → Tiled D y
variable {K W d: ℝ}
def Many (P:Finset ℂ) (H d:ℝ) (D E:Finset Segment) :=
  ∃ A:Finset Comparison, Both P H A ∧ (∀ z ∈ A, z.1 ∈ D) ∧
    (∀ z ∈ A, z.2 ∈ E) ∧ d < A.card
def RectLaw (P:Finset ℂ) (H K W d:ℝ):Prop :=
  ∀ D ⊆ P ×ˢ P, Tiled D K → (P.card:ℝ)^2 ≤ W * D.card → Many P H d D D
end Erdos89.Local
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Local
open Motion
variable {P: Finset ℂ} {C H B: ℝ} {p: Segment} {z: Comparison} {D: Finset Segment} {A: Finset Comparison} {α: Type*} [DecidableEq α]
variable {K W d: ℝ}
theorem Regular.trim (r:Regular P C H) (ha:A ⊆ Motion.all P) :
    ∃ B ⊆ A, Both P H B ∧ (A.card:ℝ) ≤ B.card + 128*C*P.card^3*log H:= by
  obtain ⟨F,hf,hf',hf''⟩:= retain (F:=A) (fun z=> Middle P H (ofPair z))
    (d:=64*C*P.card^3*log H) fun _ h=> r.sparse.outside r.pos r.size (h.trans ha)
  obtain ⟨B,hb,hb',hb''⟩:= retain_image (F:=F) opposite_injective
    (fun z=> Middle P H (ofPair z)) (d:=64*C*P.card^3*log H)
    (fun _ h=> r.sparse.outside r.pos r.size
      (fun _ hz=> by obtain ⟨z,hz',rfl⟩:= mem_image.mp (h hz); exact opposite_mem (ha (hf hz'))))
  refine ⟨B,hb.trans hf,⟨⟨(hb.trans hf).trans ha,fun _ h=> hf' _ (hb h)⟩,?_⟩,
    by linarith only [hf'',hb'']⟩
  constructor <;> intro z hz <;> obtain ⟨t,ht,rfl⟩:= mem_image.mp hz
  · exact opposite_mem (ha (hf (hb ht)))
  · exact hb' _ ht
def Inner (P:Finset ℂ) (D:Finset Segment):= D ∩ P.offDiag
theorem many_of_bound (r:Regular P C H)
    (h:d + 128*C*P.card^3*log H < (comparisons (Inner P D) lengthOf).card) :
    Many P H d D D:= by
  obtain ⟨A,ha,hb,hs⟩:= r.trim (comparisons_mono (inter_subset_right (s₁:=D) (s₂:=P.offDiag)) _)
  exact ⟨A,hb,fun _ hz=> (mem_inter.mp (mem_comparisons.mp (ha hz)).1).1,
    fun _ hz=> (mem_inter.mp (mem_comparisons.mp (ha hz)).2.1).1,by unfold Inner at h; linarith⟩
theorem card_inner (hs:D ⊆ P ×ˢ P) :
    (D.card:ℝ) ≤ (Inner P D).card + P.card:= by
  have hh:D \ P.offDiag ⊆ P.diag:= by
    intro p hp
    obtain ⟨hp,hn⟩:= mem_sdiff.mp hp
    obtain ⟨hx,hy⟩:= mem_product.mp (hs hp)
    exact mem_diag.mpr ⟨hx,by_contra fun he=> hn (mem_offDiag.mpr ⟨hx,hy,he⟩)⟩
  have h:= card_le_card hh
  rw [diag_card] at h
  unfold Inner
  have he:= card_sdiff_add_card_inter D P.offDiag
  exact_mod_cast (show D.card ≤ (D ∩ P.offDiag).card + P.card by omega)
set_option maxHeartbeats 1600000 in
theorem rectangle_cs (hn:0 < P.card) (hp:ratio P ≤ 1)
    (hs:D ⊆ P ×ˢ P) (hw:0 ≤ W)
    (ha:(P.card:ℝ)^2 ≤ W * D.card) (hb:2*W ≤ P.card) :
    (P.card:ℝ)^3 * √(L P.card) ≤ 4*W^2*(comparisons (Inner P D) lengthOf).card:= by
  have h₀:(P.card:ℝ)^2 ≤ 2*W*(Inner P D).card:= by
    linarith only [ha,mul_le_mul_of_nonneg_left (card_inner hs) hw,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) P.card)]
  have h₁:= comparisons_cs (S:=Inner P D) (f:=lengthOf) (B:=distanceSet P)
    fun p h=> mem_image_of_mem _ (mem_inter.mp h).2
  have h₂:((Inner P D).card:ℝ)^2 ≤
      distinctDistances P * (comparisons (Inner P D) lengthOf).card:= by exact_mod_cast h₁
  unfold ratio at hp
  rw [div_le_iff₀ (by positivity),one_mul] at hp
  have h₃:= mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h₀ 2) (sqrt_nonneg (L P.card))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn:(0:ℝ) < P.card)
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (by positivity:0 ≤ W^2*√(L P.card)),
    mul_le_mul_of_nonneg_right hp
      (by positivity:0 ≤ W^2*(comparisons (Inner P D) lengthOf).card)]
theorem Regular.first (r:Regular P C H) (hp:ratio P ≤ 1)
    (hw:0 ≤ W) (hb:2*W ≤ P.card)
    (he:4*W^2*(d+128*C*P.card^3*log H) < (P.card:ℝ)^3 * √(L P.card)) :
    RectLaw P H K W d:= by
  intro D hs _ ha
  apply many_of_bound r
  exact lt_of_mul_lt_mul_left (he.trans_le (rectangle_cs r.nonempty hp hs hw ha hb)) (by positivity)
end Erdos89.Local
end
end
section
noncomputable section
open Finset NumberField IsDedekindDomain
open scoped Classical
namespace Erdos89.Lattice
variable {K: Type} [Field K] [NumberField K]
-- SmallReps
abbrev Place (K:Type) [Field K] [NumberField K]:= HeightOneSpectrum (𝓞 K)
end Erdos89.Lattice
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {v: Place 𝕜} {x y: 𝕜}
-- LocalDigits
abbrev val (v:Place 𝕜):= v.valuation 𝕜
abbrev O (v:Place 𝕜):= (val v).valuationSubring
abbrev Res (v:Place 𝕜):= IsLocalRing.ResidueField (O v)
theorem integer (v:Place 𝕜) (x:𝓞 𝕜):val v (algebraMap _ 𝕜 x) ≤ 1 :=
  (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)
def inc (v:Place 𝕜):𝓞 𝕜 →+* O v :=
  (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x=> integer v x)
theorem residue_eq {a b:O v} :
    IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ val v ((a:𝕜)-b) < 1:= by
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
  rfl
def reduce (v:Place 𝕜):(𝓞 𝕜 ⧸ v.asIdeal) →+* Res v :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue (O v)).comp (inc v)) (by
    intro a ha
    rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
      Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
    exact (v.valuation_lt_one_iff_mem a).mpr ha)
theorem onto (v:Place 𝕜):Function.Surjective (reduce v):= by
  intro r
  obtain ⟨a,rfl⟩:= IsLocalRing.residue_surjective r
  have ha:val v a ≤ 1:= a.property
  obtain ⟨x,hx⟩:= v.exists_valuation_sub_lt_of_integer ha 1
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  change IsLocalRing.residue _ (inc v x) = IsLocalRing.residue _ a
  rw [residue_eq]
  exact hx
theorem card_res (v:Place 𝕜):Nat.card (Res v) = Ideal.absNorm v.asIdeal:= by
  let _:v.asIdeal.IsMaximal:= v.isMaximal
  let _:= Ideal.Quotient.field v.asIdeal
  exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective, onto v⟩).symm
instance resFinite (v:Place 𝕜):Finite (Res v) :=
  Nat.finite_of_card_ne_zero (by rw [card_res]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
abbrev prime (v:Place 𝕜):= ringChar (Res v)
theorem natPrime (v:Place 𝕜):Nat.Prime (prime v) :=
  CharP.char_is_prime (Res v) _
def red (v:Place 𝕜) (x:𝕜):Res v :=
  if h:val v x ≤ 1 then IsLocalRing.residue _ (⟨x,h⟩ : O v) else 0
theorem red_eq (hx:val v x ≤ 1) :
    red v x = IsLocalRing.residue _ (⟨x,hx⟩ : O v):= dif_pos hx
theorem red_zero_iff (hx:val v x ≤ 1):red v x = 0 ↔ val v x < 1:= by
  rw [red_eq hx,IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
theorem red_ne (hx:val v x = 1):red v x ≠ 0 :=
  mt (red_zero_iff hx.le).mp hx.not_lt
theorem red_iff (hx:val v x ≤ 1) (hy:val v y ≤ 1) :
    red v x = red v y ↔ val v (x-y) < 1:= by
  rw [red_eq hx,red_eq hy,residue_eq]
theorem red_add (hx:val v x ≤ 1) (hy:val v y ≤ 1) :
    red v (x+y) = red v x + red v y:= by
  rw [red_eq ((Valuation.map_add _ _ _).trans (max_le hx hy)),red_eq hx,red_eq hy,← map_add]
  rfl
theorem red_mul (hx:val v x ≤ 1) (hy:val v y ≤ 1) :
    red v (x*y) = red v x * red v y:= by
  rw [red_eq (show val v (x*y) ≤ 1 by rw [map_mul]; exact mul_le_one₀ hx zero_le hy),
      red_eq hx,red_eq hy]
  exact map_mul (IsLocalRing.residue (O v)) (⟨x,hx⟩ : O v) (⟨y,hy⟩ : O v)
@[simp] theorem red_one (v:Place 𝕜):red v 1 = 1:= by
  rw [red_eq (map_one (val v)).le]
  exact map_one (IsLocalRing.residue (O v))
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {x y u: 𝕜}
open Spin
variable {P: Finset ℂ} {F: StableField} {b o: Bool} {x y: ℂ} {z: Comparison} {g: Motion}
-- PairReading
structure Axis (P:Finset ℂ) (F:StableField) (b:Bool) where
  atPt:ℂ → F.K
  ratio:ℂ
  nz:ratio ≠ 0
  sub : ∀ x ∈ P, ∀ y ∈ P, ((atPt x - atPt y:F.K):ℂ) = ratio * twist b (x-y)
def asField (F:StableField) (z:ℂ):F.K:= if h:z ∈ F.K then ⟨z,h⟩ else 0
theorem asField_coe (h:x ∈ F.K):((asField F x:F.K):ℂ) = x:= by
  rw [asField,dif_pos h]
theorem twist_mul (b:Bool) (x y:ℂ):twist b (x*y) = twist b x * twist b y:= by
  cases b <;> simp [twist]
def side (o b:Bool):= if o then !b else b
theorem twist_xor (b o:Bool) (x:ℂ):twist (side o b) (twist o x) = twist b x:= by
  cases b <;> cases o <;> simp [twist,side]
namespace Axis
variable (X: Axis P F b) (Y: Axis P F (side o b))
theorem inj:Set.InjOn X.atPt P:= by
  intro x hx y hy he
  have h:= X.sub x hx y hy
  rw [he,sub_self] at h
  have hh:twist b (x-y) = 0:= (mul_eq_zero.mp h.symm).resolve_left X.nz
  exact sub_eq_zero.mp ((twist_iso b).injective (hh.trans (by cases b <;> simp [twist])))
def delta (s:Segment):= X.atPt s.2 - X.atPt s.1
theorem delta_ne {s:Segment} (hs:s ∈ P.offDiag):X.delta s ≠ 0 :=
  sub_ne_zero.mpr (X.inj.ne (mem_offDiag.mp hs).2.1 (mem_offDiag.mp hs).1
    (mem_offDiag.mp hs).2.2.symm)
def factor (g:Motion):ℂ:= Y.ratio / X.ratio * twist (side o b) g.u
theorem scale_eq (hx:x ∈ dom o P g) (hy:y ∈ dom o P g) :
    ((Y.atPt (send o g x) - Y.atPt (send o g y):F.K):ℂ) =
    X.factor Y g * ((X.atPt x - X.atPt y:F.K):ℂ):= by
  rw [Y.sub _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2,
    X.sub _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1]
  unfold send Motion.act factor
  rw [add_sub_add_right_eq_sub,← mul_sub,← twist_sub,twist_mul,twist_xor]
  field_simp [X.nz]
theorem valid (hg:2 ≤ Spin.freq o P g):X.factor Y g ∈ F.K:= by
  obtain ⟨x,hx,y,hy,hne⟩:= one_lt_card.mp hg
  have h:= X.scale_eq Y hx hy
  have hx':= (mem_filter.mp hx).1
  have hy':= (mem_filter.mp hy).1
  have hn:((X.atPt x - X.atPt y:F.K):ℂ) ≠ 0:= by
    exact_mod_cast (sub_ne_zero.mpr (X.inj.ne hx' hy' hne))
  rw [← (div_eq_iff hn).mpr h]
  exact F.K.div_mem (Subtype.property _) (Subtype.property _)
def slope (g:Motion):F.K:= asField F (X.factor Y g)
theorem slope_coe (hg:2 ≤ Spin.freq o P g):(X.slope Y g:ℂ) = X.factor Y g :=
  asField_coe (X.valid Y hg)
theorem scale (hg:2 ≤ Spin.freq o P g) (hx:x ∈ dom o P g) (hy:y ∈ dom o P g) :
    Y.atPt (send o g x) - Y.atPt (send o g y) = X.slope Y g * (X.atPt x - X.atPt y):= by
  apply Subtype.ext
  change ((Y.atPt _ - Y.atPt _:F.K):ℂ) = (X.slope Y g:ℂ) * ((X.atPt x - X.atPt y:F.K):ℂ)
  rw [X.slope_coe Y hg,X.scale_eq Y hx hy]
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {u: 𝕜}
open Spin
variable {P: Finset ℂ} {F: StableField} {b o: Bool} {z: Comparison} {g: Motion}
namespace Axis
variable (X: Axis P F b) (Y: Axis P F (side o b))
theorem moved (hz:z ∈ all P) :
    Y.delta z.2 = X.slope Y (move o z) * X.delta z.1:= by
  have h:= X.scale Y (freq_two o hz) (snd_mem o hz) (fst_mem o hz)
  rw [send_snd o hz,send_fst] at h
  exact h
theorem prod_factor (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1) :
    X.factor Y g * X'.factor Y' g = Y.ratio/X.ratio * (Y'.ratio/X'.ratio):= by
  have he:side o (!b) = !(side o b):= by cases b <;> cases o <;> rfl
  have hh:twist (side o b) g.u * twist (side o (!b)) g.u = 1:= by
    rw [he,twist_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,twist_norm,hg]
    norm_num
  unfold factor
  rw [mul_mul_mul_comm,hh,mul_one]
theorem prod_slope (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1)
    (hg' : 2 ≤ Spin.freq o P g) :
    ((X.slope Y g * X'.slope Y' g:F.K):ℂ) = Y.ratio/X.ratio * (Y'.ratio/X'.ratio):= by
  change (X.slope Y g:ℂ) * (X'.slope Y' g:ℂ) = _
  rw [X.slope_coe Y hg',X'.slope_coe Y' hg',X.prod_factor Y X' Y' hg]
variable (Y: Axis P F b)
abbrev coeff:= X.slope (o:= false) Y
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {x: 𝕜}
open Spin
variable {P U: Finset ℂ} {F: StableField} {b: Bool} {x: ℂ} {p: Place F.K}
variable {K: ℝ}
namespace Axis
variable (X: Axis P F b)
def residue (p:Place F.K) (x:ℂ):= red p (X.atPt x)
def inside (p:Place F.K) (U:Finset ℂ):= ∀ x ∈ U, val p (X.atPt x) ≤ 1
end Axis
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
open Spin
variable {P U: Finset ℂ} {F: StableField} {b: Bool} {p: Place F.K}
namespace Axis
-- EveryPlace
theorem inside.unit {X:Axis P F b} (h:X.inside p U) {s:Segment}
    (ha:s.1 ∈ U) (hb:s.2 ∈ U) (he:X.residue p s.1 ≠ X.residue p s.2) :
    val p (X.delta s) = 1:= by
  apply le_antisymm ((Valuation.map_sub _ _ _).trans (max_le (h _ hb) (h _ ha)))
  exact le_of_not_gt fun hc=> he (((red_iff (h _ hb) (h _ ha)).mpr hc).symm)
end Axis
end Erdos89.FinitePlace
end
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜] {x: 𝕜}
open Spin
variable {P U: Finset ℂ} {F: StableField} {b o: Bool} {x: ℂ} {z: Comparison} {p: Place F.K}
variable {K: ℝ}
abbrev Pair (P:Finset ℂ) (F:StableField):= (b:Bool) → Axis P F b
namespace Pair
variable (X: Pair P F)
def product (p:Place F.K) (s:Segment) :=
  val p ((X false).delta s) * val p ((X true).delta s)
theorem both (p:Place F.K) (b:Bool) (s:Segment) :
    product X p s = val p ((X b).delta s) * val p ((X (!b)).delta s):= by
  cases b
  · rfl
  · exact mul_comm _ _
theorem product_eq (p:Place F.K) (hz:z ∈ all P) :
    product X p z.1 = product X p z.2:= by
  have hp:(X false).coeff (X false) (ofPair z) * (X true).coeff (X true) (ofPair z) = 1:= by
    apply Subtype.ext
    have hh:= (X false).prod_slope (o:= false) (X false) (X true) (X true)
      (unit_move _ hz) (freq_two _ hz)
    have hr (b):= div_self (X b).nz
    exact hh.trans (by rw [hr,hr,one_mul];rfl)
  have hs (b):(X b).delta z.2 = (X b).coeff (X b) (ofPair z) * (X b).delta z.1 :=
    (X b).moved (o:= false) (X b) hz
  unfold product
  rw [← map_mul,← map_mul,hs,hs,mul_mul_mul_comm,hp,one_mul]
def common (p:Place F.K) (S:Finset ℂ) :=
  S.filter fun x=> ∀ b, val p ((X b).atPt x) ≤ 1
variable {X}
theorem common_iff:x ∈ common X p U ↔ x ∈ U ∧ ∀ b, val p ((X b).atPt x) ≤ 1 :=
  mem_filter
theorem within (h:U ⊆ common X p P) (b:Bool):(X b).inside p U :=
  fun _ hx=> (common_iff.mp (h hx)).2 b
end Pair
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
open Erdos89.Lattice Motion Local
variable {i: ℕ}
open Spin
variable {P: Finset ℂ} {F: StableField} {b: Bool}
variable {α: Type*} [DecidableEq α] {I: Finset α} {K: ℝ}
variable {J: ℝ}
variable {ps: α → Place F.K} {axes: α → Pair P F}
-- NormalizePlaces
structure Normalized (P S:Finset ℂ) (I:Finset α) (ps:α → Place F.K)
    (axes:α → Pair P F) (J:ℝ):Prop where
  sub:S ⊆ P
  bounded : ∀ i ∈ I, S ⊆ Pair.common (axes i) (ps i) P
  diffuse : ∀ i ∈ I, ∀ b t, Erdos89.freq S ((axes i b).residue (ps i)) t * J < P.card
theorem Normalized.mono {S S' : Finset ℂ} (h:Normalized P S I ps axes J) (hs:S' ⊆ S) :
    Normalized P S' I ps axes J where
  sub:= hs.trans h.sub
  bounded i hi:= hs.trans (h.bounded i hi)
  diffuse i hi b t:= by
    by_cases hj:0 ≤ J
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) hj) (h.diffuse i hi b t)
    · have hh:= h.diffuse i hi b t
      rcases P.eq_empty_or_nonempty with hp|hp
      · have he:S = ∅:= by simpa [hp] using h.sub
        simp [he,hp,Erdos89.freq] at hh
      · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hj))
          (Nat.cast_pos.mpr (card_pos.mpr hp))
end Erdos89.FinitePlace
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
open Spatial.BSG
variable {G: Type*} [Group G] [DecidableEq G] {A B D S: Finset G} {x y z: G} {K M t: ℝ} {R: Finset (G × G)}
-- CorrGroup
def quotKey (p:G × G):= p.1 / p.2
def report (x y:G) (p:(_:G) × G × G):(G × G) × G × G :=
  ((x/p.2.1,p.1/p.2.1),(p.1/p.2.2,y/p.2.2))
def balance (p:(G × G) × G × G):G:= p.1.1 / p.1.2 * (p.2.1 / p.2.2)
def four (D:Finset G):= (D ×ˢ D) ×ˢ D ×ˢ D
omit [DecidableEq G] in
theorem report_inj (x y:G):Function.Injective (report x y):= by
  rintro ⟨z,a,b⟩ ⟨w,c,d⟩ h
  obtain ⟨e,f⟩:= Prod.mk.inj h
  obtain ⟨ha,hz⟩:= Prod.mk.inj e
  obtain ⟨_,hb⟩:= Prod.mk.inj f
  have ea:a = c:= div_right_inj.mp ha
  have eb:b = d:= div_right_inj.mp hb
  subst c d
  have ew:z = w:= div_left_inj.mp hz
  subst w; rfl
set_option maxHeartbeats 1600000 in
theorem walk_count {R:Finset (G × G)} {x y:G} {t:ℝ} (ht:0 ≤ t)
    (hd:R.image quotKey ⊆ D)
    (hc : ∀ z ∈ A, t ≤ ((common R B (x,z)).card:ℝ) ∧ t ≤ ((common R B (y,z)).card:ℝ)) :
    A.card*t^2 ≤ ((atKey (four D) balance (x/y)).card:ℝ):= by
  let S:= A.sigma fun z=> common R B (x,z) ×ˢ common R B (y,z)
  have hs:A.card*t^2 ≤ (S.card:ℝ):= by
    rw [← nsmul_eq_mul,← sum_const,show S = _ from rfl,card_sigma,Nat.cast_sum]
    refine sum_le_sum fun z hz=> ?_
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (hc z hz).1 (hc z hz).2 ht (Nat.cast_nonneg _)
  apply hs.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (report x y) _ (report_inj x y).injOn
  rintro ⟨z,a,b⟩ hp
  have hh:= mem_product.mp (mem_sigma.mp hp).2
  obtain ⟨h₁,h₂⟩:= (mem_filter.mp hh.1).2
  obtain ⟨h₃,h₄⟩:= (mem_filter.mp hh.2).2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨hd (mem_image_of_mem quotKey h₁),hd (mem_image_of_mem quotKey h₂)⟩,mem_product.mpr
    ⟨hd (mem_image_of_mem quotKey h₄),hd (mem_image_of_mem quotKey h₃)⟩⟩,?_⟩
  simp only [balance,report]
  simp [div_eq_mul_inv,mul_assoc]
set_option maxHeartbeats 1600000 in
theorem extract {R:Finset (G × G)} (hm:0 < M) (hk:10 ≤ K)
    (ha:(A.card:ℝ) ≤ M*K) (hb:(B.card:ℝ) ≤ M*K) (hr:R ⊆ A ×ˢ B)
    (he:M^2/K ≤ R.card) (hd:((R.image quotKey).card:ℝ) ≤ M*K) :
    ∃ S ⊆ A, M/K^4 ≤ S.card ∧ ((S/S).card:ℝ) ≤ M*K^28:= by
  have hk' : 0 < K:= by linarith
  obtain ⟨U,hu,hu',hc⟩:= neighborhood hm hk ha hb hr he
  obtain ⟨S,hs,h₁,h₂⟩:= core hc (lt_of_lt_of_le (by positivity) hu')
  have hh:M/K^4 ≤ (U.card:ℝ)/2:= by
    apply le_trans _ (div_le_div_of_nonneg_right hu' (by norm_num:(0:ℝ) ≤ 2))
    field_simp; linarith
  refine ⟨S,hs.trans hu,hh.trans h₁,?_⟩
  let D:= R.image quotKey
  have ht:(S/S).card*(M/K^4*(M/K^10)^2) ≤ ((four D).card:ℝ):= by
    apply count_popular (f:=balance)
    intro d h
    obtain ⟨x,hx,y,hy,rfl⟩:= mem_div.mp h
    obtain ⟨Z,_,hz,hz'⟩:= h₂ x hx y hy
    exact (mul_le_mul_of_nonneg_right (hh.trans hz) (sq_nonneg _)).trans
      (walk_count (by positivity) Subset.rfl hz')
  apply le_of_mul_le_mul_right _ (show 0 < M/K^4*(M/K^10)^2 by positivity)
  apply ht.trans
  simp only [four,card_product,Nat.cast_mul]
  calc
    _ ≤ M*K*(M*K)*(M*K*(M*K)):= by unfold D; gcongr
    _ = _:= by field_simp
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
open Spatial.BSG
variable {G: Type*} [Group G] [DecidableEq G] {A B S: Finset G} {x y z: G} {K t: ℝ}
def starters (A:Finset G) (x:G):= A.filter fun z=> z*x ∈ A
def overlap (A:Finset G) (x:G):= ((starters A x).card:ℝ)
theorem overlap_le (A:Finset G) (x:G):overlap A x ≤ A.card :=
  Nat.cast_le.mpr (card_filter_le ..)
theorem overlap_flip (A:Finset G) (x:G):overlap A x ≤ overlap A x⁻¹:= by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (· * x) _ (mul_left_injective _).injOn
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).2,by simpa using (mem_filter.mp hy).1⟩
set_option maxHeartbeats 1600000 in
theorem overlap_energy (A:Finset G) :
    (A.card:ℝ)^4 ≤ (A/A).card * ∑ x ∈ A, ∑ y ∈ A, overlap A (x⁻¹*y):= by
  have h:= comparisons_cs (S:= A ×ˢ A) (f:= quotKey) (B:= A / A) fun p hp =>
    mem_div.mpr ⟨_,(mem_product.mp hp).1,_,(mem_product.mp hp).2,rfl⟩
  let T:= A.sigma fun x=> A.sigma fun y=> starters A (x⁻¹*y)
  have he:(comparisons (A ×ˢ A) quotKey).card ≤ T.card:= by
    let f:= fun p:(G × G) × G × G =>
      (⟨p.1.1,⟨p.2.1,p.1.2⟩⟩ : (_:G) × (_:G) × G)
    have h₁ : ∀ p ∈ comparisons (A ×ˢ A) quotKey,
        p.1.2 * (p.1.1⁻¹*p.2.1) = p.2.2:= by
      rintro ⟨⟨a,b⟩,c,d⟩ hp
      have h₂:a/b = c/d:= (mem_comparisons.mp hp).2.2
      have h₃:c = (a/b)*d:= by rw [h₂]; simp
      change b*(a⁻¹*c) = d
      rw [h₃]
      simp [div_eq_mul_inv,← mul_assoc]
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨ha,hb,_⟩:= mem_comparisons.mp hp
      exact mem_sigma.mpr ⟨(mem_product.mp ha).1,mem_sigma.mpr ⟨(mem_product.mp hb).1,
        mem_filter.mpr ⟨(mem_product.mp ha).2,(h₁ p hp).symm ▸ (mem_product.mp hb).2⟩⟩⟩
    · rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨x,y⟩,u,v⟩ hq he
      simp [f] at he
      obtain ⟨rfl,rfl,rfl⟩:= he
      exact Prod.ext rfl (Prod.ext rfl ((h₁ _ hp).symm.trans (h₁ _ hq)))
  have hc:= Nat.cast_le (α:= ℝ) |>.mpr (h.trans (Nat.mul_le_mul_left _ he))
  simp only [T,card_sigma,card_product,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow] at hc
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq (A.card:ℝ)]
  exact hc
set_option maxHeartbeats 1600000 in
theorem many_starters (hp:0 < (A.card:ℝ)) (hk:2 ≤ K)
    (hd:((A/A).card:ℝ) ≤ A.card*K) :
    ∃ x ∈ A, (A.card:ℝ) / K^2 ≤
      ((A.filter fun y=> (A.card:ℝ) / K^2 ≤ overlap A (x⁻¹*y)).card:ℝ):= by
  let t:= (A.card:ℝ) / K^2
  have ht:0 < t:= by unfold t; positivity
  have hn (x:G):0 ≤ ∑ y ∈ A, overlap A (x⁻¹*y) :=
    sum_nonneg fun _ _=> Nat.cast_nonneg _
  have hr : ∃ x ∈ A, 2*A.card*t ≤ ∑ y ∈ A, overlap A (x⁻¹*y):= by
    by_contra! h
    have hs:= sum_lt_sum_of_nonempty (card_pos.mp (Nat.cast_pos.mp hp)) h
    rw [sum_const,nsmul_eq_mul] at hs
    have h₁:= (overlap_energy A).trans (mul_le_mul_of_nonneg_right hd
      (sum_nonneg fun x _=> hn x))
    have hk' : 0 < K:= by linarith
    apply (h₁.trans_lt (mul_lt_mul_of_pos_left hs (by positivity))).not_ge
    unfold t
    field_simp
    linarith
  obtain ⟨x,hx,he⟩:= hr
  refine ⟨x,hx,?_⟩
  let p:= fun y=> t ≤ overlap A (x⁻¹*y)
  rw [← sum_filter_add_sum_filter_not A p] at he
  have h₁:= sum_le_card_nsmul (A.filter p) (fun y=> overlap A (x⁻¹*y)) A.card
    (fun y _=> overlap_le _ _)
  have h₂:= sum_le_card_nsmul (A.filter (fun y=> ¬p y)) (fun y=> overlap A (x⁻¹*y)) t
    (fun _ hy=> le_of_not_ge (mem_filter.mp hy).2)
  rw [nsmul_eq_mul] at h₁ h₂
  change t ≤ ((A.filter p).card:ℝ)
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le A (fun y=> ¬p y))) ht.le]
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
open Spatial.BSG
variable {G: Type*} [Group G] [DecidableEq G] {A B H S: Finset G} {x y: G} {n: ℕ} {K t: ℝ} {R: Finset (G × G)}
def popular (A:Finset G) (t:ℝ):= (A⁻¹*A).filter fun g=> t ≤ overlap A g
theorem popular_symm (hx:x ∈ popular A t):x⁻¹ ∈ popular A t:= by
  obtain ⟨hx,he⟩:= mem_filter.mp hx
  refine mem_filter.mpr ⟨?_,he.trans (overlap_flip _ _)⟩
  obtain ⟨a,ha,b,hb,rfl⟩:= mem_mul.mp hx
  obtain ⟨a,ha',rfl⟩:= mem_inv.mp ha
  rw [mul_inv_rev,inv_inv]
  exact mul_mem_mul (inv_mem_inv hb) ha'
theorem popular_one (hp:A.Nonempty) (ht:t ≤ A.card):1 ∈ popular A t:= by
  obtain ⟨a,ha⟩:= hp
  exact mem_filter.mpr ⟨mem_mul.mpr ⟨_,inv_mem_inv ha,_,ha,inv_mul_cancel _⟩,
    by simpa [overlap,starters] using ht⟩
theorem popular_mul (A B:Finset G) (t:ℝ) :
    ((B*popular A t*A⁻¹).card:ℝ) * t ≤ (B*A⁻¹).card * (A/A).card:= by
  rw [← Nat.cast_mul,← card_product]
  apply count_popular (f:= fun p=> p.1*p.2)
  intro g hg
  obtain ⟨b,hb,y,hy,rfl⟩:= mem_mul.mp hg
  obtain ⟨c,hc,x,hx,rfl⟩:= mem_mul.mp hb
  obtain ⟨d,hd,rfl⟩:= mem_inv.mp hy
  apply (mem_filter.mp hx).2.trans
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun a=> (c*a⁻¹,a*x/d)) ?_ ?_
  · intro a ha
    obtain ⟨ha,hax⟩:= mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul hc (inv_mem_inv ha),
      mem_div.mpr ⟨_,hax,_,hd,rfl⟩⟩,by simp [div_eq_mul_inv,mul_assoc]⟩
  · intro a _ b _ h
    exact inv_injective (mul_left_cancel (congrArg Prod.fst h:c*a⁻¹ = c*b⁻¹))
theorem popular_power (hp:0 < (A.card:ℝ)) (hk:2 ≤ K)
    (hd:((A/A).card:ℝ) ≤ A.card*K) (n:ℕ) :
    (((popular A (A.card/K^2))^n).card:ℝ) ≤ A.card * (K^3)^n:= by
  have hk' : 0 < K:= by linarith
  let t:= A.card/K^2
  let H:= popular A t
  have h (n:ℕ):((H^n*A⁻¹).card:ℝ) ≤ A.card * (K^3)^n:= by
    induction n with
    | zero=> simp
    | succ n ih =>
      apply le_of_mul_le_mul_right _ (show 0 < t by unfold t; positivity)
      rw [pow_succ H]
      apply (popular_mul A (H^n) t).trans
      apply le_trans (mul_le_mul ih hd (Nat.cast_nonneg _) (by positivity))
      unfold t
      rw [pow_succ' (K^3)]
      apply le_of_eq
      field_simp
  exact (Nat.cast_le.mpr (card_le_card_mul_right
    (show (A⁻¹).Nonempty from card_pos.mp (by rw [card_inv]; exact Nat.cast_pos.mp hp)))).trans
      (h n)
structure Cluster (H B:Finset G) (x:G) (K:ℝ):Prop where
  unit:1 ∈ H
  symm : ∀ g ∈ H, g⁻¹ ∈ H
  sub : ∀ g ∈ B, x⁻¹*g ∈ H
  size : ∀ n:ℕ, ((H^n).card:ℝ) ≤ B.card * K^(n+1)
set_option maxHeartbeats 1600000 in
theorem popular_cluster (hp:0 < (A.card:ℝ)) (hk:2 ≤ K)
    (hd:((A/A).card:ℝ) ≤ A.card*K) :
    ∃ B ⊆ A, (A.card:ℝ)/K^2 ≤ B.card ∧ ∃ H x, Cluster H B x (K^3):= by
  obtain ⟨x,hx,he⟩:= many_starters hp hk hd
  have hk' : 0 < K:= by linarith
  let t:= (A.card:ℝ) / K^2
  let B:= A.filter fun y=> t ≤ overlap A (x⁻¹*y)
  have ht:t ≤ A.card:= div_le_self hp.le (one_le_pow₀ (by linarith))
  refine ⟨B,filter_subset _ _,he,popular A t,x,popular_one ⟨_,hx⟩ ht,
    fun _=> popular_symm,?_,?_⟩
  · intro y hy
    exact mem_filter.mpr ⟨mul_mem_mul (inv_mem_inv hx) (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  · intro n
    have hh:(A.card:ℝ) ≤ B.card * K^2:= (div_le_iff₀ (by positivity)).mp he
    refine (popular_power hp hk hd n).trans ?_
    rw [pow_succ' (K^3),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by decide)) (Nat.cast_nonneg _))) (by positivity)
set_option maxHeartbeats 1600000 in
theorem bs_group (hp:0 < (S.card:ℝ)) (hk:10 ≤ K)
    (hr:R ⊆ S ×ˢ S) (he:(S.card:ℝ)^2/K ≤ R.card)
    (hd:((R.image quotKey).card:ℝ) ≤ S.card*K) :
    ∃ B ⊆ S, (S.card:ℝ)/K^68 ≤ B.card ∧ ∃ H x, Cluster H B x (K^96):= by
  have hk' : 1 ≤ K:= by linarith
  have hk'' : 0 < K:= by linarith
  have hs:= le_mul_of_one_le_right hp.le hk'
  obtain ⟨A,ha,ha',hd'⟩:= extract hp hk hs hs hr he hd
  have hk32:2 ≤ K^32:= (show 2 ≤ K by linarith).trans (le_self_pow₀ hk' (by decide))
  have hd32:((A/A).card:ℝ) ≤ A.card*K^32:= by
    refine hd'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha' (by positivity)))
    apply le_of_eq
    field_simp
  obtain ⟨B,hb,hb',H,x,hh⟩:= popular_cluster (lt_of_lt_of_le (by positivity) ha') hk32 hd32
  refine ⟨B,hb.trans ha,?_,H,x,by rw [← pow_mul] at hh; exact hh⟩
  refine le_trans ?_ ((div_le_div_of_nonneg_right ha' (sq_nonneg _)).trans hb')
  apply le_of_eq; field_simp
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {G X: Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X] {S: Finset G} {g h: G} {f b: X → ℝ} {r K: ℝ}
def sqMass (f:X → ℝ):= ∑ x, f x ^ 2
def mass (f:X → ℝ):= ∑ x, |f x|
def corr (f b:X → ℝ) (g:G):= ∑ x, f (g • x) * b x
lemma sqMass_nn (f:X → ℝ):0 ≤ sqMass f:= sum_nonneg fun _ _=> sq_nonneg _
lemma perm_sum (g:G) (f:X → ℝ) : ∑ x, f (g • x) = ∑ x, f x :=
  Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _=> rfl
lemma corr_inv (f b:X → ℝ) (g:G):corr f b g⁻¹ = corr b f g:= by
  unfold corr
  rw [← perm_sum g (fun x=> f (g⁻¹ • x) * b x)]
  simp only [inv_smul_smul,mul_comm]
lemma corr_div (f b:X → ℝ) (g h:G) :
    corr f b (g / h) = ∑ x, f (g • x) * b (h • x):= by
  unfold corr
  rw [← perm_sum h (fun x=> f ((g/h) • x)*b x)]
  simp [div_eq_mul_inv,mul_smul]
lemma corr_cs (f b:X → ℝ) (g:G):corr f b g ^ 2 ≤ sqMass f * sqMass b:= by
  refine (sum_mul_sq_le_sq_mul_sq univ (fun x=> f (g • x)) b).trans ?_
  rw [perm_sum g (fun x=> f x ^ 2)]
  exact le_rfl
lemma self_corr_le (f:X → ℝ) (g:G):corr f f g ≤ sqMass f:= by
  nlinarith [corr_cs f f g,sqMass_nn f]
lemma pair_energy (S:Finset G) (f b:X → ℝ) :
    (∑ g ∈ S, corr f b g)^2 ≤ (∑ p ∈ S ×ˢ S, corr f f (quotKey p)) * sqMass b:= by
  let w:= fun x=> ∑ g ∈ S, f (g • x)
  have hc:(∑ g ∈ S, corr f b g) = ∑ x, w x * b x:= by
    simp only [corr,w,sum_mul]
    rw [sum_comm]
  have hd:(∑ p ∈ S ×ˢ S, corr f f (quotKey p)) = ∑ x, w x ^ 2:= by
    simp only [sum_product,quotKey,corr_div,w,sq,sum_mul,mul_sum]
    simp_rw [sum_comm (s:= S) (t:= (univ:Finset X))]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  rw [hc,hd]
  exact sum_mul_sq_le_sq_mul_sq univ w b
lemma pair_lower (hr:0 < r) (hk:0 < K) (hb:sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr f b g) :
    S.card^2 * (r / K^3) ≤ ∑ p ∈ S ×ˢ S, corr f f (quotKey p):= by
  have h:(S.card:ℝ) * (r/K) ≤ ∑ g ∈ S, corr f b g:= by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hs
  have hh:= pair_energy S f b
  have hh' : 0 ≤ ∑ p ∈ S ×ˢ S, corr f f (quotKey p):= by
    rw [sum_product]
    simp only [quotKey,corr_div]
    simp_rw [sum_comm (s:= S) (t:= (univ:Finset X))]
    refine sum_nonneg fun x _=> ?_
    simp_rw [← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  apply le_of_mul_le_mul_right _ (show 0 < r*K by positivity)
  calc
    _ = ((S.card:ℝ)*(r/K))^2:= by field_simp
    _ ≤ (∑ g ∈ S, corr f b g)^2:= by gcongr
    _ ≤ _:= hh.trans (mul_le_mul_of_nonneg_left hb hh')
variable [Fintype G]
def rich (G:Type*) [Group G] [Fintype G] [MulAction G X] (f:X → ℝ) (r K:ℝ) :=
  (univ:Finset G).filter (fun g=> r/K ≤ corr f f g)
lemma mem_rich:g ∈ rich G f r K ↔ r/K ≤ corr f f g:= by simp [rich]
set_option maxHeartbeats 1600000 in
theorem rich_step (hr:0 < r) (hk:10 ≤ K) (hf:sqMass f ≤ r*K) (hb:sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr f b g) :
    ∃ R ⊆ S ×ˢ S, (S.card:ℝ)^2 / K^6 ≤ R.card ∧ R.image quotKey ⊆ rich G f r (K^6):= by
  have hk' : 0 < K:= by linarith
  let T:= S ×ˢ S
  let good:= fun p:G × G=> r/K^6 ≤ corr f f (quotKey p)
  let R:= T.filter good
  refine ⟨R,filter_subset _ _,?_,?_⟩
  · have hc : ∑ p ∈ T, corr f f (quotKey p) ≤ T.card * (r/K^6) + R.card * (r*K):= by
      rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const]
      unfold R
      rw [sum_filter,← sum_add_distrib]
      refine sum_le_sum fun p _=> ?_
      by_cases hp:good p
      · rw [if_pos hp]
        exact ((self_corr_le f _).trans hf).trans (le_add_of_nonneg_left (by positivity))
      · rw [if_neg hp,add_zero]
        exact le_of_not_ge hp
    rw [show T = S ×ˢ S from rfl,card_product,Nat.cast_mul,← sq] at hc
    have h:= (pair_lower hr hk' hb hs).trans hc
    have hh:(r/K^6) + (1/K^6)*(r*K) ≤ r/K^3:= by
      field_simp
      nlinarith [show K^2 ≤ K^3 from pow_le_pow_right₀ (by linarith) (by decide)]
    apply le_of_mul_le_mul_right _ (show 0 < r*K by positivity)
    have hh':= (mul_le_mul_of_nonneg_left hh (sq_nonneg (S.card:ℝ))).trans h
    rw [mul_add,← mul_assoc,← div_eq_mul_one_div] at hh'
    exact (le_of_add_le_add_left hh')
  · intro g hg
    obtain ⟨p,hp,rfl⟩:= mem_image.mp hg
    exact mem_rich.mpr (mem_filter.mp hp).2
theorem first_rich (hr:0 < r) (hk:10 ≤ K) (hf:sqMass f ≤ r*K) (hb:sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr f b g) (hp:0 < (S.card:ℝ)) :
    (S.card:ℝ) / K^6 ≤ (rich G f r (K^6)).card:= by
  obtain ⟨R,hR,he,hd⟩:= rich_step hr hk hf hb hs
  apply le_of_mul_le_mul_right _ hp
  rw [div_mul_eq_mul_div,← sq]
  apply he.trans
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun p=> (quotKey p,p.2)) (fun p h=> mem_product.mpr
    ⟨hd (mem_image_of_mem quotKey h),(mem_product.mp (hR h)).2⟩) ?_
  rintro ⟨x,y⟩ _ ⟨z,w⟩ _ h
  obtain ⟨hx,rfl⟩:= Prod.mk.inj h
  exact Prod.ext (div_left_inj.mp hx) rfl
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {G X: Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X] {B S H: Finset G} {g h: G} {f b: X → ℝ} {r K L M Z: ℝ} {n: ℕ}
variable [Fintype G]
lemma ten_pow {K:ℝ} (hk:10 ≤ K) {n:ℕ} (hn:n ≠ 0):10 ≤ K^n :=
  hk.trans (le_self_pow₀ (by linarith) hn)
set_option maxHeartbeats 1600000 in
theorem grow_loop (hr:0 < r) (hk:10 ≤ K) (hf:sqMass f ≤ r*K)
    (hz:Z ≤ L) (hu:((rich G f r Z).card:ℝ) ≤ M) (n:ℕ)
    (hK:K^(6^n) ≤ Z)
    (hp:0 < ((rich G f r K).card:ℝ))
    (hm:M < ((rich G f r K).card:ℝ) * L^n) :
    ∃ B ⊆ rich G f r Z, ((rich G f r K).card:ℝ)/L^68 ≤ B.card ∧
      ∃ H x, Cluster H B x (L^96):= by
  induction n generalizing K with
  | zero =>
    simp only [pow_zero,pow_one,mul_one] at hK hm
    refine False.elim (not_le.mpr hm (le_trans (Nat.cast_le.mpr (card_le_card ?_)) hu))
    exact fun g h=> mem_rich.mpr ((div_le_div_of_nonneg_left hr.le (by linarith) hK).trans
      (mem_rich.mp h))
  | succ n ih =>
    rw [pow_succ',pow_mul] at hK
    have hk6:= ten_pow hk (by decide:(6:ℕ) ≠ 0)
    have hk6' : K^6 ≤ Z:= (le_self_pow₀ (by linarith) (by positivity:(6:ℕ)^n ≠ 0)).trans hK
    have hk' : K ≤ K^6:= le_self_pow₀ (by linarith) (by decide)
    have hl:10 ≤ L:= hk6.trans (hk6'.trans hz)
    have hl' : 0 < L:= by linarith
    by_cases hh:((rich G f r (K^6)).card:ℝ) ≤ (rich G f r K).card*L
    · obtain ⟨R,hR,he,hd⟩:= rich_step hr hk hf hf
        (S:=rich G f r K) (fun g hg=> mem_rich.mp hg)
      obtain ⟨B,hb,ht⟩:= bs_group hp hl hR
        ((div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (hk6'.trans hz)).trans he)
        ((Nat.cast_le.mpr (card_le_card hd)).trans hh)
      refine ⟨B,fun g h=> mem_rich.mpr ((div_le_div_of_nonneg_left hr.le (by linarith)
        (hk'.trans hk6')).trans (mem_rich.mp (hb h))),ht⟩
    · have hh' : ((rich G f r K).card:ℝ) * L < (rich G f r (K^6)).card:= lt_of_not_ge hh
      rw [pow_succ' L,← mul_assoc] at hm
      obtain ⟨B,hb,he,hd⟩:= ih hk6 (hf.trans (mul_le_mul_of_nonneg_left hk' hr.le)) hK
        (lt_trans (by positivity) hh')
        (hm.trans_le (mul_le_mul_of_nonneg_right hh'.le (by positivity)))
      exact ⟨B,hb,(div_le_div_of_nonneg_right
        ((le_mul_of_one_le_right hp.le (by linarith)).trans hh'.le) (by positivity)).trans he,hd⟩
set_option maxHeartbeats 1600000 in
theorem corr_group (hr:0 < r) (hk:10 ≤ K) (hf:sqMass f ≤ r*K) (hb:sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr b f g) (hs' : r ≤ (S.card:ℝ)) (hz:Z ≤ L)
    (hu:((rich G f r Z).card:ℝ) ≤ r^2 * L^10) (n:ℕ)
    (hK:K^(6^(n+1)) ≤ Z) (hm:r*L^11 < L^n) :
    ∃ B ⊆ rich G f r Z, (S.card:ℝ)/L^69 ≤ B.card ∧ ∃ H x, Cluster H B x (L^96):= by
  have h₁:0 < (S⁻¹.card:ℝ):= by rw [card_inv]; exact hr.trans_le hs'
  have hh:= first_rich hr hk hf hb (S:=S⁻¹) (by
    intro g hg
    obtain ⟨x,hx,rfl⟩:= mem_inv.mp hg
    rw [corr_inv]
    exact hs x hx) h₁
  rw [card_inv] at hh
  rw [pow_succ',pow_mul] at hK
  have hk6:= ten_pow hk (by decide:(6:ℕ) ≠ 0)
  have hl:K^6 ≤ L:= ((le_self_pow₀ (by linarith)
    (by positivity:(6:ℕ)^n ≠ 0)).trans hK).trans hz
  have hl' : 0 < L:= by linarith
  have hs'':= (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hl).trans hh
  have ht:= (div_le_div_of_nonneg_right hs' hl'.le).trans hs''
  have ht' : r^2 * L^10 < ((rich G f r (K^6)).card:ℝ) * L^n:= by
    calc
      _ = r/L * (r*L^11):= by field_simp
      _ < r/L * L^n:= by gcongr
      _ ≤ _:= by gcongr
  obtain ⟨B,hB,hB',hH⟩:= grow_loop hr hk6 (hf.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by linarith) (by decide)) hr.le)) hz hu n hK
    (lt_of_lt_of_le (by positivity) ht) ht'
  refine ⟨B,hB,?_,hH⟩
  rw [show (S.card:ℝ)/L^69 = S.card/L/L^68 by field_simp]
  exact (div_le_div_of_nonneg_right hs'' (by positivity)).trans hB'
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {F: Type*} [Field F] [DecidableEq F] {A D: Finset F} {x y s: F}
-- FieldDepth
set_option maxHeartbeats 1600000 in
theorem collision_lower {α β:Type*} [DecidableEq α] [DecidableEq β] (U:Finset α) (w:α → β) (N:ℝ)
    (h:((U.image w).card:ℝ) ≤ N) :
    (U.card:ℝ)^2 ≤ N * ((U.card:ℝ) +
      ((U ×ˢ U).filter (fun p=> p.1 ≠ p.2 ∧ w p.1 = w p.2)).card):= by
  let C:= fun b=> ((U.filter fun a=> w a = b).card:ℝ)
  have hs (f:α → ℝ):= sum_fiberwise_of_maps_to (s:=U) (t:=U.image w)
    (g:=w) (fun a ha=> mem_image_of_mem w ha) f
  have ht : ∑ b ∈ U.image w, C b = (U.card:ℝ):= by
    simpa [C] using hs (fun _=> 1)
  have hh:(∑ b ∈ U.image w, C b ^ 2) =
      (((U ×ˢ U).filter (fun p=> w p.1 = w p.2)).card:ℝ):= by
    have he:= hs (fun a=> C (w a))
    have he' : (∑ b ∈ U.image w, C b ^ 2) = ∑ a ∈ U, C (w a):= by
      rw [← he]
      refine sum_congr rfl fun b _=> ?_
      rw [sq,show C b * C b = ((U.filter fun a=> w a = b).card:ℝ) * C b from rfl,
        ← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun a ha=> by rw [(mem_filter.mp ha).2]
    rw [he',← sum_boole, sum_product]
    simp [C,eq_comm]
  have he:(((U ×ˢ U).filter (fun p=> w p.1 = w p.2)).card:ℝ) ≤
      (U.card:ℝ) + ((U ×ˢ U).filter (fun p=> p.1 ≠ p.2 ∧ w p.1 = w p.2)).card:= by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    rw [← diag_card U]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p hp
    obtain ⟨h₁,h₂⟩:= mem_filter.mp hp
    by_cases h:p.1 = p.2
    · exact mem_union_left _ (mem_diag.mpr ⟨(mem_product.mp h₁).1,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h₁,h,h₂⟩)
  have hc:= sum_mul_sq_le_sq_mul_sq (U.image w) (fun _=> (1:ℝ)) C
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht,hh] at hc
  exact hc.trans (mul_le_mul h he (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) h))
def mix (s:F) (p:F × F):= p.1 + s * p.2
lemma mix_unique {x y:F × F} {s t:F} (hxy:x ≠ y)
    (hs:mix s x = mix s y) (ht:mix t x = mix t y):s = t:= by
  unfold mix at *
  have ha:x.2 ≠ y.2:= fun e=> hxy (Prod.ext (by rw [e] at hs; exact add_right_cancel hs) e)
  exact mul_right_cancel₀ (sub_ne_zero.mpr ha) (by linear_combination hs - ht)
set_option maxHeartbeats 1600000 in
theorem mix_bound {N:ℝ} (hu:0 < (A.card:ℝ))
    (hn:N * 2 < (A.card:ℝ)^2) (hn' : 0 ≤ N)
    (h : ∀ s ∈ D, (((A ×ˢ A).image (mix s)).card:ℝ) ≤ N) :
    (D.card:ℝ) < N * 2 ∨ D = ∅:= by
  by_cases hd:D = ∅
  · exact Or.inr hd
  left
  have hd' : 0 < (D.card:ℝ):= by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hd)
  let U:= A ×ˢ A
  let bad:= fun s (p:(F × F) × F × F)=> p.1 ≠ p.2 ∧ mix s p.1 = mix s p.2
  have hh : ∑ s ∈ D, (((U ×ˢ U).filter (bad s)).card:ℝ) ≤ (U.card:ℝ)^2:= by
    simp_rw [← sum_boole]
    rw [sum_comm]
    rw [sq,← Nat.cast_mul,← card_product,← mul_one (((U ×ˢ U).card):ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p _=> ?_
    rw [sum_boole,Nat.cast_le_one,card_le_one]
    intro s hs t ht
    exact mix_unique (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2 (mem_filter.mp ht).2.2
  have he:D.card * (U.card:ℝ)^2 ≤ N * (D.card * (U.card:ℝ) + (U.card:ℝ)^2):= by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hn')
    rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,← sum_add_distrib,mul_sum]
    exact sum_le_sum (fun s hs=> collision_lower U (mix s) N (h s hs))
  have hm:(U.card:ℝ) = (A.card:ℝ)^2:= by simp [U,sq]
  rw [← hm] at hn
  have hv:0 < (U.card:ℝ):= hm.symm ▸ by positivity
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (U.card:ℝ))
  linarith only [he,mul_lt_mul_of_pos_left hn (mul_pos hd' hv)]
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {R S: Type*} [CommRing R] [CommRing S] [DecidableEq R] [DecidableEq S] {A: Finset R} {x y: R} {m n: ℕ}
def pool (A:Finset R):ℕ → Finset R
  | 0=> A
  | n + 1 =>
    let B:= pool A n
    B ∪ (-B ∪ ((B+B) ∪ (B*B)))
lemma pool_succ (A:Finset R) (n:ℕ):pool A n ⊆ pool A (n+1):= by
  rw [pool]
  exact subset_union_left
lemma pool_mono (h:m ≤ n):pool A m ⊆ pool A n :=
  by
    induction h with
    | refl=> exact Subset.rfl
    | step _ ih=> exact ih.trans (pool_succ _ _)
lemma pool_mem (hx:x ∈ A) (n:ℕ):x ∈ pool A n :=
  pool_mono (Nat.zero_le n) (show x ∈ pool A 0 from hx)
lemma pool_neg (hx:x ∈ pool A n) : -x ∈ pool A (n+1) :=
  mem_union_right _ (mem_union_left _ (neg_mem_neg hx))
lemma pool_add (hx:x ∈ pool A n) (hy:y ∈ pool A n):x+y ∈ pool A (n+1) :=
  mem_union_right _ (mem_union_right _ (mem_union_left _ (add_mem_add hx hy)))
lemma pool_mul (hx:x ∈ pool A n) (hy:y ∈ pool A n):x*y ∈ pool A (n+1) :=
  mem_union_right _ (mem_union_right _ (mem_union_right _ (mul_mem_mul hx hy)))
lemma pool_sub (hx:x ∈ pool A n) (hy:y ∈ pool A n):x-y ∈ pool A (n+2):= by
  rw [sub_eq_add_neg]
  exact pool_add (pool_succ A n hx) (pool_neg hy)
lemma pool_pool (A:Finset R) (m n:ℕ):pool (pool A m) n = pool A (m+n):= by
  induction n with
  | zero=> rfl
  | succ n ih=> simp only [Nat.add_succ,pool.eq_2,ih]
lemma pool_image (A:Finset R) (f:R →+* S) (n:ℕ) :
    (pool A n).image f = pool (A.image f) n:= by
  induction n with
  | zero=> rfl
  | succ n ih=> simp only [pool.eq_2,image_union,image_neg,image_add,image_mul,ih]
lemma pool_subring (D:Set R) (h : ∀ a ∈ A, a ∈ D)
    (ha : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D) (hm : ∀ x ∈ D, ∀ y ∈ D, x*y ∈ D)
    (hn : ∀ x ∈ D, -x ∈ D) (n:ℕ) : ∀ x ∈ pool A n, x ∈ D:= by
  induction n with
  | zero=> exact h
  | succ n ih =>
    intro x hx
    simp only [pool.eq_2,mem_union] at hx
    rcases hx with h | h | h | h
    · exact ih _ h
    · obtain ⟨y,hy,rfl⟩:= mem_neg.mp h
      exact hn _ (ih _ hy)
    · obtain ⟨x,hx,y,hy,rfl⟩:= mem_add.mp h
      exact ha _ (ih _ hx) _ (ih _ hy)
    · obtain ⟨x,hx,y,hy,rfl⟩:= mem_mul.mp h
      exact hm _ (ih _ hx) _ (ih _ hy)
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {F: Type*} [Field F] [DecidableEq F] {A: Finset F} {x y s: F} {m n: ℕ}
def Quotients (A:Finset F) (s:F):Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ s = (a-b)/(c-d)
def rep (A:Finset F) (n:ℕ) (s:F):Prop :=
  ∃ u ∈ pool A n, ∃ v ∈ pool A n, v ≠ 0 ∧ s = u/v
lemma Quotients.rep2 (h:Quotients A s):rep A 2 s:= by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,he,rfl⟩:= h
  exact ⟨_,pool_sub (pool_mem ha 0) (pool_mem hb 0),_,
    pool_sub (pool_mem hc 0) (pool_mem hd 0),sub_ne_zero.mpr he,rfl⟩
lemma rep.up (h:rep A m s) (h' : m ≤ n):rep A n s:= by
  obtain ⟨u,hu,v,hv,he,rfl⟩:= h
  exact ⟨_,pool_mono h' hu,_,pool_mono h' hv,he,rfl⟩
lemma rep.add (hx:rep A n x) (hy:rep A n y):rep A (n+2) (x+y):= by
  obtain ⟨u,hu,v,hv,he,rfl⟩:= hx
  obtain ⟨a,ha,b,hb,hb',rfl⟩:= hy
  exact ⟨_,pool_add (pool_mul hu hb) (pool_mul ha hv),_,pool_succ _ _ (pool_mul hv hb),
    mul_ne_zero he hb',by field_simp⟩
lemma rep.mul (hx:rep A n x) (hy:rep A n y):rep A (n+1) (x*y):= by
  obtain ⟨u,hu,v,hv,he,rfl⟩:= hx
  obtain ⟨a,ha,b,hb,hb',rfl⟩:= hy
  exact ⟨_,pool_mul hu ha,_,pool_mul hv hb,mul_ne_zero he hb',div_mul_div_comm _ _ _ _⟩
lemma rep.mix_card (h:rep A n s) :
    ((A ×ˢ A).image (mix s)).card ≤ (pool A (n+2)).card:= by
  obtain ⟨u,hu,v,hv,he,rfl⟩:= h
  refine card_le_card_of_injOn (fun x=> v*x) ?_ (mul_right_injective₀ he).injOn
  intro x hx
  obtain ⟨⟨a,b⟩,h,rfl⟩:= mem_image.mp hx
  obtain ⟨ha,hb⟩:= mem_product.mp h
  change v * (a + u / v * b) ∈ _
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ he]
  exact pool_add (pool_mul hv (pool_mem ha n)) (pool_mul hu (pool_mem hb n))
lemma quotients_of_small (h:((A ×ˢ A).image (mix s)).card < A.card ^ 2):Quotients A s:= by
  by_contra hn
  have hi:Set.InjOn (mix s) ↑(A ×ˢ A):= by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq h
    obtain ⟨ha,hb⟩:= mem_product.mp hp
    obtain ⟨hc,hd⟩:= mem_product.mp hq
    change a + s*b = c + s*d at h
    by_cases he:b = d
    · rw [he] at h
      exact Prod.ext (add_right_cancel h) he
    · exact False.elim (hn ⟨c,hc,a,ha,b,hb,d,hd,he,
        (eq_div_iff (sub_ne_zero.mpr he)).mpr (by linear_combination h)⟩)
  rw [card_image_of_injOn hi,card_product,sq] at h
  exact lt_irrefl _ h
set_option maxHeartbeats 1600000 in
lemma quotients_field (h₀:0 ∈ A) (h₁:1 ∈ A)
    (h:(pool A 6).card < A.card ^ 2) :
    ∃ E:Subfield F, ∀ x, x ∈ E ↔ Quotients A x:= by
  have grow : ∀ x, rep A 4 x → Quotients A x:= fun _ hx =>
    quotients_of_small (lt_of_le_of_lt hx.mix_card h)
  have ha : ∀ x ∈ A, Quotients A x:= fun x hx =>
    ⟨x,hx,0,h₀,1,h₁,0,h₀,one_ne_zero,by simp⟩
  refine ⟨{ carrier:= {x | Quotients A x}
            zero_mem':= ha _ h₀
            one_mem':= ha _ h₁
            add_mem':= fun hx hy=> grow _ ((Quotients.rep2 hx).add (Quotients.rep2 hy))
            mul_mem':= fun hx hy=> grow _ (((Quotients.rep2 hx).mul (Quotients.rep2 hy)).up
              (by decide))
            neg_mem':= ?_
            inv_mem':= ?_ },fun _=> Iff.rfl⟩
  · rintro _ ⟨a,ha,b,hb,c,hc,d,hd,he,rfl⟩
    exact ⟨b,hb,a,ha,c,hc,d,hd,he,by rw [← neg_div,neg_sub]⟩
  · rintro _ ⟨a,hax,b,hb,c,hc,d,hd,he,rfl⟩
    by_cases h' : a = b
    · simpa only [Set.mem_ofPred_eq,h',sub_self,zero_div,inv_zero] using ha 0 h₀
    · exact ⟨c,hc,d,hd,a,hax,b,hb,h',inv_div _ _⟩
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {F: Type*} [Field F] [DecidableEq F] {A D: Finset F} {x y s: F} {n: ℕ}
variable [Fintype F]
lemma pool_in_field (E:Subfield F) (h : ∀ x ∈ A, x ∈ E) (n:ℕ) : ∀ x ∈ pool A n, x ∈ E :=
  pool_subring (E:Set F) h (fun _ hx _ hy=> E.add_mem hx hy)
    (fun _ hx _ hy=> E.mul_mem hx hy) (fun _ hx=> E.neg_mem hx) n
set_option maxHeartbeats 1600000 in
lemma pool_grow (h₀:0 ∈ A) (h₁:1 ∈ A) (h:(pool A 6).card * 2 < A.card ^ 2) :
    ∃ E:Subfield F, ∀ x, x ∈ E ↔ x ∈ pool A 8:= by
  obtain ⟨E,he⟩:= quotients_field h₀ h₁ (by omega)
  have ha : ∀ x ∈ A, x ∈ E:= fun x hx=> (he x).mpr
    ⟨x,hx,0,h₀,1,h₁,0,h₀,one_ne_zero,by simp⟩
  let D:= univ.filter (fun x=> x ∈ E)
  have hd (x:F):x ∈ D ↔ x ∈ E:= by simp [D]
  have hh:(D.card:ℝ) < (pool A 6).card * 2:= by
    have hv:0 < (A.card:ℝ):= Nat.cast_pos.mpr (card_pos.mpr ⟨_,h₀⟩)
    refine (mix_bound hv (by exact_mod_cast h) (Nat.cast_nonneg (pool A 6).card)
      (D:=D) ?_).resolve_right (nonempty_iff_ne_empty.mp ⟨0,(hd _).mpr (E.zero_mem)⟩)
    intro s hs
    exact Nat.cast_le.mpr ((((he s).mp ((hd _).mp hs)).rep2.up
      (by decide:2 ≤ 4)).mix_card)
  have ht:D.card < (pool A 6).card * 2:= by exact_mod_cast hh
  refine ⟨E,fun x=> ⟨fun hx=> ?_,fun h'=> pool_in_field E ha _ _ h'⟩⟩
  let B:= pool A 6
  let U:= B.image (fun y=> x+y)
  have hb : ∀ y ∈ B, y ∈ E:= pool_in_field E ha 6
  have hm:B ∪ U ⊆ D:= by
    intro y hy
    apply (hd y).mpr
    rcases mem_union.mp hy with hy | hy
    · exact hb _ hy
    · obtain ⟨z,hz,rfl⟩:= mem_image.mp hy
      exact E.add_mem hx (hb _ hz)
  have hd' : ¬Disjoint B U:= by
    intro h'
    have h'₁:= card_le_card hm
    rw [card_union_of_disjoint h',show U.card = B.card from
      card_image_of_injOn (add_right_injective x).injOn] at h'₁
    rw [mul_two] at ht
    exact (not_le.mpr ht) h'₁
  obtain ⟨y,hy,hy'⟩:= not_disjoint_iff.mp hd'
  obtain ⟨z,hz,rfl⟩:= mem_image.mp hy'
  simpa using pool_sub (show x+z ∈ pool A 6 from hy) (show z ∈ pool A 6 from hz)
set_option maxHeartbeats 1600000 in
theorem field_depth {T:ℝ} (ht:10 ≤ T) (h₀:0 ∈ A) (h₁:1 ∈ A)
    (ha:T^2 < (A.card:ℝ)) (n:ℕ) (hu:((pool A (8*n)).card:ℝ) ≤ T^(n+1)) :
    ∃ E:Subfield F, ∀ x, x ∈ E ↔ x ∈ pool A (8*n):= by
  by_contra hn
  have ht' : 0 < T:= by linarith
  have h (k:ℕ) (hk:k ≤ n):T^(k+1) < ((pool A (8*k)).card:ℝ):= by
    induction k with
    | zero=> simpa [pool] using (show T < (A.card:ℝ) by nlinarith)
    | succ k ih =>
      let B:= pool A (8*k)
      have hsize:T^2 < (B.card:ℝ):= ha.trans_le
        (Nat.cast_le.mpr (card_le_card fun x hx=> pool_mem hx _))
      have hg:B.card ^ 2 ≤ (pool B 6).card * 2:= by
        by_contra! he
        obtain ⟨E,he'⟩:= pool_grow (pool_mem h₀ (8*k)) (pool_mem h₁ (8*k)) he
        apply hn
        refine ⟨E,fun x=> ⟨fun hx=> ?_,fun hx=> ?_⟩⟩
        · have hx':= (he' x).mp hx
          rw [pool_pool] at hx'
          exact pool_mono (by omega:8*k+8 ≤ 8*n) hx'
        · exact pool_in_field E (fun y hy=> (he' y).mpr (pool_mem
            (pool_mem hy (8*k)) 8)) _ _ hx
      have hg' : (B.card:ℝ)^2 ≤ (pool B 6).card * 2:= by exact_mod_cast hg
      rw [pow_succ T (k+1)]
      calc
        _ < (B.card:ℝ) * T:= mul_lt_mul_of_pos_right (ih (by omega)) ht'
        _ ≤ (B.card:ℝ) ^ 2 / 2:= by
          have:2*T ≤ (B.card:ℝ):= by nlinarith
          nlinarith
        _ ≤ ((pool B 6).card:ℝ):= by linarith
        _ ≤ _:= by
          unfold B
          rw [pool_pool]
          exact Nat.cast_le.mpr (card_le_card (pool_mono (by omega)))
  exact (not_lt.mpr hu) (h n le_rfl)
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
-- PureShift
structure Aff1 (F : Type*) [Field F] where
  u : Fˣ
  v : F
deriving DecidableEq

namespace Aff1
variable {F : Type*} [Field F] {g h : Aff1 F} {x y : F}

theorem ext (hu : g.u = h.u) (hv : g.v = h.v) : g = h := by
  cases g; cases h; simp_all

instance [Fintype F] : Fintype (Aff1 F) :=
  Fintype.ofInjective (fun g => (g.u,g.v)) fun _ _ h =>
    Aff1.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

def slope (g : Aff1 F) := (g.u : F)
def tr (x : F) : Aff1 F := ⟨1,x⟩

instance : One (Aff1 F) := ⟨⟨1,0⟩⟩
instance : Mul (Aff1 F) := ⟨fun g h => ⟨g.u*h.u,g.u*h.v+g.v⟩⟩
instance : Inv (Aff1 F) := ⟨fun g => ⟨g.u⁻¹,-((↑(g.u⁻¹) : F)*g.v)⟩⟩

@[simp] lemma one_u : (1 : Aff1 F).u = 1 := rfl
@[simp] lemma one_v : (1 : Aff1 F).v = 0 := rfl
@[simp] lemma mul_u (g h : Aff1 F) : (g*h).u = g.u*h.u := rfl
@[simp] lemma mul_v (g h : Aff1 F) : (g*h).v = g.u*h.v+g.v := rfl
@[simp] lemma inv_u (g : Aff1 F) : (g⁻¹).u = g.u⁻¹ := rfl
@[simp] lemma inv_v (g : Aff1 F) : (g⁻¹).v = -((↑(g.u⁻¹) : F)*g.v) := rfl

instance : Group (Aff1 F) where
  one_mul g := by apply Aff1.ext <;> simp
  mul_one g := by apply Aff1.ext <;> simp
  mul_assoc g h k := by apply Aff1.ext <;> simp [mul_add, mul_assoc, add_assoc]
  inv_mul_cancel g := by apply Aff1.ext <;> simp

instance : MulAction (Aff1 F) F where
  smul g x := g.u*x+g.v
  one_smul x := by change (1:F)*x+0=x; simp
  mul_smul g h x := by
    change ((g.u*h.u:F)*x+(g.u*h.v+g.v))=g.u*(h.u*x+h.v)+g.v
    ring

lemma slope_ne (g : Aff1 F) : g.slope ≠ 0 := g.u.ne_zero
@[simp] lemma slope_one : (1 : Aff1 F).slope = 1 := rfl
@[simp] lemma slope_mul (g h : Aff1 F) : (g*h).slope = g.slope*h.slope := rfl
@[simp] lemma slope_inv (g : Aff1 F) : (g⁻¹).slope = g.slope⁻¹ := by simp [slope]
@[simp] lemma tr_slope (x : F) : (tr x).slope = 1 := rfl

lemma smul_def (g : Aff1 F) (x : F) : g • x = g.slope*x+g.v := rfl
@[simp] lemma tr_smul (x y : F) : tr x • y = y+x := by simp [smul_def,tr,slope]
@[simp] lemma tr_zero : tr (0 : F) = 1 := rfl
lemma tr_add (x y:F):tr (x+y) = tr x * tr y:= by
  change tr (x+y) = ⟨1*1,(1:F)*y+x⟩
  simp [tr,add_comm]
lemma tr_neg (x:F):tr (-x) = (tr x)⁻¹:= by
  rw [eq_inv_iff_mul_eq_one,← tr_add,neg_add_cancel,tr_zero]
lemma tr_iff (g:Aff1 F):tr g.v = g ↔ g.slope = 1:= by
  refine ⟨fun h=> h ▸ ?_,fun h=> Aff1.ext (Units.ext h.symm) rfl⟩
  rfl
lemma eq_of_image (hs:g.slope = h.slope) (hx:g • x = h • x):g = h:= by
  rw [smul_def,smul_def,hs] at hx
  exact Aff1.ext (Units.ext hs) (add_left_cancel hx)
lemma eq_of_two (he:x ≠ y) (hx:g • x = h • x) (hy:g • y = h • y):g = h:= by
  refine eq_of_image ?_ hx
  simp only [smul_def] at hx hy
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  linear_combination hx - hy
lemma conj_tr (g:Aff1 F) (x:F):tr (g.slope*x) = g * tr x * g⁻¹:= by
  rw [eq_mul_inv_iff_mul_eq]
  apply eq_of_image (x:=0)
  · simp
  · simp [mul_smul,smul_def,slope,tr]; ring
lemma commute_image (hk:g.slope ≠ 1) (hx:x ≠ -g.v/(g.slope-1))
    {a b:Aff1 F} (ha:g*a = a*g) (hb:g*b = b*g) (he:a • x = b • x) :
    a = b:= by
  have hf:g • x ≠ x:= fun h=> hx ((eq_div_iff (sub_ne_zero.mpr hk)).mpr (by
    rw [smul_def] at h
    linear_combination h))
  apply eq_of_two hf _ he
  rw [← mul_smul,← mul_smul,← ha,← hb,mul_smul,mul_smul,he]
end Aff1
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
lemma Cluster.reverse {G:Type*} [Group G] [DecidableEq G] {H B:Finset G}
    {x y:G} {K:ℝ} {n:ℕ} (c:Cluster H B x K) (h:y ∈ H^n):y⁻¹ ∈ H^n:= by
  induction n generalizing y with
  | zero=> simpa using h
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩:= mem_mul.mp h
    rw [pow_succ',mul_inv_rev]
    exact mul_mem_mul (c.symm _ hb) (ih ha)
def weight:ℕ → ℕ
  | 0=> 4
  | n + 1=> weight n * weight n
lemma weight_ge (n:ℕ):4 ≤ weight n:= by
  induction n with
  | zero=> exact le_rfl
  | succ n ih=> rw [weight]; nlinarith
abbrev Space {ι:Type*} (F:ι → Type*):= ∀ i, F i
abbrev Moves {ι:Type*} (F:ι → Type*) [∀ i, Field (F i)]:= ∀ i, Aff1 (F i)
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {g h z: Moves F} {s t x y: Space F} {i: ι} {K: ℝ} {m n: ℕ}
def slopes (g:Moves F):Space F:= fun i=> (g i).slope
def trans (x:Space F):Moves F:= fun i=> Aff1.tr (x i)
def seeds (H:Finset (Moves F)):= insert 0 (insert 1 (H.image slopes))
lemma act_coord (g:Moves F) (x:Space F) (i:ι):(g • x) i = (g i) • (x i):= rfl
lemma trans_act (x y:Space F):trans x • y = y + x:= by
  ext i
  exact Aff1.tr_smul _ _
@[simp] lemma trans_zero:trans (0:Space F) = 1:= rfl
lemma trans_neg (x:Space F):trans (-x) = (trans x)⁻¹:= funext fun _=> Aff1.tr_neg _
lemma trans_add (x y:Space F):trans (x+y) = trans x * trans y:= funext fun _=> Aff1.tr_add _ _
lemma trans_mul (g:Moves F) (x:Space F):trans (slopes g*x) = g*trans x*g⁻¹ :=
  funext fun _=> Aff1.conj_tr _ _
set_option maxHeartbeats 1600000 in
lemma Cluster.trans_power (c:Cluster H B z K) (hs:s ∈ pool (seeds H) n)
    (ht:trans t ∈ H^m) (hm:1 ≤ m):trans (s*t) ∈ H^(weight n*m):= by
  induction n generalizing s t m with
  | zero =>
    change s ∈ insert _ (insert _ _) at hs
    rcases mem_insert.mp hs with rfl | h
    · rw [zero_mul,trans_zero]
      exact one_mem_pow c.unit
    rcases mem_insert.mp h with rfl | h
    · rw [one_mul]
      exact pow_subset_pow_right c.unit (by simp [weight]; omega:m ≤ weight 0*m) ht
    obtain ⟨g,hg,rfl⟩:= mem_image.mp h
    rw [trans_mul]
    apply pow_subset_pow_right c.unit (by simp [weight]; omega:1+m+1 ≤ weight 0*m)
    rw [pow_add,pow_add,pow_one]
    exact mul_mem_mul (mul_mem_mul hg ht) (c.symm _ hg)
  | succ n ih =>
    have hw:2*(weight n*m) ≤ weight (n+1)*m:= by
      rw [weight,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have:= weight_ge n; omega))
    have hw' : weight n*m ≤ weight (n+1)*m:= by omega
    simp only [pool.eq_2,mem_union] at hs
    rcases hs with h | h | h | h
    · exact pow_subset_pow_right c.unit hw' (ih h ht hm)
    · obtain ⟨s,hs,rfl⟩:= mem_neg.mp h
      rw [neg_mul,trans_neg]
      exact pow_subset_pow_right c.unit hw' (c.reverse (ih hs ht hm))
    · obtain ⟨a,ha,b,hb,rfl⟩:= mem_add.mp h
      rw [add_mul,trans_add]
      rw [two_mul] at hw
      apply pow_subset_pow_right c.unit hw
      rw [pow_add]
      exact mul_mem_mul (ih ha ht hm) (ih hb ht hm)
    · obtain ⟨a,ha,b,hb,rfl⟩:= mem_mul.mp h
      rw [mul_assoc,weight,mul_assoc]
      exact ih ha (ih hb ht hm) (Nat.mul_pos (by have:= weight_ge n; omega) hm)
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {g h z: Moves F} {s t: Space F} {i j: ι} {T K: ℝ} {m n k: ℕ}
def pot (H:Finset (Moves F)) (i:ι):= H.image fun g=> (g i).slope
def Noncomm (H:Finset (Moves F)) (i:ι) :=
  ∃ g ∈ H, ∃ h ∈ H, g i*h i ≠ h i*g i
def Active (H:Finset (Moves F)) (T:ℝ) (i:ι):Prop :=
  T^2 < ((pot H i).card:ℝ) ∧ Noncomm H i
def extent (n m:ℕ):= weight (8*n+3+m+1)*4
def total (n m:ℕ):= 1 + extent n m * (m+1)
structure Control (H B:Finset (Moves F)) (z:Moves F) (K T:ℝ) (n:ℕ):Prop where
  c:Cluster H B z K
  scale:10 ≤ T
  limit:(B.card:ℝ) ≤ T^n
  size : ∀ k ≤ total n (Fintype.card ι), ((H^k).card:ℝ) ≤ B.card*T
lemma Control.commutator (w:Control H B z K T n) (hg:g ∈ H) (hh:h ∈ H) :
    ∃ t:Space F, trans t ∈ H^4 ∧ ∀ i, t i = 0 ↔ g i*h i = h i*g i:= by
  let u:= (g*h)*(h*g)⁻¹
  let t:Space F:= fun i=> (u i).v
  have ht:trans t = u:= by
    ext i:1
    apply ((u i).tr_iff).mpr
    simp only [u,Pi.mul_apply,Pi.inv_apply,Aff1.slope_mul,Aff1.slope_inv]
    rw [mul_comm (h i).slope,mul_inv_cancel₀
      (mul_ne_zero (g i).slope_ne (h i).slope_ne)]
  refine ⟨t,?_,fun i=> ?_⟩
  · rw [ht,show 4 = 2 + 2 from rfl,pow_add,sq]
    exact mul_mem_mul (mul_mem_mul hg hh) (by
      rw [← sq]; exact w.c.reverse (by rw [sq]; exact mul_mem_mul hh hg))
  · have hi:Aff1.tr (t i) = (g i*h i)*(h i*g i)⁻¹:= congrFun ht i
    rw [← mul_inv_eq_one (a:=g i*h i),← hi]
    exact ⟨fun he=> by rw [he,Aff1.tr_zero],fun he=> congrArg Aff1.v he⟩
lemma Control.visible (w:Control H B z K T n) (h:Noncomm H i) :
    ∃ t:Space F, trans t ∈ H^4 ∧ t i ≠ 0 ∧ ∀ j, ¬Noncomm H j → t j = 0:= by
  obtain ⟨g,hg,k,hk,he⟩:= h
  obtain ⟨t,ht,hc⟩:= w.commutator hg hk
  exact ⟨t,ht,fun hz=> he ((hc i).mp hz),fun j hj=> (hc j).mpr
    (by_contra fun h=> hj ⟨g,hg,k,hk,h⟩)⟩
lemma Control.power (w:Control H B z K T n) (hs:s ∈ pool (seeds H) m)
    (hm:m ≤ 8*n+3+Fintype.card ι+1) (ht:trans t ∈ H^4) :
    trans (s*t) ∈ H^(extent n (Fintype.card ι)) :=
  w.c.trans_power (pool_mono hm hs) ht (by decide)
set_option maxHeartbeats 1600000 in
theorem Control.field (w:Control H B z K T n) (hi:Active H T i) :
    ∃ E:Subfield (F i), ∀ a, a ∈ E ↔ ∃ s ∈ pool (seeds H) (8*n), s i = a:= by
  let A:= (seeds H).image (Pi.evalRingHom F i)
  have h₀:0 ∈ A:= mem_image.mpr ⟨0,mem_insert_self _ _,rfl⟩
  have h₁:1 ∈ A:= mem_image.mpr ⟨1,mem_insert_of_mem (mem_insert_self _ _),rfl⟩
  have ha:T^2 < (A.card:ℝ):= by
    refine hi.1.trans_le (Nat.cast_le.mpr (card_le_card ?_))
    intro a h
    obtain ⟨g,hg,rfl⟩:= mem_image.mp h
    exact mem_image.mpr ⟨slopes g,mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem slopes hg)),rfl⟩
  let d:= extent n (Fintype.card ι)
  have hd:d ≤ total n (Fintype.card ι):= by
    unfold total; rw [mul_add,mul_one]; unfold d; omega
  have hu:((pool A (8*n)).card:ℝ) ≤ T^(n+1):= by
    obtain ⟨t,ht,ht',_⟩:= w.visible hi.2
    rw [pow_succ]
    have ht'' : 0 ≤ T:= by linarith [w.scale]
    refine le_trans ?_ ((w.size d hd).trans (mul_le_mul_of_nonneg_right w.limit ht''))
    apply Nat.cast_le.mpr
    unfold A
    rw [← pool_image]
    refine card_le_card_of_surjOn (fun g:Moves F=> (g i).v / t i) ?_
    intro a h
    obtain ⟨s,hs,rfl⟩:= mem_image.mp h
    exact ⟨trans (s*t),w.power hs (by omega) ht,mul_div_cancel_right₀ _ ht'⟩
  obtain ⟨E,hE⟩:= field_depth w.scale h₀ h₁ ha n hu
  refine ⟨E,fun a=> ?_⟩
  unfold A at hE
  rw [hE,← pool_image]
  exact mem_image
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {g h z: Moves F} {s t x: Space F} {i j: ι} {T K: ℝ} {n k: ℕ}
def SplitAt (H:Finset (Moves F)) (n:ℕ) (i j:ι):Prop :=
  ∃ s ∈ pool (seeds H) (8*n+3), s i ≠ 0 ∧ s j = 0
set_option maxHeartbeats 1600000 in
lemma Control.cast_agree (w:Control H B z K T n) (hj:Active H T j)
    (h : ¬SplitAt H n i j) (k:ℕ) :
    ∀ s ∈ pool (seeds H) (8*n), s j = k → s i = k:= by
  obtain ⟨E,hE⟩:= w.field hj
  have he : ∀ a ∈ pool (seeds H) (8*n+1), ∀ b ∈ pool (seeds H) (8*n+1),
      a j = b j → a i = b i:= by
    intro a ha b hb hab
    by_contra hn
    exact h ⟨a-b,pool_sub ha hb,sub_ne_zero.mpr hn,sub_eq_zero.mpr hab⟩
  have h₁:(1:Space F) ∈ pool (seeds H) (8*n) :=
    pool_mem (mem_insert_of_mem (mem_insert_self _ _)) _
  induction k with
  | zero =>
    intro s hs hs'
    simp only [Nat.cast_zero] at *
    exact he _ (pool_succ _ _ hs) 0 (pool_mem (mem_insert_self _ _) _) hs'
  | succ k ih =>
    intro s hs hs'
    obtain ⟨t,ht,ht'⟩:= (hE k).mp (natCast_mem E _)
    have hh:= he s (pool_succ _ _ hs) _ (pool_add ht h₁) (by
      rw [hs',Nat.cast_succ,Pi.add_apply,Pi.one_apply,ht'])
    rw [hh,Pi.add_apply,Pi.one_apply,ih t ht ht',Nat.cast_succ]
lemma Control.split_char (w:Control H B z K T n) (hj:Active H T j)
    (hp:ringChar (F i) ≠ ringChar (F j)):SplitAt H n i j:= by
  by_contra hn
  have hc:= w.cast_agree hj hn (ringChar (F j)) 0 (pool_mem (mem_insert_self _ _) _)
    ((ringChar.spec _ _).mpr dvd_rfl).symm
  exact hp ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar _) (CharP.prime_ringChar _)).mp
    (ringChar.dvd hc.symm))
set_option maxHeartbeats 1600000 in
lemma split_small (hi:Active H T i) (hj:((pot H j).card:ℝ) ≤ T^2) (n:ℕ) :
    SplitAt H n i j:= by
  by_contra hn
  have hh : ∀ g ∈ H, ∀ h ∈ H, (g j).slope = (h j).slope → (g i).slope = (h i).slope:= by
    intro g hg h hh he
    by_contra hc
    exact hn ⟨slopes g - slopes h,pool_sub
      (pool_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hg))) (8*n+1))
      (pool_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hh))) (8*n+1)),
      sub_ne_zero.mpr hc,sub_eq_zero.mpr he⟩
  have he : ∀ a ∈ pot H j, ∃ g ∈ H, (g j).slope = a:= fun _ h=> mem_image.mp h
  choose! g hg h' using he
  refine (not_le.mpr hi.1) (le_trans (Nat.cast_le.mpr
    (card_le_card_of_surjOn (fun a=> (g a i).slope) ?_)) hj)
  intro x hx
  obtain ⟨u,hu,rfl⟩:= mem_image.mp hx
  have ha:(u j).slope ∈ pot H j:= mem_image_of_mem (fun g=> (g j).slope) hu
  exact ⟨_,ha,hh _ (hg _ ha) _ hu (h' _ ha)⟩
def Separates (H:Finset (Moves F)) (T:ℝ) (n:ℕ) :=
  ∀ i, Active H T i → ∀ j, Active H T j → i ≠ j → SplitAt H n i j
lemma Control.distinct (w:Control H B z K T n)
    (hp:Function.Injective (fun i=> ringChar (F i))):Separates H T n :=
  fun _ _ _ hj he=> w.split_char hj (hp.ne he)
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {g h z: Moves F} {s t: Space F} {i j: ι} {T K: ℝ} {n k: ℕ}
set_option maxHeartbeats 1600000 in
lemma isolate_factor (e:Separates H T n) (hi:Active H T i) (I:Finset ι) :
    ∃ s ∈ pool (seeds H) (8*n+3+I.card), s i ≠ 0 ∧
      ∀ j ∈ I, i ≠ j → Noncomm H j → s j = 0:= by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨1,pool_mem (mem_insert_of_mem (mem_insert_self _ _)) _,one_ne_zero,
      fun j hj=> False.elim (notMem_empty _ hj)⟩
  | @insert j I hj ih =>
    obtain ⟨s,hs,hs',he⟩:= ih
    rw [card_insert_of_notMem hj,← add_assoc]
    by_cases h:i ≠ j ∧ Noncomm H j
    · have ht:SplitAt H n i j:= by
        rcases lt_or_ge (T^2) ((pot H j).card:ℝ) with ht | ht
        · exact e _ hi _ ⟨ht,h.2⟩ h.1
        · exact split_small hi ht _
      obtain ⟨t,ht,ht₁,ht₂⟩:= ht
      refine ⟨s*t,pool_mul hs (pool_mono (by omega) ht),mul_ne_zero hs' ht₁,?_⟩
      intro k hk hk' hc
      rw [Pi.mul_apply]
      rcases mem_insert.mp hk with rfl | hk
      · rw [ht₂,mul_zero]
      · rw [he _ hk hk' hc,zero_mul]
    · refine ⟨s,pool_succ _ _ hs,hs',?_⟩
      intro k hk hk' hc
      rcases mem_insert.mp hk with rfl | hk
      · exact False.elim (h ⟨hk',hc⟩)
      · exact he _ hk hk' hc
def Solo (i:ι) (t:Space F):= ∀ j, i ≠ j → t j = 0
def shifts (H:Finset (Moves F)) (k:ℕ):Finset (Space F) :=
  univ.filter fun t=> trans t ∈ H^k
lemma mem_shifts:t ∈ shifts H k ↔ trans t ∈ H^k:= by simp [shifts]
def sectionAt (H:Finset (Moves F)) (k:ℕ) (i:ι) (b:Bool) :=
  (shifts H k).filter (fun t=> b = true → Solo i t)
set_option maxHeartbeats 1600000 in
theorem Control.access (w:Control H B z K T n) (hi:Active H T i)
    (b:Bool) (e:b = true → Separates H T n) :
    ∃ (E:Subfield (F i)) (u:F i), u ≠ 0 ∧
      (∀ g ∈ H, (g i).slope ∈ E) ∧ (∀ a ∈ E, ∃ s ∈ pool (seeds H) (8*n), s i = a) ∧
      (∀ a ∈ E, ∃ t ∈ sectionAt H (extent n (Fintype.card ι)) i b, t i = a*u):= by
  obtain ⟨t,ht,ht',ht''⟩:= w.visible hi.2
  obtain ⟨E,hE⟩:= w.field hi
  obtain ⟨v,hv,hv',hv''⟩ : ∃ v ∈ pool (seeds H) (8*n+3+Fintype.card ι),
      v i ≠ 0 ∧ (b = true → Solo i (v*t)):= by
    by_cases hb:b = true
    · obtain ⟨v,hv,hv',hv''⟩:= isolate_factor (e hb) hi univ
      rw [card_univ] at hv
      refine ⟨v,hv,hv',fun _ j hj=> ?_⟩
      rw [Pi.mul_apply]
      by_cases hc:Noncomm H j
      · rw [hv'' _ (mem_univ _) hj hc,zero_mul]
      · rw [ht'' _ hc,mul_zero]
    · exact ⟨1,pool_mem (mem_insert_of_mem (mem_insert_self _ _)) _,one_ne_zero,
        fun h=> (hb h).elim⟩
  refine ⟨E,(v*t) i,mul_ne_zero hv' ht',?_,fun a=> (hE a).mp,?_⟩
  · intro g hg
    exact (hE _).mpr ⟨slopes g,pool_mem
      (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hg))) _,rfl⟩
  · intro a ha
    obtain ⟨s,hs,rfl⟩:= (hE a).mp ha
    refine ⟨s*(v*t),mem_filter.mpr ⟨mem_shifts.mpr ?_,?_⟩,rfl⟩
    · rw [← mul_assoc]
      exact w.power (pool_mul (pool_mono (by omega) hs) hv) le_rfl ht
    · intro hb j hj
      rw [Pi.mul_apply,hv'' hb j hj,mul_zero]
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {g h z: Moves F} {t x: Space F} {r T K M: ℝ} {n k: ℕ}
variable {D: Finset (Space F)} {a b f: Space F → ℝ}
-- FullDirection
theorem inject_sum {α β:Type*} [DecidableEq β] {A:Finset α} {B:Finset β}
    (e:α → β) (he:Set.MapsTo e ↑A ↑B) (hi:Set.InjOn e ↑A) (f:β → ℝ)
    (h : ∀ x, 0 ≤ f x) : ∑ x ∈ A, f (e x) ≤ ∑ x ∈ B, f x:= by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr he) (fun _ _ _=> h _)
set_option maxHeartbeats 1600000 in
theorem Control.average (w:Control H B z K T n)
    (hk:1+k ≤ total n (Fintype.card ι)) (hD : ∀ t ∈ D, trans t ∈ H^k)
    (p:Moves F → ℝ) (hp : ∀ g, 0 ≤ p g) (hm:0 ≤ M)
    (hs : ∀ g, ∑ t ∈ D, p (g * (trans t)⁻¹) ≤ M) :
    D.card * (∑ g ∈ B, p g) ≤ B.card * T * M:= by
  have hh (t) (ht:t ∈ D):(∑ g ∈ B, p g) ≤ ∑ u ∈ H^(1+k), p (z*u*(trans t)⁻¹):= by
    have he:Set.MapsTo (fun g=> z⁻¹*g*trans t) ↑B ↑(H^(1+k)):= by
      intro g hg
      rw [pow_add,pow_one]
      exact mul_mem_mul (w.c.sub g hg) (hD t ht)
    have hi:Function.Injective (fun g=> z⁻¹*g*trans t) :=
      fun _ _ h=> mul_left_cancel (mul_right_cancel h)
    have h:= inject_sum _ he hi.injOn (fun u=> p (z*u*(trans t)⁻¹)) (fun _=> hp _)
    simp only [← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at h
    exact h
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm]
  have hc:= sum_le_card_nsmul (H^(1+k))
    (fun g=> ∑ t ∈ D, p (z*g*(trans t)⁻¹)) M (fun _ _=> hs _)
  rw [nsmul_eq_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (w.size _ hk) hm)
def absCorr (b a:Space F → ℝ) (g:Moves F):= corr (fun x=> |b x|) (fun x=> |a x|) g
lemma absCorr_nn (b a:Space F → ℝ) (g:Moves F):0 ≤ absCorr b a g :=
  sum_nonneg fun _ _=> mul_nonneg (abs_nonneg _) (abs_nonneg _)
lemma le_absCorr (b a:Space F → ℝ) (g:Moves F) : |corr b a g| ≤ absCorr b a g:= by
  unfold corr
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _=> (abs_mul _ _).le)
lemma sum_absCorr (b a:Space F → ℝ) (g:Moves F)
    (hs : ∀ x, ∑ t ∈ D, |a (x+t)| ≤ M) :
    ∑ t ∈ D, absCorr b a (g * (trans t)⁻¹) ≤ M * mass b:= by
  have he (t:Space F):absCorr b a (g * (trans t)⁻¹) =
      ∑ x, |a (g⁻¹ • x + t)| * |b x|:= by
    unfold absCorr
    rw [← corr_inv]
    simp only [mul_inv_rev, inv_inv, corr, mul_smul, trans_act]
  simp_rw [he]
  rw [sum_comm]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun x _=> ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hs _) (abs_nonneg _)
set_option maxHeartbeats 1600000 in
theorem Control.shift_count (w:Control H B z K T n)
    (hk:1+k ≤ total n (Fintype.card ι)) (hD : ∀ t ∈ D, trans t ∈ H^k)
    (hs : ∀ x, ∑ t ∈ D, |f (x+t)| ≤ M) (hm:0 ≤ M)
    (hf:mass f ≤ r*T) (hr:0 < r) (hb:B ⊆ rich (Moves F) f r T)
    (hp:0 < (B.card:ℝ)) :
    (D.card:ℝ) ≤ T^3*M:= by
  have ht:0 < T:= by linarith [w.scale]
  have h:= w.average hk hD (absCorr f f) (absCorr_nn _ _) (M:=M*(r*T))
    (by positivity) (fun g=> (sum_absCorr f f g hs).trans
      (mul_le_mul_of_nonneg_left hf hm))
  have h' : B.card * (r/T) ≤ ∑ g ∈ B, absCorr f f g:= by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun g hg=> (mem_rich.mp (hb hg)).trans
      ((le_abs_self _).trans (le_absCorr _ _ _))
  apply le_of_mul_le_mul_right _ (show 0 < (B.card:ℝ)*(r/T) by positivity)
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (h.trans ?_)
  apply le_of_eq
  field_simp
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {F: Type*} [Field F] [Fintype F] [DecidableEq F] {U V: Finset F} {x y a b: F}
def base (F:Type*) [Field F] [Fintype F]:= univ.filter (fun x:F=> x ∈ (⊥ : Subfield F))
lemma in_base:x ∈ base F ↔ x ∈ (⊥ : Subfield F):= by simp [base]
lemma base_card (F:Type*) [Field F] [Fintype F]:(base F).card = ringChar F:= by
  let:Fact (Nat.Prime (ringChar F)):= ⟨CharP.prime_ringChar _⟩
  have he:(↥(base F)) ≃ (⊥ : Subfield F) :=
    Equiv.subtypeEquiv (Equiv.refl F) (fun _=> in_base)
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_congr he]
  exact Subfield.card_bot F _
lemma base_nat (hx:x ∈ (⊥ : Subfield F)) : ∃ k:ℕ, (k:F) = x:= by
  let p:= ringChar F
  let:Fact (Nat.Prime p):= ⟨CharP.prime_ringChar _⟩
  let:Algebra (ZMod p) F:= ZMod.algebra F p
  rw [Subfield.bot_eq_of_zMod_algebra p] at hx
  obtain ⟨a,rfl⟩:= hx
  exact ⟨a.val,by rw [← map_natCast (algebraMap (ZMod p) F),ZMod.natCast_zmod_val]⟩
set_option maxHeartbeats 1600000 in
lemma subfield_square {E:Subfield F} (hx:x ∈ E) (hne:x ∉ (⊥ : Subfield F))
    (h : ∀ y ∈ E, y ∈ V):(ringChar F)^2 ≤ V.card:= by
  rw [← base_card,sq,← card_product]
  let P:= (⊥ : Subfield F)
  have he : ∀ a ∈ base F, a ∈ E:= fun _ ha=> (show P ≤ E from bot_le) (in_base.mp ha)
  refine card_le_card_of_injOn (mix x) ?_ ?_
  · intro p hp
    obtain ⟨ha,hb⟩:= mem_product.mp hp
    exact h _ (E.add_mem (he _ ha) (E.mul_mem hx (he _ hb)))
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq hm
    obtain ⟨ha,hb⟩:= mem_product.mp hp
    obtain ⟨hc,hd⟩:= mem_product.mp hq
    change a + x*b = c + x*d at hm
    by_cases he' : b = d
    · rw [he'] at hm
      exact Prod.ext (add_right_cancel hm) he'
    · have hh:x = (c-a)/(b-d):= (eq_div_iff (sub_ne_zero.mpr he')).mpr
        (by linear_combination hm)
      apply False.elim
      apply hne
      rw [hh]
      exact P.div_mem (P.sub_mem (in_base.mp hc) (in_base.mp ha))
        (P.sub_mem (in_base.mp hb) (in_base.mp hd))
def line (x:F):= (base F).image fun a=> a*x
def Ray (U:Finset F):= ∃ x:F, x ≠ 0 ∧ U = line x
lemma mem_line:a ∈ line x ↔ ∃ c ∈ (⊥ : Subfield F), c*x = a:= by
  simp only [line,mem_image,in_base]
lemma Ray.card (h:Ray U):U.card = ringChar F:= by
  obtain ⟨x,hx,rfl⟩:= h
  exact (card_image_of_injOn (mul_left_injective₀ hx).injOn).trans (base_card _)
lemma Ray.zero (h:Ray U):0 ∈ U:= by
  obtain ⟨x,_,rfl⟩:= h
  exact mem_line.mpr ⟨0,zero_mem _,zero_mul _⟩
lemma Ray.sub (h:Ray U) (hx:x ∈ U) (hy:y ∈ U):x-y ∈ U:= by
  obtain ⟨t,_,rfl⟩:= h
  obtain ⟨a,ha,rfl⟩:= mem_line.mp hx
  obtain ⟨b,hb,rfl⟩:= mem_line.mp hy
  exact mem_line.mpr ⟨a-b,sub_mem ha hb,sub_mul _ _ _⟩
lemma Ray.mul (h:Ray U) (ha:a ∈ (⊥ : Subfield F)) (hx:x ∈ U):a*x ∈ U:= by
  obtain ⟨t,_,rfl⟩:= h
  obtain ⟨b,hb,rfl⟩:= mem_line.mp hx
  exact mem_line.mpr ⟨_,mul_mem ha hb,mul_assoc _ _ _⟩
lemma Ray.det (h:Ray U) (hx:x ∈ U) (hx' : x ≠ 0)
    (hy:y ∈ U):y/x ∈ (⊥ : Subfield F):= by
  obtain ⟨t,ht,rfl⟩:= h
  obtain ⟨a,ha,rfl⟩:= mem_line.mp hx
  obtain ⟨b,hb,rfl⟩:= mem_line.mp hy
  rw [mul_div_mul_right _ _ ht]
  exact Subfield.div_mem _ hb ha
lemma Ray.unique (hu:Ray U) (hv:Ray V) (hx:x ∈ U) (hy:x ∈ V) (hn:x ≠ 0):U = V:= by
  refine eq_of_subset_of_card_le ?_ (by rw [hu.card,hv.card])
  intro y h
  simpa only [div_mul_cancel₀ _ hn] using hv.mul (hu.det hx hn h) hy
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {g h z: Moves F} {t x y: Space F} {i j: ι} {r T K M: ℝ} {m n: ℕ}
variable {D: Finset (Space F)} {a b f: Space F → ℝ}
def SliceBound (f:Space F → ℝ) (i:ι) (M:ℝ) :=
  ∀ x, ∑ y:F i, |f (x + Pi.single i y)| ≤ M
lemma Solo.single (h:Solo i t):Pi.single i (t i) = t:= by
  ext j
  by_cases hj:j = i
  · subst j; rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj,h _ (Ne.symm hj)]
lemma SliceBound.sum (h:SliceBound f i M)
    (hD : ∀ t ∈ D, Solo i t) (x:Space F) : ∑ t ∈ D, |f (x+t)| ≤ M:= by
  refine le_trans ?_ (h x)
  have hi:Set.InjOn (fun t:Space F=> t i) ↑D:= by
    intro u hu v hv he
    exact (hD u hu).single.symm.trans ((congrArg (Pi.single i) he).trans (hD v hv).single)
  have hh:= inject_sum _ (fun _ _=> mem_univ _) hi
    (fun y=> |f (x+Pi.single i y)|) (fun _=> abs_nonneg _)
  refine le_trans (le_of_eq ?_) hh
  exact sum_congr rfl fun t ht=> by rw [(hD t ht).single]
lemma total_ge (n m:ℕ):1 + extent n m ≤ total n m:= by
  unfold total
  rw [mul_add,mul_one]; omega
structure Strong (H B:Finset (Moves F)) (z:Moves F) (K T:ℝ) (n:ℕ)
    (f:Space F → ℝ) (r:ℝ):Prop extends Control H B z K T n where
  richB:B ⊆ rich (Moves F) f r T
  pos:0 < r
  many:0 < (B.card:ℝ)
  weightBound:mass f ≤ r*T
lemma Strong.section_count (w:Strong H B z K T n f r) (i:ι) (b:Bool)
    (hm:0 ≤ M) (hs:b = true → SliceBound f i M) (ha:b = false → mass f ≤ M) :
    ((sectionAt H (extent n (Fintype.card ι)) i b).card:ℝ) ≤ T^3*M:= by
  refine w.toControl.shift_count (total_ge _ _) (fun t ht =>
    mem_shifts.mp (mem_filter.mp ht).1) ?_ hm w.weightBound w.pos w.richB w.many
  intro x
  by_cases h:b = false
  · refine le_trans ?_ (ha h)
    exact inject_sum (fun t=> x+t) (fun _ _=> mem_univ _)
      (add_right_injective x).injOn (fun u=> |f u|) (fun _=> abs_nonneg _)
  · have h' : b = true:= by simp_all only [Bool.not_eq_false]
    exact (hs h').sum (D:=sectionAt H (extent n (Fintype.card ι)) i b) (fun t ht=> (mem_filter.mp ht).2 h') x
lemma Strong.prime_slopes (w:Strong H B z K T n f r) (hi:Active H T i)
    (b:Bool) (e:b = true → Separates H T n)
    (hu:((sectionAt H (extent n (Fintype.card ι)) i b).card:ℝ) < (ringChar (F i):ℝ)^2)
    (hg:g ∈ H):(g i).slope ∈ (⊥ : Subfield (F i)):= by
  obtain ⟨E,v,hv,hh,_,ha⟩:= w.toControl.access hi b e
  by_contra hn
  let D:= sectionAt H (extent n (Fintype.card ι)) i b
  have hs : ∀ a ∈ E, a ∈ D.image (fun t=> t i / v):= by
    intro a h
    obtain ⟨t,ht,ht'⟩:= ha a h
    exact mem_image.mpr ⟨t,ht,by rw [ht',mul_div_cancel_right₀ _ hv]⟩
  have h:= (subfield_square (hh _ hg) hn hs).trans card_image_le
  exact (not_le.mpr hu) (by exact_mod_cast h)
structure Direction (H:Finset (Moves F)) (n:ℕ) (i:ι) (V:Finset (F i)):Prop where
  line:Ray V
  move : ∀ y ∈ V, trans (Pi.single i y:Space F) ∈ H^(extent n (Fintype.card ι))
  prime : ∀ g ∈ H, (g i).slope ∈ (⊥ : Subfield (F i))
theorem Strong.direction (w:Strong H B z K T n f r) (hi:Active H T i)
    (e:Separates H T n) (hm:0 ≤ M) (hs:SliceBound f i M)
    (hp:T^3*M < (ringChar (F i):ℝ)^2) :
    ∃ V, Direction H n i V:= by
  obtain ⟨E,v,hv,_,_,ha⟩:= w.toControl.access hi true (fun _=> e)
  have hu:= (w.section_count i true hm (fun _=> hs) (by simp)).trans_lt hp
  refine ⟨line v,⟨v,hv,rfl⟩,?_,fun _=> w.prime_slopes hi true (fun _=> e) hu⟩
  intro y hy
  obtain ⟨c,hc,rfl⟩:= mem_line.mp hy
  obtain ⟨t,ht,ht'⟩:= ha c ((show (⊥ : Subfield (F i)) ≤ E from bot_le) hc)
  obtain ⟨ht,he⟩:= mem_filter.mp ht
  rw [← ht',(he rfl).single]
  exact mem_shifts.mp ht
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
abbrev Twin (F:Type*):= fun _:Bool=> F
variable {F: Type*} [Field F] [Fintype F] [DecidableEq F] {B H: Finset (Moves (Twin F))} {g h z: Moves (Twin F)} {f: Space (Twin F) → ℝ} {r T K: ℝ} {n: ℕ} {i j: Bool}
def Reciprocal (g:Moves (Twin F)):= (g false).slope * (g true).slope = 1
def reciprocal (F:Type*) [Field F]:Subgroup (Moves (Twin F)) where
  carrier:= {g | Reciprocal g}
  mul_mem':= by
    intro x y hx hy
    change Reciprocal x at hx
    change Reciprocal y at hy
    change Reciprocal (x*y)
    simp only [Reciprocal,Pi.mul_apply,Aff1.slope_mul]
    rw [mul_mul_mul_comm,hx,hy,mul_one]
  one_mem':= by change Reciprocal 1; simp [Reciprocal]
  inv_mem':= by
    intro x hx
    change Reciprocal x at hx
    change Reciprocal x⁻¹
    simp only [Reciprocal,Pi.inv_apply,Aff1.slope_inv]
    rw [← mul_inv,hx,inv_one]
lemma Reciprocal.pair (hg:Reciprocal g) (he:i ≠ j) :
    (g i).slope * (g j).slope = 1:= by
  cases i <;> cases j <;> first | contradiction | exact hg | exact (mul_comm _ _).trans hg
set_option maxHeartbeats 1600000 in
lemma Strong.reciprocal_separates (w:Strong H B z K T n f r)
    (h : ∀ g ∈ H, Reciprocal g) (hr:T^3 * (r*T) < (ringChar F:ℝ)^2) :
    Separates H T n:= by
  intro i hi j hj he
  by_contra hn
  have ht:10 ≤ T:= w.scale
  have h₁:0 ≤ T:= by linarith
  have hu:= (w.section_count j false (mul_nonneg w.pos.le h₁) (by simp)
    (fun _=> w.weightBound)).trans_lt hr
  have hp:pot H i ⊆ {1,-1}:= by
    intro x hx
    obtain ⟨g,hg,rfl⟩:= mem_image.mp hx
    have e:= w.prime_slopes hj false (by simp) hu hg
    obtain ⟨k,hk⟩:= base_nat e
    have ha:= w.toControl.cast_agree hj hn k (slopes g)
      (pool_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hg))) _) hk.symm
    have hh:(g i).slope = (g j).slope:= ha.trans hk
    simp only [mem_insert,mem_singleton,← mul_self_eq_one_iff]
    exact (congrArg (fun x=> (g i).slope*x) hh).trans ((h g hg).pair he)
  have hh:((pot H i).card:ℝ) ≤ 2:= by
    have he':= (card_le_card hp).trans (card_insert_le _ _)
    rw [card_singleton] at he'
    exact_mod_cast he'
  nlinarith [hi.1]
set_option maxHeartbeats 1600000 in
theorem Strong.reciprocal_inactive (w:Strong H B z K T n f r)
    (h : ∀ g ∈ H, Reciprocal g) (hr:T^3 * (r*T) < (ringChar F:ℝ)^2)
    (hp:T^4 < (ringChar F:ℝ)) (hs : ∀ i, SliceBound f i T) (i:Bool) :
    ¬Active H T i:= by
  intro hi
  have ht:= w.scale
  have h₁:0 ≤ T:= by linarith
  have he:= w.reciprocal_separates h hr
  have hm:T^3*T < (ringChar F:ℝ)^2:= by
    rw [← pow_succ]
    exact hp.trans_le (le_self_pow₀ (by nlinarith [ten_pow ht (by decide:4 ≠ 0)]) (by decide))
  obtain ⟨V,hv⟩:= w.direction hi he h₁ (hs i) hm
  have hu:= w.section_count i true h₁ (fun _=> hs i) (by simp)
  rw [← pow_succ] at hu
  refine (not_le.mpr hp) (le_trans ?_ hu)
  rw [← hv.line.card]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (Pi.single i) ?_ (Pi.single_injective i).injOn
  intro y hy
  exact mem_filter.mpr ⟨mem_shifts.mpr (hv.move _ hy),fun _ _ hj=> Pi.single_eq_of_ne hj.symm _⟩
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {g h: Moves F} {x y: Space F} {i: ι} {r L: ℝ}
variable {a f: Space F → ℝ}
def Different (x y:Space F):= ∀ i, x i ≠ y i
structure Thin (f:Space F → ℝ) (r L:ℝ):Prop where
  large:10 ≤ L
  dim:(Fintype.card ι:ℝ) ≤ L
  pos:0 < r
  total:mass f ≤ r*L
  bound : ∀ x, |f x| ≤ L
  marginal : ∀ i c, ∑ x with x i = c, |f x| ≤ r/L^8
lemma Thin.positive (h:Thin f r L):0 < L:= by linarith [h.large]
set_option maxHeartbeats 1600000 in
lemma Thin.omit (h:Thin f r L) (g:Moves F) (a:Space F → ℝ)
    (ha : ∀ x, |a x| ≤ L) (x:Space F) :
    ∑ y with ¬Different y x, |a (g • y)| * |f y| ≤ r/L^6:= by
  have hr:= h.pos
  have hl:= h.positive
  let p:= fun i (y:Space F)=> y i = x i
  let w:= fun y=> |a (g • y)| * |f y|
  have hh : ∑ y with ¬Different y x, w y ≤ ∑ i, ∑ y with p i y, w y:= by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun y _=> ?_
    have hn (i):0 ≤ if p i y then w y else 0:= by unfold w; split <;> positivity
    by_cases he : ¬Different y x
    · rw [if_pos he]
      simp only [Different, not_forall, ne_eq, not_not] at he
      obtain ⟨i,hi⟩:= he
      exact le_trans (le_of_eq (if_pos (show p i y from hi)).symm)
        (single_le_sum (fun i _=> hn i) (mem_univ i))
    · rw [if_neg he]
      exact sum_nonneg (fun i _=> hn i)
  apply hh.trans
  have hp (i) : ∑ y with p i y, w y ≤ L * (r/L^8):= by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.marginal i (x i)) hl.le)
    rw [mul_sum]
    exact sum_le_sum fun y _=> mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)
  refine (sum_le_sum (fun i _=> hp i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  refine le_trans (mul_le_mul_of_nonneg_right h.dim (by positivity)) ?_
  apply le_of_eq; field_simp
def wt (f:Space F → ℝ) (g:Moves F) (x:Space F):= |f (g • x)| * |f x|
lemma wt_nn (f:Space F → ℝ) (g:Moves F) (x:Space F):0 ≤ wt f g x :=
  mul_nonneg (abs_nonneg _) (abs_nonneg _)
lemma Thin.matches (h:Thin f r L) (hg:r/L ≤ corr f f g) (x:Space F) :
    r/L^2 ≤ ∑ y with Different y x, wt f g y:= by
  have hr:= h.pos
  have hl:= h.positive
  have hw:r/L ≤ ∑ y, wt f g y:= hg.trans ((le_abs_self _).trans (le_absCorr _ _ _))
  rw [← sum_filter_add_sum_filter_not _ (fun y=> Different y x)] at hw
  have h' : ∑ y with ¬Different y x, wt f g y ≤ r/L^6:= h.omit _ f h.bound x
  have he:r/L^2 + r/L^6 ≤ r/L:= by
    field_simp
    have hp:L^4 ≤ L^5:= pow_le_pow_right₀ (by linarith [h.large]) (by decide)
    have hq:1 ≤ L^4:= one_le_pow₀ (by linarith [h.large])
    nlinarith [mul_le_mul_of_nonneg_right h.large (show 0 ≤ L^4 by positivity)]
  linarith
lemma Thin.twins (h:Thin f r L) (hg:r/L ≤ corr f f g) :
    (r/L^2)^2 ≤ ∑ x, ∑ y with Different y x, wt f g x * wt f g y:= by
  have hr:= h.pos
  have hl:= h.positive
  have hw:r/L^2 ≤ ∑ y, wt f g y:= (div_le_div_of_nonneg_left hr.le hl
    (le_self_pow₀ (by linarith [h.large]) (by decide))).trans (hg.trans
    ((le_abs_self _).trans (le_absCorr _ _ _)))
  rw [sq]
  refine le_trans (mul_le_mul_of_nonneg_right hw (by positivity)) ?_
  rw [sum_mul]
  exact sum_le_sum fun x _=> by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.matches hg _) (wt_nn _ _ _)
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B S: Finset (Moves F)} {g h: Moves F} {x y: Space F} {i: ι} {r L: ℝ}
variable {f: Space F → ℝ} {Z: ℝ}
set_option maxHeartbeats 1600000 in
lemma pair_images (f:Space F → ℝ) (S:Finset (Moves F)) (he:Different y x) :
    ∑ g ∈ S, wt f g x * wt f g y ≤ |f x| * |f y| * mass f ^ 2:= by
  let w:= fun p:Space F × Space F=> |f p.1| * |f p.2|
  have hi:Function.Injective (fun g:Moves F=> (g • x,g • y)):= by
    intro g h he'
    obtain ⟨ha,hb⟩:= Prod.mk.inj he'
    exact funext fun i=> Aff1.eq_of_two (he i) (congrFun hb i) (congrFun ha i)
  have hm:mass f ^ 2 = ∑ p ∈ (univ:Finset (Space F)) ×ˢ univ, w p:= by
    rw [sum_product,sq]
    simp only [mass,w,sum_mul,mul_sum]
    rw [sum_comm]
  rw [hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (inject_sum (A:=S) (B:=univ ×ˢ univ) _ (fun _ _=> mem_product.mpr ⟨mem_univ _,mem_univ _⟩) hi.injOn w
      (fun _=> mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by positivity))
  rw [mul_sum]
  apply le_of_eq
  exact sum_congr rfl fun g _=> by simp only [wt,w]; ring
lemma twin_total (f:Space F → ℝ) (S:Finset (Moves F)) :
    ∑ g ∈ S, ∑ x, ∑ y with Different y x, wt f g x * wt f g y ≤ mass f ^ 4:= by
  rw [sum_comm]
  have hm:mass f ^ 4 = ∑ x, ∑ y, |f x| * |f y| * mass f ^ 2:= by
    simp_rw [← sum_mul,← mul_sum,← sum_mul]
    unfold mass
    ring
  rw [hm]
  refine sum_le_sum fun x _=> ?_
  rw [sum_comm]
  exact (sum_le_sum (fun y h=> pair_images f S (x:=x) (y:=y) (mem_filter.mp h).2)).trans
    (sum_le_univ_sum_of_nonneg fun y=> by positivity)
lemma Thin.rich_upper (h:Thin f r L) (hz:Z ≤ L) (hz' : 0 < Z) :
    ((rich (Moves F) f r Z).card:ℝ) ≤ r^2 * L^10:= by
  have hr:= h.pos
  have hl:= h.positive
  let S:= rich (Moves F) f r Z
  have he:S.card * (r/L^2)^2 ≤ mass f ^ 4:= by
    rw [← nsmul_eq_mul,← sum_const]
    exact le_trans (sum_le_sum fun g hg=> h.twins (g:=g) ((div_le_div_of_nonneg_left hr.le
      hz' hz).trans (mem_rich.mp hg))) (twin_total _ _)
  apply le_of_mul_le_mul_right _ (show 0 < (r/L^2)^2 by positivity)
  refine he.trans ?_
  calc
    _ ≤ (r*L)^4:= by
      have h₀:0 ≤ mass f:= sum_nonneg fun _ _=> abs_nonneg _
      gcongr
      exact h.total
    _ = r^2 * L^8 * (r/L^2)^2:= by field_simp
    _ ≤ _:= by gcongr <;> linarith [h.large]
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {g h z: Moves F} {x y: Space F} {i: ι} {r T K: ℝ} {n k: ℕ}
variable {a b f: Space F → ℝ}
def projected (H:Finset (Moves F)) (i:ι):= H.image fun g=> g i
def Few (H:Finset (Moves F)) (i:ι) (T:ℝ) (c:F i) :=
  ∀ a, a ≠ c → ∀ b, (((projected H i).filter (fun g=> g • a = b)).card:ℝ) ≤ T^2
set_option maxHeartbeats 1600000 in
theorem inactive_few (hi : ¬Active H T i) (ht:10 ≤ T) :
    ∃ c, Few H i T c:= by
  by_cases hp:((pot H i).card:ℝ) ≤ T^2
  · refine ⟨0,fun a _ b=> le_trans (Nat.cast_le.mpr
      (card_le_card_of_injOn Aff1.slope ?_ ?_)) hp⟩
    · intro g hg
      obtain ⟨k,hk,rfl⟩:= mem_image.mp (mem_filter.mp hg).1
      exact mem_image_of_mem (fun k=> (k i).slope) hk
    · intro g hg h hh he
      exact Aff1.eq_of_image he ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
  have hc : ∀ g ∈ projected H i, ∀ h ∈ projected H i, g*h = h*g:= by
    intro g hg h hh
    obtain ⟨l,hl,rfl⟩:= mem_image.mp hg
    obtain ⟨k,hk,rfl⟩:= mem_image.mp hh
    exact by_contra fun h=> hi ⟨lt_of_not_ge hp,l,hl,k,hk,h⟩
  obtain ⟨g,hg,he⟩ : ∃ g ∈ projected H i, g.slope ≠ 1:= by
    by_contra! h
    have ha:pot H i ⊆ {1}:= by
      intro a ha
      obtain ⟨g,hg,rfl⟩:= mem_image.mp ha
      exact mem_singleton.mpr (h _ (mem_image_of_mem (fun g=> g i) hg))
    have h₁:= card_le_card ha
    rw [card_singleton] at h₁
    exact hp (le_trans (Nat.cast_le_one.mpr h₁) (by nlinarith))
  refine ⟨-g.v/(g.slope-1),fun a ha b=> le_trans (Nat.cast_le_one.mpr
    (card_le_one.mpr ?_)) (by nlinarith)⟩
  intro x hx y hy
  exact Aff1.commute_image he ha (hc _ hg _ (mem_filter.mp hx).1)
    (hc _ hg _ (mem_filter.mp hy).1) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
structure Bands (H:Finset (Moves F)) (I:Finset ι) (V : ∀ i, Finset (F i))
    (c:Space F) (T:ℝ) (n:ℕ):Prop where
  large:10 ≤ T
  unit:1 ∈ H
  on : ∀ i ∈ I, Direction H n i (V i)
  off : ∀ i ∉ I, V i = {0} ∧ Few H i T (c i)
def Framed (H:Finset (Moves F)) (T:ℝ) (n:ℕ) :=
  ∃ I V c, Bands H I V c T n
lemma Strong.frame (w:Strong H B z K T n f r)
    (hd : ∀ i, Active H T i → ∃ V, Direction H n i V):Framed H T n:= by
  let I:= univ.filter (Active H T)
  have he (i) : ∃ (V:Finset (F i)) (c:F i), (i ∈ I → Direction H n i V) ∧
      (i ∉ I → V = {0} ∧ Few H i T c):= by
    by_cases hi:Active H T i
    · obtain ⟨V,hV⟩:= hd i hi
      exact ⟨V,0,fun _=> hV,fun h=> (h (mem_filter.mpr ⟨mem_univ _,hi⟩)).elim⟩
    · obtain ⟨c,hc⟩:= inactive_few hi w.scale
      exact ⟨{0},c,fun h=> (hi (mem_filter.mp h).2).elim,fun _=> ⟨rfl,hc⟩⟩
  choose V c hV hc using he
  exact ⟨I,V,c,w.scale,w.c.unit,hV,hc⟩
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {H: Finset (Moves F)} {g h z: Moves F} {s t x y: Space F} {i j: ι} {T: ℝ} {n: ℕ}
variable {a f: Space F → ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F} {X: Finset (Space F)}
def blockSet (V : ∀ i, Finset (F i)):= Fintype.piFinset V
def cell (V : ∀ i, Finset (F i)) (x:Space F):= (blockSet V).image fun t=> x+t
def cells (V : ∀ i, Finset (F i)):= univ.image (cell V)
def vol (V : ∀ i, Finset (F i)):ℝ:= (blockSet V).card
def GoodInput (c:Space F) (I:Finset ι) (x:Space F):= ∀ i ∉ I, x i ≠ c i
lemma mem_block:t ∈ blockSet V ↔ ∀ i, t i ∈ V i:= Fintype.mem_piFinset
lemma mem_cell:y ∈ cell V x ↔ y-x ∈ blockSet V:= by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩:= mem_image.mp h
    rwa [add_sub_cancel_left]
  · intro h
    exact mem_image.mpr ⟨_,h,by abel⟩
namespace Bands
variable (d: Bands H I V c T n)
include d
lemma zero (i):0 ∈ V i:= by
  by_cases hi:i ∈ I
  · exact (d.on _ hi).line.zero
  · rw [(d.off _ hi).1]; exact mem_singleton_self _
lemma sub (i) {x y:F i} (hx:x ∈ V i) (hy:y ∈ V i):x-y ∈ V i:= by
  by_cases hi:i ∈ I
  · exact (d.on _ hi).line.sub hx hy
  · simp [(d.off _ hi).1] at hx hy ⊢
    rw [hx,hy,sub_zero]
lemma block_zero:(0:Space F) ∈ blockSet V:= mem_block.mpr d.zero
lemma vol_pos:0 < vol V:= Nat.cast_pos.mpr (card_pos.mpr ⟨_,d.block_zero⟩)
lemma sub_mem (hx:x ∈ blockSet V) (hy:y ∈ blockSet V):x-y ∈ blockSet V :=
  mem_block.mpr fun i=> d.sub i (mem_block.mp hx _) (mem_block.mp hy _)
lemma add_mem (hx:x ∈ blockSet V) (hy:y ∈ blockSet V):x+y ∈ blockSet V:= by
  simpa using d.sub_mem hx (d.sub_mem d.block_zero hy)
lemma own (x:Space F):x ∈ cell V x:= mem_cell.mpr (by rw [sub_self]; exact d.block_zero)
lemma cell_eq (h:y ∈ cell V x):cell V y = cell V x:= by
  ext z
  rw [mem_cell,mem_cell]
  exact ⟨fun h'=> by simpa using d.add_mem h' (mem_cell.mp h),fun h'=> by
    have ht:= d.sub_mem h' (mem_cell.mp h)
    rwa [show z-x-(y-x) = z-y by abel] at ht⟩
lemma within (hX:X ∈ cells V):x ∈ X ↔ cell V x = X:= by
  obtain ⟨y,_,rfl⟩:= mem_image.mp hX
  exact ⟨d.cell_eq,fun h=> h ▸ d.own x⟩
lemma parallel (hX:X ∈ cells V) (hx:x ∈ X) (hy:y ∈ X):x-y ∈ blockSet V :=
  mem_cell.mp (by rw [(d.within hX).mp hy]; exact hx)
lemma same_off (hX:X ∈ cells V) (hx:x ∈ X) (hy:y ∈ X) (hi:i ∉ I):x i = y i:= by
  have he:= mem_block.mp (d.parallel hX hx hy) i
  rwa [(d.off _ hi).1,mem_singleton,Pi.sub_apply,sub_eq_zero] at he
lemma split_sum (f:Space F → ℝ):(∑ X ∈ cells V, ∑ x ∈ X, f x) = ∑ x, f x:= by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s:=univ) (t:=cells V) (g:=cell V)
    (fun x hx=> mem_image_of_mem _ hx) f)
  refine sum_congr rfl fun X hX=> ?_
  nth_rw 1 [show X = univ.filter (fun x=> cell V x = X) from Finset.ext fun x=> by
    simp only [mem_filter,mem_univ,true_and,d.within hX]]
lemma block_axis {a:F i} (hv:a ∈ V i):(Pi.single i a:Space F) ∈ blockSet V:= by
  apply mem_block.mpr
  intro j
  by_cases h:j = i
  · subst j; rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]; exact d.zero _
lemma move_axis {a:F i} (hv:a ∈ V i) :
    trans (Pi.single i a:Space F) ∈ H^(extent n (Fintype.card ι)):= by
  by_cases hi:i ∈ I
  · exact (d.on _ hi).move _ hv
  · rw [(d.off i hi).1,mem_singleton] at hv
    rw [hv,Pi.single_zero,trans_zero]
    exact one_mem_pow d.unit
end Bands
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {H: Finset (Moves F)} {g h: Moves F} {t x y: Space F} {i: ι} {T: ℝ} {n: ℕ}
variable {a: Space F → ℝ}
variable {I J: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F} {X: Finset (Space F)}
namespace Bands
variable (d: Bands H I V c T n)
include d
lemma block_move (ht:t ∈ blockSet V) :
    trans t ∈ H^(extent n (Fintype.card ι)*Fintype.card ι):= by
  let a:= extent n (Fintype.card ι)
  have h (J:Finset ι) :
      trans (∑ i ∈ J, Pi.single i (t i)) ∈ H^(a*J.card):= by
    induction J using Finset.induction_on with
    | empty=> simp
    | @insert i J hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,mul_add,mul_one,add_comm (a*J.card) a,
        pow_add,trans_add]
      exact mul_mem_mul (d.move_axis (mem_block.mp ht i)) ih
  simpa [a,univ_sum_single] using h univ
omit d in
lemma product_limit (n:ℕ) (ι:Type*) [Fintype ι] :
    1 + extent n (Fintype.card ι)*Fintype.card ι ≤ total n (Fintype.card ι):= by
  unfold total
  rw [mul_add]; omega
lemma act_parallel (hg:g ∈ H) (hX:X ∈ cells V) (hx:x ∈ X) (hy:y ∈ X) :
    g • x - g • y ∈ blockSet V:= by
  refine mem_block.mpr fun i=> ?_
  have he:= mem_block.mp (d.parallel hX hx hy) i
  rw [Pi.sub_apply] at he
  rw [Pi.sub_apply,act_coord,act_coord,Aff1.smul_def,Aff1.smul_def,
    add_sub_add_right_eq_sub,← mul_sub]
  by_cases hi:i ∈ I
  · exact (d.on _ hi).line.mul ((d.on _ hi).prime _ hg) he
  · simp only [(d.off _ hi).1,mem_singleton] at he ⊢
    rw [he,mul_zero]
lemma transport (hg:g ∈ H) (hX:X ∈ cells V) (hx:x ∈ X) (hy:y ∈ X) :
    cell V (g • x) = cell V (g • y) :=
  d.cell_eq (mem_cell.mpr (d.act_parallel hg hX hx hy))
lemma cell_axis {a:F i} (ha:a ∈ V i) (x:Space F) :
    cell V (x+Pi.single i a) = cell V x :=
  d.cell_eq (mem_image.mpr ⟨_,d.block_axis ha,rfl⟩)
lemma axis_set {a:F i} (ha:a ∈ V i) (x:Space F) (hX:X ∈ cells V) :
    x+Pi.single i a ∈ X ↔ x ∈ X:= by
  rw [d.within hX,d.within hX,d.cell_axis ha]
lemma good (hX:X ∈ cells V) (hx:x ∈ X) (hy:y ∈ X)
    (h:GoodInput c I x):GoodInput c I y:= by
  intro i hi
  rw [d.same_off hX hy hx hi]
  exact h i hi
omit d in
lemma shifts_sum (V : ∀ i, Finset (F i)) (a:Space F → ℝ) (x:Space F) :
    (∑ t ∈ blockSet V, a (x+t)) = ∑ y ∈ cell V x, a y :=
  (sum_image (add_right_injective x).injOn).symm
end Bands
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {F: Type*} [Field F] [Fintype F] [DecidableEq F] {V: Finset F} {x y a b: F}
-- LocalVariance
def ways (D:Finset (Aff1 F)) (a b x y:F):ℝ :=
  (D.filter (fun g=> g • a = b ∧ g • x = y)).card
def affineBase (F:Type*) [Field F] [Fintype F]:Finset (Aff1 F) :=
  univ.filter fun g=> g.slope ∈ (⊥ : Subfield F)
lemma base_match {s:F} (hs:s ∈ (⊥ : Subfield F)) (hs' : s ≠ 0) (a b:F) :
    ∃ g ∈ affineBase F, g.slope = s ∧ g • a = b:= by
  let g:Aff1 F:= ⟨Units.mk0 _ hs',b-s*a⟩
  exact ⟨g,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl,by change s*a+(b-s*a) = b; ring⟩
lemma ways_same (a b:F):ways (affineBase F) a b a b = (ringChar F:ℝ)-1:= by
  let D:= (affineBase F).filter fun g=> g • a = b ∧ g • a = b
  have hd:D.card = ((base F).erase 0).card:= by
    refine card_bij (fun g _=> g.slope) ?_ ?_ ?_
    · intro g hg
      exact mem_erase.mpr ⟨g.slope_ne,in_base.mpr (mem_filter.mp (mem_filter.mp hg).1).2⟩
    · intro g hg h hh he
      exact Aff1.eq_of_image he ((mem_filter.mp hg).2.1.trans (mem_filter.mp hh).2.1.symm)
    · intro s hs
      obtain ⟨hs,hb⟩:= mem_erase.mp hs
      obtain ⟨g,hg,he,h⟩:= base_match (in_base.mp hb) hs a b
      exact ⟨g,mem_filter.mpr ⟨hg,h,h⟩,he⟩
  change (D.card:ℝ) = _
  have hh:= card_erase_add_one (show (0:F) ∈ base F from in_base.mpr (zero_mem _))
  rw [← hd,base_card] at hh
  rw [← hh,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
lemma ways_one (h:Ray V) (ha:x-a ∈ V) (hb:y-b ∈ V)
    (hx:a ≠ x) (hy:b ≠ y):ways (affineBase F) a b x y = 1:= by
  let s:= (y-b)/(x-a)
  have hn:s ≠ 0:= div_ne_zero (sub_ne_zero.mpr hy.symm) (sub_ne_zero.mpr hx.symm)
  obtain ⟨g,hg,he,he'⟩:= base_match (h.det ha (sub_ne_zero.mpr hx.symm) hb) hn a b
  have he'' : g • x = y:= by
    rw [Aff1.smul_def] at he' ⊢
    have he₂:g.slope * (x-a) = y-b:= by rw [he,div_mul_cancel₀ _ (sub_ne_zero.mpr hx.symm)]
    linear_combination he' + he₂
  unfold ways
  rw [Nat.cast_eq_one]
  refine card_eq_one.mpr ⟨g,?_⟩
  ext k
  rw [mem_singleton]
  refine ⟨fun hk=> ?_,by rintro rfl; exact mem_filter.mpr ⟨hg,he',he''⟩⟩
  obtain ⟨_,hk₁,hk₂⟩:= mem_filter.mp hk
  exact Aff1.eq_of_two hx (hk₁.trans he'.symm) (hk₂.trans he''.symm)
def delta {α:Type*} [DecidableEq α] (x y:α):ℝ:= if x = y then 1 else 0
theorem ways_formula (h:Ray V) (ha:x-a ∈ V) (hb:y-b ∈ V) :
    ways (affineBase F) a b x y =
      (ringChar F:ℝ) * delta a x * delta b y - delta a x - delta b y + 1:= by
  by_cases hx:a = x
  · subst x
    by_cases hy:b = y
    · subst y
      rw [ways_same]
      simp [delta]
    · have he:((affineBase F).filter fun g=> g • a = b ∧ g • a = y) = ∅:= by
        exact eq_empty_iff_forall_notMem.mpr fun _ hg =>
          hy ((mem_filter.mp hg).2.1.symm.trans (mem_filter.mp hg).2.2)
      simp [ways,delta,he,hy]
  · by_cases hy:b = y
    · subst y
      have he:((affineBase F).filter fun g=> g • a = b ∧ g • x = b) = ∅:= by
        exact eq_empty_iff_forall_notMem.mpr fun g hg=> hx ((MulAction.toPerm g).injective
          ((mem_filter.mp hg).2.1.trans (mem_filter.mp hg).2.2.symm))
      simp [ways,delta,he,hx]
    · simp [ways_one h ha hb hx hy,delta,hx,hy]
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {g h: Moves F} {i: ι}
variable {D: Finset (Space F)} {a b: Space F → ℝ}
variable {U: ∀ i, Finset (Aff1 (F i))} {p q: Space F × Space F}
def countAt (U : ∀ i, Finset (Aff1 (F i))) (p q:Space F × Space F) (i:ι) :=
  ways (U i) (p.1 i) (p.2 i) (q.1 i) (q.2 i)
def joint (a b:Space F → ℝ) (p:Space F × Space F):= a p.1 * b p.2
def earned (a b:Space F → ℝ) (p:Space F × Space F) (g:Moves F) :=
  if g • p.1 = p.2 then joint a b p else 0
lemma sum_earned (a b:Space F → ℝ) (g:Moves F) :
    ∑ p, earned a b p g = corr b a g:= by
  rw [Fintype.sum_prod_type]
  simp [earned,joint,corr,mul_comm]
lemma path_count (U : ∀ i, Finset (Aff1 (F i))) (p q:Space F × Space F) :
    (((Fintype.piFinset U).filter fun g=> g • p.1 = p.2 ∧ g • q.1 = q.2).card:ℝ)
      = ∏ i, countAt U p q i:= by
  let D:= fun i=> (U i).filter (fun g=> g • p.1 i = p.2 i ∧ g • q.1 i = q.2 i)
  have he:((Fintype.piFinset U).filter fun g=> g • p.1 = p.2 ∧ g • q.1 = q.2) =
      Fintype.piFinset D:= by
    ext g
    simp only [D,mem_filter,Fintype.mem_piFinset,funext_iff,act_coord]
    exact ⟨fun h i=> ⟨h.1 i,h.2.1 i,h.2.2 i⟩,fun h =>
      ⟨fun i=> (h i).1,fun i=> (h i).2.1,fun i=> (h i).2.2⟩⟩
  rw [he,Fintype.card_piFinset,Nat.cast_prod]
  rfl
lemma sum_earned_pair (a b:Space F → ℝ) (U : ∀ i, Finset (Aff1 (F i)))
    (p q:Space F × Space F) :
    ∑ g ∈ Fintype.piFinset U, earned a b p g * earned a b q g =
      joint a b p * (joint a b q * ∏ i, countAt U p q i):= by
  rw [← path_count,← sum_boole,mul_sum,mul_sum]
  refine sum_congr rfl fun g _=> ?_
  by_cases hp:g • p.1 = p.2 <;> by_cases hq:g • q.1 = q.2 <;> simp [earned,hp,hq]
theorem product_moment (a b:Space F → ℝ) (U : ∀ i, Finset (Aff1 (F i))) :
    ∑ g ∈ Fintype.piFinset U, corr b a g ^ 2 =
      ∑ p, joint a b p * ∑ q, joint a b q * ∏ i, countAt U p q i:= by
  calc
    _ = ∑ g ∈ Fintype.piFinset U, ∑ p, ∑ q, earned a b p g * earned a b q g:= by
      refine sum_congr rfl fun g _=> ?_
      simp_rw [← mul_sum,← sum_mul,sum_earned,sq]
    _ = _:= by
      rw [sum_comm]
      refine sum_congr rfl fun p _=> ?_
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun q _=> sum_earned_pair _ _ _ _ _
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {H: Finset (Moves F)} {h: Moves F} {t x y: Space F} {i: ι} {T: ℝ} {n k: ℕ}
variable {a b f: Space F → ℝ} {W: ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F} {X: Finset (Space F)}
variable {U: ∀ i, Finset (Aff1 (F i))} {q: Space F × Space F}
def Center (f:Space F → ℝ) (i:ι) (U:Finset (F i)) :=
  ∀ x, (∑ t ∈ U, f (x+Pi.single i t)) = 0
def OnBlock (f:Space F → ℝ) (X:Finset (Space F)) :=
  ∀ x, f x ≠ 0 → x ∈ X
def restrictTo (X:Finset (Space F)) (f:Space F → ℝ) (x:Space F) :=
  if x ∈ X then f x else 0
lemma on_restrict (X:Finset (Space F)) (f:Space F → ℝ):OnBlock (restrictTo X f) X:= by
  intro x hx
  by_contra h
  exact hx (if_neg h)
lemma Bands.restrict_center (d:Bands H I V c T n) (hX:X ∈ cells V)
    (ha:Center a i (V i)):Center (restrictTo X a) i (V i):= by
  intro x
  have he:(∑ t ∈ V i, restrictTo X a (x+Pi.single i t)) =
      ∑ t ∈ V i, if x ∈ X then a (x+Pi.single i t) else 0:= by
    refine sum_congr rfl fun t ht=> ?_
    simp only [restrictTo,d.axis_set ht x hX]
  rw [he,sum_ite_irrel,ha,sum_const_zero,ite_self]
lemma Center.cancel {W:Finset (F i)} (h:Center f i W) (hw:W.Nonempty)
    (k:Space F → ℝ) (hk : ∀ x, ∀ t ∈ W, k (x + Pi.single i t) = k x) :
    (∑ x, f x * k x) = 0:= by
  have hm:(W.card:ℝ) ≠ 0:= Nat.cast_ne_zero.mpr (card_pos.mpr hw).ne'
  apply mul_left_cancel₀ hm
  rw [← nsmul_eq_mul,← sum_const,mul_zero]
  have he (t) (ht:t ∈ W) :
      (∑ x, f x * k x) = ∑ x, f (x+Pi.single i t) * k x:= by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i t)) (fun x=> f x * k x)]
    exact sum_congr rfl fun x _=> congrArg _ (hk _ _ ht)
  rw [sum_congr rfl he,sum_comm]
  exact sum_eq_zero fun x _=> by rw [← sum_mul,h x,zero_mul]
lemma Center.first {W:Finset (F i)} (h:Center a i W) (hw:W.Nonempty)
    (k:Space F × Space F → ℝ)
    (hk : ∀ x y, ∀ t ∈ W, k (x + Pi.single i t,y) = k (x,y)) :
    (∑ q, joint a b q * k q) = 0:= by
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_eq_zero fun y _=> by
    simp only [joint,mul_assoc]
    exact h.cancel hw (fun x=> b y * k (x,y)) (fun _ _ ht=> by rw [hk _ _ _ ht])
lemma Center.second {W:Finset (F i)} (h:Center b i W) (hw:W.Nonempty)
    (k:Space F × Space F → ℝ)
    (hk : ∀ x y, ∀ t ∈ W, k (x,y + Pi.single i t) = k (x,y)) :
    (∑ q, joint a b q * k q) = 0:= by
  rw [Fintype.sum_prod_type]
  exact sum_eq_zero fun x _=> by
    simp only [joint,mul_comm (a x),mul_assoc]
    exact h.cancel hw (fun y=> k (x,y) * a x) (fun _ _ ht=> by rw [hk _ _ _ ht])
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {h: Moves F} {x y: Space F} {i j: ι}
variable {a b: Space F → ℝ}
variable {J: Finset ι} {V: ∀ i, Finset (F i)}
variable {U: ∀ i, Finset (Aff1 (F i))} {p q: Space F × Space F}
def diagAt (p q:Space F × Space F) (i:ι) :=
  (ringChar (F i):ℝ) * delta (p.1 i) (q.1 i) * delta (p.2 i) (q.2 i)
def ker (U : ∀ i, Finset (Aff1 (F i))) (J:Finset ι) (p q:Space F × Space F) (i:ι) :=
  if i ∈ J then diagAt p q i else countAt U p q i
def rest (U : ∀ i, Finset (Aff1 (F i))) (J:Finset ι) (p:Space F × Space F)
    (i:ι) (q:Space F × Space F):= ∏ j ∈ univ.erase i, ker U J p q j
lemma rest_eq {q' : Space F × Space F}
    (h : ∀ j, j ≠ i → q.1 j = q'.1 j ∧ q.2 j = q'.2 j) :
    rest U J p i q = rest U J p i q':= by
  refine prod_congr rfl fun j hj=> ?_
  obtain ⟨h₁,h₂⟩:= h j (mem_erase.mp hj).1
  rw [ker,ker,diagAt,diagAt,countAt,countAt,h₁,h₂]
lemma rest_left (U : ∀ i, Finset (Aff1 (F i))) (J:Finset ι)
    (p:Space F × Space F) (x y:Space F) (v:F i) :
    rest U J p i (x+Pi.single i v,y) = rest U J p i (x,y):= by
  refine rest_eq (fun j hj=> ?_)
  exact ⟨by simp [Pi.single_eq_of_ne hj],rfl⟩
lemma rest_right (U : ∀ i, Finset (Aff1 (F i))) (J:Finset ι)
    (p:Space F × Space F) (x y:Space F) (v:F i) :
    rest U J p i (x,y+Pi.single i v) = rest U J p i (x,y):= by
  refine rest_eq (fun j hj=> ?_)
  exact ⟨rfl,by simp [Pi.single_eq_of_ne hj]⟩
lemma ker_insert (U : ∀ i, Finset (Aff1 (F i))) (J:Finset ι)
    (p q:Space F × Space F) (i:ι) :
    (∏ j, ker U (insert i J) p q j) = diagAt p q i * rest U J p i q:= by
  rw [← mul_prod_erase _ _ (mem_univ i),show ker U (insert i J) p q i = diagAt p q i by
    simp [ker]]
  exact congrArg _ (prod_congr rfl fun j hj=> by
    simp only [ker,mem_insert,(mem_erase.mp hj).1,false_or])
set_option maxHeartbeats 1600000 in
lemma cancel_ways (p:Space F × Space F) (J:Finset ι) (hi:i ∉ J)
    (U : ∀ i, Finset (Aff1 (F i))) (ha:Center a i (V i)) (hb:Center b i (V i))
    (hv:Ray (V i)) (hu:U i = affineBase (F i))
    (h : ∀ q, joint a b q ≠ 0 → q.1 i - p.1 i ∈ V i ∧ q.2 i - p.2 i ∈ V i) :
    (∑ q, joint a b q * ∏ j, ker U J p q j) =
      ∑ q, joint a b q * ∏ j, ker U (insert i J) p q j:= by
  let w:= rest U J p i
  have hw:(V i).Nonempty:= ⟨0,hv.zero⟩
  have hc:= ha.first (b:=b) hw w (fun _ _ _ _=> rest_left _ _ _ _ _ _)
  have hd:= ha.first (b:=b) hw (fun q=> delta (p.2 i) (q.2 i) * w q)
    (fun x y v _=> by unfold w; rw [rest_left])
  have he:= hb.second (a:=a) hw (fun q=> delta (p.1 i) (q.1 i) * w q)
    (fun x y v _=> by unfold w; rw [rest_right])
  nth_rw 1 [← sub_zero (∑ q, joint a b q * ∏ j, ker U (insert i J) p q j)]
  rw [← he]
  conv_rhs=> rw [← sub_zero (_ - _), ← hd, ← add_zero (_ - _), ← hc]
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _=> ?_
  by_cases hq:joint a b q = 0
  · simp [hq]
  rw [ker_insert,← mul_prod_erase _ _ (mem_univ i),ker,if_neg hi,countAt,hu,
    ways_formula hv (h q hq).1 (h q hq).2]
  unfold w rest diagAt
  ring
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {H: Finset (Moves F)} {g h: Moves F} {i: ι} {T: ℝ} {n: ℕ}
variable {D: Finset (Space F)} {a b: Space F → ℝ}
variable {I J: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F} {X Y: Finset (Space F)}
variable {U: ∀ i, Finset (Aff1 (F i))} {p q: Space F × Space F}
def allowance (H:Finset (Moves F)) (I:Finset ι) (i:ι) :=
  if i ∈ I then affineBase (F i) else projected H i
lemma Bands.in_product (d:Bands H I V c T n) :
    H ⊆ Fintype.piFinset (allowance H I):= by
  intro g hg
  refine Fintype.mem_piFinset.mpr fun i=> ?_
  by_cases hi:i ∈ I
  · rw [allowance,if_pos hi]
    exact mem_filter.mpr ⟨mem_univ _,(d.on _ hi).prime _ hg⟩
  · rw [allowance,if_neg hi]
    exact mem_image_of_mem (fun g=> g i) hg
lemma Bands.local_diag (d:Bands H I V c T n) (p:Space F × Space F)
    (h:GoodInput c I p.1) :
    ∏ i, ker (allowance H I) I p p i ≤ vol V * (T^2)^Fintype.card ι:= by
  have he:vol V * (T^2)^Fintype.card ι = ∏ i, (V i).card * T^2:= by
    rw [prod_mul_distrib,prod_const,card_univ,vol,blockSet,Fintype.card_piFinset,Nat.cast_prod]
  rw [he]
  have hi (i):0 ≤ ker (allowance H I) I p p i:= by
    by_cases h:i ∈ I
    · simp [ker,h,diagAt,delta]
    · rw [ker,if_neg h,countAt,ways]
      exact Nat.cast_nonneg _
  refine prod_le_prod (fun i _=> hi i) fun i _=> ?_
  by_cases h' : i ∈ I
  · rw [ker,if_pos h',diagAt,(d.on _ h').line.card]
    simp only [delta,if_true,mul_one]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith [d.large])
  · rw [ker,if_neg h',countAt,allowance,if_neg h',ways,(d.off _ h').1]
    simpa using (d.off _ h').2 _ (h i h') (p.2 i)
lemma Bands.local_zero (d:Bands H I V c T n) (hX:X ∈ cells V) (hY:Y ∈ cells V)
    (hp:p.1 ∈ X ∧ p.2 ∈ Y) (hq:q.1 ∈ X ∧ q.2 ∈ Y) (he:q ≠ p) :
    ∏ i, ker U I p q i = 0:= by
  by_contra hn
  apply he
  have hv (i):q.1 i = p.1 i ∧ q.2 i = p.2 i:= by
    by_cases hi:i ∈ I
    · by_contra hu
      apply hn
      refine prod_eq_zero (mem_univ i) ?_
      rw [ker,if_pos hi,diagAt]
      rcases not_and_or.mp hu with hh | hh <;> simp [delta,Ne.symm hh]
    · exact ⟨d.same_off hX hq.1 hp.1 hi,d.same_off hY hq.2 hp.2 hi⟩
  exact Prod.ext (funext fun i=> (hv i).1) (funext fun i=> (hv i).2)
lemma joint_mem (ha:OnBlock a X) (hb:OnBlock b Y) (hp:joint a b p ≠ 0) :
    p.1 ∈ X ∧ p.2 ∈ Y:= by
  rw [joint,mul_ne_zero_iff] at hp
  exact ⟨ha _ hp.1,hb _ hp.2⟩
set_option maxHeartbeats 1600000 in
lemma Bands.diagonalize (d:Bands H I V c T n) (hX:X ∈ cells V) (hY:Y ∈ cells V)
    (ha:OnBlock a X) (hb:OnBlock b Y) (ca : ∀ i ∈ I, Center a i (V i))
    (cb : ∀ i ∈ I, Center b i (V i)) (hp:p.1 ∈ X ∧ p.2 ∈ Y) :
    (∑ q, joint a b q * ∏ i, countAt (allowance H I) p q i) =
      joint a b p * ∏ i, ker (allowance H I) I p p i:= by
  let D:= allowance H I
  have h (J:Finset ι) (hj:J ⊆ I) :
      (∑ q, joint a b q * ∏ i, countAt D p q i) =
      ∑ q, joint a b q * ∏ i, ker D J p q i:= by
    induction J using Finset.induction_on with
    | empty=> simp only [ker,notMem_empty,if_false]
    | @insert i J hi ih =>
      obtain ⟨hi',hj⟩:= insert_subset_iff.mp hj
      refine (ih hj).trans (cancel_ways p J hi D (ca _ hi') (cb _ hi')
        (d.on _ hi').line (if_pos hi') ?_)
      intro q hq
      obtain ⟨hx,hy⟩:= joint_mem ha hb hq
      exact ⟨mem_block.mp (d.parallel hX hx hp.1) _,mem_block.mp (d.parallel hY hy hp.2) _⟩
  rw [h I Subset.rfl]
  refine sum_eq_single_of_mem p (mem_univ _) fun q _ he=> ?_
  by_cases hq:joint a b q = 0
  · exact mul_eq_zero_of_left hq _
  · exact mul_eq_zero_of_right _ (d.local_zero hX hY hp (joint_mem ha hb hq) he)
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {H: Finset (Moves F)} {g h: Moves F} {x: Space F} {i: ι} {T: ℝ} {n: ℕ}
variable {a b f: Space F → ℝ} {Z: ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F} {X Y: Finset (Space F)}
variable {p: Space F × Space F}
lemma joint_mass (a b:Space F → ℝ) :
    (∑ p, joint a b p ^ 2) = sqMass a * sqMass b:= by
  rw [Fintype.sum_prod_type]
  simp_rw [joint,mul_pow,← mul_sum,← sum_mul]
  rfl
theorem Bands.pair_variance (d:Bands H I V c T n) (hX:X ∈ cells V) (hY:Y ∈ cells V)
    (ha:OnBlock a X) (hb:OnBlock b Y) (ca : ∀ i ∈ I, Center a i (V i))
    (cb : ∀ i ∈ I, Center b i (V i)) (hx : ∀ x ∈ X, GoodInput c I x) :
    ∑ g ∈ H, corr b a g ^ 2 ≤ sqMass a * sqMass b * (vol V * (T^2)^Fintype.card ι):= by
  apply le_trans (sum_le_sum_of_subset_of_nonneg d.in_product (fun _ _ _=> sq_nonneg _))
  rw [product_moment,← joint_mass,sum_mul]
  refine sum_le_sum fun p _=> ?_
  by_cases he:joint a b p = 0
  · simp [he]
  obtain hp:= joint_mem ha hb he
  rw [d.diagonalize hX hY ha hb ca cb hp,← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_left (d.local_diag p (hx _ hp.1)) (sq_nonneg _)
lemma sqMass_restrict (f:Space F → ℝ) (X:Finset (Space F)) :
    sqMass (restrictTo X f) = ∑ x ∈ X, f x ^ 2:= by
  simp [sqMass,restrictTo,ite_pow]
lemma Bands.sqMass_sum (d:Bands H I V c T n) (f:Space F → ℝ) :
    (∑ X ∈ cells V, sqMass (restrictTo X f)) = sqMass f:= by
  simp_rw [sqMass_restrict]
  exact d.split_sum _
set_option maxHeartbeats 1600000 in
lemma Bands.restrict_split (d:Bands H I V c T n) (hX:X ∈ cells V) (ha:OnBlock a X)
    (b:Space F → ℝ) (hg:g ∈ H) :
    corr b a g ^ 2 = ∑ Y ∈ cells V, corr (restrictTo Y b) a g ^ 2:= by
  obtain ⟨x,hx⟩ : X.Nonempty:= by
    obtain ⟨x,_,rfl⟩:= mem_image.mp hX
    exact ⟨x,d.own _⟩
  let Y:= cell V (g • x)
  rw [sum_eq_single_of_mem Y (mem_image_of_mem _ (mem_univ _))]
  · congr 1
    refine sum_congr rfl fun u _=> ?_
    by_cases hu:a u = 0
    · simp [hu]
    · have h:g • u ∈ Y:= mem_cell.mpr (d.act_parallel hg hX (ha _ hu) hx)
      rw [restrictTo,if_pos h]
  · intro Z hZ he
    suffices hh:corr (restrictTo Z b) a g = 0 by rw [hh,zero_pow (by decide)]
    refine sum_eq_zero fun u _=> ?_
    by_cases hu:a u = 0
    · simp [hu]
    · have h:g • u ∉ Z:= fun h=> he (((d.within hZ).mp h).symm.trans
        (d.transport hg hX (ha _ hu) hx))
      rw [restrictTo,if_neg h,zero_mul]
theorem Bands.variance (d:Bands H I V c T n) (hX:X ∈ cells V)
    (ca : ∀ i ∈ I, Center a i (V i)) (cb : ∀ i ∈ I, Center b i (V i))
    (hx : ∀ x ∈ X, GoodInput c I x) :
    ∑ g ∈ H, corr b (restrictTo X a) g ^ 2 ≤
      sqMass (restrictTo X a) * sqMass b * (vol V * (T^2)^Fintype.card ι):= by
  rw [sum_congr rfl (fun g hg=> d.restrict_split hX (on_restrict X a) b hg),sum_comm,
    ← d.sqMass_sum b,mul_sum,sum_mul]
  exact sum_le_sum fun Y hY=> d.pair_variance hX hY (on_restrict _ _) (on_restrict _ _)
    (fun _ hi=> d.restrict_center hX (ca _ hi))
    (fun _ hi=> d.restrict_center hY (cb _ hi)) hx
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {H: Finset (Moves F)} {g h: Moves F} {t x y: Space F} {i: ι} {r T: ℝ} {n: ℕ}
variable {a b f: Space F → ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F} {X: Finset (Space F)}
-- GuardCount
def blockMass (f:Space F → ℝ) (X:Finset (Space F)):= ∑ x ∈ X, |f x|
def dense (a:Space F → ℝ) (V : ∀ i, Finset (F i)) (T:ℝ) (c:Space F)
    (I:Finset ι):= (cells V).filter fun X =>
  vol V / T^6 ≤ blockMass a X ∧ ∀ x ∈ X, GoodInput c I x
def sparse (a:Space F → ℝ) (V : ∀ i, Finset (F i)) (T:ℝ) (x:Space F) :=
  if blockMass a (cell V x) < vol V / T^6 then a x else 0
def mainPay (a b:Space F → ℝ) (V : ∀ i, Finset (F i)) (T:ℝ) (c:Space F)
    (I:Finset ι) (g:Moves F) :=
  ∑ X ∈ dense a V T c I, corr b (restrictTo X a) g
namespace Bands
variable (d: Bands H I V c T n)
include d
lemma dense_card (a:Space F → ℝ) :
    (dense a V T c I).card * (vol V / T^6) ≤ mass a:= by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (g:=blockMass a) (fun _ h=> (mem_filter.mp h).2.1)) ?_
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    sum_nonneg fun _ _=> abs_nonneg _))
  exact (d.split_sum fun x=> |a x|).le
lemma sparse_bound (a:Space F → ℝ) (x:Space F) :
    ∑ t ∈ blockSet V, |sparse a V T (x+t)| ≤ vol V / T^6:= by
  rw [shifts_sum V (fun x=> |sparse a V T x|)]
  by_cases h:blockMass a (cell V x) < vol V / T^6
  · refine le_trans (sum_le_sum (g:=fun y=> |a y|) ?_) h.le
    exact fun y hy=> by rw [sparse,d.cell_eq hy,if_pos h]
  · have hh:(∑ y ∈ cell V x, |sparse a V T y|) = 0 :=
      sum_eq_zero fun y hy=> by rw [sparse,d.cell_eq hy,if_neg h,abs_zero]
    rw [hh]
    exact div_nonneg d.vol_pos.le (by positivity)
lemma pay_eq (a b:Space F → ℝ) (g:Moves F) :
    mainPay a b V T c I g =
      ∑ x, if cell V x ∈ dense a V T c I then b (g • x)*a x else 0:= by
  rw [← d.split_sum (fun x=> if cell V x ∈ dense a V T c I then b (g • x)*a x else 0)]
  unfold mainPay
  have he (X) (hX:X ∈ cells V) :
      (∑ x ∈ X, if cell V x ∈ dense a V T c I then b (g • x)*a x else 0) =
      if X ∈ dense a V T c I then corr b (restrictTo X a) g else 0:= by
    rw [show corr b (restrictTo X a) g = ∑ x ∈ X, b (g • x)*a x by
      simp [corr,restrictTo,mul_ite]]
    calc
      _ = ∑ x ∈ X, if X ∈ dense a V T c I then b (g • x)*a x else 0 :=
        sum_congr rfl fun x hx=> by rw [(d.within hX).mp hx]
      _ = _:= by rw [sum_ite_irrel,sum_const_zero]
  rw [sum_congr rfl he,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show dense a V T c I ⊆ cells V from filter_subset _ _)]
set_option maxHeartbeats 1600000 in
lemma pay_lower (ha:Thin a r T) (hb:Thin b r T) (g:Moves F) :
    corr b a g ≤ mainPay a b V T c I g + absCorr b (sparse a V T) g + r/T^6:= by
  refine le_trans ?_ (add_le_add le_rfl (ha.omit g b hb.bound c))
  rw [d.pay_eq,corr,absCorr,corr,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _=> ?_
  by_cases hx:cell V x ∈ dense a V T c I
  · rw [if_pos hx]
    apply le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
    split <;> positivity
  rw [if_neg hx,zero_add]
  have he:b (g • x)*a x ≤ |b (g • x)| * |a x|:= (le_abs_self _).trans (abs_mul _ _).le
  by_cases h:Different x c
  · have h' : blockMass a (cell V x) < vol V / T^6:= by
      by_contra! h'
      have hm:cell V x ∈ cells V:= mem_image_of_mem _ (mem_univ _)
      exact hx (mem_filter.mpr ⟨hm,h',fun y hy=> d.good hm (d.own x) hy (fun i _=> h i)⟩)
    rw [sparse,if_pos h',if_neg (not_not.mpr h),add_zero]
    exact he
  · rw [if_pos h]
    exact he.trans (le_add_of_nonneg_left (by positivity))
end Bands
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {g z: Moves F} {t: Space F} {i: ι} {r T K: ℝ} {n: ℕ}
variable {a b: Space F → ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F} {X: Finset (Space F)}
structure Guard (H B:Finset (Moves F)) (z:Moves F) (K T:ℝ) (n:ℕ)
    (I:Finset ι) (V : ∀ i, Finset (F i)) (c:Space F) (a b:Space F → ℝ) (r:ℝ)
    : Prop where
  w:Control H B z K T n
  d:Bands H I V c T n
  ha:Thin a r T
  hb:Thin b r T
  ca : ∀ i ∈ I, Center a i (V i)
  cb : ∀ i ∈ I, Center b i (V i)
  sa:sqMass a ≤ r*T
  sb:sqMass b ≤ r*T
  work : ∀ g ∈ B, r/T ≤ corr b a (z⁻¹*g)
namespace Guard
variable (u: Guard H B z K T n I V c a b r)
include u
lemma sparse_cost :
    ∑ g ∈ B, absCorr b (sparse a V T) (z⁻¹*g) ≤ B.card * (r/T^4):= by
  have hv:= u.d.vol_pos
  have hr:= u.ha.pos
  have ht:= u.ha.positive
  let p:= fun g=> absCorr b (sparse a V T) (z⁻¹*g)
  have hh (g) :
      ∑ t ∈ blockSet V, p (g * (trans t)⁻¹) ≤ vol V / T^6 * (r*T):= by
    unfold p
    simp_rw [← mul_assoc z⁻¹ g]
    exact (sum_absCorr b _ _ (u.d.sparse_bound a)).trans
      (mul_le_mul_of_nonneg_left u.hb.total (by positivity))
  have hm:= u.w.average (Bands.product_limit _ ι) (fun _=> u.d.block_move)
    p (fun _=> absCorr_nn _ _ _) (by positivity) hh
  apply le_of_mul_le_mul_left _ hv
  refine hm.trans (le_of_eq ?_)
  field_simp
lemma main_cost :
    B.card * (r/T^2) ≤ ∑ g ∈ B, mainPay a b V T c I (z⁻¹*g):= by
  have hh : ∀ g ∈ B, r/T ≤ mainPay a b V T c I (z⁻¹*g) +
      absCorr b (sparse a V T) (z⁻¹*g) + r/T^6:= fun g hg =>
    (u.work g hg).trans (u.d.pay_lower u.ha u.hb _)
  have hc:= sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at hc
  have ht:= u.ha.positive
  have hr:= u.ha.pos
  have hl:= u.ha.large
  have h' : r/T^2 + r/T^4 + r/T^6 ≤ r/T:= by
    field_simp
    have hp:1 ≤ T^4:= one_le_pow₀ (by linarith)
    have hq:T^2 ≤ T^4:= pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ T^4 by positivity)]
  linarith only [hc,u.sparse_cost,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg B.card)]
set_option maxHeartbeats 1600000 in
lemma second :
    (∑ g ∈ B, ∑ X ∈ dense a V T c I, corr b (restrictTo X a) (z⁻¹*g) ^ 2) ≤
      (r*T)*(r*T)*(vol V * (T^2)^Fintype.card ι):= by
  have hv:= u.d.vol_pos
  have ht:= u.ha.positive
  have hr:= u.ha.pos
  have he (X) (hX:X ∈ dense a V T c I) :
      ∑ g ∈ B, corr b (restrictTo X a) (z⁻¹*g) ^ 2 ≤
      sqMass (restrictTo X a) * sqMass b * (vol V * (T^2)^Fintype.card ι):= by
    obtain ⟨hX,_,hx⟩:= mem_filter.mp hX
    refine le_trans ?_ (u.d.variance hX u.ca u.cb hx)
    exact inject_sum _ (fun g hg=> u.w.c.sub _ hg) (mul_right_injective z⁻¹).injOn
      (fun g=> corr b (restrictTo X a) g ^ 2) (fun _=> sq_nonneg _)
  rw [sum_comm]
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine mul_le_mul ?_ u.sb (sqMass_nn b) (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (show dense a V T c I ⊆ cells V from filter_subset _ _)
    (fun _ _ _=> sqMass_nn _)).trans ((u.d.sqMass_sum _).le.trans u.sa)
end Guard
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {h z: Moves F} {i: ι} {r T K: ℝ} {n: ℕ}
variable {D: Finset (Space F)} {a b: Space F → ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F}
namespace Guard
variable (u: Guard H B z K T n I V c a b r)
include u
set_option maxHeartbeats 1600000 in
theorem bound (hp:0 < (B.card:ℝ)):(B.card:ℝ) ≤ r * T^(13+2*Fintype.card ι):= by
  have hv:= u.d.vol_pos
  have ht:= u.ha.positive
  have hr:= u.ha.pos
  let D:= dense a V T c I
  let p:= fun v:Moves F × Finset (Space F)=> corr b (restrictTo v.2 a) (z⁻¹*v.1)
  let Q:= (r*T)*(r*T)*(vol V*(T^2)^Fintype.card ι)
  have hd:(D.card:ℝ) ≤ r*T^7 / vol V:= by
    rw [le_div_iff₀ hv]
    have h:= (u.d.dense_card a).trans u.ha.total
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h
    exact h.trans (by rw [pow_succ' T 6,mul_assoc])
  have hc:= sum_mul_sq_le_sq_mul_sq (B ×ˢ D) (fun _=> (1:ℝ)) p
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul,
    sum_product] at hc
  have hu:(B.card * (r/T^2))^2 ≤ B.card * (r*T^7 / vol V) * Q:= by
    refine le_trans (pow_le_pow_left₀ (by positivity) u.main_cost 2) ?_
    refine hc.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd hp.le) u.second
      (sum_nonneg fun _ _=> sum_nonneg fun _ _=> sq_nonneg _) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (B.card:ℝ)*(r/T^2)^2 by positivity)
  rw [show (B.card:ℝ)*(r/T^2)^2*B.card = (B.card*(r/T^2))^2 by ring]
  refine hu.trans (le_of_eq ?_)
  unfold Q
  rw [pow_add,pow_mul]
  field_simp
end Guard
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {g h: Moves F} {x y: Space F} {i j: ι} {r T M: ℝ}
variable {a b: Space F → ℝ}
variable {c: Space F} {X: Finset (Space F)}
variable {P A C: ℝ}
-- CenterAll
inductive Test (r P:ℝ) (X:Finset (Space F)):ℝ → Prop
  | any:Test r P X r
  | one (h : ∀ x ∈ X, ∀ y ∈ X, x = y):Test r P X 1
  | fix (i:ι) (h : ∀ x ∈ X, ∀ y ∈ X, x i = y i):Test r P X (r/P)
  | rest (i:ι) (h : ∀ x ∈ X, ∀ y ∈ X, ∀ j, i ≠ j → x j = y j) :
      Test r P X (ringChar (F i))
def Caps (a:Space F → ℝ) (r P A:ℝ) :=
  ∀ X M, Test r P X M → blockMass a X ≤ M*A
def pull (g:Moves F) (a:Space F → ℝ) (x:Space F):= a (g • x)
lemma Test.move (h:Test r P X M) (g:Moves F):Test r P (X.image (g • ·)) M:= by
  cases h with
  | any=> exact .any
  | one h =>
    apply Test.one
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩:= mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:= mem_image.mp hy
    rw [h _ ha _ hb]
  | fix i h =>
    apply Test.fix
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩:= mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:= mem_image.mp hy
    rw [act_coord,act_coord,h _ ha _ hb]
  | rest i h =>
    apply Test.rest
    intro x hx y hy j hj
    obtain ⟨a,ha,rfl⟩:= mem_image.mp hx
    obtain ⟨b,hb,rfl⟩:= mem_image.mp hy
    rw [act_coord,act_coord,h _ ha _ hb j hj]
lemma Test.nn (h:Test r P X M) (hr:0 < r) (hp:0 < P):0 ≤ M:= by
  cases h <;> positivity
lemma Caps.up (h:Caps a r P A) (hr:0 < r) (hp:0 < P) (ha:A ≤ C):Caps a r P C :=
  fun _ _ ht=> (h _ _ ht).trans (mul_le_mul_of_nonneg_left ha (ht.nn hr hp))
lemma Caps.move (h:Caps a r P A) (g:Moves F):Caps (pull g a) r P A:= by
  intro X M ht
  have he:= h _ _ (ht.move g)
  unfold blockMass at he
  rw [sum_image (show Function.Injective (fun x:Space F=> g • x) from (MulAction.toPerm g).injective).injOn] at he
  exact he
lemma Caps.total (h:Caps a r P A):mass a ≤ r*A:= h univ r .any
lemma Caps.bound (h:Caps a r P A) (x:Space F) : |a x| ≤ A:= by
  simpa [blockMass] using h {x} 1 (.one (by simp))
lemma Caps.slice (h:Caps a r P A) (i:ι):SliceBound a i (ringChar (F i)*A):= by
  intro x
  let e:= fun y:F i=> x+Pi.single i y
  have hi:Function.Injective e:= (add_right_injective x).comp (Pi.single_injective i)
  have he:= h (univ.image e) _ (.rest i (by
    intro a ha b hb j hj
    obtain ⟨u,_,rfl⟩:= mem_image.mp ha
    obtain ⟨v,_,rfl⟩:= mem_image.mp hb
    simp [e,Pi.single_eq_of_ne hj.symm]))
  unfold blockMass at he
  rw [sum_image hi.injOn] at he
  exact he
lemma mass_sq (a:Space F → ℝ) (h : ∀ x, |a x| ≤ M):sqMass a ≤ mass a * M:= by
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun x _=> ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
lemma Caps.energy (h:Caps a r P A) (ha:0 ≤ A):sqMass a ≤ r*A^2:= by
  rw [sq,← mul_assoc]
  exact (mass_sq _ h.bound).trans (mul_le_mul_of_nonneg_right h.total ha)
lemma Caps.thin (h:Caps a r P A) (hr:0 < r) (ht:10 ≤ T)
    (hd:(Fintype.card ι:ℝ) ≤ T) (hp:T^9 ≤ P) (ha:A ≤ T) :
    Thin a r T:= by
  have ht' : 0 < T:= by linarith
  have hh:= h.up hr (lt_of_lt_of_le (by positivity) hp) ha
  refine ⟨ht,hd,hr,hh.total,hh.bound,fun i c=> ?_⟩
  refine le_trans (hh _ _ (.fix i (fun _ hx _ hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))) ?_
  calc
    _ ≤ r/T^9*T:= mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hr.le
      (by positivity) hp) ht'.le
    _ = _:= by field_simp
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {h z: Moves F} {s t x: Space F} {i j: ι} {r M: ℝ}
variable {a f: Space F → ℝ} {W: ℝ}
variable {V: ∀ i, Finset (F i)} {X: Finset (Space F)}
variable {P A: ℝ} {D₀: Finset (F i)} {R: Finset (Finset (F i))}
def mean (i:ι) (V:Finset (F i)) (f:Space F → ℝ) (x:Space F) :=
  (∑ t ∈ V, f (x+Pi.single i t)) / V.card
def cut (i:ι) (R:Finset (Finset (F i))) (a:Space F → ℝ) (x:Space F) :=
  a x - ∑ U ∈ R, mean i U a x
lemma Ray.pos (h:Ray D₀):0 < (D₀.card:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨0,h.zero⟩)
lemma mean_abs (i:ι) (D₀:Finset (F i)) (f:Space F → ℝ) (x:Space F) :
    |mean i D₀ f x| ≤ mean i D₀ (fun x=> |f x|) x:= by
  simp only [mean,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
lemma Caps.average (h:Caps a r P A) (h₀:Ray D₀):Caps (mean i D₀ a) r P A:= by
  intro X M ht
  unfold blockMass
  refine (sum_le_sum (fun x _=> mean_abs _ _ _ x)).trans ?_
  unfold Symmetry.mean
  rw [← sum_div,sum_comm,div_le_iff₀ h₀.pos,mul_comm (M*A),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _=> ?_
  have hh:= (h.move (trans (Pi.single i t))) _ _ ht
  simpa only [blockMass,pull,trans_act] using hh
lemma Caps.cut (h:Caps a r P A) (hR : ∀ U ∈ R, Ray U) :
    Caps (cut i R a) r P (A*(1+R.card)):= by
  intro X M ht
  have h₁ (x:Space F) :
      |Symmetry.cut i R a x| ≤ |a x| + ∑ U ∈ R, |mean i U a x| :=
    (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
  unfold blockMass
  refine (sum_le_sum fun x _=> h₁ x).trans ?_
  rw [sum_add_distrib,sum_comm (s:=X) (t:=R)]
  have he:(∑ U ∈ R, ∑ x ∈ X, |mean i U a x|) ≤ R.card * (M*A):= by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun U hU=> h.average (hR _ hU) _ _ ht
  exact (add_le_add (h _ _ ht) he).trans (by apply le_of_eq; ring)
lemma mean_comm (U:Finset (F i)) (W:Finset (F j)) (a:Space F → ℝ) :
    mean i U (mean j W a) = mean j W (mean i U a):= by
  ext x
  simp only [mean,← sum_div]
  rw [div_right_comm,sum_comm]
  simp only [add_right_comm]
lemma mean_cut (U:Finset (F i)) (Q:Finset (Finset (F j))) (a:Space F → ℝ) :
    mean i U (cut j Q a) = cut j Q (mean i U a):= by
  ext x
  unfold cut
  simp_rw [← mean_comm U]
  simp only [mean,sum_sub_distrib,sub_div]
  rw [sum_comm (s:=U) (t:=Q),sum_div Q]
lemma mean_invariant (hv:Ray D₀) {v:F i} (h:v ∈ D₀) (a:Space F → ℝ) (x:Space F) :
    mean i D₀ a (x+Pi.single i v) = mean i D₀ a x:= by
  have hh:D₀.image (fun z=> v+z) = D₀:= by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
      (by rw [card_image_of_injOn (add_right_injective _).injOn])
    intro z hz
    simpa using hv.sub h (hv.sub hv.zero hz)
  unfold mean
  congr 1
  conv_rhs=> rw [← hh, sum_image (add_right_injective v).injOn]
  simp only [Pi.single_add,add_assoc]
lemma mean_mean (hv:Ray D₀) (a:Space F → ℝ) :
    mean i D₀ (mean i D₀ a) = mean i D₀ a:= by
  ext x
  rw [mean,sum_congr rfl (fun _ h=> mean_invariant hv h a x),sum_const,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hv.pos.ne']
lemma center_iff (hv:Ray D₀):Center a i D₀ ↔ mean i D₀ a = 0:= by
  simp only [Center,funext_iff,mean,Pi.zero_apply,div_eq_zero_iff,hv.pos.ne',or_false]
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {g h: Moves F} {s t x: Space F} {i j: ι} {M: ℝ}
variable {a b f: Space F → ℝ}
variable {D₀: Finset (F i)}
def dot (a b:Space F → ℝ):= ∑ x, a x*b x
lemma dot_self (a:Space F → ℝ):dot a a = sqMass a:= by simp [dot,sqMass,sq]
lemma dot_symm (a b:Space F → ℝ):dot a b = dot b a :=
  sum_congr rfl fun _ _=> mul_comm _ _
lemma mean_adjoint (hv:Ray D₀) (a b:Space F → ℝ) :
    dot (mean i D₀ a) b = dot a (mean i D₀ b):= by
  have hn:D₀.image Neg.neg = D₀:= by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
      (by rw [card_image_of_injOn neg_injective.injOn])
    exact fun x hx=> by simpa using hv.sub hv.zero hx
  unfold dot mean
  simp only [div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,← sum_div]
  rw [sum_comm,sum_comm (s:=(univ:Finset (Space F))) (t:=D₀)]
  congr 1
  conv_rhs=> rw [← hn,sum_image neg_injective.injOn]
  refine sum_congr rfl fun t _=> ?_
  apply Fintype.sum_equiv (Equiv.addRight (Pi.single i t))
  intro x
  simp [Pi.single_neg]
lemma mean_project (hv:Ray D₀) (a:Space F → ℝ) :
    dot a (mean i D₀ a) = sqMass (mean i D₀ a):= by
  rw [← dot_self,mean_adjoint hv,mean_mean hv]
lemma remove_square (a b:Space F → ℝ) :
    sqMass (fun x=> a x-b x) = sqMass a - 2 * dot a b + sqMass b:= by
  unfold sqMass dot
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _=> by ring
lemma energy_drop (hv:Ray D₀) (a:Space F → ℝ) :
    sqMass (cut i {D₀} a) = sqMass a - sqMass (mean i D₀ a):= by
  have he:cut i {D₀} a = fun x=> a x - mean i D₀ a x:= by ext; simp [cut]
  rw [he,remove_square,mean_project hv]
  ring
lemma drop_le (hv:Ray D₀) (a:Space F → ℝ):sqMass (cut i {D₀} a) ≤ sqMass a:= by
  rw [energy_drop hv]
  exact sub_le_self _ (sqMass_nn _)
lemma drop_center (hv:Ray D₀) (a:Space F → ℝ):Center (cut i {D₀} a) i D₀:= by
  rw [center_iff hv,mean_cut]
  ext x
  simp [cut,mean_mean hv]
lemma Center.cut_further {Q:Finset (Finset (F j))} (hv:Ray D₀)
    (h:Center a i D₀):Center (cut j Q a) i D₀:= by
  rw [center_iff hv,mean_cut,(center_iff hv).mp h]
  ext
  simp [cut,mean]
lemma sqMass_move (g:Moves F) (f:Space F → ℝ):sqMass (pull g f) = sqMass f :=
  perm_sum g (fun x=> f x ^ 2)
lemma dot_bound (a b:Space F → ℝ) (h : ∀ x, |b x| ≤ M):dot a b ≤ mass a * M:= by
  unfold mass
  rw [sum_mul]
  refine sum_le_sum fun x _=> (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {g h: Moves F} {s t x: Space F} {i j: ι} {r: ℝ}
variable {a b f: Space F → ℝ} {Z: ℝ}
variable {D₀: Finset (F i)}
lemma tilt_diff (g:Moves F) (x:Space F) (i:ι) (t:F i) :
    g • (x+Pi.single i t) = g • x + Pi.single i ((g i).slope*t):= by
  ext j
  by_cases hj:j = i
  · subst j
    rw [act_coord,Pi.add_apply,Pi.single_eq_same,Pi.add_apply,act_coord,Pi.single_eq_same,
      Aff1.smul_def,Aff1.smul_def]
    ring
  · rw [act_coord,Pi.add_apply,Pi.single_eq_of_ne hj,Pi.add_apply,Pi.single_eq_of_ne hj,
      act_coord,add_zero,add_zero]
lemma Ray.tilt (hv:Ray D₀) (g:Moves F) :
    Ray (D₀.image fun t=> (g i).slope*t):= by
  obtain ⟨v,hv,rfl⟩:= hv
  refine ⟨_,mul_ne_zero (g i).slope_ne hv,?_⟩
  unfold line
  rw [image_image]
  exact image_congr (fun _ _=> by simp [mul_left_comm])
lemma mean_tilt (D₀:Finset (F i)) (g:Moves F) (a:Space F → ℝ) :
    mean i D₀ (pull g a) =
      pull g (mean i (D₀.image fun t=> (g i).slope*t) a):= by
  have hh:= (mul_right_injective₀ (g i).slope_ne).injOn (s:=↑D₀)
  ext x
  simp only [pull,mean,card_image_of_injOn hh,sum_image hh,tilt_diff]
def SmallMean (f:Space F → ℝ) (i:ι) (D₀:Finset (F i)) (r Z:ℝ):Prop :=
  sqMass (mean i D₀ f) ≤ r/Z^8
def Quiet (f:Space F → ℝ) (r Z:ℝ):Prop :=
  ∀ i U, Ray U → SmallMean f i U r Z
lemma Quiet.pullback (h:Quiet a r Z) (g:Moves F):Quiet (pull g a) r Z:= by
  intro i U hU
  unfold SmallMean
  rw [mean_tilt,sqMass_move]
  exact h _ _ (hU.tilt g)
lemma SmallMean.further {U:Finset (F j)} (h:SmallMean a i D₀ r Z) (hu:Ray U) :
    SmallMean (cut j {U} a) i D₀ r Z:= by
  unfold SmallMean
  rw [mean_cut]
  exact (drop_le hu _).trans h
lemma loss_corr (ha:sqMass a ≤ r*Z) (hb:sqMass b ≤ r/Z^8)
    (hr:0 < r) (hz:10 ≤ Z) (g:Moves F):corr b a g ≤ r/Z^3:= by
  have hz' : 0 < Z:= by linarith
  have hh:corr b a g ^ 2 ≤ (r/Z^3)^2:= by
    refine (corr_cs _ _ _).trans ((mul_le_mul hb ha (sqMass_nn _) (by positivity)).trans ?_)
    calc
      _ ≤ r/Z^8 * (r*Z^2):= by gcongr; nlinarith
      _ = _:= by field_simp
  nlinarith [show 0 < r/Z^3 by positivity]
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H: Finset (Moves F)} {g h z: Moves F} {i j: ι} {r T K: ℝ} {n: ℕ}
variable {a b f: Space F → ℝ} {Z: ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F}
variable {P A: ℝ} {R: Finset (Finset (F i))}
set_option maxHeartbeats 1600000 in
theorem center_all (I:Finset ι) (hv : ∀ i ∈ I, Ray (V i))
    (hc:Caps f r P A) (hr:0 < r) (hz:10 ≤ Z)
    (he:sqMass f ≤ r*Z) (hq : ∀ i ∈ I, SmallMean f i (V i) r Z) :
    ∃ a:Space F → ℝ, Caps a r P (A*2^I.card) ∧ sqMass a ≤ r*Z ∧
      (∀ i ∈ I, Center a i (V i)) ∧
      (∀ b:Space F → ℝ, sqMass b ≤ r*Z → ∀ g:Moves F,
        corr f b g ≤ corr a b g + I.card*(r/Z^3)) ∧
      (∀ j U, Ray U → SmallMean f j U r Z → SmallMean a j U r Z):= by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨f,by simpa using hc,he,by simp,by simp,fun _ _ _=> id⟩
  | @insert i I hi ih =>
    obtain ⟨hv',hv⟩:= (forall_mem_insert _ _ _).mp hv
    obtain ⟨hq',hq⟩:= (forall_mem_insert _ _ _).mp hq
    obtain ⟨a,ha,he',h₁,h₂,h₃⟩:= ih hv hq
    let d:= cut i {V i} a
    refine ⟨d,?_,(drop_le hv' _).trans he',?_,?_,
      fun j U hu h=> (h₃ j U hu h).further hv'⟩
    · have hh:= ha.cut (R:={V i}) (by simpa using hv')
      rw [card_insert_of_notMem hi,pow_succ,← mul_assoc]
      simpa only [card_singleton,Nat.cast_one,one_add_one_eq_two] using hh
    · exact (forall_mem_insert _ _ _).mpr ⟨drop_center hv' _,fun j hj =>
        Center.cut_further (hv _ hj) (h₁ _ hj)⟩
    · intro b hb g
      have hh:= loss_corr hb (h₃ i (V i) hv' hq') hr hz g
      have hd:corr d b g = corr a b g - corr (mean i (V i) a) b g:= by
        simp only [d,corr,cut,sum_singleton,sub_mul,sum_sub_distrib]
      rw [hd,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith [h₂ b hb g]
lemma corr_pull (f:Space F → ℝ) (z g:Moves F) :
    corr (pull z f) f (z⁻¹*g) = corr f f g:= by
  simp only [corr,pull,← mul_smul,mul_inv_cancel_left]
structure Prepared (f:Space F → ℝ) (r P A Z:ℝ):Prop where
  pos:0 < r
  floor:10 ≤ Z
  dim:(Fintype.card ι:ℝ) ≤ Z
  cap:Caps f r P A
  energy:sqMass f ≤ r*Z
set_option maxHeartbeats 1600000 in
theorem Prepared.guard (u:Prepared f r P A Z)
    (w:Control H B z K T n) (d:Bands H I V c T n) (hb:B ⊆ rich (Moves F) f r Z)
    (hq:I.Nonempty → Quiet f r Z)
    (ha:0 ≤ A) (hA:A*2^Fintype.card ι ≤ T) (ht:Z^2 ≤ T) (hp:T^9 ≤ P) :
    ∃ a b, Guard H B z K T n I V c a b r:= by
  have hv (i) (hi:i ∈ I):= (d.on i hi).line
  obtain ⟨a,ca,ea,ha',ma,_⟩:= center_all I hv u.cap u.pos u.floor u.energy
    (fun i hi=> hq ⟨i,hi⟩ _ _ (hv _ hi))
  have he:sqMass (pull z f) ≤ r*Z:= by rw [sqMass_move]; exact u.energy
  obtain ⟨b,cb,eb,hb',mb,_⟩:= center_all I hv (u.cap.move z) u.pos u.floor he
    (fun i hi=> (hq ⟨i,hi⟩).pullback z _ _ (hv _ hi))
  have ht' : Z ≤ T:= by nlinarith [u.floor]
  have hd:= u.dim.trans ht'
  have h₁:A*2^I.card ≤ T:= le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_le_univ I)) ha) hA
  have hr:= u.pos
  have h₂:= mul_le_mul_of_nonneg_left ht' hr.le
  refine ⟨a,b,w,d,ca.thin hr w.scale hd hp h₁,cb.thin hr w.scale hd hp h₁,
    ha',hb',ea.trans h₂,eb.trans h₂,?_⟩
  intro g hg
  have h₃:= mb f u.energy (z⁻¹*g)
  rw [corr_pull] at h₃
  have h₄:= ma b eb (z⁻¹*g)⁻¹
  rw [corr_inv,corr_inv] at h₄
  have h₅:= mem_rich.mp (hb hg)
  have hz:= u.floor
  have hz' : 0 < Z:= by linarith
  have hi:(I.card:ℝ) ≤ Z:= (Nat.cast_le.mpr (card_le_univ _)).trans u.dim
  have h₆:r/T + 2*(I.card*(r/Z^3)) ≤ r/Z:= by
    calc
      _ ≤ r/Z^2 + 2*(Z*(r/Z^3)):= by gcongr
      _ ≤ _:= by field_simp; linarith
  linarith only [h₃,h₄,h₅,h₆]
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {G X: Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X] {B S H: Finset G} {g h: G} {f b: X → ℝ} {r K L Z: ℝ} {n: ℕ}
variable [Fintype G]
-- CountQuiet
lemma Cluster.include_subgroup (U:Subgroup G) {H B:Finset U} {x:U}
    (c:Cluster H B x K) :
    Cluster (H.image U.subtype) (B.image U.subtype) x.val K:= by
  refine ⟨mem_image.mpr ⟨_,c.unit,rfl⟩,?_,?_,?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩:= mem_image.mp hg
    exact mem_image.mpr ⟨_,c.symm _ hu,rfl⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩:= mem_image.mp hg
    exact mem_image.mpr ⟨_,c.sub _ hu,rfl⟩
  · intro n
    rw [← image_pow,card_image_of_injOn U.subtype_injective.injOn,
      card_image_of_injOn U.subtype_injective.injOn]
    exact c.size n
set_option maxHeartbeats 1600000 in
theorem sub_corr_group (U:Subgroup G) (hU : ∀ g ∈ S, g ∈ U)
    (hr:0 < r) (hk:10 ≤ K) (hf:sqMass f ≤ r*K) (hb:sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr b f g) (hs' : r ≤ (S.card:ℝ)) (hz:Z ≤ L)
    (hu:((rich G f r Z).card:ℝ) ≤ r^2 * L^10) (n:ℕ)
    (hK:K^(6^(n+1)) ≤ Z) (hm:r*L^11 < L^n) :
    ∃ B ⊆ rich G f r Z, (S.card:ℝ)/L^69 ≤ B.card ∧
      ∃ H x, Cluster H B x (L^96) ∧ ∀ g ∈ H, g ∈ U:= by
  let D:= (univ:Finset U).filter (fun u=> u.val ∈ S)
  have hd:D.card = S.card:= by
    refine card_bij (fun u _=> u.val) (fun _ h=> (mem_filter.mp h).2)
      (fun _ _ _ _ h=> Subtype.ext h) ?_
    intro g hg
    exact ⟨⟨g,hU _ hg⟩,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩
  have he : ∀ g ∈ D, r/K ≤ corr b f g:= fun _ h=> hs _ (mem_filter.mp h).2
  have hu' : ((rich U f r Z).card:ℝ) ≤ r^2*L^10:= by
    refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn U.subtype ?_
      U.subtype_injective.injOn)) hu
    exact fun _ h=> mem_rich.mpr ((mem_rich (G:=U)).mp h)
  obtain ⟨B,hB,hb,H,x,c⟩:= corr_group hr hk hf hb he (by rwa [hd]) hz hu' n hK hm
  refine ⟨B.image U.subtype,?_,?_,H.image U.subtype,x.val,c.include_subgroup U,?_⟩
  · intro g hg
    obtain ⟨u,hh,rfl⟩:= mem_image.mp hg
    exact mem_rich.mpr ((mem_rich (G:=U)).mp (hB hh))
  · rwa [card_image_of_injOn U.subtype_injective.injOn,← hd]
  · intro g hg
    obtain ⟨u,_,rfl⟩:= mem_image.mp hg
    exact u.property
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H S: Finset (Moves F)} {g h z: Moves F} {i: ι} {r T L K: ℝ} {m n k: ℕ}
variable {a b f: Space F → ℝ} {Z: ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F}
variable {P A: ℝ}
variable {l: ℕ}
structure Costs (m n l:ℕ) (P T L Z K A r:ℝ):Prop where
  base:10 ≤ K
  dim:(m:ℝ) ≤ Z
  pos:0 < r
  nonneg:0 ≤ A
  iter:K^(6^(l+1)) ≤ Z
  small:Z ≤ L
  middle:A ≤ L
  main:L^2 ≤ T
  lift:A*2^m ≤ T
  thin:T^9 ≤ P
  step:r*L^11 < L^l
  budget:(L^96)^(total n m+1) ≤ T
  limit:r^2 * L^10 ≤ T^n
variable (u: Costs (Fintype.card ι) n l P T L Z K A r)
lemma Costs.kz (u:Costs m n l P T L Z K A r):K ≤ Z :=
  le_trans (le_self_pow₀ (by linarith [u.base]) (by positivity)) u.iter
lemma Costs.z_floor (u:Costs m n l P T L Z K A r):10 ≤ Z:= u.base.trans u.kz
lemma Costs.big (u:Costs m n l P T L Z K A r):10 ≤ L:= u.z_floor.trans u.small
lemma Costs.lt (u:Costs m n l P T L Z K A r):L ≤ T :=
  le_trans (le_self_pow₀ (by linarith [u.big]) (by decide)) u.main
lemma Costs.zt (u:Costs m n l P T L Z K A r):Z^2 ≤ T :=
  (pow_le_pow_left₀ (by linarith [u.z_floor]) u.small _).trans u.main
lemma Costs.top (u:Costs m n l P T L Z K A r):10 ≤ T:= u.big.trans u.lt
include u
set_option maxHeartbeats 1600000 in
theorem Costs.extract (U:Subgroup (Moves F)) (hU : ∀ g ∈ S, g ∈ U)
    (hc:Caps f r P A) (hf:sqMass f ≤ r*K) (hb:sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g) (hS' : r ≤ (S.card:ℝ)) :
    ∃ B H z, (S.card:ℝ)/L^69 ≤ B.card ∧ B ⊆ rich (Moves F) f r Z ∧
      Strong H B z (L^96) T n f r ∧ ∀ g ∈ H, g ∈ U:= by
  have hl:1 ≤ L:= by linarith [u.big]
  have hl' : 0 < L:= by linarith
  have hr:= u.pos
  have ht:L^9 ≤ P:= (pow_le_pow_left₀ hl'.le u.lt _).trans u.thin
  have hh:= hc.thin hr u.big (u.dim.trans u.small) ht u.middle
  have hz:0 < Z:= by linarith [u.z_floor]
  have hu:= hh.rich_upper u.small hz
  obtain ⟨B,hB,hs,H,z,c,hH⟩:= sub_corr_group U hU hr u.base hf hb hS hS'
    u.small hu l u.iter u.step
  have he:(B.card:ℝ) ≤ T^n:= (Nat.cast_le.mpr (card_le_card hB)).trans (hu.trans u.limit)
  have hp:0 < (B.card:ℝ):= lt_of_lt_of_le (div_pos (hr.trans_le hS') (by positivity)) hs
  refine ⟨B,H,z,hs,hB,⟨⟨c,u.top,he,?_⟩,?_,hr,hp,?_⟩,hH⟩
  · intro k hk
    exact (c.size k).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (one_le_pow₀ hl) (Nat.add_le_add_right hk _)).trans u.budget) hp.le)
  · exact fun _ hg=> mem_rich.mpr ((div_le_div_of_nonneg_left hr.le hz
      (u.small.trans u.lt)).trans (mem_rich.mp (hB hg)))
  · exact hh.total.trans (mul_le_mul_of_nonneg_left u.lt hr.le)
set_option maxHeartbeats 1600000 in
theorem Costs.count (U:Subgroup (Moves F)) (hU : ∀ g ∈ S, g ∈ U)
    (hc:Caps f r P A) (hf:sqMass f ≤ r*K) (hb:sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g)
    (hd : ∀ H B z, Strong H B z (L^96) T n f r → (∀ g ∈ H, g ∈ U) →
      ∃ I V c, Bands H I V c T n ∧ (I.Nonempty → Quiet f r Z)) :
    (S.card:ℝ) ≤ r*T^(82+2*Fintype.card ι):= by
  have hl:0 < L:= by linarith [u.big]
  have ht:1 ≤ T:= by linarith [u.top]
  have hr:= u.pos
  by_cases hS' : r ≤ (S.card:ℝ)
  · obtain ⟨B,H,z,hs,hB,w,hH⟩:= u.extract U hU hc hf hb hS hS'
    obtain ⟨I,V,c,d,hq⟩:= hd H B z w hH
    have h:Prepared f r P A Z :=
      ⟨hr,u.z_floor,u.dim,hc,hf.trans (mul_le_mul_of_nonneg_left u.kz hr.le)⟩
    obtain ⟨a,b,v⟩:= h.guard w.toControl d hB hq u.nonneg u.lift u.zt u.thin
    have hh:= (div_le_iff₀ (by positivity)).mp (hs.trans (v.bound w.many))
    apply hh.trans
    calc
      _ ≤ r*T^(13+2*Fintype.card ι) * T^69:= by gcongr; exact u.lt
      _ = _:= by rw [mul_assoc,← pow_add,show 13+2*Fintype.card ι+69 =
          82+2*Fintype.card ι by omega]
  · exact (le_of_not_ge hS').trans (le_mul_of_one_le_right hr.le (one_le_pow₀ ht))
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {B H S: Finset (Moves F)} {g h z: Moves F} {i: ι} {r T L K: ℝ} {n: ℕ}
variable {b f: Space F → ℝ} {Z: ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F}
variable {P A: ℝ}
variable {l: ℕ}
set_option maxHeartbeats 1600000 in
theorem Costs.quiet_count (u:Costs (Fintype.card ι) n l P T L Z K A r)
    (hc:Caps f r P A) (hf:sqMass f ≤ r*K) (hb:sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g)
    (hp : ∀ i, T^4 < (ringChar (F i):ℝ))
    (hd:Function.Injective (fun i=> ringChar (F i)))
    (hq:Quiet f r Z):(S.card:ℝ) ≤ r*T^(82+2*Fintype.card ι):= by
  refine u.count ⊤ (fun _ _=> Subgroup.mem_top _) hc hf hb hS ?_
  intro H B z w _
  have ht:0 < T:= by linarith [u.top]
  have ha:= u.middle.trans u.lt
  have h':= hc.up u.pos (lt_of_lt_of_le (by positivity) u.thin) ha
  have h (i) (hi:Active H T i) : ∃ V, Direction H n i V:= by
    refine w.direction hi (w.toControl.distinct hd) (by positivity) (h'.slice i) ?_
    have hv:= (hp i)
    have hv' : 0 < (ringChar (F i):ℝ):= lt_trans (by positivity) hv
    linarith only [mul_lt_mul_of_pos_right hv hv']
  obtain ⟨I,V,c,d⟩:= w.frame h
  exact ⟨I,V,c,d,fun _=> hq⟩
theorem Costs.twin_count {E:Type*} [Field E] [Fintype E] [DecidableEq E]
    {f b:Space (Twin E) → ℝ} {S:Finset (Moves (Twin E))}
    (u:Costs 2 n l P T L Z K A r)
    (hc:Caps f r P A) (hf:sqMass f ≤ r*K) (hb:sqMass b ≤ r*K)
    (hS : ∀ g ∈ S, r/K ≤ corr b f g) (hU : ∀ g ∈ S, Reciprocal g)
    (hp:T^4 < (ringChar E:ℝ)) (hr:T^3 * (r*T) < (ringChar E:ℝ)^2)
    (hs : ∀ i, SliceBound f i T):(S.card:ℝ) ≤ r*T^86:= by
  have u' : Costs (Fintype.card Bool) n l P T L Z K A r:= by simpa
  change (S.card:ℝ) ≤ r*T^(82+2*Fintype.card Bool)
  refine u'.count (reciprocal E) hU hc hf hb hS ?_
  intro H B z w h
  have he:= w.reciprocal_inactive h hr hp hs
  choose c hc using fun i=> inactive_few (he i) w.scale
  exact ⟨∅,fun _=> {0},c,⟨w.scale,w.c.unit,by simp,fun i _=> ⟨rfl,hc i⟩⟩,by simp⟩
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {h: Moves F} {t x y: Space F} {i: ι} {r: ℝ}
variable {a b: Space F → ℝ} {W: ℝ}
variable {P A: ℝ} {R: Finset (Finset (F i))}
-- FilterLoss
lemma prime_pos (F:Type*) [Field F] [Fintype F]:0 < (ringChar F:ℝ) :=
  Nat.cast_pos.mpr (CharP.prime_ringChar _).pos
lemma Ray.add_unique {U W:Finset (F i)} (hu:Ray U) (hw:Ray W) (he:U ≠ W) :
    Set.InjOn (fun p:F i × F i=> p.1+p.2) ↑(U ×ˢ W):= by
  rintro ⟨a,b⟩ hp ⟨x,y⟩ hq hh
  change a+b=x+y at hh
  obtain ⟨ha,hb⟩:= mem_product.mp hp
  obtain ⟨hx,hy⟩:= mem_product.mp hq
  have hd:a-x = y-b:= by linear_combination hh
  have h:a-x = 0:= by
    by_contra h
    exact he (hu.unique hw (hu.sub ha hx) (hd.symm ▸ hw.sub hy hb) h)
  exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp (hd.symm.trans h)).symm
lemma Caps.cross {U W:Finset (F i)} (h:Caps a r P A) (hu:Ray U) (hw:Ray W)
    (he:U ≠ W) (x:Space F) :
    |mean i U (mean i W a) x| ≤ A/(ringChar (F i):ℝ):= by
  have hp:= prime_pos (F i)
  have hh:(∑ u ∈ U, ∑ w ∈ W, |a (x+Pi.single i u+Pi.single i w)|) ≤
      ringChar (F i)*A:= by
    refine le_trans ?_ (h.slice i x)
    have hh:= inject_sum _ (fun _ _=> mem_univ _) (hu.add_unique hw he)
      (fun t=> |a (x+Pi.single i t)|) (fun _=> abs_nonneg _)
    simpa only [sum_product,Pi.single_add,add_assoc] using hh
  simp only [mean,← sum_div,hu.card,hw.card,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [div_le_iff₀ hp,mul_comm A]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hh)
  exact fun _ _=> abs_sum_le_sum_abs _ _
lemma Caps.cross_dot {U W:Finset (F i)} (h:Caps a r P A) (hu:Ray U) (hw:Ray W)
    (he:U ≠ W) (ha:0 ≤ A) :
    dot (mean i U a) (mean i W a) ≤ r*A^2 / (ringChar (F i):ℝ):= by
  rw [mean_adjoint hu]
  refine (dot_bound _ _ (h.cross hu hw he)).trans ?_
  refine (mul_le_mul_of_nonneg_right h.total (div_nonneg ha (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by ring)
lemma Caps.cross_row {U:Finset (F i)} (h:Caps a r P A)
    (hR : ∀ W ∈ R, Ray W) (hu:U ∈ R) (ha:0 ≤ A) (hr:0 < r) :
    ∑ W ∈ R, dot (mean i U a) (mean i W a) ≤ sqMass (mean i U a) +
      R.card * (r*A^2 / (ringChar (F i):ℝ)):= by
  have hh:(∑ W ∈ R, if U = W then sqMass (mean i U a) else 0) =
      sqMass (mean i U a):= by rw [sum_ite_eq,if_pos hu]
  rw [← hh,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun W hw=> ?_
  by_cases he:U = W
  · subst W
    rw [if_pos rfl,dot_self]
    exact le_add_of_nonneg_right (by positivity)
  · rw [if_neg he,zero_add]
    exact h.cross_dot (hR _ hu) (hR _ hw) he ha
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {h: Moves F} {s t x: Space F} {i: ι} {r: ℝ}
variable {a f: Space F → ℝ} {W: ℝ}
variable {P A: ℝ} {D₀: Finset (F i)} {R: Finset (Finset (F i))}
lemma dot_many (a:Space F → ℝ) (R:Finset (Finset (F i))) (hR : ∀ U ∈ R, Ray U) :
    dot a (fun x=> ∑ U ∈ R, mean i U a x) = ∑ U ∈ R, sqMass (mean i U a):= by
  simp only [dot,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ h=> mean_project (hR _ h) a
lemma energy_many (f:Finset (F i) → Space F → ℝ) (R:Finset (Finset (F i))) :
    sqMass (fun x=> ∑ U ∈ R, f U x) = ∑ U ∈ R, ∑ W ∈ R, dot (f U) (f W):= by
  simp only [sqMass,dot,sq,sum_mul,mul_sum]
  simp_rw [sum_comm (s:=R) (t:=(univ:Finset (Space F)))]
  exact sum_congr rfl fun _ _=> sum_comm
lemma Caps.cut_gain (h:Caps a r P A) (hR : ∀ U ∈ R, Ray U)
    (ha:0 ≤ A) (hr:0 < r) :
    sqMass (Symmetry.cut i R a) + (∑ U ∈ R, sqMass (mean i U a)) ≤
      sqMass a + R.card^2 * (r*A^2 / (ringChar (F i):ℝ)):= by
  have hh:= sum_le_sum fun U hu=> h.cross_row hR hu ha hr
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc,← sq] at hh
  unfold Symmetry.cut
  rw [remove_square,dot_many a R hR,energy_many]
  linarith only [hh]
lemma selected_formula {U:Finset (F i)} (hR : ∀ U ∈ R, Ray U)
    (hu:U ∈ R) (a:Space F → ℝ) (x:Space F) :
    mean i U (Symmetry.cut i R a) x = -∑ W ∈ R.erase U, mean i U (mean i W a) x:= by
  rw [mean_cut,cut,← add_sum_erase _ _ hu,mean_mean (hR _ hu),sub_add_cancel_left]
  exact congrArg Neg.neg (sum_congr rfl fun _ _=> congrFun (mean_comm _ _ _) _)
lemma Caps.selected (h:Caps a r P A) (hR : ∀ U ∈ R, Ray U)
    (hu:D₀ ∈ R) (ha:0 ≤ A) (x:Space F) :
    |mean i D₀ (Symmetry.cut i R a) x| ≤ R.card * (A/(ringChar (F i):ℝ)):= by
  rw [selected_formula hR hu,abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (U) (hU:U ∈ R.erase D₀) :=
    h.cross (hR _ hu) (hR _ (mem_erase.mp hU).2) (mem_erase.mp hU).1.symm x
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
    (by positivity)
lemma Caps.selected_energy (h:Caps a r P A) (hR : ∀ U ∈ R, Ray U)
    (hu:D₀ ∈ R) (ha:0 ≤ A) :
    sqMass (mean i D₀ (Symmetry.cut i R a)) ≤
      r * (A*(1+R.card)) * (R.card * (A/(ringChar (F i):ℝ))) :=
  (mass_sq _ (h.selected hR hu ha)).trans (mul_le_mul_of_nonneg_right
    (((h.cut hR).average (hR _ hu)).total) (by positivity))
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {h: Moves F} {t x y: Space F} {i: ι} {r M: ℝ}
variable {D: Finset (Space F)} {a: Space F → ℝ} {W Z: ℝ}
variable {V: ∀ i, Finset (F i)}
variable {P A: ℝ} {D₀: Finset (F i)} {R: Finset (Finset (F i))}
def wide (i:ι) (a:Space F → ℝ) (x:Space F) :=
  (∑ t:F i, a (x+Pi.single i t)) / (ringChar (F i):ℝ)
lemma fan_sum {U:Type*} [Field U] [Fintype U] [DecidableEq U]
    {R:Finset (Finset U)} (hR : ∀ V ∈ R, Ray V) (w:U → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ V ∈ R, ∑ t ∈ V, w t ≤ R.card * w 0 + ∑ t, w t:= by
  have hh:(∑ V ∈ R, ∑ t ∈ V, w t) =
      ∑ V ∈ R, (w 0 + ∑ t ∈ V.erase 0, w t) :=
    sum_congr rfl fun _ h=> (add_sum_erase _ _ (hR _ h).zero).symm
  rw [hh,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  let D:= R.sigma fun V=> V.erase 0
  rw [sum_sigma' R (fun V=> V.erase 0) (fun _ t=> w t)]
  apply inject_sum (A:=D) Sigma.snd (fun _ _=> mem_univ _) _ w hw
  rintro ⟨V,x⟩ hx ⟨W,y⟩ hy h
  change x = y at h
  subst y
  obtain ⟨hv,hx⟩:= mem_sigma.mp hx
  obtain ⟨hw,hy⟩:= mem_sigma.mp hy
  obtain ⟨hx₀,hx⟩:= mem_erase.mp hx
  obtain ⟨_,hy⟩:= mem_erase.mp hy
  have he:= (hR _ hv).unique (hR _ hw) hx hy hx₀
  change V = W at he
  subst W; rfl
lemma fan_bound (hR : ∀ V ∈ R, Ray V) (ha : ∀ x, 0 ≤ a x) (x:Space F) :
    ∑ U ∈ R, mean i U a x ≤ (R.card/(ringChar (F i):ℝ))*a x + wide i a x:= by
  simp only [mean,wide]
  rw [sum_congr rfl (fun U h=> by rw [(hR U h).card]),← sum_div,
    div_mul_eq_mul_div,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simpa only [Pi.single_zero,add_zero] using fan_sum hR (fun t=> a (x+Pi.single i t))
    (fun _=> ha _)
lemma wide_bound (h:Caps a r P A) (i:ι) (x:Space F):wide i a x ≤ A:= by
  unfold wide
  rw [div_le_iff₀ (prime_pos _),mul_comm]
  exact (sum_le_sum fun y _=> le_abs_self _).trans (h.slice i x)
def selected (a:Space F → ℝ) (r Z:ℝ) (i:ι) :=
  (univ:Finset (Finset (F i))).filter fun U=> Ray U ∧ r/Z^9 ≤ sqMass (mean i U a)
lemma selected_ray (h:D₀ ∈ selected a r Z i):Ray D₀:= (mem_filter.mp h).2.1
set_option maxHeartbeats 1600000 in
lemma selected_total (h:Caps a r P A) (ha : ∀ x, 0 ≤ a x)
    (hA:0 ≤ A) (Z:ℝ) (i:ι) :
    (selected a r Z i).card * (r/Z^9) ≤
      r*A * (((selected a r Z i).card/(ringChar (F i):ℝ))*A + A):= by
  let R:= selected a r Z i
  let q:= fun x=> ∑ U ∈ R, mean i U a x
  let M:= (R.card/(ringChar (F i):ℝ))*A + A
  have hm:0 ≤ M:= by unfold M; positivity
  have hh (x):q x ≤ M:= by
    refine (fan_bound (R:=R) (fun _=> selected_ray) ha x).trans (add_le_add ?_
      (wide_bound h _ _))
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.bound _)) (by positivity)
  have hb:dot a q ≤ r*A*M:= by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.total hm)
    unfold mass
    rw [sum_mul]
    exact sum_le_sum fun x _=> (mul_le_mul_of_nonneg_left (hh _) (ha x)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hm)
  unfold q at hb
  rw [dot_many a R (fun _=> selected_ray)] at hb
  rw [← nsmul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum fun _ h=> (mem_filter.mp h).2.2) hb
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {h: Moves F} {x: Space F} {i: ι} {r L: ℝ} {m n: ℕ}
variable {a b: Space F → ℝ} {Z: ℝ}
variable {P A: ℝ} {D₀: Finset (F i)} {R: Finset (Finset (F i))}
lemma selected_size (h:Caps a r P Z) (ha : ∀ x, 0 ≤ a x)
    (hr:0 < r) (hz:10 ≤ Z) (hp:Z^12 ≤ (ringChar (F i):ℝ)) :
    ((selected a r Z i).card:ℝ) ≤ Z^12:= by
  have hz' : 0 < Z:= by linarith
  let N:= ((selected a r Z i).card:ℝ)
  have h₁:0 ≤ N:= Nat.cast_nonneg _
  have h₂:N * (r/Z^9) ≤ r*Z*(N/Z^12*Z+Z):= by
    refine (selected_total h ha hz'.le Z i).trans ?_
    dsimp [N]; gcongr
  have he:N*Z ≤ N + Z^12:= by
    field_simp at h₂
    linarith only [h₂]
  change N ≤ _
  nlinarith
def amp (Z:ℝ) (m:ℕ):= Z * (Z^13)^m
structure Filtering (a:Space F → ℝ) (r P A Z L:ℝ):Prop where
  pos:0 < r
  height:0 < P
  scale:10 ≤ Z
  input:Caps a r P A
  nonneg : ∀ x, 0 ≤ a x
  prior:0 ≤ A
  cheap:A ≤ Z
  dim:(Fintype.card ι:ℝ) ≤ Z
  large:Z^13 ≤ L
  enough:amp Z (Fintype.card ι) ≤ L
  many:(10:ℝ)^(2*Fintype.card ι) ≤ L
  prime : ∀ i, L^18 ≤ (ringChar (F i):ℝ)
namespace Filtering
variable (u: Filtering a r P A Z L)
include u
lemma zpos:0 < Z:= by linarith [u.scale]
lemma zl:Z ≤ L:= le_trans (le_self_pow₀ (by linarith [u.scale]) (by decide)) u.large
lemma lpos:0 < L:= u.zpos.trans_le u.zl
lemma count (i:ι):((selected a r Z i).card:ℝ) ≤ Z^12:= by
  refine selected_size (u.input.up u.pos u.height u.cheap) u.nonneg u.pos u.scale
    (le_trans ?_ (u.prime i))
  exact (pow_le_pow_right₀ (by linarith [u.scale]) (by decide:12 ≤ 18)).trans
    (pow_le_pow_left₀ u.zpos.le u.zl _)
lemma growth (i:ι):1 + ((selected a r Z i).card:ℝ) ≤ Z^13:= by
  rw [pow_succ]
  nlinarith [u.count i,u.scale,one_le_pow₀ (by linarith [u.scale]:(1:ℝ) ≤ Z) (n:=12)]
lemma degree (i:ι):1 + ((selected a r Z i).card:ℝ) ≤ L:= (u.growth i).trans u.large
lemma rank (i:ι):((selected a r Z i).card:ℝ) ≤ L:= by linarith [u.degree i]
lemma error (i:ι):r*L^4 / (ringChar (F i):ℝ) ≤ r/Z^10:= by
  have hr:= u.pos
  have hl:= u.lpos
  have hz:= u.zpos
  calc
    _ ≤ r*L^4/L^18:= div_le_div_of_nonneg_left (by positivity) (by positivity) (u.prime i)
    _ = r/L^14:= by field_simp
    _ ≤ _:= div_le_div_of_nonneg_left hr.le (by positivity)
      ((pow_le_pow_right₀ (by linarith [u.scale]) (by decide:10 ≤ 14)).trans
        (pow_le_pow_left₀ hz.le u.zl _))
lemma increase (h:Caps b r P L) (i:ι) :
    sqMass (cut i (selected a r Z i) b) ≤ sqMass b + r/Z^10:= by
  have hr:= u.pos
  have hl:= u.lpos
  have hh:= h.cut_gain (R:=selected a r Z i) (fun _=> selected_ray) hl.le hr
  refine le_trans (le_add_of_nonneg_right (sum_nonneg (fun _ _=> sqMass_nn _))) (hh.trans ?_)
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (u.rank i) 2) (by positivity)) ?_
  exact le_trans (le_of_eq (by ring)) (u.error i)
lemma hits (h:Caps b r P L) (hu:D₀ ∈ selected a r Z i) :
    sqMass (mean i D₀ (cut i (selected a r Z i) b)) ≤ r/Z^10:= by
  have hr:= u.pos
  have hl:= u.lpos
  refine (h.selected_energy (fun _=> selected_ray) hu hl.le).trans ?_
  calc
    _ ≤ r * (L*L) * (L * (L/(ringChar (F i):ℝ))):= by
      gcongr
      · exact u.degree i
      · exact u.rank i
    _ = r*L^4/(ringChar (F i):ℝ):= by ring
    _ ≤ _:= u.error i
end Filtering
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {g h: Moves F} {s t x y: Space F} {i j: ι}
variable {a b: Space F → ℝ}
variable {I: Finset ι}
-- ContrastCount
def Agrees (I:Finset ι) (x y:Space F):= ∀ i ∉ I, x i = y i
def look (I:Finset ι) (b:Space F → ℝ) (x:Space F) :=
  ∑ y with Agrees I x y, b y
def probed (I:Finset ι) (a b:Space F → ℝ) (g:Moves F) :=
  dot a (look I (pull g b))
def moduli (F:ι → Type*) [∀ i, Field (F i)] (I:Finset ι):ℝ :=
  ∏ i ∈ I, (ringChar (F i):ℝ)
lemma moduli_pos (F:ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)] (I:Finset ι) :
    0 < moduli F I:= prod_pos (fun i _=> prime_pos (F i))
lemma agrees_empty:Agrees ∅ x y ↔ x = y:= by simp [Agrees,funext_iff]
lemma look_empty (a:Space F → ℝ):look ∅ a = a:= by
  ext x
  simp [look,sum_filter,agrees_empty]
lemma probed_empty (a b:Space F → ℝ) (g:Moves F) :
    probed ∅ a b g = corr b a g:= by
  rw [probed,look_empty,dot_symm]
  rfl
lemma look_nonneg (hb : ∀ y, 0 ≤ b y) (I:Finset ι) (x:Space F):0 ≤ look I b x :=
  sum_nonneg fun _ _=> hb _
lemma probed_nonneg (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (I:Finset ι) (g:Moves F):0 ≤ probed I a b g :=
  sum_nonneg fun _ _=> mul_nonneg (ha _) (look_nonneg (fun y=> hb (g • y)) _ _)
lemma agrees_shift (hi:i ∉ I) (t:F i) :
    Agrees I (x+Pi.single i t) y ↔ Agrees (insert i I) x y ∧ t = y i-x i:= by
  constructor
  · intro h
    refine ⟨fun j hj=> ?_,?_⟩
    · simp only [mem_insert,not_or] at hj
      simpa [Pi.single_eq_of_ne hj.1] using h j hj.2
    · have he:= h i hi
      rw [Pi.add_apply,Pi.single_eq_same] at he
      exact eq_sub_of_add_eq' he
  · rintro ⟨h,rfl⟩ j hj
    by_cases he:j = i
    · subst j; simp
    · rw [Pi.add_apply,Pi.single_eq_of_ne he,add_zero]
      exact h j (by simp [he,hj])
lemma look_wide (hi:i ∉ I) (b:Space F → ℝ) (x:Space F) :
    wide i (look I b) x = look (insert i I) b x / (ringChar (F i):ℝ):= by
  simp only [wide,look,sum_filter,agrees_shift hi]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun y _=> ?_
  by_cases h:Agrees (insert i I) x y <;> simp [h]
lemma wide_adjoint (i:ι) (a b:Space F → ℝ) :
    dot (wide i a) b = dot a (wide i b):= by
  unfold dot wide
  simp only [div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,← sum_div]
  rw [sum_comm,sum_comm (s:=(univ:Finset (Space F))) (t:=(univ:Finset (F i)))]
  congr 1
  apply Fintype.sum_equiv (Equiv.neg (F i))
  intro t
  apply Fintype.sum_equiv (Equiv.addRight (Pi.single i t))
  intro x
  simp [Pi.single_neg]
lemma probed_wide (hi:i ∉ I) (a b:Space F → ℝ) (g:Moves F) :
    probed I (wide i a) b g = probed (insert i I) a b g / (ringChar (F i):ℝ):= by
  rw [probed,wide_adjoint,probed]
  simp only [dot,look_wide hi,mul_div_assoc',sum_div]
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {g h: Moves F} {x y: Space F} {i: ι}
variable {a b f: Space F → ℝ}
variable {I: Finset ι} {V: ∀ i, Finset (F i)} {c: Space F}
variable {R: Finset (Finset (F i))}
def err (a f:Space F → ℝ) (x:Space F):= |f x-a x|
lemma abs_est (a f:Space F → ℝ) (ha : ∀ x, 0 ≤ a x) (x:Space F) : |f x| ≤ err a f x + a x:= by
  rw [err]
  have h:= abs_sub_abs_le_abs_sub (f x) (a x)
  rw [abs_of_nonneg (ha x)] at h
  linarith
lemma point_error (hR : ∀ V ∈ R, Ray V) (ha : ∀ x, 0 ≤ a x)
    (f:Space F → ℝ) (x:Space F) :
    err a (cut i R f) x ≤ err a f x + ((R.card/(ringChar (F i):ℝ))*
      (err a f x + a x) + wide i (err a f + a) x):= by
  let v:= err a f + a
  have hv (y) : |f y| ≤ v y:= abs_est a f ha y
  have hm (U:Finset (F i)) : |mean i U f x| ≤ mean i U v x:= by
    apply (mean_abs _ _ _ _).trans
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _=> hv _) (Nat.cast_nonneg _)
  change |f x - (∑ U ∈ R, mean i U f x) - a x| ≤ _
  rw [sub_right_comm]
  apply (abs_sub _ _).trans
  exact add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _=> hm _).trans
    (fan_bound hR (fun y=> (abs_nonneg _).trans (hv y)) _)))
lemma probed_add (I:Finset ι) (a f b:Space F → ℝ) (g:Moves F) :
    probed I (a+f) b g = probed I a b g + probed I f b g:= by
  simp only [probed,dot,Pi.add_apply,add_mul,sum_add_distrib]
lemma probed_mono (h : ∀ x, a x ≤ f x) (hb : ∀ x, 0 ≤ b x) (I:Finset ι) (g:Moves F) :
    probed I a b g ≤ probed I f b g:= by
  refine sum_le_sum fun x _=> mul_le_mul_of_nonneg_right (h x) ?_
  exact look_nonneg (fun y=> hb (g • y)) _ _
lemma probed_cut (hR : ∀ V ∈ R, Ray V) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hi:i ∉ I) (f:Space F → ℝ) (g:Moves F) :
    probed I (err a (cut i R f)) b g ≤
      probed I (err a f) b g +
      (R.card/(ringChar (F i):ℝ) * (probed I (err a f) b g + probed I a b g) +
        (probed (insert i I) (err a f) b g + probed (insert i I) a b g) /
          (ringChar (F i):ℝ)):= by
  let c:= (R.card:ℝ)/(ringChar (F i):ℝ)
  refine le_trans (probed_mono (f:=err a f + ((fun x=> c*((err a f + a) x)) +
    wide i (err a f + a))) (point_error hR ha f) hb I g) ?_
  rw [probed_add,probed_add I _ (wide _ _),probed_wide hi,probed_add (insert i I),
    ← probed_add I]
  exact le_of_eq (by simp only [probed,dot,c,mul_sum,mul_assoc])
lemma probed_err (ha : ∀ x, 0 ≤ b x) (a f:Space F → ℝ) (g:Moves F) :
    corr b a g ≤ corr b f g + probed ∅ (err a f) b g:= by
  rw [probed_empty,corr,corr,corr,← sum_add_distrib]
  refine sum_le_sum fun x _=> ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by unfold err; linarith [neg_le_abs (f x-a x)]) (ha _)
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {g h: Moves F} {x: Space F} {i: ι}
variable {a b f: Space F → ℝ} {W: ℝ}
variable {I J: Finset ι} {V: ∀ i, Finset (F i)}
variable {R: Finset (Finset (F i))}
variable {d: ℝ}
def Contrast (d:ℝ) (a b:Space F → ℝ) (g:Moves F) :=
  ∀ I:Finset ι, I.Nonempty → probed I a b g ≤ moduli F I * (corr b a g/d)
def Close (J:Finset ι) (a f:Space F → ℝ) (d:ℝ) :=
  ∀ b:Space F → ℝ, (∀ x, 0 ≤ b x) → ∀ g:Moves F, Contrast d a b g →
  ∀ I:Finset ι, Disjoint I J → probed I (err a f) b g ≤
    moduli F I * (5^J.card * (corr b a g/d))
lemma corr_pos (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (g:Moves F) :
    0 ≤ corr b a g:= sum_nonneg fun _ _=> mul_nonneg (hb _) (ha _)
lemma close_nil (ha : ∀ x, 0 ≤ a x) (hd:1 ≤ d):Close ∅ a a d:= by
  intro b hb g _ I _
  have hh:= corr_pos ha hb g
  have hh':= moduli_pos F I
  have hp:0 < d:= by linarith
  simp only [probed,dot,err,sub_self,abs_zero,zero_mul,sum_const_zero]
  positivity
lemma Contrast.normal (hg:Contrast d a b g)
    (hd:1 ≤ d) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (I:Finset ι) :
    probed I a b g ≤ moduli F I * corr b a g:= by
  rcases I.eq_empty_or_nonempty with h | h
  · subst I
    simp [probed_empty,moduli]
  · exact (hg I h).trans (mul_le_mul_of_nonneg_left
      (div_le_self (corr_pos ha hb _) hd) (moduli_pos F _).le)
set_option maxHeartbeats 1600000 in
lemma Close.next (h:Close J a f d) (ha : ∀ x, 0 ≤ a x) (hd:1 ≤ d)
    (hR : ∀ V ∈ R, Ray V) (hr:R.card/(ringChar (F i):ℝ) ≤ 1/d) (hi:i ∉ J) :
    Close (insert i J) a (cut i R f) d:= by
  intro b hb g hg I hI
  rw [disjoint_insert_right] at hI
  obtain ⟨hi',hI⟩:= hI
  have h':= h b hb g hg
  let W:= 5^J.card * (corr b a g/d)
  let q:= moduli F I
  have hq:= moduli_pos F I
  have hv:= corr_pos ha hb g
  have hd' : 0 < d:= by linarith
  have hw:corr b a g/d ≤ W:= le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hw' : 0 ≤ W:= le_trans (by positivity) hw
  have he:q * (corr b a g/d) ≤ q*W:= mul_le_mul_of_nonneg_left hw hq.le
  have ht:moduli F (insert i I) = (ringChar (F i):ℝ)*q:= prod_insert hi'
  have hh:(probed (insert i I) (err a f) b g + probed (insert i I) a b g) /
      (ringChar (F i):ℝ) ≤ q*W + q*W:= by
    rw [div_le_iff₀ (prime_pos _)]
    refine le_trans (add_le_add (h' _ (disjoint_insert_left.mpr ⟨hi,hI⟩))
      (hg _ (insert_nonempty _ _))) ?_
    rw [ht]
    change _ * q * W + _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left he (prime_pos (F i)).le]
  have hs:R.card/(ringChar (F i):ℝ) * (probed I (err a f) b g + probed I a b g) ≤
      q*W + q*W:= by
    rw [mul_add]
    refine add_le_add ?_ ?_
    · exact (mul_le_mul_of_nonneg_left (h' _ hI) (by positivity)).trans
        (mul_le_of_le_one_left (mul_nonneg hq.le hw') (hr.trans (one_div_le_one_div_of_le
          (by norm_num) hd |>.trans (by norm_num))))
    · refine (mul_le_mul hr (hg.normal hd ha hb I) (probed_nonneg ha hb _ _)
        (by positivity)).trans (le_trans (le_of_eq ?_) he)
      unfold q
      ring
  refine (probed_cut hR ha hb hi' f g).trans ?_
  rw [card_insert_of_notMem hi,pow_succ']
  apply le_trans (add_le_add (h' _ hI) (add_le_add hs hh))
  unfold q W
  exact le_of_eq (by ring)
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {h: Moves F} {i j: ι} {r L: ℝ}
variable {a f: Space F → ℝ} {Z: ℝ}
variable {I: Finset ι}
variable {P A: ℝ} {R: Finset (Finset (F i))}
variable {d: ℝ}
namespace Filtering
variable (u: Filtering a r P A Z L)
include u
lemma partial_amp (I:Finset ι):amp Z I.card ≤ L:= by
  have hz:= u.zpos
  refine le_trans ?_ u.enough
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀
    (by linarith [u.scale])) (card_le_univ _)) hz.le
lemma overhead (hd:1 ≤ d) (hL:d ≤ L) (i:ι) :
    (selected a r Z i).card/(ringChar (F i):ℝ) ≤ 1/d:= by
  rw [div_le_div_iff₀ (prime_pos _) (by linarith),one_mul]
  have h:1 ≤ L:= by linarith
  exact (mul_le_mul (u.rank i) hL (by linarith) (by linarith)).trans
    (by rw [← sq]; exact (pow_le_pow_right₀ h (by decide:2 ≤ 18)).trans (u.prime i))
set_option maxHeartbeats 1600000 in
theorem construct (hd:1 ≤ d) (hL:d ≤ L) (I:Finset ι) :
    ∃ f:Space F → ℝ, Close I a f d ∧ Caps f r P (amp Z I.card) ∧
      sqMass f ≤ r*A^2 + I.card * (r/Z^10) ∧
      ∀ j U, Ray U → (j ∈ I ∨ U ∉ selected a r Z j) →
       sqMass (mean j U f) ≤ r/Z^9 + I.card*(r/Z^10):= by
  have hr:= u.pos
  have hz:= u.zpos
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨a,close_nil u.nonneg hd,?_,?_,?_⟩
    · simpa [amp] using u.input.up u.pos u.height u.cheap
    · simpa using u.input.energy u.prior
    · intro j U hu h
      have h' : U ∉ selected a r Z j:= h.resolve_left (notMem_empty _)
      simp only [card_empty,Nat.cast_zero,zero_mul,add_zero]
      exact le_of_not_ge fun h=> h' (mem_filter.mpr ⟨mem_univ _,hu,h⟩)
  | @insert i I hi ih =>
    obtain ⟨f,hc,hf,he,hq⟩:= ih
    let R:= selected a r Z i
    have hR : ∀ U ∈ R, Ray U:= fun _=> selected_ray
    have hf':= hf.up u.pos u.height (u.partial_amp I)
    refine ⟨cut i R f,hc.next u.nonneg hd hR (u.overhead hd hL _) hi,?_,?_,?_⟩
    · refine (hf.cut hR).up u.pos u.height ?_
      unfold amp
      rw [card_insert_of_notMem hi,pow_succ (Z^13),← mul_assoc]
      exact mul_le_mul_of_nonneg_left (u.growth i) (by positivity)
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (u.increase hf' _).trans (by linarith only [he])
    · intro j U hU hh
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      by_cases hv:j ∈ I ∨ U ∉ selected a r Z j
      · rw [mean_cut]
        exact (u.increase (hf'.average hU) _).trans (by linarith only [hq j U hU hv])
      push Not at hv
      have e:j = i:= (mem_insert.mp (hh.resolve_right (not_not.mpr hv.2))).resolve_right hv.1
      subst j
      exact (u.hits hf' hv.2).trans (by
        rw [add_mul,one_mul,← add_assoc]
        exact le_add_of_nonneg_left (by positivity))
end Filtering
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {g: Moves F} {x: Space F} {i: ι} {r L: ℝ}
variable {a b f: Space F → ℝ} {Z: ℝ}
variable {P A: ℝ}
variable {d: ℝ}
namespace Filtering
variable (u: Filtering a r P A Z L)
include u
set_option maxHeartbeats 1600000 in
theorem finish (hd:2*(5:ℝ)^Fintype.card ι ≤ d) (hL:d ≤ L) :
    ∃ f:Space F → ℝ, Caps f r P L ∧ sqMass f ≤ r*(A^2+1) ∧ Quiet f r Z ∧
      ∀ b:Space F → ℝ, (∀ x, 0 ≤ b x) → ∀ g:Moves F, Contrast d a b g →
        corr b a g / 2 ≤ corr b f g:= by
  have hd' : 1 ≤ d:= by
    have:1 ≤ (5:ℝ)^Fintype.card ι:= one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨f,hc,hf,he,hq⟩:= u.construct hd' hL univ
  have hz:= u.zpos
  have hz':= u.scale
  have hr:= u.pos
  have hh:(univ:Finset ι).card * (r/Z^10) ≤ r/Z^9:= by
    rw [card_univ]
    refine (mul_le_mul_of_nonneg_right u.dim (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  refine ⟨f,hf.up hr u.height (u.partial_amp _),?_,?_,?_⟩
  · have hh':= hh.trans (div_le_self hr.le (one_le_pow₀ (by linarith)))
    linarith
  · intro i U hu
    apply (hq i U hu (Or.inl (mem_univ _))).trans
    refine (add_le_add le_rfl hh).trans ?_
    field_simp
    linarith
  · intro b hb g hg
    have hh':= hc b hb g hg ∅ (by simp)
    simp only [moduli,prod_empty,one_mul,card_univ] at hh'
    have hh₁:= corr_pos u.nonneg hb g
    have hh₂:5^Fintype.card ι * (corr b a g/d) ≤ corr b a g/2:= by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith only [mul_le_mul_of_nonneg_right hd hh₁]
    linarith only [hh',hh₂,probed_err hb a f g]
end Filtering
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {S: Finset (Moves F)} {g: Moves F} {x: Space F} {i: ι} {r T L K: ℝ} {n: ℕ}
variable {a b f: Space F → ℝ} {Z: ℝ}
variable {P A: ℝ}
variable {d: ℝ}
variable {l: ℕ}
theorem Costs.contrast_count (u:Costs (Fintype.card ι) n l P T L Z K L r)
    (v:Filtering a r P A Z L) (hb : ∀ x, 0 ≤ b x)
    (hb' : sqMass b ≤ r*K) (hA:A^2+1 ≤ K)
    (hd:2*(5:ℝ)^Fintype.card ι ≤ d) (hd' : d ≤ L)
    (hS : ∀ g ∈ S, 2*(r/K) ≤ corr b a g ∧ Contrast d a b g)
    (hp : ∀ i, T^4 < (ringChar (F i):ℝ))
    (hchar:Function.Injective (fun i=> ringChar (F i))) :
    (S.card:ℝ) ≤ r*T^(82+2*Fintype.card ι):= by
  obtain ⟨f,hf,he,hq,hh⟩:= v.finish hd hd'
  refine u.quiet_count hf (he.trans (mul_le_mul_of_nonneg_left hA v.pos.le)) hb' ?_ hp hchar hq
  intro g hg
  obtain ⟨h₁,h₂⟩:= hS _ hg
  exact (show r/K ≤ corr b a g / 2 by linarith).trans (hh _ hb _ h₂)
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {m n l e d: ℕ} {A P r T L Z: ℝ}
-- AffineCount
def Ready (m:ℕ) (A P r:ℝ) :=
  ∃ n l T L Z, Costs m n l P T L Z (A^4) L r ∧ A ≤ Z ∧
    Z^13 ≤ L ∧ amp Z m ≤ L ∧ (10:ℝ)^(2*m) ≤ L ∧ L^18 ≤ P ∧
    T^5 < P ∧ T^(82+2*m) ≤ P^((1:ℝ)/100)
set_option maxHeartbeats 1600000 in
lemma make_ready
    (ha:10 ≤ A) (hm:(m:ℝ) ≤ A) (hd:(10:ℝ)^(2*m) ≤ A) (hr:0 < r)
    (hT:T^d = P) (hL:L^e = T) (hZ:Z = (A^4)^(6^(l+1))) (hl₁:0 < L)
    (h₁:Z^(14*(m+1)) ≤ L) (h₂:96*(total n m+1) ≤ e)
    (h₃:r*L^11 < L^l) (h₄:r^2 * L^10 ≤ T^n)
    (h₅:100*(82+2*m) ≤ d):Ready m A P r:= by
  have ha' : 1 ≤ A:= by linarith
  have hk:10 ≤ A^4:= ten_pow ha (by decide)
  have hz:A ≤ Z:= by
    rw [hZ]
    exact (le_self_pow₀ ha' (by decide:4 ≠ 0)).trans
      (le_self_pow₀ (by linarith) (by positivity))
  have hz' : 1 ≤ Z:= ha'.trans hz
  have h₁' : Z^13 ≤ L :=
    (pow_le_pow_right₀ hz' (by omega:13 ≤ 14*(m+1))).trans h₁
  have hzl:Z ≤ L:= (le_self_pow₀ hz' (by decide)).trans h₁'
  have hal:= hz.trans hzl
  have hl:1 ≤ L:= ha'.trans hal
  have ht:L^2 ≤ T:= by rw [← hL]; exact pow_le_pow_right₀ hl (by omega)
  have hlt:L ≤ T:= (le_self_pow₀ hl (by decide)).trans ht
  have ht':= hl.trans hlt
  have ht'' : 1 < T:= by linarith
  have h₆:T^9 ≤ P:= by rw [← hT]; exact pow_le_pow_right₀ ht' (by omega)
  refine ⟨n,l,T,L,Z,⟨hk,hm.trans hz,hr,hl₁.le,hZ.symm.le,hzl,le_rfl,ht,?_,h₆,h₃,?_,h₄⟩,
    hz,h₁',?_,hd.trans hal,?_,?_,?_⟩
  · have hh:(2:ℝ)^m ≤ L:= by
      refine le_trans ?_ (hd.trans hal)
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num:(2:ℝ) ≤ 10) m).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (mul_le_mul_of_nonneg_left hh hl₁.le).trans (by rwa [← sq])
  · rw [← pow_mul,← hL]
    exact pow_le_pow_right₀ hl h₂
  · unfold amp
    rw [← pow_mul,← pow_succ']
    exact (pow_le_pow_right₀ hz' (by omega)).trans h₁
  · rw [← hT,← hL,← pow_mul]
    exact pow_le_pow_right₀ hl (by nlinarith)
  · rw [← hT]
    exact pow_lt_pow_right₀ ht'' (by omega)
  · rw [← hT,← rpow_natCast,← rpow_natCast,← rpow_mul (by linarith:0 ≤ T)]
    apply rpow_le_rpow_of_exponent_le ht'
    norm_num
    have hh:100 * (82 + 2*(m:ℝ)) ≤ d:= by exact_mod_cast h₅
    linarith
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {m n l b e d: ℕ} {A P r T L Z: ℝ}
set_option maxHeartbeats 1600000 in
theorem ready_exponent (m b:ℕ) :
    ∃ N:ℕ, ∀ A P r:ℝ, 10 ≤ A → (m:ℝ) ≤ A → (10:ℝ)^(2*m) ≤ A →
      0 < P → A^N ≤ P → 0 < r → r ≤ P^b → Ready m A P r:= by
  let d:= 100*(82+2*m)
  let n:= d*(b*2)+10
  let e:= 96*(total n m+1)
  let l:= e*(d*b)+12
  let j:= 6^(l+1)
  let N:= 4*j*(14*(m+1))*e*d
  refine ⟨N,fun A P r ha hm hd hp hN hr hr'=> ?_⟩
  have hd' : d ≠ 0:= by unfold d; omega
  have he' : e ≠ 0:= by unfold e; omega
  let T:= P^((d:ℝ)⁻¹)
  let L:= T^((e:ℝ)⁻¹)
  let Z:= (A^4)^j
  have ht:0 < T:= rpow_pos_of_pos hp _
  have hl:0 < L:= rpow_pos_of_pos ht _
  have hT:T^d = P:= rpow_inv_natCast_pow hp.le hd'
  have hL:L^e = T:= rpow_inv_natCast_pow ht.le he'
  have ha' : 1 < A:= by linarith
  have hz:Z^(14*(m+1)) ≤ L:= by
    apply (pow_le_pow_iff_left₀ (by unfold Z; positivity) hl.le he').mp
    apply (pow_le_pow_iff_left₀ (by unfold Z; positivity) (by positivity) hd').mp
    rw [hL,hT]
    unfold Z
    simp only [← pow_mul]
    exact hN
  have hz' : 1 < L:= lt_of_lt_of_le
    (one_lt_pow₀ (one_lt_pow₀ (one_lt_pow₀ ha' (by decide:4 ≠ 0))
      (by unfold j; positivity)) (by positivity)) hz
  have hlt:L ≤ T:= (le_self_pow₀ hz'.le he').trans hL.le
  have h₂:r ≤ T^(d*b):= hr'.trans (by rw [← hT,pow_mul T d b])
  refine make_ready (n:=n) (l:=l) ha hm hd hr hT hL rfl hl hz le_rfl ?_ ?_ le_rfl
  · have h₃:r ≤ L^(e*(d*b)):= h₂.trans (by rw [pow_mul L e (d*b),hL])
    refine (mul_le_mul_of_nonneg_right h₃ (by positivity:0 ≤ L^11)).trans_lt ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hz' (by unfold l; omega)
  · unfold n
    rw [pow_add,← mul_assoc d b 2,pow_mul T (d*b)]
    exact mul_le_mul (pow_le_pow_left₀ hr.le h₂ _) (pow_le_pow_left₀ hl.le hlt _)
      (by positivity) (by positivity)
def Adequate (b:ℕ) (A P:ℝ) :=
  ∀ m ≤ b, ∀ r, 0 < r → r ≤ P^b → Ready m A P r
theorem adequate_exponent (b:ℕ) :
    ∃ N:ℕ, ∀ A P:ℝ, 10 ≤ A → (b:ℝ) ≤ A → (10:ℝ)^(2*b) ≤ A →
      0 < P → A^N ≤ P → Adequate b A P:= by
  choose k hk using fun m=> ready_exponent m b
  refine ⟨(range (b+1)).sup k,fun A P ha hb hd hp he m hm r hr hr' =>
    hk m A P r ha ((Nat.cast_le.mpr hm).trans hb)
      ((pow_le_pow_right₀ (by norm_num) (by omega)).trans hd) hp ?_ hr hr'⟩
  exact (pow_le_pow_right₀ (by linarith) (le_sup (f:=k) (mem_range.mpr (by omega)))).trans he
end Erdos89.Symmetry
end
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Symmetry
open Spatial
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {S: Finset (Moves F)} {g h: Moves F} {x: Space F} {i: ι} {r T L: ℝ} {n: ℕ}
variable {a b f: Space F → ℝ} {Z: ℝ}
variable {P A: ℝ}
variable {d: ℝ}
lemma initial_loss (ha:10 ≤ A):A^2 + 1 ≤ A^4:= by
  nlinarith [show 2 ≤ A^2 by nlinarith,show A^4 = (A^2)^2 by ring]
lemma first_corr (ha:10 ≤ A) (hr:0 < r):2*(r/A^4) ≤ r/A:= by
  have h:0 < A:= by linarith
  field_simp
  nlinarith [show A^2 ≤ A^3 from pow_le_pow_right₀ (by linarith) (by decide)]
set_option maxHeartbeats 1600000 in
theorem affine_count (u:Ready (Fintype.card ι) A P r) (ha:10 ≤ A)
    (hp : ∀ i, P ≤ (ringChar (F i):ℝ)) (hchar:Function.Injective (fun i=> ringChar (F i)))
    (hx:Caps a r P A) (hx' : ∀ x, 0 ≤ a x) (hy:Caps b r P A) (hy' : ∀ x, 0 ≤ b x)
    (hd:2*(5:ℝ)^Fintype.card ι ≤ d) (hd' : d ≤ A)
    (hS : ∀ g ∈ S, r/A ≤ corr b a g ∧ Contrast d a b g) :
    (S.card:ℝ) ≤ r*P^((1:ℝ)/100):= by
  obtain ⟨n,l,T,L,Z,w,hZ,hL,hA,hm,hP,hT,he⟩:= u
  have ht:0 < T:= by linarith [w.top]
  have hv:0 < P:= lt_trans (by positivity) hT
  have h₀:0 ≤ A:= by linarith
  have v:Filtering a r P A Z L:= ⟨w.pos,hv,w.z_floor,hx,hx',h₀,hZ,w.dim,hL,hA,hm,
    fun i=> hP.trans (hp _)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he w.pos.le)
  refine w.contrast_count v hy' ((hy.energy h₀).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (initial_loss ha)) w.pos.le))
    (initial_loss ha) hd (hd'.trans (hZ.trans w.small)) ?_ ?_ hchar
  · intro g hg
    exact ⟨(first_corr ha w.pos).trans (hS _ hg).1,(hS _ hg).2⟩
  · intro i
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by linarith [w.top]) (by decide:4 ≤ 5))
      (hT.trans_le (hp _))
set_option maxHeartbeats 1600000 in
theorem reciprocal_count {E:Type*} [Field E] [Fintype E] [DecidableEq E]
    {f b:Space (Twin E) → ℝ} {S:Finset (Moves (Twin E))}
    (u:Ready 2 A P r) (ha:10 ≤ A) (hp:P ≤ (ringChar E:ℝ)) (hr:r ≤ ringChar E*A)
    (hx:Caps f r P A) (hy:Caps b r P A) (hs : ∀ i, SliceBound f i A)
    (hS : ∀ g ∈ S, r/A ≤ corr b f g ∧ Reciprocal g) :
    (S.card:ℝ) ≤ r*P^((1:ℝ)/100):= by
  obtain ⟨n,l,T,L,Z,w,hZ,_,_,_,_,hT,he⟩:= u
  have ht:0 < T:= by linarith [w.top]
  have hv:= prime_pos E
  have h₀:0 ≤ A:= by linarith
  have ha':= hZ.trans (w.small.trans w.lt)
  have h₁:A^2 ≤ A^4:= (le_add_of_nonneg_right zero_le_one).trans (initial_loss ha)
  have h₂:T^4 < (ringChar E:ℝ) :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by linarith [w.top]) (by decide:4 ≤ 5)) (hT.trans_le hp)
  have h₃:T^3 * (r*T) < (ringChar E:ℝ)^2:= by
    calc
      _ ≤ T^3*(ringChar E*T*T):= by gcongr; exact hr.trans (mul_le_mul_of_nonneg_left ha' hv.le)
      _ = T^5*(ringChar E:ℝ):= by ring
      _ < _:= by rw [sq]; exact mul_lt_mul_of_pos_right (hT.trans_le hp) hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he w.pos.le)
  have he':= mul_le_mul_of_nonneg_left h₁ w.pos.le
  exact w.twin_count (hx.up w.pos (lt_trans (by positivity) hT) (hZ.trans w.small)) ((hx.energy h₀).trans he') ((hy.energy h₀).trans he')
    (fun g hg=> (div_le_div_of_nonneg_left w.pos.le (by linarith:0 < A)
      (le_self_pow₀ (by linarith) (by decide))).trans (hS _ hg).1)
    (fun _ hg=> (hS _ hg).2) h₂ h₃ (fun i x=> (hs i x).trans ha')
end Erdos89.Symmetry
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: α → Space F} {g: Moves F} {I: Finset ι} {i: ι} {N r: ℝ}
-- MaxProjection
def density (E:Finset α) (X:α → Space F) (N r:ℝ) (u:Space F) :=
  (r/N) * freq E X u
def compatible (E:Finset α) (X Y:α → Space F) (g:Moves F) (I:Finset ι) :=
  (E ×ˢ E).filter (fun p=> Agrees I (g • (X p.1)) (Y p.2))
lemma density_nn (E:Finset α) (X:α → Space F) (hn:0 < N) (hr:0 < r) (x) :
    0 ≤ density E X N r x:= mul_nonneg (by positivity) (freq_nonneg _ _ _)
lemma density_sum (E:Finset α) (X:α → Space F) (N r:ℝ) (f:Space F → ℝ) :
    ∑ u, density E X N r u * f u = r/N * ∑ x ∈ E, f (X x):= by
  simp only [density,mul_assoc,← mul_sum]
  congr 1
  rw [← sum_fiberwise E X]
  refine sum_congr rfl fun u _=> ?_
  unfold freq
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx=> by rw [(mem_filter.mp hx).2]
lemma agrees_action (g:Moves F) (I:Finset ι) (x y:Space F) :
    Agrees I x y ↔ Agrees I (g • x) (g • y):= by
  constructor
  · intro h i hi
    rw [act_coord,act_coord,h i hi]
  · intro h i hi
    exact (MulAction.toPerm (g i)).injective (h i hi)
lemma look_density (E:Finset α) (Y:α → Space F) (N r:ℝ)
    (g:Moves F) (I:Finset ι) (x:Space F) :
    look I (pull g (density E Y N r)) x =
      r/N * ∑ y ∈ E, if Agrees I (g • x) (Y y) then (1:ℝ) else 0:= by
  let p:= fun u=> if Agrees I (g • x) u then (1:ℝ) else 0
  apply Eq.trans _ (density_sum E Y N r p)
  simp only [look,pull,sum_filter]
  apply Fintype.sum_equiv (MulAction.toPerm g)
  intro y
  change _ = density E Y N r (g • y) * p (g • y)
  simp only [p,← agrees_action,mul_ite,mul_zero,mul_one]
theorem projection_value (E:Finset α) (X Y:α → Space F) (N r:ℝ)
    (g:Moves F) (I:Finset ι) :
    probed I (density E X N r) (density E Y N r) g =
      (r/N)^2 * (compatible E X Y g I).card:= by
  rw [probed,dot,density_sum,sq,mul_assoc]
  simp_rw [look_density,← mul_sum]
  unfold compatible
  rw [← sum_boole,sum_product]
lemma corr_value (E:Finset α) (X Y:α → Space F) (N r:ℝ) (g:Moves F) :
    corr (density E Y N r) (density E X N r) g =
      (r/N)^2 * (compatible E X Y g ∅).card:= by
  rw [← probed_empty,projection_value]
lemma compatible_empty {p:α × α} :
    p ∈ compatible E X Y g ∅ ↔ p ∈ E ×ˢ E ∧ g • X p.1 = Y p.2:= by
  simp only [compatible,mem_filter,agrees_empty]
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E D: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: α → Space F} {g: Moves F} {J I: Finset ι} {i: ι} {N r A: ℝ} {b: ℕ}
def Constant (X:α → Space F) (D:Finset α) (J:Finset ι) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i ∈ J, X x i = X y i
def Limited (E:Finset α) (X:α → Space F) (J:Finset ι) (k B:ℝ) :=
  ∀ D ⊆ E, Constant X D J → D.card*k ≤ B
lemma Limited.weaken {k k' B B' : ℝ} (h:Limited E X I k B)
    (h₁:I ⊆ J) (h₂:k' ≤ k) (h₃:B ≤ B'):Limited E X J k' B':= by
  intro D hD hX
  exact (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans ((h D hD
    (fun _ hx _ hy _ hi=> hX _ hx _ hy _ (h₁ hi))).trans h₃)
lemma Limited.sub {k B:ℝ} (h:Limited E X I k B) (hD:D ⊆ E) :
    Limited D X I k B:= fun _ hd=> h _ (hd.trans hD)
lemma compatible_bound (hE:(E.card:ℝ) ≤ N) (hn:0 < N) (hr:0 < r)
    (h:Limited E Y univ r N) (X:α → Space F) (g:Moves F) :
    ((compatible E X Y g ∅).card:ℝ) ≤ N^2/r:= by
  have he : ∀ x ∈ compatible E X Y g ∅, Prod.fst x ∈ E :=
    fun p hp=> (mem_product.mp (compatible_empty.mp hp).1).1
  rw [sq,mul_div_assoc]
  refine Spatial.count_by he hE (div_nonneg hn.le hr.le) ?_
  intro B hB hx
  rw [le_div_iff₀ hr]
  have hi:Set.InjOn Prod.snd ↑B:= fun p hp q hq h=> Prod.ext (hx _ hp _ hq) h
  rw [← card_image_of_injOn hi]
  apply h
  · intro x hx
    obtain ⟨p,hp,rfl⟩:= mem_image.mp hx
    exact (mem_product.mp (compatible_empty.mp (hB hp)).1).2
  · intro x hu y hv i _
    obtain ⟨p,hp,rfl⟩:= mem_image.mp hu
    obtain ⟨q,hq,rfl⟩:= mem_image.mp hv
    apply congrFun
    rw [← (compatible_empty.mp (hB hp)).2,← (compatible_empty.mp (hB hq)).2,hx p hp q hq]
lemma density_block (hn:0 < N) (hr:0 < r) (E:Finset α) (X:α → Space F)
    (B:Finset (Space F)) :
    blockMass (density E X N r) B = r/N * (E.filter fun x=> X x ∈ B).card:= by
  have he:= density_sum E X N r (fun u=> if u ∈ B then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul] at he
  unfold blockMass
  simpa only [abs_of_nonneg (density_nn E X hn hr _),mul_one] using he
lemma density_slice (hn:0 < N) (hr:0 < r)
    (h:Limited E X (univ.erase i) r (N*A)) :
    SliceBound (density E X N r) i A:= by
  intro x
  let e:= fun y:F i=> x + Pi.single i y
  have hi:Function.Injective e:= (add_right_injective x).comp (Pi.single_injective i)
  change ∑ y, |density E X N r (e y)| ≤ A
  rw [← sum_image (f:=fun y=> |density E X N r y|) hi.injOn]
  rw [show (∑ y ∈ univ.image e, |density E X N r y|) = _ from density_block hn hr E X _,
    div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm r,mul_comm A]
  refine h _ (filter_subset _ _) ?_
  intro a ha b hb j hj
  obtain ⟨u,_,hu⟩:= mem_image.mp (mem_filter.mp ha).2
  obtain ⟨v,_,hv⟩:= mem_image.mp (mem_filter.mp hb).2
  rw [← hu,← hv]
  simp [e,Pi.single_eq_of_ne (mem_erase.mp hj).1]
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E D: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: α → Space F} {g: Moves F} {I: Finset ι} {i: ι} {N r A d Z W: ℝ}
structure Bounds (E:Finset α) (X:α → Space F) (N r W A:ℝ):Prop where
  card:(E.card:ℝ) ≤ N
  full:Limited E X univ r N
  fix : ∀ i, Limited E X {i} W (N*A)
  erase : ∀ i, Limited E X (univ.erase i) r (N*((ringChar (F i):ℝ)*A))
set_option maxHeartbeats 1600000 in
theorem Bounds.caps (h:Bounds E X N r W A)
    (hn:0 < N) (hr:0 < r) (hw:0 < W) (ha:1 ≤ A) :
    Caps (density E X N r) r W A:= by
  intro B M ht
  let D:= E.filter fun x=> X x ∈ B
  have hs:D ⊆ E:= filter_subset _ _
  have hb : ∀ x ∈ D, X x ∈ B:= fun _ h=> (mem_filter.mp h).2
  rw [density_block hn hr,div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm r,mul_comm _ N]
  cases ht with
  | any =>
    have hc:(D.card:ℝ) ≤ N:= (Nat.cast_le.mpr (card_le_card hs)).trans h.card
    exact (mul_le_mul_of_nonneg_right hc hr.le).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr.le ha) hn.le)
  | one he =>
    have hh:= h.full D hs (fun x hx y hy i _=> congrFun (he _ (hb x hx) _ (hb y hy)) i)
    rw [one_mul]
    exact hh.trans (le_mul_of_one_le_right hn.le ha)
  | fix i he =>
    have hh:= h.fix i D hs (by
      intro x hx y hy j hj
      obtain rfl:= mem_singleton.mp hj
      exact he _ (hb _ hx) _ (hb _ hy))
    rw [show N*(r/W*A) = (N*A)*r/W by ring,le_div_iff₀ hw,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh hr.le
  | rest i he =>
    exact h.erase i D hs (fun _ hx _ hy j hj =>
      he _ (hb _ hx) _ (hb _ hy) j (mem_erase.mp hj).1.symm)
def redSlice (E:Finset α) (X Y:α → Space F) (N r H d:ℝ) :=
  (univ:Finset (Moves F)).filter (fun g =>
    N^2/(r*H) ≤ ((compatible E X Y g ∅).card:ℝ) ∧
      ∀ I:Finset ι, I.Nonempty →
        ((compatible E X Y g I).card:ℝ) ≤
          moduli F I * (((compatible E X Y g ∅).card:ℝ)/d))
set_option maxHeartbeats 1600000 in
lemma redSlice_count (hn:0 < N) (hr:0 < r) (hw:0 < W)
    (ha:10 ≤ A) (hh:0 < Z) (hh' : Z ≤ A) (hu:Ready (Fintype.card ι) A W r)
    (hp : ∀ i, W ≤ (ringChar (F i):ℝ)) (hchar:Function.Injective (fun i=> ringChar (F i)))
    (hd:2*(5:ℝ)^Fintype.card ι ≤ d) (hd' : d ≤ A)
    (hx:Bounds E X N r W A) (hy:Bounds E Y N r W A) :
    ((redSlice E X Y N r Z d).card:ℝ) ≤ r * W^((1:ℝ)/100):= by
  refine affine_count hu ha hp hchar (hx.caps hn hr hw (by linarith))
    (density_nn _ _ hn hr) (hy.caps hn hr hw (by linarith)) (density_nn _ _ hn hr) hd hd' ?_
  intro g hg
  obtain ⟨h₁,h₂⟩:= (mem_filter.mp hg).2
  constructor
  · rw [corr_value]
    calc
      _ ≤ r/Z:= div_le_div_of_nonneg_left hr.le hh hh'
      _ = (r/N)^2 * (N^2/(r*Z)):= by field_simp
      _ ≤ _:= by gcongr
  · intro I hi
    rw [projection_value,corr_value]
    refine (mul_le_mul_of_nonneg_left (h₂ I hi) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E D: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: α → Space F} {g: Moves F} {J I: Finset ι} {i: ι}
abbrev partF (F:ι → Type*) (J:Finset ι):= fun i:J=> F i
abbrev down (X:α → Space F) (J:Finset ι):α → Space (partF F J):= fun x i=> X x i
abbrev pick (g:Moves F) (J:Finset ι):Moves (partF F J):= fun i=> g i
def fit (E:Finset α) (X Y:α → Space F) (g:Moves F) (J:Finset ι) :=
  (E ×ˢ E).filter fun p=> ∀ i ∈ J, g i • X p.1 i = Y p.2 i
lemma fit_down (E:Finset α) (X Y:α → Space F) (g:Moves F) (J:Finset ι) :
    compatible E (down X J) (down Y J) (pick g J) ∅ = fit E X Y g J:= by
  ext p
  rw [compatible_empty,fit,mem_filter]
  simp only [funext_iff,act_coord,down,pick,Subtype.forall]
lemma fit_sublist (E:Finset α) (X Y:α → Space F) (g:Moves F)
    (J:Finset ι) (I:Finset J) :
    compatible E (down X J) (down Y J) (pick g J) I =
      fit E X Y g (J \ I.image Subtype.val):= by
  ext p
  rw [compatible,fit,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    obtain ⟨hi,hi'⟩:= mem_sdiff.mp hi
    exact h ⟨i,hi⟩ (fun he=> hi' (mem_image_of_mem Subtype.val he))
  · intro h i hi
    exact h _ (mem_sdiff.mpr ⟨i.2,by
      intro he
      obtain ⟨j,hj,he⟩:= mem_image.mp he
      exact hi (Subtype.ext he ▸ hj)⟩)
lemma down_limited {k B:ℝ} {D:Finset J} (h:Limited E X (D.image Subtype.val) k B) :
    Limited E (down X J) D k B:= by
  intro U hu hc
  apply h _ hu
  intro x hx y hy i hi
  obtain ⟨j,hj,rfl⟩:= mem_image.mp hi
  exact hc _ hx _ hy j hj
lemma univ_down (J:Finset ι):(univ:Finset J).image Subtype.val = J:= by
  ext i
  simp
lemma erase_down (J:Finset ι) (i:J) :
    ((univ:Finset J).erase i).image Subtype.val = J.erase i.val:= by
  ext j
  simp only [mem_image,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨fun e=> hk (Subtype.ext e),k.2⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨j,h'⟩,fun e=> h (congrArg Subtype.val e),rfl⟩
lemma moduli_down (F:ι → Type*) [∀ i, Field (F i)] (J:Finset ι) (D:Finset J) :
    moduli (partF F J) D = moduli F (D.image Subtype.val):= by
  unfold moduli
  rw [prod_image Subtype.val_injective.injOn]
lemma moduli_remove (F:ι → Type*) [∀ i, Field (F i)] (J:Finset ι) (D:Finset J) :
    moduli (partF F J) D * moduli F (J \ D.image Subtype.val) = moduli F J:= by
  rw [moduli_down,mul_comm]
  refine prod_sdiff ?_
  intro i hi
  obtain ⟨j,_,rfl⟩:= mem_image.mp hi
  exact j.2
lemma moduli_erase (F:ι → Type*) [∀ i, Field (F i)] (hj:i ∈ J) :
    (ringChar (F i):ℝ) * moduli F (J.erase i) = moduli F J:= mul_prod_erase J (fun i=> (ringChar (F i):ℝ)) hj
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E D: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X: α → Space F} {J: Finset ι} {i: ι} {N r A W: ℝ} {b: ℕ}
structure Measures (E:Finset α) (X:α → Space F) (N r W B:ℝ):Prop where
  card:(E.card:ℝ) ≤ N
  full:Limited E X univ r N
  fix : ∀ i, Limited E X {i} W (N*B)
  proper : ∀ J:Finset ι, J ≠ univ → Limited E X J (moduli F J) (N*B)
def width (F:ι → Type*) [∀ i, Field (F i)] (r B:ℝ) (J:Finset ι) :=
  if J = univ then r else moduli F J / B
variable {B: ℝ}
lemma width_pos (F:ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hr:0 < r) (hB:0 < B) (J:Finset ι):0 < width F r B J:= by
  unfold width; split
  · exact hr
  · exact div_pos (moduli_pos F _) hB
lemma width_mod (hr:r*B ≤ moduli F univ) (hB:0 < B) (J:Finset ι) :
    width F r B J * B ≤ moduli F J:= by
  by_cases he:J = univ
  · subst J; simpa [width] using hr
  · simp only [width,if_neg he,div_mul_cancel₀ _ hB.ne',le_rfl]
set_option maxHeartbeats 1600000 in
lemma Measures.down (v:Measures E X N r W B) (hN:0 < N)
    (hr:r*B ≤ moduli F univ) (hB:0 < B) (h₁:1 ≤ A) (ha:B ≤ A) (J:Finset ι) :
    Bounds E (Classes.down X J) N (width F r B J) W A:= by
  refine ⟨v.card,down_limited ?_,?_,?_⟩
  · rw [univ_down]
    by_cases he:J = univ
    · subst J; simpa [width] using v.full
    rw [width,if_neg he]
    intro D hD hd
    rw [← mul_div_assoc,div_le_iff₀ hB]
    exact v.proper J he _ hD hd
  · intro i
    apply down_limited
    rw [image_singleton]
    exact (v.fix _).weaken Subset.rfl le_rfl (mul_le_mul_of_nonneg_left ha hN.le)
  · intro i
    apply down_limited
    rw [erase_down]
    intro D hD hx
    have he:J.erase i.val ≠ univ:= fun he=> notMem_erase i.val J (he.symm ▸ mem_univ _)
    have hh:= v.proper _ he D hD hx
    have hp:= prime_pos (F i)
    have ht:= width_mod hr hB J
    rw [← moduli_erase F i.2] at ht
    have hd:D.card * width F r B J ≤ N * (ringChar (F i):ℝ):= by
      apply le_of_mul_le_mul_right _ hB
      calc
        _ = (D.card:ℝ) * (width F r B J * B):= mul_assoc _ _ _
        _ ≤ D.card * ((ringChar (F i):ℝ) * moduli F (J.erase i.val)) :=
          mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
        _ = D.card * moduli F (J.erase i.val) * (ringChar (F i):ℝ):= by ring
        _ ≤ N*B*(ringChar (F i):ℝ):= mul_le_mul_of_nonneg_right hh hp.le
        _ = _:= by ring
    exact hd.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le h₁) hN.le)
lemma moduli_ge {U:ℝ} (h:1 ≤ U) (hp : ∀ i, U ≤ (ringChar (F i):ℝ))
    (hJ:J.Nonempty):U ≤ moduli F J:= by
  obtain ⟨i,hi⟩:= hJ
  rw [← moduli_erase F hi]
  exact (hp i).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_prod (fun j _=> h.trans (hp j))))
lemma moduli_le {U:ℝ} (h:1 ≤ U) (hp : ∀ i, (ringChar (F i):ℝ) ≤ U^2)
    (hJ:2*J.card ≤ b):moduli F J ≤ U^b:= by
  calc
    _ ≤ ∏ _i ∈ J, U^2:= prod_le_prod (fun _ _=> Nat.cast_nonneg _) (fun i _=> hp i)
    _ = U^(2*J.card):= by rw [prod_const,pow_mul]
    _ ≤ _:= pow_le_pow_right₀ h hJ
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: α → Space F} {g: Moves F} {J I: Finset ι} {i: ι} {N r d Z: ℝ}
variable {B Q: ℝ}
def rank (E:Finset α) (X Y:α → Space F) (g:Moves F) (d:ℝ) (J:Finset ι) :=
  (fit E X Y g J).card * moduli F J / d^J.card
set_option maxHeartbeats 1600000 in
lemma rank_sub (hd:1 ≤ d) (h : ∀ I, rank E X Y g d I ≤ rank E X Y g d J)
    (I:Finset J) (hi:I.Nonempty) :
    (compatible E (down X J) (down Y J) (pick g J) I).card ≤
      moduli (partF F J) I * (((compatible E (down X J) (down Y J) (pick g J) ∅).card:ℝ)/d):= by
  rw [fit_sublist,fit_down]
  let K:= J \ I.image Subtype.val
  have he:K.card + I.card = J.card:= by
    have ht:I.image Subtype.val ⊆ J:= by
      intro i hi
      obtain ⟨i,_,rfl⟩:= mem_image.mp hi
      exact i.2
    simpa [card_image_of_injective _ Subtype.val_injective] using card_sdiff_add_card_eq_card ht
  have hd' : 0 < d:= by linarith
  have hh:= h K
  rw [rank,rank,← moduli_remove F J I,← he,pow_add,
    div_le_div_iff₀ (by positivity) (by positivity)] at hh
  have hp:= moduli_pos F K
  have ht:0 < moduli F K*d^K.card:= by positivity
  rw [← mul_div_assoc,le_div_iff₀ hd']
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ hd (card_pos.mpr hi).ne') (Nat.cast_nonneg _)) ?_
  apply le_of_mul_le_mul_right _ ht
  unfold K at *
  linarith only [hh]
lemma rank_main (_hn:0 < N) (hr:0 < r) (hz:0 < Z) (hd:1 ≤ d)
    (h : ∀ I, rank E X Y g d I ≤ rank E X Y g d J)
    (hh:N^2/(r*Z) ≤ (fit E X Y g univ).card) :
    N^2 * moduli F univ ≤
      (fit E X Y g J).card * moduli F J * r * (Z*d^Fintype.card ι):= by
  have hd' : 0 < d:= by linarith
  have he:= h univ
  rw [rank,rank,card_univ] at he
  have hp:= moduli_pos F J
  have ha:= div_le_self (by positivity:0 ≤ (fit E X Y g J).card * moduli F J)
    (one_le_pow₀ hd (n:=J.card))
  have hb:= (div_le_iff₀ (by positivity)).mp (he.trans ha)
  have hc:= (div_le_iff₀ (by positivity)).mp hh
  linarith only [mul_le_mul_of_nonneg_right hc (moduli_pos F univ).le,
    mul_le_mul_of_nonneg_right hb (by positivity:0 ≤ r*Z)]
set_option maxHeartbeats 1600000 in
theorem choose_projection (hE:(E.card:ℝ) ≤ N)
    (hn:0 < N) (hr:0 < r) (hz:0 < Z) (hd:1 ≤ d)
    (hb:Z*d^Fintype.card ι < B) (hb' : Z*d^Fintype.card ι ≤ Q)
    (hm:r*B ≤ moduli F univ) (hh:N^2/(r*Z) ≤ (fit E X Y g univ).card) :
    ∃ J:Finset ι, J.Nonempty ∧ pick g J ∈
      redSlice E (down X J) (down Y J) N (width F r B J) Q d:= by
  obtain ⟨J,_,he⟩:= exists_max_image univ (rank E X Y g d) (univ_nonempty)
  have h:= fun I=> he I (mem_univ _)
  have hl:= rank_main hn hr hz hd h hh
  have hd' : 0 < d:= by linarith
  have h₀:0 < Z*d^Fintype.card ι:= by positivity
  have hB:= h₀.trans hb
  have hQ:= h₀.trans_le hb'
  let f:= ((fit E X Y g J).card:ℝ)
  have hq:= moduli_pos F J
  have ha:N^2*B ≤ f * moduli F J * (Z*d^Fintype.card ι):= by
    apply le_of_mul_le_mul_right _ hr
    unfold f
    linarith only [hl,mul_le_mul_of_nonneg_left hm (sq_nonneg N)]
  refine ⟨J,?_,mem_filter.mpr ⟨mem_univ _,?_,rank_sub hd h⟩⟩
  · by_contra! hn'
    subst J
    simp [f,fit,moduli] at ha
    have hh':= mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hE 2) h₀.le
    nlinarith only [ha,hh',mul_lt_mul_of_pos_left hb (sq_pos_of_pos hn)]
  · rw [fit_down,div_le_iff₀ (mul_pos (width_pos F hr hB J) hQ)]
    have hf:0 ≤ f:= Nat.cast_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (width_pos F hr hB J).le) hf)
    unfold width
    by_cases hJ:J = univ
    · rw [if_pos hJ]
      apply le_of_mul_le_mul_right _ hq
      rw [← hJ] at hl
      linarith only [hl]
    · rw [if_neg hJ]
      unfold f at *
      field_simp
      linarith only [ha]
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E D: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: α → Space F} {g: Moves F} {i: ι} {N r w A d Z: ℝ} {b: ℕ}
variable {B Q: ℝ}
-- PairLists
structure Lists (E:Finset α) (N w:ℝ) (L:Finset (Finset (α × α))):Prop where
  sub : ∀ D ∈ L, D ⊆ E ×ˢ E
  small : ∀ D ∈ L, (D.card:ℝ) ≤ N^2/w^80
  total : ∑ D ∈ L, (D.card:ℝ) ≤ N^2*w^2
def Covered (E:Finset α) (X Y:α → Space F) (N r Z w:ℝ) :=
  ∃ L, Lists E N w L ∧ ∀ g:Moves F, N^2/(r*Z) ≤ (fit E X Y g univ).card →
    ∃ D ∈ L, fit E X Y g univ ⊆ D
lemma Lists.indexed {β:Type*} [DecidableEq β] (U:Finset β)
    (idx:β → Finset (α × α))
    (hs : ∀ u ∈ U, idx u ⊆ E ×ˢ E) (hb : ∀ u ∈ U, ((idx u).card:ℝ) ≤ N^2/w^80)
    (ht : ∑ u ∈ U, ((idx u).card:ℝ) ≤ N^2*w^2):Lists E N w (U.image idx):= by
  constructor
  · intro D hD
    obtain ⟨u,hu,rfl⟩:= mem_image.mp hD
    exact hs u hu
  · intro D hD
    obtain ⟨u,hu,rfl⟩:= mem_image.mp hD
    exact hb u hu
  · exact (sum_image_le_of_nonneg (fun _ _=> Nat.cast_nonneg _)).trans ht
lemma root100 (hw:0 < w):(w^100)^((1:ℝ)/100) = w:= by
  rw [← rpow_natCast_mul hw.le]
  norm_num
lemma fit_all (E:Finset α) (X Y:α → Space F) (g:Moves F) :
    fit E X Y g univ = compatible E X Y g ∅:= by
  ext p
  simp only [fit,mem_filter,compatible_empty,funext_iff,act_coord,mem_univ,forall_true_left]
structure Family (E:Finset α) (X Y:α → Space F)
    (N r Z B Q d w A:ℝ) (b:ℕ):Prop where
  n:0 < N
  pos:0 < r
  test:0 < Z
  high:1 ≤ B
  price:10 ≤ A
  large:B ≤ A
  wpos:1 ≤ w
  dim:2*Fintype.card ι ≤ b
  cheap:B ≤ w
  list:(2:ℝ)^Fintype.card ι ≤ w
  loss:Z*d^Fintype.card ι < B
  threshold:Z*d^Fintype.card ι ≤ Q
  fee:Q ≤ A
  start:2*(5:ℝ)^Fintype.card ι ≤ d
  slack:d ≤ A
  small:w^100 ≤ r*B
  big:r*B ≤ moduli F univ
  primes : ∀ i, w^100 ≤ (ringChar (F i):ℝ)
  distinct:Function.Injective fun i=> ringChar (F i)
  top:r ≤ (w^100)^b
  interval:Fintype.card ι ≥ 2 → ∀ i, (ringChar (F i):ℝ) ≤ (w^100)^2
  ready:Adequate b A (w^100)
  src:Measures E X N r (w^100) B
  tgt:Measures E Y N r (w^100) B
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: α → Space F} {g: Moves F} {J: Finset ι} {i: ι} {N r w A d Z: ℝ} {b: ℕ}
variable {B Q: ℝ}
namespace Family
variable (h: Family E X Y N r Z B Q d w A b)
include h
lemma Bpos:0 < B:= zero_lt_one.trans_le h.high
lemma width_scale:0 < w:= zero_lt_one.trans_le h.wpos
lemma base:1 ≤ w^100:= one_le_pow₀ h.wpos
lemma dpos:1 ≤ d:= by
  linarith [h.start,one_le_pow₀ (by norm_num:(1:ℝ) ≤ 5) (n:=Fintype.card ι)]
lemma width_top (hJ:J.Nonempty):width F r B J ≤ (w^100)^b:= by
  by_cases he:J = univ
  · subst J; simpa [width] using h.top
  rw [width,if_neg he]
  have hi:J ⊂ univ:= ssubset_univ_iff.mpr he
  have hj:= card_lt_card hi
  rw [card_univ] at hj
  exact (div_le_self (moduli_pos F _).le h.high).trans (moduli_le h.base
    (h.interval (by have:= card_pos.mpr hJ; omega)) (by have:= h.dim; omega))
lemma width_bot (hJ:J.Nonempty):w^80 ≤ width F r B J:= by
  have he:w^100 ≤ width F r B J * B:= by
    unfold width
    split
    · exact h.small
    · rw [div_mul_cancel₀ _ h.Bpos.ne']
      exact moduli_ge h.base h.primes hJ
  apply le_of_mul_le_mul_right _ h.Bpos
  refine le_trans ?_ he
  exact (mul_le_mul_of_nonneg_left h.cheap (by have:= h.width_scale; positivity)).trans
    (by rw [← pow_succ]; exact pow_le_pow_right₀ h.wpos (by decide))
set_option maxHeartbeats 1600000 in
lemma section_count (hJ:J.Nonempty) :
    ((redSlice E (down X J) (down Y J) N (width F r B J) Q d).card:ℝ) ≤
      width F r B J * w:= by
  have hm:Fintype.card J ≤ Fintype.card ι:= by rw [Fintype.card_coe]; exact card_le_univ _
  have hr:= width_pos F h.pos h.Bpos J
  have hu:= h.ready (Fintype.card J) (by have:= h.dim; omega) _ hr (h.width_top hJ)
  have hd:2*(5:ℝ)^Fintype.card J ≤ d:= le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm) (by norm_num)) h.start
  have he:Function.Injective (fun i=> ringChar (partF F J i)) :=
    fun _ _ hv=> Subtype.ext (h.distinct hv)
  have hg:= redSlice_count (F:=partF F J) h.n hr (zero_lt_one.trans_le h.base) h.price
    (lt_of_lt_of_le (by have:= h.test; have:= h.dpos; positivity) h.threshold)
    h.fee hu (fun i=> h.primes i) he hd h.slack
    (h.src.down h.n h.big h.Bpos (by linarith [h.price]) h.large J)
    (h.tgt.down h.n h.big h.Bpos (by linarith [h.price]) h.large J)
  rwa [root100 h.width_scale] at hg
lemma comp_bound (J:Finset ι) (g:Moves (partF F J)) :
    ((compatible E (down X J) (down Y J) g ∅).card:ℝ) ≤ N^2 / width F r B J :=
  compatible_bound h.src.card h.n (width_pos F h.pos h.Bpos J)
    (h.tgt.down h.n h.big h.Bpos (by linarith [h.price]) h.large J).full _ _
lemma section_sum (hJ:J.Nonempty) :
    ∑ g ∈ redSlice E (down X J) (down Y J) N (width F r B J) Q d,
      ((compatible E (down X J) (down Y J) g ∅).card:ℝ) ≤ N^2*w:= by
  have hr:= width_pos F h.pos h.Bpos J
  refine (sum_le_card_nsmul _ _ _ (fun g _=> h.comp_bound J g)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h.section_count hJ) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)
end Family
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E D: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: α → Space F} {g: Moves F} {J I: Finset ι} {i: ι} {N r w A d Z: ℝ} {b: ℕ}
variable {B Q: ℝ}
namespace Family
variable (h: Family E X Y N r Z B Q d w A b)
include h
set_option maxHeartbeats 1600000 in
theorem cover:Covered E X Y N r Z w:= by
  let I:= (univ:Finset (Finset ι)).filter Finset.Nonempty
  let R:= fun J=> redSlice E (down X J) (down Y J) N (width F r B J) Q d
  let D:= I.sigma R
  let idx:= fun p:(J:Finset ι) × Moves (partF F J) =>
    compatible E (down X p.1) (down Y p.1) p.2 ∅
  refine ⟨D.image idx,Lists.indexed _ _ (fun _ _=> filter_subset _ _) ?_ ?_,?_⟩
  · rintro ⟨J,g⟩ hg
    have hJ:J.Nonempty:= (mem_filter.mp (mem_sigma.mp hg).1).2
    exact (h.comp_bound J g).trans (div_le_div_of_nonneg_left
      (sq_nonneg _) (by have:= h.width_scale; positivity) (h.width_bot hJ))
  · have hi:(I.card:ℝ) ≤ w:= by
      refine le_trans (Nat.cast_le.mpr (card_le_univ _)) ?_
      simpa only [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] using h.list
    unfold D
    rw [sum_sigma]
    have hh (J) (hJ:J ∈ I):= h.section_sum (J:=J) (mem_filter.mp hJ).2
    refine (sum_le_card_nsmul _ _ _ hh).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hi (by have:= h.width_scale; positivity)).trans
      (by apply le_of_eq; ring)
  · intro g hg
    obtain ⟨J,hJ,hg'⟩:= choose_projection h.src.card h.n h.pos h.test
      h.dpos h.loss h.threshold h.big hg
    refine ⟨_,mem_image.mpr ⟨⟨J,pick g J⟩,mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hJ⟩,hg'⟩,rfl⟩,?_⟩
    change fit _ _ _ _ _ ⊆ compatible _ _ _ _ _
    rw [fit_down]
    exact fun p hp=> mem_filter.mpr ⟨(mem_filter.mp hp).1,fun i _ =>
      (mem_filter.mp hp).2 _ (mem_univ i)⟩
end Family
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α: Type*} [DecidableEq α] {E D: Finset α} {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: α → Space F} {g: Moves F} {i: ι} {N r w A Z: ℝ}
def RestrictedCover (E:Finset α) (X Y:α → Space F) (N r Z w:ℝ)
    (Good:Moves F → Prop) :=
  ∃ L, Lists E N w L ∧ ∀ g:Moves F, Good g →
    N^2/(r*Z) ≤ (fit E X Y g univ).card → ∃ D ∈ L, fit E X Y g univ ⊆ D
lemma Covered.restrict (h:Covered E X Y N r Z w) (Good:Moves F → Prop) :
    RestrictedCover E X Y N r Z w Good:= by
  obtain ⟨D,hD,he⟩:= h
  exact ⟨D,hD,fun _ _=> he _⟩
set_option maxHeartbeats 1600000 in
lemma twin_cover {K:Type*} [Field K] [Fintype K] [DecidableEq K]
    {X Y:α → Space (Twin K)} (hn:0 < N) (hr:0 < r) (hw:1 ≤ w)
    (ha:10 ≤ A) (hz:0 < Z) (hz' : Z ≤ A) (hu:Ready 2 A (w^100) r)
    (hp:w^100 ≤ (ringChar K:ℝ)) (hm:w^80 ≤ r) (ht:r ≤ ringChar K*A)
    (hx:Bounds E X N r (w^100) A) (hy:Bounds E Y N r (w^100) A)
    (hf : ∀ i:Bool, Limited E X (univ.erase i) r (N*A)) :
    RestrictedCover E X Y N r Z w Reciprocal:= by
  let R:= (univ:Finset (Moves (Twin K))).filter fun g =>
    N^2/(r*Z) ≤ (fit E X Y g univ).card ∧ Reciprocal g
  let idx:= fun g=> compatible E X Y g ∅
  have hw' : 0 < w:= by linarith
  have hR:(R.card:ℝ) ≤ r*w:= by
    rw [← root100 hw']
    refine reciprocal_count hu ha hp ht (hx.caps hn hr (by positivity) (by linarith))
      (hy.caps hn hr (by positivity) (by linarith)) (fun i=> density_slice hn hr (hf i)) ?_
    intro g hg
    obtain ⟨h₁,h₂⟩:= (mem_filter.mp hg).2
    rw [fit_all] at h₁
    refine ⟨?_,h₂⟩
    rw [corr_value]
    calc
      _ ≤ r/Z:= div_le_div_of_nonneg_left hr.le hz hz'
      _ = (r/N)^2 * (N^2/(r*Z)):= by field_simp
      _ ≤ _:= by gcongr
  have hh (g):((idx g).card:ℝ) ≤ N^2/r:= compatible_bound hx.card hn hr hy.full _ _
  refine ⟨R.image idx,Lists.indexed _ _ (fun _ _=> filter_subset _ _)
    (fun g _=> (hh g).trans (div_le_div_of_nonneg_left
      (sq_nonneg _) (by positivity) hm)) ?_,?_⟩
  · refine (sum_le_card_nsmul R _ _ (fun g _=> hh g)).trans ?_
    rw [nsmul_eq_mul]
    calc
      _ ≤ (r*w)*(N^2/r):= by gcongr
      _ = N^2*w:= by field_simp
      _ ≤ N^2*w^2:= by gcongr; nlinarith
  · intro g he hg
    exact ⟨idx g,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hg,he⟩),
      le_of_eq (fit_all _ _ _ _)⟩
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
variable {E D A B: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool}
-- ListCharge
def hit (o:Bool) (A B:Finset ℂ) (g:Motion) :=
  A.filter fun x=> send o g x ∈ B
def num (o:Bool) (A B:Finset ℂ) (g:Motion):ℝ:= (hit o A B g).card
lemma num_self (o:Bool) (A:Finset ℂ) (g:Motion) :
    num o A A g = Spatial.mass o A g:= rfl
lemma num_nn (o:Bool) (A B:Finset ℂ) (g:Motion):0 ≤ num o A B g:= Nat.cast_nonneg _
lemma num_mono (ha:A ⊆ D) (hb:B ⊆ E) (o:Bool) (g:Motion) :
    num o A B g ≤ num o D E g :=
  Nat.cast_le.mpr (card_le_card fun _ h=> mem_filter.mpr
    ⟨ha (mem_filter.mp h).1,hb (mem_filter.mp h).2⟩)
lemma num_pop (o:Bool) (A B:Finset ℂ) (g:Motion) :
    num o A B g = pop (A.image (twist o) ×ˢ B) g:= by
  apply congrArg Nat.cast
  refine card_bij (fun x _=> (twist o x,send o g x)) ?_ ?_ ?_
  · intro x hx
    exact mem_matchesOf.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩,rfl⟩
  · exact fun _ _ _ _ he=> (twist_iso o).injective (Prod.mk.inj he).1
  · rintro ⟨a,b⟩ hab
    obtain ⟨h,h'⟩:= mem_matchesOf.mp hab
    obtain ⟨ha,hb⟩:= mem_product.mp h
    obtain ⟨x,hx,ha⟩:= mem_image.mp ha
    change twist o x = a at ha
    change g.act a = b at h'
    subst a b
    exact ⟨x,mem_filter.mpr ⟨hx,hb⟩,rfl⟩
def back (o:Bool) (g:Motion):Motion :=
  ⟨twist o g.u⁻¹,twist o (-g.u⁻¹*g.v)⟩
lemma back_unit (o:Bool) (hg : ‖g.u‖ = 1) : ‖(back o g).u‖ = 1:= by
  simp [back,hg]
lemma back_send (o:Bool) (g:Motion) (x:ℂ) :
    send o (back o g) x = Spatial.inverse o g x:= by
  cases o <;> simp [back,Spatial.inverse,send,twist,act] <;> ring
lemma back_left (o:Bool) (hg : ‖g.u‖ = 1) (x:ℂ):send o (back o g) (send o g x) = x:= by
  rw [back_send,Spatial.undo o hg]
lemma back_right (o:Bool) (hg : ‖g.u‖ = 1) (x:ℂ):send o g (send o (back o g) x) = x:= by
  have he:g.u ≠ 0:= norm_ne_zero_iff.mp (by rw [hg]; norm_num)
  rw [back_send]
  simp [Spatial.inverse,send,act,he]
lemma back_inj (o:Bool) (hu : ∀ g ∈ G, ‖g.u‖ = 1):Set.InjOn (back o) ↑G:= by
  intro g hg h hh he
  have he' (x):send o h x = send o g x:= by
    have h₁:= back_left o (hu g hg) x
    rw [he] at h₁
    exact (congrArg (send o h) h₁.symm).trans (back_right _ (hu h hh) _)
  have hv:= he' 0
  have hw:= he' 1
  have hs:twist o 0 = 0 ∧ twist o 1 = 1:= by cases o <;> simp [twist]
  simp [send,act,hs] at hv hw
  have he₁:g.u = h.u:= by linear_combination hv - hw
  cases g; cases h; congr; exact hv.symm
lemma back_num (o:Bool) (A B:Finset ℂ) (hg : ‖g.u‖ = 1) :
    num o A B (back o g) = num o B A g:= by
  apply congrArg Nat.cast
  apply card_bij' (fun x _=> send o (back o g) x) (fun x _=> send o g x)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [back_right _ hg]; exact (mem_filter.mp hx).1⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [back_left _ hg]; exact (mem_filter.mp hx).1⟩
  · exact fun _ _=> back_right _ hg _
  · exact fun _ _=> back_left _ hg _
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H: ℝ}
structure Board (P U:Finset ℂ) (C Z w H:ℝ) (o:Bool) (G:Finset Motion):Prop where
  sparse:SparseCount C
  one:1 ≤ C
  base:1024 ≤ Z
  far:Z^1024 ≤ w
  room:w^80 ≤ (P.card:ℝ)
  start:w^40 ≤ H
  sub:U ⊆ P
  unit : ∀ g ∈ G, ‖g.u‖ = 1
  lo : ∀ g ∈ G, H ≤ num o U U g
  hi : ∀ g ∈ G, num o U U g ≤ P.card / w^40
namespace Board
variable (v: Board P U C Z w H o G)
include v
lemma cp:0 < C:= zero_lt_one.trans_le v.one
lemma zp:0 < Z:= by linarith [v.base]
lemma z1:1 ≤ Z:= by linarith [v.base]
lemma zw:Z ≤ w:= (le_self_pow₀ v.z1 (by decide)).trans v.far
lemma wp:0 < w:= v.zp.trans_le v.zw
lemma w1:1 ≤ w:= v.z1.trans v.zw
lemma n1:1 ≤ (P.card:ℝ):= (one_le_pow₀ v.w1).trans v.room
lemma np:0 < (P.card:ℝ):= zero_lt_one.trans_le v.n1
lemma lpos:0 < L P.card:= lt_of_lt_of_le (by norm_num) (log_scale v.n1)
lemma hp:0 < H:= (pow_pos v.wp _).trans_le v.start
lemma scale_pos:0 < Local.scale P C:= by
  have:= v.cp; have:= v.lpos; have:= v.np
  unfold Local.scale; positivity
lemma zpow {k:ℕ} (h:k ≤ 1024):Z^k ≤ w:= (pow_le_pow_right₀ v.z1 h).trans v.far
lemma reverse:Board P U C Z w H o (G.image (back o)):= by
  refine ⟨v.sparse,v.one,v.base,v.far,v.room,v.start,v.sub,?_,?_,?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩:= mem_image.mp hg
    exact back_unit _ (v.unit _ hu)
  · intro g hg
    obtain ⟨u,hu,rfl⟩:= mem_image.mp hg
    rw [back_num _ _ _ (v.unit _ hu)]
    exact v.lo _ hu
  · intro g hg
    obtain ⟨u,hu,rfl⟩:= mem_image.mp hg
    rw [back_num _ _ _ (v.unit _ hu)]
    exact v.hi _ hu
lemma subset {F:Finset Motion} (h:F ⊆ G):Board P U C Z w H o F :=
  ⟨v.sparse,v.one,v.base,v.far,v.room,v.start,v.sub,fun _ hg=> v.unit _ (h hg),
    fun _ hg=> v.lo _ (h hg),fun _ hg=> v.hi _ (h hg)⟩
lemma pool_log:L (pool o P).card ≤ 2*L P.card:= by
  have hh:(P.card:ℝ) ≤ (pool o P).card:= Nat.cast_le.mpr (card_le_card subset_union_left)
  have hl:= v.n1
  have he:((pool o P).card:ℝ) ≤ 2*P.card:= by exact_mod_cast pool_size o P
  unfold L
  rw [two_mul (log _),← log_mul (by positivity) (by positivity)]
  exact log_le_log (by linarith) (by nlinarith)
lemma band_log:1 + log (P.card/w^40) - log (w^40) ≤ 4*L P.card:= by
  have hn:= v.np
  have hw:= v.wp
  have hw':= one_le_pow₀ v.w1 (n:=40)
  have hh:P.card/w^40 ≤ 2*(P.card:ℝ) :=
    (div_le_self hn.le hw').trans (by linarith)
  have ht:= log_le_log (by positivity) hh
  change log _ ≤ L P.card at ht
  linarith [log_nonneg hw',log_scale v.n1]
lemma band_ok:2 ≤ w^40 ∧ w^40 ≤ P.card / w^40:= by
  have hw:= v.wp
  exact ⟨(show 2 ≤ w by linarith [v.base,v.zw]).trans (le_self_pow₀ v.w1 (by decide)),
    (le_div_iff₀ (by positivity)).mpr (by rw [← pow_add]; exact v.room)⟩
end Board
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E: Finset ℂ} {g: Motion} {G: Finset Motion} {o: Bool} {C Z w H M: ℝ}
namespace Board
variable (v: Board P U C Z w H o G)
include v
set_option maxHeartbeats 1600000 in
lemma incidence {J:Finset Segment} (hJ:J ⊆ pool o P ×ˢ pool o P)
    (hm:0 < M) (hm' : M ≤ w^40) (hj:(J.card:ℝ) ≤ (P.card/M)^2)
    (hg : ∀ g ∈ G, w^40 ≤ pop J g ∧ pop J g ≤ P.card/w^40) :
    ∑ g ∈ G, pop J g ^ 2 ≤ (128 * C * L P.card * (P.card/M)) * J.card:= by
  obtain ⟨hw,hk⟩:= v.band_ok
  have hb:= (v.sparse.band v.cp.le hJ v.unit hw hk hg).1
  have hc:= v.cp
  have hn:= v.np
  have hp:= v.wp
  have hl:= v.lpos
  have h₁:P.card/w^40 ≤ P.card/M:= div_le_div_of_nonneg_left hn.le hm hm'
  have h₂:(pool o P).card/w^40 ≤ 2*(P.card/M):= by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by exact_mod_cast pool_size o P) hm hm'
  have h₃ : √(J.card:ℝ) ≤ P.card/M:= sqrt_le_iff.mpr ⟨by positivity,hj⟩
  have h₄:P.card/w^40 + (pool o P).card/w^40 + √(J.card:ℝ) ≤ 4*(P.card/M):= by
    linarith
  apply hb.trans
  calc
    _ ≤ 8*(C*(P.card/w^40 + (pool o P).card/w^40 + √(J.card:ℝ))*J.card) *
        (4*L P.card):= mul_le_mul_of_nonneg_left v.band_log (by positivity)
    _ ≤ 8*(C*(4*(P.card/M))*J.card)*(4*L P.card):= by gcongr
    _ = _:= by ring
lemma energy : ∑ g ∈ G, num o U U g ^ 2 ≤ 128*Local.scale P C:= by
  let J:= U.image (twist o) ×ˢ U
  have hJ:J ⊆ pool o P ×ˢ pool o P :=
    product_subset_product (Spatial.pool_sub _ v.sub) (v.sub.trans subset_union_left)
  have hh:(J.card:ℝ) ≤ (P.card:ℝ)^2:= by
    unfold J
    rw [card_product,card_image_of_injective _ (twist_iso o).injective,Nat.cast_mul,sq]
    have he:(U.card:ℝ) ≤ P.card:= Nat.cast_le.mpr (card_le_card v.sub)
    gcongr
  have hb:= v.incidence hJ (by norm_num:(0:ℝ) < 1) (one_le_pow₀ v.w1)
    (by rwa [div_one]) (fun g hg=> by
      unfold J
      rw [← num_pop]
      exact ⟨v.start.trans (v.lo _ hg),v.hi _ hg⟩)
  simp_rw [num_pop]
  apply hb.trans
  have hc:= v.cp; have hl:= v.lpos
  rw [div_one]
  exact le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
    (le_of_eq (by unfold Local.scale; ring))
lemma local_energy (hE:E ⊆ U) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ 128*Local.scale P C :=
  le_trans (sum_le_sum (fun g _=> pow_le_pow_left₀ (num_nn ..) (num_mono hE hE o g) _)) v.energy
lemma singletons:(∑ g ∈ G, num o U U g) * H ≤ 128*Local.scale P C:= by
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) v.energy
  exact fun g hg=> by rw [sq]; exact mul_le_mul_of_nonneg_left (v.lo g hg) (num_nn ..)
end Board
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H: ℝ} {L₀: Finset (Finset Segment)}
def Captures (o:Bool) (E:Finset ℂ) (J:Finset Segment) (g:Motion) :=
  ∀ x ∈ hit o E E g, (x,send o g x) ∈ J
lemma num_eq_lines {J:Finset Segment} (hJ:J ⊆ E ×ˢ E)
    (hg:Captures o E J g) :
    pop (J.image (Spatial.flipX o)) g = num o E E g :=
  Spatial.cluster_pop hJ hg
theorem Board.one_list (v:Board P U C Z w H o G) (he:E ⊆ U)
    {J:Finset Segment} (hJ:J ⊆ E ×ˢ E) (hj:(J.card:ℝ) ≤ (P.card:ℝ)^2/w^80)
    (hg : ∀ g ∈ G, Captures o E J g ∧ w^40 ≤ num o E E g) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ (128*C*L P.card*(P.card/w^40))*J.card:= by
  let D:= J.image (Spatial.flipX o)
  have hd:D ⊆ pool o P ×ˢ pool o P:= Spatial.cluster_sub o
    (hJ.trans (product_subset_product (he.trans v.sub) (he.trans v.sub)))
  have hc:D.card = J.card:= card_image_of_injective _ (Spatial.flip_inj _)
  have hh (g) (h:g ∈ G):pop D g = num o E E g:= num_eq_lines hJ (hg g h).1
  rw [← hc,← sum_congr rfl (f:=fun g=> pop D g ^ 2) (fun g h=> congrArg (· ^ 2) (hh g h))]
  refine v.incidence hd (pow_pos v.wp _) le_rfl ?_ ?_
  · rw [hc,div_pow,← pow_mul]
    exact hj
  · intro g h
    rw [hh _ h]
    exact ⟨(hg _ h).2,(num_mono he he _ _).trans (v.hi _ h)⟩
lemma sum_cover {α β:Type*} {A:Finset α} {I:Finset β} (q:α → β → Prop)
    {p:α → ℝ} (hp : ∀ a, 0 ≤ p a) (h : ∀ a ∈ A, ∃ i ∈ I, q a i) :
    ∑ a ∈ A, p a ≤ ∑ i ∈ I, ∑ a ∈ A.filter (fun a=> q a i), p a:= by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a ha=> ?_
  obtain ⟨i,hi,he⟩:= h _ ha
  refine le_trans (le_of_eq (if_pos he).symm) (single_le_sum (f:=fun x=> if q a x then p a else 0) ?_ hi)
  exact fun _ _=> by split <;> simp [hp]
theorem Board.lists (v:Board P U C Z w H o G) (he:E ⊆ U)
    (hL:Lists E P.card w L₀) (hg : ∀ g ∈ G, ∃ J ∈ L₀, Captures o E J g)
    (hm : ∀ g ∈ G, w^40 ≤ num o E E g) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ 128*Local.scale P C/w^38:= by
  refine le_trans (sum_cover (fun g J=> Captures o E J g) (fun _=> sq_nonneg _) hg) ?_
  have hh (J) (hj:J ∈ L₀):= (v.subset (filter_subset (Captures o E J) _)).one_list he
    (hL.sub _ hj) (hL.small _ hj) (fun g h=> ⟨(mem_filter.mp h).2,hm _ (mem_filter.mp h).1⟩)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  have hl:= v.lpos; have hc:= v.cp; have hw:= v.wp
  refine (mul_le_mul_of_nonneg_left hL.total (by positivity)).trans ?_
  unfold Local.scale
  exact le_of_eq (by field_simp)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H: ℝ} {L₀: Finset (Finset Segment)}
namespace Board
variable (v: Board P U C Z w H o G)
include v
lemma light {p:Motion → ℝ} {b:ℝ} (hb:0 ≤ b)
    (hp : ∀ g ∈ G, p g ≤ b * num o U U g) :
    ∑ g ∈ G, p g ≤ b * (128*Local.scale P C/H):= by
  refine (sum_le_sum hp).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ v.hp).mpr v.singletons) hb
set_option maxHeartbeats 1600000 in
lemma all_lists (he:E ⊆ U) (hH:w^50 ≤ H)
    (hL:Lists E P.card w L₀) (hg : ∀ g ∈ G, ∃ J ∈ L₀, Captures o E J g) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ 256*Local.scale P C/w^10:= by
  let q:= fun g=> w^40 ≤ num o E E g
  have hh:= (v.subset (filter_subset q G)).lists he hL
    (fun _ h=> hg _ (mem_filter.mp h).1) (fun _ h=> (mem_filter.mp h).2)
  have hw:= v.wp
  have hb : ∑ g ∈ G.filter (fun g=> ¬q g), num o E E g ^ 2 ≤
      w^40 * (128*Local.scale P C/H):= by
    apply (v.subset (filter_subset _ _)).light (by positivity)
    intro g h
    rw [sq]
    exact mul_le_mul (le_of_not_ge (mem_filter.mp h).2) (num_mono he he o g)
      (num_nn ..) (by positivity)
  rw [← sum_filter_add_sum_filter_not G q]
  refine (add_le_add hh hb).trans ?_
  have hs:= v.scale_pos
  calc
    _ ≤ 128*Local.scale P C/w^10 + w^40*(128*Local.scale P C/w^50):= by
      gcongr
      · exact v.w1
      · decide
    _ = _:= by field_simp; ring
omit v in
lemma weight_cs {a b:Motion → ℝ} {u t:ℝ} (ha : ∑ g ∈ G, a g^2 ≤ u)
    (hb : ∑ g ∈ G, b g^2 ≤ t)  :
    (∑ g ∈ G, a g*b g)^2 ≤ u*t :=
  (sum_mul_sq_le_sq_mul_sq G a b).trans (mul_le_mul ha hb (sum_nonneg fun _ _=> sq_nonneg _)
    ((sum_nonneg fun _ _=> sq_nonneg _).trans ha))
end Board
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
variable {P U E A B: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H: ℝ}
-- ForcedEnergy
def rep (o:Bool) (A B:Finset ℂ) (g:Motion):ℝ :=
  if 2 ≤ num o A B g then num o A B g else 0
lemma rep_nn (o:Bool) (A B:Finset ℂ) (g:Motion):0 ≤ rep o A B g:= by
  unfold rep; split
  · exact num_nn ..
  · exact le_rfl
lemma rep_le (o:Bool) (A B:Finset ℂ) (g:Motion):rep o A B g ≤ num o A B g:= by
  unfold rep; split
  · exact le_rfl
  · exact num_nn ..
lemma num_le_rep (o:Bool) (A B:Finset ℂ) (g:Motion) :
    num o A B g ≤ rep o A B g + 2:= by
  unfold rep; split <;> linarith
def due (o:Bool) (A B:Finset ℂ) (g:Motion) :=
  charge (A.image (twist o)) B g
lemma due_nn (o:Bool) (A B:Finset ℂ) (g:Motion):0 ≤ due o A B g:= charge_nonneg ..
lemma due_eq (o:Bool) (A B:Finset ℂ) (g:Motion) :
    rep o A B g ^ 2 = due o A B g * √((A.card:ℝ)*B.card):= by
  rw [due,charge,← num_pop,card_image_of_injective _ (twist_iso _).injective,rep]
  split_ifs with h
  · have ha:A.Nonempty:= by
      by_contra! ha
      norm_num [ha,num,hit] at h
    have hb:B.Nonempty:= by
      by_contra! hb
      norm_num [hb,num,hit] at h
    have ha':= card_pos.mpr ha
    have hb':= card_pos.mpr hb
    exact (div_mul_cancel₀ _ (by positivity)).symm
  · simp
theorem Board.due_total (v:Board P U C Z w H o G) (ha:A ⊆ U) (hb:B ⊆ U) :
    ∑ g ∈ G, due o A B g ≤ 64*C*L P.card*(A.card*B.card):= by
  have hh:= v.sparse.charge_le v.cp.le (Spatial.pool_sub o (ha.trans v.sub))
    ((hb.trans v.sub).trans subset_union_left) v.unit
  rw [card_image_of_injective _ (twist_iso o).injective] at hh
  have hc:= v.cp
  refine hh.trans ?_
  calc
    _ ≤ 32*C*(2*L P.card)*((A.card:ℝ)*B.card):= by gcongr; exact v.pool_log
    _ = _:= by ring
theorem Board.rep_total (v:Board P U C Z w H o G) (ha:A ⊆ U) (hb:B ⊆ U) :
    ∑ g ∈ G, rep o A B g ^ 2 ≤
      64*C*L P.card*(A.card*B.card)*√((A.card:ℝ)*B.card):= by
  simp_rw [due_eq,← sum_mul]
  exact mul_le_mul_of_nonneg_right (v.due_total ha hb) (sqrt_nonneg _)
theorem Board.rep_energy (v:Board P U C Z w H o G) (he:E ⊆ U) :
    ∑ g ∈ G, rep o E E g ^ 2 ≤ 128*Local.scale P C :=
  (sum_le_sum fun _ _=> pow_le_pow_left₀ (rep_nn ..) (rep_le ..) _).trans (v.local_energy he)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {E D A B: Finset ℂ} {g h: Motion} {o: Bool}
variable {α β: Type*} [DecidableEq α] [DecidableEq β] {X: ℂ → α} {Y: ℂ → β} {x y: ℂ} {a: α} {b: β}
def bin (A:Finset ℂ) (X:ℂ → α) (a:α):= A.filter fun x=> X x = a
def Forced (o:Bool) (A B:Finset ℂ) (g:Motion) (Y:ℂ → β) :=
  ∃ b, ∀ x ∈ hit o A B g, Y (send o g x) = b
def FixedInput (o:Bool) (E:Finset ℂ) (g:Motion) (X:ℂ → α) :=
  ∃ a, ∀ x ∈ hit o E E g, X x = a
lemma bin_sub (A:Finset ℂ) (X:ℂ → α) (a:α):bin A X a ⊆ A:= filter_subset _ _
lemma mem_bin:x ∈ bin A X a ↔ x ∈ A ∧ X x = a:= mem_filter
lemma bin_sum (A:Finset ℂ) (X:ℂ → α) :
    ∑ a ∈ A.image X, ((bin A X a).card:ℝ) = A.card:= by
  exact freq_sum (fun x h=> mem_image_of_mem X h)
lemma rep_restrict (hA:D ⊆ A) (hB:E ⊆ B)
    (hh : ∀ x ∈ hit o A B g, x ∈ D ∧ send o g x ∈ E) :
    rep o A B g = rep o D E g:= by
  have he:hit o A B g = hit o D E g:= by
    apply Subset.antisymm
    · exact fun _ h=> mem_filter.mpr (hh _ h)
    · exact fun _ h=> mem_filter.mpr ⟨hA (mem_filter.mp h).1,hB (mem_filter.mp h).2⟩
  simp only [rep,num,he]
  rfl
lemma Forced.rep_sum (h:Forced o A B g Y) :
    rep o A B g ^ 2 ≤ ∑ b ∈ B.image Y, rep o A (bin B Y b) g ^ 2:= by
  by_cases he:(hit o A B g).Nonempty
  · obtain ⟨b,hb⟩:= h
    obtain ⟨x,hx⟩:= he
    have hm:b ∈ B.image Y:= mem_image.mpr ⟨_,(mem_filter.mp hx).2,hb _ hx⟩
    rw [rep_restrict (D:=A) Subset.rfl (bin_sub B Y b) (fun y hy =>
      ⟨(mem_filter.mp hy).1,mem_bin.mpr ⟨(mem_filter.mp hy).2,hb y hy⟩⟩)]
    exact single_le_sum (f:=fun b=> rep o A (bin B Y b) g ^ 2) (fun _ _=> sq_nonneg _) hm
  · have hn:rep o A B g = 0:= by simp [rep,num,not_nonempty_iff_eq_empty.mp he]
    rw [hn,zero_pow (by decide)]
    exact sum_nonneg fun _ _=> sq_nonneg _
set_option maxHeartbeats 1600000 in
lemma forced_both (hx:FixedInput o E g X) (hy:Forced o E E g Y) :
    rep o E E g ^ 2 ≤
      ∑ a ∈ E.image X, ∑ b ∈ E.image Y, rep o (bin E X a) (bin E Y b) g ^ 2:= by
  by_cases he:(hit o E E g).Nonempty
  · obtain ⟨a,ha⟩:= hx
    obtain ⟨x,hx⟩:= he
    have hm:a ∈ E.image X:= mem_image.mpr ⟨_,(mem_filter.mp hx).1,ha _ hx⟩
    rw [rep_restrict (bin_sub E X a) (E:=E) Subset.rfl (fun y h =>
      ⟨mem_bin.mpr ⟨(mem_filter.mp h).1,ha y h⟩,(mem_filter.mp h).2⟩)]
    have hf:Forced o (bin E X a) E g Y:= by
      obtain ⟨b,hb⟩:= hy
      exact ⟨b,fun _ h=> hb _ (mem_filter.mpr ⟨(mem_bin.mp (mem_filter.mp h).1).1,
        (mem_filter.mp h).2⟩)⟩
    refine le_trans hf.rep_sum (single_le_sum (f:=fun a=> ∑ b ∈ E.image Y, rep o (bin E X a) (bin E Y b) g ^ 2) (fun _ _=> sum_nonneg
      (fun _ _=> sq_nonneg _)) hm)
  · have hn:rep o E E g = 0:= by simp [rep,num,not_nonempty_iff_eq_empty.mp he]
    rw [hn,zero_pow (by decide)]
    exact sum_nonneg fun _ _=> sum_nonneg fun _ _=> sq_nonneg _
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H M: ℝ}
variable {α β: Type*} [DecidableEq α] [DecidableEq β] {X: ℂ → α} {Y: ℂ → β} {a: α} {b: β}
namespace Board
variable (v: Board P U C Z w H o G)
include v
lemma size (h:E ⊆ U):(E.card:ℝ) ≤ P.card :=
  Nat.cast_le.mpr (card_le_card (h.trans v.sub))
lemma one_target (ha:A ⊆ U) (he:E ⊆ U) (hg : ∀ g ∈ G, Forced o A E g Y)
    (_hm:0 ≤ M)
    (hs : ∑ b ∈ E.image Y, (bin E Y b).card * √((A.card:ℝ)*(bin E Y b).card) ≤ P.card*M) :
    ∑ g ∈ G, rep o A E g ^ 2 ≤ 64*C*L P.card*A.card*P.card*M:= by
  have hc:= v.cp; have hl:= v.lpos
  refine le_trans (sum_le_sum (fun g h=> (hg _ h).rep_sum)) ?_
  rw [sum_comm]
  refine (sum_le_sum (fun b _=> v.rep_total ha ((bin_sub E Y b).trans he))).trans ?_
  have hh:= mul_le_mul_of_nonneg_left hs
    (by positivity:0 ≤ 64*C*L P.card*(A.card:ℝ))
  rw [mul_sum] at hh
  rw [mul_assoc _ (P.card:ℝ) M]
  refine le_trans ?_ hh
  exact sum_le_sum fun _ _=> le_of_eq (by ring)
lemma forced_simple (ha:A ⊆ U) (he:E ⊆ U) (hg : ∀ g ∈ G, Forced o A E g Y)
    (_hm:0 ≤ M) (hs : ∀ b, ((bin E Y b).card:ℝ) ≤ M) :
    ∑ g ∈ G, rep o A E g ^ 2 ≤ 64*C*L P.card*A.card*P.card*√(A.card*M):= by
  refine v.one_target ha he hg (sqrt_nonneg _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (v.size he) (sqrt_nonneg _))
  rw [← bin_sum E Y,sum_mul]
  exact sum_le_sum fun b _=> mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hs _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
set_option maxHeartbeats 1600000 in
lemma two_forced (he:E ⊆ U) (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y)
    (hm:0 ≤ M)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ M) (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ M) :
    ∑ g ∈ G, rep o E E g ^ 2 ≤ 64*C*L P.card*(P.card:ℝ)^2*M:= by
  have hc:= v.cp; have hl:= v.lpos
  refine le_trans (sum_le_sum (fun g h=> forced_both (hg _ h).1 (hg _ h).2)) ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ E.image X, ∑ b ∈ E.image Y,
        64*C*L P.card*((bin E X a).card*(bin E Y b).card)*M:= by
      refine sum_le_sum fun a _=> ?_
      rw [sum_comm]
      refine sum_le_sum fun b _=> ?_
      refine (v.rep_total ((bin_sub _ _ _).trans he) ((bin_sub _ _ _).trans he)).trans
        (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hm,?_⟩) (by positivity))
      rw [sq]
      exact mul_le_mul (hx _) (hy _) (Nat.cast_nonneg _) hm
    _ = 64*C*L P.card*(E.card:ℝ)^2*M:= by
      simp_rw [← sum_mul,← mul_sum,bin_sum]
      rw [← sum_mul,bin_sum]; ring
    _ ≤ _:= by gcongr; exact he.trans v.sub
end Board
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
variable {P U E A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H M: ℝ}
variable {α β: Type*} [DecidableEq α] [DecidableEq β] {Y: ℂ → β} {x: ℂ} {a: α} {b: β}
-- ThinMatches
def pay (P:Finset ℂ) (C:ℝ) (m:ℝ):= C*L P.card*(P.card:ℝ)^2*m
def work (o:Bool) (G:Finset Motion) (A E:Finset ℂ) :=
  ∑ g ∈ G, rep o A E g * rep o E E g
def pile (E:Finset ℂ) (Y:ℂ → β) (m Z:ℝ) :=
  E.filter fun x=> m/Z^10 ≤ (bin E Y (Y x)).card
lemma pay_id (P:Finset ℂ) (C:ℝ):pay P C P.card = Local.scale P C:= by
  unfold pay Local.scale; ring
lemma pile_sum (E:Finset ℂ) (Y:ℂ → β) (m Z:ℝ) :
    ∑ b ∈ (E.image Y).filter (fun b=> m/Z^10 ≤ (bin E Y b).card),
      ((bin E Y b).card:ℝ) = (pile E Y m Z).card:= by
  unfold bin pile
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  congr 2
  exact filter_congr fun x hx=> by simp [bin,mem_image_of_mem Y hx]
namespace Board
variable (v: Board P U C Z w H o G)
include v
lemma pay_nn (h:0 ≤ M):0 ≤ pay P C M:= by
  have:= v.cp; have:= v.lpos
  unfold pay; positivity
lemma pay_mono {m:ℝ} (h:M ≤ m):pay P C M ≤ pay P C m:= by
  have:= v.cp; have:= v.lpos
  unfold pay; gcongr
lemma work_bound {a b:ℝ}
    (ha : ∑ g ∈ G, rep o A E g^2 ≤ a) (hb : ∑ g ∈ G, rep o E E g^2 ≤ b)
    (hm:a*b ≤ (256*pay P C A.card/Z^2)^2) :
    work o G A E ≤ 256*pay P C A.card/Z^2:= by
  have:= v.pay_nn (Nat.cast_nonneg A.card)
  exact le_of_sq_le_sq ((weight_cs ha hb).trans hm) (by positivity)
set_option maxHeartbeats 1600000 in
lemma pile_bound (he:E ⊆ U)
    (hb : ∀ b, ((bin E Y b).card:ℝ) ≤ A.card)
    (hp:((pile E Y A.card Z).card:ℝ) ≤ P.card/Z^4) :
    ∑ b ∈ E.image Y, (bin E Y b).card * √((A.card:ℝ)*(bin E Y b).card) ≤
      P.card * (2*(A.card:ℝ)/Z^4):= by
  have hz:= v.zp
  let p:= fun b=> (A.card:ℝ)/Z^10 ≤ (bin E Y b).card
  let u:= fun b=> ((bin E Y b).card:ℝ)
  have hh : ∑ b ∈ (E.image Y).filter p, u b ≤ P.card/Z^4:= (pile_sum ..).le.trans hp
  have hl : ∑ b ∈ (E.image Y).filter (fun b=> ¬p b), u b ≤ P.card :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=> Nat.cast_nonneg _)).trans
      ((bin_sum ..).le.trans (v.size he))
  rw [← sum_filter_add_sum_filter_not (E.image Y) p]
  calc
    _ ≤ (∑ b ∈ (E.image Y).filter p, u b)*(A.card:ℝ) +
        (∑ b ∈ (E.image Y).filter (fun b=> ¬p b), u b)*(A.card/Z^5):= by
      rw [sum_mul,sum_mul]
      refine add_le_add (sum_le_sum fun b _=> ?_) (sum_le_sum fun b h=> ?_)
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [sqrt_le_iff,sq]
        exact ⟨Nat.cast_nonneg _,mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)⟩
      · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
        refine (mul_le_mul_of_nonneg_left (le_of_not_ge (mem_filter.mp h).2)
          (Nat.cast_nonneg A.card (α:=ℝ))).trans ?_
        exact le_of_eq (by field_simp)
    _ ≤ P.card/Z^4*A.card + P.card*(A.card/Z^4):= by
      refine add_le_add (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
        (mul_le_mul hl (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (pow_le_pow_right₀ v.z1 (by decide))) (by positivity) (Nat.cast_nonneg _))
    _ = _:= by ring
end Board
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H: ℝ}
variable {α β: Type*} [DecidableEq α] [DecidableEq β] {X: ℂ → α} {Y: ℂ → β} {a: α} {b: β}
namespace Board
variable (v: Board P U C Z w H o G)
include v
lemma small_forced (ha:A ⊆ E) (he:E ⊆ U)
    (hb : ∀ b, ((bin E Y b).card:ℝ) ≤ A.card)
    (hp:((pile E Y A.card Z).card:ℝ) ≤ P.card/Z^4)
    (hg : ∀ g ∈ G, Forced o A E g Y) :
    work o G A E ≤ 256*pay P C A.card/Z^2:= by
  have hz:= v.zp; have hc:= v.cp; have hl:= v.lpos; have hn:= v.np
  have hh:= v.pile_bound he hb hp
  refine v.work_bound (v.one_target (ha.trans he) he hg (by positivity) hh) (v.rep_energy he) ?_
  unfold Local.scale pay
  calc
    _ = (128*(C*L P.card*(P.card:ℝ)^2*A.card)/Z^2)^2:= by field_simp; ring
    _ ≤ _:= by gcongr; norm_num
lemma nonunit_full (he:E ⊆ U)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ P.card/w^80)
    (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ P.card/w^80)
    (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y) :
    ∑ g ∈ G, rep o E E g ^ 2 ≤ 64*Local.scale P C/w^80:= by
  have hw:= v.wp
  exact (v.two_forced he hg (by positivity) hx hy).trans (le_of_eq (by unfold Local.scale; ring))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
lemma nonunit_pair (ha:A ⊆ E) (he:E ⊆ U) (hs:(P.card:ℝ) ≤ A.card*w^210)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ P.card/w^80)
    (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ P.card/w^80)
    (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y) :
    work o G A E ≤ 256*pay P C A.card/Z^2:= by
  have hz:= v.zp; have hc:= v.cp; have hl:= v.lpos; have hn:= v.np; have hw:= v.wp
  have hh : ∀ g ∈ G, Forced o A E g Y:= by
    intro g h
    obtain ⟨b,hb⟩:= (hg g h).2
    exact ⟨b,fun _ hx=> hb _ (mem_filter.mpr ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)⟩
  have hq : √(A.card * ((P.card:ℝ)/w^80)) ≤ A.card*w^65:= by
    refine sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw.le _),?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs
      (by positivity:0 ≤ w^80)) (Nat.cast_nonneg _)) ?_
    exact le_of_eq (by field_simp)
  refine v.work_bound (v.forced_simple (ha.trans he) he hh (by positivity) hy)
    (v.nonunit_full he hx hy hg) ?_
  calc
    _ ≤ (64*C*L P.card*A.card*P.card*(A.card*w^65)) *
        (64*Local.scale P C/w^80):= by have:= v.scale_pos; gcongr
    _ = (64*pay P C A.card)^2/w^15:= by unfold Local.scale pay; field_simp
    _ ≤ (256*pay P C A.card)^2/(Z^2)^2:= by
      have:= v.pay_nn (Nat.cast_nonneg A.card)
      have hf:(Z^2)^2 ≤ w^15:= by
        rw [← pow_mul]; exact (v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide))
      exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity) hf
    _ = _:= (div_pow _ _ _).symm
end Board
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H: ℝ}
variable {α β: Type*} [DecidableEq α] [DecidableEq β] {X: ℂ → α} {Y: ℂ → β} {x: ℂ} {a: α} {b: β}
def tax (o:Bool) (A E:Finset ℂ) (X:ℂ → α) (Y:ℂ → β) (g:Motion) :=
  ∑ a ∈ A.image X, ∑ b ∈ E.image Y, due o (bin A X a) (bin E Y b) g
lemma tax_nonneg (o:Bool) (A E:Finset ℂ) (X:ℂ → α) (Y:ℂ → β) (g:Motion) :
    0 ≤ tax o A E X Y g :=
  sum_nonneg fun _ _=> sum_nonneg fun _ _=> due_nn ..
lemma due_sum (o:Bool) (A E:Finset ℂ) (X:ℂ → α) (Y:ℂ → β) (g:Motion)
    (σ:α → β) :
    ∑ a ∈ A.image X, due o (bin A X a) (bin E Y (σ a)) g ≤ tax o A E X Y g:= by
  refine sum_le_sum fun a _=> ?_
  by_cases h:σ a ∈ E.image Y
  · exact single_le_sum (f:=fun b=> due o (bin A X a) (bin E Y b) g)
      (fun _ _=> due_nn ..) h
  · have hh:bin E Y (σ a) = ∅:= by
      refine eq_empty_iff_forall_notMem.mpr fun x hx=> ?_
      exact h (mem_image.mpr ⟨x,(mem_bin.mp hx).1,(mem_bin.mp hx).2⟩)
    have he (D:Finset ℂ):due o D ∅ g = 0:= by simp [due,charge]
    rw [hh,he]
    exact sum_nonneg fun _ _=> due_nn ..
theorem Board.tax_bound (v:Board P U C Z w H o G) (ha:A ⊆ U) (he:E ⊆ U)
    (X:ℂ → α) (Y:ℂ → β) :
    (∑ g ∈ G, tax o A E X Y g) ≤ 64*C*L P.card*(P.card:ℝ)^2:= by
  unfold tax
  rw [sum_comm]
  have hc:= v.cp; have hl:= v.lpos
  calc
    _ ≤ ∑ a ∈ A.image X, ∑ b ∈ E.image Y,
        64*C*L P.card*((bin A X a).card*(bin E Y b).card):= by
      refine sum_le_sum fun a _=> ?_
      rw [sum_comm]
      exact sum_le_sum fun b _=> v.due_total ((bin_sub _ _ _).trans ha) ((bin_sub _ _ _).trans he)
    _ = 64*C*L P.card*((A.card:ℝ)*E.card):= by
      simp_rw [← mul_sum,bin_sum]
      rw [← sum_mul,bin_sum]
    _ ≤ _:= by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (v.size ha) (v.size he)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
def Aligns (o:Bool) (A E:Finset ℂ) (X:ℂ → α) (Y:ℂ → β)
    (g:Motion) (σ:α → β) :=
  ∀ x ∈ hit o A E g, Y (send o g x) = σ (X x)
variable {σ: α → β}
lemma Aligns.sum (h:Aligns o A E X Y g σ) :
    (∑ a ∈ A.image X, num o (bin A X a) (bin E Y (σ a)) g) = num o A E g:= by
  have hh:(hit o A E g).image X ⊆ A.image X:= image_mono _ (filter_subset _ _)
  have he (a):hit o (bin A X a) (bin E Y (σ a)) g =
      (hit o A E g).filter fun x=> X x = a:= by
    ext x
    simp only [hit,mem_filter,mem_bin]
    exact ⟨fun h=> ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,
      fun ⟨he,hx⟩=> ⟨⟨he.1,hx⟩,he.2,(h _ (mem_filter.mpr he)).trans (congrArg _ hx)⟩⟩
  simp only [num,he]
  exact freq_sum (fun _ h=> hh (mem_image_of_mem _ h))
def area (A E:Finset ℂ) (X:ℂ → α) (Y:ℂ → β) (σ:α → β) :=
  ∑ a ∈ A.image X, √((bin A X a).card*(bin E Y (σ a)).card:ℝ)
set_option maxHeartbeats 1600000 in
lemma Aligns.sqrt (h:Aligns o A E X Y g σ) :
    num o A E g ≤ 2*(A.image X).card + √(tax o A E X Y g * area A E X Y σ):= by
  let p:= fun a=> due o (bin A X a) (bin E Y (σ a)) g
  let q:= fun a=> √((bin A X a).card*(bin E Y (σ a)).card:ℝ)
  have hp (a):0 ≤ p a:= due_nn ..
  have hq (a):0 ≤ q a:= sqrt_nonneg _
  have hb (a):num o (bin A X a) (bin E Y (σ a)) g ≤ 2 + √(p a)*√(q a):= by
    rw [← Real.sqrt_mul (hp a)]
    rw [show p a * q a = _ from (due_eq _ _ _ _).symm,sqrt_sq (rep_nn ..),add_comm]
    exact num_le_rep ..
  rw [← h.sum]
  refine (sum_le_sum (fun a _=> hb a)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm _ (2:ℝ)]
  apply add_le_add le_rfl
  apply Real.le_sqrt_of_sq_le
  have hh:= sum_mul_sq_le_sq_mul_sq (A.image X) (fun a=> √(p a)) (fun a=> √(q a))
  simp only [sq_sqrt (hp _),sq_sqrt (hq _)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (due_sum o A E X Y g σ) (sum_nonneg fun _ _=> hq _))
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {E A B: Finset ℂ} {g h: Motion} {o: Bool} {Z N r: ℝ}
variable {α β: Type*} [DecidableEq α] [DecidableEq β] {X: ℂ → α} {Y: ℂ → β} {x: ℂ} {a: α}
variable {σ: α → β}
def relation (E:Finset ℂ) (X:ℂ → α) (Y:ℂ → β) (σ:α → β) :=
  (E ×ˢ E).filter fun p=> σ (X p.1) = Y p.2
lemma area_sq (ha:A ⊆ E) (X:ℂ → α) (Y:ℂ → β) (σ:α → β) :
    area A E X Y σ ^ 2 ≤ (A.image X).card * ((relation E X Y σ).card:ℝ):= by
  apply le_trans sq_sum_le_card_mul_sum_sq
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he (a:α) :
      bin A X a ×ˢ bin E Y (σ a) ⊆ (relation E X Y σ).filter (fun p=> X p.1 = a):= by
    intro p hp
    obtain ⟨hx,hy⟩:= mem_product.mp hp
    obtain ⟨hx,hx'⟩:= mem_bin.mp hx
    obtain ⟨hy,hy'⟩:= mem_bin.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha hx,hy⟩,by rw [hx',hy']⟩,hx'⟩
  have hh:= sum_le_sum (s:=A.image X) (fun a _=> card_le_card (he a))
  rw [sum_card_fiberwise_eq_card_filter] at hh
  have ht:= hh.trans (card_filter_le _ _)
  simp_rw [sq_sqrt (by positivity:0 ≤ ((bin A X _).card:ℝ)*(bin E Y _).card)]
  simpa only [card_product,Nat.cast_sum,Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr ht
set_option maxHeartbeats 1600000 in
lemma Aligns.cost (h:Aligns o A E X Y g σ) (ha:A ⊆ E)
    (hn:0 < N) (hz:0 < Z) (hr:0 < r)
    (hs:((A.image X).card:ℝ) ≤ r*Z^10)
    (ht:((relation E X Y σ).card:ℝ) ≤ N^2/(r*Z^200)) :
    num o A E g ^ 2 ≤ 4*(r*Z^10)*num o E E g + tax o A E X Y g*(N/Z^95):= by
  have hw:area A E X Y σ ≤ N/Z^95:= by
    apply le_of_sq_le_sq _ (by positivity)
    refine (area_sq ha X Y σ).trans ((mul_le_mul hs ht
      (Nat.cast_nonneg _) (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)
  have hn':= num_nn o A E g
  have hn'':= num_mono (B:=E) ha Subset.rfl o g
  have hp:= tax_nonneg o A E X Y g
  have hq:0 ≤ area A E X Y σ:= sum_nonneg fun _ _=> sqrt_nonneg _
  let x:= tax o A E X Y g * area A E X Y σ
  have hh:2*num o A E g * √x ≤ num o A E g ^ 2 + x:= by
    have he:0 ≤ x:= mul_nonneg hp hq
    nlinarith [sq_sqrt he,sq_nonneg (num o A E g-√x)]
  unfold x at hh
  linarith only [mul_le_mul_of_nonneg_left h.sqrt hn',hh,mul_le_mul_of_nonneg_left hw hp,
    mul_le_mul hs hn'' hn' (by positivity)]
lemma pile_card (hr:0 < r) (hz:0 < Z) (hn:0 < N)
    (hm:(E.card:ℝ) ≤ N) (X:ℂ → α) :
    (((pile E X (N/r) Z).image X).card:ℝ) ≤ r*Z^10:= by
  have he:((pile E X (N/r) Z).image X).card * (N/r/Z^10) ≤ (E.card:ℝ):= by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (bin_sum E X).le
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (image_mono X
      (filter_subset (fun x=> N/r/Z^10 ≤ (bin E X (X x)).card) E))
      (fun _ _ _=> Nat.cast_nonneg _))
    refine sum_le_sum fun a ha=> ?_
    obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
    exact (mem_filter.mp hx).2
  apply le_of_mul_le_mul_right _ (show 0 < N/r/Z^10 by positivity)
  exact (he.trans hm).trans (le_of_eq (by field_simp))
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H r: ℝ}
variable {α β: Type*} [DecidableEq α] [DecidableEq β] {X: ℂ → α} {Y: ℂ → β}
namespace Board
variable (v: Board P U C Z w H o G)
include v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
lemma low_cost (ha:A ⊆ E) (he:E ⊆ U)
    (hr:0 < r) (hH:r*Z^200 ≤ H)
    (hs:((A.image X).card:ℝ) ≤ r*Z^10)
    (h : ∀ g ∈ G, ∃ σ, Aligns o A E X Y g σ ∧
      ((relation E X Y σ).card:ℝ) ≤ (P.card:ℝ)^2/(r*Z^200)) :
    ∑ g ∈ G, num o A E g^2 ≤ 576*Local.scale P C/Z^95:= by
  have hz:= v.zp; have hc:= v.cp; have hl:= v.lpos; have hn:= v.np
  have hh (g) (hg:g ∈ G) :
      num o A E g^2 ≤ 4*(r*Z^10)*num o U U g + tax o A E X Y g*(P.card/Z^95):= by
    obtain ⟨σ,hg₁,hg₂⟩:= h _ hg
    exact (hg₁.cost ha hn hz hr hs hg₂).trans (add_le_add
      (mul_le_mul_of_nonneg_left (num_mono he he _ _) (by positivity)) le_rfl)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  have ht:= v.tax_bound (ha.trans he) he X Y
  have hs:= v.scale_pos
  have hm:= ((le_div_iff₀ v.hp).mpr v.singletons).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hH)
  calc
    _ ≤ 4*(r*Z^10)*(128*Local.scale P C/(r*Z^200)) +
        64*C*L P.card*(P.card:ℝ)^2*(P.card/Z^95) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (mul_le_mul_of_nonneg_right ht (by positivity))
    _ = 512*Local.scale P C/Z^190 + 64*Local.scale P C/Z^95:= by
      unfold Local.scale; field_simp; ring
    _ ≤ 512*Local.scale P C/Z^95 + 64*Local.scale P C/Z^95:= by
      exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ v.z1 (by decide))) le_rfl
    _ = _:= by ring
lemma heavy_cs (ha:A ⊆ E) (he:E ⊆ U) (hp:(P.card:ℝ)/Z^4 ≤ A.card)
    (h : ∑ g ∈ G, rep o A E g ^ 2 ≤ 512*Local.scale P C/Z^12) :
    work o G A E ≤ 256*pay P C A.card/Z^2:= by
  have hs:= v.scale_pos; have hz:= v.zp
  have hl:= v.lpos; have hc:= v.cp
  have hh:pay P C P.card/Z^4 ≤ pay P C A.card:= by
    unfold pay; rw [mul_div_assoc]; gcongr
  rw [pay_id] at hh
  refine v.work_bound h (v.rep_energy he) ?_
  calc
    _ ≤ (256*(Local.scale P C/Z^4)/Z^2)^2:= by
      field_simp <;> norm_num
    _ ≤ _:= by gcongr
lemma low_work (ha:A ⊆ E) (he:E ⊆ U)
    (hr:0 < r) (hH:r*Z^200 ≤ H)
    (hp:(P.card:ℝ)/Z^4 ≤ A.card)
    (hs:((A.image X).card:ℝ) ≤ r*Z^10)
    (h : ∀ g ∈ G, ∃ σ, Aligns o A E X Y g σ ∧
      ((relation E X Y σ).card:ℝ) ≤ (P.card:ℝ)^2/(r*Z^200)) :
    work o G A E ≤ 256*pay P C A.card/Z^2:= by
  have hz:= v.zp; have hs':= v.scale_pos
  refine v.heavy_cs ha he hp ((sum_le_sum (fun _ _=> pow_le_pow_left₀
    (rep_nn ..) (rep_le ..) 2)).trans ((v.low_cost ha he hr hH hs h).trans ?_))
  rw [div_le_div_iff₀ (by positivity:0 < Z ^ 95) (by positivity:0 < Z ^ 12)]
  have hq:576 * Z^12 ≤ 512 * Z^95:= by
    calc
      _ ≤ 512 * Z * Z^12:= by gcongr; linarith [v.base]
      _ = 512 * Z^13:= by ring
      _ ≤ _:= by gcongr; exact v.z1; norm_num
  linarith [mul_le_mul_of_nonneg_right hq hs'.le]
end Board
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
variable {P U E A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H: ℝ} {L₀: Finset (Finset Segment)}
-- PileTest
def Light (P U E A:Finset ℂ) (Z w H:ℝ) :=
  ∀ {C o G}, Board P U C Z w H o G →
    ∑ g ∈ G, num o A E g * num o E E g ≤ pay P C A.card/Z
def Movable (o:Bool) (U:Finset ℂ) (g:Motion) :=
  ‖g.u‖ = 1 ∧ 2 ≤ num o U U g
namespace Board
variable (v: Board P U C Z w H o G)
include v
lemma movable (hg:g ∈ G):Movable o U g :=
  ⟨v.unit _ hg,v.band_ok.1.trans (v.start.trans (v.lo _ hg))⟩
lemma heavy_good (ha:A ⊆ E) (he:E ⊆ U) (hp:(P.card:ℝ)/Z^4 ≤ A.card)
    (hH:w^50 ≤ H) (hL:Lists E P.card w L₀)
    (hg : ∀ g ∈ G, ∃ J ∈ L₀, Captures o E J g) :
    work o G A E ≤ 256*pay P C A.card/Z^2:= by
  have hs:= v.scale_pos; have hz:= v.zp
  refine v.heavy_cs ha he hp ((sum_le_sum (fun g _=> pow_le_pow_left₀
    (rep_nn ..) ((rep_le ..).trans (num_mono ha (Subset.refl E) o g)) 2)).trans
    ((v.all_lists he hH hL hg).trans ?_))
  exact div_le_div₀ (by positivity) (by gcongr; norm_num) (by positivity)
    ((v.zpow (by decide)).trans (le_self_pow₀ v.w1 (by decide)))
lemma replace_rep (ha:A ⊆ E) (he:E ⊆ U) :
    ∑ g ∈ G, num o A E g * num o E E g ≤ work o G A E + 2 * ∑ g ∈ G, num o U U g:= by
  unfold work
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun g _=> ?_
  have h:= num_mono he he o g
  by_cases hm:2 ≤ num o E E g
  · calc
      _ ≤ (rep o A E g + 2) * num o E E g :=
        mul_le_mul_of_nonneg_right (num_le_rep ..) (num_nn ..)
      _ ≤ _:= by rw [add_mul,show rep o E E g = num o E E g by simp [rep,hm]]; gcongr
  · have hh:= (num_mono ha (Subset.refl E) o g).trans (le_of_not_ge hm)
    exact (mul_le_mul hh h (num_nn ..) (by norm_num)).trans
      (le_add_of_nonneg_left (mul_nonneg (rep_nn ..) (rep_nn ..)))
lemma cases_bound {δ:Type*} {I:Finset δ} (q:Motion → δ → Prop)
    (h : ∀ g ∈ G, ∃ i ∈ I, q g i)
    (h' : ∀ i ∈ I, ∀ {G' : Finset Motion}, Board P U C Z w H o G' →
      (∀ g ∈ G', q g i) → work o G' A E ≤ 256*pay P C A.card/Z^2) :
    work o G A E ≤ I.card * (256*pay P C A.card/Z^2):= by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_cover q (fun _=> mul_nonneg (rep_nn ..) (rep_nn ..)) h).trans
    (sum_le_sum fun i hi=> ?_)
  exact h' i hi (v.subset (filter_subset _ _)) fun g hg=> (mem_filter.mp hg).2
end Board
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H: ℝ}
namespace Board
variable (v: Board P U C Z w H o G)
include v
lemma split_work (q q' : Motion → Prop) (h : ∀ g ∈ G, q g ∨ q' g) {u t:ℝ}
    (hq : ∀ {D}, Board P U C Z w H o D → (∀ g ∈ D, q g) → work o D A E ≤ u)
    (hq' : ∀ {D}, Board P U C Z w H o D → (∀ g ∈ D, q' g) → work o D A E ≤ t) :
    work o G A E ≤ u+t:= by
  unfold work
  rw [← sum_filter_add_sum_filter_not G q]
  exact add_le_add (hq (v.subset (filter_subset _ _)) fun _ hg=> (mem_filter.mp hg).2)
    (hq' (v.subset (filter_subset _ _)) fun g hg =>
      (h g (mem_filter.mp hg).1).resolve_left (mem_filter.mp hg).2)
set_option maxHeartbeats 1600000 in
lemma cheap (ha:A ⊆ E) (he:E ⊆ U) (hH:P.card*Z^2 ≤ A.card*H)
    (h:work o G A E ≤ (Z/512)*(256*pay P C A.card/Z^2)) :
    ∑ g ∈ G, num o A E g * num o E E g ≤ pay P C A.card/Z:= by
  have hz:= v.zp; have hh:= v.hp; have hs:= v.scale_pos
  have hC:= v.cp; have hl:= v.lpos
  have hq:Local.scale P C * Z^2 ≤ pay P C A.card * H:= by
    rw [← pay_id]
    unfold pay
    rw [mul_assoc,mul_assoc (C*L P.card*(P.card:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left hH (by positivity)
  have hu:= (le_div_iff₀ hh).mpr v.singletons
  refine (v.replace_rep ha he).trans ((add_le_add h
    (mul_le_mul_of_nonneg_left hu (by norm_num:(0:ℝ) ≤ 2))).trans ?_)
  have he' : 2*(128*Local.scale P C/H) ≤ pay P C A.card/(2*Z):= by
    field_simp
    have he:= mul_le_mul_of_nonneg_left (show 512*Z ≤ Z^2 by nlinarith [v.base]) hs.le
    linarith
  refine (add_le_add le_rfl he').trans ?_
  exact le_of_eq (by field_simp; ring)
lemma small_total {δ:Type*} {I:Finset δ} (q:Motion → δ → Prop)
    (h : ∀ g ∈ G, ∃ i ∈ I, q g i) (hi:(I.card:ℝ) ≤ Z/1024)
    (h' : ∀ i ∈ I, ∀ {G' : Finset Motion}, Board P U C Z w H o G' →
      (∀ g ∈ G', q g i) → work o G' A E ≤ 256*pay P C A.card/Z^2) :
    work o G A E ≤ (Z/1024)*(256*pay P C A.card/Z^2):= by
  have:= v.pay_nn (Nat.cast_nonneg A.card)
  exact (v.cases_bound q h h').trans (mul_le_mul_of_nonneg_right hi (by positivity))
end Board
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H N r: ℝ} {L₀: Finset (Finset Segment)}
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: ℂ → Space F} {Good: Moves F → Prop} {q: Motion → Prop}
def Exceptions (o:Bool) (E:Finset ℂ) (N Z w:ℝ) (q:Motion → Prop):Prop :=
  ∃ (δ:Type) (_:Fintype δ) (V:δ → Type) (S T : ∀ i, ℂ → V i),
    (Fintype.card δ:ℝ) ≤ Z/1024 ∧
    (∀ i a, ((bin E (S i) a).card:ℝ) ≤ N/w^80) ∧
    (∀ i a, ((bin E (T i) a).card:ℝ) ≤ N/w^80) ∧
    ∀ g, q g → ∃ i, FixedInput o E g (S i) ∧ Forced o E E g (T i)
lemma Exceptions.bound (hq:Exceptions o E P.card Z w q)
    (v:Board P U C Z w H o G) (ha:A ⊆ E) (he:E ⊆ U)
    (hp:(P.card:ℝ) ≤ A.card*w^210)
    (hg : ∀ g ∈ G, q g) :
    work o G A E ≤ Z/1024 * (256*pay P C A.card/Z^2):= by
  obtain ⟨δ,inst,V,S,T,hi,hS,hT,h⟩:= hq
  refine v.small_total (I:=univ)
    (fun g i=> FixedInput o E g (S i) ∧ Forced o E E g (T i)) ?_
    (by simpa using hi) ?_
  · simpa only [mem_univ,true_and] using fun g h'=> h g (hg g h')
  · intro i _ G' v' h'
    exact v'.nonunit_pair ha he hp (hS i) (hT i) h'
set_option maxHeartbeats 1600000 in
lemma RestrictedCover.estimate (h:RestrictedCover E X Y P.card r (Z^200) w Good)
    (v:Board P U C Z w H o G) (ha:A ⊆ E) (he:E ⊆ U)
    (hZ:2048 ≤ Z) (hr:0 < r) (hH:r*Z^200 ≤ H) (hw:w^50 ≤ H)
    (hp:(P.card:ℝ)/Z^4 ≤ A.card)
    (hs:((A.image X).card:ℝ) ≤ r*Z^10)
    (hg : ∀ g ∈ G, ∃ ρ:Moves F, Good ρ ∧ Aligns o E E X Y g (ρ • ·)) :
    work o G A E ≤ Z/1024 * (256*pay P C A.card/Z^2):= by
  obtain ⟨L₀,hL,hh⟩:= h
  let u:= fun g=> ∃ J ∈ L₀, Captures o E J g
  let t:= fun g=> ∃ σ, Aligns o A E X Y g σ ∧
    ((relation E X Y σ).card:ℝ) ≤ (P.card:ℝ)^2/(r*Z^200)
  have hov (g) (h' : g ∈ G):u g ∨ t g:= by
    obtain ⟨ρ,hρ,heq⟩:= hg g h'
    rcases le_total ((P.card:ℝ)^2/(r*Z^200)) ((fit E X Y ρ univ).card:ℝ) with hm|hm
    · obtain ⟨J,hJ,hsub⟩:= hh ρ hρ hm
      left; refine ⟨J,hJ,fun x hx=> hsub ?_⟩
      rw [fit_all,compatible_empty]
      exact ⟨mem_product.mpr (mem_filter.mp hx),(heq x hx).symm⟩
    right; refine ⟨(ρ • ·),fun x hx=> heq x (mem_filter.mpr
      ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩),?_⟩
    rw [fit_all] at hm
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hm
    exact fun _ h'=> compatible_empty.mpr (mem_filter.mp h')
  have h1:2 ≤ Z/1024:= by linarith [hZ]
  have:= v.pay_nn (Nat.cast_nonneg A.card)
  refine (v.split_work u t hov (fun v' h'=> v'.heavy_good ha he hp hw hL h')
    fun v' h'=> v'.low_work ha he hr hH hp hs h').trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H N r: ℝ}
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)] {X Y: ℂ → Space F} {Good: Moves F → Prop} {q: Motion → Prop}
def Lifted (o:Bool) (U E:Finset ℂ) (X:ℂ → Space F) (N r Z w:ℝ):Prop :=
  ∃ (Y:ℂ → Space F) (Good:Moves F → Prop) (q:Motion → Prop),
    RestrictedCover E X Y N r (Z^200) w Good ∧ Exceptions o E N Z w q ∧
    ∀ g, Movable o U g → q g ∨ ∃ ρ:Moves F, Good ρ ∧ Aligns o E E X Y g (ρ • ·)
lemma split_price (p z:ℝ):z/1024*p + z/1024*p = z/512*p:= by ring
set_option maxHeartbeats 1600000 in
theorem pile_light (he:E ⊆ U) (hZ:2048 ≤ Z) (hr:0 < r)
    (hH:r*Z^200 ≤ H) (hw:w^50 ≤ H)
    (hp:(P.card:ℝ)/Z^4 ≤ (pile E X (P.card/r) Z).card)
    (h : ∀ o, Lifted o U E X P.card r Z w) :
    Light P U E (pile E X (P.card/r) Z) Z w H:= by
  intro C o G v
  let A:= pile E X (P.card/r) Z
  have ha:A ⊆ E:= filter_subset ..
  have hz:= v.zp
  have hv:P.card*Z^2 ≤ A.card*H:= by
    calc
      _ = ((P.card:ℝ)/Z^4)*Z^6:= by field_simp
      _ ≤ (A.card:ℝ)*H:= mul_le_mul hp ((v.zpow (by decide)).trans
        ((le_self_pow₀ v.w1 (by decide)).trans hw)) (by positivity) (Nat.cast_nonneg _)
  have hp' : (P.card:ℝ) ≤ A.card*w^210 :=
    ((div_le_iff₀ (by positivity:0 < Z^4)).mp hp).trans
      (mul_le_mul_of_nonneg_left ((v.zpow (by decide)).trans
        (le_self_pow₀ v.w1 (by decide))) (Nat.cast_nonneg _))
  have hs:= pile_card hr hz v.np (v.size he) X
  obtain ⟨Y,Good,q,hcov,hex,hg⟩:= h o
  apply v.cheap ha he hv
  rw [← split_price]
  exact v.split_work q _ (fun g hg'=> hg g (v.movable hg'))
    (fun v' hq=> hex.bound v' ha he hp' hq)
    (fun v' hq=> hcov.estimate v' ha he hZ hr hH hw hp hs hq)
variable {τ: Type*} [Fintype τ] {S: τ → ℂ → Space F}
def Routes (o:Bool) (U E A:Finset ℂ) (S:τ → ℂ → Space F) (N Z w:ℝ):Prop :=
  ∃ q, Exceptions o E N Z w q ∧
    ∀ g, Movable o U g →
      (q g ∧ N ≤ A.card*w^210) ∨ ∃ i, Forced o A E g (S i)
set_option maxHeartbeats 1600000 in
theorem bin_light (he:E ⊆ U) (ha:A ⊆ E)
    (hH:P.card*Z^2 ≤ A.card*H) (hi:(Fintype.card τ:ℝ) ≤ Z/1024)
    (hb : ∀ i a, ((bin E (S i) a).card:ℝ) ≤ A.card)
    (hp : ∀ i, ((pile E (S i) A.card Z).card:ℝ) ≤ P.card/Z^4)
    (h : ∀ o, Routes o U E A S P.card Z w) :
    Light P U E A Z w H:= by
  intro C o G v
  obtain ⟨q,hex,hg⟩:= h o
  apply v.cheap ha he hH
  rw [← split_price]
  apply v.split_work (fun g=> q g ∧ (P.card:ℝ) ≤ A.card*w^210)
    (fun g=> ∃ i, Forced o A E g (S i)) (fun g hg'=> hg g (v.movable hg'))
  · intro D v' hq
    rcases D.eq_empty_or_nonempty with h0|⟨g,hg⟩
    · have:= v.pay_nn (Nat.cast_nonneg A.card); have:= v.zp
      simp only [work,h0,sum_empty]; positivity
    exact hex.bound v' ha he (hq _ hg).2 (fun g h'=> (hq g h').1)
  · intro D v' hq
    apply v'.small_total (I:=univ) (fun g i=> Forced o A E g (S i))
    · simpa only [mem_univ,true_and] using hq
    · simpa using hi
    · exact fun i _ {_} v'' hh=> v''.small_forced ha he (hb i) (hp i) hh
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
variable {P U E D A B: Finset ℂ} {h: Motion} {o: Bool} {Z w H N r: ℝ}
variable {ι: Type*} [Fintype ι] [DecidableEq ι] {F: ι → Type*} [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
variable {τ: Type*} [Fintype τ] {S: τ → ℂ → Space F} {k c: ℝ}
-- ForcedResidues
structure Top (E:Finset ℂ) (S:τ → ℂ → Space F) (N r:ℝ):Prop where
  pos:0 < r
  full : ∀ i, Limited E (S i) univ r N
  major : ∃ i A, A ⊆ E ∧ Constant (S i) A univ ∧ (A.card:ℝ) = N/r
set_option maxHeartbeats 1600000 in
lemma take_largest (hn:0 < N) (hc:0 < c) (hk:0 ≤ k)
    (h : ¬ ∀ i, Limited E (S i) univ k (N*c)) :
    ∃ r, Top E S N r ∧ r*c < k:= by
  unfold Limited at h
  push Not at h
  obtain ⟨j,D,hD,hj,hbad⟩:= h
  let L:= E.powerset.filter fun A=> ∃ i, Constant (S i) A univ
  have hd:D ∈ L:= mem_filter.mpr ⟨mem_powerset.mpr hD,j,hj⟩
  obtain ⟨A,ha,hmax⟩:= exists_max_image L card ⟨D,hd⟩
  obtain ⟨ha',i,hi⟩:= mem_filter.mp ha
  have hh:N*c < (A.card:ℝ)*k :=
    hbad.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax D hd)) hk)
  have hp:0 < (A.card:ℝ):= by
    by_contra! h0; exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg h0 hk).trans
      (mul_pos hn hc).le)) hh
  refine ⟨N/A.card,⟨by positivity,?_,i,A,mem_powerset.mp ha',hi,by field_simp⟩,?_⟩
  · intro j B hb heq
    have h1:(B.card:ℝ) ≤ A.card:= Nat.cast_le.mpr
      (hmax B (mem_filter.mpr ⟨mem_powerset.mpr hb,j,heq⟩))
    exact (mul_le_mul_of_nonneg_right h1 (by positivity:0 ≤ N/A.card)).trans
      (by field_simp; exact le_rfl)
  · rw [div_mul_eq_mul_div,div_lt_iff₀ hp]; rwa [mul_comm k]
def Step (P U E:Finset ℂ) (Z w H:ℝ) :=
  ∃ A, A ⊆ E ∧ A.Nonempty ∧ Light P U E A Z w H
lemma Top.card (h:Top E S N r) (i) (a) :
    ((bin E (S i) a).card:ℝ) ≤ N/r:= by
  apply (le_div_iff₀ h.pos).mpr
  refine h.full i _ (bin_sub ..) ?_
  exact fun _ hx _ hy j _=> congrFun ((mem_bin.mp hx).2.trans (mem_bin.mp hy).2.symm) j
set_option maxHeartbeats 1600000 in
lemma Top.step (h:Top E S P.card r) (hn:0 < (P.card:ℝ))
    (he:E ⊆ U) (hZ:2048 ≤ Z) (hw:w^50 ≤ H)
    (hH:r*Z^200 ≤ H) (hi:(Fintype.card τ:ℝ) ≤ Z/1024)
    (hl : ∀ i o, Lifted o U E (S i) P.card r Z w)
    (hf : ∀ i A, A ⊆ E → Constant (S i) A univ → (A.card:ℝ) = P.card/r →
      ∀ o, Routes o U E A S P.card Z w) :
    Step P U E Z w H:= by
  have hz:1 ≤ Z:= by linarith
  have hr:= h.pos
  by_cases hp : ∃ i, (P.card:ℝ)/Z^4 ≤ (pile E (S i) (P.card/r) Z).card
  · obtain ⟨i,hp⟩:= hp
    refine ⟨_,filter_subset ..,?_,pile_light he hZ h.pos hH hw hp (hl i)⟩
    exact card_pos.mp (Nat.cast_pos.mp ((by positivity:0 < (P.card:ℝ)/Z^4).trans_le hp))
  push Not at hp
  obtain ⟨i,A,ha,hf',heq⟩:= h.major
  have h₀:0 < (A.card:ℝ):= heq.symm ▸ div_pos hn hr
  refine ⟨A,ha,card_pos.mp (Nat.cast_pos.mp h₀),bin_light he ha ?_ hi ?_ ?_ (hf i A ha hf' heq)⟩
  · rw [heq]
    calc
      _ ≤ ((P.card:ℝ)/r)*(r*Z^200):= by
        rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) hn.le
      _ ≤ _:= mul_le_mul_of_nonneg_left hH (div_pos hn hr).le
  · rw [heq]; exact h.card
  · rw [heq]; exact fun j=> (hp j).le
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A B: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H: ℝ}
lemma num_cut (hd:D ⊆ E) (A:Finset ℂ) (o:Bool) (g:Motion) :
    num o D D g ≤ num o (D ∩ (E \ A)) (D ∩ (E \ A)) g + num o A E g + num o E A g:= by
  have hh:hit o D D g ⊆ (hit o (D ∩ (E \ A)) (D ∩ (E \ A)) g ∪ hit o A E g) ∪ hit o E A g:= by
    intro x hx
    obtain ⟨hx,hy⟩:= mem_filter.mp hx
    by_cases h:send o g x ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨hd hx,h⟩)
    refine mem_union_left _ ?_
    by_cases h' : x ∈ A
    · exact mem_union_right _ (mem_filter.mpr ⟨h',hd hy⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hd hx,h'⟩⟩,
      mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨hd hy,h⟩⟩⟩)
  unfold num
  exact_mod_cast (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
lemma num_cut_sq (hd:D ⊆ E) (A:Finset ℂ) (o:Bool) (g:Motion) :
    num o D D g ^ 2 ≤ num o (D ∩ (E \ A)) (D ∩ (E \ A)) g ^ 2 +
      2*(num o A E g * num o E E g + num o E A g * num o E E g):= by
  have hh:= num_cut hd A o g
  have hk:= num_mono hd hd o g
  have hl:= num_mono (inter_subset_left (s₁:=D) (s₂:=E \ A)) (inter_subset_left (s₁:=D) (s₂:=E \ A)) o g
  have hn:= num_nn o D D g
  have hm:= num_nn o (D ∩ (E \ A)) (D ∩ (E \ A)) g
  nlinarith [mul_le_mul_of_nonneg_right hh (add_nonneg hn hm),
    mul_le_mul_of_nonneg_left (add_le_add hk (hl.trans hk))
      (add_nonneg (num_nn o A E g) (num_nn o E A g))]
def Reduced (P U E B:Finset ℂ) (Z w H:ℝ) :=
  B ⊆ E ∧ ∀ {C o G}, Board P U C Z w H o G → ∀ D ⊆ E,
    ∑ g ∈ G, num o D D g ^ 2 ≤ ∑ g ∈ G, num o (D ∩ B) (D ∩ B) g ^ 2 +
      4 * pay P C (E.card - (B.card:ℝ))/Z
lemma Light.reduce (h:Light P U E A Z w H) (ha:A ⊆ E) :
    Reduced P U E (E \ A) Z w H:= by
  refine ⟨sdiff_subset,?_⟩
  intro C o G v D hd
  have h1:= h v
  have h2:= h v.reverse
  rw [sum_image (back_inj _ v.unit)] at h2
  have h3 : ∑ g ∈ G, num o E A g * num o E E g ≤ pay P C A.card/Z:= by
    refine le_trans (sum_le_sum fun g hg=> ?_) h2
    rw [back_num _ _ _ (v.unit _ hg),back_num _ _ _ (v.unit _ hg)]
  refine (sum_le_sum (fun g (_:g ∈ G)=> num_cut_sq hd A o g)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_add_distrib]
  have he:(E.card:ℝ) - (E \ A).card = A.card:= by
    rw [sub_eq_iff_eq_add',← Nat.cast_add,card_sdiff_add_card_eq_card ha]
  rw [he,mul_div_assoc]
  linarith
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A B: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H R: ℝ}
lemma Reduced.refl:Reduced P U E E Z w H:= by
  refine ⟨Subset.refl _,?_⟩
  intro C o G v D hd
  simp [inter_eq_left.mpr hd,pay]
lemma Reduced.trans (h:Reduced P U E A Z w H) (h' : Reduced P U A B Z w H) :
    Reduced P U E B Z w H:= by
  refine ⟨h'.1.trans h.1,?_⟩
  intro C o G v D hd
  refine (h.2 v D hd).trans ?_
  have hh:= h'.2 v (D ∩ A) inter_subset_right
  rw [inter_assoc,inter_eq_right.mpr h'.1] at hh
  exact (add_le_add_left hh _).trans_eq (by unfold pay; ring)
lemma Reduced.raise (h:Reduced P U E A Z w H) (hw:Z^1024 ≤ w) (hR:w ≤ R) :
    Reduced P U E A Z R H:= by
  refine ⟨h.1,?_⟩
  intro C o G v D hd
  have hz:= v.zp
  have hp:0 < w:= (pow_pos hz _).trans_le hw
  refine h.2 ⟨v.sparse,v.one,v.base,hw,?_,?_,v.sub,v.unit,v.lo,?_⟩ _ hd
  · exact (pow_le_pow_left₀ hp.le hR _).trans v.room
  · exact (pow_le_pow_left₀ hp.le hR _).trans v.start
  · exact fun g hg=> (v.hi g hg).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity) (pow_le_pow_left₀ hp.le hR _))
lemma Reduced.saving (h:Reduced P U E A Z w H) (he:E ⊆ U) (v:Board P U C Z w H o G) :
    ∑ g ∈ G, num o (E \ A) (E \ A) g ^ 2 ≤ 4 * Local.scale P C/Z:= by
  have hh:= h.2 v (E \ A) sdiff_subset
  rw [sdiff_inter_self] at hh
  have h0 (g:Motion):num o ∅ ∅ g = 0:= by simp [num,hit]
  simp only [h0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,zero_add] at hh
  have hz:= v.zp
  refine hh.trans ?_
  rw [← pay_id]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (v.pay_mono
    ((sub_le_self _ (Nat.cast_nonneg _)).trans (v.size he))) (by norm_num)) hz.le
theorem finish_tests (Q:Finset ℂ → Prop)
    (h : ∀ D ⊆ E, ¬ Q D → Step P U D Z w H) :
    ∃ B, Reduced P U E B Z w H ∧ Q B:= by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he:Q E
    · exact ⟨E,.refl,he⟩
    obtain ⟨A,ha,hne,hl⟩:= h E (Subset.refl _) he
    obtain ⟨B,hb,hQ⟩:= ih (E \ A) (sdiff_ssubset ha hne) fun D hd=> h D (hd.trans sdiff_subset)
    exact ⟨B,(hl.reduce ha).trans hb,hQ⟩
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E: Finset ℂ} {g h: Motion} {o: Bool}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x y: ℂ}
lemma hit_sub (he:E ⊆ U) (hx:x ∈ hit o E E g):x ∈ hit o U U g :=
  mem_filter.mpr ⟨he (mem_filter.mp hx).1,he (mem_filter.mp hx).2⟩
lemma Movable.freq (h:Movable o U g) (hu:U ⊆ P):2 ≤ Spin.freq o P g:= by
  have hh:= h.2.trans (num_mono hu hu o g)
  rw [num_self,Spatial.mass] at hh
  exact_mod_cast hh
def mult (T:Pair P F) (o:Bool) (g:Motion) (b:Bool):F.K :=
  (T b).slope (T (side o b)) g
def tilt (T:Pair P F) (p:Place F.K) (o:Bool) (g:Motion) (b:Bool) :=
  val p (mult T o g b)
def Straight (T:Pair P F) (p:Place F.K) (o:Bool) (g:Motion) :=
  ∀ b, tilt T p o g b = 1
lemma mult_pair (T:Pair P F) (h:Movable o U g) (hu:U ⊆ P) (b:Bool) :
    mult T o g b * mult T o g (!b) = 1:= by
  apply Subtype.ext
  rw [show (↑(1:F.K):ℂ) = 1 from rfl]
  unfold mult
  rw [Axis.prod_slope _ _ _ _ h.1 (h.freq hu)]
  have h0:= (T false).nz; have h1:= (T true).nz
  cases o <;> cases b
  · change (T false).ratio / (T false).ratio * ((T true).ratio / (T true).ratio) = 1
    field_simp
  · change (T true).ratio / (T true).ratio * ((T false).ratio / (T false).ratio) = 1
    field_simp
  · change (T true).ratio / (T false).ratio * ((T false).ratio / (T true).ratio) = 1
    field_simp
  · change (T false).ratio / (T true).ratio * ((T true).ratio / (T false).ratio) = 1
    field_simp
lemma tilt_pair (T:Pair P F) (p:Place F.K) (h:Movable o U g) (hu:U ⊆ P) (b:Bool) :
    tilt T p o g b * tilt T p o g (!b) = 1:= by
  unfold tilt
  rw [← map_mul,mult_pair T h hu,map_one]
lemma tilt_scale (T:Pair P F) (p:Place F.K) (h:Movable o U g) (hu:U ⊆ P) (b:Bool)
    (hx:x ∈ hit o U U g) (hy:y ∈ hit o U U g) :
    val p ((T (side o b)).atPt (send o g x) - (T (side o b)).atPt (send o g y)) =
      tilt T p o g b * val p ((T b).atPt x - (T b).atPt y):= by
  rw [Axis.scale _ _ (h.freq hu) (hit_sub hu hx) (hit_sub hu hy),map_mul]
  rfl
lemma tilt_cases (h:Movable o U g) (hu:U ⊆ P) (ht : ¬ Straight T p o g) :
    ∃ b, 1 < tilt T p o g b ∧ tilt T p o g (!b) < 1:= by
  unfold Straight at ht
  push Not at ht
  obtain ⟨b,hb⟩:= ht
  have he:= tilt_pair T p h hu b
  rcases lt_or_gt_of_ne hb with hl|hl
  · refine ⟨!b,?_,by simpa using hl⟩
    by_contra! h'
    have:= mul_le_mul_right h' (tilt T p o g b)
    rw [he,mul_one] at this
    exact hl.not_ge this
  · refine ⟨b,hl,?_⟩
    by_contra! h'
    have:= mul_le_mul_right h' (tilt T p o g b)
    rw [he,mul_one] at this
    exact hl.not_ge this
lemma red_diff {a c:F.K} (ha:val p a ≤ 1) (hc:val p c ≤ 1) :
    red p (a-c) = red p a - red p c:= by
  rw [eq_sub_iff_add_eq,← red_add ((val p).map_sub_le ha hc) hc,sub_add_cancel]
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E: Finset ℂ} {g h: Motion} {o: Bool}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x y: ℂ}
lemma Movable.point (h:Movable o U g):(hit o U U g).Nonempty :=
  card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by norm_num) h.2))
set_option maxHeartbeats 1600000 in
lemma tilt_force (h:Movable o U g) (hu:U ⊆ P) (he:E ⊆ U)
    (hi:U ⊆ T.common p P) (ht : ¬ Straight T p o g) :
    ∃ b, FixedInput o E g ((T b).residue p) ∧ Forced o E E g ((T (side o (!b))).residue p):= by
  obtain ⟨b,hb,hb'⟩:= tilt_cases h hu ht
  obtain ⟨y,hy⟩:= h.point
  have hv:= Pair.within hi
  refine ⟨b,⟨(T b).residue p y,?_⟩,(T (side o (!b))).residue p (send o g y),?_⟩
  · intro x hx
    have hx':= hit_sub he hx
    refine (red_iff (hv b _ (mem_filter.mp hx').1) (hv b _ (mem_filter.mp hy).1)).mpr ?_
    have hq:= (val p).map_sub_le (hv (side o b) _ (mem_filter.mp hx').2)
      (hv (side o b) _ (mem_filter.mp hy).2)
    rw [tilt_scale T p h hu b hx' hy] at hq
    by_contra! h0
    have:= mul_le_mul_right h0 (tilt T p o g b)
    rw [mul_one] at this
    exact hb.not_ge (this.trans hq)
  · intro x hx
    have hx':= hit_sub he hx
    refine (red_iff (hv _ _ (mem_filter.mp hx').2) (hv _ _ (mem_filter.mp hy).2)).mpr ?_
    rw [tilt_scale T p h hu (!b) hx' hy]
    have hq:= (val p).map_sub_le (hv (!b) _ (mem_filter.mp hx').1)
      (hv (!b) _ (mem_filter.mp hy).1)
    exact (mul_le_mul_right hq (tilt T p o g (!b))).trans_lt (by rw [mul_one]; exact hb')
set_option maxHeartbeats 1600000 in
lemma Straight.affine (ht:Straight T p o g) (h:Movable o U g) (hu:U ⊆ P)
    (hi:U ⊆ T.common p P) (b:Bool) :
    ∃ ρ:Aff1 (Res p), ρ.slope = red p (mult T o g b) ∧
      Aligns o U U ((T b).residue p) ((T (side o b)).residue p) g (ρ • ·):= by
  obtain ⟨y,hy⟩:= h.point
  let X:= T b
  let Y:= T (side o b)
  let m:= mult T o g b
  have hm:val p m = 1:= ht b
  refine ⟨⟨Units.mk0 _ (red_ne hm),Y.residue p (send o g y) - red p m * X.residue p y⟩,rfl,?_⟩
  intro x hx
  have hX:= Pair.within hi b
  have hY:= Pair.within hi (side o b)
  have hh:Y.atPt (send o g x) - Y.atPt (send o g y) = m * (X.atPt x - X.atPt y) :=
    Axis.scale _ _ (h.freq hu) (hit_sub hu hx) (hit_sub hu hy)
  have hx':= hX _ (mem_filter.mp hx).1; have hy':= hX _ (mem_filter.mp hy).1
  have hr:= congrArg (red p) hh
  rw [red_diff (hY _ (mem_filter.mp hx).2) (hY _ (mem_filter.mp hy).2),
    red_mul hm.le ((val p).map_sub_le hx' hy'),red_diff hx' hy'] at hr
  change red p (Y.atPt (send o g x)) = red p m * red p (X.atPt x) +
    (red p (Y.atPt (send o g y)) - red p m * red p (X.atPt y))
  linear_combination hr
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
variable {P U E D A B: Finset ℂ} {g h: Motion} {o: Bool} {Z w R N r M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x y: ℂ}
variable {ι: Type} [Fintype ι] [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {c: ι → Bool}
-- DoubleStep
def Single (E:Finset ℂ) (T:Pair P F) (p:Place F.K) (k B:ℝ) :=
  ∀ b D, D ⊆ E → (∀ x ∈ D, ∀ y ∈ D, (T b).residue p x = (T b).residue p y) →
    (D.card:ℝ)*k ≤ B
lemma Single.sub (h:Single E T p R M) (ha:A ⊆ E):Single A T p R M :=
  fun b D hd=> h b _ (hd.trans ha)
lemma Single.weaken (h:Single E T p R M) (hr:r ≤ R) (hm:M ≤ N) :
    Single E T p r N :=
  fun b D hd hx=> (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans ((h b D hd hx).trans hm)
lemma Single.bin_size (h:Single E T p (w^100) (N*Z^500)) (hz:1 ≤ Z)
    (hw:Z^1024 ≤ w) (hn:0 ≤ N) (b:Bool) (a:Res p) :
    ((bin E ((T b).residue p) a).card:ℝ) ≤ N/w^80:= by
  have hw':= (one_le_pow₀ hz).trans hw
  have hh:= h b _ (bin_sub E ((T b).residue p) a) (fun _ hx _ hy =>
    (mem_bin.mp hx).2.trans (mem_bin.mp hy).2.symm)
  have hs:Z^500 ≤ w^20:= (pow_le_pow_right₀ hz (by decide)).trans
    (hw.trans (le_self_pow₀ hw' (by decide)))
  apply (le_div_iff₀ (by positivity:0 < w^80)).mpr
  apply le_of_mul_le_mul_right _ (by positivity:0 < w^20)
  rw [mul_assoc,← pow_add]
  exact hh.trans (mul_le_mul_of_nonneg_left hs hn)
abbrev Fields (ps:ι → Place F.K):= fun i=> Res (ps i)
def vec (axes:ι → Pair P F) (ps:ι → Place F.K) (c:ι → Bool) (x:ℂ) :
    Space (Fields ps):= fun i=> (axes i (c i)).residue (ps i) x
def turn (o:Bool) (c:ι → Bool):ι → Bool:= fun i=> side o (c i)
def SplitAt (U:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K) (o:Bool)
    (g:Motion):= Movable o U g ∧ ¬ ∀ i, Straight (axes i) (ps i) o g
lemma split_exceptions (hu:U ⊆ P) (he:E ⊆ U) (hz:1 ≤ Z)
    (hw:Z^1024 ≤ w) (hn:0 ≤ N)
    (hc:(Fintype.card ι:ℝ)*2 ≤ Z/1024)
    (hi : ∀ i, U ⊆ (axes i).common (ps i) P)
    (hs : ∀ i, Single E (axes i) (ps i) (w^100) (N*Z^500)) (o:Bool) :
    Exceptions o E N Z w (SplitAt U axes ps o):= by
  refine ⟨ι × Bool,inferInstance,(fun j=> Res (ps j.1)),
    (fun j=> (axes j.1 j.2).residue (ps j.1)),
    (fun j=> (axes j.1 (side o (!j.2))).residue (ps j.1)),?_,
    (fun j=> (hs j.1).bin_size hz hw hn j.2),
    (fun j=> (hs j.1).bin_size hz hw hn _),?_⟩
  · simpa using hc
  · rintro g ⟨hg,hh⟩
    obtain ⟨i,ht⟩:= not_forall.mp hh
    obtain ⟨b,hb⟩:= tilt_force hg hu he (hi i) ht
    exact ⟨(i,b),hb⟩
lemma vec_affine (h:Movable o U g) (hu:U ⊆ P) (he:E ⊆ U)
    (hi : ∀ i, U ⊆ (axes i).common (ps i) P)
    (ht : ∀ i, Straight (axes i) (ps i) o g) (c:ι → Bool) :
    ∃ ρ:Moves (Fields ps), Aligns o E E (vec axes ps c) (vec axes ps (turn o c)) g (ρ • ·):= by
  choose ρ _ hρ using fun i=> (ht i).affine h hu (hi i) (c i)
  exact ⟨ρ,fun x hx=> funext fun i=> hρ i _ (hit_sub he hx)⟩
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A: Finset ℂ} {g h: Motion} {o: Bool}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x y: ℂ}
variable {ι: Type} [Fintype ι] [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {c: ι → Bool}
set_option maxHeartbeats 1600000 in
lemma vec_target (h:Movable o U g) (hu:U ⊆ P) (he:E ⊆ U)
    (hi : ∀ i, U ⊆ (axes i).common (ps i) P) (ha:A ⊆ E)
    (hc:Constant (vec axes ps c) A univ) :
    ∃ c', Forced o A E g (vec axes ps c'):= by
  have hh (i) : ∃ b, Forced o A E g ((axes i b).residue (ps i)):= by
    by_cases ht:Straight (axes i) (ps i) o g
    · obtain ⟨ρ,_,hρ⟩:= ht.affine h hu (hi i) (c i)
      refine ⟨side o (c i),?_⟩
      rcases A.eq_empty_or_nonempty with h₀|⟨y,hy⟩
      · exact ⟨0,by simp [hit,h₀]⟩
      refine ⟨ρ • (vec axes ps c y i),fun x hx=> ?_⟩
      have ht':= hρ x (mem_filter.mpr ⟨he (ha (mem_filter.mp hx).1),he (mem_filter.mp hx).2⟩)
      exact ht'.trans (congrArg (ρ • ·) (hc x (mem_filter.mp hx).1 y hy i (mem_univ i)))
    · obtain ⟨b,_,a,hb⟩:= tilt_force h hu he (hi i) ht
      exact ⟨_,a,fun x hx=> hb _ (mem_filter.mpr ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)⟩
  unfold Forced at hh
  choose c' a ha' using hh
  exact ⟨c',a,fun _ hx=> funext fun i=> ha' i _ hx⟩
def duplex (T:Pair P F) (p:Place F.K) (c:Bool) (x:ℂ):Space (Twin (Res p)) :=
  fun b=> (T (side c b)).residue p x
lemma side_pair (o c b:Bool):side o (side c b) = side (side o c) b:= by
  cases o <;> cases c <;> cases b <;> rfl
lemma opposite (c b:Bool):side c (!b) = !(side c b):= by
  cases c <;> cases b <;> rfl
lemma same_side (c b:Bool):side c (side c b) = b:= by
  cases c <;> cases b <;> rfl
lemma Straight.dual (ht:Straight T p o g) (h:Movable o U g) (hu:U ⊆ P)
    (he:E ⊆ U) (hi:U ⊆ T.common p P) (c:Bool) :
    ∃ ρ:Moves (Twin (Res p)), Reciprocal ρ ∧
      Aligns o E E (duplex T p c) (duplex T p (side o c)) g (ρ • ·):= by
  choose ρ hs hρ using fun b=> ht.affine h hu hi (side c b)
  refine ⟨ρ,?_,?_⟩
  · change (ρ false).slope * (ρ true).slope = 1
    rw [hs,hs,← red_mul (ht _).le (ht _).le,
      show side c true = !(side c false) from opposite c false,mult_pair T h hu,red_one]
  · intro x hx
    apply funext
    intro b
    have hy:= hρ b _ (hit_sub he hx)
    rw [side_pair] at hy
    exact hy
lemma Aligns.forces {ι:Type} [Fintype ι] {V:ι → Type}
    {X Y:ℂ → Space V} {σ:Space V → Space V} (h:Aligns o E E X Y g σ)
    (ha:A ⊆ E) (hne:A.Nonempty) (hc:Constant X A univ) :
    Forced o A E g Y:= by
  obtain ⟨y,hy⟩:= hne
  refine ⟨σ (X y),fun x hx=> ?_⟩
  exact (h _ (mem_filter.mpr ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)).trans
    (congrArg σ (funext fun i=> hc x (mem_filter.mp hx).1 y hy i (mem_univ _)))
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {h: Motion} {Z w H N r M: ℝ}
variable {m: ℕ}
structure Window (m:ℕ) (N Z w H M:ℝ):Prop where
  dim:2 ≤ m
  base:2048 ≤ Z
  far:Z^1024 ≤ w
  large:w^100 ≤ M
  size:M ≤ N
  reserve:M*Z^202 ≤ H
  dims:(m:ℝ)*2 ≤ Z/1024
  parts:(2:ℝ)^m ≤ Z/1024
  weight:(2:ℝ)*5^m ≤ Z
  powers:((2:ℝ)*5^m)^m ≤ Z
  ready:Adequate (2*m) (Z^1024) (w^100)
namespace Window
variable (a: Window m N Z w H M)
include a
lemma z1:1 ≤ Z:= by linarith [a.base]
lemma zp:0 < Z:= zero_lt_one.trans_le a.z1
lemma zpow {n:ℕ} (h:n ≤ 1024):Z^n ≤ w :=
  (pow_le_pow_right₀ a.z1 h).trans a.far
lemma zw:Z ≤ w:= (le_self_pow₀ a.z1 (by decide)).trans a.far
lemma w1:1 ≤ w:= a.z1.trans a.zw
lemma wp:0 < w:= zero_lt_one.trans_le a.w1
lemma mp:0 < M:= (pow_pos a.wp _).trans_le a.large
lemma np:0 < N:= a.mp.trans_le a.size
lemma fee:10 ≤ Z^1024 :=
  le_trans (by linarith [a.base]:10 ≤ Z) (le_self_pow₀ a.z1 (by decide))
lemma room:w^80 ≤ N :=
  (pow_le_pow_right₀ a.w1 (by decide)).trans (a.large.trans a.size)
lemma start:w^50 ≤ H :=
  (pow_le_pow_right₀ a.w1 (by decide)).trans (a.large.trans
    ((le_mul_of_one_le_right a.mp.le (one_le_pow₀ a.z1)).trans a.reserve))
lemma budget (h:r ≤ M*Z^2):r*Z^200 ≤ H:= by
  apply le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg a.zp.le _))
  rw [mul_assoc,← pow_add]
  exact a.reserve
lemma sufficient (h:r ≤ M):r*Z^200 ≤ H :=
  a.budget (h.trans (le_mul_of_one_le_right a.mp.le (one_le_pow₀ a.z1)))
lemma high (h:r ≤ w^210):r ≤ (w^100)^(2*m):= by
  rw [← pow_mul]
  exact h.trans (pow_le_pow_right₀ a.w1 (by have:= a.dim; omega))
lemma defects {ι:Type} [Fintype ι] (h:Fintype.card ι ≤ m) :
    (Fintype.card ι:ℝ)*2 ≤ Z/1024 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num:(0:ℝ) ≤ 2)).trans a.dims
lemma massFloor (hr:0 < r) (h:N/r*w^100 ≤ N*Z^500):w^100 ≤ r*Z^500:= by
  have hn:= a.np
  rw [div_mul_eq_mul_div,div_le_iff₀ hr,mul_assoc] at h
  rw [mul_comm r]
  exact le_of_mul_le_mul_left h hn
lemma thin (hr:0 < r) (h:w^100 ≤ r*Z^500):w^80 ≤ r:= by
  have hw:= a.wp
  apply le_of_mul_le_mul_right _ (pow_pos hw 20)
  rw [← pow_add]
  exact h.trans (mul_le_mul_of_nonneg_left ((a.zpow (by decide)).trans
    (le_self_pow₀ a.w1 (by decide))) hr.le)
end Window
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A B: Finset ℂ} {h: Motion} {Z w H r M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {b: Bool} {x y: ℂ}
variable {ι: Type} [Fintype ι] [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {c: ι → Bool} {m: ℕ}
structure Joint (U E:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K)
    (m:ℕ) (Z w H M:ℝ):Prop where
  window:Window m P.card Z w H M
  hu:U ⊆ P
  he:E ⊆ U
  nonempty:Nonempty ι
  dim:Fintype.card ι ≤ m
  floor : ∀ i, w^100 ≤ (prime (ps i):ℝ)
  diff:Function.Injective (fun i=> prime (ps i))
  top:2 ≤ Fintype.card ι → ∀ i, (prime (ps i):ℝ) ≤ w^200
  integ : ∀ i, U ⊆ (axes i).common (ps i) P
  single : ∀ i, Single E (axes i) (ps i) (w^100) (P.card*Z^500)
  proper : ∀ c J, J ≠ univ → Limited E (vec axes ps c) J (moduli (Fields ps) J) (P.card*Z^500)
namespace Joint
variable (a: Joint U E axes ps m Z w H M)
include a
lemma floor_mass (h:Top E (vec axes ps) P.card r):w^100 ≤ r*Z^500:= by
  obtain ⟨c,A,_,hc,heq⟩:= h.major
  obtain ⟨i⟩:= a.nonempty
  apply a.window.massFloor h.pos
  rw [← heq]
  exact a.single i (c i) _ ‹A ⊆ E› (fun x hx y hy=> hc x hx y hy i (mem_univ _))
lemma measures (h:Top E (vec axes ps) P.card r) (c:ι → Bool) :
    Measures E (vec axes ps c) P.card r (w^100) (Z^500):= by
  refine ⟨Nat.cast_le.mpr (card_le_card (a.he.trans a.hu)),h.full c,?_,a.proper c⟩
  intro i A ha hc
  exact a.single i (c i) _ ha (fun x hx y hy=> hc x hx y hy i (mem_singleton_self _))
set_option maxHeartbeats 1600000 in
lemma cover (h:Top E (vec axes ps) P.card r)
    (hb:r*Z^500 ≤ moduli (Fields ps) univ) (ht:r ≤ (w^100)^(2*m))
    (c d:ι → Bool) :
    Covered E (vec axes ps c) (vec axes ps d) P.card r (Z^200) w:= by
  have W:= a.window
  have hz:= W.zp
  have hs:Z^200*((2:ℝ)*5^m)^Fintype.card ι ≤ Z^300:= by
    calc
      _ ≤ Z^200*Z:= by
        refine mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ?_ a.dim).trans W.powers) (by positivity)
        exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
      _ = Z^201:= by ring
      _ ≤ _:= pow_le_pow_right₀ W.z1 (by decide)
  letI : ∀ i, Fintype (Fields ps i):= fun i=> Fintype.ofFinite _
  apply Family.cover (A:=Z^1024) (B:=Z^500) (Q:=Z^300) (d:=2*5^m) (b:=2*m)
  refine ⟨W.np,h.pos,by positivity,one_le_pow₀ W.z1,W.fee,pow_le_pow_right₀ W.z1 (by decide),
    W.w1,Nat.mul_le_mul_left 2 a.dim,W.zpow (by decide),?_,?_,hs,pow_le_pow_right₀ W.z1 (by decide),
    ?_,W.weight.trans (le_self_pow₀ W.z1 (by decide)),a.floor_mass h,hb,a.floor,a.diff,ht,?_,
    W.ready,a.measures h c,a.measures h d⟩
  · exact (pow_le_pow_right₀ (by norm_num:(1:ℝ) ≤ 2) a.dim).trans
      (W.parts.trans ((by linarith:Z/1024 ≤ Z).trans W.zw))
  · exact hs.trans_lt (pow_lt_pow_right₀ (by linarith [W.base]) (by decide))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) a.dim) (by norm_num)
  · intro hh i
    rw [← pow_mul]
    exact a.top hh i
end Joint
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A: Finset ℂ} {g h: Motion} {o: Bool} {Z w H R N r M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x y: ℂ}
variable {ι: Type} [Fintype ι] [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {c: ι → Bool} {m: ℕ}
lemma Window.count_vec (a:Window m N Z w H M) (h:Fintype.card ι ≤ m) :
    (Fintype.card (ι → Bool):ℝ) ≤ Z/1024:= by
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num:(1:ℝ) ≤ 2) h).trans a.parts
set_option maxHeartbeats 1600000 in
theorem Joint.step (a:Joint U E axes ps m Z w H M)
    (hR:0 ≤ R) (hm:R ≤ M) (hq:R ≤ moduli (Fields ps) univ)
    (ht:R ≤ (w^100)^(2*m))
    (h : ¬ ∀ c, Limited E (vec axes ps c) univ R (P.card*Z^500)) :
    Step P U E Z w H:= by
  let _ : ∀ i, Fintype (Fields ps i):= fun i=> Fintype.ofFinite _
  have W:= a.window
  have hz:= W.zp
  obtain ⟨r,hmax,hr⟩:= take_largest W.np (by positivity:0 < Z^500) hR h
  have hr':= (le_mul_of_one_le_right hmax.pos.le (one_le_pow₀ (n:=500) W.z1)).trans hr.le
  have ex:= split_exceptions a.hu a.he W.z1 W.far W.np.le (W.defects a.dim) a.integ a.single
  refine Top.step (F:=Fields ps) (τ:=ι → Bool) (S:=vec axes ps) (H:=H) (w:=w) hmax W.np a.he W.base W.start (W.sufficient (hr'.trans hm))
    (W.count_vec (ι:=ι) a.dim) ?_ ?_
  · intro i o
    have cov:= a.cover hmax (hr.le.trans hq) (hr'.trans ht) i (turn o i)
    refine ⟨_,(fun _=> True),_,cov.restrict _,ex o,fun g hg=> ?_⟩
    by_cases hs : ∀ j, Straight (axes j) (ps j) o g
    · obtain ⟨ρ,hρ⟩:= vec_affine hg a.hu a.he a.integ hs i
      exact .inr ⟨ρ,trivial,hρ⟩
    · exact .inl ⟨hg,hs⟩
  · exact fun i A ha hi _ o=> ⟨_,ex o,fun _ hg=> .inr (vec_target hg a.hu a.he a.integ ha hi)⟩
lemma Single.vec_unit (h : ∀ c, Limited E
    (vec (fun _:Unit=> T) (fun _=> p) c) univ R N):Single E T p R N:= by
  intro b A ha hh
  exact h (fun _=> b) A ha (fun x hx y hy _ _=> hh _ hx _ hy)
set_option maxHeartbeats 1600000 in
theorem single_step (a:Window m P.card Z w H M)
    (hu:U ⊆ P) (he:E ⊆ U) (hi:U ⊆ T.common p P)
    (hp:w^100 ≤ (prime p:ℝ)) (hs:Single E T p (w^100) (P.card*Z^500))
    (h : ¬ Single E T p (min (prime p:ℝ) (min (w^200) M)) (P.card*Z^500)) :
    Step P U E Z w H:= by
  have h' : Joint U E (fun _:Unit=> T) (fun _=> p) m Z w H M:= by
    refine ⟨a,hu,he,inferInstance,by simpa using (show 1 ≤ m by have:= a.dim; omega),
      fun _=> hp,fun _ _ _=> Subsingleton.elim ..,by simp,fun _=> hi,fun _=> hs,?_⟩
    intro c J hj D hd _
    have h0:J = ∅:= by
      by_contra h'
      obtain ⟨i,hi'⟩:= nonempty_iff_ne_empty.mpr h'
      exact hj (eq_univ_of_forall fun j=> Subsingleton.elim i j ▸ hi')
    rw [h0,moduli,prod_empty,mul_one]
    exact (Nat.cast_le.mpr (card_le_card (hd.trans (he.trans hu)))).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ a.z1))
  have hw:= a.wp
  have:= a.mp
  refine h'.step (R:=min (prime p:ℝ) (min (w^200) M)) (by positivity) ((min_le_right _ _).trans (min_le_right ..))
    ?_ ?_ (fun hv=> h (Single.vec_unit hv))
  · simpa [moduli,Fields,prime] using
      (min_le_left (prime p:ℝ) (min (w^200) M))
  · exact a.high ((min_le_right _ _).trans ((min_le_left _ _).trans
      (pow_le_pow_right₀ a.w1 (by decide))))
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A: Finset ℂ} {h: Motion} {Z w H r M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {x y: ℂ}
variable {ι: Type} [Fintype ι] [DecidableEq ι] {c: ι → Bool} {m: ℕ}
structure DoubleTest (U E:Finset ℂ) (T:Pair P F) (p:Place F.K)
    (m:ℕ) (Z w H M:ℝ):Prop where
  window:Window m P.card Z w H M
  hu:U ⊆ P
  he:E ⊆ U
  floor:w^100 ≤ (prime p:ℝ)
  top:(prime p:ℝ) ≤ w^200
  ceiling:(prime p:ℝ) ≤ M
  integ:U ⊆ T.common p P
  single:Single E T p (prime p) (P.card*Z^500)
namespace DoubleTest
variable (a: DoubleTest U E T p m Z w H M)
include a
lemma mass (h:Top E (duplex T p) P.card r):w^80 ≤ r:= by
  obtain ⟨c,A,ha,hc,heq⟩:= h.major
  apply a.window.thin h.pos
  apply a.window.massFloor h.pos
  rw [← heq]
  exact a.single.weaken a.floor le_rfl (side c false) A ha
    (fun x hx y hy=> hc x hx y hy false (mem_univ _))
lemma short (hr:r ≤ prime p*Z^2):r ≤ w^210:= by
  refine hr.trans ((mul_le_mul a.top (a.window.zpow (by decide)) (sq_nonneg Z)
    (pow_nonneg a.window.wp.le _)).trans ?_)
  rw [← pow_succ]
  exact pow_le_pow_right₀ a.window.w1 (by decide)
lemma sliced (hr:r ≤ prime p*Z^2) (c i:Bool) :
    Limited E (duplex T p c) (univ.erase i) r (P.card*Z^1024):= by
  intro D hd heq
  have h:= a.single (side c (!i)) D hd (fun x hx y hy=> heq x hx y hy (!i) (by cases i <;> simp))
  calc
    _ ≤ D.card * ((prime p:ℝ)*Z^2):= mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
    _ ≤ (P.card * Z^500)*Z^2:= by rw [← mul_assoc]; gcongr
    _ ≤ _:= by
      rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.window.z1 (by decide))
        (Nat.cast_nonneg _)
lemma bounds (h:Top E (duplex T p) P.card r) (hr:r ≤ prime p*Z^2) (c:Bool) :
    Bounds E (duplex T p c) P.card r (w^100) (Z^1024):= by
  refine ⟨Nat.cast_le.mpr (card_le_card (a.he.trans a.hu)),h.full c,?_,?_⟩
  · intro i D hd hd'
    exact a.single.weaken a.floor (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ a.window.z1 (by decide:500 ≤ 1024)) (Nat.cast_nonneg _))
      (side c i) D hd (fun x hx y hy=> hd' x hx y hy i (mem_singleton_self _))
  · intro i
    let _:= Fintype.ofFinite (Res p)
    apply (a.sliced hr c i).weaken (Subset.refl _) le_rfl
    have hz:= a.window.zp
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      ((one_le_pow₀ a.window.w1).trans a.floor)) (Nat.cast_nonneg _)
lemma cover (h:Top E (duplex T p) P.card r) (hr:r ≤ prime p*Z^2) (c d:Bool) :
    RestrictedCover E (duplex T p c) (duplex T p d) P.card r (Z^200) w Reciprocal:= by
  have W:= a.window; have hz:= W.zp
  let _:= Fintype.ofFinite (Res p)
  exact twin_cover W.np h.pos W.w1 W.fee (by positivity) (pow_le_pow_right₀ W.z1 (by decide))
    (W.ready 2 (by have:= W.dim; omega) _ h.pos (W.high (a.short hr)))
    a.floor (a.mass h) (hr.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ W.z1 (by decide)) (Nat.cast_nonneg _)))
    (a.bounds h hr c) (a.bounds h hr d) (a.sliced hr c)
end DoubleTest
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A: Finset ℂ} {g h: Motion} {o: Bool} {Z w H r M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool}
variable {ι: Type} [Fintype ι] [DecidableEq ι] {c: ι → Bool} {m: ℕ}
def Both (E:Finset ℂ) (T:Pair P F) (p:Place F.K) (Z:ℝ) :=
  ∀ c, Limited E (duplex T p c) univ (prime p*Z^2) P.card
lemma Both.sub (h:Both E T p Z) (ha:A ⊆ E):Both A T p Z:= by
  let _:= Fintype.ofFinite (Res p)
  exact fun c=> (h c).sub ha
set_option maxHeartbeats 1600000 in
theorem DoubleTest.step (a:DoubleTest U E T p m Z w H M) (h : ¬ Both E T p Z) :
    Step P U E Z w H:= by
  have W:= a.window
  have hz:= W.zp
  let _:= Fintype.ofFinite (Res p)
  have hbad : ¬ ∀ c, Limited E (duplex T p c) univ (prime p*Z^2) (P.card*(1:ℝ)):= by
    rw [mul_one]; exact h
  obtain ⟨r,hmax,hr⟩:= take_largest W.np zero_lt_one (by positivity) hbad
  rw [mul_one] at hr
  have hH:= W.budget (hr.le.trans (mul_le_mul_of_nonneg_right a.ceiling (sq_nonneg _)))
  have hi:(Fintype.card Bool:ℝ) ≤ Z/1024:= by
    rw [Fintype.card_bool,Nat.cast_ofNat]; linarith [W.base]
  let q:= fun o g=> Movable o U g ∧ ¬ Straight T p o g
  have hex (o):Exceptions o E P.card Z w (q o):= by
    have hs:= (a.single.weaken a.floor le_rfl).bin_size W.z1 W.far W.np.le
    exact ⟨Bool,inferInstance,(fun _=> Res p),(fun b=> (T b).residue p),
      (fun b=> (T (side o (!b))).residue p),hi,hs,(fun _=> hs _),
      fun _ hg=> tilt_force hg.1 a.hu a.he a.integ hg.2⟩
  refine hmax.step W.np a.he W.base W.start hH hi ?_ ?_
  · intro i o
    refine ⟨_,_,_,a.cover hmax hr.le i (side o i),hex o,fun g hg=> ?_⟩
    by_cases ht:Straight T p o g
    · exact .inr (ht.dual hg a.hu a.he a.integ i)
    · exact .inl ⟨hg,ht⟩
  · intro i A ha hc heq o
    refine ⟨_,hex o,fun g hg=> ?_⟩
    have hr':= hmax.pos
    by_cases ht:Straight T p o g
    · obtain ⟨ρ,_,hh⟩:= ht.dual hg a.hu a.he a.integ i
      exact .inr ⟨_,hh.forces ha (card_pos.mp (Nat.cast_pos.mp
        (heq.symm ▸ div_pos W.np hr'))) hc⟩
    · refine .inl ⟨⟨hg,ht⟩,?_⟩
      rw [heq]
      exact le_trans (div_mul_cancel₀ (P.card:ℝ) hr'.ne').symm.le
        (mul_le_mul_of_nonneg_left (a.short hr.le) (div_pos W.np hr').le)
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
variable {P E D A: Finset ℂ} {h: Motion} {Z w M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {m: ℕ} {i: ι}
-- Advance
def block (I:Finset ι) (ps:ι → Place F.K) (w M:ℝ):Finset ι :=
  I.filter fun i=> w^100 ≤ (prime (ps i):ℝ) ∧ (prime (ps i):ℝ) ≤ w^200 ∧
    (prime (ps i):ℝ) ≤ M
def prodP (ps:ι → Place F.K) (J:Finset ι):ℝ:= ∏ j ∈ J, (prime (ps j):ℝ)
def share (T:Pair P F) (p:Place F.K) (D:Finset ℂ) :=
  ∃ b, ∀ x ∈ D, ∀ y ∈ D, (T b).residue p x = (T b).residue p y
def JointCap (E:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K)
    (J:Finset ι) (M Z:ℝ) :=
  ∀ D ⊆ E, (∀ i ∈ J, share (axes i) (ps i) D) →
    (D.card:ℝ)*min (prodP ps J) M ≤ P.card*Z^500
def Many (E:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K)
    (I:Finset ι) (m:ℕ) (M Z:ℝ) :=
  ∀ J ⊆ I, J.card ≤ m → Set.InjOn (fun i=> prime (ps i)) ↑J → JointCap E axes ps J M Z
set_option maxHeartbeats 1600000 in
lemma JointCap.sub (h:JointCap E axes ps J M Z) (ha:A ⊆ E) :
    JointCap A axes ps J M Z :=
  fun D hd=> h D (hd.trans ha)
lemma Many.sub (h:Many E axes ps I m M Z) (ha:A ⊆ E) :
    Many A axes ps I m M Z :=
  fun J hj hc hi=> (h J hj hc hi).sub ha
lemma prodP_restrict (K:Finset J) :
    prodP ps (K.image Subtype.val) = moduli (Fields (fun i:J=> ps i)) K:= by
  unfold prodP
  rw [prod_image Subtype.val_injective.injOn]
  rfl
lemma prodP_all (ps:ι → Place F.K) (J:Finset ι) :
    prodP ps J = moduli (Fields (fun i:J=> ps i)) univ:= by
  have:= prodP_restrict (ps:=ps) (univ:Finset J)
  rw [← attach_eq_univ,attach_image_val] at this
  exact this
lemma joint_of_labels (h : ∀ c, Limited E
    (vec (fun i:J=> axes i) (fun i:J=> ps i) c) univ (min (prodP ps J) M)
      (P.card*Z^500)):JointCap E axes ps J M Z:= by
  intro D hd hs
  choose c hc using fun i:J=> hs i i.property
  exact h c D hd (fun x hx y hy i _=> hc i x hx y hy)
lemma share_of_labels {K:Finset J} {c:J → Bool}
    (h:Constant (vec (fun i:J=> axes i) (fun i:J=> ps i) c) D K) :
    ∀ i ∈ K.image Subtype.val, share (axes i) (ps i) D:= by
  intro i hi
  obtain ⟨j,hj,rfl⟩:= mem_image.mp hi
  exact ⟨c j,fun x hx y hy=> h x hx y hy j hj⟩
lemma jointCap_empty (ha:E ⊆ P) (hz:1 ≤ Z) :
    JointCap E axes ps ∅ M Z:= by
  intro D hd _
  have hq:min (prodP ps ∅) M ≤ 1:= by simp [prodP]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hq).trans
    ((Nat.cast_le.mpr (card_le_card (hd.trans ha))).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hz)))
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E D A: Finset ℂ} {h: Motion} {Z M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {x: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {m: ℕ} {i: ι}
lemma prime_product_pos (ps:ι → Place F.K) (J:Finset ι) :
    0 < prodP ps J:= by
  unfold prodP
  apply prod_pos
  intro j _
  let _:= Fintype.ofFinite (Res (ps j))
  exact Symmetry.prime_pos _
set_option maxHeartbeats 1600000 in
lemma proper_limits (hf : ¬ JointCap E axes ps J M Z)
    (h : ∀ K, K ⊂ J → JointCap E axes ps K M Z)
    (c:J → Bool) (D:Finset J) (hd:D ≠ univ) :
    Limited E (vec (fun i:J=> axes i) (fun i:J=> ps i) c) D
      (moduli (Fields (fun i:J=> ps i)) D) (P.card*Z^500):= by
  have hs:D.image Subtype.val ⊂ J:= by
    refine ssubset_iff_of_subset ?_ |>.mpr ?_
    · intro x hx
      obtain ⟨i,_,rfl⟩:= mem_image.mp hx
      exact i.property
    · obtain ⟨i,hi⟩:= not_forall.mp (fun hh=> hd (eq_univ_of_forall hh))
      refine ⟨i,i.property,?_⟩
      intro hx
      obtain ⟨j,hj,he⟩:= mem_image.mp hx
      exact hi ((Subtype.ext he:j = i) ▸ hj)
  have hh:= h _ hs
  rw [← prodP_restrict]
  have hp:prodP ps (D.image Subtype.val) ≤ M:= by
    by_contra! hb
    apply hf
    intro A ha hm
    have hq:= hh A ha (fun i hi=> hm i (hs.1 hi))
    rw [min_eq_right hb.le] at hq
    exact (mul_le_mul_of_nonneg_left (min_le_right _ M) (Nat.cast_nonneg _)).trans hq
  intro A ha hc
  simpa only [min_eq_left hp] using hh A ha (share_of_labels hc)
lemma many_fails (h : ¬ Many E axes ps I m M Z) :
    ∃ J ⊆ I, J.card ≤ m ∧ Set.InjOn (fun i=> prime (ps i)) ↑J ∧
      (¬ JointCap E axes ps J M Z) ∧ ∀ K, K ⊂ J → JointCap E axes ps K M Z:= by
  unfold Many at h
  push Not at h
  obtain ⟨J,hj,hc,hi,hf⟩:= h
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : ∀ K, K ⊂ J → JointCap E axes ps K M Z
    · exact ⟨J,hj,hc,hi,hf,h⟩
    push Not at h
    obtain ⟨K,hk,hh⟩:= h
    exact ih K hk (hk.1.trans hj) ((card_le_card hk.1).trans hc) (hi.mono hk.1) hh
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A: Finset ℂ} {h: Motion} {Z w H R M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {m: ℕ} {i: ι} {t: ℝ}
def Integral (U:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K) (I:Finset ι) :=
  ∀ i ∈ I, U ⊆ (axes i).common (ps i) P
def Prefix (E:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K) (I:Finset ι)
    (R Z:ℝ):= ∀ i ∈ I, Single E (axes i) (ps i) (min (prime (ps i):ℝ) R) (P.card*Z^500)
structure Passed (E:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K) (I:Finset ι)
    (m:ℕ) (M Z:ℝ):Prop where
  many:Many E axes ps I m M Z
  both : ∀ i ∈ I, Both E (axes i) (ps i) Z
lemma Passed.sub (h:Passed E axes ps I m M Z) (ha:A ⊆ E) :
    Passed A axes ps I m M Z :=
  ⟨h.many.sub ha,fun _ hi=> (h.both _ hi).sub ha⟩
lemma Prefix.sub (h:Prefix E axes ps I R Z) (ha:A ⊆ E) :
    Prefix A axes ps I R Z:= fun _ hi=> (h _ hi).sub ha
lemma Prefix.here (h:Prefix E axes ps I (w^100) Z) (hi:i ∈ block I ps w M) :
    Single E (axes i) (ps i) (w^100) (P.card*Z^500):= by
  obtain ⟨hi,hp,_⟩:= mem_filter.mp hi
  simpa only [min_eq_right hp] using h i hi
lemma Prefix.next (h:Prefix E axes ps I (min (w^200) M) Z) (hi:i ∈ block I ps w M) :
    Single E (axes i) (ps i) (prime (ps i)) (P.card*Z^500):= by
  obtain ⟨hi,_,hp,hm⟩:= mem_filter.mp hi
  simpa only [min_eq_left (le_min hp hm)] using h i hi
lemma Prefix.mono (h:Prefix E axes ps I R Z) (ht:t ≤ R) :
    Prefix E axes ps I t Z :=
  fun i hi=> (h i hi).weaken (min_le_min le_rfl ht) le_rfl
set_option maxHeartbeats 1600000 in
theorem many_step (a:Window m P.card Z w H M)
    (hu:U ⊆ P) (he:E ⊆ U) (hi:Integral U axes ps I)
    (hs:Prefix E axes ps I (w^100) Z)
    (h : ¬ Many E axes ps (block I ps w M) m M Z):Step P U E Z w H:= by
  obtain ⟨J,hj,hc,hd,hf,hp⟩:= many_fails h
  have hj' (i:J):= mem_filter.mp (hj i.property)
  have hn:J.Nonempty:= nonempty_iff_ne_empty.mpr (fun h0 =>
    hf (h0.symm ▸ jointCap_empty (he.trans hu) a.z1))
  have hJ:Joint U E (fun i:J=> axes i) (fun i:J=> ps i) m Z w H M :=
    ⟨a,hu,he,hn.to_subtype,by simpa using hc,fun i=> (hj' i).2.1,
      fun i j heq=> Subtype.ext (hd i.property j.property heq),
      fun _ i=> (hj' i).2.2.1,fun i=> hi i (hj' i).1,fun i=> hs.here (hj i.property),
      proper_limits hf hp⟩
  have hq:min (prodP ps J) M ≤ moduli (Fields (fun i:J=> ps i)) univ :=
    (min_le_left _ _).trans_eq (prodP_all ps J)
  have hm:= a.mp; have hq':= prime_product_pos ps J
  refine hJ.step (by positivity) (min_le_right ..) hq ?_ (fun h=> hf (joint_of_labels h))
  let _ : ∀ i:J, Fintype (Res (ps i)):= fun i=> Fintype.ofFinite _
  apply hq.trans
  apply moduli_le (one_le_pow₀ a.w1)
  · intro i
    rw [← pow_mul]
    exact (hj' i).2.2.1
  · simpa using hc
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D A: Finset ℂ} {h: Motion} {Z w H R M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {b: Bool} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {m: ℕ} {i: ι}
lemma advance_step (a:Window m P.card Z w H M)
    (hu:U ⊆ P) (he:E ⊆ U) (hi:Integral U axes ps I)
    (hs:Prefix E axes ps I (w^100) Z)
    (h : ¬ Prefix E axes ps I (min (w^200) M) Z):Step P U E Z w H:= by
  unfold Prefix at h
  push Not at h
  obtain ⟨i,hi',hf⟩:= h
  have hb:= hs i hi'
  by_cases hp:w^100 ≤ (prime (ps i):ℝ)
  · rw [min_eq_right hp] at hb
    exact single_step a hu he (hi i hi') hp hb hf
  · rw [min_eq_left (le_of_not_ge hp)] at hb
    exact (hf (hb.weaken (min_le_left ..) le_rfl)).elim
lemma pass_step (a:Window m P.card Z w H M)
    (hu:U ⊆ P) (he:E ⊆ U) (hi:Integral U axes ps I)
    (hs:Prefix E axes ps I (min (w^200) M) Z)
    (h : ¬ Passed E axes ps (block I ps w M) m M Z):Step P U E Z w H:= by
  by_cases hh:Many E axes ps (block I ps w M) m M Z
  · have h' : ¬ ∀ i ∈ block I ps w M, Both E (axes i) (ps i) Z:= fun hb=> h ⟨hh,hb⟩
    push Not at h'
    obtain ⟨i,hj,hf⟩:= h'
    obtain ⟨hi',hp,ht,hm⟩:= mem_filter.mp hj
    exact DoubleTest.step ⟨a,hu,he,hp,ht,hm,hi i hi',hs.next hj⟩ hf
  · exact many_step a hu he hi (hs.mono (le_min
      (pow_le_pow_right₀ a.w1 (by decide)) a.large)) hh
theorem advance (a:Window m P.card Z w H M)
    (hu:U ⊆ P) (he:E ⊆ U) (hi:Integral U axes ps I)
    (hs:Prefix E axes ps I (w^100) Z) :
    ∃ A, Reduced P U E A Z w H ∧ Prefix A axes ps I (min (w^200) M) Z ∧
      Passed A axes ps (block I ps w M) m M Z:= by
  apply finish_tests
  intro D hd hf
  by_cases hh:Prefix D axes ps I (min (w^200) M) Z
  · exact pass_step a hu (hd.trans he) hi hh (fun hh'=> hf ⟨hh,hh'⟩)
  exact advance_step a hu (hd.trans he) hi (hs.sub hd) hh
lemma start_prefix {J₀:ℝ} (h:Normalized P U I ps axes J₀) (he:E ⊆ U)
    (hz:1 ≤ Z) (hr:0 ≤ R) (hh:R ≤ J₀) :
    Prefix E axes ps I R Z:= by
  intro i hi b A ha hx
  rcases A.eq_empty_or_nonempty with h0|⟨x,hx'⟩
  · simp only [h0,card_empty,Nat.cast_zero,zero_mul]; positivity
  have h':= h.diffuse i hi b ((axes i b).residue (ps i) x)
  have hsub:A ⊆ U.filter (fun y=> (axes i b).residue (ps i) y =
      (axes i b).residue (ps i) x) :=
    fun y hy=> mem_filter.mpr ⟨he (ha hy),hx _ hy _ hx'⟩
  exact (mul_le_mul (Nat.cast_le.mpr (card_le_card hsub)) ((min_le_right ..).trans hh)
    (le_min (Nat.cast_nonneg _) hr) (Nat.cast_nonneg _)).trans
      (h'.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hz)))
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
variable {P E A: Finset ℂ} {h: Motion} {Z w H N M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {m: ℕ} {i: ι}
variable {u v: ℝ} {live: Finset ℝ}
-- BoxClasses
def Windows (m:ℕ) (N Z u H M:ℝ) :=
  Window m N Z u H M ∧ ∀ w, u ≤ w → w^100 ≤ M → Window m N Z w H M
set_option maxHeartbeats 1600000 in
lemma windows_exponent (m:ℕ) (hm:2 ≤ m) :
    ∃ a:ℕ, 1024 ≤ a ∧ ∀ Z N H M:ℝ,
      2048 ≤ Z → (m:ℝ)*2 ≤ Z/1024 → (2:ℝ)^m ≤ Z/1024 →
      (2:ℝ)*5^m ≤ Z → ((2:ℝ)*5^m)^m ≤ Z → (10:ℝ)^(2*(2*m)) ≤ Z →
      (Z^a)^100 ≤ M → M ≤ N → M*Z^202 ≤ H → Windows m N Z (Z^a) H M:= by
  obtain ⟨e,he⟩:= adequate_exponent (2*m)
  let a:= 1024*(e+1)
  have ha:1024 ≤ a:= by unfold a; omega
  refine ⟨a,ha,?_⟩
  intro Z N H M hz hd hparts hr hpow hf hl hs hH
  have hz' : 1 ≤ Z:= by linarith
  have hv:= le_self_pow₀ hz' (by decide:(1024:ℕ) ≠ 0)
  have hw (w:ℝ) (hw:Z^a ≤ w) (hb:w^100 ≤ M):Window m N Z w H M:= by
    have h1:= (one_le_pow₀ hz').trans hw
    refine ⟨hm,hz,(pow_le_pow_right₀ hz' ha).trans hw,hb,hs,hH,hd,hparts,hr,hpow,
      he _ _ (by linarith) ?_ (hf.trans hv) (by positivity) ?_⟩
    · push_cast; linarith
    · rw [← pow_mul]
      exact (pow_le_pow_right₀ hz' (by unfold a; omega)).trans
        (hw.trans (le_self_pow₀ h1 (by decide)))
  exact ⟨hw _ le_rfl hl,hw⟩
structure History (E:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K)
    (I:Finset ι) (m:ℕ) (M Z w:ℝ) (live:Finset ℝ):Prop where
  prefix_cap:Prefix E axes ps I (min (w^100) M) Z
  active : ∀ v ∈ live, 1 ≤ v ∧ Passed E axes ps (block I ps v M) m M Z
  pending : ∀ i ∈ I, (∀ v ∈ live, i ∉ block I ps v M) → min (w^100) M ≤ (prime (ps i):ℝ)
lemma History.next (h:History E axes ps I m M Z w live) (a:Window m P.card Z w H M)
    (ha:A ⊆ E) (hp:Prefix A axes ps I (min (w^200) M) Z)
    (hb:Passed A axes ps (block I ps w M) m M Z) :
    History A axes ps I m M Z (w^2) (insert w live):= by
  have he:(w^2)^100 = w^200:= by rw [← pow_mul]
  refine ⟨by rwa [he],?_,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨a.w1,hb⟩
    · exact ⟨(h.active v hv).1,(h.active v hv).2.sub ha⟩
  · intro i hi hh
    have hl:= h.pending i hi (fun v hv=> hh _ (mem_insert_of_mem hv))
    rw [min_eq_left a.large] at hl
    rw [he]
    by_contra! ht
    exact hh _ (mem_insert_self _ _) (mem_filter.mpr ⟨hi,hl,
      (lt_min_iff.mp ht).1.le,(lt_min_iff.mp ht).2.le⟩)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z w H M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {m: ℕ} {i: ι}
variable {v: ℝ} {k: ℕ} {live: Finset ℝ}
structure Piece where
  sideA:Finset ℂ
  rest:Finset ℂ
  mark:ℝ
  used:Finset ℝ
def Piece.meets (j:Piece) (x y:ℂ):= x ∈ j.sideA ∧ y ∈ j.rest
structure SectionOK (U:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K)
    (I:Finset ι) (m k:ℕ) (M Z H:ℝ) (j:Piece):Prop where
  sub:j.rest ⊆ U
  side:j.sideA ⊆ j.rest
  count:j.used.card ≤ k
  done:History j.rest axes ps I m M Z j.mark j.used
  loss:j.mark^100 < M → Window m P.card Z j.mark H M ∧
    ∀ {C o G}, Board P U C Z j.mark H o G →
      ∑ g ∈ G, num o j.sideA j.sideA g ^ 2 ≤ 4 * Local.scale P C/Z
structure Sections (U E:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K)
    (I:Finset ι) (m k:ℕ) (M Z H:ℝ) (S:Finset Piece):Prop where
  valid : ∀ j ∈ S, SectionOK U axes ps I m k M Z H j
  cover : ∀ x ∈ E, ∀ y ∈ E, ∃ j ∈ S, j.meets x y ∨ j.meets y x
lemma Sections.cons {S:Finset Piece} (h:Sections U A axes ps I m k M Z H S)
    (he:E ⊆ U) (hr:Reduced P U E A Z w H) (a:Window m P.card Z w H M)
    (hk:live.card ≤ k) (hd:History E axes ps I m M Z w live) :
    Sections U E axes ps I m k M Z H (insert ⟨E \ A,E,w,live⟩ S):= by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨he,sdiff_subset,hk,hd,fun _=> ⟨a,fun v=> hr.saving he v⟩⟩
    exact h.valid _ hj
  · intro x hx y hy
    by_cases h₁:x ∈ A
    · by_cases h₂:y ∈ A
      · obtain ⟨j,hj,hh⟩:= h.cover x h₁ y h₂
        exact ⟨j,mem_insert_of_mem hj,hh⟩
      exact ⟨_,mem_insert_self _ _,.inr ⟨mem_sdiff.mpr ⟨hy,h₂⟩,hx⟩⟩
    exact ⟨_,mem_insert_self _ _,.inl ⟨mem_sdiff.mpr ⟨hx,h₁⟩,hy⟩⟩
lemma Sections.finish (he:E ⊆ U) (hw:M ≤ w^100)
    (hk:live.card ≤ k) (hd:History E axes ps I m M Z w live) :
    Sections U E axes ps I m k M Z H {⟨E,E,w,live⟩}:= by
  constructor
  · intro j hj
    obtain rfl:= mem_singleton.mp hj
    exact ⟨he,Subset.refl _,hk,hd,fun h=> (hw.not_gt h).elim⟩
  · exact fun _ hx _ hy=> ⟨_,mem_singleton_self _,.inl ⟨hx,hy⟩⟩
def Complete (E:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K)
    (I:Finset ι) (m k:ℕ) (M Z:ℝ) :=
  Prefix E axes ps I M Z ∧ ∃ live:Finset ℝ, live.card ≤ k ∧
    (∀ v ∈ live, 1 ≤ v ∧ Passed E axes ps (block I ps v M) m M Z) ∧
    ∀ i ∈ I, (prime (ps i):ℝ) < M → ∃ v ∈ live, i ∈ block I ps v M
lemma History.finish (h:History E axes ps I m M Z w live)
    (hw:M ≤ w^100) (hk:live.card ≤ k):Complete E axes ps I m k M Z:= by
  refine ⟨by simpa only [min_eq_right hw] using h.prefix_cap,live,hk,h.active,?_⟩
  intro i hi hp
  by_contra! h'
  have hl:= h.pending _ hi h'
  rw [min_eq_right hw] at hl
  exact hp.not_ge hl
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E A B: Finset ℂ} {h: Motion} {Z w H M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {m: ℕ} {i: ι}
variable {u v: ℝ} {k l: ℕ} {live: Finset ℝ}
set_option maxHeartbeats 1600000 in
theorem run_windows (a:Windows m P.card Z u H M) (hu:U ⊆ P)
    (hi:Integral U axes ps I) (he:E ⊆ U) (hd:History E axes ps I m M Z w live)
    (hw:u ≤ w) (hk:live.card+l ≤ k) (hl:M ≤ (w^100)^(2^l)) :
    ∃ S B, S.card ≤ l+1 ∧ Sections U E axes ps I m k M Z H S ∧
      B ⊆ E ∧ Complete B axes ps I m k M Z ∧
      ∀ v:ℝ, 0 ≤ v → M ≤ v^100 → Reduced P U E B Z v H:= by
  induction l generalizing E live w with
  | zero =>
    simp only [pow_zero,pow_one] at hl
    rw [Nat.add_zero] at hk
    exact ⟨_,E,by simp,Sections.finish he hl hk hd,Subset.refl _,
      hd.finish hl hk,fun _ _ _=> .refl⟩
  | succ l ih =>
    have hk' : live.card ≤ k:= by omega
    by_cases hf:M ≤ w^100
    · exact ⟨_,E,by simp,Sections.finish he hf hk' hd,Subset.refl _,
        hd.finish hf hk',fun _ _ _=> .refl⟩
    have W:= a.2 w hw (le_of_not_ge hf)
    have hp:= hd.prefix_cap
    rw [min_eq_left W.large] at hp
    obtain ⟨A,hr,hp',hpass⟩:= advance W hu he hi hp
    have hl' : M ≤ ((w^2)^100)^(2^l):= by
      rw [← pow_mul,← pow_mul]
      rw [← pow_mul,pow_succ] at hl
      convert hl using 2
      ring
    have hi' : (insert w live).card+l ≤ k:= by
      have:= card_insert_le w live; omega
    obtain ⟨S,B,hS,hsec,hbe,hfin,hred⟩:= ih (hr.1.trans he)
      (hd.next W hr.1 hp' hpass) (hw.trans (le_self_pow₀ W.w1 (by decide))) hi' hl'
    refine ⟨_,B,(card_insert_le _ S).trans (Nat.add_le_add_right hS 1),
      hsec.cons he hr W hk' hd,hbe.trans hr.1,hfin,?_⟩
    intro v hv hc
    have hv' : w ≤ v:= (pow_le_pow_iff_left₀ W.wp.le hv (by decide:100 ≠ 0)).mp
      (W.large.trans hc)
    exact (hr.raise W.far hv').trans (hred v hv hc)
theorem large_classes {J₀:ℝ} (a:Windows m P.card Z u H M)
    (h:Normalized P U I ps axes J₀) (hs:u^100 ≤ J₀)
    (hp : ∀ i ∈ I, u^100 ≤ (prime (ps i):ℝ)) (hk:M ≤ (u^100)^(2^k)) :
    ∃ S B, S.card ≤ k+1 ∧ Sections U U axes ps I m k M Z H S ∧
      B ⊆ U ∧ Complete B axes ps I m k M Z ∧
      ∀ v:ℝ, 0 ≤ v → M ≤ v^100 → Reduced P U U B Z v H:= by
  have hh:History U axes ps I m M Z u ∅:= by
    refine ⟨?_,by simp,fun i hi _=> (min_le_left ..).trans (hp i hi)⟩
    rw [min_eq_left a.1.large]
    exact start_prefix h (Subset.refl _) a.1.z1 (pow_nonneg a.1.wp.le _) hs
  exact run_windows a h.sub h.bounded (Subset.refl _) hh le_rfl (by simp) hk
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
lemma logs_divisors (h : ∀ p ∈ S, Nat.Prime p) (n:ℕ) :
    ∑ p ∈ S with p ∣ n+1, log (p:ℝ) ≤ log ((n:ℝ)+1):= by
  have hs:S.filter (fun p=> p ∣ n+1) ⊆ (n+1).primeFactors:= by
    intro p hp
    obtain ⟨hp,hd⟩:= mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h _ hp,hd,by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · exact fun p hp _=> log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
  · have h' : ∀ p ∈ (n+1).primeFactors, 0 < (p:ℝ) :=
      fun p hp=> by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    rw [← log_prod (fun p hp=> (h' p hp).ne')]
    apply log_le_log (prod_pos h')
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (n+1))
lemma count_logs (h : ∀ p ∈ S, Nat.Prime p) (n:ℕ) :
    ∑ p ∈ S, (↑(n/p):ℝ) * log p ≤ (n:ℝ)*log n:= by
  calc
    _ = ∑ p ∈ S, ∑ a ∈ range n, if p ∣ a+1 then log p else 0:= by
      refine sum_congr rfl fun p _=> ?_
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
    _ ≤ ∑ _ ∈ range n, log (n:ℝ):= by
      rw [sum_comm]
      refine sum_le_sum fun a ha=> ?_
      rw [← sum_filter]
      exact (logs_divisors h a).trans (log_le_log (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ha)))
    _ = _:= by simp
lemma division_half (hp:0 < p) (hn:p ≤ n) :
    (n:ℝ)*(p:ℝ)⁻¹ ≤ 2*(↑(n/p):ℝ):= by
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hp':= Nat.div_pos hn hp
  have hh:n < p*(n/p)+p:= by
    have hv:= Nat.div_add_mod n p
    have:= Nat.mod_lt n hp
    omega
  have hu:p ≤ p*(n/p):= Nat.le_mul_of_pos_right p hp'
  have h:n ≤ 2*(n/p)*p:= by rw [mul_assoc,mul_comm (n/p)]; omega
  exact_mod_cast h
set_option maxHeartbeats 1600000 in
theorem interval_reciprocal (h : ∀ p ∈ S, Nat.Prime p) (ht:1 ≤ t)
    (hs : ∀ p ∈ S, t ≤ (p:ℝ) ∧ (p:ℝ) ≤ t^2) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 4:= by
  rcases S.eq_empty_or_nonempty with h0|⟨p,hp⟩
  · simp [h0]
  have hp':= h p hp
  have ht' : 1 < t:= by
    by_contra! h'
    have hh:= le_antisymm h' ht
    have hq:= (hs p hp).2
    rw [hh,one_pow] at hq
    exact hp'.one_lt.not_ge (by exact_mod_cast hq)
  let n:= ⌊t^2⌋₊
  have hn (q) (hq:q ∈ S):q ≤ n:= Nat.le_floor (hs q hq).2
  have hn' : (0:ℝ) < n:= Nat.cast_pos.mpr (hp'.pos.trans_le (hn p hp))
  have hl:= Real.log_pos ht'
  apply le_of_mul_le_mul_left _ (mul_pos hn' hl)
  rw [mul_sum]
  have hu (p) (hp:p ∈ S) :
      n*log t*(p:ℝ)⁻¹ ≤ 2*((↑(n/p):ℝ)*log p):= by
    rw [mul_right_comm,← mul_assoc]
    exact mul_le_mul (division_half (h p hp).pos (hn _ hp))
      (log_le_log (by positivity) (hs p hp).1) hl.le (by positivity)
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum]
  have hu:= log_le_log hn' (Nat.floor_le (sq_nonneg t))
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
def freeIndices (I:Finset ι) (f:ι → ℕ) (J:Finset ι) :=
  I.filter fun i=> f i ∉ J.image f
lemma increment (h:J ⊆ I) (hi:Set.InjOn f ↑J) {i:ι}
    (h' : i ∈ freeIndices I f J) :
    insert i J ⊆ I ∧ Set.InjOn f ↑(insert i J) ∧ i ∉ J:= by
  obtain ⟨hi',hn⟩:= mem_filter.mp h'
  have he:i ∉ J:= fun hh=> hn (mem_image_of_mem f hh)
  refine ⟨insert_subset hi' h,?_,he⟩
  rw [coe_insert,Set.injOn_insert he]
  exact ⟨hi,by rw [← coe_image]; exact hn⟩
set_option maxHeartbeats 1600000 in
lemma grow_bound (g:Finset ι → ℝ) (hK:0 ≤ X) (hN:0 ≤ N)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i ≤ W)
    (hb : ∀ J ⊆ I, Set.InjOn f ↑J → J.card = m → g J ≤ N*∏ j ∈ J, w j)
    (hg : ∀ J ⊆ I, Set.InjOn f ↑J → J.card < m →
      g J * X ≤ ∑ i ∈ freeIndices I f J, g (insert i J))
    (hj:J ⊆ I) (hi:Set.InjOn f ↑J) (hk:J.card + k = m) :
    g J * X^k ≤ (N * ∏ j ∈ J, w j) * W^k:= by
  have hW:= (sum_nonneg hw).trans hs
  induction k generalizing J with
  | zero =>
    simp only [Nat.add_zero] at hk
    simpa only [pow_zero,mul_one] using hb J hj hi hk
  | succ k ih =>
    have hn:= prod_nonneg fun i (h:i ∈ J)=> hw i (hj h)
    have h₀:= hg J hj hi (by omega)
    rw [pow_succ',← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h₀ (pow_nonneg hK k)).trans ?_
    rw [sum_mul]
    have h₁ (i) (h:i ∈ freeIndices I f J) :
        g (insert i J)*X^k ≤ N * (∏ j ∈ J, w j) * W^k * w i:= by
      obtain ⟨h1,h2,h3⟩:= increment hj hi h
      refine (ih h1 h2 (by rw [card_insert_of_notMem h3]; omega)).trans_eq ?_
      rw [prod_insert h3]; ring
    refine (sum_le_sum h₁).trans ?_
    rw [← mul_sum,pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i h _=> hw i h)).trans hs) (by positivity)
def Multiplicity (I:Finset ι) (f:ι → ℕ) (d:ℝ) :=
  ∀ p, ((I.filter fun i=> f i = p).card:ℝ) ≤ d
lemma Multiplicity.sub (h:Multiplicity I f d) (hj:J ⊆ I) :
    Multiplicity J f d:= fun p =>
  (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hj))).trans (h p)
lemma Multiplicity.count (h:Multiplicity I f d) (S:Finset ℕ) :
    ((I.filter fun i=> f i ∈ S).card:ℝ) ≤ S.card*d:= by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p _=> h p
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {d t N W X: ℝ} {m p: ℕ}
variable {ι α: Type*} [DecidableEq ι] {I J: Finset ι} {A: Finset α} {f: ι → ℕ} {w: ι → ℝ} {q: α → ι → Prop}
def part (A:Finset α) (q:α → ι → Prop) (J:Finset ι) :=
  A.filter fun x=> ∀ i ∈ J, q x i
lemma left_over (hd:0 ≤ d) (hm:Multiplicity I f d) (hj:J.card < m)
    (h:X + m*d ≤ ((I.filter fun i=> q x i).card:ℝ)) :
    X ≤ (((freeIndices I f J).filter fun i=> q x i).card:ℝ):= by
  let T:= I.filter fun i=> q x i
  have hb:= hm.count (J.image f)
  have hh:= hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_image_le.trans hj.le)) hd)
  have hs:T ⊆ ((freeIndices I f J).filter fun i=> q x i) ∪
      I.filter fun i=> f i ∈ J.image f:= by
    intro i hi
    obtain ⟨hi,hq⟩:= mem_filter.mp hi
    by_cases he:f i ∈ J.image f
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he⟩,hq⟩)
  have hu:= Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le ..))
  rw [Nat.cast_add] at hu
  unfold T at hu
  linarith
set_option maxHeartbeats 1600000 in
theorem moment_bound (hK:0 ≤ X) (hN:0 ≤ N) (hd:0 ≤ d)
    (hm:Multiplicity I f d) (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i ≤ W)
    (hb : ∀ J ⊆ I, Set.InjOn f ↑J → J.card = m →
      ((part A q J).card:ℝ) ≤ N*∏ j ∈ J, w j)
    (hg : ∀ x ∈ A, X + m*d ≤ ((I.filter fun i=> q x i).card:ℝ)) :
    A.card*X^m ≤ N * W^m:= by
  let g:= fun J=> ((part A q J).card:ℝ)
  have hg' (J) (_:J ⊆ I) (_:Set.InjOn f ↑J) (hj:J.card < m) :
      g J * X ≤ ∑ i ∈ freeIndices I f J, g (insert i J):= by
    unfold g
    rw [← nsmul_eq_mul,← sum_const]
    have h1 (x) (hx:x ∈ part A q J):= left_over hd hm hj (hg x (mem_filter.mp hx).1)
    refine (sum_le_sum h1).trans ?_
    rw [Spatial.swap_counts]
    refine sum_le_sum fun i _=> Nat.cast_le.mpr (card_le_card ?_)
    intro x hx
    obtain ⟨hx,hq⟩:= mem_filter.mp hx
    obtain ⟨ha,ha'⟩:= mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,by simpa using And.intro hq ha'⟩
  have hh:= grow_bound g hK hN hw hs hb hg' (empty_subset _) (by simp) (Nat.zero_add m)
  simpa [g,part] using hh
lemma Multiplicity.weight (hm:Multiplicity I f d) (hd:0 ≤ d)
    (ht:1 ≤ t) (hf : ∀ i ∈ I, Nat.Prime (f i))
    (h : ∀ i ∈ I, t ≤ (f i:ℝ) ∧ (f i:ℝ) ≤ t^2) :
    ∑ i ∈ I, (f i:ℝ)⁻¹ ≤ 4*d:= by
  have hq : ∑ p ∈ I.image f, (p:ℝ)⁻¹ ≤ 4:= by
    apply interval_reciprocal _ ht
    · rintro p hp
      obtain ⟨i,hi,rfl⟩:= mem_image.mp hp
      exact h i hi
    · rintro p hp
      obtain ⟨i,hi,rfl⟩:= mem_image.mp hp
      exact hf i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq hd)
  rw [← sum_fiberwise_of_maps_to (fun i hi=> mem_image_of_mem f hi),sum_mul]
  refine sum_le_sum fun p _=> ?_
  calc
    _ = (I.filter fun i=> f i = p).card*(p:ℝ)⁻¹:= by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi=> by rw [(mem_filter.mp hi).2]
    _ ≤ _:= by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm p) (by positivity)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E D A: Finset ℂ} {h: Motion} {Z R: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {i: ι} {t: ℝ}
variable {s: Segment} {D: Finset Segment}
lemma card_cover {α β:Type*} {D:Finset α} {I:Finset β} (q:α → β → Prop)
    (h : ∀ x ∈ D, ∃ i ∈ I, q x i) :
    (D.card:ℝ) ≤ ∑ i ∈ I, ((D.filter fun x=> q x i).card:ℝ):= by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_cover q (p:=fun _=> 1) (fun _=> zero_le_one) h
def relates (T:Pair P F) (p:Place F.K) (s:Segment) (b:Bool) :=
  (T b).residue p s.1 = (T b).residue p s.2
def touched (axes:ι → Pair P F) (ps:ι → Place F.K) (s:Segment) (i:ι) :=
  ∃ b, relates (axes i) (ps i) s b
def twice (axes:ι → Pair P F) (ps:ι → Place F.K) (s:Segment) (i:ι) :=
  ∀ b, relates (axes i) (ps i) s b
lemma pairs_count (hd:D ⊆ E ×ˢ E) (he:E ⊆ P) (hr:0 ≤ R)
    (h : ∀ A ⊆ D, (∀ x ∈ A, ∀ y ∈ A, x.1 = y.1) → ((A.image Prod.snd).card:ℝ) ≤ R) :
    (D.card:ℝ) ≤ P.card * R:= by
  refine Spatial.count_by (f:=Prod.fst) (I:=P)
    (fun x hx=> he (mem_product.mp (hd hx)).1) le_rfl hr ?_
  intro A ha hc
  have inj:Set.InjOn Prod.snd ↑A:= fun x hx y hy heq =>
    Prod.ext (hc _ hx _ hy) heq
  simpa only [card_image_of_injOn inj] using h _ ha hc
lemma snd_sub (hd:D ⊆ E ×ˢ E):D.image Prod.snd ⊆ E :=
  image_subset_iff.mpr fun s hs=> (mem_product.mp (hd hs)).2
lemma snd_same (hd : ∀ s ∈ D, relates T p s b)
    (hh : ∀ x ∈ D, ∀ y ∈ D, x.1 = y.1) :
    ∀ x ∈ D.image Prod.snd, ∀ y ∈ D.image Prod.snd, (T b).residue p x = (T b).residue p y:= by
  intro x hx y hy
  obtain ⟨s,hs,rfl⟩:= mem_image.mp hx
  obtain ⟨t,ht,rfl⟩:= mem_image.mp hy
  exact (hd s hs).symm.trans ((congrArg ((T b).residue p) (hh _ hs _ ht)).trans (hd t ht))
lemma Both.count (h:Both E T p Z) (hd:D ⊆ E ×ˢ E) (he:E ⊆ P)
    (hz:0 < Z) (hh : ∀ s ∈ D, ∀ b, relates T p s b) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/Z^2*(prime p:ℝ)⁻¹:= by
  have hp:0 < (prime p:ℝ):= Nat.cast_pos.mpr (natPrime _).pos
  rw [show (P.card:ℝ)^2/Z^2*(prime p:ℝ)⁻¹ =
    P.card*(P.card/((prime p:ℝ)*Z^2)) by field_simp]
  refine pairs_count hd he (by positivity) ?_
  intro A ha hc
  apply (le_div_iff₀ (by positivity:0 < (prime p:ℝ)*Z^2)).mpr
  apply h false _ (snd_sub (ha.trans hd))
  exact fun x hx y hy b _=> snd_same (fun s hs=> hh s (ha hs) (side false b)) hc x hx y hy
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E D A B: Finset ℂ} {h: Motion} {Z M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {x: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {m: ℕ} {i: ι}
variable {s: Segment} {D: Finset Segment} {d X: ℝ} {k: ℕ} {v: ℝ}
lemma by_options {α β:Type*} {D:Finset α} {I:Finset β} (q:α → β → Prop)
    (h : ∀ x ∈ D, ∃ i ∈ I, q x i)
    (hc : ∀ i ∈ I, ∀ A ⊆ D, (∀ x ∈ A, q x i) → (A.card:ℝ) ≤ X) :
    (D.card:ℝ) ≤ I.card*X:= by
  rw [← nsmul_eq_mul,← sum_const]
  exact (card_cover q h).trans (sum_le_sum fun i hi =>
    hc i hi _ (filter_subset _ _) (fun _ h'=> (mem_filter.mp h').2))
set_option maxHeartbeats 50000 in
set_option maxHeartbeats 1600000 in
lemma JointCap.count (h:JointCap E axes ps J M Z) (hd:D ⊆ E ×ˢ E)
    (he:E ⊆ P) (hq:prodP ps J ≤ M)
    (hh : ∀ s ∈ D, ∀ i ∈ J, touched axes ps s i) :
    (D.card:ℝ) ≤ (2:ℝ)^J.card * ((P.card:ℝ)^2*Z^500/prodP ps J):= by
  let q:= fun (s:Segment) (c:J → Bool) =>
    ∀ i:J, relates (axes i) (ps i) s (c i)
  have h1 (s) (hs:s ∈ D) : ∃ c ∈ univ, q s c:= by
    choose c hc using fun i:J=> hh s hs i i.property
    exact ⟨c,mem_univ _,hc⟩
  have hp:= prime_product_pos ps J
  have hc (c:J → Bool) (_:c ∈ univ) (B:Finset Segment) (hb:B ⊆ D) (hB : ∀ s ∈ B, q s c) :
      (B.card:ℝ) ≤ (P.card:ℝ)^2*Z^500/prodP ps J:= by
    rw [show (P.card:ℝ)^2*Z^500/prodP ps J = P.card*(P.card*Z^500/prodP ps J) by ring]
    refine pairs_count (hb.trans hd) he (by positivity) ?_
    intro A ha hm
    have hs:= snd_sub (ha.trans (hb.trans hd))
    apply (le_div_iff₀ hp).mpr
    rw [← min_eq_left hq]
    refine h _ hs ?_
    intro i hi
    exact ⟨c ⟨i,hi⟩,snd_same (fun s hs=> hB _ (ha hs) ⟨i,hi⟩) hm⟩
  simpa [Fintype.card_fun] using by_options q h1 hc
lemma block_weight (h:Multiplicity I (fun i=> prime (ps i)) d) (hd:0 ≤ d)
    (hv:1 ≤ v) :
    ∑ i ∈ block I ps v M, (prime (ps i):ℝ)⁻¹ ≤ 4*d:= by
  apply (h.sub (filter_subset _ _)).weight hd (one_le_pow₀ hv (n:=100)) (fun _ _=> natPrime _)
  intro i hi
  obtain ⟨_,hp,ht,_⟩:= mem_filter.mp hi
  rw [← pow_mul]
  exact ⟨hp,ht⟩
lemma block_product (hj:J ⊆ block I ps v M) (hk:(v^200)^J.card ≤ M) :
    prodP ps J ≤ M:= by
  refine le_trans ?_ hk
  rw [← prod_const]
  exact prod_le_prod (fun _ _=> Nat.cast_nonneg _) fun _ hi=> (mem_filter.mp (hj hi)).2.2.1
lemma block_single (hj:J ⊆ block I ps v M) (hk:J.card = 1) :
    prodP ps J ≤ M:= by
  obtain ⟨i,rfl⟩:= card_eq_one.mp hk
  rw [prodP,prod_singleton]
  exact (mem_filter.mp (hj (mem_singleton_self i))).2.2.2
lemma many_hits (h:Many E axes ps (block I ps v M) m M Z) (he:E ⊆ P)
    (hd:0 ≤ d) (hm:Multiplicity I (fun i=> prime (ps i)) d) (hv:1 ≤ v)
    (hx:0 ≤ X) (hk:k ≤ m) (hl:k = 1 ∨ (v^200)^k ≤ M)
    (hD:D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, X+k*d ≤ (((block I ps v M).filter (touched axes ps s)).card:ℝ)) :
    D.card*X^k ≤ (2:ℝ)^k*((P.card:ℝ)^2*Z^500)*(4*d)^k:= by
  refine moment_bound hx (by positivity) hd (hm.sub (filter_subset _ _))
    (fun _ _=> by positivity) (block_weight hm hd hv) ?_ h'
  intro J hj hh hc
  have hq:prodP ps J ≤ M:= by
    rcases hl with hl|hl
    · exact block_single hj (hc.trans hl)
    · exact block_product hj (by rwa [hc])
  have h₁:= (h J hj (hc.le.trans hk) hh).count ((filter_subset _ _).trans hD)
    he hq (fun s hs=> (mem_filter.mp hs).2)
  rw [hc] at h₁
  rw [prod_inv_distrib,← div_eq_mul_inv,mul_div_assoc (2^k)]
  exact h₁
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
variable {P E D: Finset ℂ} {h: Motion} {Z M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {i: ι} {t: ℝ}
variable {s: Segment} {D: Finset Segment} {d X: ℝ} {k l: ℕ} {v: ℝ}
-- ShortSubsets
def hitsAt (axes:ι → Pair P F) (ps:ι → Place F.K) (J:Finset ι) (s:Segment) :=
  J.filter (touched axes ps s)
structure Quotas (k:ℕ) (t d Z:ℝ):Prop where
  base:8 ≤ t
  places:0 ≤ d
  small:d ≤ t
  power:1 ≤ k
  dim:2*(k:ℝ) ≤ t
  fee:t ≤ Z
  room:Z^501 ≤ t^k
namespace Quotas
variable (a: Quotas k t d Z)
include a
lemma t1:1 ≤ t:= by linarith [a.base]
lemma z1:1 ≤ Z:= a.t1.trans a.fee
lemma zp:0 < Z:= zero_lt_one.trans_le a.z1
lemma tp:0 < t:= zero_lt_one.trans_le a.t1
lemma mul_cost:8*d ≤ t^2 :=
  (mul_le_mul a.base a.small a.places a.tp.le).trans_eq (sq _).symm
set_option maxHeartbeats 1600000 in
lemma hit_cost (h:Many E axes ps (block I ps v M) (2*k) M Z) (he:E ⊆ P)
    (hm:Multiplicity I (fun i=> prime (ps i)) d) (hv:1 ≤ v)
    (hx:1 ≤ X) (hk:l ≤ 2*k) (hl:l = 1 ∨ (v^200)^l ≤ M) (hr:Z^501 ≤ X^l)
    (hD:D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, t^2*X+l*d ≤ ((hitsAt axes ps (block I ps v M) s).card:ℝ)) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/Z:= by
  have ht:= a.tp; have hz:= a.zp
  have hh:= many_hits h he a.places hm hv (by positivity:0 ≤ t^2*X) hk hl hD h'
  have h0:= a.mul_cost
  have h1:D.card * ((t^2)^l * Z^501) ≤ (P.card:ℝ)^2*Z^500*(t^2)^l:= by
    calc
      _ ≤ D.card*(t^2*X)^l:= by rw [mul_pow]; gcongr
      _ ≤ (2:ℝ)^l*((P.card:ℝ)^2*Z^500)*(4*d)^l:= hh
      _ = (P.card:ℝ)^2*Z^500*(8*d)^l:= by
        rw [mul_comm (2^l),mul_assoc,← mul_pow,show (2:ℝ)*(4*d) = 8*d by ring]
      _ ≤ _:= by have:= a.places; gcongr
  rw [le_div_iff₀ hz]
  apply le_of_mul_le_mul_right _ (by positivity:0 < Z^500*(t^2)^l)
  calc
    _ = D.card * ((t^2)^l * Z^501):= by ring
    _ ≤ _:= h1.trans_eq (by ring)
set_option maxHeartbeats 1600000 in
lemma total (h:Many E axes ps (block I ps v M) (2*k) M Z) (he:E ⊆ P)
    (hm:Multiplicity I (fun i=> prime (ps i)) d) (hv:1 ≤ v)
    (hD:D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, Z^510 < ((hitsAt axes ps (block I ps v M) s).card:ℝ)) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/Z:= by
  refine a.hit_cost h he hm hv (one_le_pow₀ (n:=501) a.z1)
    (by have:= a.power; omega) (.inl rfl) (by rw [pow_one]) hD (fun s hs=> ?_)
  refine le_trans ?_ (h' s hs).le
  rw [Nat.cast_one,one_mul]
  have hz:= a.z1
  have hx:t^2*Z^501 ≤ Z^503 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.tp.le a.fee 2) (by positivity)).trans_eq
      (pow_add Z 2 501).symm
  have hy:= (a.small.trans a.fee).trans (le_self_pow₀ hz (by decide:503 ≠ 0))
  calc
    _ ≤ Z^503 + Z^503:= add_le_add hx hy
    _ ≤ Z^504:= by
      rw [← two_mul,pow_succ Z 503,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [a.base,a.fee]) (by positivity)
    _ ≤ _:= pow_le_pow_right₀ hz (by decide)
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
variable {P E D A: Finset ℂ} {h: Motion} {Z M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {i: ι} {t: ℝ}
variable {s: Segment} {D: Finset Segment} {d: ℝ} {k: ℕ} {v: ℝ}
namespace Quotas
variable (a: Quotas k t d Z)
include a
lemma few (h:Many E axes ps (block I ps v M) (2*k) M Z) (he:E ⊆ P)
    (hm:Multiplicity I (fun i=> prime (ps i)) d) (hv:1 ≤ v)
    (hl:(v^200)^k ≤ M) (hD:D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, t^4 < ((hitsAt axes ps (block I ps v M) s).card:ℝ)) :
    (D.card:ℝ) ≤ (P.card:ℝ)^2/Z:= by
  refine a.hit_cost h he hm hv a.t1 (by omega) (.inr hl) a.room hD
    (fun s hs=> le_trans ?_ (h' s hs).le)
  have ht:= a.tp
  have hh:k*d ≤ t^2:= by
    rw [sq]
    exact mul_le_mul (by linarith [a.dim,(Nat.cast_nonneg k:(0:ℝ) ≤ k)])
      a.small a.places ht.le
  calc
    _ ≤ t^3 + t^3:= add_le_add (pow_succ t 2).symm.le
      (hh.trans (pow_le_pow_right₀ a.t1 (by decide)))
    _ ≤ _:= by
      rw [← two_mul,pow_succ t 3,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [a.base]) (by positivity)
lemma no_double (h : ∀ i ∈ block I ps v M, Both E (axes i) (ps i) Z) (he:E ⊆ P)
    (hm:Multiplicity I (fun i=> prime (ps i)) d) (hv:1 ≤ v)
    (hD:D ⊆ E ×ˢ E) (h' : ∀ s ∈ D, ∃ i ∈ block I ps v M, twice axes ps s i) :
    (D.card:ℝ) ≤ 4*(P.card:ℝ)^2/Z:= by
  have hz:= a.zp
  refine (card_cover (twice axes ps) h').trans ?_
  have hh i (hi:i ∈ block I ps v M) :=
    (h i hi).count (D:=D.filter fun s=> twice axes ps s i)
      ((filter_subset _ _).trans hD) he hz (fun _ hs=> (mem_filter.mp hs).2)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  have hg:= (block_weight (M:=M) hm a.places hv).trans
    (mul_le_mul_of_nonneg_left (a.small.trans a.fee) (by norm_num))
  exact (mul_le_mul_of_nonneg_left hg (by positivity :
    0 ≤ (P.card:ℝ)^2/Z^2)).trans_eq (by field_simp)
end Quotas
def QuietAt (axes:ι → Pair P F) (ps:ι → Place F.K) (J:Finset ι) (k:ℕ)
    (M Z t v:ℝ) (s:Segment) :=
  (∀ i ∈ J, ¬ twice axes ps s i) ∧
  ((hitsAt axes ps J s).card:ℝ) ≤ Z^510 ∧
  ((v^200)^k ≤ M → ((hitsAt axes ps J s).card:ℝ) ≤ t^4)
lemma card_or {α:Type*} {D:Finset α} (p q:α → Prop)
    (h : ∀ s ∈ D, p s ∨ q s) {x y:ℝ}
    (h₁ : ∀ A ⊆ D, (∀ s ∈ A, p s) → (A.card:ℝ) ≤ x)
    (h₂ : ∀ A ⊆ D, (∀ s ∈ A, q s) → (A.card:ℝ) ≤ y) :
    (D.card:ℝ) ≤ x+y:= by
  have hh:(D.card:ℝ) = ((D.filter p).card:ℝ) + (D.filter (fun s=> ¬p s)).card:= by
    rw [← Nat.cast_add,card_filter_add_card_filter_not]
  rw [hh]
  exact add_le_add (h₁ _ (filter_subset ..) fun _ hs=> (mem_filter.mp hs).2)
    (h₂ _ (filter_subset ..) fun _ hs=> (h _ (mem_filter.mp hs).1).resolve_left (mem_filter.mp hs).2)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E D A B: Finset ℂ} {h: Motion} {Z M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {i: ι} {t: ℝ}
variable {s z: Segment} {D: Finset Segment} {d: ℝ} {k: ℕ} {v: ℝ}
variable {live: Finset ℝ}
def Quiet (axes:ι → Pair P F) (ps:ι → Place F.K) (I:Finset ι) (k:ℕ)
    (M Z t:ℝ) (live:Finset ℝ) (s:Segment) :=
  ∀ v ∈ live, QuietAt axes ps (block I ps v M) k M Z t v s
set_option maxHeartbeats 1600000 in
lemma Quotas.failures (a:Quotas k t d Z)
    (h:Passed E axes ps (block I ps v M) (2*k) M Z) (he:E ⊆ P)
    (hm:Multiplicity I (fun i=> prime (ps i)) d) (hv:1 ≤ v)
    (hD:D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, ¬ QuietAt axes ps (block I ps v M) k M Z t v s) :
    (D.card:ℝ) ≤ 6*(P.card:ℝ)^2/Z:= by
  let J:= block I ps v M
  let p:= fun s=> ∃ i ∈ J, twice axes ps s i
  let q:= fun s=> Z^510 < ((hitsAt axes ps J s).card:ℝ)
  let u:= fun s=> (v^200)^k ≤ M ∧ t^4 < ((hitsAt axes ps J s).card:ℝ)
  have hc (s) (hs:s ∈ D):p s ∨ q s ∨ u s:= by
    by_contra! hh
    apply h' s hs
    exact ⟨fun i hi ht=> hh.1 ⟨i,hi,ht⟩,le_of_not_gt hh.2.1,
      fun hv=> le_of_not_gt fun ht=> hh.2.2 ⟨hv,ht⟩⟩
  rw [show 6*(P.card:ℝ)^2/Z = 4*(P.card:ℝ)^2/Z +
    ((P.card:ℝ)^2/Z+(P.card:ℝ)^2/Z) by ring]
  refine card_or p (fun s=> q s ∨ u s) hc (fun _ hb =>
    a.no_double h.both he hm hv (hb.trans hD)) ?_
  intro B hb hh
  refine card_or q u hh (fun _ hb'=> a.total h.many he hm hv
    (hb'.trans (hb.trans hD))) ?_
  intro A ha hA
  rcases A.eq_empty_or_nonempty with h0|⟨z,hz⟩
  · have:= a.zp; rw [h0,card_empty,Nat.cast_zero]; positivity
  exact a.few h.many he hm hv (hA _ hz).1 (ha.trans (hb.trans hD)) (fun s hs=> (hA s hs).2)
theorem Quotas.exclude (a:Quotas k t d Z) (he:E ⊆ P)
    (hm:Multiplicity I (fun i=> prime (ps i)) d)
    (hh : ∀ v ∈ live, 1 ≤ v ∧ Passed E axes ps (block I ps v M) (2*k) M Z)
    (hD:D ⊆ E ×ˢ E)
    (h' : ∀ s ∈ D, ¬ Quiet axes ps I k M Z t live s) :
    (D.card:ℝ) ≤ live.card * (6*(P.card:ℝ)^2/Z):= by
  refine by_options (fun s v=> ¬ QuietAt axes ps (block I ps v M) k M Z t v s) ?_
    (fun v hv _ hd=> a.failures (hh _ hv).2 he hm (hh _ hv).1 (hd.trans hD))
  intro s hs
  have hh:= h' s hs
  unfold Quiet at hh
  push Not at hh
  exact hh
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U: Finset ℂ} {g h: Motion} {o: Bool} {Z H M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {b: Bool}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {m: ℕ} {i: ι} {t: ℝ}
variable {d: ℝ} {k l: ℕ} {v: ℝ}
variable {j: Piece}
lemma Multiplicity.select {f:ι → ℕ} (h:Multiplicity I f d) (hd:0 ≤ d)
    (hm:m*d < (I.card:ℝ)) :
    ∃ J ⊆ I, J.card = m ∧ Set.InjOn f ↑J:= by
  have hh:= h.count (I.image f)
  have hf:I.filter (fun i=> f i ∈ I.image f) = I :=
    filter_true_of_mem fun i hi=> mem_image_of_mem f hi
  rw [hf] at hh
  have hm' : m ≤ (I.image f).card:= by
    by_contra! h'
    exact hm.not_ge (hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h'.le) hd))
  obtain ⟨K,hK,hc⟩:= exists_subset_card_eq hm'
  have hs:Set.SurjOn f ↑I ↑K:= by
    unfold Set.SurjOn; rw [← coe_image]; exact hK
  obtain ⟨J,hj,hi,he⟩:= exists_subset_injOn_image_eq_of_surjOn _ _ hs
  exact ⟨J,hj,by rw [← card_image_of_injOn hi,he,hc],hi⟩
structure Selected (P U:Finset ℂ) (j:Piece) (M Z:ℝ) (o:Bool) (g:Motion):Prop where
  motion:Movable o U g
  many:P.card*Z^500 < num o j.rest j.rest g * min (j.mark^100) M
structure Frame (U:Finset ℂ) (axes:ι → Pair P F) (ps:ι → Place F.K)
    (I:Finset ι) (k l:ℕ) (M Z H t d:ℝ) (j:Piece):Prop where
  quotas:Quotas k t d Z
  places:Multiplicity I (fun i=> prime (ps i)) d
  sub:U ⊆ P
  integral:Integral U axes ps I
  piece:SectionOK U axes ps I (2*k) l M Z H j
  depth:(l:ℝ) ≤ t
def tilts (axes:ι → Pair P F) (ps:ι → Place F.K) (J:Finset ι)
    (o:Bool) (g:Motion) :=
  J.filter fun i=> ¬ Straight (axes i) (ps i) o g
namespace Frame
variable (a: Frame U axes ps I k l M Z H t d j)
include a
lemma fixed (h:Selected P U j M Z o g) (hi:i ∈ I)
    (ht : ¬ Straight (axes i) (ps i) o g) :
    share (axes i) (ps i) (hit o j.rest j.rest g):= by
  obtain ⟨b,⟨_,hb⟩,_⟩:= tilt_force h.motion a.sub a.piece.sub (a.integral i hi) ht
  exact ⟨b,fun _ hx _ hy=> (hb _ hx).trans (hb _ hy).symm⟩
lemma active (h:Selected P U j M Z o g) (hi:i ∈ I)
    (ht : ¬ Straight (axes i) (ps i) o g) :
    ∃ v ∈ j.used, i ∈ block I ps v M:= by
  by_contra! hv
  have hs:= a.piece.done.prefix_cap i hi
  obtain ⟨b,hb⟩:= a.fixed h hi ht
  rw [min_eq_right (a.piece.done.pending i hi hv)] at hs
  exact h.many.not_ge (hs b _ (filter_subset ..) hb)
set_option maxHeartbeats 1600000 in
lemma few_tilts (h:Selected P U j M Z o g) (hv:v ∈ j.used)
    (hl:M ≤ (v^200)^k) :
    ((tilts axes ps (block I ps v M) o g).card:ℝ) ≤ (2*k:ℕ)*d:= by
  by_contra! hh
  have he:tilts axes ps (block I ps v M) o g ⊆ I :=
    (filter_subset ..).trans (filter_subset ..)
  obtain ⟨J,hj,hc,hi⟩:= (a.places.sub he).select a.quotas.places hh
  obtain ⟨hv',hpass⟩:= a.piece.done.active _ hv
  have hJ:J ⊆ block I ps v M:= hj.trans (filter_subset ..)
  have hp:M ≤ prodP ps J:= by
    have he' : (v^200)^k = (v^100)^J.card:= by
      rw [hc,← pow_mul,← pow_mul]; ring_nf
    refine hl.trans (he'.le.trans ?_)
    rw [← prod_const]
    exact prod_le_prod (fun _ _=> by positivity) (fun i h'=> (mem_filter.mp (hJ h')).2.1)
  have hm:= hpass.many J hJ hc.le hi (hit o j.rest j.rest g) (filter_subset ..)
    fun i h'=> a.fixed h (he (hj h')) (mem_filter.mp (hj h')).2
  rw [min_eq_right hp] at hm
  exact h.many.not_ge ((mul_le_mul_of_nonneg_left (min_le_right ..) (num_nn ..)).trans hm)
end Frame
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U: Finset ℂ} {g h: Motion} {o: Bool} {Z H M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {b: Bool}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {i: ι} {t: ℝ}
variable {s: Segment} {d: ℝ} {k l: ℕ} {v: ℝ}
variable {live: Finset ℝ}
variable {j: Piece}
namespace Frame
variable (a: Frame U axes ps I k l M Z H t d j)
include a
lemma used:(j.used.card:ℝ) ≤ t :=
  (Nat.cast_le.mpr a.piece.count).trans a.depth
lemma hits (h:Selected P U j M Z o g) (hi:i ∈ I)
    (ht : ¬ Straight (axes i) (ps i) o g)
    (hs:s ∈ hit o j.rest j.rest g ×ˢ hit o j.rest j.rest g) :
    touched axes ps s i:= by
  obtain ⟨b,hb⟩:= a.fixed h hi ht
  exact ⟨b,hb _ (mem_product.mp hs).1 _ (mem_product.mp hs).2⟩
lemma few_here (h:Selected P U j M Z o g)
    (hs:s ∈ hit o j.rest j.rest g ×ˢ hit o j.rest j.rest g)
    (hq:Quiet axes ps I k M Z t j.used s) (hv:v ∈ j.used) :
    ((tilts axes ps (block I ps v M) o g).card:ℝ) ≤ t^4:= by
  rcases le_total ((v^200)^k) M with hl|hl
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((hq v hv).2.2 hl)
    intro i hi
    obtain ⟨hi,ht⟩:= mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,a.hits h (mem_filter.mp hi).1 ht hs⟩
  · refine (a.few_tilts h hv hl).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul a.quotas.dim a.quotas.small a.quotas.places a.quotas.tp.le).trans
      ((sq t).symm.le.trans (pow_le_pow_right₀ a.quotas.t1 (by decide)))
lemma few (h:Selected P U j M Z o g)
    (hs:s ∈ hit o j.rest j.rest g ×ˢ hit o j.rest j.rest g)
    (hq:Quiet axes ps I k M Z t j.used s) :
    ((tilts axes ps I o g).card:ℝ) ≤ t^5:= by
  have hh : ∀ i ∈ tilts axes ps I o g, ∃ v ∈ j.used,
      i ∈ tilts axes ps (block I ps v M) o g:= by
    intro i hi
    obtain ⟨hi,ht⟩:= mem_filter.mp hi
    obtain ⟨v,hv,hb⟩:= a.active h hi ht
    exact ⟨v,hv,mem_filter.mpr ⟨hb,ht⟩⟩
  rw [pow_succ' t 4]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a.used (by positivity:0 ≤ t^4))
  apply by_options (fun i v=> i ∈ tilts axes ps (block I ps v M) o g) hh
  exact fun _ hv _ _ he=> (Nat.cast_le.mpr (card_le_card (fun _ h'=> he _ h'))).trans
    (a.few_here h hs hq hv)
end Frame
def support (axes:ι → Pair P F) (ps:ι → Place F.K) (I:Finset ι)
    (M:ℝ) (live:Finset ℝ) (s:Segment) :=
  live.biUnion fun v=> hitsAt axes ps (block I ps v M) s
namespace Frame
variable (a: Frame U axes ps I k l M Z H t d j)
include a
lemma positions (hq:Quiet axes ps I k M Z t j.used s) :
    ((support axes ps I M j.used s).card:ℝ) ≤ Z^511:= by
  rw [pow_succ' Z 510]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (a.used.trans a.quotas.fee)
    (by positivity:0 ≤ Z^510))
  rw [← nsmul_eq_mul,← sum_const]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun v hv=> (hq v hv).2.1
lemma supported (h:Selected P U j M Z o g)
    (hs:s ∈ hit o j.rest j.rest g ×ˢ hit o j.rest j.rest g) :
    tilts axes ps I o g ⊆ support axes ps I M j.used s:= by
  intro i hi
  obtain ⟨hi,ht⟩:= mem_filter.mp hi
  obtain ⟨v,hv,hb⟩:= a.active h hi ht
  exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hb,a.hits h hi ht hs⟩⟩
end Frame
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P E: Finset ℂ} {h: Motion} {o: Bool}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {T: Pair P F} {b: Bool}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {i: ι}
variable {s z: Segment}
lemma all_sub (he:E ⊆ P) {z:Comparison} (hz:z ∈ all E):z ∈ all P :=
  mem_comparisons.mpr ⟨offDiag_mono he (mem_comparisons.mp hz).1,
    offDiag_mono he (mem_comparisons.mp hz).2.1,(mem_comparisons.mp hz).2.2⟩
lemma no_twice (hi:E ⊆ T.common p P) (hs:s ∈ E.offDiag)
    (hr:relates T p s b) (hh : ¬ ∀ c, relates T p s c) :
    val p ((T (!b)).delta s) = 1 ∧ val p ((T b).delta s) = T.product p s:= by
  have hd : ¬ relates T p s (!b):= by
    intro h'
    exact hh (fun c=> by cases c <;> cases b <;> first | exact h' | exact hr)
  have hu:= (Pair.within hi (!b)).unit (mem_offDiag.mp hs).1 (mem_offDiag.mp hs).2.1 hd
  exact ⟨hu,by rw [T.both p b s,hu,mul_one]⟩
set_option maxHeartbeats 1600000 in
lemma swap_places (hi:E ⊆ T.common p P) (he:E ⊆ P) (h:(s,z) ∈ all E)
    (h₁ : ¬ ∀ b, relates T p s b) (h₂ : ¬ ∀ b, relates T p z b)
    (ht : ¬ Straight T p o (move o (s,z))) (b:Bool) :
    val p ((T (side o (!b))).delta z) = val p ((T b).delta s):= by
  have hg:Movable o E (move o (s,z)):= by
    refine ⟨unit_move o h,?_⟩
    rw [num_self,Spatial.mass]
    exact_mod_cast freq_two o h
  obtain ⟨c,⟨_,hc⟩,_,hd⟩:= tilt_force hg he (Subset.refl _) hi ht
  have hs:relates T p s c :=
    (hc _ (fst_mem o h)).trans (hc _ (snd_mem o h)).symm
  have hz:relates T p z (side o (!c)):= by
    have h':= (hd _ (fst_mem o h)).trans (hd _ (snd_mem o h)).symm
    rw [send_fst,send_snd o h] at h'
    exact h'
  have hh:= no_twice hi (mem_comparisons.mp h).1 hs h₁
  have hh':= no_twice hi (mem_comparisons.mp h).2.1 hz h₂
  by_cases hb:b = c
  · subst b
    exact hh'.2.trans ((T.product_eq p (all_sub he h)).symm.trans hh.2.symm)
  · have heq:b = !c:= by cases b <;> cases c <;> simp_all only [Bool.not_false,Bool.not_true,
        not_true_eq_false] <;> rfl
    rw [heq,opposite o (!c)]
    exact hh'.1.trans hh.1.symm
lemma straight_places (h:(s,z) ∈ all P) (ht:Straight T p o (move o (s,z))) (b:Bool) :
    val p ((T (side o b)).delta z) = val p ((T b).delta s):= by
  have hv:val p (mult T o (move o (s,z)) b) = 1:= ht b
  unfold mult at hv
  rw [Axis.moved (T b) (T (side o b)) h,map_mul,hv,one_mul]
def allocation (axes:ι → Pair P F) (ps:ι → Place F.K) (I:Finset ι) (s:Segment) :=
  fun i:I=> fun b:Bool=> val (ps i) ((axes i b).delta s)
def pattern (axes:ι → Pair P F) (ps:ι → Place F.K) (I:Finset ι) (s:Segment)
    (o:Bool) (J:Finset ι) :=
  fun i:I=> fun b:Bool =>
    allocation axes ps I s i (if i.val ∈ J then !(side o b) else side o b)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U: Finset ℂ} {h: Motion} {o: Bool} {Z H M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {b: Bool}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {i: ι} {t: ℝ}
variable {s z: Segment} {d: ℝ} {k l: ℕ} {v: ℝ}
variable {j: Piece}
namespace Frame
variable (a: Frame U axes ps I k l M Z H t d j)
include a
set_option maxHeartbeats 1600000 in
lemma swap_pattern (h:Selected P U j M Z o (move o (s,z)))
    (hs:(s,z) ∈ all j.rest)
    (hq:Quiet axes ps I k M Z t j.used s) (hq' : Quiet axes ps I k M Z t j.used z) :
    allocation axes ps I z = pattern axes ps I s o (tilts axes ps I o (move o (s,z))):= by
  have hp:= a.piece.sub.trans a.sub
  funext i b
  unfold pattern
  by_cases hi:i.val ∈ tilts axes ps I o (move o (s,z))
  · rw [if_pos hi]
    obtain ⟨hi,ht⟩:= mem_filter.mp hi
    obtain ⟨v,hv,hb⟩:= a.active h hi ht
    have he:= swap_places (a.piece.sub.trans (a.integral _ hi)) hp hs
      ((hq _ hv).1 _ hb) ((hq' _ hv).1 _ hb) ht (!(side o b))
    rw [Bool.not_not,same_side] at he
    exact he
  · rw [if_neg hi]
    have ht:Straight (axes i) (ps i) o (move o (s,z)) :=
      Classical.byContradiction fun ht=> hi (mem_filter.mpr ⟨i.property,ht⟩)
    have he:= straight_places (all_sub hp hs) ht (side o b)
    rw [same_side] at he
    exact he
lemma locate (h:Selected P U j M Z o (move o (s,z)))
    (hs:(s,z) ∈ all j.rest)
    (hq:Quiet axes ps I k M Z t j.used s) (hq' : Quiet axes ps I k M Z t j.used z) :
    ∃ J ⊆ support axes ps I M j.used s, (J.card:ℝ) ≤ t^5 ∧
      allocation axes ps I z = pattern axes ps I s o J:= by
  have hh:s ∈ hit o j.rest j.rest (move o (s,z)) ×ˢ hit o j.rest j.rest (move o (s,z)) :=
    mem_product.mpr ⟨fst_mem o hs,snd_mem o hs⟩
  exact ⟨_,a.supported h hh,a.few h hh hq,a.swap_pattern h hs hq hq'⟩
end Frame
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U: Finset ℂ} {h: Motion} {o: Bool} {Z H R N M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I J K: Finset ι} {i: ι} {t: ℝ}
variable {s z: Segment} {d: ℝ} {k l: ℕ}
variable {live: Finset ℝ}
variable {j: Piece}
def shortLists {α:Type*} [DecidableEq α] (S:Finset α) (R:ℝ) :=
  (range (⌊R⌋₊+1)).biUnion fun i=> powersetCard i S
lemma mem_shortLists {α:Type*} [DecidableEq α] {K S:Finset α}
    (hs:K ⊆ S) (hr:(K.card:ℝ) ≤ R):K ∈ shortLists S R :=
  mem_biUnion.mpr ⟨K.card,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr)),
    mem_powersetCard.mpr ⟨hs,rfl⟩⟩
lemma card_shortLists {α:Type*} [DecidableEq α] {S:Finset α}
    (h1:1 ≤ N) (hs:(S.card:ℝ) ≤ N) (R:ℝ) :
    ((shortLists S R).card:ℝ) ≤ (⌊R⌋₊+1:ℕ)*N^⌊R⌋₊:= by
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
def patternSet (axes:ι → Pair P F) (ps:ι → Place F.K) (I:Finset ι)
    (M t:ℝ) (live:Finset ℝ) (s:Segment) :=
  (univ ×ˢ shortLists (support axes ps I M live s) (t^5)).image
    (fun q:Bool × Finset ι=> pattern axes ps I s q.1 q.2)
def listBound (t Z:ℝ):= 2 * ((⌊t^5⌋₊+1:ℕ):ℝ) * (Z^511)^⌊t^5⌋₊
lemma listBound_nn (ht:0 ≤ Z) (t:ℝ):0 ≤ listBound t Z:= by unfold listBound; positivity
namespace Frame
variable (a: Frame U axes ps I k l M Z H t d j)
include a
lemma list_count (hq:Quiet axes ps I k M Z t j.used s) :
    ((patternSet axes ps I M t j.used s).card:ℝ) ≤ listBound t Z:= by
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  unfold listBound
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (card_shortLists (one_le_pow₀ a.quotas.z1)
    (a.positions hq) _) (by norm_num)
lemma in_list (h:Selected P U j M Z o (move o (s,z)))
    (hs:(s,z) ∈ all j.rest)
    (hq:Quiet axes ps I k M Z t j.used s) (hq' : Quiet axes ps I k M Z t j.used z) :
    allocation axes ps I z ∈ patternSet axes ps I M t j.used s:= by
  obtain ⟨J,hJ,hm,he⟩:= a.locate h hs hq hq'
  exact mem_image.mpr ⟨(o,J),mem_product.mpr ⟨mem_univ _,mem_shortLists hJ hm⟩,he.symm⟩
end Frame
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
variable {P U: Finset ℂ} {g h: Motion} {o: Bool} {C Z H M: ℝ}
variable {T: Finset Comparison} {j: Piece} {a: Comparison}
-- LargeOrders
def InGroup (j:Piece) (s:Segment):= s.1 ∈ j.sideA ∧ s.2 ∈ j.rest
def FirstIn (j:Piece) (T:Finset Comparison) :=
  ∀ a ∈ T, InGroup j a.1 ∧ InGroup j a.2
lemma compare_energy (ht:T ⊆ all U) (hu:U ⊆ P) (hs:SparseCount C)
    (hc:1 ≤ C) (o:Bool) :
    ∑ g ∈ T.image (move o), num o U U g ^ 2 ≤ 32 * Local.scale P C:= by
  have hp:0 ≤ C:= zero_le_one.trans hc
  have hh:(↑(#(All U)):ℝ) ≤ ↑(energy P) :=
    Nat.cast_le.mpr (card_le_card (comparisons_mono (offDiag_mono hu) _))
  have hh':= hh.trans (hs.energy_le hp P)
  simp only [num_self]
  refine (Spatial.spin_sum o ht).trans ?_
  exact (mul_le_mul_of_nonneg_left hh' (by norm_num:(0:ℝ) ≤ 2)).trans_eq
    (by unfold Local.scale; ring)
set_option maxHeartbeats 1600000 in
lemma group_sum (ht:T ⊆ all U) (he:j.rest ⊆ U) (hf:FirstIn j T) (o:Bool) :
    (T.card:ℝ) ≤ ∑ g ∈ T.image (move o), num o j.sideA j.sideA g * num o U U g:= by
  have hi (g):Set.InjOn (fun x:Comparison=> x.1) (↑(fiber o T g):Set Comparison):= by
    intro a ha b hb h
    obtain ⟨ha,ea⟩:= mem_fiber.mp ha
    obtain ⟨hb,eb⟩:= mem_fiber.mp hb
    exact move_ext o (ht ha) (ht hb) (ea.trans eb.symm) (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hh (g):(fiber o T g).image Prod.fst ⊆ hit o j.sideA j.sideA g ×ˢ hit o U U g:= by
    intro s hs
    obtain ⟨a,ha,rfl⟩:= mem_image.mp hs
    obtain ⟨ha',rfl⟩:= mem_fiber.mp ha
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩:= hf _ ha'
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,by rw [send_fst]; exact h₃⟩,
      mem_filter.mpr ⟨he h₂,by rw [send_snd o (ht ha')]; exact he h₄⟩⟩
  rw [card_eq_sum_card_fiberwise (f:=move o) (t:=T.image (move o))
    (fun _ ha=> mem_image_of_mem _ ha),Nat.cast_sum]
  refine sum_le_sum fun g _=> ?_
  have hv:= card_le_card (hh g)
  rw [card_image_of_injOn (hi g),card_product] at hv
  unfold num
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr hv
structure Traffic (P U:Finset ℂ) (C H M Z:ℝ):Prop where
  sparse:SparseCount C
  base:1 ≤ C
  sub:U ⊆ P
  z:1024 ≤ Z
  positive:0 < M
  big:2 ≤ H
  full:P.card*Z^501 ≤ H*M
namespace Traffic
variable (tr: Traffic P U C H M Z)
include tr
lemma zp:0 < Z:= by linarith [tr.z]
lemma z1:1 ≤ Z:= by linarith [tr.z]
lemma scale_nn:0 ≤ Local.scale P C:= by
  unfold Local.scale
  have:= tr.base
  have:= log_scale_nonneg P.card
  positivity
lemma large_enough (h:H ≤ num o U U g) (h₁:M ≤ j.mark^100 ∨
      (Z^1024 ≤ j.mark ∧ P.card/j.mark^40 ≤ num o U U g)) :
    P.card*Z^501 ≤ num o U U g * min (j.mark^100) M:= by
  rw [mul_min_of_nonneg _ _ (num_nn ..)]
  have hh:= tr.full.trans (mul_le_mul_of_nonneg_right h tr.positive.le)
  refine le_min ?_ hh
  rcases h₁ with h₁|⟨hw,hg⟩
  · exact hh.trans (mul_le_mul_of_nonneg_left h₁ (num_nn ..))
  have hw':= (one_le_pow₀ tr.z1).trans hw
  have hn:= (div_le_iff₀ (by positivity:0 < j.mark^40)).mp hg
  have hz:= tr.zp
  have hf:Z^501 ≤ j.mark^60:= (pow_le_pow_right₀ tr.z1 (by decide)).trans
    (hw.trans (le_self_pow₀ hw' (by decide)))
  exact (mul_le_mul hn hf (by positivity) (mul_nonneg (num_nn ..) (by positivity))).trans_eq
    (by rw [mul_assoc,← pow_add])
end Traffic
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U: Finset ℂ} {g h: Motion} {G: Finset Motion} {o: Bool} {C Z H M: ℝ}
variable {j: Piece}
namespace Traffic
variable (tr: Traffic P U C H M Z)
include tr
set_option maxHeartbeats 1600000 in
lemma tiny (hm:Movable o U g) (h : ¬ Selected P U j M Z o g)
    (hs:j.sideA ⊆ j.rest) (he:j.rest ⊆ U)
    (h₀:P.card*Z^501 ≤ num o U U g * min (j.mark^100) M) :
    num o j.sideA j.sideA g ^ 2 ≤ num o U U g ^ 2 / Z:= by
  have hz:= tr.zp
  have hn:= tr.positive
  have hl:= num_mono hs hs o g
  have hu:= hl.trans (num_mono he he o g)
  have hh:num o j.rest j.rest g * min (j.mark^100) M ≤ P.card*Z^500 :=
    le_of_not_gt fun ht=> h ⟨hm,ht⟩
  have hp:0 < min (j.mark^100) M:= by
    by_contra! h₁
    have h₂:= h₀.trans (mul_nonpos_of_nonneg_of_nonpos (num_nn ..) h₁)
    have h₃:0 < (P.card:ℝ) :=
      lt_of_lt_of_le ((by norm_num:(0:ℝ) < 2).trans_le hm.2)
        ((num_mono tr.sub tr.sub o g).trans (Spatial.mass_ub o P g))
    exact (by positivity:0 < P.card*Z^501).not_ge h₂
  have hm' : num o j.sideA j.sideA g * Z ≤ num o U U g:= by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hl hp.le).trans hh) hz.le).trans ?_
    rwa [mul_assoc,← pow_succ]
  rw [le_div_iff₀ hz,sq,sq,mul_assoc]
  exact mul_le_mul hu hm' (mul_nonneg (num_nn ..) hz.le) (num_nn ..)
set_option maxHeartbeats 1600000 in
lemma contribution
    (hs:j.sideA ⊆ j.rest) (he:j.rest ⊆ U)
    (hl:j.mark^100 < M →  Z^1024 ≤ j.mark ∧ j.mark^80 ≤ P.card ∧ j.mark^40 ≤ H ∧
      ∀ {o G}, Board P U C Z j.mark H o G →
        ∑ g ∈ G, num o j.sideA j.sideA g ^ 2 ≤ 4 * Local.scale P C/Z)
    (hg : ∀ g ∈ G, Movable o U g ∧ H ≤ num o U U g ∧ ¬ Selected P U j M Z o g)
    (hen : ∑ g ∈ G, num o U U g ^ 2 ≤ 32 * Local.scale P C) :
    ∑ g ∈ G, num o j.sideA j.sideA g ^ 2 ≤ 36*Local.scale P C/Z:= by
  let q:= fun g=> j.mark^100 < M ∧ num o U U g ≤ P.card/j.mark^40
  have hz:= tr.zp; have hsc:= tr.scale_nn
  have hq : ∑ g ∈ G.filter q, num o j.sideA j.sideA g ^ 2 ≤ 4 * Local.scale P C/Z:= by
    rcases (G.filter q).eq_empty_or_nonempty with h0|⟨g,h⟩
    · rw [h0,sum_empty]; positivity
    obtain ⟨hw,hn,hh,hq⟩:= hl (mem_filter.mp h).2.1
    exact hq ⟨tr.sparse,tr.base,tr.z,hw,hn,hh,tr.sub,
      fun _ hg'=> (hg _ (mem_filter.mp hg').1).1.1,
      fun _ hg'=> (hg _ (mem_filter.mp hg').1).2.1,
      fun _ hg'=> (mem_filter.mp hg').2.2⟩
  have hh' : ∑ g ∈ G.filter (fun g=> ¬ q g), num o j.sideA j.sideA g ^ 2 ≤
      32*Local.scale P C/Z:= by
    refine le_trans ?_ (div_le_div_of_nonneg_right hen hz.le)
    rw [sum_div]
    have hd (g) (h:g ∈ G.filter (fun g=> ¬ q g)) :
        num o j.sideA j.sideA g ^ 2 ≤ num o U U g ^ 2/Z:= by
      obtain ⟨hh,hq'⟩:= mem_filter.mp h
      obtain ⟨hm,hg',hb⟩:= hg g hh
      apply tr.tiny hm hb hs he (tr.large_enough hg' ?_)
      rcases le_or_gt M (j.mark^100) with h1|h1
      · exact .inl h1
      · exact .inr ⟨(hl h1).1,le_of_not_ge fun h2=> hq' ⟨h1,h2⟩⟩
    exact (sum_le_sum hd).trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      fun _ _ _=> by positivity)
  rw [← sum_filter_add_sum_filter_not G q]
  exact (add_le_add hq hh').trans_eq (by ring)
end Traffic
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U A B: Finset ℂ} {g h: Motion} {o: Bool} {C Z H M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {x: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {m: ℕ}
variable {l: ℕ} {v: ℝ}
variable {j: Piece}
variable {C₀ F₀: ℝ} {cap: ℕ} {A₀: Finset Comparison}
set_option maxHeartbeats 1600000 in
lemma SectionOK.expense (h:SectionOK U axes ps I m l M Z H j)
    (tr:Traffic P U C H M Z) (ht:A₀ ⊆ all U) (hf:FirstIn j A₀)
    (o:Bool) (h₀ : ∀ x ∈ A₀, H ≤ num o U U (move o x) ∧
      ¬ Selected P U j M Z o (move o x)) :
    (A₀.card:ℝ) ≤ 40 * Local.scale P C / √Z:= by
  have h1:= compare_energy ht tr.sub tr.sparse tr.base o
  have h2 : ∑ g ∈ A₀.image (move o), num o j.sideA j.sideA g ^ 2 ≤ 36 * Local.scale P C/Z:= by
    refine tr.contribution h.side h.sub ?_ ?_ h1
    · intro hw
      obtain ⟨W,hl⟩:= h.loss hw
      exact ⟨W.far,W.room,(pow_le_pow_right₀ W.w1 (by decide)).trans W.start,fun v=> hl v⟩
    · intro g hg
      obtain ⟨x,hx,rfl⟩:= mem_image.mp hg
      exact ⟨⟨unit_move o (ht hx),Spatial.mass_ge o (ht hx)⟩,h₀ x hx⟩
  have hs:= tr.scale_nn; have hz:= tr.zp
  refine (group_sum ht h.sub hf o).trans (le_of_sq_le_sq
    ((Board.weight_cs h2 h1).trans ?_) (by positivity))
  rw [div_pow,sq_sqrt hz.le]
  field_simp
  nlinarith [sq_nonneg (Local.scale P C)]
def Chosen (P U:Finset ℂ) (j:Piece) (M Z:ℝ) (x:Comparison) :=
  ∃ o, Selected P U j M Z o (move o x)
def comparisonCost (P:Finset ℂ) (C C₀ Z F₀:ℝ) (cap:ℕ) :=
  C₀*(cap+1)*(1+log F₀)*(P.card:ℝ)^3 + 2*(40 * Local.scale P C / √Z)
set_option maxHeartbeats 1600000 in
theorem SectionOK.skipped (h:SectionOK U axes ps I m l M Z H j)
    (tr:Traffic P U C H M Z) (ht:A₀ ⊆ all U) (hf:FirstIn j A₀)
    (hw:H ≤ √(P.card:ℝ)*F₀^50) (hL:Spatial.LowOn U P.card F₀ C₀)
    (hl : ∀ x ∈ A₀, LineCap U cap x.1) (hc : ∀ x ∈ A₀, ¬ Chosen P U j M Z x) :
    (A₀.card:ℝ) ≤ comparisonCost P C C₀ Z F₀ cap:= by
  let low:= fun x=> ∀ o, num o U U (move o x) ≤ H
  let high:= fun x o=> H ≤ num o U U (move o x)
  have split' (x) (_:x ∈ A₀):low x ∨ ∃ o ∈ univ, high x o:= by
    by_cases hh:low x
    · exact .inl hh
    unfold low at hh
    push Not at hh
    obtain ⟨o,hh⟩:= hh
    exact .inr ⟨o,mem_univ _,hh.le⟩
  unfold comparisonCost
  apply card_or low _ split'
  · intro B hb h'
    exact hL _ (Subset.refl _) B cap (hb.trans ht) (fun _ hx=> hl _ (hb hx))
      fun x hx o=> (h' x hx o).trans hw
  · intro B hb h'
    rw [show (2:ℝ) = ((univ:Finset Bool).card:ℝ) by simp]
    refine by_options high h' ?_
    intro o _ A ha hh
    exact h.expense tr (ha.trans (hb.trans ht)) (fun _ hx=> hf _ (hb (ha hx))) o
      fun x hx=> ⟨hh _ hx,fun he=> hc x (hb (ha hx)) ⟨o,he⟩⟩
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
variable {α β: Type*} [DecidableEq α] [DecidableEq β]
def misses (D:Finset α) (f:α → β) (p:α × α → Prop) (x:α) :=
  D.filter fun y=> f y = f x ∧ ¬ p (x,y)
lemma mem_misses {D:Finset α} {f:α → β} {p:α × α → Prop} {x y:α} :
    y ∈ misses D f p x ↔ y ∈ D ∧ f y = f x ∧ ¬p (x,y):= mem_filter
def failures (D:Finset α) (f:α → β) (p:α × α → Prop) :=
  (comparisons D f).filter fun z=> ¬ p z
lemma missed_sum (D:Finset α) (f:α → β) (p:α × α → Prop) :
    (failures D f p).card = ∑ x ∈ D, (misses D f p x).card:= by
  rw [card_eq_sum_card_fiberwise (s:=failures D f p) (f:=Prod.fst) (t:=D)
    (fun z hz=> (mem_comparisons.mp (mem_filter.mp hz).1).1)]
  refine sum_congr rfl fun x hx=> ?_
  have he:((failures D f p).filter fun z=> z.1 = x) =
      (misses D f p x).image (Prod.mk x):= by
    ext ⟨a,b⟩
    simp only [failures,misses,mem_filter,mem_comparisons,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_,hb,he⟩,hp⟩,rfl⟩
      exact ⟨b,⟨hb,he.symm,hp⟩,rfl,rfl⟩
    · rintro ⟨b,⟨hb,he,hp⟩,rfl,rfl⟩
      exact ⟨⟨⟨hx,hb,he.symm⟩,hp⟩,rfl⟩
  rw [he,card_image_of_injective _ (fun _ _ he=> (Prod.mk.inj he).2)]
lemma reference_choice [Nonempty α] (D:Finset α) (f:α → β) (p:α × α → Prop) :
    ∃ r:β → α, ∀ x ∈ D, r (f x) ∈ D ∧ f (r (f x)) = f x ∧
      (misses D f p (r (f x))).card ≤ (misses D f p x).card:= by
  have hh (y:β) : ∃ r:α, ∀ x ∈ D, f x = y → r ∈ D ∧ f r = y ∧
      (misses D f p r).card ≤ (misses D f p x).card:= by
    rcases (D.filter fun x=> f x = y).eq_empty_or_nonempty with he|he
    · obtain ⟨a⟩:= ‹Nonempty α›
      refine ⟨a,fun x hx hx'=> ?_⟩
      have:x ∈ D.filter (fun x=> f x = y):= mem_filter.mpr ⟨hx,hx'⟩
      rw [he] at this
      contradiction
    obtain ⟨r,hr,hm⟩:= exists_min_image _ (fun x=> (misses D f p x).card) he
    exact ⟨r,fun _ hx hx'=> ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2,
      hm _ (mem_filter.mpr ⟨hx,hx'⟩)⟩⟩
  choose r hr using hh
  exact ⟨r,fun x hx=> hr _ _ hx rfl⟩
set_option maxHeartbeats 1600000 in
theorem references [Nonempty α] (D:Finset α) (f:α → β)
    (p:α × α → Prop) (I:Finset β) (hi : ∀ x ∈ D, f x ∈ I) :
    ∃ (r:β → α) (B:Finset α), B ⊆ D ∧
      (B.card:ℝ)^2 ≤ I.card * ((failures D f p).card:ℝ) ∧
      ∀ x ∈ D, x ∉ B → (r (f x),x) ∈ comparisons D f ∧ p (r (f x),x):= by
  obtain ⟨r,hr⟩:= reference_choice D f p
  let B:= D.filter fun x=> ¬ p (r (f x),x)
  have hb:B ⊆ D:= filter_subset ..
  refine ⟨r,B,hb,?_,?_⟩
  · have hh:(comparisons B f).card ≤ (failures D f p).card:= by
      have he:comparisons B f = failures B f (fun _=> False):= by simp [failures]
      rw [he,missed_sum,missed_sum]
      refine le_trans ?_ (sum_le_sum_of_subset hb)
      refine sum_le_sum fun x hx=> le_trans (card_le_card ?_) (hr x (hb hx)).2.2
      intro y hy
      obtain ⟨hy,he,_⟩:= mem_misses.mp hy
      have h':= (mem_filter.mp hy).2
      rw [he] at h'
      exact mem_filter.mpr ⟨hb hy,he.trans (hr x (hb hx)).2.1.symm,h'⟩
    exact_mod_cast (comparisons_cs (fun x hx=> hi x (hb hx))).trans (Nat.mul_le_mul_left _ hh)
  · exact fun x hx hx'=> ⟨mem_comparisons.mpr ⟨(hr x hx).1,hx,(hr x hx).2.1⟩,
      Classical.byContradiction fun hn=> hx' (mem_filter.mpr ⟨hx,hn⟩)⟩
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U D A B: Finset ℂ} {h: Motion} {G: Finset Motion} {o: Bool} {C Z H R r M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {i: ι} {t: ℝ}
variable {s z: Segment} {D: Finset Segment} {d X: ℝ} {k l: ℕ}
variable {j: Piece}
variable {C₀ F₀: ℝ} {cap: ℕ}
variable {S: Finset Segment} {ρ: Type*} [DecidableEq ρ] {f: Segment → ρ}
def PerLength (D:Finset Segment) (f:Segment → ρ) (X:ℝ) :=
  ∀ S ⊆ D, ∀ x:ℝ, (∀ s ∈ S, lengthOf s = x) → ((S.image f).card:ℝ) ≤ X
lemma PerLength.weaken (h:PerLength D f X) (hx:X ≤ R):PerLength D f R :=
  fun _ ht x hh=> (h _ ht x hh).trans hx
lemma PerLength.family {α:Type*} {A:Finset α} {G:α → Finset Segment}
    (hh : ∀ i ∈ A, PerLength (G i) f X) (hs : ∀ s ∈ D, ∃ i ∈ A, s ∈ G i) :
    PerLength D f (A.card*X):= by
  intro S ht x hx
  let K:= fun i=> (S ∩ G i).image f
  have h1:S.image f ⊆ A.biUnion K:= by
    intro y hy
    obtain ⟨s,hs',rfl⟩:= mem_image.mp hy
    obtain ⟨i,hi,hg⟩:= hs s (ht hs')
    exact mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_inter.mpr ⟨hs',hg⟩)⟩
  refine (Nat.cast_le.mpr ((card_le_card h1).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi=> hh i hi _ inter_subset_right x
    (fun s hs=> hx s (mem_inter.mp hs).1)
def fromGroup (j:Piece) (U:Finset ℂ) (cap:ℕ) (axes:ι → Pair P F)
    (ps:ι → Place F.K) (I:Finset ι) (k:ℕ) (M Z t:ℝ) :=
  j.rest.offDiag.filter fun s =>
    InGroup j s ∧ LineCap U cap s ∧ Quiet axes ps I k M Z t j.used s
def missCost (P:Finset ℂ) (C C₀ Z F₀:ℝ) (cap:ℕ) :=
  √(distinctDistances P * comparisonCost P C C₀ Z F₀ cap)
set_option maxHeartbeats 1600000 in
theorem Frame.refer (a:Frame U axes ps I k l M Z H t d j) (tr:Traffic P U C H M Z)
    (hw:H ≤ √(P.card:ℝ)*F₀^50) (hL:Spatial.LowOn U P.card F₀ C₀) (cap:ℕ) :
    let D:= fromGroup j U cap axes ps I k M Z t
    ∃ B ⊆ D, (B.card:ℝ) ≤ missCost P C C₀ Z F₀ cap ∧
      PerLength (D \ B) (allocation axes ps I) (listBound t Z):= by
  intro D
  have hd:D ⊆ j.rest.offDiag:= filter_subset ..
  have hu:= hd.trans (offDiag_mono a.piece.sub)
  have hp:= hu.trans (offDiag_mono a.sub)
  let p:= Chosen P U j M Z
  have hskip:((failures D lengthOf p).card:ℝ) ≤ comparisonCost P C C₀ Z F₀ cap:= by
    have ht:failures D lengthOf p ⊆ comparisons D lengthOf:= filter_subset ..
    refine a.piece.skipped tr (ht.trans (comparisons_mono hu _)) ?_ hw hL ?_
      (fun _ hz=> (mem_filter.mp hz).2)
    · intro z hz
      obtain ⟨h1,h2,_⟩:= mem_comparisons.mp (ht hz)
      exact ⟨(mem_filter.mp h1).2.1,(mem_filter.mp h2).2.1⟩
    · exact fun _ hz=> (mem_filter.mp (mem_comparisons.mp (ht hz)).1).2.2.1
  obtain ⟨r,B,hB,hc,hr⟩:= references D lengthOf p (distanceSet P)
    (fun s hs=> mem_image_of_mem _ (hp hs))
  refine ⟨B,hB,le_sqrt_of_sq_le (hc.trans
    (mul_le_mul_of_nonneg_left hskip (Nat.cast_nonneg _))),?_⟩
  intro S hs x hx
  rcases S.eq_empty_or_nonempty with he|⟨s,he⟩
  · simpa [he] using listBound_nn a.quotas.zp.le t
  have hr' : r x ∈ D:= by
    rw [← hx s he]
    exact (mem_comparisons.mp (hr s (mem_sdiff.mp (hs he)).1 (mem_sdiff.mp (hs he)).2).1).1
  have hq:= (mem_filter.mp hr').2.2.2
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (a.list_count hq)
  refine image_subset_iff.mpr fun z hz=> ?_
  obtain ⟨hz',hn⟩:= mem_sdiff.mp (hs hz)
  obtain ⟨hh,ho⟩:= hr z hz' hn
  rw [hx z hz] at hh ho
  obtain ⟨o,ho⟩:= ho
  exact a.in_list ho (comparisons_mono hd _ hh) hq (mem_filter.mp hz').2.2.2
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U D A B: Finset ℂ} {h: Motion} {G: Finset Motion} {C Z H M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {t: ℝ}
variable {s: Segment} {D: Finset Segment} {d: ℝ} {k l: ℕ}
variable {j: Piece}
variable {C₀ F₀: ℝ} {cap: ℕ}
def lineCost (P:Finset ℂ) (cap:ℕ) :=
  (P.card:ℝ) + (192*(P.card:ℝ)^2/cap +
    (2*(distinctDistances P:ℝ)+2)*(P.card*(cap:ℝ)))
def lineBad (U:Finset ℂ) (cap:ℕ) :=
  U.diag ∪ U.offDiag.filter fun s=> ¬ LineCap U (8*cap) s
lemma lineBad_size (hu:U ⊆ P) (hn:0 < cap) :
    ((lineBad U cap).card:ℝ) ≤ lineCost P cap:= by
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [diag_card,Nat.cast_add]
  have hh:distinctDistances U ≤ distinctDistances P :=
    card_le_card (image_subset_image (offDiag_mono hu))
  have hc:= card_le_card hu
  unfold lineCost
  refine add_le_add (Nat.cast_le.mpr hc) ((Spatial.line_saving U hn).trans ?_)
  gcongr
def sectionCost (P:Finset ℂ) (C C₀ Z F₀ t:ℝ) (cap:ℕ) :=
  lineCost P cap + t*(6*(P.card:ℝ)^2/Z) + missCost P C C₀ Z F₀ (8*cap)
set_option maxHeartbeats 1600000 in
lemma Frame.bad_pairs (a:Frame U axes ps I k l M Z H t d j)
    (hc:0 < cap) (hD:D ⊆ j.sideA ×ˢ j.rest)
    (h' : ∀ s ∈ D, s ∉ fromGroup j U (8*cap) axes ps I k M Z t) :
    (D.card:ℝ) ≤ lineCost P cap + t*(6*(P.card:ℝ)^2/Z):= by
  have he:D ⊆ j.rest ×ˢ j.rest:= hD.trans (product_subset_product a.piece.side (Subset.refl _))
  refine card_or (fun s=> s ∈ lineBad U cap) (fun s=> ¬ Quiet axes ps I k M Z t j.used s)
    ?_ ?_ ?_
  · intro s hs
    by_cases h:s ∈ lineBad U cap
    · exact .inl h
    right; intro hq
    have hr:s ∈ j.rest.offDiag:= by
      rw [← product_sdiff_diag]
      refine mem_sdiff.mpr ⟨he hs,fun hx=> h (mem_union_left _ ?_)⟩
      exact mem_diag.mpr ⟨a.piece.sub (mem_diag.mp hx).1,(mem_diag.mp hx).2⟩
    have hl:LineCap U (8*cap) s:= Classical.byContradiction fun hn =>
      h (mem_union_right _ (mem_filter.mpr ⟨offDiag_mono a.piece.sub hr,hn⟩))
    exact h' _ hs (mem_filter.mpr ⟨hr,mem_product.mp (hD hs),hl,hq⟩)
  · exact fun _ _ h=> (Nat.cast_le.mpr (card_le_card (fun _ hs=> h _ hs))).trans
      (lineBad_size a.sub hc)
  · intro A ha hh
    have:= a.quotas.zp
    exact (a.quotas.exclude (a.piece.sub.trans a.sub) a.places a.piece.done.active
      (ha.trans he) hh).trans (mul_le_mul_of_nonneg_right a.used (by positivity))
set_option maxHeartbeats 1600000 in
theorem Frame.patterns (a:Frame U axes ps I k l M Z H t d j) (tr:Traffic P U C H M Z)
    (hw:H ≤ √(P.card:ℝ)*F₀^50) (hL:Spatial.LowOn U P.card F₀ C₀) (hc:0 < cap) :
    ∃ G ⊆ U.offDiag, (((j.sideA ×ˢ j.rest) \ G).card:ℝ) ≤ sectionCost P C C₀ Z F₀ t cap ∧
      PerLength G (allocation axes ps I) (listBound t Z):= by
  obtain ⟨B,_,hb,hg⟩:= a.refer tr hw hL (8*cap)
  refine ⟨_,sdiff_subset.trans ((filter_subset ..).trans (offDiag_mono a.piece.sub)),?_,hg⟩
  let D:= fromGroup j U (8*cap) axes ps I k M Z t
  have hsub:(j.sideA ×ˢ j.rest) \ (D \ B) ⊆ ((j.sideA ×ˢ j.rest) \ D) ∪ B:= by
    intro s hs
    obtain ⟨hs,hn⟩:= mem_sdiff.mp hs
    by_cases h:s ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hs,fun h'=> hn (mem_sdiff.mpr ⟨h',h⟩)⟩)
  refine (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le ..))).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (a.bad_pairs hc sdiff_subset (fun _ h=> (mem_sdiff.mp h).2)) hb
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U E D B: Finset ℂ} {h: Motion} {G: Finset Motion} {o: Bool} {Z H M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {b: Bool} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {m: ℕ} {i: ι}
variable {s z: Segment} {D: Finset Segment} {X: ℝ} {l: ℕ}
variable {j: Piece}
variable {S: Finset Segment} {ρ: Type*} [DecidableEq ρ] {f: Segment → ρ}
def invert (o:Bool) (s:Segment):= if o then s.swap else s
lemma invert_twice (o:Bool) (s:Segment):invert o (invert o s) = s:= by
  cases o <;> rfl
lemma invert_off (o:Bool) (hs:s ∈ E.offDiag):invert o s ∈ E.offDiag:= by
  obtain ⟨h₁,h₂,h₃⟩:= mem_offDiag.mp hs
  cases o
  · exact hs
  · exact mem_offDiag.mpr ⟨h₂,h₁,Ne.symm h₃⟩
lemma invert_length (o:Bool) (s:Segment):lengthOf (invert o s) = lengthOf s:= by
  cases o
  · rfl
  · exact dist_comm ..
lemma invert_order (axes:ι → Pair P F) (ps:ι → Place F.K) (I:Finset ι)
    (o:Bool) (s:Segment) :
    allocation axes ps I (invert o s) = allocation axes ps I s:= by
  cases o
  · rfl
  · funext i b
    change val (ps i) ((axes i b).atPt s.1 - (axes i b).atPt s.2) =
      val (ps i) ((axes i b).atPt s.2 - (axes i b).atPt s.1)
    rw [← neg_sub,Valuation.map_neg]
lemma PerLength.flip (h:PerLength D f X) (o:Bool) (hf : ∀ s, f (invert o s) = f s) :
    PerLength (D.image (invert o)) f X:= by
  intro S hs x hx
  have hh:S.image (invert o) ⊆ D:= by
    refine image_subset_iff.mpr fun s h=> ?_
    obtain ⟨s,h,rfl⟩:= mem_image.mp (hs h)
    rwa [invert_twice]
  have h' : ∀ y ∈ S.image (invert o), lengthOf y = x:= by
    intro y hy
    obtain ⟨s,h,rfl⟩:= mem_image.mp hy
    rw [invert_length,hx _ h]
  have hv:= h _ hh x h'
  rwa [image_image,show (f ∘ invert o) = f from funext hf] at hv
set_option maxHeartbeats 1600000 in
lemma join_pieces {L:Finset Piece} {X B:ℝ}
    (h:Sections U E axes ps I m l M Z H L)
    (hf : ∀ o s, f (invert o s) = f s)
    (hh : ∀ j ∈ L, ∃ G ⊆ U.offDiag, (((j.sideA ×ˢ j.rest) \ G).card:ℝ) ≤ B ∧
      PerLength G f X) :
    ∃ D ⊆ U.offDiag, (((E ×ˢ E) \ D).card:ℝ) ≤ (L.card*2)*B ∧
      PerLength D f ((L.card*2)*X):= by
  choose! G hg hb hf' using hh
  let K:= L ×ˢ (univ:Finset Bool)
  let D:= K.biUnion fun a=> (G a.1).image (invert a.2)
  have hc:(K.card:ℝ) = L.card*2:= by simp [K]
  refine ⟨D,?_,?_,?_⟩
  · intro s hs
    obtain ⟨⟨j,o⟩,hj,hh⟩:= mem_biUnion.mp hs
    obtain ⟨z,hz,rfl⟩:= mem_image.mp hh
    exact invert_off o (hg j (mem_product.mp hj).1 hz)
  · let q:= fun s (a:Piece × Bool) =>
      s ∈ ((a.1.sideA ×ˢ a.1.rest) \ G a.1).image (invert a.2)
    rw [← hc]
    refine by_options q ?_ ?_
    · intro s hs
      obtain ⟨hm,hn⟩:= mem_sdiff.mp hs
      obtain ⟨j,hj,he⟩:= h.cover _ (mem_product.mp hm).1 _ (mem_product.mp hm).2
      have h' : ∃ o, invert o s ∈ j.sideA ×ˢ j.rest:= by
        rcases he with he|he
        · exact ⟨false,mem_product.mpr he⟩
        · exact ⟨true,mem_product.mpr he⟩
      obtain ⟨o,ho⟩:= h'
      have hm' : (j,o) ∈ K:= mem_product.mpr ⟨hj,mem_univ _⟩
      exact ⟨(j,o),hm',mem_image.mpr ⟨_,mem_sdiff.mpr ⟨ho,fun h' =>
        hn (mem_biUnion.mpr ⟨_,hm',mem_image.mpr ⟨_,h',invert_twice o s⟩⟩)⟩,invert_twice o s⟩⟩
    · exact fun a ha _ _ h' =>
        (Nat.cast_le.mpr ((card_le_card (fun _ h=> h' _ h)).trans card_image_le)).trans
          (hb a.1 (mem_product.mp ha).1)
  · rw [← hc]
    exact PerLength.family (G:=fun a=> (G a.1).image (invert a.2))
      (fun a ha=> (hf' a.1 (mem_product.mp ha).1).flip _ (hf _)) (fun _ hs=> mem_biUnion.mp hs)
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P U D: Finset ℂ} {h: Motion} {C Z w H M: ℝ}
open FinitePlace Erdos89.Lattice
variable {F: StableField}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {i: ι} {t: ℝ}
variable {D: Finset Segment} {d: ℝ} {k l: ℕ}
variable {j: Piece}
variable {C₀ F₀: ℝ} {cap: ℕ}
lemma sectionCost_nn (tr:Traffic P U C H M Z) (ht:0 ≤ t) (C₀ F₀:ℝ) (cap:ℕ) :
    0 ≤ sectionCost P C C₀ Z F₀ t cap:= by
  have hz:= tr.zp
  unfold sectionCost lineCost missCost
  positivity
set_option maxHeartbeats 1600000 in
theorem Sections.patterns {L:Finset Piece} (h:Sections U U axes ps I (2*k) l M Z H L)
    (hnum:L.card ≤ l+1) (hi:Integral U axes ps I)
    (a:Quotas k t d Z) (hd:Multiplicity I (fun i=> prime (ps i)) d)
    (hl:(l:ℝ) ≤ t) (tr:Traffic P U C H M Z)
    (hw:H ≤ √(P.card:ℝ)*F₀^50) (hL:Spatial.LowOn U P.card F₀ C₀) (hc:0 < cap) :
    ∃ D ⊆ U.offDiag, (((U ×ˢ U) \ D).card:ℝ) ≤ 4*t*sectionCost P C C₀ Z F₀ t cap ∧
      PerLength D (allocation axes ps I) (4*t*listBound t Z):= by
  have hh (j) (hj:j ∈ L):Frame U axes ps I k l M Z H t d j :=
    ⟨a,hd,tr.sub,hi,h.valid j hj,hl⟩
  obtain ⟨D,hD,hb,hf⟩:= join_pieces h (invert_order axes ps I)
    (fun j hj=> (hh j hj).patterns tr hw hL hc)
  have hh:(L.card:ℝ)*2 ≤ 4*t:= by
    have hv:(L.card:ℝ) ≤ (l:ℝ)+1:= by exact_mod_cast hnum
    linarith [a.t1]
  exact ⟨D,hD,hb.trans (mul_le_mul_of_nonneg_right hh (sectionCost_nn tr a.tp.le _ _ _)),
    hf.weaken (mul_le_mul_of_nonneg_right hh (listBound_nn a.zp.le _))⟩
theorem large_orders {J₀:ℝ} (hw:Windows (2*k) P.card Z w H M)
    (h:Normalized P U I ps axes J₀) (hs:w^100 ≤ J₀)
    (hp : ∀ i ∈ I, w^100 ≤ (prime (ps i):ℝ)) (hk:M ≤ (w^100)^(2^l))
    (a:Quotas k t d Z) (hd:Multiplicity I (fun i=> prime (ps i)) d)
    (hl:(l:ℝ) ≤ t) (tr:Traffic P U C H M Z)
    (hh:H ≤ √(P.card:ℝ)*F₀^50) (hL:Spatial.LowOn U P.card F₀ C₀) (hc:0 < cap) :
    ∃ D ⊆ U.offDiag, (((U ×ˢ U) \ D).card:ℝ) ≤ 4*t*sectionCost P C C₀ Z F₀ t cap ∧
      PerLength D (allocation axes ps I) (4*t*listBound t Z):= by
  obtain ⟨_,_,hnum,hsec,_⟩:= large_classes hw h hs hp hk
  exact hsec.patterns hnum h.bounded a hd hl tr hh hL hc
end Erdos89.Classes
end
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
open Symmetry
open Spin Motion
open scoped ComplexConjugate
variable {P D B: Finset ℂ} {g h: Motion}
open FinitePlace Erdos89.Lattice
variable {F: StableField} {p: Place F.K} {b: Bool} {x y: ℂ}
variable {ι: Type} [DecidableEq ι] {ps: ι → Place F.K} {axes: ι → Pair P F} {I K: Finset ι} {i: ι}
variable {s z: Segment} {D: Finset Segment} {X: ℝ}
variable {S: Finset Segment} {ρ: Type*} [DecidableEq ρ] {f: Segment → ρ}
lemma image_refine {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {D:Finset α}
    {f:α → β} {g:α → γ} (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y → g x = g y) :
    (D.image g).card ≤ (D.image f).card:= by
  have hs:Set.SurjOn g ↑D ↑(D.image g):= by rw [coe_image]; exact Set.surjOn_image ..
  obtain ⟨B,hb,hi,he⟩:= exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hj:Set.InjOn f ↑B:= fun _ hx _ hy hh=> hi hx hy (h _ (hb hx) _ (hb hy) hh)
  rw [← he,card_image_of_injOn hi,← card_image_of_injOn hj]
  exact card_le_card (image_subset_image hb)
lemma PerLength.refine {β:Type*} [DecidableEq β] {g:Segment → β}
    (h:PerLength D f X) (hg : ∀ s ∈ D, ∀ z ∈ D, lengthOf s = lengthOf z →
      f s = f z → g s = g z):PerLength D g X:= by
  intro S hs x hx
  exact (Nat.cast_le.mpr (image_refine (f:=f) (fun s h₁ z h₂ =>
    hg s (hs h₁) z (hs h₂) ((hx s h₁).trans (hx z h₂).symm)))).trans (h S hs x hx)
lemma same_order (X Y:Axis P F b) (hs:s ∈ P.offDiag) (hz:z ∈ P.offDiag)
    (hh:val p (X.delta s) = val p (X.delta z)) :
    val p (Y.delta s) = val p (Y.delta z):= by
  have he:X.delta s * Y.delta z = X.delta z * Y.delta s:= by
    obtain ⟨hs₁,hs₂,_⟩:= mem_offDiag.mp hs
    obtain ⟨hz₁,hz₂,_⟩:= mem_offDiag.mp hz
    apply Subtype.ext
    change (↑(X.delta s):ℂ) * (↑(Y.delta z):ℂ) =
      (↑(X.delta z):ℂ) * (↑(Y.delta s):ℂ)
    unfold Axis.delta
    rw [X.sub _ hs₂ _ hs₁,Y.sub _ hz₂ _ hz₁,X.sub _ hz₂ _ hz₁,Y.sub _ hs₂ _ hs₁]
    ring
  have hh':= congrArg (val p) he
  rw [map_mul,map_mul,hh] at hh'
  exact mul_left_cancel₀ ((val p).ne_zero_iff.mpr (X.delta_ne hz)) hh'.symm
def valuations (Y:Axis P F b) (ps:ι → Place F.K) (I:Finset ι) (s:Segment) :=
  fun i:I=> val (ps i) (Y.delta s)
theorem original_orders (Y:Axis P F b) (h:PerLength D (allocation axes ps I) X)
    (hd:D ⊆ P.offDiag):PerLength D (valuations Y ps I) X:= by
  refine h.refine fun s hs z hz _ he=> funext fun i=> ?_
  exact same_order (axes i b) Y (hd hs) (hd hz) (congrFun (congrFun he i) b)
end Erdos89.Classes
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace
variable {P: Finset ℂ} {F: StableField} {Y Z u v: ℝ} {b: Bool} {X: Axis P F b} {x: ℂ}
-- FreePartners
lemma loss_trans {α:Type} [DecidableEq α] {X Y Z:Finset α}
    (hx:((X \ Y).card:ℝ) ≤ u) (hy:((Y \ Z).card:ℝ) ≤ v) :
    ((X \ Z).card:ℝ) ≤ u+v:= by
  have h:X \ Z ⊆ (X \ Y) ∪ (Y \ Z):= by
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
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {P U: Finset ℂ} {E: Finset Segment} {u d: ℝ}
open NumberField IsDedekindDomain
-- OrderLayers
lemma sdiff_prod (hu:U ⊆ P) :
    ((P ×ˢ P \ U ×ˢ U).card:ℝ) ≤ 2*P.card*((P \ U).card:ℝ):= by
  have h₁:(P ×ˢ P \ U ×ˢ U).card + (U ×ˢ U).card = (P ×ˢ P).card :=
    card_sdiff_add_card_eq_card (product_subset_product hu hu)
  have h₂:= card_sdiff_add_card_eq_card hu
  have h₃:(P ×ˢ P \ U ×ˢ U).card ≤ 2*P.card*(P \ U).card:= by
    rw [card_product,card_product] at h₁
    nlinarith
  exact_mod_cast h₃
lemma sdiff_prod_add (hu:U ⊆ P) (he:((U ×ˢ U \ E).card:ℝ) ≤ d)
    (hl:((P \ U).card:ℝ) ≤ u) :
    ((P ×ˢ P \ E).card:ℝ) ≤ 2*P.card*u + d :=
  Small.loss_trans ((sdiff_prod hu).trans (mul_le_mul_of_nonneg_left hl (by positivity))) he
end Erdos89.Levels
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
open Erdos89.Lattice Motion Local FinitePlace
variable {p: Segment} {r: ℤ} {ι: Type} [DecidableEq ι] {I O: Finset ι}
open NumberField IsDedekindDomain
variable {𝕜: Type} [Field 𝕜] [NumberField 𝕜]
theorem prime_le_norm (p:Place 𝕜):prime p ≤ Ideal.absNorm p.asIdeal:= by
  let _:Fact (prime p).Prime:= ⟨natPrime p⟩
  let f:= ZMod.castHom (dvd_refl (prime p)) (Res p)
  have h:= Nat.card_le_card_of_injective f f.injective
  rwa [FinitePlace.card_res, Nat.card_eq_fintype_card, ZMod.card] at h
theorem dvd_char (p:Place 𝕜) :
    p.asIdeal ∣ Ideal.span {(prime p:𝓞 𝕜)}:= by
  let _:p.asIdeal.IsMaximal:= p.isMaximal
  let _:= Ideal.Quotient.field p.asIdeal
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  apply (reduce p).injective
  rw [map_natCast, map_natCast, map_zero, CharP.cast_eq_zero (Res p)]
theorem multiplicity (I:Finset (Place 𝕜)) :
    Classes.Multiplicity I prime (Module.finrank ℚ 𝕜):= by
  intro l
  let O:= I.filter fun p=> prime p = l
  change (O.card:ℝ) ≤ _
  rw [Nat.cast_le]
  by_cases h:O.Nonempty
  · obtain ⟨p,hp⟩:= h
    have hl:Nat.Prime l:= (mem_filter.mp hp).2 ▸ natPrime p
    have hd:(∏ q ∈ O, q.asIdeal) ∣ Ideal.span {(l:𝓞 𝕜)} :=
      prod_dvd_of_coprime (fun q _ r _ hqr=> q.isCoprime_of_ne r hqr)
        (fun q hq=> by rw [← (mem_filter.mp hq).2]; exact dvd_char q)
    have he:= map_dvd Ideal.absNorm hd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at he
    apply (Nat.pow_le_pow_iff_right hl.one_lt).mp
    apply le_trans _ (Nat.le_of_dvd (pow_pos hl.pos _) he)
    rw [← prod_const]
    exact prod_le_prod' fun q hq=> (mem_filter.mp hq).2 ▸ prime_le_norm q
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
def Rate (f:ℝ → ℝ) (a:ℝ) :=
  ∀ b:ℝ, a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
theorem grows (ha:0 < a) (t:ℝ) :
    ∀ᶠ x in atTop, t ≤ exp (a*x) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
set_option maxHeartbeats 1600000 in
theorem Rate.lt (h:Rate f a) (hb:a < b) :
    ∀ᶠ x in atTop, f x < exp (b*x):= by
  obtain ⟨c,ha,hc⟩:= exists_between hb
  filter_upwards [h c ha, eventually_gt_atTop 0] with x hx hx'
  exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
abbrev _root_.pRb:= @Erdos89.Growth.Rate.lt
set_option maxHeartbeats 1600000 in
theorem Rate.le (h:Rate f a) (hb:a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x):= (h.lt hb).mono fun _ h=> h.le
abbrev _root_.pRa:= @Erdos89.Growth.Rate.le
set_option maxHeartbeats 1600000 in
theorem Rate.const (t:ℝ):Rate (fun _=> t) 0:= fun _ h=> grows h |t|
abbrev _root_.pRc:= @Erdos89.Growth.Rate.const
set_option maxHeartbeats 1600000 in
theorem Rate.self:Rate (fun x=> x) 0:= by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht:b/2*x ≤ exp (b/2*x):= by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)
abbrev _root_.pRd:= @Erdos89.Growth.Rate.self
set_option maxHeartbeats 1600000 in
theorem Rate.power (a:ℝ):Rate (fun x=> exp (a*x)) a:= by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
abbrev _root_.pRe:= @Erdos89.Growth.Rate.power
set_option maxHeartbeats 1600000 in
theorem Rate.mul (h:Rate f a) (k:Rate g b):Rate (fun x=> f x * g x) (a+b):= by
  intro c hc
  obtain ⟨u,hu,hv⟩:= exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
abbrev _root_.pRh:= @Erdos89.Growth.Rate.mul
set_option maxHeartbeats 1600000 in
theorem Rate.div (h:Rate f a) (b:ℝ):Rate (fun x=> f x / exp (b*x)) (a-b):= by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
abbrev _root_.pRg:= @Erdos89.Growth.Rate.div
set_option maxHeartbeats 1600000 in
theorem Rate.pow (h:Rate f a) (n:ℕ):Rate (fun x=> f x ^ n) (n*a):= by
  induction n with
  | zero=> simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h
abbrev _root_.pRf:= @Erdos89.Growth.Rate.pow
set_option maxHeartbeats 1600000 in
theorem Rate.add (h:Rate f a) (k:Rate g b):Rate (fun x=> f x + g x) (max a b):= by
  intro c hc
  obtain ⟨u,hu,hv⟩:= exists_between hc
  filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
    grows (sub_pos.mpr hv) 2] with x hx hy hz
  calc
    _ ≤ |f x| + |g x|:= abs_add_le _ _
    _ ≤ exp (u*x) + exp (u*x):= add_le_add hx hy
    _ ≤ exp (c*x):= by
      rw [← two_mul,show c*x = (c-u)*x+u*x by ring,exp_add]
      exact mul_le_mul_of_nonneg_right hz (exp_pos _).le
abbrev _root_.pRi:= @Erdos89.Growth.Rate.add
set_option maxHeartbeats 1600000 in
theorem Rate.mono (h:Rate f a) (hb:a ≤ b):Rate f b :=
  fun c hc=> h c (hb.trans_lt hc)
set_option maxHeartbeats 1600000 in
theorem Rate.ceil (h:Rate f 0):Rate (fun x=> (⌈f x⌉₊ : ℝ)) 0:= by
  intro c hc
  filter_upwards [h c hc, (Rate.const 2 |>.mul h).le (b:= c) (by simpa),
    grows hc 2] with x hx hy hz
  rw [abs_of_nonneg (by positivity)]
  by_cases hf:f x ≤ 0
  · simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
  · linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f: ℝ → ℝ} {a b: ℝ}
set_option maxHeartbeats 1600000 in
theorem Rate.subpower (h:Rate f a) (hb:0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)):= by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b:= b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)
theorem pow_scale (a x:ℝ) (n:ℕ) :
    exp (a*x) ^ n = exp ((n*a)*x):= by rw [mul_assoc,exp_nat_mul]
theorem pow_scale_le (x y:ℝ) (n:ℕ):exp x ^ n ≤ exp y ↔ (n:ℝ)*x ≤ y:= by
  rw [← exp_nat_mul, exp_le_exp]
set_option maxHeartbeats 1600000 in
theorem double (ha:a < b) (n:ℕ) :
    ∀ᶠ x in atTop, exp (exp (a*x)) ^ n ≤ exp (exp (b*x)):= by
  simp_rw [pow_scale_le]
  exact ((Rate.const n).mul (Rate.power a)).le (by simpa using ha)
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {a b c: ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {x C δ: ℝ} {n: ℕ}
def big (δ x:ℝ):= exp (exp (δ*x))
set_option maxHeartbeats 1600000 in
theorem big_ge (hd:0 < δ) (C:ℝ) : ∀ᶠ x in atTop, C ≤ big δ x :=
  (Rate.const C).subpower hd
theorem big_pow (ha:a < b) (n:ℕ) :
    ∀ᶠ x in atTop, big a x ^ n ≤ big b x:= double ha n
theorem big_mono (hx:0 ≤ x) (ha:a ≤ b):big a x ≤ big b x :=
  exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx))
theorem big_one (a x:ℝ):1 ≤ big a x:= one_le_exp_iff.mpr (exp_pos _).le
def bins (c x:ℝ):= ⌈c*x⌉₊
set_option maxHeartbeats 1600000 in
theorem bins_rate (c:ℝ):Rate (fun x=> (bins c x:ℝ)) 0 :=
  Rate.ceil (by exact Rate.mul (Rate.const c) Rate.self |>.mono (by simp))
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P: Finset ℂ} {x C H N δ: ℝ} {n: ℕ}
structure Region (P:Finset ℂ) (C H N δ x:ℝ) extends Regular P C H where
  one:1 ≤ C
  cap:H ≤ P.card
  space:big δ x ≤ H
  many:big δ x ≤ N
  law:RectLaw P H N (2 * exp (0.001*x) * exp (0.001*x)^2)
    (Local.scale P C / exp (0.7*x))
set_option maxHeartbeats 1600000 in
theorem region_first (C:ℝ) (hc:1 ≤ C) (hC:SparseCount C) :
    ∀ᶠ n in atTop, ∀ P:Finset ℂ, P.card = n → ratio P ≤ 1 →
      ∀ N, big 0.1 (W n) ≤ N → Region P C (big 0.15 (W n)) N 0.1 (W n):= by
  have he : ∀ᶠ x in atTop, 4 * (2*exp (0.001*x)*exp (0.001*x)^2)^2 *
      (C * exp (1*x) / exp (0.7*x) + 128*C*exp (0.15*x)) < exp (0.5*x):= by
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have hu : ∀ᶠ x in atTop, 2 * (2*exp (0.001*x)*exp (0.001*x)^2) ≤ big 0.15 x:= by
    apply Rate.subpower
    · (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi)
    · norm_num
  have hn : ∀ᶠ x in atTop, 2 * big 0.15 x ≤ big 1 x:= by
    filter_upwards [big_ge (show (0:ℝ) < 0.15 by norm_num) 2,
      big_pow (show (0.15:ℝ) < 1 by norm_num) 2] with x hx hy
    exact le_trans (by rw [sq]; gcongr) hy
  filter_upwards [tendsto_W.eventually he,tendsto_W.eventually hu,
    tendsto_W.eventually hn,tendsto_W.eventually (big_ge (show (0:ℝ) < 0.15 by norm_num) 2),
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n he hu hn h₂ hx h₁ P hP hp N hN
  subst n
  have hw:exp (W P.card) = L P.card:= exp_log (L_pos h₁)
  have hn' : big 0.15 (W P.card) ≤ P.card:= by
    have h:big 1 (W P.card) = 2 * (P.card:ℝ):= by
      rw [big,one_mul,hw,L,exp_log (by positivity)]
    rw [h] at hn
    linarith
  have hr:Regular P C (big 0.15 (W P.card)):= ⟨hC,by linarith,h₁,h₂⟩
  refine ⟨hr,hc,hn',big_mono hx (by norm_num),hN,hr.first hp (by positivity) (hu.trans hn') ?_⟩
  rw [one_mul,hw,show (0.5:ℝ)*W P.card = W P.card / 2 by ring,Real.exp_half,hw] at he
  unfold Local.scale big
  rw [log_exp]
  convert mul_lt_mul_of_pos_left he (by positivity:0 < (P.card:ℝ)^3) using 1
  · rfl
  · ring
end Erdos89.Growth
end
end
section
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {a b: ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P: Finset ℂ} {n: ℕ}
open Classes Levels
-- CutPlaces
theorem expW (hn:1 ≤ n):exp (W n) = L n:= exp_log (L_pos hn)
theorem bigW (hn:1 ≤ n):big 1 (W n) = 2 * (n:ℝ):= by
  rw [big,one_mul,expW hn,L,exp_log (by positivity)]
set_option maxHeartbeats 1600000 in
theorem power_size (a:ℝ) : ∀ᶠ n in atTop, exp (a*W n) ≤ (n:ℝ):= by
  filter_upwards [tendsto_W.eventually
    (((Rate.const 2).mul (Rate.power a)).subpower (by norm_num:(0:ℝ) < 1)),
    eventually_ge_atTop 1] with n h hn
  change 2*exp (a*W n) ≤ big 1 (W n) at h
  rw [bigW hn] at h
  linarith
theorem power_root (a:ℝ) : ∀ᶠ n in atTop, exp (a*W n) ≤ √(n:ℝ):= by
  filter_upwards [power_size (2*a)] with n hn
  rw [Real.le_sqrt (exp_pos _).le (by positivity),pow_scale]
  push_cast
  exact hn
theorem sqrtL (hn:1 ≤ n) : √(L n) = exp (0.5*W n):= by
  rw [show (0.5:ℝ)*W n = W n/2 by ring,exp_half,expW hn]
theorem count_dist (hn:1 ≤ P.card) (hp:ratio P ≤ 1) :
    (distinctDistances P:ℝ) ≤ P.card / exp (0.5*W P.card):= by
  rwa [ratio_le_iff hn,one_mul,sqrtL hn] at hp
theorem eq_field (n:ℕ):Spatial.fieldSpread n = big 0.00045 (W n):= by
  unfold Spatial.fieldSpread Spatial.spreadF Erdos89.Scale.level big
  congr 2
  ring
theorem root_price (hn:1 ≤ P.card) (hp:ratio P ≤ 1)
    {p:ℝ} (hc:p ≤ exp (a*W P.card) * P.card ^ 3)
    (hw:0 ≤ W P.card) (h:a-0.5 ≤ -2*b) :
    √((distinctDistances P:ℝ) * p) ≤ exp (-b*W P.card)*P.card^2:= by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ P.card / exp (0.5*W P.card) * (exp (a*W P.card) * P.card ^ 3) :=
      (mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (mul_le_mul_of_nonneg_right (count_dist hn hp) (by positivity))
    _ = exp ((a-0.5)*W P.card)*(P.card:ℝ)^4:= by rw [sub_mul,exp_sub]; ring
    _ ≤ exp ((-2*b)*W P.card)*(P.card:ℝ)^4:= by gcongr
    _ = _:= by rw [mul_pow, pow_scale, show ((2:ℕ):ℝ)* -b = -2*b by push_cast; ring]; ring
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {b: ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P: Finset ℂ} {x C γ: ℝ} {n: ℕ}
open Classes Levels
variable {C₀: ℝ}
def lineCap (x:ℝ):= ⌈exp (0.08*x)⌉₊
theorem lineCap_ge (x:ℝ):exp (0.08*x) ≤ lineCap x:= Nat.le_ceil _
theorem lineCap_le (x:ℝ):(lineCap x:ℝ) ≤ exp (0.08*x)+1 :=
  (Nat.ceil_lt_add_one (exp_pos _).le).le
set_option maxHeartbeats 1600000 in
theorem line_price :
    ∀ᶠ n in atTop, ∀ P:Finset ℂ, P.card = n → ratio P ≤ 1 →
      lineCost P (lineCap (W n)) ≤ exp (-0.06*W n)*n^2:= by
  have hr : ∀ᶠ x in atTop, 1 / exp (0.5*x) + (192 / exp (0.08*x) +
      (4 / exp (0.5*x)) * (exp (0.08*x) + 1)) ≤ exp (-0.06*x):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,power_size 0.5,eventually_ge_atTop 1]
    with n ht hl hn P hP hp
  subst n
  have hn' : 1 ≤ P.card / exp (0.5*W P.card):= (one_le_div (exp_pos _)).mpr hl
  have h₁:= count_dist hn hp
  have h₂:2*(distinctDistances P:ℝ)+2 ≤ 4 * (P.card/exp (0.5*W P.card)):= by linarith
  unfold lineCost
  calc
    _ ≤ P.card / exp (0.5*W P.card)*P.card +
        (192 * (P.card:ℝ)^2 / exp (0.08*W P.card) +
        4 * (P.card/exp (0.5*W P.card)) * (P.card * (exp (0.08*W P.card)+1))):= by
      refine add_le_add (le_mul_of_one_le_left (by positivity) hn') (add_le_add ?_ ?_)
      · exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) (lineCap_ge _)
      · exact mul_le_mul h₂ (mul_le_mul_of_nonneg_left (lineCap_le _) (by positivity))
          (by positivity) (by positivity)
    _ ≤ _:= by
      convert mul_le_mul_of_nonneg_right ht (sq_nonneg (P.card:ℝ)) using 1 <;> first | rfl | ring
set_option maxHeartbeats 1600000 in
theorem compare_price (_hC:0 ≤ C) (h₀:0 ≤ C₀) :
    ∀ᶠ n in atTop, ∀ P:Finset ℂ, P.card = n →
      comparisonCost P C C₀ (exp (4*W n)) (Spatial.fieldSpread n) (8*lineCap (W n)) ≤
        exp (0.15*W n)*n^3:= by
  have hr : ∀ᶠ x in atTop, C₀ * (8*(exp (0.08*x)+1)+1) * (1+exp (0.00045*x)) +
      2 * (40 * (C * exp (1*x)) / exp (2*x)) ≤ exp (0.15*x):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,eventually_ge_atTop 1] with n ht hn P hP
  subst n
  rw [one_mul,expW hn] at ht
  unfold comparisonCost Local.scale
  rw [eq_field,big,log_exp,← exp_half,show 4*W P.card/2=2*W P.card by ring]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity:0 ≤ (P.card:ℝ)^3))
  rw [add_mul]
  apply add_le_add
  · gcongr
    exact lineCap_le _
  · exact le_of_eq (by ring)
set_option maxHeartbeats 1600000 in
theorem section_price (hC:0 ≤ C) (h₀:0 ≤ C₀) (hg:γ ≤ 0.001) :
    ∀ᶠ n in atTop, ∀ P:Finset ℂ, P.card = n → ratio P ≤ 1 →
      4 * exp (γ*W n) * sectionCost P C C₀ (exp (4*W n)) (Spatial.fieldSpread n)
        (exp (γ*W n)) (lineCap (W n)) ≤ exp (-0.04*W n)*n^2:= by
  have hr : ∀ᶠ x in atTop, 4 * exp (γ*x) *
      (exp (-0.06*x) + exp (γ*x)*(6 / exp (4*x)) + exp (-0.15*x)) ≤ exp (-0.04*x):= by
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
    simp only [max_lt_iff,add_max]
    constructor <;> linarith
  filter_upwards [line_price,compare_price hC h₀,tendsto_W.eventually hr,
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n hl hc ht hw hn P hP hp
  subst n
  have hm:= root_price (b:= 0.15) hn hp (hc P rfl) hw (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity:0 ≤ (P.card:ℝ)^2))
  rw [mul_assoc (4 * _),add_mul,add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hl P rfl hp) ?_) hm) (by positivity)
  exact le_of_eq (by ring)
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {a b d: ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U: Finset ℂ} {x C γ: ℝ} {n k m: ℕ}
open Classes Levels
variable {t: ℝ}
def width (n:ℕ):= exp (4*W n)
def topHeight (n:ℕ):= √(n:ℝ) * width n ^ 501
theorem width_ge (t:ℝ) : ∀ᶠ n in atTop, t ≤ width n :=
  tendsto_W.eventually (grows (by norm_num:(0:ℝ)<4) t)
set_option maxHeartbeats 1600000 in
theorem ample_windows (m:ℕ) (hm:2 ≤ m) :
    ∃ b:ℝ, 1 ≤ b ∧ ∀ᶠ n:ℕ in atTop, Windows m (n:ℝ) (width n) (exp (b*W n)) (topHeight n) (√n):= by
  obtain ⟨a,ha,h⟩:= windows_exponent m hm
  have ha' : (1024:ℝ) ≤ a:= by exact_mod_cast ha
  refine ⟨↑a*4,by linarith,?_⟩
  filter_upwards [width_ge 2048,width_ge ((m:ℝ)*2*1024),width_ge (2^m*1024),
    width_ge (2*5^m),width_ge ((2*5^m)^m),width_ge (10^(2*(2*m))),
    power_root ((100:ℝ)*(a*4)),eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ hn
  rw [← pow_scale]
  refine h _ _ _ _ h₁ ((le_div_iff₀ (by norm_num)).mpr h₂)
    ((le_div_iff₀ (by norm_num)).mpr h₃) h₄ h₅ h₆ ?_
    (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast hn))) ?_
  · rw [width,pow_scale,pow_scale]
    push_cast
    exact h₇
  · unfold topHeight
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show 1 ≤ width n by linarith) (by decide:202 ≤ 501))
      (Real.sqrt_nonneg _)
set_option maxHeartbeats 1600000 in
theorem quotas (hg:0 < γ) (hu:γ ≤ 0.001) :
    ∃ k:ℕ, 1 ≤ k ∧ ∀ᶠ n in atTop, ∀ d:ℝ, 0 ≤ d → d ≤ 100*(W n)^3 →
      Quotas k (exp (γ*W n)) d (width n):= by
  obtain ⟨k,hk⟩:= exists_nat_gt (2004 / γ)
  have hk' : 1 ≤ k:= Nat.cast_pos.mp ((by positivity:(0:ℝ)<2004 / γ).trans hk)
  have hr : ∀ᶠ x in atTop, exp (4*x)^501 ≤ exp (γ*x)^k:= by
    simp_rw [pow_scale γ]
    have:= (div_lt_iff₀ hg).mp hk
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  have hs : ∀ᶠ x in atTop, 100*x^3 ≤ exp (γ*x):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  refine ⟨k,hk',?_⟩
  filter_upwards [tendsto_W.eventually hr,tendsto_W.eventually hs,
    tendsto_W.eventually (grows hg 8),tendsto_W.eventually (grows hg (2*k)),
    tendsto_W.eventually (eventually_ge_atTop 0)]
    with n hr hs ht ht' hw d h₀ h₁
  exact ⟨ht,h₀,h₁.trans hs,hk',ht',
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith:γ ≤ 4) hw),hr⟩
set_option maxHeartbeats 1600000 in
theorem top_traffic (hC:SparseCount C) (hc:1 ≤ C) :
    ∀ᶠ n in atTop, topHeight n ≤ √(n:ℝ) * Spatial.fieldSpread n ^ 50 ∧
      ∀ {P U:Finset ℂ}, P.card = n → U ⊆ P → Traffic P U C (topHeight n) (√n) (width n):= by
  filter_upwards [width_ge 1024,eventually_ge_atTop 1,
    tendsto_W.eventually ((Rate.pow (Rate.power 4) 501).subpower
      (show (0:ℝ) < 0.00045 by norm_num))] with n hw hn h
  have hn' : 1 ≤ (n:ℝ):= by exact_mod_cast hn
  have hz:= Real.one_le_sqrt.mpr hn'
  have h₁:1 ≤ width n:= by linarith
  constructor
  · rw [eq_field]
    exact mul_le_mul_of_nonneg_left
      (le_trans h (le_self_pow₀ (big_one _ _) (by decide:50 ≠ 0))) (by positivity)
  · intro P U hP hu
    refine ⟨hC,hc,hu,hw,by linarith,?_,?_⟩
    · exact le_trans (by linarith:2 ≤ width n)
        (le_trans (le_self_pow₀ h₁ (by decide:501 ≠ 0))
          (le_mul_of_one_le_left (by positivity) hz))
    · rw [hP,topHeight,mul_comm _ (√(n:ℝ)),← mul_assoc,Real.mul_self_sqrt (by positivity)]
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {f: ℝ → ℝ} {a b: ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {D: Finset Segment} {x γ: ℝ} {n l: ℕ}
open Classes Levels
set_option maxHeartbeats 1600000 in
theorem cover_range (hg:0 < γ) (hb:1 ≤ b) :
    ∀ᶠ n in atTop, ∃ l:ℕ, (l:ℝ) ≤ exp (γ*W n) ∧
        √(n:ℝ) ≤ (exp (b*W n)^100)^(2^l:ℕ):= by
  filter_upwards [tendsto_W.eventually ((bins_rate 2).le hg),eventually_ge_atTop 1,
    tendsto_W.eventually (eventually_ge_atTop 1)] with n hl hn hx
  let l:= bins 2 (W n)
  have h₁:2*W n ≤ l:= Nat.le_ceil _
  have h₂:exp (W n) ≤ (2:ℝ)^l:= by
    have he:(2:ℝ)^l = exp ((l:ℝ)*log 2):= by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [he,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg l:(0:ℝ) ≤ l)]
  have h₃:1 ≤ ((100:ℕ):ℝ)*(b*W n):= by
    push_cast
    nlinarith [one_le_mul_of_one_le_of_one_le hb hx]
  refine ⟨l,hl,?_⟩
  calc
    _ ≤ (n:ℝ):= Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast hn))
    _ ≤ big 1 (W n):= by rw [bigW hn]; linarith
    _ ≤ _:= by
      rw [big,one_mul,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
      apply h₂.trans
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact le_mul_of_one_le_right (by positivity) h₃
theorem per_length_mono {α:Type*} [DecidableEq α] {f:Segment → α}
    (h:PerLength D f a) (ha:a ≤ b):PerLength D f b :=
  fun S hs x hx=> (h S hs x hx).trans ha
set_option maxHeartbeats 1600000 in
theorem cost_lists (hg:0 < γ) :
    ∀ᶠ x in atTop, 4 * exp (γ*x) * listBound (exp (γ*x)) (exp (4*x)) ≤ big (6*γ) x:= by
  have hr : ∀ᶠ x in atTop, 8*exp (γ*x)*(exp (γ*x)^5+1) ≤ exp (7*γ*x):= by
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
    rw [add_max,max_lt_iff]
    constructor <;> linarith
  have hs : ∀ᶠ x in atTop, 7*γ*x + exp (γ*x)^5 * (511*(4*x)) ≤ exp (6*γ*x):= by
    ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
    constructor <;> linarith
  filter_upwards [hr,hs,eventually_ge_atTop 0] with x hr hs hx
  have hf:= Nat.floor_le (by positivity:0 ≤ exp (γ*x)^5)
  unfold listBound
  push_cast
  calc
    _ = 8*exp (γ*x)*(↑⌊exp (γ*x)^5⌋₊+1) * ((exp (4*x)^511)^⌊exp (γ*x)^5⌋₊):= by ring
    _ ≤ exp (7*γ*x) * exp (exp (γ*x)^5 * (511*(4*x))):= by
      apply mul_le_mul _ _ (by positivity) (exp_pos _).le
      · exact le_trans (by gcongr) hr
      · rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
        push_cast
        gcongr
    _ ≤ _:= by rw [← exp_add]; exact exp_le_exp.mpr hs
end Erdos89.Growth
end
noncomputable section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
variable {a b c: ℝ}
open Local Erdos89.Lattice FinitePlace Motion NumberField
variable {P U: Finset ℂ} {D: Finset Segment} {F: StableField} {x K A γ: ℝ} {n: ℕ} {ι: Type} [DecidableEq ι] {I: Finset ι}
open Classes Levels
variable {V: Finset ℂ}
theorem cut_product (hU:U ⊆ P) (_hV:V ⊆ P) (h₁:((P \ U).card:ℝ) ≤ a)
    (h₂:((P \ V).card:ℝ) ≤ b) (h₃:(((U ∩ V) ×ˢ (U ∩ V) \ D).card:ℝ) ≤ c) :
    ((P ×ˢ P \ D).card:ℝ) ≤ 2 * P.card * (a+b) + c:= by
  apply sdiff_prod_add ((inter_subset_left:U ∩ V ⊆ U).trans hU) h₃
  have he:P \ (U ∩ V) ⊆ P \ U ∪ P \ V:= by grind
  apply le_trans (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _)))
  rw [Nat.cast_add]
  exact add_le_add h₁ h₂
theorem cut_loss :
    ∀ᶠ x in atTop, ∀ n:ℝ,
      2*n*(192*n/exp (0.001*x)+exp (-x/200)*n) + exp (-0.04*x)*n^2 ≤
      exp (-0.0005*x)*n^2:= by
  have hr : ∀ᶠ x in atTop, 2*(192/exp (0.001*x)+exp (-0.005*x))+exp (-0.04*x) ≤
      exp (-0.0005*x):= by ((first | apply pRa | apply pRb); (repeat' first | apply pRc | apply pRd | exact pRe _ | apply pRf | apply pRg | apply pRh | apply pRi); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hr] with x hx n
  rw [show -x/200 = -0.005*x by ring]
  convert mul_le_mul_of_nonneg_right hx (sq_nonneg n) using 1 <;> first | rfl | ring
def Listed (P:Finset ℂ) (A γ:ℝ) :=
  ∀ {F:StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*(W P.card)^3 →
    ∀ I:Finset (Place F.K), (∀ i ∈ I, exp (A*W P.card) ≤ (prime i:ℝ)) →
    ∀ {i:Bool} (X:Axis P F i), ∃ D ⊆ P.offDiag,
      ((P ×ˢ P \ D).card:ℝ) ≤ exp (-0.0005*W P.card)*P.card^2 ∧
      PerLength D (valuations X id I) (big (6*γ) (W P.card))
end Erdos89.Growth
end
end
open Filter Finset Real Erdos89 Erdos89.Local Erdos89.FinitePlace Erdos89.Motion Erdos89.Growth Erdos89.Lattice Erdos89.Classes Erdos89.Levels
open scoped Classical ComplexConjugate
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1700 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1_H4_R1.H2:= by
  intro hs C₀ γ hc₀ hg hu
  obtain ⟨k,hk,hq⟩:= quotas hg hu
  obtain ⟨b,hb,hw⟩:= ample_windows (2*k) (by omega)
  obtain ⟨C,hc,hC⟩:= Motion.sparse_of_pairs hs
  have hc' : 0 ≤ C:= by linarith
  have hc₀' : 0 ≤ C₀:= by linarith
  refine ⟨100*b,by linarith,?_⟩
  filter_upwards [hq,hw,top_traffic hC hc,
    cover_range hg hb,tendsto_W.eventually (cost_lists hg),section_price hc' hc₀' hu,
    tendsto_W.eventually cut_loss] with n hq hw ht hl hcost hsec hcut
  rintro P rfl hp K nf hK hd u v hne f hf I hi ⟨V,hV,h₂,hLow⟩ ⟨U,hu,h₁,a,ha,hbnd⟩
  let F:StableField:= ⟨K,hK⟩
  let X:Axis P F false:= {
    atPt:= f
    ratio:= u
    nz:= hne
    sub:= by
      intro x hx y hy
      change (f x:ℂ) - (f y:ℂ) = u*(x-y)
      rw [hf x hx,hf y hy]
      ring }
  choose z hz hz' using ha
  let axes:Place K → Pair P F:= fun i j=> ⟨a i j,z i j,hz i j,hz' i j⟩
  have hU:Normalized P U I id axes (exp (100*b*W P.card)):= by
    refine ⟨hu,?_,?_⟩
    · intro i h x hx
      exact mem_filter.mpr ⟨hu hx,fun j=> (hbnd i h j).1 x hx⟩
    exact fun i h j=> (hbnd i h j).2
  have hh:U ∩ V ⊆ P:= (inter_subset_left:U ∩ V ⊆ U).trans hU.sub
  have hL:Spatial.LowOn (U ∩ V) P.card (Spatial.fieldSpread P.card) C₀ :=
    by
      intro T h A B hA hB hm
      have ht : T ⊆ V := h.trans (inter_subset_right : U ∩ V ⊆ V)
      refine hLow T ht A B hA ?_ ?_
      · intro z hz
        exact hB z hz
      intro z hz i
      exact hm z hz i
  have he:exp (b*W P.card)^100 = exp (100*b*W P.card):= by rw [pow_scale]; push_cast; rfl
  obtain ⟨l,hlt,hl⟩:= hl
  have hc:0 < lineCap (W P.card):= Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨D,hD,h₃,hlist⟩:= large_orders hw (hU.mono (inter_subset_left:U ∩ V ⊆ U)) he.le
    (fun i hi'=> he.le.trans (hi i hi'))
    hl (hq _ (by positivity) hd) (multiplicity I) hlt (ht.2 rfl hh) ht.1 hL hc
  have hd':= hD.trans (offDiag_mono hh)
  refine ⟨D,hd',(cut_product hU.sub hV h₁ h₂ (h₃.trans (hsec P rfl hp))).trans (hcut _),?_⟩
  have hb := per_length_mono (original_orders X hlist hd') hcost
  intro S hS t ht
  exact hb S hS t ht
