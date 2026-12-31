import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib
/-!
迭代圆盘估计，得到任意子集上的关联计数。
根据 Liam Price 的形式化改编，Apache-2.0。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
section
noncomputable section
open Filter Finset Asymptotics
open scoped Classical
namespace Erdos89
variable {X Y:Type*} [MetricSpace X] [MetricSpace Y]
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
theorem distanceSet_mono {P Q:Finset X} (h:Q ⊆ P) :
    distanceSet Q ⊆ distanceSet P:= by
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩:= mem_distanceSet.mp hd
  exact mem_distanceSet.mpr ⟨x,h hx,y,h hy,hne,rfl⟩
theorem distinctDistances_mono {P Q:Finset X} (h:Q ⊆ P) :
    distinctDistances Q ≤ distinctDistances P :=
  card_le_card (distanceSet_mono h)
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89
variable {α β:Type*} [DecidableEq β]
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
variable {X:Type*} [MetricSpace X]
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
theorem vec_ne_zero {P:Finset ℂ} {p:Segment} (hp:p ∈ P.offDiag):vec p≠0 :=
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
theorem second {z:Comparison} (h:vec z.1≠0):(ofPair z).act z.1.2 = z.2.2:= by
  have he:= div_mul_cancel₀ (vec z.2) h
  change vec z.2 / vec z.1 * z.1.2 + (z.2.1 - vec z.2 / vec z.1 * z.1.1) = _
  unfold vec at he ⊢
  linear_combination he
theorem unit {P:Finset ℂ} {z:Comparison} (h:z ∈ comparisons P.offDiag lengthOf) :
    ‖(ofPair z).u‖ = 1:= by
  obtain ⟨h₁,h₂,e⟩:= mem_comparisons.mp h
  have hp:lengthOf z.1≠0:= by rw [← norm_vec]; exact norm_ne_zero_iff.mpr (vec_ne_zero h₁)
  change ‖vec z.2 / vec z.1‖ = 1
  rw [norm_div, norm_vec, norm_vec, ← e, div_self hp]
theorem source_matches {P:Finset ℂ} {z:Comparison}
    (h:z ∈ comparisons P.offDiag lengthOf) :
    z.1∈(domain P (ofPair z)).offDiag:= by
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
theorem mass_le (P:Finset ℂ) (g:Motion):mass P g≤(P.card:ℝ):= Nat.cast_le.mpr (k_le ..)
theorem pop_full (P:Finset ℂ) (g:Motion):pop (P ×ˢ P) g = mass P g:= by
  have he:matchesOf (P ×ˢ P) g=(domain P g).image (fun x=> (x,g.act x)):= by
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
    (∀ g ∈ G, t≤((E.filter fun p=> g.1*p.1+g.2 = p.2).card:ℝ)) →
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
end Erdos89
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
section Sum
variable {α:Type*} {G:Finset α} {f:α → ℝ} {A l u:ℝ}
-- Dyadic
set_option maxHeartbeats 1600000 in
theorem dyadic_aux (ha:0 ≤ A) (hl:0 < l)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (m:ℕ) (hg : ∀ g ∈ G, l ≤ f g ∧ f g < l*2^m) :
    (∑ g ∈ G, f g ^ 2)≤4*A*m∧(∑ g ∈ G, f g)*l≤4*A:= by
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
    (∑ g ∈ G, f g ^ 2)≤8*A*(1 + Real.log u - Real.log l) ∧
    (∑ g ∈ G, f g)*l≤4*A:= by
  have h₂:= Real.log_two_gt_d9
  have hu':= hl.trans_le hu
  let m:= ⌊(Real.log u - Real.log l)/Real.log 2⌋₊ + 1
  have hlog:= Real.log_le_log hl hu
  have hm:(m:ℝ)≤2*(1+Real.log u-Real.log l):= by
    have hfloor:= Nat.floor_le (show 0≤(Real.log u - Real.log l)/Real.log 2 from
      div_nonneg (sub_nonneg.mpr hlog) (by linarith))
    have he:(Real.log u - Real.log l)/Real.log 2≤2*(Real.log u-Real.log l):= by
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
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity:0≤4*A)).trans_eq
    (by ring)),h₂⟩
end Sum
variable {C:ℝ} {G:Finset Motion} {P:Finset ℂ} {E:Finset Segment}
    {l u:ℝ}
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
    (∑ g ∈ G, pop E g ^ 2)≤8*D*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, pop E g)*l≤4*D:= by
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
    (∑ g ∈ G, mass P g ^ 2)≤8*(C*P.card^3)*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, mass P g)*l≤4*(C*P.card^3):= by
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
    (∑ g ∈ G, mass P g ^ 2)≤16*C*P.card^3 * L P.card:= by
  obtain he|⟨g,hg'⟩:= G.eq_empty_or_nonempty
  · rw [he,sum_empty]
    by_cases h:P.card=0
    · simp [h]
    have hl:0 ≤ L P.card:= Real.log_nonneg (by
      have:(1:ℝ) ≤ P.card:= by exact_mod_cast Nat.pos_of_ne_zero h
      linarith)
    positivity
  have hn:= (hg g hg').trans (mass_le ..)
  have hn' : 0 < (P.card:ℝ):= by linarith
  have h:= (hC.full_band hc hu le_rfl hn (fun g h=> ⟨hg g h,mass_le ..⟩)).1
  apply h.trans
  have hh:1+Real.log P.card-Real.log 2≤2*L P.card:= by
    rw [L,Real.log_mul (by norm_num) hn'.ne']
    linarith [Real.log_two_gt_d9,Real.log_nonneg (show (1:ℝ) ≤ P.card by linarith)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity:0≤8*(C*(P.card:ℝ)^3))).trans_eq (by ring)
end Erdos89.Motion
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i:Bool} {P T:Finset ℂ} {g h:Motion} {x y u s:ℂ}
  {A E:Finset Comparison} {r z:Comparison} {d b B n k' U:ℕ}
-- StripCut
def twist (i:Bool) (x:ℂ):= if i then conj x else x
@[simp] theorem twist_twice (i:Bool) (x:ℂ):twist i (twist i x) = x:= by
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
theorem pool_size (i:Bool) (P:Finset ℂ):(pool i P).card≤2*P.card :=
  (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i:Bool} {P T:Finset ℂ} {g h:Motion} {x y u s:ℂ}
  {A E:Finset Comparison} {r z:Comparison} {d b B n k' U:ℕ}
theorem unit_eq (hu : ‖u‖ = 1):u * conj u=1:= by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
theorem send_vec (i:Bool) (hr:r ∈ All P) :
    vec r.2=(move i r).u * twist i (vec r.1):= by
  simp only [vec,twist_sub,mul_sub]
  have h:= send_snd i hr
  have h':= send_fst i r
  unfold send Motion.act at h h'
  linear_combination h' - h
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i:Bool} {P T:Finset ℂ} {g h:Motion} {x y u s:ℂ}
  {A E:Finset Comparison} {r z:Comparison} {d b B n k' U:ℕ}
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
variable {i:Bool} {P T:Finset ℂ} {g h:Motion} {x y u s:ℂ}
  {A E:Finset Comparison} {r z:Comparison} {d b B n k' U:ℕ}
theorem move_ext (i:Bool) (hr:r ∈ All P) (hz:z ∈ All P)
    (hm:move i r = move i z) (hx:r.1.1 = z.1.1) (hy:r.1.2 = z.1.2):r = z:= by
  exact Prod.ext (Prod.ext hx hy) (Prod.ext
    (by rw [← send_fst i r,← send_fst i z,hm,hx])
    (by rw [← send_snd i hr,← send_snd i hz,hm,hy]))
end Erdos89.Spin
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i:Bool} {P T:Finset ℂ} {g h:Motion} {x y u s:ℂ}
  {A E:Finset Comparison} {r z:Comparison} {d b B n k' U:ℕ}
def End (t:Bool) (r:Comparison):ℂ:= if t then r.1.2 else r.1.1
end Erdos89.Spin
end
end
section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
-- Crowded
def bump (t:ℝ):= max (1 - |t|) 0
def hat (r t:ℝ):= bump (r⁻¹*t) / r
def c:= ∫ t, bump t
theorem cont_bump:Continuous bump:= by unfold bump; fun_prop
theorem cont_hat (u:ℝ):Continuous (hat u):= by unfold hat bump; fun_prop
theorem bump_pos (t:ℝ):0 ≤ bump t:= le_max_right ..
theorem hat_pos (hr:0 < r) (t:ℝ):0 ≤ hat r t:= div_nonneg (bump_pos _) hr.le
theorem bump_sup:HasCompactSupport bump:= by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:= (-1:ℝ)) (b:= 1))
  intro t ht
  change bump t≠0 at ht
  have h : |t| ≤ 1:= by
    by_contra! h
    exact ht (max_eq_right (by linarith))
  exact abs_le.mp h
theorem c_pos:0 < c :=
  cont_bump.integral_pos_of_hasCompactSupport_nonneg_nonzero bump_sup
    bump_pos (x:= 0) (by norm_num [bump])
theorem hat_integral (hr:0 < r) : ∫ t, hat r t = c:= by
  simp only [hat,integral_div]
  have h:= Measure.integral_comp_smul volume bump r⁻¹
  simp only [Module.finrank_self,pow_one,inv_inv,abs_of_pos hr,smul_eq_mul] at h
  rw [h,mul_div_cancel_left₀ _ hr.ne']
  rfl
theorem hat_shift (hr:0 < r) (x:ℝ) : ∫ t, hat r (t+x) = c :=
  (integral_add_right_eq_self (hat r) x).trans (hat_integral hr)
theorem hat_le (hr:0 < r) (t:ℝ):hat r t≤1/r:= by
  exact div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg t,abs_nonneg (r⁻¹*t)])
    zero_le_one) hr.le
theorem hat_ge (hr:0 < r) {t:ℝ} (ht : |t| ≤ r/2):1/(2*r) ≤ hat r t:= by
  have e : |r⁻¹*t| ≤ 1/2:= by
    rw [abs_mul,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr]; linarith
  calc
    _=(1/2)/r:= by ring
    _ ≤ _:= div_le_div_of_nonneg_right (le_max_of_le_left (by linarith)) hr.le
theorem hat_support (hr:0 < r) {t:ℝ} (ht:hat r t≠0) : |t| ≤ r:= by
  by_contra! h
  have he:1 ≤ |r⁻¹*t|:= by
    rw [abs_mul,abs_inv,abs_of_pos hr,le_inv_mul_iff₀ hr]
    linarith
  exact ht (by rw [hat,bump,max_eq_right (by linarith),zero_div])
theorem hat_lip (t s:ℝ) :
    |hat 4 t - hat 4 s| ≤ |t-s|:= by
  have h:= (abs_max_sub_max_le_abs (1-|(4:ℝ)⁻¹*t|) (1-|4⁻¹*s|) 0)
  rw [sub_sub_sub_cancel_left,abs_sub_comm (|4⁻¹*s|)] at h
  have he:= abs_abs_sub_abs_le (4⁻¹*t) (4⁻¹*s)
  rw [← mul_sub,abs_mul] at he
  rw [hat,hat,← sub_div,abs_div]
  unfold bump
  norm_num at h he ⊢
  linarith [abs_nonneg (t-s)]
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
abbrev Param:= ℝ × ℝ
def proj (x:ℂ) (z:Param):= z.2 + (x.re+z.1*x.im)
def ray (r:ℝ) (x:ℂ) (z:Param):= hat r (proj x z)
def weight (z:Param):= hat 4 z.1
theorem cont_proj (x:ℂ):Continuous (proj x):= by unfold proj; fun_prop
theorem cont_ray (r:ℝ) (x:ℂ):Continuous (ray r x):= by unfold ray hat bump proj; fun_prop
theorem cont_weight:Continuous weight:= by unfold weight hat bump; fun_prop
theorem wp (z:Param):0 ≤ weight z:= hat_pos (by norm_num) _
theorem rp (hr:0 < r) (x:ℂ) (z:Param):0 ≤ ray r x z:= hat_pos hr _
theorem ws {z:Param} (h:weight z≠0) : |z.1| ≤ 4:= hat_support (by norm_num) h
theorem rs (hr:0 < r) {z:Param} (h:ray r x z≠0) : |proj x z| ≤ r :=
  hat_support hr h
theorem compact_bound {f:Param → ℝ} (hf:Continuous f)
    (h : ∀ z, f z≠0 → |z.1| ≤ a ∧ |z.2| ≤ b):Integrable f:= by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a:= -a) (b:= a)).prod (isCompact_Icc (a:= -b) (b:= b)))
  intro z hz
  exact ⟨abs_le.mp (h z hz).1, abs_le.mp (h z hz).2⟩
theorem abs_proj (hr:0 < r) (hz:ray r x z≠0) (ha : |z.1| ≤ a) :
    |z.2| ≤ r + (|x.re| + a*|x.im|):= by
  have ht : |x.re + z.1*x.im| ≤ |x.re| + a*|x.im| :=
    (abs_add_le ..).trans (by rw [abs_mul]; gcongr)
  have hm:= rs hr hz
  unfold proj at hm
  rw [abs_le] at ht hm ⊢
  constructor <;> linarith
theorem weighted (hr:0 < r) {f:Param → ℝ} (hf:Continuous f) (x:ℂ) :
    Integrable (fun z=> weight z * ray r x z * f z):= by
  apply compact_bound (a:= 4) (b:= r+(|x.re|+4*|x.im|)) (by simp only [weight,ray,hat,bump,proj]; fun_prop)
  intro z hz
  have h:= left_ne_zero_of_mul hz
  have h₁:= ws (left_ne_zero_of_mul h)
  exact ⟨h₁,abs_proj hr (right_ne_zero_of_mul h) h₁⟩
theorem weighted_one (hr:0 < r) (x:ℂ) :
    Integrable (fun z=> weight z * ray r x z):= by
  simpa using weighted hr (continuous_const (y:= (1:ℝ))) x
theorem wr_mass (hr:0 < r) (x:ℂ) :
    ∫ z, weight z * ray r x z = c*c:= by
  rw [show (volume:Measure Param) = volume.prod volume from rfl,
    integral_prod _ (weighted_one hr x)]
  simp only [weight,ray,proj,integral_const_mul,hat_shift hr]
  rw [integral_mul_const,hat_integral (by norm_num)]
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
def meet (x y:ℂ):ℝ:= (x.re-y.re)/(y.im-x.im)
theorem project_diff (hu:0 < u) (hv:0 < v)
    (hz:ray u x z * ray v y z≠0) :
    |y.re-x.re + z.1*(y.im-x.im)| ≤ u+v:= by
  have h₁:= rs hu (left_ne_zero_of_mul hz)
  have h₂:= rs hv (right_ne_zero_of_mul hz)
  rw [show y.re-x.re + z.1*(y.im-x.im) = proj y z - proj x z by unfold proj; ring]
  exact (abs_sub _ _).trans (by linarith)
theorem slope_le (hu:0 < u) (hv:0 < v)
    (hz:ray u x z * ray v y z≠0) (h:y.im-x.im≠0) :
    |z.1 - meet x y| ≤ (u+v)/|y.im-x.im|:= by
  rw [le_div_iff₀ (abs_pos.mpr h),← abs_mul,meet,sub_mul,div_mul_cancel₀ _ h]
  rw [show z.1 * (y.im-x.im) - (x.re-y.re) = y.re-x.re+z.1*(y.im-x.im) by ring]
  exact project_diff hu hv hz
theorem pair_int (hu:0 < u) (hv:0 < v) (h:y.im-x.im≠0) :
    Integrable (fun z=> ray u x z * ray v y z):= by
  let M:= (u+v)/|y.im-x.im| + |meet x y|
  apply compact_bound (a:= M) (b:= u+(|x.re|+M*|x.im|)) (by simp only [weight,ray,hat,bump,proj]; fun_prop)
  intro z hz
  have he : |z.1| ≤ M:= (abs_sub_abs_le_abs_sub _ _).trans (slope_le hu hv hz h) |>
    sub_le_iff_le_add.mp
  exact ⟨he,abs_proj hu (left_ne_zero_of_mul hz) he⟩
theorem at_zero (hu:0 < u) (hv:0 < v) (h:y.im≠0) :
    ∫ z, ray u 0 z * ray v y z = c*c / |y.im|:= by
  have hd:y.im-(0:ℂ).im≠0:= by simpa using h
  rw [show (volume:Measure Param) = volume.prod volume from rfl,
    integral_prod_symm _ (pair_int hu hv hd)]
  have he (t:ℝ) : ∫ q, ray u 0 (q,t) * ray v y (q,t) = hat u t * (|y.im|⁻¹*c):= by
    simp only [ray,proj,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,integral_const_mul]
    have hc:= Measure.integral_comp_smul volume (fun p=> hat v (p+(t+y.re))) y.im
    simp only [Module.finrank_self,pow_one,smul_eq_mul,abs_inv,hat_shift hv] at hc
    congr 1
    convert hc using 1
    apply integral_congr_ae
    filter_upwards with q
    congr 1
    ring
  simp_rw [he]
  rw [integral_mul_const,hat_integral hu]
  ring
theorem pair_mass (hu:0 < u) (hv:0 < v) (h:y.im-x.im≠0) :
    ∫ z, ray u x z * ray v y z = c*c / |y.im-x.im|:= by
  have h' : (y-x).im≠0:= h
  rw [← show (y-x).im = y.im-x.im from rfl,← at_zero hu hv h',
    show (volume:Measure Param) = volume.prod volume from rfl,
    integral_prod _ (pair_int hu hv h),
    integral_prod _ (pair_int hu hv (show (y-x).im-(0:ℂ).im≠0 by simpa))]
  apply integral_congr_ae
  filter_upwards with q
  rw [← integral_add_right_eq_self (fun t=> ray u 0 (q,t) * ray v (y-x) (q,t))
    (x.re + q*x.im)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ray,proj,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,Complex.sub_re,
    Complex.sub_im]
  congr 2
  ring
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
def kernel (u v:ℝ) (x y:ℂ):= ∫ z, weight z * ray u x z * ray v y z
theorem kernel_pos (hu:0 < u) (hv:0 < v) (x y:ℂ) :
    0 ≤ kernel u v x y:= integral_nonneg fun _ =>
  mul_nonneg (mul_nonneg (wp _) (rp hu _ _)) (rp hv _ _)
theorem kernel_swap (u v:ℝ) (x y:ℂ):kernel u v x y = kernel v u y x:= by
  unfold kernel
  apply integral_congr_ae
  filter_upwards with z
  ring
theorem kernel_top (hu:0 < u) (hv:0 < v) (x y:ℂ) :
    kernel u v x y * v ≤ c*c:= by
  unfold kernel
  rw [← integral_mul_const,← wr_mass hu x]
  apply integral_mono ((weighted hu (cont_ray v y) x).mul_const _) (weighted_one hu x)
  intro z
  dsimp only
  rw [mul_assoc]
  apply mul_le_of_le_one_right (mul_nonneg (wp _) (rp hu _ _))
  exact (le_div_iff₀ hv).mp (hat_le hv _)
theorem support_geom (hu:0 < u) (hv:0 < v)
    (hz:weight z * ray u x z * ray v y z≠0) :
    ‖y-x‖ ≤ u+v+5*|y.im-x.im|:= by
  have hl:= left_ne_zero_of_mul hz
  have hm:= ws (left_ne_zero_of_mul hl)
  have hd:= project_diff hu hv (mul_ne_zero (right_ne_zero_of_mul hl) (right_ne_zero_of_mul hz))
  have h : |z.1*(y.im-x.im)| ≤ 4*|y.im-x.im|:= by rw [abs_mul]; gcongr
  have h' : |y.re-x.re| ≤ u+v+4*|y.im-x.im|:= by
    rw [abs_le] at hd h ⊢
    constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im (y-x)).trans (by
    rw [Complex.sub_re,Complex.sub_im]; linarith)
theorem kernel_zero (hu:0 < u) (hv:0 < v)
    (h:u+v+5*|y.im-x.im| < ‖y-x‖):kernel u v x y=0:= by
  unfold kernel
  rw [integral_eq_zero_of_ae]
  filter_upwards with z
  by_contra hn
  exact h.not_ge (support_geom hu hv hn)
theorem kernel_chord (hu:0 < u) (hv:0 < v) (x y:ℂ) :
    kernel u v x y * |y.im-x.im| ≤ c*c:= by
  by_cases h:y.im-x.im=0
  · rw [h,abs_zero,mul_zero]
    exact mul_self_nonneg _
  rw [← le_div_iff₀ (abs_pos.mpr h),← pair_mass hu hv h]
  apply integral_mono (weighted hu (cont_ray v y) x) (pair_int hu hv h)
  intro z
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (rp hu _ _)
    ((hat_le (by norm_num:(0:ℝ) < 4) _).trans (by norm_num))) (rp hv _ _)
theorem kernel_off (hu:0 < u) (hv:0 < v) (x y:ℂ) :
    kernel u v x y * ‖y-x‖ ≤ 7*(c*c):= by
  by_cases h:u+v+5*|y.im-x.im| < ‖y-x‖
  · rw [kernel_zero hu hv h,zero_mul]
    nlinarith
  have hx:= kernel_top hv hu y x
  rw [kernel_swap] at hx
  calc
    _ ≤ kernel u v x y * (u+v+5*|y.im-x.im|) :=
      mul_le_mul_of_nonneg_left (le_of_not_gt h) (kernel_pos hu hv ..)
    _ ≤ _:= by linarith [kernel_top hu hv x y,kernel_chord hu hv x y]
theorem kernel_main (hu:0 < u) (hv:0 < v) (h:y.im-x.im≠0) :
    |kernel u v x y - hat 4 (meet x y) * (c*c / |y.im-x.im|)| ≤
      (u+v)/|y.im-x.im| * (c*c / |y.im-x.im|):= by
  have hp:= pair_int hu hv h
  have hq:= weighted hu (cont_ray v y) x
  unfold kernel
  rw [← pair_mass hu hv h,← integral_const_mul,← integral_const_mul,
    ← integral_sub hq (hp.const_mul _)]
  apply le_trans (abs_integral_le_integral_abs ..)
  apply integral_mono (hq.sub (hp.const_mul _)).abs (hp.const_mul _)
  intro z
  simp only [Pi.sub_apply]
  rw [mul_assoc,← sub_mul,abs_mul,abs_of_nonneg (mul_nonneg (rp hu x z) (rp hv y z))]
  by_cases hz:ray u x z * ray v y z=0
  · rw [hz,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right ((hat_lip ..).trans (slope_le hu hv hz h))
    (mul_nonneg (rp hu _ _) (rp hv _ _))
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
def gap (r a:ℝ) (x y:ℂ) :=
  kernel r r x y - kernel r a x y - kernel a r x y + kernel a a x y
theorem gap_crude (hr:0 < r) (ha:r ≤ a) (x y:ℂ) :
    gap r a x y * max r ‖y-x‖ ≤ 14*(c*c):= by
  have hp:= hr.trans_le ha
  have h:gap r a x y ≤ kernel r r x y + kernel a a x y:= by
    unfold gap
    linarith only [kernel_pos hr hp x y,kernel_pos hp hr x y]
  apply (mul_le_mul_of_nonneg_right h (le_max_of_le_left hr.le)).trans
  rcases max_choice r ‖y-x‖ with e|e <;> rw [e,add_mul]
  · nlinarith only [kernel_top hr hr x y,kernel_top hp hp x y,
      mul_le_mul_of_nonneg_left ha (kernel_pos hp hp x y),mul_self_nonneg c]
  · linarith only [kernel_off hr hr x y,kernel_off hp hp x y]
set_option maxHeartbeats 1600000 in
theorem gap_large (hr:0 < r) (ha:r ≤ a) (h:4*a < ‖y-x‖) :
    gap r a x y * ‖y-x‖^2≤800*a*(c*c):= by
  have hp:= hr.trans_le ha
  have hD:= norm_nonneg (y-x)
  by_cases ht:10*|y.im-x.im| < ‖y-x‖
  · rw [gap,kernel_zero hr hr (by linarith),kernel_zero hr hp (by linarith),
      kernel_zero hp hr (by linarith),kernel_zero hp hp (by linarith)]
    simp only [sub_zero,add_zero,zero_mul]
    exact mul_nonneg (by positivity) (mul_self_nonneg _)
  have h₀:0 < |y.im-x.im|:= by linarith
  have hn:= abs_pos.mp h₀
  have e:gap r a x y≤(2*a)/|y.im-x.im| * (c*c / |y.im-x.im|) * 4:= by
    have h':= mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ha h₀.le) (div_nonneg (mul_self_nonneg c) h₀.le)
    unfold gap
    have h₁:= (abs_le.mp (kernel_main hr hr hn)).2
    have h₂:= (abs_le.mp (kernel_main hr hp hn)).1
    have h₃:= (abs_le.mp (kernel_main hp hr hn)).1
    have h₄:= (abs_le.mp (kernel_main hp hp hn)).2
    simp only [div_eq_mul_inv] at h' h₁ h₂ h₃ h₄ ⊢
    linarith only [h',h₁,h₂,h₃,h₄]
  calc
    _≤(2*a)/|y.im-x.im| * (c*c / |y.im-x.im|)*4 * (10*|y.im-x.im|)^2 :=
      mul_le_mul e (pow_le_pow_left₀ hD (le_of_not_gt ht) 2) (sq_nonneg _)
        (by have:= c_pos; positivity)
    _ = _:= by field_simp; ring
def toll (a t:ℝ):= min (1/t) (a/t^2)
theorem gap_toll (hr:0 < r) (ha:r ≤ a) (x y:ℂ) :
    gap r a x y≤800*(c*c) * toll a (max r ‖y-x‖):= by
  have ht:0 < max r ‖y-x‖:= lt_of_lt_of_le hr (le_max_left _ _)
  have hc:= gap_crude hr ha x y
  have hp:= mul_self_nonneg c
  rw [toll,mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · rw [← mul_div_assoc,le_div_iff₀ ht]
    linarith only [hc,hp]
  · rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos ht)]
    rcases lt_or_ge (4*a) ‖y-x‖ with h|h
    · rw [max_eq_right (by linarith)]
      linarith only [gap_large hr ha h]
    have hm:max r ‖y-x‖ ≤ 4*a:= max_le (by linarith) h
    rw [sq,← mul_assoc]
    apply (mul_le_mul hc hm ht.le (by positivity)).trans
    nlinarith only [mul_nonneg (hr.trans_le ha).le hp]
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
def total (E:Finset ℂ) (r:ℝ) (z:Param):= ∑ x ∈ E, ray r x z
def gram (r a:ℝ) (x y:ℂ) (z:Param) :=
  weight z * (ray r x z - ray a x z) * (ray r y z - ray a y z)
def error (E:Finset ℂ) (r a:ℝ) (z:Param) :=
  weight z * (total E r z - total E a z)^2
theorem gram_int (hr:0 < r) (ha:0 < a) (x y:ℂ) :
    Integrable (gram r a x y)∧(∫ z, gram r a x y z) = gap r a x y:= by
  have e:gram r a x y = fun z=> (weight z * ray r x z * ray r y z -
      weight z * ray r x z * ray a y z) -
      (weight z * ray a x z * ray r y z - weight z * ray a x z * ray a y z):= by
    funext z; unfold gram; ring
  rw [e]
  have h₁:= weighted hr (cont_ray r y) x
  have h₂:= weighted hr (cont_ray a y) x
  have h₃:= weighted ha (cont_ray r y) x
  have h₄:= weighted ha (cont_ray a y) x
  refine ⟨(h₁.sub h₂).sub (h₃.sub h₄),?_⟩
  apply (integral_sub' (h₁.sub h₂) (h₃.sub h₄)).trans
  rw [integral_sub' h₁ h₂,integral_sub' h₃ h₄,gap]
  unfold kernel
  ring
theorem error_int (E:Finset ℂ) (hr:0 < r) (ha:r ≤ a) :
    Integrable (error E r a) ∧
    (∫ z, error E r a z)≤800*(c*c) *
      ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖):= by
  have e:error E r a = fun z=> ∑ x ∈ E, ∑ y ∈ E, gram r a x y z:= by
    funext z
    simp only [error,gram,total,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,sq]
    ring
  have hm (x y:ℂ):= gram_int hr (hr.trans_le ha) x y
  have hx (x:ℂ):Integrable (fun z=> ∑ y ∈ E, gram r a x y z) :=
    integrable_finsetSum _ (fun y _=> (hm x y).1)
  rw [e]
  refine ⟨integrable_finsetSum _ (fun x _=> hx x),?_⟩
  rw [integral_finsetSum _ (fun x _=> hx x),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [integral_finsetSum _ (fun y _=> (hm x y).1),Finset.mul_sum]
  exact Finset.sum_le_sum fun y _=> (hm x y).2.trans_le (gap_toll hr ha x y)
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
def plaque (r:ℝ) (w z:Param) :=
  hat (r/16) (z.1 + -w.1) * hat (r/16) (z.2 + -w.2)
theorem plaque_int (hr:0 < r) (w:Param) :
    Integrable (plaque r w) ∧ ∫ z, plaque r w z = c*c:= by
  have h:0 < r/16:= by positivity
  constructor
  · apply compact_bound (a:= r/16 + |w.1|) (b:= r/16 + |w.2|)
      (by unfold plaque hat bump; fun_prop)
    intro z hz
    have ht:= hat_support h (left_ne_zero_of_mul hz)
    have hu:= hat_support h (right_ne_zero_of_mul hz)
    rw [← sub_eq_add_neg] at ht hu
    constructor
    · linarith [abs_sub_abs_le_abs_sub z.1 w.1]
    · linarith [abs_sub_abs_le_abs_sub z.2 w.2]
  · rw [show (volume:Measure Param) = volume.prod volume from rfl,
      show plaque r w = fun z=> (fun t=> hat (r/16) (t + -w.1)) z.1 *
        (fun t=> hat (r/16) (t + -w.2)) z.2 from rfl]
    exact (integral_prod_mul (fun t=> hat (r/16) (t + -w.1))
      (fun t=> hat (r/16) (t + -w.2))).trans (by rw [hat_shift h,hat_shift h])
variable {w:Param}
theorem plaque_support (hr:0 < r) (h:plaque r w z≠0) :
    |z.1-w.1| ≤ r/16 ∧ |z.2-w.2| ≤ r/16:= by
  simp only [sub_eq_add_neg]
  exact ⟨hat_support (by positivity) (left_ne_zero_of_mul h),
    hat_support (by positivity) (right_ne_zero_of_mul h)⟩
theorem ray_ge (hr:0 < r) (h:plaque r w z≠0) (hx : ‖x‖ ≤ 2)
    (hp : |proj x w| ≤ r/4):1/(2*r) ≤ ray r x z:= by
  have hm:= (Complex.abs_im_le_norm x).trans hx
  obtain ⟨h₁,h₂⟩:= plaque_support hr h
  apply hat_ge hr
  have h3 : |(z.1-w.1)*x.im| ≤ r/16*2:= by rw [abs_mul]; gcongr
  unfold proj at hp ⊢
  rw [abs_le] at hp h₂ h3 ⊢
  constructor <;> linarith
def inside (E:Finset ℂ) (r:ℝ) (w:Param) :=
  E.filter fun x=> |proj x w| ≤ r/4
structure Mark (E:Finset ℂ) (r a:ℝ) (x y:ℂ) (w:Param):Prop where
  slope : |w.1| ≤ 1
  f:x ∈ inside E r w
  s:y ∈ inside E r w
  high:E.card*(4*r) ≤ a * (inside E r w).card
theorem total_nonneg (E:Finset ℂ) (hr:0 < r) (z:Param) :
    0 ≤ total E r z:= Finset.sum_nonneg fun _ _=> rp hr _ _
theorem high (hr:0 < r) (ha:0 < a) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    (h:plaque r w z≠0) (hm:Mark E r a x y w) :
    2 * total E a z ≤ total E r z:= by
  calc
    _≤2 * ∑ _x ∈ E, 1/a:= mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun _ _=> hat_le ha _)) zero_le_two
    _ ≤ ∑ _x ∈ inside E r w, 1/(2*r):= by
      rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
      field_simp
      linarith [hm.high]
    _ ≤ ∑ x ∈ inside E r w, ray r x z :=
      Finset.sum_le_sum fun x hx=> ray_ge hr h (he x (Finset.mem_filter.mp hx).1)
        (Finset.mem_filter.mp hx).2
    _ ≤ _:= Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      fun _ _ _=> rp hr _ _
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
theorem marked_near (hr:0 < r) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    {w:Param} (hm:Mark E r a x y w) (z:Param) :
    plaque r w z≤1024 * (ray r x z * ray r y z):= by
  by_cases h:plaque r w z=0
  · rw [h]
    exact mul_nonneg (by norm_num) (mul_nonneg (rp hr _ _) (rp hr _ _))
  have hp (t):hat (r/16) t≤32 * (1/(2*r)):= (hat_le (by positivity) _).trans_eq (by ring)
  have hf (p) (h' : p ∈ inside E r w):= ray_ge hr h (he _ (Finset.mem_filter.mp h').1)
    (Finset.mem_filter.mp h').2
  calc
    _≤32*ray r x z * (32*ray r y z):= mul_le_mul
      ((hp _).trans (by gcongr; exact hf _ hm.f)) ((hp _).trans (by gcongr; exact hf _ hm.s))
      (hat_pos (by positivity) _) (mul_nonneg (by norm_num) (rp hr _ _))
    _ = _:= by ring
open Finset in
set_option maxHeartbeats 1600000 in
theorem mark_sum (hr:0 < r) (hr' : r≤1) (ha:r ≤ a)
    (he : ∀ x ∈ E, ‖x‖ ≤ 2) {S:Finset Segment} {W:Segment → Param}
    (hM : ∀ p ∈ S, Mark E r a p.1 p.2 (W p)) (z:Param) :
    ∑ p ∈ S, plaque r (W p) z≤32768 * error E r a z:= by
  have hsub:S ⊆ E ×ˢ E:= by
    intro p hp
    exact mem_product.mpr ⟨(mem_filter.mp (hM p hp).f).1,(mem_filter.mp (hM p hp).s).1⟩
  by_cases h : ∀ p ∈ S, plaque r (W p) z=0
  · rw [sum_eq_zero h]
    exact mul_nonneg (by norm_num) (mul_nonneg (wp _) (sq_nonneg _))
  push Not at h
  obtain ⟨p,hp,h⟩:= h
  have hw:1/8 ≤ weight z:= by
    have hb : |z.1| ≤ (4:ℝ)/2:= by
      linarith [abs_sub_abs_le_abs_sub z.1 (W p).1,(plaque_support hr h).1,(hM p hp).slope]
    simpa only [weight,show (2:ℝ)*4=8 by norm_num] using hat_ge (by norm_num:(0:ℝ)<4) hb
  have ht:total E r z≤2*(total E r z-total E a z):= by
    linarith [high hr (hr.trans_le ha) he h (hM p hp)]
  calc
    _ ≤ ∑ p ∈ S, 1024 * (ray r p.1 z * ray r p.2 z) :=
      sum_le_sum fun _ hp=> marked_near hr he (hM _ hp) z
    _ ≤ ∑ p ∈ E ×ˢ E, 1024 * (ray r p.1 z * ray r p.2 z) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg (rp hr _ _) (rp hr _ _))
    _=1024*(total E r z)^2:= by
      rw [← mul_sum,sum_product,total,sq,sum_mul]
      simp only [mul_sum]
    _≤1024 * (2*(total E r z-total E a z))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (total_nonneg E hr _) ht 2) (by norm_num)
    _=32768 * (1/8*(total E r z-total E a z)^2):= by ring
    _ ≤ _:= mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) (by norm_num)
open Finset in
set_option maxHeartbeats 1600000 in
theorem crowded (hr:0 < r) (hr' : r≤1) (ha:r ≤ a)
    (he : ∀ x ∈ E, ‖x‖ ≤ 2) {S:Finset Segment}
    (hM : ∀ p ∈ S, ∃ w, Mark E r a p.1 p.2 w) :
    (S.card:ℝ)≤30000000 * ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖):= by
  choose! W hw using hM
  have hi:= error_int E hr ha
  have h:= integral_mono (integrable_finsetSum S (fun p _=> (plaque_int hr (W p)).1))
    (hi.1.const_mul 32768) (mark_sum hr hr' ha he hw)
  rw [integral_finsetSum S (fun p _=> (plaque_int hr (W p)).1)] at h
  simp only [(plaque_int hr _).2,sum_const,nsmul_eq_mul] at h
  have heq:= integral_const_mul (μ:= (volume:Measure Param)) (32768:ℝ) (error E r a)
  apply le_trans (b:= 26214400 * ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖))
  · apply le_of_mul_le_mul_right _ (show 0 < c*c by have:= c_pos; positivity)
    change (S.card:ℝ)*(c*c) ≤ ∫ z, 32768*error E r a z at h
    rw [heq] at h
    linarith [hi.2]
  · apply mul_le_mul_of_nonneg_right (by norm_num)
    exact sum_nonneg fun _ _=> sum_nonneg fun _ _=> by
      have:= hr.trans_le ha
      unfold toll
      positivity
end Erdos89.Shade
end
end
section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
open Finset Spin
variable {S:Finset Segment} {d:ℕ}
-- FullCut
def wedge (v w:ℂ):ℝ:= v.im*w.re - v.re*w.im
def Tube (p:Segment) (x:ℂ) (b:ℝ):Prop :=
  |wedge (vec p) (x - p.1)| ≤ b * ‖vec p‖
def massStrip (E:Finset ℂ) (p:Segment) (b:ℝ) :=
  (E.filter fun x=> Tube p x b).card
def Thick (E:Finset ℂ) (r a:ℝ) (p:Segment):Prop :=
  p ∈ E.offDiag∧(E.card:ℝ) * (4*r) ≤ a * massStrip E p (r/8)
set_option maxHeartbeats 1600000 in
theorem tube_mark {p:Segment} (hr:0 < r) (ha:r ≤ a)
    (ht:Thick E r a p) (h : |(vec p).re| ≤ |(vec p).im|) :
    ∃ w, Mark E r a p.1 p.2 w:= by
  have hm:= (Complex.norm_le_abs_re_add_abs_im (vec p)).trans
    (show _≤2*|(vec p).im| by linarith only [h])
  have hp:0 < |(vec p).im|:= by linarith [norm_pos_iff.mpr (vec_ne_zero ht.1)]
  let t:= -(vec p).re/(vec p).im
  let w:Param:= (t,-(p.1.re+t*p.1.im))
  have he (x:ℂ):proj x w * (vec p).im = wedge (vec p) (x - p.1):= by
    simp only [proj,w,t,wedge,Complex.sub_re,Complex.sub_im]
    field_simp [abs_pos.mp hp]
    ring
  have hx:proj p.1 w=0:= by simp [proj,w]
  have hy:proj p.2 w=0:= (mul_eq_zero.mp (show proj p.2 w * (vec p).im=0 by
    rw [he]; unfold wedge vec; ring)).resolve_right (abs_pos.mp hp)
  have hu:= mem_offDiag.mp ht.1
  refine ⟨w,?_,mem_filter.mpr ⟨hu.1,by rw [hx,abs_zero]; positivity⟩,
    mem_filter.mpr ⟨hu.2.1,by rw [hy,abs_zero]; positivity⟩,ht.2.trans ?_⟩
  · change |t| ≤ 1
    unfold t
    rw [abs_div,abs_neg,div_le_iff₀ hp,one_mul]
    exact h
  · apply mul_le_mul_of_nonneg_left _ (hr.trans_le ha).le
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩:= mem_filter.mp hx
    refine mem_filter.mpr ⟨hx,?_⟩
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_mul, he]
    exact hx'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hm hr.le])
def turn (p:Segment):Segment:= (p.1 * Complex.I,p.2 * Complex.I)
theorem turn_inj:Function.Injective turn:= fun _ _ h=> Prod.ext
  (mul_right_cancel₀ Complex.I_ne_zero (Prod.mk.inj h).1)
  (mul_right_cancel₀ Complex.I_ne_zero (Prod.mk.inj h).2)
set_option maxHeartbeats 1600000 in
theorem turn_thick {p:Segment} (hr:0 < r) (ha:r ≤ a) (ht:Thick E r a p) :
    Thick (E.image (· * Complex.I)) r a (turn p):= by
  have hi:Function.Injective (fun x:ℂ=> x*Complex.I) :=
    fun _ _=> mul_right_cancel₀ Complex.I_ne_zero
  obtain ⟨hx,hy,hn⟩:= mem_offDiag.mp ht.1
  refine ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,hi.ne hn⟩,?_⟩
  rw [card_image_of_injective _ hi]
  apply ht.2.trans
  apply mul_le_mul_of_nonneg_left _ (hr.trans_le ha).le
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn _ _ hi.injOn
  intro x h
  obtain ⟨hx,he⟩:= mem_filter.mp h
  refine mem_filter.mpr ⟨mem_image_of_mem _ hx,?_⟩
  change Tube (turn p) (x*Complex.I) _
  have ev:vec (turn p) = vec p * Complex.I:= (sub_mul ..).symm
  unfold Tube
  rw [ev,norm_mul,Complex.norm_I,mul_one,
    show x*Complex.I - (turn p).1=(x-p.1)*Complex.I by rw [sub_mul]; rfl,
    show wedge (vec p * Complex.I) ((x-p.1)*Complex.I) = wedge (vec p) (x-p.1) by
      simp only [wedge,Complex.mul_I_re,Complex.mul_I_im]; ring]
  exact he
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
open Finset Spin
variable {S:Finset Segment} {d:ℕ}
def energy (E:Finset ℂ) (r a:ℝ) :=
  ∑ x ∈ E, ∑ y ∈ E, toll a (max r ‖y-x‖)
theorem turn_energy (E:Finset ℂ) (r a:ℝ) :
    energy (E.image (· * Complex.I)) r a = energy E r a:= by
  have hi:Function.Injective (fun x:ℂ=> x*Complex.I) :=
    fun _ _=> mul_right_cancel₀ Complex.I_ne_zero
  rw [energy,energy,sum_image hi.injOn]
  apply sum_congr rfl
  intro x _
  rw [sum_image hi.injOn]
  simp only [← sub_mul,norm_mul,Complex.norm_I,mul_one]
set_option maxHeartbeats 1600000 in
theorem thick_cost (hr:0 < r) (hr' : r≤1) (ha:r ≤ a) (he : ∀ x ∈ E, ‖x‖ ≤ 2)
    (ht : ∀ p ∈ S, Thick E r a p):(S.card:ℝ)≤60000000*energy E r a:= by
  let P (p:Segment):= |(vec p).re| ≤ |(vec p).im|
  let A:= S.filter P
  let T:= S.filter fun p=> ¬P p
  have h₁:(A.card:ℝ)≤30000000*energy E r a:= crowded hr hr' ha he
    (fun p hp=> tube_mark hr ha (ht p (mem_filter.mp hp).1) (mem_filter.mp hp).2)
  have h₂:(T.card:ℝ)≤30000000*energy E r a:= by
    rw [← turn_energy,← card_image_of_injective _ turn_inj]
    apply crowded hr hr' ha
    · intro y hy
      obtain ⟨x,hx,rfl⟩:= mem_image.mp hy
      simpa using he x hx
    intro p hp
    obtain ⟨p,hp',rfl⟩:= mem_image.mp hp
    obtain ⟨hp,h⟩:= mem_filter.mp hp'
    apply tube_mark hr ha (turn_thick hr ha (ht _ hp))
    rw [show vec (turn p) = vec p * Complex.I from (sub_mul ..).symm,
      Complex.mul_I_re,Complex.mul_I_im,abs_neg]
    exact le_of_not_ge h
  have eq:A.card + T.card = S.card:= card_filter_add_card_filter_not ..
  rw [← eq,Nat.cast_add]
  linarith
theorem toll_nonneg (ha:0 ≤ a) (hr:0 < r):0 ≤ toll a r:= by
  unfold toll; positivity
theorem toll_anti (ha:0 ≤ a) (hr:0 < r) (h:r ≤ u):toll a u ≤ toll a r:= by
  unfold toll; gcongr
end Erdos89.Shade
end
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ComplexConjugate
namespace Erdos89.Shade
variable {x y:ℂ} {r u v a b:ℝ} {z:ℝ × ℝ} {E:Finset ℂ}
open Finset Spin
variable {S:Finset Segment} {d:ℕ}
theorem wedge_norm (x y:ℂ) : ‖y*conj x - conj y*x‖ = 2*|wedge x y|:= by
  have he:y*conj x - conj y*x = -2*Complex.I*(wedge x y:ℂ):= by
    apply Complex.ext <;> simp [wedge,Complex.mul_re,Complex.mul_im]; ring
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  norm_num
variable {p:Comparison} {P:Finset ℂ} {i:Bool} {m:ℕ}
end Erdos89.Shade
end
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89.Spin
open Motion
variable {i:Bool} {P T:Finset ℂ} {g h:Motion} {x y u s:ℂ}
  {A E:Finset Comparison} {r z:Comparison} {d b B n k' U:ℕ}
variable {v a l C η F:ℝ}
open Shade
def fiber (i:Bool) (A:Finset Comparison) (g:Motion) :=
  A.filter fun r=> move i r = g
theorem mem_fiber:r ∈ fiber i A g ↔ r ∈ A ∧ move i r = g:= mem_filter
theorem source_fiber (ha:A ⊆ All P) (hi:r ∈ fiber i A g) :
    r.1∈(dom i P g).offDiag:= by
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
theorem twin_mem {p:Segment} (hp:p∈(dom i P g).offDiag) (hg : ‖g.u‖ = 1) :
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
    (fiber i (All P) g).image Prod.fst=(dom i P g).offDiag:= by
  ext p
  exact ⟨fun h=> by
    obtain ⟨r,hr,rfl⟩:= mem_image.mp h
    exact source_fiber Subset.rfl hr, fun h=> mem_image.mpr ⟨_,twin_mem h hg,rfl⟩⟩
theorem fiber_count (P:Finset ℂ) (i:Bool) (hg : ‖g.u‖ = 1) :
    (fiber i (All P) g).card = freq i P g * (freq i P g - 1):= by
  rw [← card_image_iff.mpr (source_inj (P:= P) Subset.rfl i g),fiber_source P i hg,
    offDiag_card, Nat.mul_sub, Nat.mul_one, freq]
theorem fiber_sq (P:Finset ℂ) (i:Bool) (hg : ‖g.u‖ = 1) (h:2 ≤ freq i P g) :
    (freq i P g:ℝ)^2≤2*(fiber i (All P) g).card:= by
  rw [fiber_count P i hg]
  exact_mod_cast (show freq i P g ^ 2≤2*(freq i P g*(freq i P g-1)) by
    rw [sq]
    nlinarith only [Nat.mul_le_mul_left (freq i P g) (show freq i P g≤2*(freq i P g-1) by omega)])
end Erdos89.Spin
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Motion
variable {C H:ℝ} {P:Finset ℂ} {G:Finset Motion}
-- Selective
theorem log_scale {n:ℕ} (hn:(1:ℝ) ≤ n):1/2 ≤ L n:= by
  rw [L,Real.log_mul (by norm_num) (by linarith:(n:ℝ)≠0)]
  linarith [Real.log_nonneg hn,Real.log_two_gt_d9]
theorem log_scale_nonneg (n:ℕ):0 ≤ L n:= by
  by_cases hn:n=0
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
variable {P:Finset ℂ} {S:Finset Comparison} {G:Finset Motion} {C H:ℝ}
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
    ‖g.u‖ = 1∧2 ≤ mass P g:= by
  obtain ⟨z,hz,rfl⟩:= mem_image.mp hg
  exact ⟨unit (hs hz),by unfold mass; exact_mod_cast k_ge_two (hs hz)⟩
theorem SparseCount.energy_le (hC:SparseCount C) (hc:0 ≤ C) (P:Finset ℂ) :
    (energy P:ℝ)≤16*C*P.card^3*L P.card:= by
  have ht:= image_scale (Subset.refl (all P))
  exact (count_motions (Subset.refl (all P))).trans
    (hC.second hc (fun _ h=> (ht _ h).1) (fun _ h=> (ht _ h).2))
end Erdos89.Motion
end
end
section
noncomputable section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace Erdos89
-- Asymptotics
theorem log_le_L {n:ℕ} (hn:1 ≤ n):Real.log (n:ℝ) ≤ L n:= by
  exact Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α:= ℝ) n])
theorem L_pos {n:ℕ} (hn:1 ≤ n):0 < L n:= by
  apply Real.log_pos
  have:1≤(n:ℝ):= by exact_mod_cast hn
  linarith
theorem L_mono {n m:ℕ} (hn:1 ≤ n) (h:n ≤ m):L n ≤ L m:= by
  unfold L
  apply Real.log_le_log (by positivity)
  gcongr
theorem L_le_log {n:ℕ} (hn:2 ≤ n):L n≤2 * Real.log (n:ℝ):= by
  have h:(2:ℝ) ≤ n:= by exact_mod_cast hn
  unfold L
  rw [Real.log_mul (by norm_num) (by positivity), two_mul]
  exact add_le_add_left (Real.log_le_log (by norm_num) h) _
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
variable {A B P:Finset ℂ} {G:Finset Motion} {C:ℝ}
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
    have hj' : 2≤(matchesOf (A ×ˢ B) g).card:= by exact_mod_cast hj
    exact_mod_cast (show (matchesOf (A ×ˢ B) g).card ^ 2 ≤
      2 * ((cross A B).filter fun z=> ofPair z = g).card by
        rw [sq]
        have hm:= Nat.mul_le_mul_left (matchesOf (A ×ˢ B) g).card hj'
        omega)
  positivity
theorem SparseCount.energy_sub (hC:SparseCount C) (hc:0 ≤ C) (ha:A ⊆ P) :
    (energy A:ℝ)≤16*C*A.card^3*L P.card:= by
  apply (hC.energy_le hc A).trans
  by_cases h:1 ≤ A.card
  · exact mul_le_mul_of_nonneg_left (L_mono h (card_le_card ha)) (by positivity)
  have h' : A.card=0:= by omega
  simp [h']
theorem SparseCount.cross_bound (hC:SparseCount C) (hc:0 ≤ C)
    (ha:A ⊆ P) (hb:B ⊆ P) :
    ((cross A B).card:ℝ) ≤
      16*C*L P.card * ((A.card:ℝ)*B.card) * Real.sqrt ((A.card:ℝ)*B.card):= by
  have hl:= log_scale_nonneg P.card
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide:(2:ℕ)≠0)).mp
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
    (∑ g ∈ G, charge A B g)≤32*C*L P.card * ((A.card:ℝ)*B.card):= by
  unfold charge
  rw [← sum_div]
  have hl:= log_scale_nonneg P.card
  by_cases h:(A.card:ℝ) * B.card=0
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
open Finset
open scoped Classical
namespace Erdos89
open Motion
variable {V ι:Type*} [NormedAddCommGroup V] [Fintype ι] [DecidableEq ι]
-- GridLabels
structure Axes (V ι:Type*) [NormedAddCommGroup V] where
  coord:ι → (V →+ ℝ)
  proj : ∀ i x, |coord i x| ≤ ‖x‖
  norm : ∀ x r, 0 ≤ r → (∀ i, |coord i x| ≤ r) → ‖x‖ ≤ 2*r
namespace Axes
variable (e:Axes V ι)
def plane:Axes ℂ Bool where
  coord i:= if i then Complex.reCLM.toLinearMap.toAddMonoidHom
             else Complex.imCLM.toLinearMap.toAddMonoidHom
  proj i x:= by cases i <;> first | exact Complex.abs_im_le_norm x | exact Complex.abs_re_le_norm x
  norm x r _ h:= by
    have hr : |x.re| ≤ r:= h true
    have hi : |x.im| ≤ r:= h false
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
def realAxes (ι:Type*) [Fintype ι]:Axes (ι → ℝ) ι where
  coord i:= AddMonoidHom.mk' (fun x=> x i) (fun _ _=> rfl)
  proj i x:= by simpa using norm_le_pi_norm x i
  norm x r hr h:= (pi_norm_le_iff_of_nonneg (by linarith:0≤2*r)).mpr
    fun i=> by have ht : |x i| ≤ r:= h i; rw [Real.norm_eq_abs]; linarith
def cell (x:V):ι → ℤ:= fun i=> ⌊e.coord i x⌋
omit [DecidableEq ι] [Fintype ι] in
theorem near {x y:V} (h:e.cell x = e.cell y) : ‖x-y‖ ≤ 2:= by
  apply (e.norm _ 1 zero_le_one ?_).trans_eq (mul_one _)
  intro i
  rw [map_sub,abs_le]
  have he : ⌊e.coord i x⌋ = ⌊e.coord i y⌋:= congrFun h i
  have h₁:= Int.lt_floor_add_one (e.coord i x)
  have h₂:= Int.floor_le (e.coord i x)
  rw [he] at h₁ h₂
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y)]
omit [DecidableEq ι] [Fintype ι] in
theorem gap (x y:V) (i:ι) : |((e.cell x i - e.cell y i:ℤ):ℝ)| ≤ ‖x-y‖ + 1:= by
  have ht:= e.proj i (x-y)
  rw [map_sub,abs_le] at ht
  rw [Int.cast_sub,abs_le]
  unfold cell
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y),
    Int.lt_floor_add_one (e.coord i x),Int.floor_le (e.coord i x)]
omit [DecidableEq ι] [Fintype ι] in
theorem sum_gap (x y z t:V) (i:ι) :
    |(((e.cell x+e.cell y) i - (e.cell z+e.cell t) i:ℤ):ℝ)| ≤ ‖x+y-(z+t)‖ + 2:= by
  have ht:= e.proj i (x+y-(z+t))
  rw [map_sub,map_add,map_add,abs_le] at ht
  simp only [Int.cast_sub,Pi.add_apply,Int.cast_add,abs_le,cell]
  constructor <;> linarith [Int.lt_floor_add_one (e.coord i y),Int.floor_le (e.coord i y),
    Int.lt_floor_add_one (e.coord i x),Int.floor_le (e.coord i x),
    Int.lt_floor_add_one (e.coord i z),Int.floor_le (e.coord i z),
    Int.lt_floor_add_one (e.coord i t),Int.floor_le (e.coord i t)]
end Axes
def gridCount (ι:Type*) [Fintype ι] (m:ℕ):ℝ:= (2*(m:ℝ)+1)^(Fintype.card ι)
theorem gridCount_one (ι:Type*) [Fintype ι] (m:ℕ):1 ≤ gridCount ι m :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) m])
theorem grid_card {A:Finset (ι → ℤ)} {m:ℕ}
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ i, |((x i - y i:ℤ):ℝ)| ≤ m) :
    (A.card:ℝ) ≤ gridCount ι m:= by
  rcases eq_empty_or_nonempty A with he | ⟨y,hy⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact zero_le_one.trans (gridCount_one _ _)
  let I:= fun i=> Icc (y i - (m:ℤ)) (y i + m)
  have hs:A ⊆ Fintype.piFinset I:= by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have he : |x i-y i| ≤ (m:ℤ):= by exact_mod_cast h x hx y hy i
    have:= abs_le.mp he
    apply mem_Icc.mpr
    omega
  have hc (i):(I i).card=2*m+1:= by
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
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
-- TwoCheap
def disk (P:Finset ℂ) (x:ℂ) (u:ℝ):= P.filter fun y=> ‖y-x‖ ≤ u
def Spread (P:Finset ℂ) (H v s:ℝ):Prop :=
  ∀ x:ℂ, ∀ u:ℝ, v ≤ u → ((disk P x u).card:ℝ) ≤ H*u^s
theorem Spread.mono (h:Spread P H v s) (he:E ⊆ P) :
    Spread E H v s:= fun x u hu =>
  le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ he))) (h x u hu)
abbrev Label:= Bool → ℤ
def label (u:ℝ) (x:ℂ):= Axes.plane.cell (u⁻¹ • x)
def labels (P:Finset ℂ) (u:ℝ):= P.image (label u)
theorem label_diam (hu:0 < u) (he:label u x = label u y) : ‖x-y‖ ≤ 2*u:= by
  have h:= Axes.plane.near he
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu,inv_mul_le_iff₀ hu] at h
  linarith
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
theorem log2_le (hn:1 ≤ n):(Nat.log 2 n:ℝ)≤2*Real.log n:= by
  have hk:(2:ℝ) ^ Nat.log 2 n ≤ n:= by
    exact_mod_cast Nat.pow_log_le_self 2 (show n≠0 by omega)
  have he:= Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at he
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:= ℝ) (Nat.log 2 n)]
theorem many_scales (hn:1 ≤ n) (hv:0 < v) (ht:1 ≤ v*n) :
    ∃ k:ℕ, (k:ℝ)+1≤8*L n∧2 ≤ v*2^k:= by
  refine ⟨Nat.log 2 n + 2,?_,?_⟩
  · push_cast
    linarith [log2_le hn,log_le_L hn,log_scale (n:=n) (by exact_mod_cast hn)]
  · have hh:(n:ℝ) < 2 ^ (Nat.log 2 n + 1):= by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide:1 < 2) n
    rw [show Nat.log 2 n + 2 = Nat.log 2 n + 1 + 1 from rfl,pow_succ]
    nlinarith [mul_lt_mul_of_pos_left hh hv]
variable {α:Type*} {A:Finset α} {f wgt:α → ℝ}
theorem ring_sum {M:ℝ} (hv:0 < v) (_hM:0 ≤ M)
    (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (h₀ : ∑ i ∈ A.filter (fun i=> f i ≤ v), wgt i ≤ M)
    (h : ∀ r:ℝ, v ≤ r →
      ∑ i ∈ A.filter (fun i=> r < f i ∧ f i ≤ r*2), wgt i ≤ M) (k:ℕ) :
    ∑ i ∈ A.filter (fun i=> f i ≤ v*2^k), wgt i≤(k+1:ℝ)*M:= by
  induction k with
  | zero=> simpa using h₀
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← sum_filter_add_sum_filter_not _ (fun i=> f i ≤ v*2^k)]
    have hle:v ≤ v*2^k:= le_mul_of_one_le_right hv.le (one_le_pow₀ (by norm_num))
    push_cast
    rw [add_mul,one_mul]
    apply add_le_add
    · exact (sum_le_sum_of_subset_of_nonneg (fun i hi=> by
        obtain ⟨hi,hf⟩:= mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hf⟩)
        (fun i hi _=> hw i (mem_filter.mp hi).1)).trans ih
    · rw [filter_filter]
      simpa only [not_le,and_comm] using h _ hle
theorem whole_sum {M:ℝ} (hn:1 ≤ n) (hv:0 < v) (ht:1 ≤ v*n) (hM:0 ≤ M)
    (hb : ∀ i ∈ A, f i≤2) (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (h₀ : ∑ i ∈ A.filter (fun i=> f i ≤ v), wgt i ≤ M)
    (h : ∀ r:ℝ, v ≤ r →
      ∑ i ∈ A.filter (fun i=> r < f i ∧ f i ≤ r*2), wgt i ≤ M) :
    ∑ i ∈ A, wgt i≤8*L n*M:= by
  obtain ⟨k,hk,hv'⟩:= many_scales hn hv ht
  have hs:= ring_sum hv hM hw h₀ h k
  rw [filter_eq_self.mpr (fun i hi=> (hb i hi).trans hv')] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hk hM)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {α:Type*} {A:Finset α} {f wgt:α → ℝ}
set_option maxHeartbeats 1600000 in
theorem decay_sum {M D:ℝ} (hn:1 ≤ n) (hv:0 < v) (ht:1 ≤ v*n) (hM:0 ≤ M)
    (hD:0 ≤ D) (hs:0 ≤ s) (hs' : s≤2)
    (hb : ∀ i ∈ A, f i≤2) (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (hd : ∀ i ∈ A, wgt i * (max v (f i))^s ≤ D)
    (h : ∀ r:ℝ, v ≤ r → ((A.filter fun i=> f i ≤ r).card:ℝ) ≤ M*r^s) :
    ∑ i ∈ A, wgt i≤32*L n*M*D:= by
  have ht' {T:Finset α} (hT:T ⊆ A) (r:ℝ) (hr:v ≤ r)
      (he : ∀ i ∈ T, r ≤ max v (f i) ∧ f i ≤ r*2) :
      ∑ i ∈ T, wgt i≤4*M*D:= by
    have hr':= hv.trans_le hr
    have hc:(T.card:ℝ) ≤ M*(r*2)^s :=
      (Nat.cast_le.mpr (card_le_card (fun i hi=> mem_filter.mpr
        ⟨hT hi,(he i hi).2⟩))).trans (h _ (by linarith))
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hr' s)
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ T, D:= sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_left (rpow_le_rpow hr'.le (he i hi).1 hs) (hw i (hT hi))).trans
          (hd i (hT hi))
      _ ≤ M*(r*2)^s*D:= by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc hD
      _ ≤ M*(r^s*4)*D:= by
        rw [mul_rpow hr'.le (by norm_num:(0:ℝ)≤2)]
        have hh:(2:ℝ)^s≤4 :=
          (rpow_le_rpow_of_exponent_le (by norm_num) hs').trans (by norm_num)
        gcongr
      _ = _:= by ring
  rw [show 32*L n*M*D=8*L n*(4*M*D) by ring]
  apply whole_sum hn hv ht (by positivity) hb hw
  · exact ht' (filter_subset ..) v le_rfl fun i hi =>
      ⟨le_max_left ..,by linarith [(mem_filter.mp hi).2]⟩
  intro r hr
  exact ht' (filter_subset ..) r hr fun i hi =>
    ⟨le_max_of_le_right (mem_filter.mp hi).2.1.le,(mem_filter.mp hi).2.2⟩
theorem toll_decay {t:ℝ} (ha:0 < a) (ht:0 < t) :
    Shade.toll a t * t^(1.05:ℝ) ≤ a^(0.05:ℝ):= by
  rcases le_total t a with h | h
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (rpow_nonneg ht.le (1.05:ℝ))).trans
    apply le_trans _ (rpow_le_rpow ht.le h (by norm_num:(0:ℝ)≤0.05))
    rw [show (1.05:ℝ)=1+0.05 by norm_num,rpow_add ht,rpow_one]
    apply le_of_eq; field_simp
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg ht.le (1.05:ℝ))).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have he:(1:ℝ)=0.05+0.95:= by norm_num
    have ht' : (2:ℝ)=0.95+1.05:= by norm_num
    calc
      _ = a^(0.05:ℝ)*a^(0.95:ℝ)*t^(1.05:ℝ):= by rw [← rpow_add ha,← he,rpow_one]
      _ ≤ a^(0.05:ℝ)*t^(0.95:ℝ)*t^(1.05:ℝ):= by gcongr
      _ = _:= by rw [mul_assoc,← rpow_add ht,← ht',rpow_two]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
theorem large_log (h:P.card ≤ n):L P.card ≤ L n:= by
  by_cases he:P.card=0
  · simpa [he,L] using log_scale_nonneg n
  exact L_mono (by omega) h
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {K:ℝ}
theorem floor_twice (ht:2 ≤ u):u≤2*⌊u⌋₊:= by
  linarith [Nat.lt_floor_add_one u]
structure LowScale (K F:ℝ) (n:ℕ):Prop where
  big:100 ≤ F
  wide:F^400 ≤ K
  small:K^2 ≤ n
  logs:L n ≤ F
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {K:ℝ}
def LowCost (M:ℝ):Prop :=
  ∀ {P:Finset ℂ} {A:Finset Comparison} {B n:ℕ} {K F:ℝ},
    LowScale K F n → P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) → Spread P (n*F) K⁻¹ 1.05 →
    A ⊆ All P → (∀ r ∈ A, LineCap P B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i P (move i r):ℝ) ≤ K*F^50) →
    (A.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
-- RoundTone
def Small (P:Finset ℂ) (b:ℂ → ℂ):Prop:= ∀ z ∈ P, ‖b z‖ ≤ 1
def Form (P:Finset ℂ) (g:ℂ → ℂ → ℂ) (B:ℝ):Prop :=
  ∀ b d:ℂ → ℂ, Small P b → Small P d →
    ‖∑ x ∈ P, ∑ y ∈ P, b x * d y * g x y‖ ≤ B
theorem Small.times {b d:ℂ → ℂ} (hb:Small P b) (hd:Small P d) (m:ℕ) :
    Small P (fun x=> b x * (d x)^m):= by
  intro z hz
  rw [norm_mul,norm_pow]
  exact mul_le_one₀ (hb z hz) (by positivity) (pow_le_one₀ (norm_nonneg _) (hd z hz))
set_option maxHeartbeats 1600000 in
theorem Form.damp {t u:ℂ → ℂ} (hg:Form P g B) (c:ℂ)
    (ht:Small P t) (hu:Small P u) :
    Form P (fun x y=> g x y * Complex.exp (c*t x*u y)) (exp ‖c‖ * B):= by
  intro b d hb hd
  have e (x y:ℂ):= (NormedSpace.expSeries_div_hasSum_exp (c*t x*u y)).mul_left
    (b x*d y*g x y)
  have h₁:= hasSum_sum (s:=P) (fun x _=> hasSum_sum (s:=P) (fun y _=> e x y))
  have h₂:= (NormedSpace.expSeries_div_hasSum_exp ‖c‖).mul_right B
  simp only [← Complex.exp_eq_exp_ℂ,mul_assoc] at h₁
  simp only [← Real.exp_eq_exp_ℝ] at h₂
  simp only [mul_assoc]
  apply h₁.norm_le_of_bounded h₂
  intro m
  have he (x y:ℂ) :
      b x * (d y * (g x y * ((c*(t x*u y))^m / (m.factorial:ℂ)))) =
      (c^m / (m.factorial:ℂ)) * ((b x * t x ^ m) * (d y * u y ^ m) * g x y):= by
    simp only [mul_pow]; ring
  simp_rw [he]
  rw [← show ((c^m / (m.factorial:ℂ))) *
          (∑ x ∈ P, ∑ y ∈ P, b x * t x ^ m * (d y * u y ^ m) * g x y) =
          ∑ x ∈ P, ∑ y ∈ P,
            (c^m / (m.factorial:ℂ)) * ((b x * t x ^ m) * (d y * u y ^ m) * g x y) by
          simp only [mul_sum],norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hg _ _ (hb.times ht m) (hd.times hu m)) (by positivity)
end Beat
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
def unit:ℂ:= -(2*Real.pi*Complex.I)
def tone (r:ℝ):= Complex.exp (unit*r)
@[simp] theorem norm_tone (r:ℝ) : ‖tone r‖ = 1:= by
  unfold tone unit
  rw [show -(2*(Real.pi:ℂ)*Complex.I)*r=((-2*Real.pi*r:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
@[simp] theorem tone_zero:tone 0=1:= by simp [tone]
theorem tone_add (r s:ℝ):tone (r+s) = tone r * tone s:= by
  simp [tone,mul_add,Complex.exp_add]
theorem tone_neg (r:ℝ):tone (-r) = conj (tone r):= by
  unfold tone unit
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]
theorem tone_sub (r s:ℝ):tone (r-s) = tone r * conj (tone s):= by
  rw [sub_eq_add_neg,tone_add,tone_neg]
theorem tone_nat (k:ℕ) (r:ℝ):tone (k*r) = tone r ^ k:= by
  simp only [tone,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.exp_nat_mul]
  congr 1; ring
theorem tone_one (r:ℝ):tone r=1 ↔ ∃ m:ℤ, r = m:= by
  unfold tone unit
  rw [Complex.exp_eq_one_iff]
  have hp:(2:ℂ) * Real.pi * Complex.I≠0:= by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨m,he⟩
    refine ⟨-m,Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ hp
    push_cast
    linear_combination -he
  · rintro ⟨m,rfl⟩
    exact ⟨-m,by push_cast; ring⟩
set_option maxHeartbeats 1600000 in
theorem ortho1 {a b:ℕ} (ha:a < k) (hb:b < k) :
    ∑ i ∈ range k, tone (i*((a:ℝ)-b)/k) = if a = b then (k:ℂ) else 0:= by
  by_cases h:a = b
  · simp [h]
  let r:= ((a:ℝ)-b)/k
  have hk:0 < (k:ℝ):= by exact_mod_cast Nat.zero_lt_of_lt ha
  have ht:tone r≠1:= by
    intro he
    obtain ⟨m,hm⟩:= (tone_one _).mp he
    have hm₁ : -1 < (m:ℝ):= by
      rw [← hm]
      exact (lt_div_iff₀ hk).mpr (by linarith [show (0:ℝ) ≤ a by positivity,show (b:ℝ) < k by exact_mod_cast hb])
    have hm₂:(m:ℝ) < 1:= by
      rw [← hm]
      exact (div_lt_iff₀ hk).mpr (by linarith [show (0:ℝ) ≤ b by positivity,show (a:ℝ) < k by exact_mod_cast ha])
    have hm' : m=0:= by
      have : -1 < m:= by exact_mod_cast hm₁
      have:m < 1:= by exact_mod_cast hm₂
      omega
    rw [hm',Int.cast_zero] at hm
    have he':= (div_eq_zero_iff.mp hm).resolve_right hk.ne'
    exact h (Nat.cast_injective (sub_eq_zero.mp he'))
  have hpow:tone r^k=1:= by
    rw [← tone_nat,tone_one]
    exact ⟨(a:ℤ)-b,by unfold r; push_cast; field_simp⟩
  have he (i:ℕ):tone (i*((a:ℝ)-b)/k) = tone r ^ i:= by
    rw [← tone_nat,mul_div_assoc]
  simp_rw [he]
  rw [geom_sum_eq ht,hpow,if_neg h]
  simp
end Beat
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
variable {α β:Type*} {A:Finset α} {T:Finset β}
theorem norm_sum_sq (A:Finset α) (f:α → ℂ) :
    ((‖∑ x ∈ A, f x‖^2:ℝ):ℂ) = ∑ x ∈ A, ∑ y ∈ A, f x * conj (f y):= by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
theorem gram_sum (A:Finset α) (T:Finset β) (f:β → α → ℂ) (d:α → ℂ) :
    ((∑ i ∈ T, ‖∑ x ∈ A, d x * f i x‖^2:ℝ):ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, d x * conj (d y) * (∑ i ∈ T, f i x * conj (f i y)):= by
  rw [Complex.ofReal_sum]
  simp_rw [norm_sum_sq]
  rw [sum_comm]
  refine sum_congr rfl fun x hx=> ?_
  rw [sum_comm]
  exact sum_congr rfl fun y hy=> by
    rw [mul_sum]
    exact sum_congr rfl fun i hi=> by rw [map_mul]; ring
abbrev Addr:= ℕ × ℕ
def table (k:ℕ):= range k ×ˢ range k
def key (k:ℕ) (i a:Addr) :=
  tone (i.1*(a.1:ℝ)/k + i.2*(a.2:ℝ)/k)
theorem ortho2 {a b:Addr} (ha:a ∈ table k) (hb:b ∈ table k) :
    ∑ i ∈ table k, key k i a * conj (key k i b) = if a = b then (k:ℂ)^2 else 0:= by
  have h (i:Addr):key k i a * conj (key k i b) =
      tone (i.1*((a.1:ℝ)-b.1)/k) * tone (i.2*((a.2:ℝ)-b.2)/k):= by
    rw [key,key,← tone_sub,← tone_add]
    congr 1; ring
  simp only [table,mem_product,mem_range] at ha hb
  simp_rw [h]
  rw [table,sum_product]
  change (∑ i ∈ range k, ∑ j ∈ range k,
    tone (i*((a.1:ℝ)-b.1)/k)*tone (j*((a.2:ℝ)-b.2)/k)) = _
  rw [← sum_mul_sum,ortho1 ha.1 hb.1,ortho1 ha.2 hb.2]
  simp only [Prod.ext_iff,sq]
  split_ifs <;> simp_all
variable {l:ℂ → Addr}
def Load (P:Finset ℂ) (l:ℂ → Addr) (H:ℝ) :=
  ∀ u, ((P.filter fun x=> l x = u).card:ℝ) ≤ H
set_option maxHeartbeats 1600000 in
theorem square_load (hl : ∀ x ∈ P, l x ∈ table k) (hp:Load P l H)
    {d:ℂ → ℂ} (hd:Small P d) :
    ∑ i ∈ table k, ‖∑ x ∈ P, d x * key k i (l x)‖^2≤(P.card:ℝ)*H*k^2:= by
  have he:= gram_sum P (table k) (fun i x=> key k i (l x)) d
  have hm:0 ≤ ∑ i ∈ table k, ‖∑ x ∈ P, d x * key k i (l x)‖^2:= by positivity
  rw [← abs_of_nonneg hm,← Real.norm_eq_abs,← Complex.norm_real,he]
  rw [mul_assoc (P.card:ℝ)]
  apply (norm_sum_le ..).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  apply (norm_sum_le ..).trans
  have hf:(∑ y ∈ P, if l y = l x then (k:ℝ)^2 else 0) ≤ H*k^2:= by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hp _) (by positivity)
  refine le_trans (sum_le_sum fun y hy=> ?_) hf
  rw [ortho2 (hl _ hx) (hl _ hy)]
  by_cases h:l y = l x
  · rw [if_pos h.symm,if_pos h,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
      Complex.norm_conj]
    exact mul_le_of_le_one_left (by positivity)
      (mul_le_one₀ (hd x hx) (norm_nonneg _) (hd y hy))
  simp [h,Ne.symm h]
end Beat
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
variable {l:ℂ → Addr}
set_option maxHeartbeats 1600000 in
theorem table_form (hl : ∀ x ∈ P, l x ∈ table k) (hp:Load P l H) (hH:0 ≤ H) :
    Form P (fun x y=> key k (l x) (l y)) ((P.card:ℝ)*H*k):= by
  intro b d hb hd
  let f (i:Addr):= ∑ y ∈ P, d y * key k i (l y)
  have hf : ∑ x ∈ P, ‖f (l x)‖^2 ≤ H*((P.card:ℝ)*H*k^2):= by
    rw [← sum_fiberwise_of_maps_to hl]
    apply le_trans _ (mul_le_mul_of_nonneg_left (square_load hl hp hd) hH)
    rw [mul_sum]
    refine sum_le_sum fun i hi=> ?_
    calc
      _ = ∑ _x ∈ P.filter (fun x=> l x = i), ‖f i‖^2:= sum_congr rfl fun x hx =>
        by rw [(mem_filter.mp hx).2]
      _ ≤ _:= by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hp _) (sq_nonneg _)
  refine le_trans (b:=∑ x ∈ P, ‖f (l x)‖) ((norm_sum_le ..).trans (sum_le_sum ?_)) ?_
  · intro x hx
    simp_rw [mul_assoc]
    rw [← mul_sum,norm_mul]
    exact mul_le_of_le_one_left (by positivity) (hb x hx)
  apply le_of_sq_le_sq _ (by positivity)
  apply sq_sum_le_card_mul_sum_sq.trans
  apply (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans_eq
  ring
def coord (r:ℝ):= (r+1)/4
def addr (k:ℕ) (x:ℂ):Addr :=
  (⌊k*coord x.re⌋₊,⌊k*coord x.im⌋₊)
theorem coord_bound {r:ℝ} (hr : |r| ≤ 1):0 ≤ coord r ∧ coord r≤1/2:= by
  unfold coord
  rw [abs_le] at hr
  constructor <;> linarith
theorem addr_mem (hk:0 < k) (hx : ‖x‖ ≤ 1):addr k x ∈ table k:= by
  have ok (r:ℝ) (hr : |r| ≤ 1) : ⌊k*coord r⌋₊ < k:= by
    obtain ⟨h,h'⟩:= coord_bound hr
    have hp:0 < (k:ℝ):= by positivity
    apply (Nat.floor_lt (by positivity)).mpr
    nlinarith
  exact mem_product.mpr ⟨mem_range.mpr (ok _ ((Complex.abs_re_le_norm _).trans hx)),
    mem_range.mpr (ok _ ((Complex.abs_im_le_norm _).trans hx))⟩
set_option maxHeartbeats 1600000 in
theorem addr_close (hk:0 < k) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he:addr k x = addr k y) : ‖x-y‖ ≤ 8/k:= by
  have hp:0 < (k:ℝ):= by positivity
  have hh {r t:ℝ} (hr : |r| ≤ 1) (ht : |t| ≤ 1)
      (e : ⌊k*coord r⌋₊ = ⌊k*coord t⌋₊) : |r-t| ≤ 4/k:= by
    have h₁:= Nat.floor_le (mul_nonneg hp.le (coord_bound hr).1)
    have h₂:= Nat.floor_le (mul_nonneg hp.le (coord_bound ht).1)
    have h₃:= Nat.lt_floor_add_one (k*coord r)
    have h₄:= Nat.lt_floor_add_one (k*coord t)
    rw [e] at h₁ h₃
    rw [abs_le,← neg_div]
    unfold coord at *
    exact ⟨(div_le_iff₀ hp).mpr (by linarith),(le_div_iff₀ hp).mpr (by linarith)⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  have hr:= hh ((Complex.abs_re_le_norm _).trans hx) ((Complex.abs_re_le_norm _).trans hy)
    (congrArg Prod.fst he)
  have hi:= hh ((Complex.abs_im_le_norm _).trans hx) ((Complex.abs_im_le_norm _).trans hy)
    (congrArg Prod.snd he)
  exact (add_le_add hr hi).trans_eq (by ring)
end Beat
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
set_option maxHeartbeats 1600000 in
theorem Form.restore {q:ℂ → ℝ} {h:ℂ → ℂ → ℝ} (hk:0 < k)
    (hq : ∀ x ∈ P, 0 ≤ q x ∧ q x≤1/2)
    (hg:Form P (fun x y=> tone (h x y + (⌊k*q x⌋₊:ℝ)*⌊k*q y⌋₊/k)) B) :
    Form P (fun x y=> tone (h x y + k*q x*q y)) (exp ‖unit‖ * (exp ‖unit‖ * B)):= by
  have hp:0 < (k:ℝ):= by positivity
  let l (x:ℂ):ℝ:= ⌊k*q x⌋₊
  let r (x:ℂ):= k*q x - l x
  have hq' : Small P (fun x=> (q x:ℂ)):= by
    intro x hx
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hq x hx).1]
    exact (hq x hx).2.trans (by norm_num)
  have hl:Small P (fun x=> ((l x/k:ℝ):ℂ)):= by
    intro x hx
    obtain ⟨h,h'⟩:= hq x hx
    have hj:l x ≤ k*q x:= Nat.floor_le (by positivity)
    have h₀:0 ≤ l x:= Nat.cast_nonneg _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ hp]
    nlinarith
  have hr:Small P (fun x=> (r x:ℂ)):= by
    intro x hx
    have ht:l x ≤ k*q x:= Nat.floor_le (mul_nonneg hp.le (hq _ hx).1)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)]
    unfold l
    linarith [Nat.lt_floor_add_one (k*q x)]
  have he:= (hg.damp unit hr hq').damp unit hl hr
  convert he using 1
  funext x y
  change tone (h x y + k*q x*q y) = tone (h x y + l x*l y/k) *
      Complex.exp (unit*(r x)*q y) * Complex.exp (unit*((l x/k:ℝ):ℂ)*r y)
  unfold tone
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold r
  push_cast
  have h' : (k:ℂ)≠0:= by exact_mod_cast hk.ne'
  field_simp
  ring
def dot2 (x y:ℂ):= coord x.re*coord y.re + coord x.im*coord y.im
def cost:= (exp ‖unit‖)^4
theorem cost_pos:0 < cost:= pow_pos (exp_pos _) _
theorem dot_form (hk:0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hl:Load P (addr k) H)
    (hH:0 ≤ H) :
    Form P (fun x y=> tone (k * dot2 x y)) (cost*P.card*H*k):= by
  have ht:= table_form (fun x hx=> addr_mem hk (hp x hx)) hl hH
  have hq (x) (hx:x ∈ P):= coord_bound ((Complex.abs_im_le_norm _).trans (hp x hx))
  have hr (x) (hx:x ∈ P):= coord_bound ((Complex.abs_re_le_norm _).trans (hp x hx))
  have h₁:= Form.restore (h:=fun x y=> (⌊k*coord x.re⌋₊:ℝ)*⌊k*coord y.re⌋₊/k)
    hk hq ht
  have h₂:= Form.restore (h:=fun x y=> k*coord x.im*coord y.im) hk hr
    (B:=exp ‖unit‖*(exp ‖unit‖*((P.card:ℝ)*H*k))) (by
      convert h₁ using 1
      funext x y
      rw [add_comm])
  convert h₂ using 1
  · funext x y
    unfold dot2
    congr 1; ring
  · unfold cost; ring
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
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
variable {Z:ℝ}
-- CloseLengths
def radius (p:ℂ × ℂ):= -(‖p.1-p.2‖^2)/32
def chirp (k:ℕ) (x:ℂ):= tone (-(k:ℝ)*dot2 x x/2)
def pulse (P:Finset ℂ) (k:ℕ):= ∑ p ∈ P ×ˢ P, tone (k*radius p)
theorem polar (k:ℕ) (x y:ℂ) :
    tone (k*radius (x,y)) = chirp k x * chirp k y * tone (k*dot2 x y):= by
  rw [chirp,chirp,← tone_add,← tone_add]
  congr 1
  simp only [radius,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    dot2,coord]
  ring
theorem addr_load (hk:0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hb : ∀ x:ℂ, ((disk P x (8/k)).card:ℝ) ≤ H) (hH:0 ≤ H) :
    Load P (addr k) H:= by
  intro u
  obtain he|⟨y,hy⟩:= (P.filter fun x=> addr k x = u).eq_empty_or_nonempty
  · simpa [he] using hH
  obtain ⟨hy',rfl⟩:= mem_filter.mp hy
  apply le_trans _ (hb y)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,he⟩:= mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,addr_close hk (hp _ hx) (hp _ hy') he⟩
theorem pulse_bound (hk:0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hb : ∀ x:ℂ, ((disk P x (8/k)).card:ℝ) ≤ H) (hH:0 ≤ H) :
    ‖pulse P k‖ ≤ cost*P.card*H*k:= by
  have hc:Small P (chirp k):= fun x _=> (norm_tone _).le
  unfold pulse
  rw [sum_product]
  simp_rw [polar]
  exact dot_form hk hp (addr_load hk hp hb hH) hH _ _ hc hc
set_option maxHeartbeats 1600000 in
theorem pulse_spread (hk:0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n)
    (hF:0 ≤ F) (hZ:0 < Z) (h:Spread P (n*F) (Z^100)⁻¹ 1.75) :
    ‖pulse P k‖ ≤ 64*cost*n^2*F*k*((Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹):= by
  let t:= max (Z^100)⁻¹ (k:ℝ)⁻¹
  have ht:0 < t:= by unfold t; positivity
  have hb (x:ℂ):((disk P x (8/k)).card:ℝ) ≤ n*F*(8*t)^(1.75:ℝ):= by
    apply le_trans _ (h x (8*t) (by linarith [show (Z^100)⁻¹ ≤ t from le_max_left ..]))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨h₀,h₁⟩:= mem_filter.mp hy
    exact mem_filter.mpr ⟨h₀,h₁.trans (by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))⟩
  have h₁:t^(1.75:ℝ)≤(Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹:= by
    rcases le_total (Z^100)⁻¹ (k:ℝ)⁻¹ with hle|hle
    · rw [show t = _ from max_eq_right hle,Real.inv_rpow (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    rw [show t = _ from max_eq_left hle,Real.inv_rpow (by positivity),
      ← Real.rpow_natCast_mul hZ.le,show (↑(100:ℕ):ℝ)*1.75 = ↑(175:ℕ) by norm_num,
      Real.rpow_natCast]
    exact le_add_of_nonneg_right (by positivity)
  have h₂:(8:ℝ)^(1.75:ℝ)≤64 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num:(1.75:ℝ)≤2)).trans
      (by norm_num)
  have hc:= cost_pos
  apply (pulse_bound hk hp hb (by positivity)).trans
  rw [mul_rpow (by norm_num) ht.le]
  calc
    _ ≤ cost*n*(n*F*(64*((Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹)))*k:= by gcongr
    _ = _:= by ring
end Beat
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
variable {Z:ℝ}
def coef:= 2*(64*cost)^2
def total:= ∑' j:ℕ, ((j:ℝ)^(1.5:ℝ))⁻¹
def score:= 1 + coef*(1+total)
theorem coef_nonneg:0 ≤ coef:= by unfold coef; positivity
theorem total_nonneg:0 ≤ total:= tsum_nonneg (fun _=> by positivity)
theorem score_pos:1 ≤ score:= by
  have:= coef_nonneg
  have:= total_nonneg
  unfold score
  exact le_add_of_nonneg_right (by positivity)
theorem power_balance (hk:0 < k) (hZ:1 ≤ Z) (hk' : (k:ℝ) ≤ Z^115) :
    ((k:ℝ)*((Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹))^2 ≤
      2*((Z^115)⁻¹ + ((k:ℝ)^(1.5:ℝ))⁻¹):= by
  have h0:0 < Z:= by linarith
  have h₁:((k:ℝ)*(Z^175)⁻¹)^2≤(Z^115)⁻¹:= by
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hk' (by positivity:0≤(Z^175)⁻¹)) 2)
    rw [← div_eq_mul_inv]
    field_simp
    exact one_le_pow₀ hZ
  have h₂:((k:ℝ)*((k:ℝ)^(1.75:ℝ))⁻¹)^2=((k:ℝ)^(1.5:ℝ))⁻¹:= by
    have hp:0 < (k:ℝ):= by positivity
    rw [mul_pow,inv_pow,← rpow_mul_natCast hp.le]
    have he:(1.75:ℝ) * (↑(2:ℕ):ℝ) = ↑(2:ℕ)+(1.5:ℝ):= by norm_num
    rw [he,rpow_add hp,rpow_natCast]
    field_simp
  rw [mul_add,← h₂]
  nlinarith [sq_nonneg ((k:ℝ)*(Z^175)⁻¹ - (k:ℝ)*((k:ℝ)^(1.75:ℝ))⁻¹)]
set_option maxHeartbeats 1600000 in
theorem pulse_sq (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n)
    (hF:1 ≤ F) (hZ:1 ≤ Z) (h:Spread P (n*F) (Z^100)⁻¹ 1.75)
    (hk:(k:ℝ) ≤ Z^115) :
    ‖pulse P k‖^2≤(n:ℝ)^4*F^2*((if k=0 then 1 else 0) +
      coef*((Z^115)⁻¹+((k:ℝ)^(1.5:ℝ))⁻¹)):= by
  have hc:= coef_nonneg
  have h0:= one_pos.trans_le hZ
  have hf:= one_pos.trans_le hF
  rcases eq_zero_or_pos k with rfl|hk'
  · simp only [if_true,pulse,Nat.cast_zero,zero_mul,tone_zero,sum_const,card_product,
      nsmul_eq_mul,mul_one,Complex.norm_natCast]
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hF))
    push_cast
    rw [← sq,← pow_mul]; gcongr
  rw [if_neg hk'.ne',zero_add]
  apply (pow_le_pow_left₀ (norm_nonneg _) (pulse_spread hk' hp hn hf.le h0 h) 2).trans
  rw [mul_assoc _ (k:ℝ),mul_pow]
  apply (mul_le_mul_of_nonneg_left (power_balance hk' hZ hk) (sq_nonneg _)).trans_eq
  unfold coef
  ring
end Beat
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
variable {Z:ℝ}
theorem pulse_sum (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n)
    (hF:1 ≤ F) (hZ:1 ≤ Z) (h:Spread P (n*F) (Z^100)⁻¹ 1.75)
    {Q:ℕ} (hQ:(Q:ℝ) ≤ Z^115) :
    ∑ k ∈ range Q, ‖pulse P k‖^2≤(n:ℝ)^4*F^2*score:= by
  apply (sum_le_sum fun k hk=> pulse_sq (k:=k) hp hn hF hZ h
    ((Nat.cast_le.mpr (mem_range.mp hk).le).trans hQ)).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,score]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · simp [sum_ite_eq']; split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ coef_nonneg
  apply add_le_add
  · have h0:= one_pos.trans_le hZ
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    simpa using hQ
  · have hs:= Real.summable_nat_rpow_inv.mpr (by norm_num:(1:ℝ) < 1.5)
    exact hs.sum_le_tsum _ (fun i _=> by positivity)
theorem gram_swap {α β:Type*} (A:Finset α) (T:Finset β) (f:α → β → ℂ) :
    ∑ p ∈ A ×ˢ A, ‖∑ i ∈ T, f p.1 i * conj (f p.2 i)‖^2 =
    ∑ j ∈ T ×ˢ T, ‖∑ x ∈ A, f x j.1 * conj (f x j.2)‖^2:= by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,norm_sum_sq,← sum_product']
  rw [sum_product_right]
  conv_rhs=> rw [sum_product]
  refine sum_congr rfl fun i hi=> sum_congr rfl fun x hx=> ?_
  simp only [map_mul,starRingEnd_self_apply]; ring
set_option maxHeartbeats 1600000 in
theorem two_lag {Q i:ℕ} (hi:i ∈ range Q) (g:ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ range Q, g (max (i-j) (j-i))≤2 * ∑ s ∈ range Q, g s:= by
  let d (j:ℕ):= max (i-j) (j-i)
  have hd : ∀ j ∈ range Q, d j ∈ range Q:= by
    intro j hj
    simp only [mem_range] at hi hj ⊢
    unfold d; omega
  rw [← sum_fiberwise_of_maps_to hd,mul_sum]
  refine sum_le_sum fun s hs=> ?_
  have hc:((range Q).filter fun j=> d j = s).card≤2:= by
    have ht:((range Q).filter fun j=> d j = s) ⊆ {i+s,i-s}:= by
      intro j hj
      have hh:= (mem_filter.mp hj).2
      simp only [mem_insert,mem_singleton]
      unfold d at hh; omega
    exact (card_le_card ht).trans ((card_insert_le ..).trans (by simp))
  apply le_trans (b:=∑ _j∈(range Q).filter (fun j=> d j = s), g s)
  · exact le_of_eq (sum_congr rfl fun j hj=> congrArg g (mem_filter.mp hj).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hg s)
end Beat
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
variable {Z:ℝ}
theorem diff_size (P:Finset ℂ) (i j:ℕ) :
    ‖∑ x ∈ P ×ˢ P, tone (i*radius x) * conj (tone (j*radius x))‖ =
      ‖pulse P (max (i-j) (j-i))‖:= by
  simp_rw [← tone_sub,← sub_mul]
  rcases le_total j i with h|h
  · rw [max_eq_left (by omega)]
    simp [pulse,Nat.cast_sub h]
  rw [max_eq_right (by omega)]
  conv_rhs=> rw [← Complex.norm_conj,pulse,map_sum]
  simp_rw [Nat.cast_sub h,← tone_neg,← neg_mul,neg_sub]
def window (Q:ℕ) (p q:Segment) :=
  ‖∑ i ∈ range Q, tone (i*(radius p - radius q))‖^2
theorem window_sum (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n)
    (hF:1 ≤ F) (hZ:1 ≤ Z) (h:Spread P (n*F) (Z^100)⁻¹ 1.75)
    {Q:ℕ} (hQ:(Q:ℝ) ≤ Z^115) :
    ∑ p∈(P ×ˢ P) ×ˢ (P ×ˢ P), window Q p.1 p.2 ≤
      Q*(2*((n:ℝ)^4*F^2*score)):= by
  unfold window
  simp_rw [mul_sub,tone_sub]
  rw [gram_swap (P ×ˢ P) (range Q) (fun x i=> tone (i*radius x)),sum_product]
  simp_rw [diff_size]
  conv_rhs=> rw [← card_range Q,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi=> (two_lag hi (fun j=> ‖pulse P j‖^2)
    (fun _=> by positivity)).trans (mul_le_mul_of_nonneg_left (pulse_sum hp hn hF hZ h hQ)
      (by norm_num))
set_option maxHeartbeats 1600000 in
theorem window_lb {Q:ℕ} {p q:Segment} (he:Q*|radius p-radius q| ≤ 1/32) :
    (Q:ℝ)^2/4 ≤ window Q p q:= by
  have hunit : ‖unit‖ ≤ 8:= by
    simp [unit,abs_of_pos pi_pos]
    linarith [Real.pi_lt_four]
  have hm (i:ℕ) (hi:i ∈ range Q) :
      (1:ℝ)/2≤(tone (i*(radius p - radius q))).re:= by
    let z:= unit*((i*(radius p - radius q):ℝ):ℂ)
    have hb : ‖z‖ ≤ 1/4:= by
      have hle:(i:ℝ) ≤ Q:= by exact_mod_cast (mem_range.mp hi).le
      rw [show z = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        Nat.abs_cast]
      have ht:= (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans he
      exact (mul_le_mul hunit ht (by positivity) (by norm_num)).trans (by norm_num)
    change (1:ℝ)/2≤(Complex.exp z).re
    have hh:= (Complex.abs_re_le_norm _).trans
      (Complex.norm_exp_sub_one_le (show ‖z‖ ≤ 1 by linarith))
    rw [Complex.sub_re,Complex.one_re,abs_le] at hh
    linarith
  have hs:= (sum_le_sum hm).trans (le_of_eq (Complex.re_sum ..).symm)
  rw [sum_const,nsmul_eq_mul,card_range] at hs
  have ht:= hs.trans (Complex.re_le_norm _)
  rw [window,show (Q:ℝ)^2/4=(Q*(1/2:ℝ))^2 by ring]
  exact pow_le_pow_left₀ (by positivity) ht _
end Beat
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
namespace Beat
variable {k j:ℕ} {c:ℂ} {B:ℝ} {g:ℂ → ℂ → ℂ}
variable {Z:ℝ}
variable {A:Finset Comparison}
set_option maxHeartbeats 1600000 in
theorem window_count (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n)
    (hF:1 ≤ F) (hZ:1 ≤ Z) (h:Spread P (n*F) (Z^100)⁻¹ 1.75)
    {Q:ℕ} (hq:0 < Q) (hQ:(Q:ℝ) ≤ Z^115)
    (hA:A⊆(P ×ˢ P) ×ˢ (P ×ˢ P)) (he : ∀ z ∈ A,
      Q*|lengthOf z.1 ^2 - lengthOf z.2 ^2| ≤ 1) :
    (A.card:ℝ)*Q≤8*((n:ℝ)^4*F^2*score):= by
  have hb (z:Comparison) (hz:z ∈ A):(Q:ℝ)^2/4 ≤ window Q z.1 z.2:= by
    apply window_lb
    rw [radius,radius,← sub_div,neg_sub_neg,abs_div,abs_sub_comm,abs_of_pos (by norm_num :
      (0:ℝ) < 32),← mul_div_assoc]
    have hh:= he z hz
    simp only [lengthOf,dist_eq_norm] at hh
    exact div_le_div_of_nonneg_right hh (by norm_num)
  have ht:= (sum_le_sum hb).trans ((sum_le_sum_of_subset_of_nonneg hA
    (fun _ _ _=> sq_nonneg _)).trans (window_sum hp hn hF hZ h hQ))
  rw [sum_const,nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (Q:ℝ) by positivity)
  linarith
set_option maxHeartbeats 1600000 in
theorem proximity (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n)
    (hF:1 ≤ F) (hZ:1 ≤ Z) (h:Spread P (n*F) (Z^100)⁻¹ 1.75)
    {t:ℝ} (ht:(Z^115)⁻¹ ≤ t)
    (hA:A⊆(P ×ˢ P) ×ˢ (P ×ˢ P))
    (he : ∀ z ∈ A, |lengthOf z.1 ^2 - lengthOf z.2 ^2| ≤ t) :
    (A.card:ℝ)≤16*score*(n:ℝ)^4*F^2*t:= by
  have h0:= one_pos.trans_le hZ
  have ht':= lt_of_lt_of_le (by positivity) ht
  rcases le_total 2 t⁻¹ with hq | hq
  · have hh:(⌊t⁻¹⌋₊:ℝ) ≤ t⁻¹:= Nat.floor_le (by positivity)
    have hb:= floor_twice hq
    have hq' : 0 < ⌊t⁻¹⌋₊:= Nat.le_floor (by push_cast; linarith)
    have hw:= window_count hp hn hF hZ h hq' (hh.trans ((inv_le_iff_one_le_mul₀ ht').mpr
      ((inv_le_iff_one_le_mul₀ (by positivity)).mp ht |>.trans_eq (mul_comm _ _)))) hA
      (fun z hz=> (mul_le_mul hh (he z hz) (abs_nonneg _) (by positivity)).trans_eq
        (inv_mul_cancel₀ ht'.ne'))
    rw [← div_le_iff₀ ht',div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) A.card)]
  have ht₂:= (inv_le_iff_one_le_mul₀ ht').mp hq
  have ha:(A.card:ℝ)≤(n:ℝ)^4:= by
    have h':= card_le_card hA
    simp only [card_product] at h'
    apply le_trans (Nat.cast_le.mpr h')
    push_cast
    rw [← sq,← sq,← pow_mul]
    gcongr
  have hs:= score_pos
  have h₁:1 ≤ score * F^2:= one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hF)
  apply ha.trans
  rw [show 16*score*(n:ℝ)^4*F^2*t=(n:ℝ)^4*(score*F^2*(16*t)) by ring]
  exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h₁ (by linarith))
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
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
section Image
variable {α β γ:Type*} [DecidableEq β] [DecidableEq γ] {T:Finset α} {f:α → β} {b c:ℝ}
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
theorem two_images (f:α → β) (g:α → γ)
    (hf:((T.image f).card:ℝ) ≤ b) (hc:0 ≤ c)
    (hin:Set.InjOn (fun x=> (f x,g x)) T)
    (h : ∀ S ⊆ T, (∀ x ∈ S, ∀ y ∈ S, f x = f y) → ((S.image g).card:ℝ) ≤ c) :
    (T.card:ℝ) ≤ b*c:= by
  refine occupancy hf hc fun x hx=> ?_
  let S:= T.filter fun y=> f y = f x
  have hh : ∀ a ∈ S, ∀ b ∈ S, f a = f b :=
    fun a ha b hb=> (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have hS:S ⊆ T:= filter_subset ..
  have hg:Set.InjOn g S:= fun a ha b hb e =>
    hin (hS ha) (hS hb) (Prod.ext (hh a ha b hb) e)
  exact (Nat.cast_le.mpr (card_image_iff.mpr hg).symm.le).trans (h S hS hh)
theorem index_card {S:Finset ℤ} (hb:0 ≤ b)
    (h : ∀ x ∈ S, ∀ y ∈ S, |((x-y:ℤ):ℝ)| ≤ b):(S.card:ℝ)≤2*b+1:= by
  obtain he|⟨y,hy⟩:= S.eq_empty_or_nonempty
  · simp only [he,card_empty,Nat.cast_zero]; positivity
  have hh:S ⊆ Icc (y-⌊b⌋) (y+⌊b⌋):= by
    intro x hx
    have ht : |x-y| ≤ ⌊b⌋:= Int.le_floor.mpr (by rw [Int.cast_abs]; exact h x hx y hy)
    rw [abs_le] at ht
    exact mem_Icc.mpr (by omega)
  have h₀:= Int.floor_nonneg.mpr hb
  have hl:(S.card:ℤ)≤2*⌊b⌋+1:= by
    have:= card_le_card hh
    rw [Int.card_Icc] at this
    omega
  have hc' : (S.card:ℝ)≤2*(⌊b⌋:ℝ)+1:= by exact_mod_cast hl
  linarith [Int.floor_le b]
theorem cells_few (f:α → ℂ) {m:ℕ} (hu:0 < u)
    (h : ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ m*u) :
    ((T.image fun x=> label u (f x)).card:ℝ)≤(2*((m:ℝ)+1)+1)^2:= by
  suffices hh:((T.image fun x=> label u (f x)).card:ℝ) ≤ gridCount Bool (m+1) by
    simpa [gridCount] using hh
  apply grid_card
  intro a ha b hb i
  obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
  obtain ⟨y,hy,rfl⟩:= mem_image.mp hb
  apply (Axes.plane.gap ..).trans
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu,Nat.cast_succ]
  gcongr
  rw [inv_mul_le_iff₀ hu,mul_comm]
  exact h x hx y hy
end Image
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
abbrev Arc:= ℤ × (Bool × Bool)
def arcIdx (v:ℝ) (x:ℂ):= ⌊(|x.re|-|x.im|)/v⌋
def arc (v:ℝ) (x:ℂ):Arc :=
  (arcIdx v x,decide (0 ≤ x.re),decide (0 ≤ x.im))
theorem abs_same {a b:ℝ} (h:decide (0 ≤ a) = decide (0 ≤ b)) :
    |a-b| = |(|a| - |b|)|:= by
  have he:0 ≤ a ↔ 0 ≤ b:= by simpa using congrArg (· = true) h
  by_cases ha:0 ≤ a
  · rw [abs_of_nonneg ha,abs_of_nonneg (he.mp ha)]
  rw [abs_of_neg (lt_of_not_ge ha),abs_of_neg (lt_of_not_ge (mt he.mpr ha)),
    neg_sub_neg,abs_sub_comm]
set_option maxHeartbeats 1600000 in
theorem arc_diam (hv:0 < v) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he:arc v x = arc v y) : ‖x-y‖ ≤ v:= by
  have hi:arcIdx v x = arcIdx v y:= congrArg Prod.fst he
  have hs:= Int.lt_floor_add_one ((|x.re|-|x.im|)/v)
  have ht:= Int.floor_le ((|x.re|-|x.im|)/v)
  unfold arcIdx at hi
  rw [hi] at hs ht
  have h : |(|x.re|-|x.im|)-(|y.re|-|y.im|)| ≤ v:= by
    rw [abs_le]
    have hh:= Int.lt_floor_add_one ((|y.re|-|y.im|)/v)
    have hu:= Int.floor_le ((|y.re|-|y.im|)/v)
    constructor <;> linarith [(div_lt_iff₀ hv).mp hs,(le_div_iff₀ hv).mp ht,
      (div_lt_iff₀ hv).mp hh,(le_div_iff₀ hv).mp hu]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,abs_same (congrArg (fun a:Arc=> a.2.1) he),
    abs_same (congrArg (fun a:Arc=> a.2.2) he)]
  have hs' (z:ℂ) (hz : ‖z‖ = 1) : |z.re|^2 + |z.im|^2=1:= by
    rw [sq_abs,sq_abs,sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  rw [abs_le] at h
  rcases le_total |x.re| |y.re| with hle | hle
  · have h' : |y.im| ≤ |x.im| :=
      le_of_sq_le_sq (by linarith [hs' x hx,hs' y hy,pow_le_pow_left₀ (abs_nonneg _) hle 2])
        (abs_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr hle),abs_of_nonneg (sub_nonneg.mpr h')]
    linarith
  have h' : |x.im| ≤ |y.im| :=
    le_of_sq_le_sq (by linarith [hs' x hx,hs' y hy,pow_le_pow_left₀ (abs_nonneg _) hle 2])
      (abs_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonpos (sub_nonpos.mpr h')]
  linarith
set_option maxHeartbeats 1600000 in
theorem arc_gap (hv:0 < v) (h : ‖x-y‖ ≤ r*v) :
    |((arcIdx v x - arcIdx v y:ℤ):ℝ)| ≤ 2*r+1:= by
  have hr:= (abs_sub_abs_le_abs_sub x.re y.re).trans
    ((Complex.sub_re x y ▸ Complex.abs_re_le_norm (x-y)).trans h)
  have hi:= (abs_sub_abs_le_abs_sub x.im y.im).trans
    ((Complex.sub_im x y ▸ Complex.abs_im_le_norm (x-y)).trans h)
  have hr':= (abs_sub_abs_le_abs_sub y.re x.re).trans
    ((Complex.sub_re y x ▸ Complex.abs_re_le_norm (y-x)).trans ((norm_sub_rev y x).le.trans h))
  have hi':= (abs_sub_abs_le_abs_sub y.im x.im).trans
    ((Complex.sub_im y x ▸ Complex.abs_im_le_norm (y-x)).trans ((norm_sub_rev y x).le.trans h))
  let f (z:ℂ):= (|z.re|-|z.im|)/v
  have hh : |f x - f y| ≤ 2*r:= by
    unfold f
    rw [← sub_div,abs_div,abs_of_pos hv,div_le_iff₀ hv,abs_le]
    constructor <;> linarith
  change |((⌊f x⌋ - ⌊f y⌋:ℤ):ℝ)| ≤ _
  rw [Int.cast_sub,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith [Int.floor_le (f x),Int.lt_floor_add_one (f x),
    Int.floor_le (f y),Int.lt_floor_add_one (f y)]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
theorem arc_size {α:Type*} {T:Finset α} (f:α → ℂ)
    (hv:0 < v) (hr:0 ≤ r)
    (h : ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ r*v) :
    ((T.image fun x=> arc v (f x)).card:ℝ)≤16*r+12:= by
  have he:T.image (fun x=> arc v (f x)) ⊆
      (T.image (fun x=> arcIdx v (f x))) ×ˢ (univ:Finset (Bool × Bool)):= by
    intro a ha
    obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem (fun x=> arcIdx v (f x)) hx,mem_univ _⟩
  have ht:((T.image (fun x=> arcIdx v (f x))).card:ℝ)≤2*(2*r+1)+1:= by
    apply index_card (by positivity)
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:= mem_image.mp hb
    exact arc_gap hv (h x hx y hy)
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [card_product,Nat.cast_mul,card_univ]
  norm_num
  linarith
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ}
def tag (v:ℝ) (g:Motion):= (arc v g.u,label v g.v)
def fuzzy (i:Bool) (v:ℝ) (g:Motion) (x y:ℂ):= ‖send i g x - y‖ ≤ 8*v
def reach (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) :=
  (P ×ˢ P).filter fun a=> fuzzy i v g a.1 a.2
structure Separated (v:ℝ) (G:Finset Motion):Prop where
  pos:0 < v
  unit : ∀ g ∈ G, ‖g.u‖ = 1
  sep:Set.InjOn (tag v) G
theorem Separated.mono {T:Finset Motion} (hG:Separated v G) (ht:T ⊆ G) :
    Separated v T:= ⟨hG.pos,fun _ hg=> hG.unit _ (ht hg),hG.sep.mono ht⟩
theorem send_close (i:Bool) (hx : ‖x‖ ≤ 1) (hu : ‖g.u-h.u‖ ≤ v) :
    ‖send i g x - send i h x‖ ≤ v + ‖g.v-h.v‖:= by
  rw [show send i g x - send i h x=(g.u-h.u)*twist i x+(g.v-h.v) by
      unfold send Motion.act; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,twist_norm]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hu) le_rfl
theorem tag_near (i:Bool) (hv:0 < v) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1)
    (hx : ‖x‖ ≤ 1) (he:tag v g = tag v h) :
    ‖send i g x - send i h x‖ ≤ 3*v:= by
  have ha:= arc_diam hv hg hh (congrArg Prod.fst he)
  have hb:= label_diam hv (congrArg Prod.snd he)
  exact (send_close i hx ha).trans (by linarith)
theorem fuzzy_v (hx : ‖x‖ ≤ 1) (ha : ‖g.u-h.u‖ ≤ v)
    (hg:fuzzy i v g x y) (hh:fuzzy i v h x y) :
    ‖g.v-h.v‖ ≤ 17*v:= by
  unfold fuzzy at hg hh
  have hu : ‖(g.u-h.u)*twist i x‖ ≤ v:= by
    rw [norm_mul,twist_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans ha
  rw [show g.v-h.v=(send i g x-y)-(send i h x-y)-(g.u-h.u)*twist i x by
    unfold send Motion.act; ring]
  exact (norm_sub_le ..).trans (by linarith [norm_sub_le (send i g x-y) (send i h x-y)])
theorem Separated.angles (hG:Separated v G) (hv:v≤1) :
    ((G.image fun g=> arc v g.u).card:ℝ)≤44/v:= by
  have hp:= hG.pos
  apply (arc_size _ hp (by positivity:0≤2/v) ?_).trans
  · field_simp; linarith
  intro g hg h hh
  rw [div_mul_cancel₀ _ hp.ne']
  exact (norm_sub_le ..).trans (by rw [hG.unit _ hg,hG.unit _ hh]; norm_num)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
theorem Separated.translations (hG:Separated v G) (hx : ‖x‖ ≤ 1)
    (he : ∀ g ∈ G, ∀ h ∈ G, arc v g.u = arc v h.u) (ht : ∀ g ∈ G, fuzzy i v g x y) :
    ((G.image fun g=> label v g.v).card:ℝ)≤1369:= by
  apply (cells_few (T:=G) (m:=17) Motion.v hG.pos ?_).trans (by norm_num)
  intro g hg h hh
  norm_num
  exact fuzzy_v hx (arc_diam hG.pos (hG.unit _ hg) (hG.unit _ hh) (he _ hg _ hh))
    (ht _ hg) (ht _ hh)
theorem Separated.one (hG:Separated v G) (hv:v≤1) (hx : ‖x‖ ≤ 1)
    (ht : ∀ g ∈ G, fuzzy i v g x y):(G.card:ℝ)≤61000/v:= by
  apply (two_images (T:=G) (fun g:Motion=> arc v g.u) (fun g=> label v g.v)
    (hG.angles hv) (by norm_num:(0:ℝ)≤1369) hG.sep
    (fun S hS he=> (hG.mono hS).translations (i:=i) (y:=y) hx he (fun g hg=> ht _ (hS hg)))).trans
  have:= hG.pos
  field_simp; norm_num
def fits (i:Bool) (v:ℝ) (g:Motion) (z:Comparison) :=
  fuzzy i v g z.1.1 z.2.1 ∧ fuzzy i v g z.1.2 z.2.2
def bill (i:Bool) (v:ℝ) (G:Finset Motion) (z:Comparison):ℝ :=
  (G.filter fun g=> fits i v g z).card
theorem fit_vec (h:fits i v g z) : ‖g.u * twist i (vec z.1) - vec z.2‖ ≤ 16*v:= by
  rw [show g.u * twist i (vec z.1) - vec z.2 =
      (send i g z.1.2-z.2.2)-(send i g z.1.1-z.2.1) by
      unfold send Motion.act vec; rw [twist_sub]; ring]
  exact (norm_sub_le ..).trans ((add_le_add h.2 h.1).trans_eq (by ring))
theorem fit_gap (hg : ‖g.u‖ = 1) (hf:fits i v g z) :
    |lengthOf z.1-lengthOf z.2| ≤ 16*v:= by
  have h:= (abs_norm_sub_norm_le ..).trans (fit_vec hf)
  rwa [norm_mul,twist_norm,hg,one_mul,norm_vec,norm_vec] at h
theorem fit_arc (hf:fits i v g z) (hh:fits i v h z) :
    ‖g.u-h.u‖*lengthOf z.1≤32*v:= by
  have he:= norm_sub_le_norm_sub_add_norm_sub (g.u*twist i (vec z.1)) (vec z.2)
    (h.u*twist i (vec z.1))
  rw [← sub_mul,norm_mul,twist_norm,norm_vec,norm_sub_rev (vec z.2)] at he
  exact he.trans ((add_le_add (fit_vec hf) (fit_vec hh)).trans_eq (by ring))
theorem seg_short (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hz:p ∈ P ×ˢ P):lengthOf p≤2:= by
  rw [lengthOf,dist_eq_norm]
  exact (norm_sub_le ..).trans (by linarith [hp _ (mem_product.mp hz).1,hp _ (mem_product.mp hz).2])
set_option maxHeartbeats 1600000 in
theorem Separated.two (hG:Separated v G) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hz:z∈(P ×ˢ P) ×ˢ (P ×ˢ P)) (hr:0 < r) (hd:r ≤ lengthOf z.1) :
    bill i v G z≤800000/r:= by
  let T:= G.filter fun g=> fits i v g z
  have hT:= hG.mono (show T ⊆ G from filter_subset ..)
  have hf (g) (hg:g ∈ T):fits i v g z:= (mem_filter.mp hg).2
  have h₁:= (mem_product.mp hz).1
  have ha:((T.image fun g=> arc v g.u).card:ℝ)≤16*(32/r)+12:= by
    apply arc_size _ hG.pos (by positivity)
    intro g hg h hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (fit_arc (hf _ hg) (hf _ hh))
  apply (two_images (T:=T) (fun g:Motion=> arc v g.u) (fun g=> label v g.v) ha
    (by norm_num:(0:ℝ)≤1369) hT.sep (fun S hS he=> (hT.mono hS).translations (i:=i) (y:=z.2.1)
      (hp z.1.1 (mem_product.mp h₁).1) he (fun g hg=> (hf _ (hS hg)).1))).trans
  have h₂:= hd.trans (seg_short hp h₁)
  field_simp
  linarith
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
theorem sq_close {a b:ℝ} (hv:0 < v) (hr:v ≤ r)
    (ha:0 ≤ a) (hb:0 ≤ b) (hd : |a-b| ≤ 16*v) (ht:a ≤ r*2) :
    |a^2-b^2| ≤ 320*r*v:= by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha hb)]
  have h₁:a+b≤20*r:= by linarith [abs_le.mp hd]
  exact (mul_le_mul h₁ hd (abs_nonneg _) (by linarith)).trans_eq (by ring)
def credit:= 5000000000*Beat.score
theorem credit_big:5000000000 ≤ credit:= by
  unfold credit
  linarith [Beat.score_pos]
theorem credit_pos:0 < credit:= lt_of_lt_of_le (by norm_num) credit_big
set_option maxHeartbeats 1600000 in
theorem long_fit (hG:Separated (Z^100)⁻¹ G)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n) (hF:1 ≤ F) (hZ:1 ≤ Z)
    (h:Spread P (n*F) (Z^100)⁻¹ 1.75) (hr:(Z^15)⁻¹ ≤ r) :
    ∑ z∈((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z=> r < lengthOf z.1 ∧ lengthOf z.1 ≤ r*2),
      bill i (Z^100)⁻¹ G z ≤ credit*(n:ℝ)^4*F^2*(Z^100)⁻¹:= by
  let T:= ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z=> r < lengthOf z.1 ∧ lengthOf z.1 ≤ r*2)
  let S:= T.filter fun z=> ∃ g ∈ G, fits i (Z^100)⁻¹ g z
  have hS:S ⊆ T:= filter_subset ..
  have ha:T⊆(P ×ˢ P) ×ˢ (P ×ˢ P):= filter_subset ..
  have hz:= one_pos.trans_le hZ
  have hr' : 0 < r:= lt_of_lt_of_le (by positivity) hr
  have hv:(Z^100)⁻¹ ≤ r :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ (by decide:15≤100))).trans hr
  have ht:(Z^115)⁻¹≤320*r*(Z^100)⁻¹:= by
    rw [show (115:ℕ)=15+100 by decide,pow_add,mul_inv]
    gcongr; linarith
  have he (z) (hz:z ∈ S) : |lengthOf z.1^2-lengthOf z.2^2| ≤ 320*r*(Z^100)⁻¹:= by
    obtain ⟨ht,g,hg,hf⟩:= mem_filter.mp hz
    exact sq_close hG.pos hv dist_nonneg dist_nonneg (fit_gap (hG.unit _ hg) hf)
      (mem_filter.mp ht).2.2
  have hh:= Beat.proximity hp hn hF hZ h ht (hS.trans ha) he
  rw [← sum_subset hS (f:=bill i (Z^100)⁻¹ G) (by
    intro z hz hn
    have h₀:(G.filter fun g=> fits i (Z^100)⁻¹ g z) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun g hg=> hn (mem_filter.mpr ⟨hz,g,mem_filter.mp hg⟩))
    simp [bill,h₀])]
  apply (sum_le_card_nsmul _ _ (800000/r) (fun z hz =>
    hG.two hp (ha (hS hz)) hr' (mem_filter.mp (hS hz)).2.1.le)).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  calc
    _=4096000000*Beat.score*(n:ℝ)^4*F^2*(Z^100)⁻¹:= by field_simp; ring
    _ ≤ _:= by have:= Beat.score_pos; unfold credit; gcongr; norm_num
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
theorem swap_counts {α β:Type*} (A:Finset α) (B:Finset β) (f:α → β → Prop) :
    (∑ x ∈ A, ((B.filter fun y=> f x y).card:ℝ)) =
    ∑ y ∈ B, ((A.filter fun x=> f x y).card:ℝ):= by
  simp only [card_filter,Nat.cast_sum]
  rw [sum_comm]
theorem bill_sum (i:Bool) (v:ℝ) (G:Finset Motion) (P:Finset ℂ) :
    ∑ z∈(P ×ˢ P) ×ˢ (P ×ˢ P), bill i v G z =
    ∑ g ∈ G, ((reach i P v g).card:ℝ)^2:= by
  unfold bill
  rw [swap_counts]
  refine sum_congr rfl fun g hg=> ?_
  let swap (z:Comparison):Comparison:= ((z.1.1,z.2.1),(z.1.2,z.2.2))
  rw [sq,← Nat.cast_mul,← card_product]
  apply congrArg Nat.cast
  apply card_bij' (fun z _=> swap z) (fun z _=> swap z)
  · intro z hz
    simp only [swap,reach,mem_filter,mem_product] at hz ⊢
    unfold fits at *
    tauto
  · intro z hz
    simp only [swap,reach,mem_filter,mem_product] at hz ⊢
    unfold fits at *
    tauto
  · exact fun _ _=> rfl
  · exact fun _ _=> rfl
set_option maxHeartbeats 1600000 in
theorem short_first (hG:Separated v G) (hv:v≤1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hx:x ∈ P) (hn:P.card ≤ n)
    (hH:0 ≤ H) (hd : ∀ x, ((disk P x (8*v)).card:ℝ) ≤ H) (y:ℂ) :
    ∑ p ∈ P ×ˢ P, bill i v G ((x,y),p) ≤ n * (61000/v*H):= by
  rw [sum_product]
  apply (sum_le_card_nsmul _ _ (61000/v*H) ?_).trans
  · rw [nsmul_eq_mul]
    have:= hG.pos
    gcongr
  intro a ha
  let T:= G.filter fun g=> fuzzy i v g x a
  have ht:T ⊆ G:= filter_subset ..
  have he:(T.card:ℝ)≤61000/v :=
    (hG.mono ht).one hv (hp _ hx) (i:=i) (y:=a) (fun _ h=> (mem_filter.mp h).2)
  have hs (b:ℂ):bill i v G ((x,y),(a,b))=((T.filter fun g=> fuzzy i v g y b).card:ℝ) :=
    by
      unfold bill
      congr 2
      ext g
      simp only [T,mem_filter]
      unfold fits
      tauto
  simp_rw [hs]
  rw [swap_counts]
  refine (sum_le_card_nsmul T _ H ?_).trans ?_
  · intro g hg
    apply le_trans _ (hd (send i g y))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro b hb
    obtain ⟨hb,he⟩:= mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,(norm_sub_rev ..).le.trans he⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he hH
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
set_option maxHeartbeats 1600000 in
theorem short_bill (hG:Separated v G) (hv:v≤1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n)
    (hH:0 ≤ H) (hd : ∀ x, ((disk P x (8*v)).card:ℝ) ≤ H)
    (hr:0 ≤ r) (he : ∀ x, ((disk P x u).card:ℝ) ≤ r) :
    ∑ z∈((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z=> lengthOf z.1 ≤ u), bill i v G z ≤
      n*(r*(n*(61000/v*H))):= by
  have hp':= hG.pos
  rw [sum_filter,sum_product,sum_product]
  refine (sum_le_card_nsmul _ _ (r*(n*(61000/v*H))) ?_).trans ?_
  · intro x hx
    have hs (y:ℂ):lengthOf (x,y) ≤ u ↔ ‖y-x‖ ≤ u:= by
      rw [lengthOf,dist_comm,dist_eq_norm]
    simp only [hs,← ite_sum_zero]
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ (n*(61000/v*H)) (fun y _ =>
      short_first hG hv hp hx hn hH hd y)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (he x) (by positivity)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)
theorem spread_inv (hZ:1 ≤ Z) (hF:0 ≤ F) (h:Spread P (n*F) (Z^100)⁻¹ 1.75)
    (x:ℂ) (a b:ℕ) (ha:a≤100) (hb:(b:ℝ) ≤ a*1.75) :
    ((disk P x (Z^a)⁻¹).card:ℝ) ≤ n*F*(Z^b)⁻¹:= by
  have hz:= one_pos.trans_le hZ
  apply (h x _ (inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ ha))).trans
  rw [inv_rpow (by positivity),← rpow_natCast_mul hz.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact inv_anti₀ (by positivity)
    ((rpow_natCast Z b).symm.le.trans (rpow_le_rpow_of_exponent_le hZ hb))
set_option maxHeartbeats 1600000 in
theorem short_fit (hG:Separated (Z^100)⁻¹ G)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n) (hF:1 ≤ F) (hZ:1 ≤ Z)
    (h:Spread P (n*F) (Z^100)⁻¹ 1.75) :
    ∑ z∈((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z=> lengthOf z.1≤(Z^15)⁻¹),
      bill i (Z^100)⁻¹ G z ≤ credit*(n:ℝ)^4*F^2*(Z^100)⁻¹:= by
  have hz:= one_pos.trans_le hZ
  have hf:= one_pos.trans_le hF
  have hd (x):((disk P x (8*(Z^100)⁻¹)).card:ℝ)≤64*(n*F*(Z^175)⁻¹):= by
    apply (h x _ (by linarith [hG.pos])).trans
    rw [mul_rpow (by norm_num) hG.pos.le,inv_rpow (by positivity),← rpow_natCast_mul hz.le,
      show (↑(100:ℕ):ℝ)*1.75 = ↑(175:ℕ) by norm_num,rpow_natCast]
    have hh:(8:ℝ)^(1.75:ℝ)≤64 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num:(1.75:ℝ)≤2)).trans
        (by norm_num)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity :
      0≤(Z^175)⁻¹)) (by positivity:0≤(n:ℝ)*F)).trans_eq (by ring)
  have hv:= inv_le_one_of_one_le₀ (one_le_pow₀ (n:=100) hZ)
  apply (short_bill hG hv hp hn (by positivity) hd (by positivity)
    (fun x=> spread_inv hZ hf.le h x 15 25 (by decide) (by norm_num))).trans
  calc
    _=3904000*(n:ℝ)^4*F^2*(Z^100)⁻¹:= by field_simp; ring
    _ ≤ _:= by have:= credit_big; gcongr; linarith
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
theorem reach_mean (hG:Separated (Z^100)⁻¹ G)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn:P.card ≤ n) (hF:1 ≤ F) (hZ:1 ≤ Z)
    (h:Spread P (n*F) (Z^100)⁻¹ 1.75) (hs:Z^15 ≤ n) (i:Bool) :
    ∑ g ∈ G, ((reach i P (Z^100)⁻¹ g).card:ℝ)^2 ≤
      8*L n*(credit*(n:ℝ)^4*F^2*(Z^100)⁻¹):= by
  have hz:= one_pos.trans_le hZ
  have hc:= credit_pos
  have hn' : 1 ≤ n:= by exact_mod_cast (one_le_pow₀ hZ).trans hs
  have ht:1≤(Z^15)⁻¹*n:= (le_inv_mul_iff₀ (by positivity)).mpr (by simpa)
  rw [← bill_sum]
  apply whole_sum (f:=fun z:Comparison=> lengthOf z.1) hn' (by positivity) ht (by positivity)
  · exact fun z hz=> seg_short hp (mem_product.mp hz).1
  · exact fun _ _=> Nat.cast_nonneg _
  · exact short_fit hG hp hn hF hZ h
  · exact fun r hr=> long_fit hG hp hn hF hZ h hr
theorem reach_exact {b:ℂ} (hv:0 < v) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (he:tag v g = tag v h)
    (ha:y ∈ P) (hb:b ∈ P)
    (h₁:label v x = label v y) (h₂:label v (send i g x) = label v b) :
    (y,b) ∈ reach i P v h:= by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_⟩
  have hc:= tag_near i hv hg hh (hp _ ha) he
  have hd:= send_dist i hg x y
  rw [dist_eq_norm,dist_eq_norm] at hd
  have h₃:= norm_sub_le_norm_sub_add_norm_sub (send i h y) (send i g y) b
  rw [norm_sub_rev (send i h y) (send i g y)] at h₃
  have h₄:= norm_sub_le_norm_sub_add_norm_sub (send i g y) (send i g x) b
  rw [norm_sub_rev (send i g y) (send i g x),hd] at h₄
  change ‖send i h y - b‖ ≤ 8*v
  linarith [label_diam hv h₁,label_diam hv h₂]
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
-- LowAndMiddle
def flipX (i:Bool) (a:Segment):Segment:= (twist i a.1,a.2)
theorem flip_inj (i:Bool):Function.Injective (flipX i) :=
  Function.LeftInverse.injective (g:=flipX i) (fun a=> by simp [flipX])
def mass (i:Bool) (P:Finset ℂ) (g:Motion):ℝ:= Spin.freq i P g
theorem mass_nn (i:Bool) (P:Finset ℂ) (g:Motion):0 ≤ mass i P g :=
  Nat.cast_nonneg _
theorem mass_ub (i:Bool) (P:Finset ℂ) (g:Motion):mass i P g ≤ P.card :=
  Nat.cast_le.mpr (card_filter_le ..)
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
theorem fiber_first (ha:A ⊆ All P) (i:Bool) (g:Motion) :
    (fiber i A g).image Prod.fst ⊆ dom i P g ×ˢ dom i P g:= by
  intro p hp
  obtain ⟨z,hz,rfl⟩:= mem_image.mp hp
  obtain ⟨hz',rfl⟩:= mem_fiber.mp hz
  exact mem_product.mpr ⟨fst_mem i (ha hz'),snd_mem i (ha hz')⟩
theorem compare_sum (ha:A ⊆ All P) (i:Bool) :
    (A.card:ℝ) ≤ ∑ g ∈ A.image (move i), mass i P g ^2:= by
  rw [card_eq_sum_card_fiberwise (s:=A) (t:=A.image (move i)) (f:=move i)
    (fun _ hz=> mem_image_of_mem _ hz),Nat.cast_sum]
  refine sum_le_sum fun g hg=> ?_
  have hh:= card_le_card (fiber_first ha i g)
  rw [card_image_iff.mpr (source_inj ha i g),card_product,← sq] at hh
  unfold mass Spin.freq
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr hh
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
abbrev Link:= Label × Label
def piece (P:Finset ℂ) (v:ℝ) (a:Label):= P.filter fun x=> label v x = a
def people (P:Finset ℂ) (v:ℝ) (a:Label):ℝ:= (piece P v a).card
def zone (P:Finset ℂ) (v:ℝ) (p:Link):= piece P v p.1 ×ˢ piece P v p.2
def mark (i:Bool) (v:ℝ) (g:Motion) (x:ℂ):= (label v x,label v (send i g x))
def links (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) :=
  (dom i P g).image (mark i v g)
def attend (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) (p:Link):ℝ :=
  ((dom i P g).filter fun x=> mark i v g x = p).card
def load (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) (p:Link) :=
  charge ((piece P v p.1).image (twist i)) (piece P v p.2) g
def tax (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) :=
  ∑ p ∈ links i P v g, load i P v g p
variable {a:Label} {l:Link}
theorem people_nn (P:Finset ℂ) (v:ℝ) (a:Label):0 ≤ people P v a:= Nat.cast_nonneg _
theorem people_pos (ha:a ∈ labels P v):0 < people P v a:= by
  obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
theorem people_sum (P:Finset ℂ) (v:ℝ) :
    ∑ a ∈ labels P v, people P v a=(P.card:ℝ):= by
  unfold people piece labels
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun _ hx=> mem_image_of_mem _ hx)]
theorem attend_sum (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) :
    ∑ p ∈ links i P v g, attend i P v g p = mass i P g:= by
  unfold attend links mass Spin.freq
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise (fun _ hx=> mem_image_of_mem _ hx)]
theorem link_mem (hl:l ∈ links i P v g) :
    l ∈ labels P v ×ˢ labels P v:= by
  obtain ⟨x,hx,rfl⟩:= mem_image.mp hl
  obtain ⟨ha,hb⟩:= mem_filter.mp hx
  exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩
theorem attend_nn (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) (l:Link) :
    0 ≤ attend i P v g l:= Nat.cast_nonneg _
set_option maxHeartbeats 1600000 in
theorem attend_eq (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) (l:Link) :
    attend i P v g l =
    pop (((piece P v l.1).image (twist i)) ×ˢ piece P v l.2) g:= by
  unfold attend pop
  congr 1
  apply card_bij' (fun x _=> (twist i x,send i g x)) (fun p _=> twist i p.1)
  · intro x hx
    obtain ⟨hx,he⟩:= mem_filter.mp hx
    obtain ⟨ha,hb⟩:= mem_filter.mp hx
    exact mem_matchesOf.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (mem_filter.mpr ⟨ha,congrArg Prod.fst he⟩),
        mem_filter.mpr ⟨hb,congrArg Prod.snd he⟩⟩,rfl⟩
  · intro p hp
    obtain ⟨hp,he⟩:= mem_matchesOf.mp hp
    obtain ⟨ha,hb⟩:= mem_product.mp hp
    obtain ⟨x,hx,he'⟩:= mem_image.mp ha
    obtain ⟨hx,h₁⟩:= mem_filter.mp hx
    obtain ⟨hy,h₂⟩:= mem_filter.mp hb
    have hh:send i g x = p.2:= by rw [send,he',he]
    rw [← he',twist_twice]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hh.symm ▸ hy⟩,Prod.ext h₁ ?_⟩
    exact (congrArg (label v) hh).trans h₂
  · exact fun x _=> twist_twice i x
  · intro p hp
    simp [send,(mem_matchesOf.mp hp).2]
theorem load_nn (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) (l:Link) :
    0 ≤ load i P v g l:= charge_nonneg ..
theorem load_mul (hl:l ∈ links i P v g) (he:2 ≤ attend i P v g l) :
    attend i P v g l ^2 =
    load i P v g l * √(people P v l.1*people P v l.2):= by
  have h₁:= people_pos (mem_product.mp (link_mem hl)).1
  have h₂:= people_pos (mem_product.mp (link_mem hl)).2
  have h₃:0 < √(people P v l.1*people P v l.2):= by positivity
  unfold load charge
  rw [← attend_eq,if_pos he,card_image_of_injective _ (twist_iso i).injective]
  exact (div_mul_cancel₀ _ h₃.ne').symm
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
theorem tax_nn (i:Bool) (P:Finset ℂ) (v:ℝ) (g:Motion) :
    0 ≤ tax i P v g:= sum_nonneg fun _ _=> load_nn ..
set_option maxHeartbeats 1600000 in
theorem tax_sum (hC:SparseCount C) (hc:0 ≤ C)
    (hn:P.card ≤ n) (hu : ∀ g ∈ G, ‖g.u‖ = 1) (i:Bool) (v:ℝ) :
    ∑ g ∈ G, tax i P v g≤64*C*L n*n^2:= by
  let T:= labels P v ×ˢ labels P v
  apply le_trans (b:=∑ g ∈ G, ∑ p ∈ T, load i P v g p) (sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (fun _ h=> link_mem h) (fun _ _ _=> load_nn ..))
  have hl:L (pool i P).card≤2*L n:= by
    apply (large_log ((pool_size i P).trans (Nat.mul_le_mul_left 2 hn))).trans
    by_cases hn' : n=0
    · simp [hn',L]
    have ht:(1:ℝ) ≤ n:= by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn'
    unfold L
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    have hs:= Real.log_le_log (by norm_num:(0:ℝ) < 2) (show (2:ℝ)≤2*n by linarith)
    linarith
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ T, 32*C*(2*L n)*(people P v p.1*people P v p.2):= by
      refine sum_le_sum fun p _=> ?_
      have hh:= hC.charge_le (P:=pool i P) hc
        (pool_sub i (show piece P v p.1 ⊆ P from filter_subset ..))
        (show piece P v p.2 ⊆ pool i P from (filter_subset ..).trans subset_union_left) hu
      rw [card_image_of_injective _ (twist_iso i).injective] at hh
      apply hh.trans
      unfold people
      gcongr
    _=64*C*L n*P.card^2:= by
      unfold T
      rw [← mul_sum,sum_product]
      simp only [← mul_sum,people_sum,← sum_mul]
      ring
    _ ≤ _:= by have:= log_scale_nonneg n; gcongr
def gross (P:Finset ℂ) (v:ℝ) (T:Finset Link) :=
  ∑ l ∈ T, √(people P v l.1*people P v l.2)
theorem gross_nn (P:Finset ℂ) (v:ℝ) (T:Finset Link):0 ≤ gross P v T :=
  sum_nonneg fun _ _=> Real.sqrt_nonneg _
set_option maxHeartbeats 1600000 in
theorem attend_bound {T:Finset Link} (ht:T ⊆ links i P v g) :
    ∑ l ∈ T, attend i P v g l≤2*T.card + √(tax i P v g*gross P v T):= by
  let b (l:Link):= √(people P v l.1*people P v l.2)
  let a (l:Link):= load i P v g l
  have hb (l):0 ≤ b l:= sqrt_nonneg _
  have ha (l):0 ≤ a l:= load_nn ..
  have hh (l) (hl:l ∈ T):attend i P v g l≤2 + √(a l)*√(b l):= by
    rcases le_total (attend i P v g l) 2 with h | h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    rw [← Real.sqrt_mul (ha l),← show attend i P v g l ^2 = a l*b l from load_mul (ht hl) h,
      Real.sqrt_sq (attend_nn ..)]
    linarith
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)]
  apply add_le_add le_rfl
  have h₁ : ∑ l ∈ T, a l ≤ tax i P v g :=
    sum_le_sum_of_subset_of_nonneg ht (fun _ _ _=> load_nn ..)
  have hc:= sum_mul_sq_le_sq_mul_sq T (fun l=> √(a l)) (fun l=> √(b l))
  simp only [Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at hc
  have:= tax_nn i P v g
  have:= gross_nn P v T
  apply Real.le_sqrt_of_sq_le
  exact hc.trans (mul_le_mul_of_nonneg_right h₁ (gross_nn ..))
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
structure ScaleOK (n:ℕ) (Z F:ℝ):Prop where
  wide:100 ≤ F
  large:F ≤ Z
  logs:L n ≤ F
  size:Z^330 ≤ n
namespace ScaleOK
variable (sc:ScaleOK n Z F)
include sc
theorem Fpos:0 < F:= by linarith [sc.wide]
theorem largeZ:100 ≤ Z:= sc.wide.trans sc.large
theorem one:1 ≤ Z:= by linarith [sc.largeZ]
theorem pos:0 < Z:= one_pos.trans_le sc.one
theorem powbig {j k:ℕ} (h:j ≤ k):Z^j ≤ Z^k:= pow_le_pow_right₀ sc.one h
theorem powN {j:ℕ} (h:j≤330):Z^j ≤ n:= (sc.powbig h).trans sc.size
theorem npos:0 < (n:ℝ):= by simpa using lt_of_lt_of_le (zero_lt_one) (sc.powN (j:=0) (by decide))
theorem high {j:ℕ} (h:1 ≤ j):100 ≤ Z^j :=
  sc.largeZ.trans (le_self_pow₀ sc.one (by omega))
theorem tiny:0 < (Z^100)⁻¹:= inv_pos.mpr (pow_pos sc.pos _)
theorem disk:(Z^100)⁻¹≤1:= inv_le_one_of_one_le₀ (one_le_pow₀ sc.one)
theorem min_mass:2 ≤ Z^165:= by linarith [sc.high (j:=165) (by decide)]
theorem good_mass:Z^165 ≤ n/Z^96:= by
  have:= sc.pos
  rw [le_div_iff₀ (by positivity),← pow_add]
  exact sc.powN (by decide)
end ScaleOK
structure Traffic (P:Finset ℂ) (n:ℕ) (Z F:ℝ):Prop extends ScaleOK n Z F where
  unit : ∀ x ∈ P, ‖x‖ ≤ 1
  card:P.card ≤ n
  spread:Spread P (n*F) (Z^100)⁻¹ 1.75
  heavy : ∀ a ∈ labels P (Z^100)⁻¹, (n:ℝ)/Z^177 ≤ people P (Z^100)⁻¹ a
def Light (i:Bool) (P:Finset ℂ) (n:ℕ) (Z T:ℝ) (g:Motion) :=
  tax i P (Z^100)⁻¹ g ≤ T*mass i P g^2/n
def Big (i:Bool) (P:Finset ℂ) (n:ℕ) (Z T:ℝ) (g:Motion) :=
  n/Z^96 < mass i P g ∧ Light i P n Z T g
theorem zone_area (P:Finset ℂ) (v:ℝ) (l:Link) :
    ((zone P v l).card:ℝ) = people P v l.1 * people P v l.2:= by
  rw [zone,card_product,Nat.cast_mul]; rfl
set_option maxHeartbeats 1600000 in
theorem zones_le (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hv:0 < v) (hg : ‖g.u‖ = 1)
    (hh : ‖h.u‖ = 1) (he:tag v g = tag v h) :
    ∑ l ∈ links i P v g, ((zone P v l).card:ℝ)≤(reach i P v h).card:= by
  have hu:(links i P v g).biUnion (zone P v) ⊆ reach i P v h:= by
    intro a ha
    obtain ⟨l,hl,ha⟩:= mem_biUnion.mp ha
    obtain ⟨x,hx,rfl⟩:= mem_image.mp hl
    obtain ⟨hy,hb⟩:= mem_product.mp ha
    obtain ⟨hy,h₁⟩:= mem_filter.mp hy
    obtain ⟨hb,h₂⟩:= mem_filter.mp hb
    exact reach_exact hv hg hh hp he hy hb h₁.symm h₂.symm
  have hd:Set.PairwiseDisjoint (links i P v g:Set Link) (zone P v):= by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro z hz hw
    have eq (l) (h:z ∈ zone P v l):(label v z.1,label v z.2) = l :=
      Prod.ext (mem_filter.mp (mem_product.mp h).1).2 (mem_filter.mp (mem_product.mp h).2).2
    exact hne ((eq a hz).symm.trans (eq b hw))
  rw [← Nat.cast_sum,← card_biUnion hd]
  exact Nat.cast_le.mpr (card_le_card hu)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
set_option maxHeartbeats 1600000 in
theorem link_volume {T m k b J:ℝ} (sc:ScaleOK n Z F)
    (hk:Z^165 ≤ k) (hJ:0 ≤ J) (_hT:0 ≤ T) (hb:0 ≤ b)
    (hs:k≤2*J+√(T*b)) (ht:T ≤ F*k^2/n)
    (hm:J*(n/Z^177:ℝ)^2 ≤ m) (hc:b*(n/Z^177:ℝ) ≤ m) :
    (n:ℝ)^2/Z^190 ≤ m:= by
  have hz:= sc.pos
  have hn:= sc.npos
  have h0:0 < k:= lt_of_lt_of_le (by positivity) hk
  by_contra! h
  have hj:J ≤ Z^164:= by
    apply le_of_mul_le_mul_right _ (show 0 < (n/Z^177:ℝ)^2 by positivity)
    exact hm.trans (h.le.trans_eq (by field_simp))
  have hk' : 100*J ≤ k:= by
    apply le_trans _ hk
    rw [show (165:ℕ)=1+164 by decide,pow_add,pow_one]
    exact mul_le_mul sc.largeZ hj hJ hz.le
  have h₁:b ≤ n/Z^13:= by
    apply le_of_mul_le_mul_right _ (show 0 < (n/Z^177:ℝ) by positivity)
    exact hc.trans (h.le.trans_eq (by field_simp))
  have h₂:T*b ≤ k^2/100:= by
    apply (mul_le_mul ht h₁ hb (by have:= sc.Fpos; positivity)).trans
    have hf:100*F ≤ Z^13:= by
      apply le_trans _ (sc.powbig (by decide:2≤13))
      rw [sq]; exact mul_le_mul sc.largeZ sc.large sc.Fpos.le hz.le
    field_simp
    rwa [mul_comm]
  have hs' : √(T*b) ≤ k/2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith [sq_nonneg k]⟩
  linarith
set_option maxHeartbeats 1600000 in
theorem Traffic.volume (ht:Traffic P n Z F) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1)
    (he:tag (Z^100)⁻¹ g = tag (Z^100)⁻¹ h) (hk:Z^165 ≤ mass i P g)
    (ha:Light i P n Z F g) :
    (n:ℝ)^2/Z^190≤(reach i P (Z^100)⁻¹ h).card:= by
  let v:= (Z^100)⁻¹
  let T:= links i P v g
  have hf (l) (hl:l ∈ T):(n/Z^177:ℝ)^2≤((zone P v l).card:ℝ):= by
    rw [zone_area,sq]
    have:= ht.pos
    exact mul_le_mul (ht.heavy _ (mem_product.mp (link_mem hl)).1)
      (ht.heavy _ (mem_product.mp (link_mem hl)).2) (by positivity) (people_nn ..)
  have hd:= zones_le (i:=i) ht.unit ht.tiny hg hh he
  have hs:= attend_bound (i:=i) (g:=g) (v:=v) (P:=P) Subset.rfl
  rw [attend_sum] at hs
  apply link_volume ht.toScaleOK hk (Nat.cast_nonneg _) (tax_nn ..) (gross_nn ..) hs ha
  · rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum hf).trans hd
  unfold gross
  rw [sum_mul]
  apply le_trans _ hd
  refine sum_le_sum fun l hl=> ?_
  rw [← zone_area]
  have hl':= Real.le_sqrt_of_sq_le (hf l hl)
  exact (mul_le_mul_of_nonneg_left hl' (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
theorem ScaleOK.log_range (sc:ScaleOK n Z F) :
    1 + Real.log (n/Z^96) - Real.log (Z^165)≤4*L n:= by
  have hn:= sc.npos
  have hz:= sc.pos
  have h₁:= one_le_pow₀ (n:=96) sc.one
  have h₂:= Real.log_nonneg (one_le_pow₀ (n:=165) sc.one)
  have he:= Real.log_le_log (by positivity:0 < (n:ℝ)/Z^96) (div_le_self hn.le h₁)
  have h₃:1 ≤ n:= Nat.cast_pos.mp hn
  linarith [log_le_L h₃,log_scale (n:=n) (by exact_mod_cast h₃)]
theorem ScaleOK.product_bound {M:ℝ} (sc:ScaleOK n Z F) (hm:(n:ℝ)^2/Z^190 ≤ M) :
    (n:ℝ)/Z^96 + 2*n/Z^165 + √M≤4*(Z^95*M/n):= by
  have hn:= sc.npos
  have hz:= sc.pos
  have h₁:n/Z^95 ≤ √M:= by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (le_of_eq (by field_simp)) hm
  have h₂ : √M ≤ Z^95*M/n:= by
    rw [le_div_iff₀ hn]
    have h₃:= mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp h₁)
      (Real.sqrt_nonneg M)
    rw [← mul_assoc,Real.mul_self_sqrt (le_trans (by positivity) hm)] at h₃
    rwa [mul_comm (Z^95)]
  have h₃:= div_le_div_of_nonneg_left hn.le (by positivity)
    (sc.powbig (by decide:95≤96))
  have h₄:= div_le_div_of_nonneg_left hn.le (by positivity)
    (sc.powbig (by decide:95≤165))
  rw [mul_div_assoc]
  linarith
def stage (i:Bool) (P:Finset ℂ) (n:ℕ) (Z F:ℝ) (g:Motion):Prop :=
  ‖g.u‖ = 1 ∧ Z^165 ≤ mass i P g ∧ mass i P g ≤ n/Z^96 ∧ Light i P n Z F g
set_option maxHeartbeats 1600000 in
theorem band_bound (ht:Traffic P n Z F) (hc:SparseCount C) (hc' : 0 ≤ C)
    (hs : ∀ g ∈ G, stage i P n Z F g)
    (hh:h ∈ G) (he : ∀ g ∈ G, tag (Z^100)⁻¹ g = tag (Z^100)⁻¹ h) :
    ∑ g ∈ G, mass i P g ^ 2 ≤
      128*C*L n*Z^95/n * ((reach i P (Z^100)⁻¹ h).card:ℝ)^2:= by
  let v:= (Z^100)⁻¹
  let E:= reach i P v h
  let Q:= E.image (flipX i)
  have hQ:Q ⊆ pool i P ×ˢ pool i P:= cluster_sub i (filter_subset ..)
  have hs' (g) (hg:g ∈ G):pop Q g = mass i P g:= by
    apply cluster_pop (filter_subset ..)
    intro x hx
    have hm:= mem_filter.mp hx
    exact reach_exact ht.tiny (hs g hg).1 (hs h hh).1 ht.unit (he g hg) hm.1 hm.2 rfl rfl
  have hb:= (hc.band hc' hQ (fun g hg=> (hs g hg).1) ht.min_mass ht.good_mass
    (fun g hg=> by rw [hs' g hg]; exact ⟨(hs g hg).2.1,(hs g hg).2.2.1⟩)).1
  rw [sum_congr rfl (g:=fun g=> mass i P g ^ 2) (fun g hg=> by rw [hs' g hg])] at hb
  have hq:Q.card = E.card:= card_image_of_injective _ (flip_inj i)
  rw [hq] at hb
  apply hb.trans
  have hl:= log_scale_nonneg n
  have h₁:= hs h hh
  have hm:(n:ℝ)^2/Z^190 ≤ E.card:= ht.volume h₁.1 h₁.1 rfl h₁.2.1 h₁.2.2.2
  have hp:((pool i P).card:ℝ)≤2*n:= by
    exact_mod_cast (pool_size i P).trans (Nat.mul_le_mul_left 2 ht.card)
  have hz:= ht.pos
  have hn:= ht.npos
  have hw:0≤1 + Real.log (n/Z^96) - Real.log (Z^165):= by
    linarith [Real.log_le_log (by positivity) ht.good_mass]
  calc
    _≤8*(C*(4*(Z^95*E.card/n))*E.card)*(4*L n):= by
      apply mul_le_mul _ ht.log_range hw (by positivity)
      have hh':= ht.product_bound hm
      gcongr
      exact le_trans (by gcongr) hh'
    _ = _:= by change _ = _ * (E.card:ℝ)^2; ring
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
theorem sum_reps {α β:Type*} [DecidableEq β] (A:Finset α) (f:α → β) (w:α → ℝ) :
    ∃ B ⊆ A, Set.InjOn f B ∧
      ∑ a ∈ A, w a = ∑ b ∈ B, ∑ a ∈ A.filter (fun a=> f a = f b), w a:= by
  obtain ⟨B,hB,hi,he⟩:= exists_subset_injOn_image_eq_of_surjOn (f:=f) (A:Set α) (A.image f)
    (fun _ hy=> by simpa using hy)
  refine ⟨B,hB,hi,?_⟩
  rw [← sum_fiberwise_of_maps_to (s:=A) (g:=f) (t:=A.image f)
    (fun _ hx=> mem_image_of_mem _ hx),← he,sum_image hi]
set_option maxHeartbeats 1600000 in
theorem Traffic.mid_cost (ht:Traffic P n Z F) (hc:SparseCount C) (hc' : 0 ≤ C)
    (hs : ∀ g ∈ G, stage i P n Z F g) :
    ∑ g ∈ G, mass i P g^2≤1024*C*credit*n^3:= by
  obtain ⟨B,hB,hi,he⟩:= sum_reps G (tag (Z^100)⁻¹) (fun g=> mass i P g ^2)
  have hb:Separated (Z^100)⁻¹ B:= ⟨ht.tiny,fun g hg=> (hs g (hB hg)).1,hi⟩
  have hn:= ht.npos
  have hz:= ht.pos
  have hf:= ht.Fpos
  have hl:= log_scale_nonneg n
  have cc:= credit_pos
  rw [he]
  apply (sum_le_sum fun b h=> band_bound ht hc hc'
    (G:=G.filter fun g=> tag (Z^100)⁻¹ g = tag (Z^100)⁻¹ b)
    (i:=i) (fun _ hg=> hs _ (mem_filter.mp hg).1) (mem_filter.mpr ⟨hB h,rfl⟩)
    (fun _ hg=> (mem_filter.mp hg).2)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (reach_mean hb ht.unit ht.card (by linarith [ht.wide])
    ht.one ht.spread (ht.powN (by decide)) i) (by positivity)).trans
  have hw:= ht.logs.trans ht.large
  calc
    _≤128*C*Z*Z^95/n * (8*Z*(credit*(n:ℝ)^4*Z^2*(Z^100)⁻¹)):= by
      have hx:= ht.large
      gcongr
    _=1024*C*credit*n^3/Z:= by field_simp; ring
    _ ≤ _:= div_le_self (by positivity) ht.one
theorem ScaleOK.expensive (ht:ScaleOK n Z F) (hc:SparseCount C) (hc' : 0 ≤ C)
    (hn:P.card ≤ n) (hu : ∀ g ∈ G, ‖g.u‖ = 1)
    (hs : ∀ g ∈ G, ¬ Light i P n Z F g) :
    ∑ g ∈ G, mass i P g^2≤64*C*n^3:= by
  have hf:= ht.Fpos
  have hz:= ht.npos
  have hh (g) (hg:g ∈ G):mass i P g^2 ≤ tax i P (Z^100)⁻¹ g * n/F:= by
    rw [le_div_iff₀ hf,mul_comm _ F]
    exact (div_le_iff₀ hz).mp (le_of_not_ge (hs g hg))
  apply (sum_le_sum hh).trans
  rw [← sum_div,← sum_mul]
  apply le_trans (b:=64*C*F*n^2*n/F)
  · have he:= (tax_sum hc hc' hn hu i (Z^100)⁻¹).trans
      (show 64*C*L n*n^2≤64*C*F*n^2 by have:= ht.logs; gcongr)
    gcongr
  exact le_of_eq (by field_simp)
set_option maxHeartbeats 1600000 in
theorem Traffic.eliminate (ht:Traffic P n Z F) (hc:SparseCount C) (hc' : 0 ≤ C)
    (ha:A ⊆ All P) (hs : ∀ z ∈ A, Z^165 ≤ mass i P (move i z) ∧
      ¬ Big i P n Z F (move i z)) :
    (A.card:ℝ)≤(1024*credit+64)*C*n^3:= by
  let G:= A.image (move i)
  have hg (g) (h:g ∈ G) : ‖g.u‖ = 1 ∧ Z^165 ≤ mass i P g ∧ ¬ Big i P n Z F g:= by
    obtain ⟨z,hz,rfl⟩:= mem_image.mp h
    exact ⟨unit_move i (ha hz),hs z hz⟩
  apply (compare_sum ha i).trans
  rw [← sum_filter_add_sum_filter_not G (Light i P n Z F)]
  apply le_trans (b:=1024*C*credit*n^3+64*C*n^3)
  · apply add_le_add
    · apply ht.mid_cost hc hc'
      intro g h
      obtain ⟨h,h'⟩:= mem_filter.mp h
      obtain ⟨hu,hk,hb⟩:= hg g h
      exact ⟨hu,hk,le_of_not_gt (fun h₀=> hb ⟨h₀,h'⟩),h'⟩
    · exact ht.expensive hc hc' ht.card (fun g h=> (hg g (mem_filter.mp h).1).1)
        (fun _ h=> (mem_filter.mp h).2)
  exact le_of_eq (by ring)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
theorem ScaleOK.low (sc:ScaleOK n Z F) (hz:F^400 ≤ Z):LowScale (Z^165) F n where
  big:= sc.wide
  wide:= hz.trans (le_self_pow₀ sc.one (by decide))
  small:= by rw [← pow_mul]; exact sc.size
  logs:= sc.logs
set_option maxHeartbeats 1600000 in
theorem scale_spread (hZ:1 ≤ Z) (hF:1 ≤ F) (hn:P.card ≤ n)
    (h:Spread P (n*F) (Z^100)⁻¹ 1.75):Spread P (n*F) (Z^165)⁻¹ 1.05:= by
  intro x t ht
  have hz:= one_pos.trans_le hZ
  have hf:= one_pos.trans_le hF
  have hp:= lt_of_lt_of_le (by positivity) ht
  rcases le_total 1 t with hb|hb
  · have hc:(disk P x t).card ≤ n:= (card_filter_le ..).trans hn
    exact (Nat.cast_le.mpr hc).trans
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hF).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hb (by norm_num))))
  rcases le_total (Z^100)⁻¹ t with he|he
  · exact (h x t he).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hb (by norm_num)) (by positivity))
  have hq:disk P x t ⊆ disk P x (Z^100)⁻¹:= fun _ hy =>
    mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans he⟩
  apply (Nat.cast_le.mpr (card_le_card hq)).trans
  apply (spread_inv hZ hf.le h x 100 175 (by decide) (by norm_num)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (rpow_le_rpow (by positivity) ht (by norm_num:(0:ℝ)≤1.05))
  rw [inv_rpow (by positivity),← rpow_natCast_mul hz.le]
  apply inv_anti₀ (by positivity)
  exact (rpow_le_rpow_of_exponent_le hZ (by norm_num:(↑(165:ℕ):ℝ)*1.05 ≤ ↑(175:ℕ))).trans_eq
    (rpow_natCast ..)
def Valid (P:Finset ℂ) (n:ℕ) (Z F:ℝ) (z:Comparison) :=
  ∃ i:Bool, Big i P n Z F (move i z)
set_option maxHeartbeats 1600000 in
theorem Traffic.invalid {M:ℝ} {B:ℕ} (ht:Traffic P n Z F) (hc:SparseCount C) (hc' : 0 ≤ C)
    (hz₀:F^400 ≤ Z) (hM:LowCost M) (ha:A ⊆ All P) (hb : ∀ z ∈ A, LineCap P B z.1)
    (hs : ∀ z ∈ A, ¬ Valid P n Z F z) :
    (A.card:ℝ)≤(M*(B+1)*(1+log F) + 2*((1024*credit+64)*C))*n^3:= by
  let D (i:Bool):= A.filter fun z=> Z^165 ≤ mass i P (move i z)
  let R:= A.filter fun z=> ∀ i, mass i P (move i z) < Z^165
  have hh:A ⊆ R ∪ D false ∪ D true:= by
    intro z hz
    simp only [R,D,mem_union,mem_filter,hz,true_and,Bool.forall_bool]
    by_cases h:Z^165 ≤ mass false P (move false z)
    · exact Or.inl (Or.inr h)
    by_cases h' : Z^165 ≤ mass true P (move true z)
    · exact Or.inr h'
    exact Or.inl (Or.inl ⟨lt_of_not_ge h,lt_of_not_ge h'⟩)
  have hd (i:Bool):((D i).card:ℝ)≤(1024*credit+64)*C*n^3 :=
    ht.eliminate hc hc' ((filter_subset ..).trans ha) (fun z hz =>
      ⟨(mem_filter.mp hz).2,fun he=> hs z (mem_filter.mp hz).1 ⟨i,he⟩⟩)
  have hs':= scale_spread ht.one (by linarith [ht.wide]) ht.card ht.spread
  have hr:(R.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3:= by
    apply hM (ht.low hz₀) ht.card ht.unit hs' ((filter_subset ..).trans ha)
      (fun z hz=> hb z (mem_filter.mp hz).1)
    intro z hz i
    exact ((mem_filter.mp hz).2 i).le.trans (le_mul_of_one_le_right
      (pow_nonneg ht.pos.le _) (one_le_pow₀ (by linarith [ht.wide])))
  have hl:= (card_le_card hh).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  have hh':= Nat.cast_le (α:=ℝ) |>.mpr hl
  push_cast at hh'
  linarith only [hh',hd false,hd true,hr]
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset
open scoped Classical ComplexConjugate InnerProductSpace
namespace Erdos89.Beck
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
-- Shrink
theorem det_update (x:V) (f:V →ₗ[ℂ] ℂ) :
    LinearMap.det (LinearMap.id + f.smulRight x)=1 + f x:= by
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
    LinearMap.det (shrink x)=1/2:= by
  rw [shrink,det_update,map_smul,smul_eq_mul]
  change 1 + -1 / 2 * inner ℂ x x=(1:ℂ) / 2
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
    LinearMap.det (step x)=1:= by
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
    cost (step x y) - cost y≤2 / (Module.finrank ℂ V:ℝ) -
      (if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4:= by
  let d:= Module.finrank ℂ V
  have r:= rescale_one d
  have hr:= one_pos.trans_le r
  have hh:cost (step x y)≤2/(d:ℝ) + cost (shrink x y):= by
    have h₁:1 + ‖step x y‖^2≤(rescale d)^2 * (1 + ‖shrink x y‖^2):= by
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
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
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
variable {ι:Type}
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
  change Φ B - Φ A≤(P.card:ℝ)*(2/d) -
    (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2)/4 at hh
  change _≤12 * P.card / (d:ℝ)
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
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
variable {ι:Type}
-- Welch
def frame (S:Finset ι) (v:ι → V) (x:V):V :=
  ∑ i ∈ S, inner ℂ (v i) x • v i
omit [FiniteDimensional ℂ V] in
theorem mul_inner (x y:V):inner ℂ x y * inner ℂ y x=(‖inner ℂ x y‖:ℂ)^2:= by
  rw [← inner_conj_symm y x,RCLike.mul_conj]
  rfl
omit [FiniteDimensional ℂ V] in
theorem frame_diag (S:Finset ι) (v:ι → V) (x:V) :
    ‖inner ℂ (frame S v x) x‖ = ∑ i ∈ S, ‖inner ℂ (v i) x‖^2:= by
  have he:inner ℂ (frame S v x) x=(↑(∑ i ∈ S, ‖inner ℂ (v i) x‖^2):ℂ):= by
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
    _=(∑ j, inner ℂ (v k) (b j) * inner ℂ (b j) (v i)) * inner ℂ (v i) (v k):= by
      rw [sum_mul]
      exact sum_congr rfl fun j _=> by ring
    _ = _:= by rw [b.sum_inner_mul_inner,mul_comm,mul_inner]
theorem welch (S:Finset ι) (v:ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1) :
    (S.card:ℝ)^2≤(Module.finrank ℂ V:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2):= by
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
    (S.card:ℝ)^2≤(Module.finrank ℂ W:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2):= by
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
    (S.card:ℝ)^2≤2*r*∑ a ∈ S.offDiag, correlation v a:= by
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
variable {t:ℕ}
def basis (t:ℕ):= (EuclideanSpace.basisFun (Idx t) ℂ).toBasis
theorem dim_space (t:ℕ):Module.finrank ℂ (Space t) = t^2:= by
  rw [Module.finrank_eq_card_basis (basis t)]
  simp [Idx,sq]
def lift (t:ℕ) (x y:ℂ):Space t :=
  ∑ i:Idx t, (x^i.1.val * y^i.2.val) • basis t i
def linePoly (g:Motion) (i:Idx t):ℂ[X]:= X^i.1.val * (C g.u * X+C g.v)^i.2.val
theorem line_degree (g:Motion) (i:Idx t):(linePoly g i).natDegree < 2*t:= by
  have h:(C g.u * X+C g.v).natDegree≤1:= by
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
    ∃ W:Submodule ℂ (Space t), Module.finrank ℂ W≤2*t ∧
      ∀ x:ℂ, direction (A (lift t x (g.act x))) ∈ W:= by
  let S:= (range (2*t)).image (fun k=> A (col t g k))
  let W:= Submodule.span ℂ (S:Set (Space t))
  have hs:S.card≤2*t:= card_image_le.trans (card_range _).le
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
    (hS : ∀ x ∈ S, a (lift t x (g.act x))=0) (z:ℂ):a (lift t z (g.act z))=0:= by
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
theorem series_coeff {f:Fin t → ℂ} (h:series f=0) (i:Fin t):f i=0:= by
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
theorem few_lines_through (a:Space t →ₗ[ℂ] ℂ) (ha:a≠0)
    {x y:ℂ} (G:Finset Motion) (hg : ∀ g ∈ G, g.act x = y)
    (hz : ∀ g ∈ G, ∀ z, a (lift t z (g.act z))=0):G.card ≤ t:= by
  by_contra! ht
  have hv (z:ℂ) (hzx:z ≠ x):vertical a z=0:= by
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
  have hr (j:Fin t):rowPoly a j=0:= by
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
variable {P G:Finset ℂ} {f:ℂ → ℂ} {g:Motion} {x:ℂ} {t m:ℕ}
@[simp] theorem mem_section {x} : x ∈ sectionOf P f g ↔ x ∈ P ∧ g.act x = f x:= mem_filter
set_option maxHeartbeats 1600000 in
theorem many_good (A:Space t →ₗ[ℂ] Space t)
    (h : ∀ x ∈ G, ‖direction (A (lift t x (f x)))‖ = 1)
    (hsize:8*t≤(sectionOf P f g).card)
    (hb:(sectionOf (P \ G) f g).card≤2*t) :
    ((sectionOf P f g).card:ℝ)^2≤16*t * ∑ a∈(sectionOf G f g).offDiag,
      correlation (fun x=> direction (A (lift t x (f x)))) a:= by
  have hh:sectionOf P f g ⊆ sectionOf (P \ G) f g ∪ sectionOf G f g:= by
    intro x hx
    obtain ⟨hx,he⟩:= mem_section.mp hx
    by_cases hg:x ∈ G
    · exact mem_union_right _ (mem_section.mpr ⟨hg,he⟩)
    exact mem_union_left _ (mem_section.mpr ⟨mem_sdiff.mpr ⟨hx,hg⟩,he⟩)
  have hc:= (card_le_card hh).trans (card_union_le ..)
  have hs:((sectionOf P f g).card:ℝ)≤2*(sectionOf G f g).card:= by
    exact_mod_cast (show (sectionOf P f g).card≤2*(sectionOf G f g).card by omega)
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
    (∑ g ∈ U, ∑ a∈(sectionOf G f g).offDiag, w a) ≤ ∑ a ∈ G ×ˢ G, w a:= by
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
    (a:Space t →ₗ[ℂ] ℂ) (ha:a≠0) (hz : ∀ x ∈ P \ G, a (lift t x (f x))=0)
    (hu : ∀ g ∈ U, 2*t < (sectionOf (P \ G) f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, (sectionOf P f g).card ^ 2) ≤ m * (P.card * t):= by
  have hzero (g) (hg:g ∈ U) (z):a (lift t z (g.act z))=0:= by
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
    (hu : ∀ g ∈ U, 8*t≤(sectionOf P f g).card)
    (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
    (∑ g ∈ U, ((sectionOf P f g).card:ℝ)^2) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t):= by
  obtain ⟨A,G,hG,hbad,h₁,h₂⟩:= radial P (fun x=> lift t x (f x))
    (by rw [dim_space]; positivity) hp
  let d (g:Motion):= (sectionOf (P \ G) f g).card≤2*t
  let I:= U.filter d
  let J:= U.filter (fun g=> ¬d g)
  let u (x):= direction (A (lift t x (f x)))
  have hi : ∑ g ∈ I, ((sectionOf P f g).card:ℝ)^2≤192 * P.card^2 / t:= by
    have hw:= correlation_total G u h₁ h₂
    rw [dim_space,Nat.cast_pow] at hw
    have hle:(G.card:ℝ) ≤ P.card:= Nat.cast_le.mpr (card_le_card hG)
    have ht' : 0 < (t:ℝ):= by exact_mod_cast ht
    calc
      _ ≤ ∑ g ∈ I, 16*t * ∑ a∈(sectionOf G f g).offDiag, correlation u a :=
        sum_le_sum fun g h=> many_good A h₁ (hu g (mem_filter.mp h).1) (mem_filter.mp h).2
      _≤16*t * ((G.card:ℝ) * (12*P.card/(t:ℝ)^2)):= by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((line_sums I G f _ (fun _=> sq_nonneg _)).trans hw) (by positivity)
      _ ≤ _:= by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle
          (by positivity:0≤12*P.card/(t:ℝ)^2)) (by positivity:0≤16*(t:ℝ))).trans_eq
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
    p∈(sectionOf P f (join f p)).offDiag:= by
  obtain ⟨hx,hy,hxy⟩:= mem_offDiag.mp h
  exact mem_offDiag.mpr ⟨mem_section.mpr ⟨hx,Motion.first (p,(f p.1,f p.2))⟩,
    mem_section.mpr ⟨hy,Motion.second (z:=(p,(f p.1,f p.2))) (vec_ne_zero h)⟩,hxy⟩
set_option maxHeartbeats 1600000 in
theorem rich_pairs (hp:P.Nonempty) (ht:0 < t)
    (hm : ∀ g, (sectionOf P f g).card ≤ m) :
    (((P.offDiag.filter fun p=> 8*t≤(sectionOf P f (join f p)).card).card):ℝ) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t):= by
  let S:= P.offDiag.filter fun p=> 8*t≤(sectionOf P f (join f p)).card
  let U:= S.image (join f)
  have hu (g) (hg:g ∈ U):8*t≤(sectionOf P f g).card:= by
    obtain ⟨p,hp,rfl⟩:= mem_image.mp hg
    exact (mem_filter.mp hp).2
  apply le_trans _ (rich_lines hp ht U hu (fun g _=> hm g))
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=U) (f:=join f)
    (fun _ h=> mem_image_of_mem _ h),Nat.cast_sum]
  apply sum_le_sum
  intro g _
  have he:S.filter (fun p=> join f p = g)⊆(sectionOf P f g).offDiag:= by
    intro p h
    obtain ⟨hp,rfl⟩:= mem_filter.mp h
    exact join_hits (mem_filter.mp hp).1 f
  have hc:= card_le_card he
  rw [offDiag_card] at hc
  exact_mod_cast hc.trans (show _≤(sectionOf P f g).card^2 by rw [sq]; omega)
end Erdos89.Beck
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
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
  have he' : x=(t:ℂ)*(p.2-p.1)+p.1:= sub_eq_iff_eq_add.mp he
  apply mem_section.mpr
  refine ⟨hx,?_⟩
  change g.u*x+g.v = conj x
  rw [he',map_add,map_mul,map_sub,Complex.conj_ofReal]
  linear_combination (1-(t:ℂ))*h₁ + t*h₂
theorem section_sq {a:ℂ} (hx:x ∈ sectionOf P conj g)
    (ha:a ∈ sectionOf P conj g) :
    g.u*(x-a)^2=((dist x a:ℝ):ℂ)^2:= by
  have h₁:= (mem_section.mp hx).2
  have h₂:= (mem_section.mp ha).2
  unfold act at h₁ h₂
  rw [dist_eq_norm,← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj,map_sub]
  linear_combination (x-a)*h₁ - (x-a)*h₂
set_option maxHeartbeats 1600000 in
theorem section_size (P:Finset ℂ) (g:Motion) :
    (sectionOf P conj g).card≤2*distinctDistances P + 2:= by
  let T:= sectionOf P conj g
  obtain he | ⟨a,ha⟩:= T.eq_empty_or_nonempty
  · exact le_trans (le_of_eq (show T.card=0 by simp [he])) (Nat.zero_le _)
  have he:T.image (fun x=> dist x a) ⊆ insert 0 (distanceSet P):= by
    intro d hd
    obtain ⟨x,hx,rfl⟩:= mem_image.mp hd
    by_cases h:x = a
    · simp [h]
    exact mem_insert_of_mem (mem_distanceSet.mpr
      ⟨x,(mem_section.mp hx).1,a,(mem_section.mp ha).1,h,rfl⟩)
  have ht:((T.image (fun x=> dist x a)).card:ℝ)≤(distinctDistances P:ℝ)+1 :=
    by exact_mod_cast (card_le_card he).trans (card_insert_le ..)
  have hs:(T.card:ℝ)≤(distinctDistances P+1:ℝ)*2:= by
    refine occupancy ht (by norm_num) fun x hx=> ?_
    have hd:T.filter (fun y=> dist y a = dist x a) ⊆ {x,a+a-x}:= by
      intro y hy
      obtain ⟨hy,he⟩:= mem_filter.mp hy
      rw [mem_insert,mem_singleton]
      by_cases hu:g.u=0
      · apply Or.inl
        apply (starRingEnd ℂ).injective
        have h₁:= (mem_section.mp hx).2
        have h₂:= (mem_section.mp hy).2
        simp only [act,hu,zero_mul,zero_add] at h₁ h₂
        exact h₂.symm.trans h₁
      have hh:(y-a)^2=(x-a)^2:= by
        apply mul_left_cancel₀ hu
        rw [section_sq hy ha,section_sq hx ha,he]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
      · exact Or.inl (sub_left_inj.mp h)
      exact Or.inr (by linear_combination h)
    exact_mod_cast (card_le_card hd).trans ((card_insert_le ..).trans (by simp :
      ({a+a-x}:Finset ℂ).card+1≤2))
  have:T.card≤(distinctDistances P+1)*2:= by exact_mod_cast hs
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
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
def Few (P:Finset ℂ) (n b:ℕ):= (distinctDistances P:ℝ)*b^10 ≤ n
theorem Few.sub (h:Few P n b) (he:E ⊆ P):Few E n b :=
  le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (distinctDistances_mono he))
    (pow_nonneg (Nat.cast_nonneg _) _)) h
structure Quota (n b:ℕ) (F:ℝ):Prop where
  big:(1000:ℝ) ≤ b
  small:(b:ℝ)^10 ≤ n
  ratio:(b:ℝ) ≤ F
  slow:log F ≤ b
  sparse : ∃ C:ℝ, 1 ≤ C ∧ SparseCount C ∧ C ≤ b∧(1024*credit+64)*C ≤ b
  low : ∃ M, 1 ≤ M ∧ LowCost M ∧ M ≤ b
namespace Quota
variable (q:Quota n b F)
include q
theorem one:(1:ℝ) ≤ b:= by linarith [q.big]
theorem pos:0 < (b:ℝ):= one_pos.trans_le q.one
theorem posF:0 < F:= q.pos.trans_le q.ratio
theorem oneF:1 ≤ F:= q.one.trans q.ratio
theorem powN {j:ℕ} (h:j≤10):(b:ℝ)^j ≤ n :=
  (pow_le_pow_right₀ q.one h).trans q.small
theorem npos:0 < (n:ℝ):= lt_of_lt_of_le (pow_pos q.pos _) q.small
def remove (P:Finset ℂ) (b:ℕ) :=
  P.diag ∪ P.offDiag.filter fun p=> ¬ LineCap P (8*b^2) p
theorem remove_le (hp:P.card ≤ n) (hf:Few P n b) :
    ((remove P b).card:ℝ)≤200*n^2/(b:ℝ)^2:= by
  have hb:= q.pos
  have hd:((distinctDistances P:ℝ)+1)*b^4≤2*n:= by
    have h₀:= (pow_le_pow_right₀ q.one (by decide:4≤10))
    have he:= (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (distinctDistances P))).trans hf
    linarith [q.powN (j:=4) (by decide)]
  have hn:= q.npos
  apply (Nat.cast_le.mpr (card_union_le ..)).trans
  rw [Nat.cast_add,diag_card]
  apply (add_le_add (Nat.cast_le.mpr hp) (line_saving P
    (b:=b^2) (pow_pos (Nat.cast_pos.mp hb) _))).trans
  rw [Nat.cast_pow]
  apply le_trans (b:=(n:ℝ)+(192*n^2/(b:ℝ)^2+(2*distinctDistances P+2:ℝ)*(n*(b:ℝ)^2)))
  · gcongr
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith [q.powN (j:=2) (by decide)]
set_option maxHeartbeats 1600000 in
theorem trim (hp:P.card ≤ n) (hf:Few P n b) (hs:S ⊆ P ×ˢ P)
    (hS:(n:ℝ)^2/b ≤ S.card) :
    ∃ T ⊆ S, T ⊆ P.offDiag∧(∀ p ∈ T, LineCap P (8*b^2) p) ∧
      (n:ℝ)^2/(2*b) ≤ T.card:= by
  have hb:= q.pos
  have hn:= q.npos
  let T:= S \ remove P b
  have hh (p) (h:p ∈ T):p ∈ P.offDiag ∧ LineCap P (8*b^2) p:= by
    obtain ⟨h,h'⟩:= mem_sdiff.mp h
    have ho:p ∈ P.offDiag:= by
      rw [← product_sdiff_diag]; exact mem_sdiff.mpr ⟨hs h,fun he=> h' (mem_union_left _ he)⟩
    exact ⟨ho,of_not_not (fun he=> h' (mem_union_right _ (mem_filter.mpr ⟨ho,he⟩)))⟩
  refine ⟨T,sdiff_subset,fun p h=> (hh p h).1,fun p h=> (hh p h).2,?_⟩
  have ht:(S.card:ℝ) ≤ T.card + ((remove P b).card:ℝ):= by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=S) (t:=remove P b))
  have hl:200*n^2/(b:ℝ)^2≤(n:ℝ)^2/(2*b):= by
    field_simp; linarith [q.big]
  have hx:(n:ℝ)^2/b=2*((n:ℝ)^2/(2*b)):= by field_simp
  linarith [q.remove_le hp hf]
end Quota
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
set_option maxHeartbeats 1600000 in
theorem Quota.lots (q:Quota n b F) (hf:Few P n b) (hs:S ⊆ P.offDiag)
    (hS:(n:ℝ)^2/(2*b) ≤ S.card) :
    100*b^5*n^3≤((comparisons S lengthOf).card:ℝ):= by
  have hn:= q.npos
  have hb:= q.pos
  have hc:(S.card:ℝ)^2 ≤ distinctDistances P*((comparisons S lengthOf).card:ℝ):= by
    exact_mod_cast comparisons_cs (f:=lengthOf) (B:=distanceSet P)
      (fun _ h=> mem_image_of_mem _ (hs h))
  have hh:= (pow_le_pow_left₀ (by positivity) hS 2).trans hc
  apply le_of_mul_le_mul_left _ hn
  calc
    _≤((n:ℝ)^2/(2*b))^2*b^10:= by
      have hq:400≤(b:ℝ)^3:= by
        linarith [le_self_pow₀ q.one (by decide:(3:ℕ)≠0),q.big]
      field_simp; linarith
    _≤(distinctDistances P:ℝ)*((comparisons S lengthOf).card:ℝ)*b^10 :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _=(distinctDistances P:ℝ)*b^10*((comparisons S lengthOf).card:ℝ):= by ring
    _ ≤ _:= mul_le_mul_of_nonneg_right hf (by positivity)
theorem Quota.invalid (q:Quota n b F) (ht:Traffic P n Z F) (hz:F^400 ≤ Z)
    (ha:A ⊆ All P) (hb : ∀ z ∈ A, LineCap P (8*b^2) z.1)
    (hs : ∀ z ∈ A, ¬ Valid P n Z F z) :
    (A.card:ℝ)≤20*b^4*n^3:= by
  obtain ⟨C,hC,hc,hc₁,hc₂⟩:= q.sparse
  obtain ⟨M,hM,hm,hm'⟩:= q.low
  apply (ht.invalid hc (by linarith) hz hm ha hb hs).trans
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl:= Real.log_nonneg q.oneF
  have h₁:8*(b:ℝ)^2+1≤9*(b:ℝ)^2:= by linarith [one_le_pow₀ (n:=2) q.one]
  have h₂:1+log F≤2*b:= by linarith [q.one,q.slow]
  calc
    _≤(b:ℝ)*(9*b^2)*(2*b)+2*b:= by gcongr
    _ ≤ _:= by linarith [le_self_pow₀ q.one (by decide:(4:ℕ)≠0)]
def Pass (P:Finset ℂ) (n:ℕ) (Z F:ℝ) (z:Comparison) :=
  Valid P n Z F z ∧ Valid P n Z F (opposite z)
set_option maxHeartbeats 1600000 in
theorem Quota.both (q:Quota n b F) (ht:Traffic P n Z F) (hz:F^400 ≤ Z)
    (hf:Few P n b) (hs:S ⊆ P ×ˢ P) (hS:(n:ℝ)^2/b ≤ S.card) :
    ∃ A ⊆ comparisons S lengthOf, A ⊆ All P ∧
      (∀ z ∈ A, Pass P n Z F z)∧50*b^5*n^3≤(A.card:ℝ):= by
  obtain ⟨T,hts,hT,hB,hT'⟩:= q.trim ht.card hf hs hS
  let R:= comparisons T lengthOf
  let I:= R.filter fun z=> ¬ Valid P n Z F z
  let J:= R.filter fun z=> ¬ Valid P n Z F (opposite z)
  let A:= R.filter (Pass P n Z F)
  have hr:R ⊆ All P:= comparisons_mono hT _
  have hh (z) (h:z ∈ R):= hB z.1 (mem_comparisons.mp h).1
  have hi:(I.card:ℝ)≤20*b^4*n^3 :=
    q.invalid ht hz ((filter_subset ..).trans hr) (fun _ h=> hh _ (mem_filter.mp h).1)
      (fun _ h=> (mem_filter.mp h).2)
  have hj:(J.card:ℝ)≤20*b^4*n^3:= by
    rw [← card_image_of_injective _ opposite_injective]
    apply q.invalid ht hz
    · intro y hy
      obtain ⟨z,hz,rfl⟩:= mem_image.mp hy
      exact opposite_mem (hr (mem_filter.mp hz).1)
    · intro y hy
      obtain ⟨z,hz,rfl⟩:= mem_image.mp hy
      exact hh z (mem_filter.mp hz).1
    · intro y hy
      obtain ⟨z,hz,rfl⟩:= mem_image.mp hy
      exact (mem_filter.mp hz).2
  have hs' : R ⊆ A ∪ I ∪ J:= by
    intro z h
    simp only [A,I,J,mem_union,mem_filter,h,true_and]
    unfold Pass
    tauto
  have he:(R.card:ℝ)≤(A.card:ℝ)+I.card+J.card:= by
    exact_mod_cast (card_le_card hs').trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le ..) _))
  refine ⟨A,(filter_subset ..).trans (comparisons_mono hts _),(filter_subset ..).trans hr,
    fun _ h=> (mem_filter.mp h).2,?_⟩
  have h₀:(b:ℝ)^4*n^3≤(b:ℝ)^5*n^3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q.one (by decide)) (by positivity)
  have h₁:100*b^5*n^3≤(R.card:ℝ):= q.lots hf hT hT'
  linarith only [hi,hj,he,h₀,h₁,mul_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) b) 5)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 3)]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
def foot (t:Bool) (l:Link):= if t then l.1 else l.2
def home (i t:Bool) (g:Motion) (x:ℂ):= if t then x else send i g x
theorem foot_mark (i t:Bool) (g:Motion) (v:ℝ) (x:ℂ) :
    foot t (mark i v g x) = label v (home i t g x):= by cases t <;> rfl
theorem home_dist (i t:Bool) (hg : ‖g.u‖ = 1) (x y:ℂ) :
    ‖home i t g x - home i t g y‖ = ‖x-y‖:= by
  cases t
  · simpa [dist_eq_norm,home] using send_dist i hg x y
  rfl
theorem foot_mem (t:Bool) {l:Link} (hl:l ∈ links i P v g) :
    foot t l ∈ labels P v:= by
  cases t
  · exact (mem_product.mp (link_mem hl)).2
  exact (mem_product.mp (link_mem hl)).1
set_option maxHeartbeats 1600000 in
theorem footprint (hv:0 < v) (hg : ‖g.u‖ = 1) (i t:Bool) (P:Finset ℂ)
    (a:Label) :
    (((links i P v g).filter fun l=> foot t l = a).card:ℝ)≤49:= by
  let T:= (dom i P g).filter fun x=> label v (home i t g x) = a
  let S:= (links i P v g).filter fun l=> foot t l = a
  have hin:Set.InjOn (foot (!t)) S:= by
    intro p hp q hq he
    have hh:= (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    cases t
    · exact Prod.ext he hh
    exact Prod.ext hh he
  have hsu:S.image (foot (!t)) ⊆ T.image (fun x=> label v (home i (!t) g x)):= by
    intro a ha
    obtain ⟨l,hl,rfl⟩:= mem_image.mp ha
    obtain ⟨hl,hf⟩:= mem_filter.mp hl
    obtain ⟨x,hx,rfl⟩:= mem_image.mp hl
    rw [foot_mark] at hf ⊢
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hf⟩)
  rw [← card_image_iff.mpr hin]
  apply (Nat.cast_le.mpr (card_le_card hsu)).trans
  apply (cells_few (T:=T) (m:=2) (home i (!t) g) hv ?_).trans (by norm_num)
  intro x hx y hy
  have hh:= label_diam hv ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  rw [home_dist i t hg] at hh
  rw [home_dist i (!t) hg]
  exact_mod_cast hh
theorem foot_weight (hv:0 < v) (hg : ‖g.u‖ = 1) (i t:Bool) (P:Finset ℂ)
    (w:Label → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ l ∈ links i P v g, w (foot t l)≤49 * ∑ a ∈ labels P v, w a:= by
  rw [← sum_fiberwise_of_maps_to (s:=links i P v g) (g:=foot t)
    (fun _ h=> foot_mem t h),mul_sum]
  refine sum_le_sum fun a ha=> ?_
  apply le_trans (b:=∑ _∈(links i P v g).filter fun l=> foot t l = a, w a)
  · exact le_of_eq (sum_congr rfl fun l hl=> congrArg w (mem_filter.mp hl).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (footprint hv hg i t P a) (hw _)
theorem Traffic.label_count (ht:Traffic P n Z F) :
    ((labels P (Z^100)⁻¹).card:ℝ) ≤ Z^177:= by
  have hn:= ht.npos
  have hz:= ht.pos
  have hh:= sum_le_sum ht.heavy
  rw [people_sum,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (show 0 < n/Z^177 by positivity)
  exact hh.trans ((Nat.cast_le.mpr ht.card).trans_eq (by field_simp))
theorem Traffic.link_count (ht:Traffic P n Z F) (hg : ‖g.u‖ = 1) (i:Bool) :
    ((links i P (Z^100)⁻¹ g).card:ℝ)≤49*Z^177:= by
  have hh:= foot_weight ht.tiny hg i true P (fun _=> 1) (fun _=> zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht.label_count (by norm_num))
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
def ratioOK (F a b:ℝ):= a ≤ F*b ∧ b ≤ F*a
theorem ratioOK.common {a b c:ℝ} (hf:0 ≤ F) (ha:ratioOK F a c)
    (hb:ratioOK F b c):ratioOK (F^2) a b:= by
  rw [sq]
  exact ⟨ha.1.trans ((mul_le_mul_of_nonneg_left hb.2 hf).trans_eq (mul_assoc ..).symm),
    hb.1.trans ((mul_le_mul_of_nonneg_left ha.2 hf).trans_eq (mul_assoc ..).symm)⟩
theorem root_discount {a b:ℝ} (hf:0 < F) (ha:0 ≤ a) (hb:0 ≤ b)
    (hh : ¬ratioOK (F^24) a b) : √(a*b)≤(a+b)/F^12:= by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul,show (12:ℕ)*2=24 by decide]
  unfold ratioOK at hh
  by_cases he:a ≤ F^24*b
  · have hh' : F^24*a < b:= lt_of_not_ge (fun h=> hh ⟨he,h⟩)
    nlinarith [mul_nonneg ha hb,mul_le_mul_of_nonneg_left hh'.le hb]
  have hn:F^24*b < a:= lt_of_not_ge he
  nlinarith [mul_nonneg ha hb,mul_le_mul_of_nonneg_left hn.le ha]
set_option maxHeartbeats 1600000 in
theorem Traffic.discount (ht:Traffic P n Z F) (hg : ‖g.u‖ = 1)
    {T:Finset Link} (he:T ⊆ links i P (Z^100)⁻¹ g)
    (hw : ∀ l ∈ T, ¬ratioOK (F^24) (people P (Z^100)⁻¹ l.1) (people P (Z^100)⁻¹ l.2)) :
    gross P (Z^100)⁻¹ T ≤ n/F^7:= by
  let v:= (Z^100)⁻¹
  have hf:= ht.Fpos
  have hh (t:Bool) : ∑ l ∈ T, people P v (foot t l)≤49*n:= by
    have ha:= foot_weight ht.tiny hg i t P (people P v) (people_nn P v)
    rw [people_sum] at ha
    exact (sum_le_sum_of_subset_of_nonneg he (fun _ _ _=> people_nn ..)).trans
      (ha.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.card) (by norm_num)))
  apply (sum_le_sum fun l hl=> root_discount hf (people_nn ..) (people_nn ..) (hw l hl)).trans
  rw [← sum_div,sum_add_distrib]
  apply (div_le_div_of_nonneg_right (add_le_add (hh true) (hh false)) (by positivity :
    0 ≤ F^12)).trans
  have hn:= ht.npos
  field_simp
  have hw' : 100 ≤ F^5:= ht.wide.trans (le_self_pow₀ (by linarith [ht.wide]) (by decide))
  linarith
set_option maxHeartbeats 1600000 in
theorem Traffic.thin (ht:Traffic P n Z F) (hg : ‖g.u‖ = 1)
    (hb:Big i P n Z F g)
    {T:Finset Link} (he:T ⊆ links i P (Z^100)⁻¹ g)
    (hw:gross P (Z^100)⁻¹ T ≤ n/F^7) :
    ∑ l ∈ T, attend i P (Z^100)⁻¹ g l≤2*mass i P g/F^3:= by
  have hn:= ht.npos
  have hz:= ht.pos
  have hf:= ht.Fpos
  have hk:Z^234 ≤ mass i P g:= by
    apply le_trans _ hb.1.le
    rw [le_div_iff₀ (by positivity),← pow_add]
    exact ht.size
  have hk':= mass_nn i P g
  have ha:2*(T.card:ℝ) ≤ mass i P g/F^3:= by
    rw [le_div_iff₀ (by positivity)]
    have hr:= (Nat.cast_le.mpr (card_le_card he)).trans (ht.link_count hg i)
    have h₁:98 ≤ Z^54:= by linarith [ht.high (j:=54) (by decide)]
    calc
      _≤2*(49*Z^177)*Z^3:= by have:= ht.large; gcongr
      _ = Z^180*98:= by ring
      _ ≤ Z^180*Z^54:= mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _:= by rw [← pow_add]; exact hk
  have hx : √(tax i P (Z^100)⁻¹ g*gross P (Z^100)⁻¹ T) ≤ mass i P g/F^3:= by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul hb.2 hw (gross_nn ..) (by positivity)).trans_eq (by field_simp)
  apply (attend_bound he).trans
  exact (add_le_add ha hx).trans_eq (by ring)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
theorem spin_sum (i:Bool) (ha:A ⊆ All P) :
    ∑ g ∈ A.image (move i), mass i P g ^2≤2*((All P).card:ℝ):= by
  let H:= (All P).image (move i)
  have hG:A.image (move i) ⊆ H:= image_mono _ ha
  apply (sum_le_sum_of_subset_of_nonneg hG (fun _ _ _=> sq_nonneg _)).trans
  rw [card_eq_sum_card_fiberwise (s:=All P) (t:=H) (f:=move i)
    (fun _ h=> mem_image_of_mem _ h),Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro g hg
  obtain ⟨z,hz,rfl⟩:= mem_image.mp hg
  exact fiber_sq P i (unit_move i hz) (freq_two i hz)
theorem marked_spin {d:ℝ} (ha:A ⊆ All P) (i:Bool) (hd:0 ≤ d)
    (h : ∀ g ∈ A.image (move i),
      ((fiber i A g).card:ℝ) ≤ d*mass i P g ^2) :
    (A.card:ℝ) ≤ d*(2*((All P).card:ℝ)):= by
  apply le_trans _ (mul_le_mul_of_nonneg_left (spin_sum i ha) hd)
  rw [card_eq_sum_card_fiberwise (s:=A) (t:=A.image (move i)) (f:=move i)
    (fun _ h=> mem_image_of_mem _ h),Nat.cast_sum,mul_sum]
  exact sum_le_sum h
set_option maxHeartbeats 1600000 in
theorem marked_foot {d:ℝ} (ha:A ⊆ All P) (i t:Bool) (hd:0 ≤ d)
    (h : ∀ g ∈ A.image (move i),
      (((fiber i A g).image (Spin.End t)).card:ℝ) ≤ d*mass i P g) :
    (A.card:ℝ) ≤ d*(2*((All P).card:ℝ)):= by
  apply marked_spin ha i hd
  intro g hg
  let S:= fiber i A g
  let B:= S.image (Spin.End t)
  have hB:S.image Prod.fst ⊆
      (if t then dom i P g ×ˢ B else B ×ˢ dom i P g):= by
    intro p hp
    obtain ⟨z,hz,rfl⟩:= mem_image.mp hp
    have hh:= mem_product.mp (fiber_first ha i g (mem_image_of_mem _ hz))
    cases t
    · exact mem_product.mpr ⟨mem_image_of_mem (Spin.End false) hz,hh.2⟩
    exact mem_product.mpr ⟨hh.1,mem_image_of_mem (Spin.End true) hz⟩
  have hc:S.card ≤ B.card * (dom i P g).card:= by
    rw [← card_image_iff.mpr (source_inj ha i g)]
    apply le_trans (card_le_card hB)
    split <;> simp [card_product,mul_comm]
  rw [sq,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h g hg) (mass_nn ..))
  unfold mass Spin.freq
  exact_mod_cast hc
def skew (P:Finset ℂ) (v F:ℝ) (l:Link) :=
  ¬ ratioOK (F^24) (people P v l.1) (people P v l.2)
theorem skew_dom (ht:Traffic P n Z F) (hg : ‖g.u‖ = 1)
    (hb:Big i P n Z F g) :
    (((dom i P g).filter (fun x=> skew P (Z^100)⁻¹ F (mark i (Z^100)⁻¹ g x))).card:ℝ) ≤
      2*mass i P g/F^3:= by
  let v:= (Z^100)⁻¹
  let T:= (links i P v g).filter (skew P v F)
  have he:T ⊆ links i P v g:= filter_subset ..
  let D:= (dom i P g).filter fun x=> skew P v F (mark i v g x)
  have hf : ∀ x ∈ D, mark i v g x ∈ T:= fun x hx =>
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  apply le_trans _ (ht.thin hg hb he (ht.discount hg he (fun _ hl=> (mem_filter.mp hl).2)))
  rw [card_eq_sum_card_fiberwise hf,Nat.cast_sum]
  exact sum_le_sum fun _ _ =>
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (show D ⊆ dom i P g from filter_subset ..)))
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
theorem both_ways {α:Type*} {D:Finset α} (p:Bool → α → Prop)
    (h : ∀ x ∈ D, ∃ t, p t x)
    (ht : ∀ t B, B ⊆ D → (∀ x ∈ B, p t x) → (B.card:ℝ) ≤ M) :
    (D.card:ℝ)≤2*M:= by
  rw [two_mul,← card_filter_add_card_filter_not (s:=D) (p true),Nat.cast_add]
  apply add_le_add (ht true _ (filter_subset ..) (fun _ hx=> (mem_filter.mp hx).2))
  apply ht false _ (filter_subset ..)
  intro x hx
  obtain ⟨hx,hn⟩:= mem_filter.mp hx
  obtain ⟨t,ht⟩:= h _ hx
  cases t
  · exact ht
  exact (hn ht).elim
def order (t:Bool) (z:Comparison):= if t then opposite z else z
theorem order_inj (t:Bool):Function.Injective (order t):= by
  cases t
  · exact fun _ _ e=> e
  exact opposite_injective
theorem order_mem (t:Bool) (ha:z ∈ All P):order t z ∈ All P:= by
  cases t
  · exact ha
  exact opposite_mem ha
theorem Pass.order_ok (h:Pass P n Z F z) (t:Bool) :
    Valid P n Z F (order t z):= by
  cases t
  · exact h.1
  exact h.2
theorem end_inside (i t:Bool) (ha:z ∈ All P) :
    Spin.End t z ∈ dom i P (move i z):= by
  cases t
  · exact fst_mem i ha
  exact snd_mem i ha
theorem end_order (i t:Bool) (ha:z ∈ All P) :
    send i (move i (order t z)) (Spin.End t (order t z)) = z.2.1:= by
  cases t
  · exact send_fst i z
  exact send_snd i (opposite_mem ha)
def bias (P:Finset ℂ) (v F:ℝ) (t:Bool) (z:Comparison) :=
  skew P v F (label v (Spin.End t z),label v z.2.1)
set_option maxHeartbeats 1600000 in
theorem skew_cost (ht:Traffic P n Z F)
    (ha:A ⊆ All P) (hs : ∀ z ∈ A, Pass P n Z F z)
    (t:Bool) (hw : ∀ z ∈ A, bias P (Z^100)⁻¹ F t z) :
    (A.card:ℝ)≤2*(2/F^3*(2*((All P).card:ℝ))):= by
  apply both_ways (fun i z=> Big i P n Z F (move i (order t z)))
    (fun z hz=> (hs z hz).order_ok t)
  intro i B hB hb
  have h' : B.image (order t) ⊆ All P:= by
    intro z hz
    obtain ⟨y,hy,rfl⟩:= mem_image.mp hz
    exact order_mem _ (ha (hB hy))
  have hf:= ht.Fpos
  rw [← card_image_of_injective _ (order_inj t)]
  apply marked_foot h' i t (by positivity)
  intro g hg
  obtain ⟨y,hy,rfl⟩:= mem_image.mp hg
  obtain ⟨z,hz,rfl⟩:= mem_image.mp hy
  rw [div_mul_eq_mul_div]
  apply le_trans _ (skew_dom ht (unit_move _ (h' (mem_image_of_mem _ hz))) (hb z hz))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨r,hr,rfl⟩:= mem_image.mp hx
  obtain ⟨hr,he⟩:= mem_fiber.mp hr
  obtain ⟨w,hW,rfl⟩:= mem_image.mp hr
  rw [← he]
  refine mem_filter.mpr ⟨end_inside _ _ (order_mem _ (ha (hB hW))),?_⟩
  rw [mark,end_order i t (ha (hB hW))]
  have h₀:= hw _ (hB hW)
  cases t <;> exact h₀
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
theorem Quota.energy (q:Quota n b F) (hn:P.card ≤ n) :
    ((All P).card:ℝ)≤16*b*n^3*L n:= by
  obtain ⟨C,hC,hc,hc',_⟩:= q.sparse
  have hp:0 ≤ C:= by linarith
  apply (hc.energy_le hp P).trans
  have hl:= large_log hn
  have:= log_scale_nonneg P.card
  gcongr
def similar (P:Finset ℂ) (v F:ℝ) (x y:ℂ) :=
  ratioOK (F^48) (people P v (label v x)) (people P v (label v y))
def misses (P:Finset ℂ) (v F:ℝ) :=
  (P ×ˢ P).filter fun p=> ¬similar P v F p.1 p.2
set_option maxHeartbeats 1600000 in
theorem Traffic.uneven (ht:Traffic P n Z F) (hf:Few P n b)
    (q:Quota n b F) (hz:F^400 ≤ Z) :
    ((misses P (Z^100)⁻¹ F).card:ℝ) < (n:ℝ)^2/b:= by
  by_contra! he
  obtain ⟨A,ha,ha',hs,hm⟩:= q.both ht hz hf (filter_subset ..) he
  have hd (z) (h:z ∈ A) : ∃ t, bias P (Z^100)⁻¹ F t z:= by
    by_contra! h'
    have h₀:= (mem_filter.mp (mem_comparisons.mp (ha h)).1).2
    apply h₀
    rw [similar,show F^48=(F^24)^2 by ring]
    exact ratioOK.common (by positivity) (of_not_not (h' false)) (of_not_not (h' true))
  have hc:= both_ways _ hd (fun t B hB hu =>
    skew_cost ht (hB.trans ha') (fun _ h=> hs _ (hB h)) t hu)
  have hb:= q.pos
  have hn:= q.npos
  have hF:= q.posF
  have hL:= ht.logs
  have h₁:(b:ℝ)*L n ≤ F^3:= by
    apply le_trans (b:= F^2)
    · rw [sq]; exact mul_le_mul q.ratio hL (log_scale_nonneg _) hF.le
    exact pow_le_pow_right₀ q.oneF (by decide)
  have h₂:(A.card:ℝ)≤256*n^3:= by
    apply hc.trans
    calc
      _≤2*(2*(2/F^3*(2*(16*b*n^3*L n)))):= by have:= q.energy ht.card; gcongr
      _ ≤ _:= by field_simp; linarith
  have h₃:1000≤(b:ℝ)^5:= q.big.trans (le_self_pow₀ q.one (by decide))
  linarith [mul_le_mul_of_nonneg_right h₃ (pow_nonneg hn.le 3),pow_pos hn 3]
theorem near_weight {α:Type*} (D:Finset α) (p:α → α → Prop) (w:ℝ)
    (hD:D.Nonempty) (h:(((D ×ˢ D).filter fun x=> ¬p x.1 x.2).card:ℝ) ≤ D.card*w) :
    ∃ x ∈ D, ((D.filter fun y=> ¬p x y).card:ℝ) ≤ w:= by
  by_contra! he
  have hh:= sum_lt_sum_of_nonempty hD he
  rw [sum_const,nsmul_eq_mul] at hh
  simp only [card_filter,Nat.cast_sum,sum_product] at h hh
  exact h.not_gt hh
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
-- PairedCells
structure Whole (v:ℝ) (E P:Finset ℂ):Prop where
  sub:E ⊆ P
  closed : ∀ x ∈ E, ∀ y ∈ P, label v x = label v y → y ∈ E
theorem Whole.pieces (he:Whole v E P) (hl:l ∈ labels E v) :
    piece E v l = piece P v l:= by
  obtain ⟨x,hx,rfl⟩:= mem_image.mp hl
  refine Subset.antisymm (filter_subset_filter _ he.sub) fun y hy=> ?_
  obtain ⟨hy,he'⟩:= mem_filter.mp hy
  exact mem_filter.mpr ⟨he.closed _ hx _ hy he'.symm,he'⟩
theorem Whole.exact (he:Whole v E P) (hl:l ∈ labels E v) :
    people E v l = people P v l:= by rw [people,people,he.pieces hl]
theorem Whole.choose (P:Finset ℂ) (v:ℝ) (p:Label → Prop) :
    Whole v (P.filter fun x=> p (label v x)) P :=
  ⟨filter_subset ..,fun _ hx _ hy h=> mem_filter.mpr ⟨hy,h ▸ (mem_filter.mp hx).2⟩⟩
theorem Traffic.whole (ht:Traffic P n Z F) (he:Whole (Z^100)⁻¹ E P) :
    Traffic E n Z F where
  toScaleOK:= ht.toScaleOK
  unit:= fun _ h=> ht.unit _ (he.sub h)
  card:= (card_le_card he.sub).trans ht.card
  spread:= ht.spread.mono he.sub
  heavy a ha:= by
    rw [he.exact ha]
    exact ht.heavy _ (image_mono _ he.sub ha)
structure Cluster (P:Finset ℂ) (n:ℕ) (Z F m:ℝ):Prop extends Traffic P n Z F where
  min:1 ≤ m
  max:m ≤ Z^177
  bounds : ∀ a ∈ labels P (Z^100)⁻¹,
    n/(m*F^48) ≤ people P (Z^100)⁻¹ a ∧ people P (Z^100)⁻¹ a ≤ n*F^48/m
theorem Cluster.subset (ht:Cluster P n Z F m) (he:Whole (Z^100)⁻¹ E P) :
    Cluster E n Z F m where
  toTraffic:= ht.whole he
  min:= ht.min
  max:= ht.max
  bounds a ha:= by
    rw [he.exact ha]
    exact ht.bounds _ (image_mono _ he.sub ha)
theorem Cluster.label_cap (ht:Cluster P n Z F m) :
    ((labels P (Z^100)⁻¹).card:ℝ) ≤ m*F^48:= by
  have hh:= sum_le_sum (fun a ha=> (ht.bounds a ha).1)
  rw [sum_const,nsmul_eq_mul,people_sum] at hh
  have hm:= one_pos.trans_le ht.min
  have hn:= ht.npos
  have hf:= ht.Fpos
  apply le_of_mul_le_mul_right _ (show 0 < n/(m*F^48) by positivity)
  exact hh.trans ((Nat.cast_le.mpr ht.card).trans_eq (by field_simp))
def Dense (P:Finset ℂ) (n b:ℕ) (d:ℝ) :=
  d*(n:ℝ)^2 ≤ b*(P.card:ℝ)^2
set_option maxHeartbeats 1600000 in
theorem Traffic.get_cluster (ht:Traffic P n Z F) (hf:Few P n b)
    (q:Quota n b F) (hz:F^400 ≤ Z) (hs:Dense P n b 256) :
    ∃ (m:ℝ) (E:Finset ℂ), E ⊆ P ∧ Cluster E n Z F m ∧ Dense E n b 64:= by
  let v:= (Z^100)⁻¹
  have hn:= q.npos
  have hb:= q.pos
  have hF:= q.posF
  have hZ:= ht.pos
  have h₀:= ht.uneven hf q hz
  have hP:P.Nonempty:= by
    by_contra! h
    rw [Dense,h,card_empty,Nat.cast_zero] at hs
    nlinarith
  unfold Dense at hs
  have hh:((misses P v F).card:ℝ) ≤ P.card*((P.card:ℝ)/2):= by
    apply h₀.le.trans
    rw [div_le_iff₀ hb]
    linarith [sq_nonneg (n:ℝ)]
  obtain ⟨x,hx,hd⟩:= near_weight P (similar P v F) (P.card/2) hP hh
  let a:= label v x
  let k:= people P v a
  let p (c:Label):= ratioOK (F^48) k (people P v c)
  let B:= P.filter fun x=> p (label v x)
  have hw:Whole v B P:= Whole.choose P v p
  have ha:a ∈ labels P v:= mem_image_of_mem _ hx
  have hk:0 < k:= people_pos ha
  refine ⟨n/k,B,hw.sub,⟨ht.whole hw,?_,?_,?_⟩,?_⟩
  · exact (one_le_div hk).mpr (Nat.cast_le.mpr ((card_filter_le ..).trans ht.card))
  · rw [div_le_iff₀ hk,mul_comm]
    exact (div_le_iff₀ (show 0 < Z^177 by positivity)).mp (ht.heavy a ha)
  · intro c hc
    rw [hw.exact hc]
    obtain ⟨y,hy,rfl⟩:= mem_image.mp hc
    have h' : ratioOK (F^48) k (people P v (label v y)):= (mem_filter.mp hy).2
    constructor
    · apply le_trans (b:= k/F^48) (le_of_eq (by field_simp))
      rw [div_le_iff₀ (by positivity),mul_comm]; exact h'.1
    exact h'.2.trans_eq (by field_simp)
  · have h₁:(P.card:ℝ)≤2*B.card:= by
      have he:= card_filter_add_card_filter_not (s:=P) (fun y=> similar P v F x y)
      have he' : (B.card:ℝ) + ((P.filter fun y=> ¬similar P v F x y).card:ℝ) = P.card :=
        by exact_mod_cast he
      linarith
    unfold Dense
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) hb.le]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
def hot (i:Bool) (P:Finset ℂ) (v F m:ℝ) (g:Motion) :=
  (links i P v g).filter (fun l=> mass i P g*F^60/m < attend i P v g l)
def ordinary (i:Bool) (P:Finset ℂ) (v F m:ℝ) (g:Motion) :=
  (dom i P g).filter fun x=> mark i v g x ∉ hot i P v F m g
theorem Cluster.gross_upper (ht:Cluster P n Z F m) {T:Finset Link}
    (he:T ⊆ links i P (Z^100)⁻¹ g) :
    gross P (Z^100)⁻¹ T ≤ T.card*(n*F^48/m):= by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h:= mem_product.mp (link_mem (he hp))
  have hf:= ht.Fpos
  have hm:= one_pos.trans_le ht.min
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  exact ⟨by positivity,mul_le_mul (ht.bounds _ h.1).2 (ht.bounds _ h.2).2
    (people_nn ..) (by positivity)⟩
set_option maxHeartbeats 1600000 in
theorem Cluster.hot_cost (ht:Cluster P n Z F m) (hg : ‖g.u‖ = 1) (hb:Big i P n Z F g) :
    (((dom i P g) \ ordinary i P (Z^100)⁻¹ F m g).card:ℝ)≤2*mass i P g/F^3:= by
  let v:= (Z^100)⁻¹
  let T:= hot i P v F m g
  have he:T ⊆ links i P v g:= filter_subset ..
  have hm:= one_pos.trans_le ht.min
  have hf:= ht.Fpos
  have hz:= ht.pos
  have hn:= ht.npos
  have hk:0 < mass i P g:= lt_trans (by positivity) hb.1
  have hc:(T.card:ℝ) ≤ m/F^60:= by
    have hh:= sum_le_sum (s:=T) (fun p hp=> (mem_filter.mp hp).2.le)
    rw [sum_const,nsmul_eq_mul] at hh
    have ha:= hh.trans ((sum_le_sum_of_subset_of_nonneg he (fun _ _ _=> attend_nn ..)).trans_eq
      (attend_sum i P v g))
    apply le_of_mul_le_mul_right _ (show 0 < mass i P g*F^60/m by positivity)
    exact ha.trans_eq (by field_simp)
  have hh:gross P v T ≤ n/F^7:= by
    apply (ht.gross_upper he).trans
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    have h₁:1 ≤ F^5:= one_le_pow₀ (by linarith [ht.wide])
    field_simp
    exact h₁
  apply le_trans _ (ht.thin hg hb he hh)
  let D:= (dom i P g) \ ordinary i P v F m g
  have hd : ∀ x ∈ D, mark i v g x ∈ T:= fun x hx=> by
    obtain ⟨hx,h'⟩:= mem_sdiff.mp hx
    exact of_not_not (fun h=> h' (mem_filter.mpr ⟨hx,h⟩))
  rw [card_eq_sum_card_fiberwise hd,Nat.cast_sum]
  exact sum_le_sum fun _ _=> Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ (show D ⊆ dom i P g from sdiff_subset)))
theorem Cluster.ordinary_size (ht:Cluster P n Z F m) (hg : ‖g.u‖ = 1)
    (hb:Big i P n Z F g) :
    mass i P g/2≤((ordinary i P (Z^100)⁻¹ F m g).card:ℝ):= by
  let U:= ordinary i P (Z^100)⁻¹ F m g
  have he:((dom i P g).card:ℝ)≤(((dom i P g)\U).card:ℝ)+U.card :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s:=dom i P g) (t:=U))
  have hf:= ht.Fpos
  have hs:2*mass i P g/F^3 ≤ mass i P g/2:= by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hp:4 ≤ F^3:= (by linarith [ht.wide]:4 ≤ F).trans
      (le_self_pow₀ (by linarith [ht.wide]) (by decide))
    linarith [mul_le_mul_of_nonneg_left hp (mass_nn i P g)]
  change mass i P g ≤ _ at he
  change _≤(U.card:ℝ)
  have hh:(((dom i P g)\U).card:ℝ) ≤ mass i P g/2:= (ht.hot_cost hg hb).trans hs
  linarith
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
set_option maxHeartbeats 1600000 in
theorem Cluster.ordinary_bound (ht:Cluster P n Z F m) (hg : ‖g.u‖ = 1)
    (i:Bool) (a:Label) :
    (((ordinary i P (Z^100)⁻¹ F m g).filter fun x=> label (Z^100)⁻¹ x = a).card:ℝ)
      ≤ mass i P g*F^61/m:= by
  let v:= (Z^100)⁻¹
  let D:= (ordinary i P v F m g).filter fun x=> label v x = a
  let T:= D.image (mark i v g)
  have hs:D ⊆ dom i P g:= (filter_subset ..).trans (filter_subset ..)
  have he:T ⊆ links i P v g:= image_mono _ hs
  have hf:= ht.Fpos
  have hm:= one_pos.trans_le ht.min
  have hn:= mass_nn i P g
  have hc:(T.card:ℝ)≤49:= by
    apply le_trans _ (footprint ht.tiny hg i true P a)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    refine mem_filter.mpr ⟨he hp,?_⟩
    obtain ⟨x,hx,rfl⟩:= mem_image.mp hp
    exact (mem_filter.mp hx).2
  have hh : ∀ x ∈ D, mark i v g x ∈ T:= fun x hx=> mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise hh,Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (mass i P g*F^60/m) ?_).trans ?_
  · intro p hp
    apply (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans
    have h₀:= he hp
    obtain ⟨x,hx,rfl⟩:= mem_image.mp hp
    exact le_of_not_gt fun h =>
      (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mpr ⟨h₀,h⟩)
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hc.trans (by linarith [ht.wide]:(49:ℝ) ≤ F))
    (by positivity)).trans_eq (by ring)
set_option maxHeartbeats 1600000 in
theorem Cluster.sites (ht:Cluster P n Z F m) (hg : ‖g.u‖ = 1) (hb:Big i P n Z F g) :
    m/F^62≤((labels (dom i P g) (Z^100)⁻¹).card:ℝ):= by
  let v:= (Z^100)⁻¹
  let U:= ordinary i P v F m g
  let k:= mass i P g
  have hf:= ht.Fpos
  have hn:= ht.npos
  have hz:= ht.pos
  have hk:0 < k:= lt_trans (by positivity) hb.1
  have hm:= one_pos.trans_le ht.min
  have he:(U.card:ℝ)≤(labels (dom i P g) v).card*(k*F^61/m):= by
    rw [← people_sum U v]
    refine (sum_le_card_nsmul _ _ (k*F^61/m) (fun a _=> ht.ordinary_bound hg i a)).trans ?_
    rw [nsmul_eq_mul]
    have hs:labels U v ⊆ labels (dom i P g) v:= image_mono _ (filter_subset ..)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < k*F^61/m by positivity)
  apply le_trans _ ((ht.ordinary_size hg hb).trans he)
  change _ ≤ k/2
  field_simp
  linarith [ht.wide]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
theorem some_way {α:Type*} {D:Finset α} (p:Bool → α → Prop)
    (h : ∀ x ∈ D, ∃ t, p t x) :
    ∃ (t:Bool) (B:Finset α), B ⊆ D∧(∀ x ∈ B, p t x)∧(D.card:ℝ)≤2*B.card:= by
  let S (t:Bool):= D.filter (p t)
  have hs:D ⊆ S true ∪ S false:= by
    intro x hx
    obtain ⟨t,h⟩:= h x hx
    cases t
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  have ht:= (card_le_card hs).trans (card_union_le ..)
  obtain ⟨t,ht⟩ : ∃ t, D.card≤2*(S t).card:= by
    by_cases h:(S true).card≤(S false).card
    · exact ⟨false,by omega⟩
    exact ⟨true,by omega⟩
  exact ⟨t,S t,filter_subset ..,fun _ h=> (mem_filter.mp h).2,by exact_mod_cast ht⟩
set_option maxHeartbeats 1600000 in
theorem select_motion (q:Quota n b F) (ht:Traffic P n Z F) (ha:A ⊆ All P)
    (hv : ∀ z ∈ A, Pass P n Z F z) (hA:50*b^5*n^3≤(A.card:ℝ)) :
    ∃ (i j:Bool) (g:Motion) (D:Finset Comparison), D ⊆ A ∧
      (∀ z ∈ D, move i z = g ∧ Big j P n Z F (move j (opposite z))) ∧
      ‖g.u‖ = 1 ∧ Big i P n Z F g ∧ mass i P g ^2 / F^2 ≤ D.card:= by
  obtain ⟨i,B,hB,h₁,h₁'⟩:= some_way (fun i z=> Big i P n Z F (move i z))
    (fun z hz=> (hv z hz).1)
  obtain ⟨j,T,hT,h₂,h₂'⟩:= some_way (fun j z=> Big j P n Z F (move j (opposite z)))
    (fun z hz=> (hv z (hB hz)).2)
  have hf:= q.posF
  have hh : ∃ g ∈ T.image (move i), mass i P g ^2 / F^2≤(fiber i T g).card:= by
    by_contra! he
    have hc:= marked_spin ((hT.trans hB).trans ha) i (by positivity:0≤1/F^2)
      (fun g hg=> (he g hg).le.trans_eq (by ring))
    have h₀:(T.card:ℝ)≤32*n^3:= by
      apply hc.trans
      apply le_trans (b:=1/F^2*(2*(16*F*n^3*F)))
      · have hh:= q.energy ht.card
        have hl:= ht.logs
        have hr:= q.ratio
        have:= log_scale_nonneg n
        gcongr
        exact hh.trans (by gcongr)
      exact le_of_eq (by field_simp; ring)
    have hl:1000≤(b:ℝ)^5:= q.big.trans (le_self_pow₀ q.one (by decide))
    linarith only [hA,h₁',h₂',h₀,mul_le_mul_of_nonneg_right hl (pow_nonneg q.npos.le 3),
      pow_pos q.npos 3]
  obtain ⟨g,hg,hg'⟩:= hh
  obtain ⟨z,hz,rfl⟩:= mem_image.mp hg
  exact ⟨i,j,_,fiber i T (move i z),fun _ h=> hB (hT (mem_fiber.mp h).1),
    fun _ h=> ⟨(mem_fiber.mp h).2,h₂ _ (mem_fiber.mp h).1⟩,
    unit_move _ (ha (hB (hT hz))),h₁ _ (hT hz),hg'⟩
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
abbrev bothLabels (v:ℝ) (p:Segment):Link:= (label v p.1,label v p.2)
set_option maxHeartbeats 1600000 in
theorem Cluster.pair_count (ht:Cluster P n Z F m) (hg : ‖g.u‖ = 1)
    (hb:Big i P n Z F g) (hs:S ⊆ dom i P g ×ˢ dom i P g)
    (hS:mass i P g ^2 / F^2 ≤ S.card) :
    m^2/F^125≤((S.image (bothLabels (Z^100)⁻¹)).card:ℝ):= by
  let v:= (Z^100)⁻¹
  let D:= dom i P g
  let k:= mass i P g
  let U:= ordinary i P v F m g
  let R:= S ∩ (U ×ˢ U)
  have hz:= ht.pos
  have hf:= ht.Fpos
  have hm:= one_pos.trans_le ht.min
  have hn:= ht.npos
  have hk:0 < k:= lt_trans (by positivity) hb.1
  have hd:S ⊆ R ∪ ((D \ U) ×ˢ D) ∪ (D ×ˢ (D \ U)):= by
    intro p hp
    have hh:p.1 ∈ D ∧ p.2 ∈ D:= mem_product.mp (hs hp)
    simp only [R,mem_union,mem_inter,mem_product,mem_sdiff,hp,hh,true_and]
    tauto
  have hR:k^2/F^3 ≤ R.card:= by
    have hc:(S.card:ℝ)≤(R.card:ℝ)+((D\U).card:ℝ)*k+k*((D\U).card:ℝ):= by
      have he:= (card_le_card hd).trans ((card_union_le ..).trans
        (Nat.add_le_add_right (card_union_le ..) _))
      rw [card_product,card_product] at he
      change _ ≤ _ + _ * (D.card:ℝ) + (D.card:ℝ) * _
      exact_mod_cast he
    have hh:((D\U).card:ℝ)≤2*k/F^3:= ht.hot_cost hg hb
    change k^2/F^2 ≤ _ at hS
    have h₁:5*(k^2/F^3) ≤ k^2/F^2:= by field_simp; linarith [ht.wide]
    have h₂:((D\U).card:ℝ)*k≤2*(k^2/F^3) :=
      (mul_le_mul_of_nonneg_right hh hk.le).trans_eq (by ring)
    linarith
  have hc:(R.card:ℝ)≤(S.image (bothLabels v)).card*(k*F^61/m)^2:= by
    have hi:= image_mono (bothLabels v) (show R ⊆ S from inter_subset_left)
    refine occupancy (Nat.cast_le.mpr (card_le_card hi)) (sq_nonneg _) fun p hp=> ?_
    have hh:R.filter (fun y=> bothLabels v y = bothLabels v p) ⊆
        (U.filter (fun x=> label v x = label v p.1)) ×ˢ
        (U.filter (fun y=> label v y = label v p.2)):= by
      intro y hy
      obtain ⟨hy,he⟩:= mem_filter.mp hy
      obtain ⟨ha,hb⟩:= mem_product.mp (mem_inter.mp hy).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,congrArg Prod.fst he⟩,
        mem_filter.mpr ⟨hb,congrArg Prod.snd he⟩⟩
    apply (Nat.cast_le.mpr (card_le_card hh)).trans
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (ht.ordinary_bound hg i _) (ht.ordinary_bound hg i _) (by positivity)
      (by have:= mass_nn i P g; positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (k*F^61/m)^2 by positivity)
  exact le_trans (le_of_eq (by field_simp)) (hR.trans hc)
structure Sample (P:Finset ℂ) (n:ℕ) (Z F m:ℝ) (i j:Bool) (g:Motion)
    (A:Finset Comparison):Prop where
  good:A ⊆ All P
  fixed : ∀ z ∈ A, move i z = g
  other : ∀ z ∈ A, Big j P n Z F (move j (opposite z))
  unit : ‖g.u‖ = 1
  many:m^2/F^125 ≤ A.card
  inj:Set.InjOn (fun z:Comparison=> bothLabels (Z^100)⁻¹ z.1) A
set_option maxHeartbeats 1600000 in
theorem Cluster.sample (ht:Cluster P n Z F m) (q:Quota n b F) (hz:F^400 ≤ Z)
    (hf:Few P n b) (hs:S ⊆ P ×ˢ P) (hS:(n:ℝ)^2/b ≤ S.card) :
    ∃ i j g A, Sample P n Z F m i j g A ∧ ∀ z ∈ A, z.1 ∈ S:= by
  obtain ⟨T,hT,h₁,h₂,ht'⟩:= q.both ht.toTraffic hz hf hs hS
  obtain ⟨i,j,g,D,hD,hd,hg,hb,hm⟩:= select_motion q ht.toTraffic h₁ h₂ ht'
  have he:fiber i D g = D:= filter_eq_self.mpr (fun z hz=> (hd z hz).1)
  have hs':= fiber_first (hD.trans h₁) i g
  have hi:= source_inj (hD.trans h₁) i g
  rw [he] at hi hs'
  have hh:= ht.pair_count hg hb hs' ((card_image_iff.mpr hi).symm ▸ hm)
  rw [image_image] at hh
  obtain ⟨A,ha,hj,hA⟩:= exists_subset_injOn_image_eq_of_surjOn
    (f:=bothLabels (Z^100)⁻¹ ∘ Prod.fst) (D:Set Comparison)
    (D.image (bothLabels (Z^100)⁻¹ ∘ Prod.fst)) (fun _ h=> by simpa using h)
  rw [← hA,card_image_iff.mpr hj] at hh
  exact ⟨i,j,g,A,⟨fun _ h=> h₁ (hD (ha h)),fun _ h=> (hd _ (ha h)).1,
    fun _ h=> (hd _ (ha h)).2,hg,hh,hj⟩,
    fun _ h=> (mem_comparisons.mp (hT (hD (ha h)))).1⟩
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
-- SwapBudget
def inverse (i:Bool) (g:Motion) (y:ℂ):= twist i (g.u⁻¹ * (y - g.v))
def compose (i:Bool) (g h:Motion):Motion :=
  ⟨twist i (g.u⁻¹ * h.u),twist i (g.u⁻¹ * (h.v-g.v))⟩
theorem undo (i:Bool) (hg : ‖g.u‖ = 1) (y:ℂ):inverse i g (send i g y) = y:= by
  have hu:g.u≠0:= norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)
  simp [inverse,send,act,hu]
theorem undo_dist (i:Bool) (hg : ‖g.u‖ = 1) (x y:ℂ) :
    ‖inverse i g x - inverse i g y‖ = ‖x-y‖:= by
  rw [inverse,inverse,← twist_sub,twist_norm,← mul_sub,sub_sub_sub_cancel_right,
    norm_mul,norm_inv,hg,inv_one,one_mul]
theorem compose_eval (i j:Bool) (g h:Motion) (y:ℂ) :
    send (i ^^ j) (compose i g h) y = inverse i g (send j h y):= by
  cases i <;> cases j <;> simp [compose,inverse,send,act,twist] <;> ring
theorem compose_unit (i:Bool) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1) :
    ‖(compose i g h).u‖ = 1:= by simp [compose,hg,hh]
def alt (j:Bool) (z:Comparison):= move j (opposite z)
def switcher (i j:Bool) (g:Motion) (z:Comparison):= compose i g (alt j z)
theorem send_sub (t:Bool) (h:Motion) (x y:ℂ) :
    send t h x - send t h y = h.u*twist t (x-y):= by
  rw [twist_sub,mul_sub]; simp [send,act]
structure SwapAt (t:Bool) (h:Motion) (p:Segment):Prop where
  unit : ‖h.u‖ = 1
  ne:p.1 ≠ p.2
  left:send t h p.1 = p.2
  right:send t h p.2 = p.1
theorem Sample.swap (H:Sample P n Z F m i j g A) (hz:z ∈ A) :
    SwapAt (i ^^ j) (switcher i j g z) z.1:= by
  have h₁:send i g z.1.1 = z.2.1:= (H.fixed z hz) ▸ send_fst i z
  have h₂:send i g z.1.2 = z.2.2:= (H.fixed z hz) ▸ send_snd i (H.good hz)
  have h₃:send j (alt j z) z.1.1 = z.2.2:= send_fst j (opposite z)
  have h₄:send j (alt j z) z.1.2 = z.2.1:= send_snd j (opposite_mem (H.good hz))
  refine ⟨compose_unit _ H.unit (unit_move _ (opposite_mem (H.good hz))),
    (mem_offDiag.mp (mem_comparisons.mp (H.good hz)).1).2.2,?_,?_⟩
  · rw [switcher,compose_eval,h₃,← h₂,undo i H.unit]
  rw [switcher,compose_eval,h₄,← h₁,undo i H.unit]
namespace SwapAt
variable (H:SwapAt t h p)
include H
theorem reverse:h.u*twist t (vec p) = -vec p:= by
  rw [vec,← send_sub,H.left,H.right,neg_sub]
theorem direct (ht:t = false):h.u = -1:= by
  have hv:vec p≠0:= sub_ne_zero.mpr H.ne.symm
  have hh:= H.reverse
  rw [ht] at hh
  apply mul_right_cancel₀ hv
  exact (show h.u*vec p = -vec p from hh).trans (by ring)
theorem involutive (x:ℂ):send t h (send t h x) = x:= by
  have hu:h.u*twist t h.u=1:= by
    cases t
    · rw [H.direct rfl]; simp [twist]
    exact unit_eq H.unit
  have he (a b:ℂ):twist t (a*b) = twist t a * twist t b:= by
    cases t <;> simp [twist]
  have hf:= send_sub t h (send t h x) (send t h p.1)
  rw [send_sub t h x p.1,he,twist_twice,← mul_assoc,hu,one_mul,H.left,H.right] at hf
  exact sub_left_inj.mp hf
end SwapAt
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
def err (t:Bool) (g:Motion) (x:ℂ):= g.u * twist t x - x
theorem err_linear (t:Bool) (g:Motion) (x:ℂ) :
    err t g x = x.re*err t g 1 + x.im*err t g Complex.I:= by
  have he:x=(x.re:ℂ)+x.im*Complex.I:= (Complex.re_add_im x).symm
  cases t
  · simp [err,twist]
    linear_combination (g.u-1)*he
  simp [err,twist]
  have he':= congrArg (starRingEnd ℂ) he
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I] at he'
  linear_combination g.u*he' - he
theorem err_le (hg : ‖g.u‖ = 1) (x:ℂ) :
    ‖err t g x‖ ≤ 2*‖x‖ :=
  (norm_sub_le ..).trans (by rw [norm_mul,twist_norm,hg]; linarith)
theorem err_large (H:SwapAt t g p) :
    1 ≤ ‖err t g 1‖ ∨ 1 ≤ ‖err t g Complex.I‖:= by
  cases t
  · left
    rw [err,H.direct rfl]
    norm_num [twist,show (-1:ℂ)-1 = -2 by ring]
  have e:err true g 1 + err true g Complex.I / Complex.I = -2:= by
    simp [err,twist]
    field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hh:= norm_add_le (err true g 1) (err true g Complex.I / Complex.I)
  rw [e,norm_div,Complex.norm_I,div_one,norm_neg] at hh
  norm_num at hh
  by_cases hl:1 ≤ ‖err true g 1‖
  · exact Or.inl hl
  exact Or.inr (by linarith)
set_option maxHeartbeats 1600000 in
theorem thin_axis (H:SwapAt t g p) (hu:0 < u) :
    ∃ f:ℂ → ℝ, (∀ x:ℂ, |f x| ≤ ‖x‖) ∧
      ∀ x y, ‖send t g x-x‖ ≤ 2*u → ‖send t g y-y‖ ≤ 2*u →
        |f x-f y| ≤ u → ‖x-y‖ ≤ 7*u:= by
  have h₀ (x y:ℂ) (hx : ‖send t g x-x‖ ≤ 2*u) (hy : ‖send t g y-y‖ ≤ 2*u) :
      ‖(x-y).re*err t g 1 + (x-y).im*err t g Complex.I‖ ≤ 4*u:= by
    rw [← err_linear,err,← send_sub,show send t g x-send t g y-(x-y) =
      (send t g x-x)-(send t g y-y) by ring]
    exact (norm_sub_le ..).trans (by linarith)
  have h₁ : ‖err t g 1‖ ≤ 2:= by simpa using err_le (t:=t) H.unit 1
  have h₂ : ‖err t g Complex.I‖ ≤ 2:= by simpa using err_le (t:=t) H.unit Complex.I
  have help (a b z:ℂ) (ha:1 ≤ ‖a‖) (hb : ‖b‖ ≤ 2) (s r:ℝ)
      (hs : |s| ≤ u) (hz : ‖z‖ ≤ |r|+|s|) (he : ‖r*a + s*b‖ ≤ 4*u) :
      ‖z‖ ≤ 7*u:= by
    have hh:= norm_sub_le (r*a+s*b) (s*b)
    rw [add_sub_cancel_right,norm_mul,norm_mul (s:ℂ),Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs] at hh
    linarith [mul_le_mul hs hb (norm_nonneg _) hu.le,
      le_mul_of_one_le_right (abs_nonneg r) ha]
  rcases err_large H with h|h
  · refine ⟨Complex.im,Complex.abs_im_le_norm,fun x y hx hy hs=> ?_⟩
    exact help _ _ _ h h₂ (x-y).im (x-y).re hs
      (Complex.norm_le_abs_re_add_abs_im _) (h₀ x y hx hy)
  refine ⟨Complex.re,Complex.abs_re_le_norm,fun x y hx hy hs=> ?_⟩
  apply help _ _ _ h h₁ (x-y).re (x-y).im hs
  · rw [add_comm]; exact Complex.norm_le_abs_re_add_abs_im _
  rw [add_comm]; exact h₀ x y hx hy
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
def still (P:Finset ℂ) (t:Bool) (g:Motion) (u:ℝ) :=
  P.filter fun x=> ‖send t g x-x‖ ≤ u
set_option maxHeartbeats 1600000 in
theorem still_count (H:SwapAt t g p) (hu:0 < u) (hu' : u≤1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hd : ∀ x, ((disk P x (7*u)).card:ℝ) ≤ M) (hm:0 ≤ M) :
    ((still P t g (2*u)).card:ℝ)≤7/u*M:= by
  obtain ⟨f,hf,he⟩:= thin_axis H hu
  let T:= still P t g (2*u)
  let idx (x):= ⌊f x/u⌋
  have hh (x) (hx:x ∈ T) : -1/u-1≤(idx x:ℝ)∧(idx x:ℝ)≤1/u:= by
    have ht:= abs_le.mp ((hf x).trans (hp _ (mem_filter.mp hx).1))
    have h₁:= div_le_div_of_nonneg_right ht.1 hu.le
    have h₂:= div_le_div_of_nonneg_right ht.2 hu.le
    unfold idx
    constructor <;> linarith [Int.floor_le (f x/u),Int.lt_floor_add_one (f x/u)]
  have hn:1≤1/u:= (one_le_div hu).mpr hu'
  have ht:((T.image idx).card:ℝ)≤7/u:= by
    apply le_trans (b:=2*(2/u+1)+1)
    · apply index_card (by positivity)
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
      obtain ⟨y,hy,rfl⟩:= mem_image.mp hb
      rw [Int.cast_sub,abs_le]
      have hh' : 2/u=1/u+1/u:= by ring
      have hx':= hh x hx
      have hy':= hh y hy
      rw [neg_div] at hx' hy'
      rw [hh']
      constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
    field_simp; linarith
  apply occupancy ht hm
  intro x hx
  apply le_trans _ (hd x)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,hi⟩:= mem_filter.mp hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1,he y x (mem_filter.mp hy).2 (mem_filter.mp hx).2 ?_⟩
  have h₁:= Int.floor_le (f y/u)
  have h₂:= Int.lt_floor_add_one (f y/u)
  unfold idx at hi
  rw [hi] at h₁ h₂
  rw [abs_le]
  have h₃:= Int.floor_le (f x/u)
  have h₄:= Int.lt_floor_add_one (f x/u)
  constructor <;> linarith [(le_div_iff₀ hu).mp h₁,(div_lt_iff₀ hu).mp h₂,
    (le_div_iff₀ hu).mp h₃,(div_lt_iff₀ hu).mp h₄]
def loose (F:ℝ):= (F^600)⁻¹
theorem Traffic.loose_bounds (ht:Traffic P n Z F) (hz:F^400 ≤ Z) :
    4*(Z^100)⁻¹ ≤ loose F ∧ loose F≤1:= by
  have hf:1 ≤ F:= by linarith [ht.wide]
  have hp:= ht.Fpos
  have h₀:= ht.pos
  refine ⟨?_,inv_le_one_of_one_le₀ (one_le_pow₀ hf)⟩
  unfold loose
  field_simp
  calc
    _ ≤ F*F^600:= by
      have hx:4 ≤ F:= by linarith [ht.wide]
      gcongr
    _≤(F^400)^100:= by rw [← pow_succ',← pow_mul]; exact pow_le_pow_right₀ hf (by decide)
    _ ≤ _:= by gcongr
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
theorem Cluster.lift_labels (ht:Cluster P n Z F m)
    {S:Finset Label} (hs:S ⊆ labels P (Z^100)⁻¹)
    (hd : ∀ x ∈ P, label (Z^100)⁻¹ x ∈ S → x ∈ E) :
    S.card*(n/(m*F^48):ℝ) ≤ E.card:= by
  let v:= (Z^100)⁻¹
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun a ha=> (ht.bounds _ (hs ha)).1).trans
  unfold people piece
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  have hf : ∀ x ∈ P.filter (fun x=> label v x ∈ S), label v x ∈ S :=
    fun _ h=> (mem_filter.mp h).2
  apply le_trans _ (card_le_card (show P.filter (fun x=> label v x ∈ S) ⊆ E from
    fun _ h=> hd _ (mem_filter.mp h).1 (mem_filter.mp h).2))
  rw [card_eq_sum_card_fiberwise hf]
  exact sum_le_sum fun a ha=> card_le_card fun x hx=> mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.symm ▸ ha⟩,(mem_filter.mp hx).2⟩
set_option maxHeartbeats 1600000 in
theorem Cluster.still_small (ht:Cluster P n Z F m) (hz:F^400 ≤ Z) (H:SwapAt t g p) :
    ((labels (still P t g (loose F)) (Z^100)⁻¹).card:ℝ) ≤ m/F^63:= by
  have hv:= ht.tiny
  have hf:= ht.Fpos
  have hn:= ht.npos
  have hm:= one_pos.trans_le ht.min
  have hu:0 < loose F:= by unfold loose; positivity
  obtain ⟨hle,hu'⟩:= ht.loose_bounds hz
  let T:= labels (still P t g (loose F)) (Z^100)⁻¹
  have he:T ⊆ labels P (Z^100)⁻¹:= image_mono _ (filter_subset ..)
  have hd (x) (hx:x ∈ P) (hs:label (Z^100)⁻¹ x ∈ T):x ∈ still P t g (2*loose F):= by
    obtain ⟨y,hy,e⟩:= mem_image.mp hs
    have hh:= label_diam hv e
    have hw:= (mem_filter.mp hy).2
    have ht':= send_dist t H.unit x y
    rw [dist_eq_norm,dist_eq_norm,norm_sub_rev x y] at ht'
    exact mem_filter.mpr ⟨hx,by
      linarith [norm_sub_le_norm_sub_add_norm_sub (send t g x) (send t g y) x,
        norm_sub_le_norm_sub_add_norm_sub (send t g y) y x]⟩
  have hs (x):((disk P x (7*loose F)).card:ℝ) ≤ n*F*(49*(F^1050)⁻¹):= by
    apply (ht.spread _ _ (by linarith:(Z^100)⁻¹≤7*loose F)).trans
    unfold loose at hu ⊢
    rw [mul_rpow (by norm_num) hu.le,inv_rpow (by positivity),← rpow_natCast_mul hf.le,
      show (↑(600:ℕ):ℝ)*1.75 = ↑(1050:ℕ) by norm_num,rpow_natCast]
    have h₁:(7:ℝ)^(1.75:ℝ)≤49 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num:(1.75:ℝ)≤2)).trans
        (by norm_num)
    gcongr
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)/(m*F^48) by positivity)
  apply (ht.lift_labels he hd).trans
  apply (still_count H hu hu' ht.unit hs (by positivity)).trans
  unfold loose
  field_simp
  have h₂:F^2 ≤ F^338:= pow_le_pow_right₀ (by linarith [ht.wide]) (by decide)
  nlinarith [ht.wide]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
def residual (t:Bool) (a x:ℂ):= a * twist t x + x
theorem residual_gap {a b:ℂ} (t:Bool) (x:ℂ) :
    ‖a-b‖*‖x‖ ≤ ‖residual t a x‖+‖residual t b x‖:= by
  rw [← twist_norm t x,← norm_mul,sub_mul]
  simpa only [residual,add_sub_add_right_eq_sub] using
    norm_sub_le (residual t a x) (residual t b x)
theorem residual_lip {a:ℂ} (ha : ‖a‖ = 1) (t:Bool) (x y:ℂ) :
    ‖residual t a x‖ ≤ ‖residual t a y‖ + 2*‖x-y‖:= by
  have he:residual t a x = residual t a y + (a*twist t (x-y)+(x-y)):= by
    rw [residual,residual,twist_sub]; ring
  rw [he]
  apply (norm_add_le ..).trans
  exact add_le_add le_rfl ((norm_add_le ..).trans (by rw [norm_mul,ha,twist_norm]; linarith))
theorem residual_add (t:Bool) (a x y:ℂ) :
    residual t a (x-y) = residual t a x - residual t a y:= by
  rw [residual,residual,residual,twist_sub]; ring
theorem SwapAt.res (H:SwapAt t h p):residual t h.u (vec p)=0:= by
  rw [residual,H.reverse,neg_add_cancel]
theorem SwapAt.res_any (H:SwapAt t h p) (x:ℂ) :
    residual t h.u (send t h x-x)=0:= by
  rw [residual,← send_sub,H.involutive]; ring
theorem common_arc {q:Segment} (H:SwapAt t g p) (H' : SwapAt t h q)
    (hx : ‖send t g x-x‖ ≥ loose F)
    (h₁ : ‖x-y‖ ≤ 2*v) (h₂ : ‖send t g x-send t h y‖ ≤ 2*v) (hf:0 < F) :
    ‖g.u-h.u‖ ≤ 8*F^600*v:= by
  let a:= send t g x-x
  let b:= send t h y-y
  have hd : ‖a-b‖ ≤ 4*v:= by
    rw [show a-b=(send t g x-send t h y)-(x-y) by unfold a b; ring]
    exact (norm_sub_le ..).trans (by linarith)
  have he:= residual_gap (a:=g.u) (b:=h.u) t a
  have hh:= residual_lip H'.unit t a b
  have ha:residual t g.u a=0:= H.res_any x
  have hb:residual t h.u b=0:= H'.res_any y
  rw [ha,norm_zero] at he
  rw [hb,norm_zero] at hh
  have hw : ‖g.u-h.u‖*loose F≤8*v :=
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans (by change ‖g.u-h.u‖*‖a‖ ≤ _; linarith)
  unfold loose at hw
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hw
  exact hw.trans_eq (by ring)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
def stamp (i j:Bool) (g:Motion) (v:ℝ) (z:Comparison):= tag v (switcher i j g z)
def witness (i j:Bool) (g:Motion) (F v:ℝ) (P:Finset ℂ)
    (z:Comparison) (l:Link):Prop :=
  ∃ x ∈ dom j P (alt j z), mark j v (alt j z) x = l ∧
    loose F ≤ ‖send (i ^^ j) (switcher i j g z) x - x‖
set_option maxHeartbeats 1600000 in
theorem Sample.many_witness (H:Sample P n Z F m i j g A) (ht:Cluster P n Z F m)
    (hz:F^400 ≤ Z) (h:z ∈ A) :
    m/F^63≤(((labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹).filter
      (witness i j g F (Z^100)⁻¹ P z)).card:ℝ):= by
  let v:= (Z^100)⁻¹
  let U:= labels (dom j P (alt j z)) v
  let T:= labels (still P (i ^^ j) (switcher i j g z) (loose F)) v
  let B:= (labels P v ×ˢ labels P v).filter (witness i j g F v P z)
  have hu:U ⊆ T ∪ B.image Prod.fst:= by
    intro a ha
    obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
    have hm:= (mem_filter.mp hx).1
    by_cases he : ‖send (i ^^ j) (switcher i j g z) x - x‖ ≤ loose F
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hm,he⟩))
    refine mem_union_right _ (mem_image.mpr ⟨mark j v (alt j z) x,?_,rfl⟩)
    exact mem_filter.mpr ⟨link_mem (mem_image_of_mem _ hx),x,hx,rfl,(not_le.mp he).le⟩
  have hh:(U.card:ℝ)≤(T.card:ℝ)+(B.card:ℝ):= by
    exact_mod_cast (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_left
      card_image_le _))
  have ha:m/F^62 ≤ U.card :=
    ht.sites (unit_move _ (opposite_mem (H.good h))) (H.other z h)
  have he:(T.card:ℝ) ≤ m/F^63:= ht.still_small hz (H.swap h)
  have hm:= one_pos.trans_le ht.min
  have hf:= ht.Fpos
  have hb:2*(m/F^63) ≤ m/F^62:= by field_simp; linarith [ht.wide]
  change _≤(B.card:ℝ)
  linarith
theorem witness_close {l:Link} (hg : ‖g.u‖ = 1) (hv:0 < v)
    (ha:witness i j g F v P z l) (hb:witness i j g F v P z' l) :
    ∃ x ∈ P, ∃ y ∈ P, ‖x-y‖ ≤ 2*v ∧
      ‖send (i ^^ j) (switcher i j g z) x-send (i ^^ j) (switcher i j g z') y‖ ≤ 2*v ∧
      loose F ≤ ‖send (i ^^ j) (switcher i j g z) x - x‖:= by
  obtain ⟨x,hx,he,hd⟩:= ha
  obtain ⟨y,hy,hf,_⟩:= hb
  have h:= he.trans hf.symm
  refine ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,
    label_diam hv (congrArg Prod.fst h),?_,hd⟩
  rw [switcher,switcher,compose_eval,compose_eval,undo_dist i hg]
  exact label_diam hv (congrArg Prod.snd h)
theorem small_v (hx : ‖x‖ ≤ 1) (hh : ‖h.u‖ = 1)
    (h₁ : ‖x-y‖ ≤ 2*v) (h₂ : ‖send t g x-send t h y‖ ≤ 2*v) (hu : ‖g.u-h.u‖ ≤ v) :
    ‖g.v-h.v‖ ≤ 5*v:= by
  have ha : ‖(g.u-h.u)*twist t x‖ ≤ v:= by
    rw [norm_mul,twist_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hu
  have hb : ‖h.u*twist t (x-y)‖ ≤ 2*v:= by
    rw [norm_mul,twist_norm,hh,one_mul]
    exact h₁
  rw [show g.v-h.v=(send t g x-send t h y)-(g.u-h.u)*twist t x-h.u*twist t (x-y) by
      rw [twist_sub]; unfold send act; ring]
  exact (norm_sub_le ..).trans (by linarith [norm_sub_le (send t g x-send t h y) ((g.u-h.u)*twist t x)])
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
theorem pay_count {α β γ:Type*} [DecidableEq γ] (A:Finset α) (I:Finset β)
    (f:α → γ) (p:α → β → Prop) (B C:ℝ)
    (hb : ∀ x ∈ A, B≤((I.filter (p x)).card:ℝ))
    (hc : ∀ y ∈ I, ∀ T ⊆ A, Set.InjOn f T → (∀ x ∈ T, p x y) → (T.card:ℝ) ≤ C) :
    (A.image f).card * B ≤ I.card*C:= by
  obtain ⟨D,hd,hi,he⟩:= exists_subset_injOn_image_eq_of_surjOn (f:=f) (A:Set α) (A.image f)
    (fun _ h=> by simpa using h)
  rw [← he,card_image_iff.mpr hi,← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum fun _ h=> hb _ (hd h)).trans
  rw [swap_counts,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy=> hc y hy _ (fun _ h=> hd (mem_filter.mp h).1)
    (hi.mono (filter_subset ..)) (fun _ h=> (mem_filter.mp h).2)
set_option maxHeartbeats 1600000 in
theorem Sample.witness_count (H:Sample P n Z F m i j g A) (ht:Cluster P n Z F m)
    {l:Link} (hd:D ⊆ A) (hi:Set.InjOn (stamp i j g (Z^100)⁻¹) D)
    (ha : ∀ z ∈ D, witness i j g F (Z^100)⁻¹ P z l) :
    (D.card:ℝ) ≤ F^605:= by
  let v:= (Z^100)⁻¹
  let f:= switcher i j g
  let a (z):= arc v (f z).u
  let b (z):= label v (f z).v
  have hv:= ht.tiny
  have hf:= ht.Fpos
  have hc:((D.image a).card:ℝ)≤16*(8*F^600)+12:= by
    apply arc_size _ hv (by positivity)
    intro z hz w hw
    obtain ⟨x,_,y,_,hx,hy,hs⟩:= witness_close H.unit hv (ha _ hz) (ha _ hw)
    exact common_arc (H.swap (hd hz)) (H.swap (hd hw)) hs hx hy hf
  apply (two_images (T:=D) a b hc (by norm_num:(0:ℝ)≤169) hi ?_).trans
  · have h₀:1 ≤ F^600:= one_le_pow₀ (by linarith [ht.wide])
    have h₁:100^5 ≤ F^5:= pow_le_pow_left₀ (by norm_num) ht.wide _
    rw [show (605:ℕ)=600+5 by decide,pow_add]
    linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ F^600 by positivity)]
  intro T hT he
  apply (cells_few (T:=T) (m:=5) (fun z=> (f z).v) hv ?_).trans (by norm_num)
  intro z hz w hw
  obtain ⟨x,hx,y,hy,h₁,h₂,_⟩:= witness_close H.unit hv (ha _ (hT hz)) (ha _ (hT hw))
  have hu:= (H.swap (hd (hT hz))).unit
  have hu':= (H.swap (hd (hT hw))).unit
  norm_num
  exact small_v (ht.unit _ hx) hu' h₁ h₂ (arc_diam hv hu hu' (he _ hz _ hw))
theorem Sample.stamps (H:Sample P n Z F m i j g A) (ht:Cluster P n Z F m)
    (hz:F^400 ≤ Z) :
    ((A.image (stamp i j g (Z^100)⁻¹)).card:ℝ) ≤ m*F^800:= by
  let L:= labels P (Z^100)⁻¹
  have hf:= ht.Fpos
  have hm:= one_pos.trans_le ht.min
  have hc:= pay_count A (L ×ˢ L) (stamp i j g (Z^100)⁻¹)
    (witness i j g F (Z^100)⁻¹ P) (m/F^63) (F^605)
    (fun _ h=> H.many_witness ht hz h) (fun _ _ _ hd hi ha=> H.witness_count ht hd hi ha)
  rw [card_product,Nat.cast_mul] at hc
  apply le_of_mul_le_mul_right _ (show 0 < m/F^63 by positivity)
  apply hc.trans
  have h₁:(L.card:ℝ) ≤ m*F^48:= ht.label_cap
  calc
    _ ≤ m*F^48*(m*F^48)*F^605:= by gcongr
    _ ≤ _:= by
      field_simp
      exact one_le_pow₀ (by linarith [ht.wide])
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
-- RegularStamps
set_option maxHeartbeats 1600000 in
theorem Traffic.shade (ht:Traffic P n Z F) (hr:(Z^100)⁻¹ ≤ r) :
    Shade.energy P r (F^400)⁻¹≤32*L n*n^2*F*(F^20)⁻¹:= by
  have hz:= ht.pos
  have hf:= ht.Fpos
  have h₀:= scale_spread ht.one (by linarith [ht.wide]) ht.card ht.spread
  have hv:= inv_pos.mpr (pow_pos hz 165)
  have hh:= (inv_anti₀ (by positivity) (ht.powbig (by decide:100≤165))).trans hr
  have hF:((F^400)⁻¹)^(0.05:ℝ)=(F^20)⁻¹:= by
    rw [inv_rpow (by positivity),← rpow_natCast_mul hf.le]; norm_num
  have hl:= log_scale_nonneg n
  have hs (x:ℂ) (hx:x ∈ P) :
      ∑ y ∈ P, Shade.toll (F^400)⁻¹ (max r ‖y-x‖) ≤
        32*L n*(n*F)*(F^20)⁻¹:= by
    have hn:1≤(Z^165)⁻¹*n :=
      (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using ht.powN (j:=165) (by decide))
    refine decay_sum (f:=fun y=> ‖y-x‖) (Nat.cast_pos.mp ht.npos) hv hn (by positivity)
      (by positivity) (by norm_num:(0:ℝ)≤1.05) (by norm_num) ?_ ?_ ?_ (h₀ x)
    · intro y hy
      exact (norm_sub_le ..).trans (by linarith [ht.unit _ hx,ht.unit _ hy])
    · exact fun _ _=> Shade.toll_nonneg (by positivity)
        ((ht.tiny.trans_le hr).trans_le (le_max_left ..))
    intro y hy
    have h₁:= hv.trans_le (le_max_left (Z^165)⁻¹ ‖y-x‖)
    apply le_trans _ ((toll_decay (by positivity:0 < (F^400)⁻¹) h₁).trans_eq hF)
    exact mul_le_mul_of_nonneg_right (Shade.toll_anti (by positivity) h₁
      (max_le_max hh le_rfl)) (by positivity)
  apply (sum_le_card_nsmul P _ _ hs).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.card) (by positivity)).trans_eq (by ring)
def free (P:Finset ℂ) (v F:ℝ) (p:Segment) :=
  ¬ Shade.Thick P (128*v) (F^400)⁻¹ p
set_option maxHeartbeats 1600000 in
theorem Traffic.unfree (ht:Traffic P n Z F) (q:Quota n b F) (hz:F^400 ≤ Z) :
    ((P.offDiag.filter fun p=> ¬free P (Z^100)⁻¹ F p).card:ℝ)≤(n:ℝ)^2/b:= by
  have hf:= ht.Fpos
  have hb:= q.pos
  have hn:= ht.npos
  have hv:= ht.tiny
  have ha:128*(Z^100)⁻¹≤(F^400)⁻¹:= by
    have:= ht.pos
    field_simp
    calc
      _ ≤ Z*Z:= by
        have he:128 ≤ Z:= by linarith [q.ratio,q.big,ht.large]
        gcongr
      _ ≤ _:= by rw [← sq]; exact ht.powbig (by decide)
  have ha':= ha.trans (inv_le_one_of_one_le₀ (one_le_pow₀ q.oneF))
  apply (Shade.thick_cost (S:=P.offDiag.filter fun p=> ¬free P (Z^100)⁻¹ F p) (by positivity) ha' ha (fun _ h=> (ht.unit _ h).trans (by norm_num))
    (fun _ h=> of_not_not (mem_filter.mp h).2)).trans
  apply (mul_le_mul_of_nonneg_left (ht.shade (by linarith:(Z^100)⁻¹≤128*(Z^100)⁻¹))
    (by norm_num:(0:ℝ)≤60000000)).trans
  have hl:= log_scale_nonneg n
  have hh:(1920000000:ℝ) ≤ F^17 :=
    (show (1920000000:ℝ)≤100^5 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) ht.wide _).trans (pow_le_pow_right₀ q.oneF (by decide)))
  apply le_trans (b:=60000000*(32*F*n^2*F*(F^20)⁻¹))
  · have:= ht.logs; gcongr
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hb q.ratio)
  field_simp
  linarith
set_option maxHeartbeats 1600000 in
theorem Cluster.free_sample (ht:Cluster P n Z F m) (q:Quota n b F) (hz:F^400 ≤ Z)
    (hf:Few P n b) (hs:Dense P n b 16) :
    ∃ i j g A, Sample P n Z F m i j g A ∧ ∀ z ∈ A, free P (Z^100)⁻¹ F z.1:= by
  let S:= P.offDiag.filter (free P (Z^100)⁻¹ F)
  have hh:(n:ℝ)^2/b ≤ S.card:= by
    have hb:= q.pos
    have hn:= q.npos
    have h₁:(P.card:ℝ)≤(n:ℝ)^2/b:= by
      apply (Nat.cast_le.mpr ht.card).trans
      field_simp
      simpa using q.powN (j:=1) (by decide)
    have h₂:(P.card:ℝ)^2 = P.card + (S.card:ℝ) +
        ((P.offDiag.filter fun p=> ¬free P (Z^100)⁻¹ F p).card:ℝ):= by
      have he:= card_filter_add_card_filter_not (s:=P.offDiag) (free P (Z^100)⁻¹ F)
      have hi:= congrArg card (diag_union_offDiag P)
      rw [card_union_of_disjoint (disjoint_diag_offDiag _),diag_card,card_product] at hi
      exact_mod_cast (show P.card^2 = P.card + S.card +
        (P.offDiag.filter fun p=> ¬free P (Z^100)⁻¹ F p).card by rw [sq,add_assoc]; exact hi.symm.trans (congrArg (P.card+·) he.symm))
    have h₃:16*((n:ℝ)^2/b)≤(P.card:ℝ)^2:= by
      rw [← mul_div_assoc,div_le_iff₀ hb,mul_comm _ (b:ℝ)]; exact hs
    linarith [ht.unfree q hz,show 0≤(n:ℝ)^2/b by positivity]
  obtain ⟨i,j,g,A,hA,h⟩:= ht.sample q hz hf ((filter_subset ..).trans
    (show P.offDiag ⊆ P ×ˢ P by rw [← product_sdiff_diag]; exact sdiff_subset)) hh
  exact ⟨i,j,g,A,hA,fun _ hz=> (mem_filter.mp (h _ hz)).2⟩
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
theorem res_change {a b:ℂ} (hi : ‖a-b‖ ≤ v) (hx : ‖x‖ ≤ 2) (hv:0 < v) :
    ‖residual t a x‖ ≤ ‖residual t b x‖ + 2*v:= by
  rw [show residual t a x = residual t b x + (a-b)*twist t x by unfold residual; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,twist_norm]
  exact add_le_add le_rfl ((mul_le_mul hi hx (norm_nonneg _) hv.le).trans_eq (mul_comm ..))
theorem residual_tube (H:SwapAt true g p) (hv:0 < v)
    (hr : ‖residual true g.u (x-p.1)‖ ≤ 10*v):Shade.Tube p x (128*v/8):= by
  have hu:g.u*conj (vec p) = -vec p:= H.reverse
  let z:= x - p.1
  have he:residual true g.u z * conj (vec p) =
      z*conj (vec p) - conj z * vec p:= by
    change (g.u * conj z + z)*_ = _
    linear_combination conj z * hu
  have hw:= congrArg norm he
  rw [norm_mul,Complex.norm_conj,Shade.wedge_norm] at hw
  unfold Shade.Tube
  change |Shade.wedge (vec p) z| ≤ _
  have hl : ‖residual true g.u z‖ ≤ 10*v:= hr
  linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (vec p)),
    mul_nonneg hv.le (norm_nonneg (vec p))]
def endpt (e:Bool) (p:Segment):= if e then p.2 else p.1
def idAt (v:ℝ) (e:Bool) (z:Comparison):= label v (endpt e z.1)
def factor (v:ℝ) (t:Bool):ℝ:= if t then v else 1
theorem endpt_mem {e:Bool} (hz:z ∈ All P):endpt e z.1 ∈ P:= by
  obtain ⟨hx,hy,_⟩:= mem_offDiag.mp (mem_comparisons.mp hz).1
  cases e
  · exact hx
  exact hy
theorem SwapAt.other (H:SwapAt t g p) (e:Bool) :
    send t g (endpt e p) = endpt (!e) p:= by
  cases e
  · exact H.left
  exact H.right
theorem SwapAt.end_eq (H:SwapAt t g p) (e:Bool) :
    residual t g.u (x-endpt e p) = residual t g.u (x-p.1):= by
  cases e
  · rfl
  change residual t g.u (x-p.2) = _
  rw [show x-p.2=(x-p.1)-vec p by rw [vec]; ring,residual_add,H.res,sub_zero]
set_option maxHeartbeats 1600000 in
theorem axis_strip {q:Segment} (H:SwapAt true g p) (H' : SwapAt true h q)
    (hv:0 < v) (ha:arc v g.u = arc v h.u) (e:Bool)
    (hd : ‖vec q‖ ≤ 2) (h₁:label v (endpt e p) = label v (endpt e q))
    (h₂:label v x = label v (endpt (!e) q)) :
    Shade.Tube p x (128*v/8):= by
  let y:= endpt (!e) q - endpt e q
  have hy : ‖y‖ ≤ 2:= by
    cases e
    · exact hd
    exact (norm_sub_rev q.1 q.2).le.trans hd
  have he:residual true h.u y=0:= by
    rw [show y = send true h (endpt e q) - endpt e q by rw [H'.other]]
    exact H'.res_any _
  have ht:= res_change (t:=true) (arc_diam hv H.unit H'.unit ha) hy hv
  rw [he,norm_zero] at ht
  have hb : ‖x-endpt e p-y‖ ≤ 4*v:= by
    rw [show x-endpt e p-y=(x-endpt (!e) q)-(endpt e p-endpt e q) by unfold y; ring]
    exact (norm_sub_le ..).trans (by linarith [label_diam hv h₁,label_diam hv h₂])
  apply residual_tube H hv
  rw [← H.end_eq e]
  linarith [residual_lip H.unit true (x-endpt e p) y]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
def hue (i j:Bool) (g:Motion) (v:ℝ) (z:Comparison) :=
  arc v (switcher i j g z).u
structure Scene (P:Finset ℂ) (n:ℕ) (Z F m:ℝ) (i j:Bool) (g:Motion)
    (A:Finset Comparison):Prop extends Sample P n Z F m i j g A where
  cluster:Cluster P n Z F m
  scale:F^400 ≤ Z
  clear : ∀ z ∈ A, free P (Z^100)⁻¹ F z.1
theorem factor_pos (hv:0 < v) (i:Bool):0 < factor v i:= by
  cases i <;> simp [factor,hv]
namespace Scene
variable (H:Scene P n Z F m i j g A)
include H
theorem id_mem (e:Bool) (hz:z ∈ A):idAt (Z^100)⁻¹ e z ∈ labels P (Z^100)⁻¹ :=
  mem_image_of_mem _ (endpt_mem (H.good hz))
theorem id_eq (hz:z ∈ A) (hw:z' ∈ A)
    (he:idAt (Z^100)⁻¹ e z = idAt (Z^100)⁻¹ e z')
    (he' : idAt (Z^100)⁻¹ (!e) z = idAt (Z^100)⁻¹ (!e) z'):z = z':= by
  apply H.inj hz hw
  cases e
  · exact Prod.ext he he'
  exact Prod.ext he' he
theorem hue_count :
    ((A.image (hue i j g (Z^100)⁻¹)).card:ℝ)≤44/factor (Z^100)⁻¹ (i ^^ j):= by
  let v:= (Z^100)⁻¹
  have hv:0 < v:= H.cluster.tiny
  by_cases he:(i ^^ j) = true
  · rw [factor,if_pos he]
    apply (arc_size _ hv (by positivity:0≤2/v) ?_).trans
    · change 16*(2/v)+12≤44/v
      field_simp
      linarith [show v≤1 from H.cluster.disk]
    intro z hz y hy
    rw [div_mul_cancel₀ _ hv.ne']
    exact (norm_sub_le ..).trans (by rw [(H.swap hz).unit,(H.swap hy).unit]; norm_num)
  rw [factor,if_neg he]
  have ht:= Bool.eq_false_iff.mpr he
  have hs:A.image (hue i j g v) ⊆ {arc v (-1)}:= by
    intro a ha
    obtain ⟨z,hz,rfl⟩:= mem_image.mp ha
    rw [mem_singleton,hue,(H.swap hz).direct ht]
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  norm_num
set_option maxHeartbeats 1600000 in
theorem degree (hd:D ⊆ A)
    (hs : ∀ z ∈ D, ∀ w ∈ D, hue i j g (Z^100)⁻¹ z = hue i j g (Z^100)⁻¹ w)
    (ha : ∀ z ∈ D, ∀ w ∈ D, idAt (Z^100)⁻¹ e z = idAt (Z^100)⁻¹ e w) :
    (D.card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^450:= by
  let v:= (Z^100)⁻¹
  let T:= D.image (idAt v (!e))
  have ht:= H.cluster
  have hf:= ht.Fpos
  have hn:= ht.npos
  have hm:= one_pos.trans_le ht.min
  have hv:0 < v:= ht.tiny
  have hc:T.card = D.card:= card_image_iff.mpr fun z hz w hw =>
    H.id_eq (hd hz) (hd hw) (ha z hz w hw)
  have he:T ⊆ labels P v:= by
    intro a ha
    obtain ⟨z,hz,rfl⟩:= mem_image.mp ha
    exact H.id_mem _ (hd hz)
  rw [← hc]
  by_cases hi:(i ^^ j) = true
  case neg =>
    rw [factor,if_neg hi,one_mul]
    apply (Nat.cast_le.mpr (card_le_card he)).trans
    apply ht.label_cap.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [ht.wide]) (by decide)) hm.le
  rw [factor,if_pos hi]
  obtain he'|⟨z,hz⟩:= D.eq_empty_or_nonempty
  · simp only [T,he',image_empty,card_empty,Nat.cast_zero]; positivity
  have hh (x) (hx:x ∈ P) (ha' : label v x ∈ T) :
      x ∈ P.filter fun x=> Shade.Tube z.1 x (128*v/8):= by
    obtain ⟨w,hw,he⟩:= mem_image.mp ha'
    have h₁:= H.swap (hd hz)
    have h₂:= H.swap (hd hw)
    rw [hi] at h₁ h₂
    have h₃ : ‖vec w.1‖ ≤ 2:= by
      rw [norm_vec]
      obtain ⟨hx,hy,_⟩:= mem_offDiag.mp (mem_comparisons.mp (H.good (hd hw))).1
      exact seg_short ht.unit (mem_product.mpr ⟨hx,hy⟩)
    exact mem_filter.mpr ⟨hx,axis_strip h₁ h₂ hv (hs _ hz _ hw) e h₃ (ha _ hz _ hw) he.symm⟩
  have hb:(F^400)⁻¹*(Shade.massStrip P z.1 (128*v/8):ℝ) ≤ P.card*(4*(128*v)) :=
    le_of_not_ge (fun hl=> H.clear _ (hd hz)
      ⟨(mem_comparisons.mp (H.good (hd hz))).1,hl⟩)
  have hu:= ht.lift_labels he hh
  have h₄:(F^400)⁻¹*(T.card*(n/(m*F^48):ℝ)) ≤ n*(4*(128*v)) :=
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans
      (hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.card) (by positivity)))
  change (T.card:ℝ) ≤ v*m*F^450
  have hp:512 ≤ F^2:= by nlinarith [ht.wide]
  field_simp at h₄
  apply le_trans h₄
  field_simp
  linarith only [hp]
end Scene
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
section Generic
variable {α β γ:Type*} [DecidableEq β] [DecidableEq γ]
  {T:Finset α} {f:α → β} {d M:ℝ}
def atKey (T:Finset α) (f:α → β) (a:β):= T.filter fun x=> f x = a
def frequent (T:Finset α) (f:α → β) (d:ℝ) :=
  T.filter fun x=> d≤((atKey T f (f x)).card:ℝ)
theorem frequent_card (T:Finset α) (f:α → β) (hd:0 ≤ d) :
    (T.card:ℝ)≤(frequent T f d).card + (T.image f).card*d:= by
  let S:= frequent T f d
  let B:= T \ S
  have hh:(B.card:ℝ)≤(T.image f).card*d:= by
    have h:B ⊆ T:= sdiff_subset
    apply occupancy (Nat.cast_le.mpr (card_le_card (image_mono f h))) hd
    intro x hx
    have ht:((atKey T f (f x)).card:ℝ) ≤ d :=
      le_of_not_ge fun he=> (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨h hx,he⟩)
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))).trans ht
  have he:(T.card:ℝ)≤(B.card:ℝ)+S.card :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s:=T) (t:=S))
  exact he.trans ((add_le_add hh le_rfl).trans_eq (add_comm ..))
theorem count_popular {U:Finset β} (h : ∀ y ∈ U, d≤((atKey T f y).card:ℝ)) :
    U.card*d≤(T.card:ℝ):= by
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
theorem image_by (g:α → γ) (h:((T.image f).card:ℝ) ≤ d) (hm:0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → ((B.image g).card:ℝ) ≤ M) :
    ((T.image g).card:ℝ) ≤ d*M:= by
  obtain ⟨U,hu,hi,he⟩:= exists_subset_injOn_image_eq_of_surjOn (f:=g) (T:Set α) (T.image g)
    (fun _ h=> by simpa using h)
  rw [← he,card_image_iff.mpr hi]
  refine count_by (f:=f) (fun x hx=> mem_image_of_mem _ (hu hx)) h hm fun B hb hs=> ?_
  rw [← card_image_iff.mpr (hi.mono hb)]
  exact ht _ (fun _ h=> hu (hb h)) hs
end Generic
set_option maxHeartbeats 1600000 in
theorem Scene.single (H:Scene P n Z F m i j g A) (hd:D ⊆ A)
    (hs : ∀ z ∈ D, ∀ w ∈ D, stamp i j g (Z^100)⁻¹ z = stamp i j g (Z^100)⁻¹ w)
    (ha : ∀ z ∈ D, ∀ w ∈ D, idAt (Z^100)⁻¹ e z = idAt (Z^100)⁻¹ e w) :
    (D.card:ℝ)≤169:= by
  let v:= (Z^100)⁻¹
  have hv:= H.cluster.tiny
  have hin:Set.InjOn (idAt v (!e)) D:= fun _ hz _ hw =>
    H.id_eq (hd hz) (hd hw) (ha _ hz _ hw)
  rw [← card_image_iff.mpr hin]
  apply (cells_few (T:=D) (m:=5) (fun z=> endpt (!e) z.1) hv ?_).trans (by norm_num)
  intro z hz w hw
  have h₁:= H.swap (hd hz)
  have h₂:= H.swap (hd hw)
  have ht:= tag_near (i ^^ j) hv h₁.unit h₂.unit
    (H.cluster.unit _ (endpt_mem (e:=e) (H.good (hd hz)))) (hs _ hz _ hw)
  rw [h₁.other] at ht
  have he:= send_dist (i ^^ j) h₂.unit (endpt e z.1) (endpt e w.1)
  rw [dist_eq_norm,dist_eq_norm,h₂.other] at he
  norm_num
  exact (norm_sub_le_norm_sub_add_norm_sub _ (send (i ^^ j) (switcher i j g w) (endpt e z.1))
    _).trans (by linarith [label_diam hv (ha _ hz _ hw)])
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
abbrev Stamp:= Arc × Label
def live (i j:Bool) (g:Motion) (v F m:ℝ) (A:Finset Comparison) :=
  frequent A (stamp i j g v) (m/F^1000)
namespace Scene
variable (H:Scene P n Z F m i j g A)
include H
theorem live_size :
    m^2/F^126≤((live i j g (Z^100)⁻¹ F m A).card:ℝ):= by
  have ht:= H.cluster
  have hm:= one_pos.trans_le ht.min
  have hf:= ht.Fpos
  have h₀:= frequent_card A (stamp i j g (Z^100)⁻¹) (by positivity:0 ≤ m/F^1000)
  have h₁:= H.stamps ht H.scale
  have h₂:m*F^800*(m/F^1000) ≤ m^2/F^126:= by
    field_simp
    exact one_le_pow₀ (by linarith [ht.wide])
  have h₃:2*(m^2/F^126) ≤ m^2/F^125:= by field_simp; linarith [ht.wide]
  unfold live
  linarith only [h₀,H.many,h₂,h₃,mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ m/F^1000 by positivity)]
set_option maxHeartbeats 1600000 in
theorem per_hue (hd:D ⊆ live i j g (Z^100)⁻¹ F m A)
    (hs : ∀ z ∈ D, ∀ w ∈ D, hue i j g (Z^100)⁻¹ z = hue i j g (Z^100)⁻¹ w) :
    ((D.image (stamp i j g (Z^100)⁻¹)).card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^1500:= by
  let v:= (Z^100)⁻¹
  let f:= stamp i j g v
  let U:= D.image f
  let T:= A.filter (fun z=> f z ∈ U)
  have he:T ⊆ A:= filter_subset ..
  have ht:= H.cluster
  have hm:= one_pos.trans_le ht.min
  have hf:= ht.Fpos
  have hv:= factor_pos ht.tiny (i ^^ j)
  have hh (z w) (hz:z ∈ T) (hw:w ∈ T):hue i j g v z = hue i j g v w:= by
    obtain ⟨z',hz',ez⟩:= mem_image.mp (mem_filter.mp hz).2
    obtain ⟨w',hw',ew⟩:= mem_image.mp (mem_filter.mp hw).2
    exact (congrArg Prod.fst ez).symm.trans ((hs _ hz' _ hw').trans (congrArg Prod.fst ew))
  have hc:(T.card:ℝ) ≤ m*F^48*(factor v (i ^^ j)*m*F^450):= by
    apply count_by (f:=idAt v false) (fun _ hz=> H.id_mem _ (he hz)) ht.label_cap
      (by change 0 ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^450; positivity)
    intro B hB h
    exact H.degree (hB.trans he) (fun _ hz _ hw=> hh _ _ (hB hz) (hB hw)) h
  have h₁:U.card*(m/F^1000)≤(T.card:ℝ):= by
    apply count_popular (f:=f)
    intro a ha
    obtain ⟨z,hz,rfl⟩:= mem_image.mp ha
    apply (mem_filter.mp (hd hz)).2.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    obtain ⟨hw,he⟩:= mem_filter.mp hw
    have h₀:f w ∈ U:= mem_image.mpr ⟨z,hz,he.symm⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,h₀⟩,he⟩
  apply le_of_mul_le_mul_right _ (show 0 < m/F^1000 by positivity)
  apply (h₁.trans hc).trans
  have hv' : 0 < factor v (i ^^ j):= hv
  change _ ≤ factor v (i ^^ j)*m*F^1500*(m/F^1000)
  field_simp
  exact one_le_pow₀ (by linarith [ht.wide])
end Scene
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
-- ForkRadius
abbrev Fork:= Comparison × Comparison
def baseKey (i j:Bool) (g:Motion) (v:ℝ) (z:Comparison) :=
  (idAt v false z,hue i j g v z)
def forks (i j:Bool) (g:Motion) (v F m:ℝ) (A:Finset Comparison) :=
  comparisons (live i j g v F m A) (baseKey i j g v)
def ends (v:ℝ) (d:Fork):= (idAt v true d.1,idAt v true d.2)
def diff (v:ℝ) (d:Fork):= (ends v d).1 - (ends v d).2
def grouping (i j:Bool) (g:Motion) (v:ℝ) (d:Fork) :=
  (stamp i j g v d.1,stamp i j g v d.2)
def key (i j:Bool) (g:Motion) (v:ℝ) (d:Fork) :=
  (grouping i j g v d,diff v d)
variable {T:Finset Fork} {d d' : Fork}
theorem fork_in (h:d ∈ forks i j g v F m A) :
    d.1 ∈ A ∧ d.2 ∈ A ∧ idAt v false d.1 = idAt v false d.2 ∧
    hue i j g v d.1 = hue i j g v d.2:= by
  obtain ⟨h₁,h₂,he⟩:= mem_comparisons.mp h
  exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,Prod.mk.inj he⟩
namespace Scene
variable (H:Scene P n Z F m i j g A)
include H
set_option maxHeartbeats 1600000 in
theorem fork_lower :
    factor (Z^100)⁻¹ (i ^^ j)*m^3/F^301≤((forks i j g (Z^100)⁻¹ F m A).card:ℝ):= by
  let v:= (Z^100)⁻¹
  let b':= factor v (i ^^ j)
  let U:= live i j g v F m A
  let L:= labels P v
  let C:= A.image (hue i j g v)
  let T:= forks i j g v F m A
  have ht:= H.cluster
  have hm:= one_pos.trans_le ht.min
  have hf:= ht.Fpos
  have hb:0 < b':= factor_pos ht.tiny _
  have he:(U.card:ℝ)^2≤(L.card:ℝ)*C.card*T.card:= by
    have hh : ∀ z ∈ U, baseKey i j g v z ∈ L ×ˢ C:= fun z hz =>
      mem_product.mpr ⟨H.id_mem _ (mem_filter.mp hz).1,mem_image_of_mem _ (mem_filter.mp hz).1⟩
    have h:= comparisons_cs hh
    rw [card_product] at h
    exact_mod_cast h
  have ha:(m^2/F^126)^2 ≤ m*F^48*(44/b')*T.card:= by
    apply (pow_le_pow_left₀ (by positivity) H.live_size 2).trans
    apply he.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul ht.label_cap H.hue_count
      (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < m*F^48*(44/b') by positivity)
  apply le_trans _ ha
  change m*F^48*(44/b')*(b'*m^3/F^301) ≤ _
  field_simp
  linarith [ht.wide]
set_option maxHeartbeats 1600000 in
theorem group_bound (hd:T ⊆ forks i j g (Z^100)⁻¹ F m A) :
    ((T.image (grouping i j g (Z^100)⁻¹)).card:ℝ) ≤
      factor (Z^100)⁻¹ (i ^^ j)*m^2*F^2300:= by
  let v:= (Z^100)⁻¹
  let f:= stamp i j g v
  let q:= factor v (i ^^ j)
  have ht:= H.cluster
  have hm:= one_pos.trans_le ht.min
  have hf:= ht.Fpos
  have hq:0 < q:= factor_pos ht.tiny _
  have he:((T.image fun d=> f d.1).card:ℝ) ≤ m*F^800:= by
    apply le_trans _ (H.stamps ht H.scale)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    obtain ⟨d,h,rfl⟩:= mem_image.mp ha
    exact mem_image_of_mem _ (fork_in (hd h)).1
  apply (image_by (grouping i j g v) he (by positivity:0 ≤ q*m*F^1500) ?_).trans
  · change _ ≤ q*m^2*F^2300; exact le_of_eq (by ring)
  intro D hD hh
  rw [show D.image (grouping i j g v) = D.image (fun d=> (f d.1,f d.2)) from rfl]
  have hi:Set.InjOn (Prod.snd:Stamp × Stamp → Stamp) (D.image (fun d=> (f d.1,f d.2))):= by
    intro p hp a ha h
    obtain ⟨d,h₁,rfl⟩:= mem_image.mp hp
    obtain ⟨d',h₂,rfl⟩:= mem_image.mp ha
    exact Prod.ext (hh d h₁ d' h₂) h
  rw [← card_image_iff.mpr hi,image_image]
  change ((D.image (f ∘ Prod.snd)).card:ℝ) ≤ _
  rw [← image_image]
  apply H.per_hue
  · intro z hz
    obtain ⟨d,h,rfl⟩:= mem_image.mp hz
    exact (mem_comparisons.mp (hd (hD h))).2.1
  intro z hz w hw
  obtain ⟨d,h,rfl⟩:= mem_image.mp hz
  obtain ⟨d',h',rfl⟩:= mem_image.mp hw
  exact (fork_in (hd (hD h))).2.2.2.symm.trans ((congrArg Prod.fst (hh d h d' h')).trans
    (fork_in (hd (hD h'))).2.2.2)
end Scene
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
variable {T:Finset Fork} {d d' : Fork}
set_option maxHeartbeats 1600000 in
theorem delta_count {α:Type*} {T:Finset α} (x y:α → ℂ)
    (hv:0 < v) {k:ℕ} (he : ∀ i ∈ T, ∀ j ∈ T, ‖(x i-y i)-(x j-y j)‖ ≤ k*v) :
    ((T.image fun i=> label v (x i) - label v (y i)).card:ℝ)≤(2*((k:ℝ)+2)+1)^2:= by
  suffices hh:((T.image fun i=> label v (x i) - label v (y i)).card:ℝ)
      ≤ gridCount Bool (k+2) by simpa [gridCount] using hh
  apply grid_card
  intro a ha b hb p
  obtain ⟨i,hi,rfl⟩:= mem_image.mp ha
  obtain ⟨j,hj,rfl⟩:= mem_image.mp hb
  rw [← Pi.sub_apply,show label v (x i)-label v (y i)-(label v (x j)-label v (y j)) =
    label v (x i)+label v (y j)-(label v (x j)+label v (y i)) by abel,Pi.sub_apply]
  apply (Axes.plane.sum_gap ..).trans
  rw [← smul_add,← smul_add,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hv,
    Nat.cast_add,Nat.cast_ofNat]
  gcongr
  rw [inv_mul_le_iff₀ hv,mul_comm,show x i+y j-(x j+y i) = x i-y i-(x j-y j) by ring]
  exact he i hi j hj
def spanY (d:Fork):= d.1.1.2 - d.2.1.2
def spanV (i j:Bool) (g:Motion) (d:Fork) :=
  (switcher i j g d.1).v - (switcher i j g d.2).v
namespace Scene
variable (H:Scene P n Z F m i j g A)
include H
set_option maxHeartbeats 1600000 in
theorem almost (h:d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ‖spanY d - spanV i j g d‖ ≤ 3*(Z^100)⁻¹:= by
  obtain ⟨h₁,h₂,he,h₃⟩:= fork_in h
  let v:= (Z^100)⁻¹
  have ha:= H.swap h₁
  have hb:= H.swap h₂
  have hv:= H.cluster.tiny
  have ht:= arc_diam hv ha.unit hb.unit h₃
  have hx : ‖d.1.1.1-d.2.1.1‖ ≤ 2*v:= label_diam hv he
  have hp : ‖d.2.1.1‖ ≤ 1:= H.cluster.unit _ (endpt_mem (e:=false) (H.good h₂))
  let a:= switcher i j g d.1
  let b:= switcher i j g d.2
  let t:= i ^^ j
  have e:spanY d - spanV i j g d =
      a.u*twist t (d.1.1.1-d.2.1.1) + (a.u-b.u)*twist t d.2.1.1:= by
    unfold spanY spanV a b t
    rw [← ha.left,← hb.left,twist_sub]
    unfold send act; ring
  rw [e]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,twist_norm,twist_norm,show ‖a.u‖ = 1 from ha.unit]
  have he' : ‖a.u-b.u‖*‖d.2.1.1‖ ≤ v :=
    (mul_le_of_le_one_right (norm_nonneg _) hp).trans ht
  change _≤3*v
  linarith
set_option maxHeartbeats 1600000 in
theorem group_diam (hd:d ∈ forks i j g (Z^100)⁻¹ F m A)
    (hd' : d' ∈ forks i j g (Z^100)⁻¹ F m A)
    (he:grouping i j g (Z^100)⁻¹ d = grouping i j g (Z^100)⁻¹ d') :
    ‖spanY d-spanY d'‖ ≤ 10*(Z^100)⁻¹:= by
  let v:= (Z^100)⁻¹
  let f:= switcher i j g
  let s:= spanV i j g
  have h₁ : ‖(f d.1).v-(f d'.1).v‖ ≤ 2*v :=
    label_diam H.cluster.tiny (congrArg (fun p=> p.1.2) he)
  have h₂ : ‖(f d.2).v-(f d'.2).v‖ ≤ 2*v :=
    label_diam H.cluster.tiny (congrArg (fun p=> p.2.2) he)
  have hh : ‖s d-s d'‖ ≤ 4*v:= by
    rw [show s d-s d' = ((f d.1).v-(f d'.1).v)-((f d.2).v-(f d'.2).v) by
      unfold s spanV f; ring]
    exact (norm_sub_le ..).trans (by linarith)
  change _≤10*v
  have ha : ‖spanY d-s d‖ ≤ 3*v:= H.almost hd
  have hb : ‖spanY d'-s d'‖ ≤ 3*v:= H.almost hd'
  linarith [norm_sub_le_norm_sub_add_norm_sub (spanY d) (s d) (spanY d'),
    norm_sub_le_norm_sub_add_norm_sub (s d) (s d') (spanY d'),norm_sub_rev (s d') (spanY d')]
end Scene
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
variable {T:Finset Fork} {d d' : Fork}
set_option maxHeartbeats 1600000 in
theorem Scene.key_bound (H:Scene P n Z F m i j g A)
    (hd:T ⊆ forks i j g (Z^100)⁻¹ F m A) :
    ((T.image (key i j g (Z^100)⁻¹)).card:ℝ) ≤
      factor (Z^100)⁻¹ (i ^^ j)*m^2*F^2302:= by
  let v:= (Z^100)⁻¹
  have ht:= H.cluster
  have hf:= ht.Fpos
  have hm:= one_pos.trans_le ht.min
  let c:= factor v (i ^^ j)
  have hc:0 < c:= factor_pos ht.tiny _
  apply (image_by (key i j g v) (H.group_bound hd) (by norm_num:(0:ℝ)≤625) ?_).trans
  · change c*m^2*F^2300*625 ≤ c*m^2*F^2302
    field_simp
    nlinarith [ht.wide]
  intro B hb hh
  have hi:Set.InjOn (Prod.snd:(Stamp × Stamp) × Label → Label)
      (B.image (key i j g v)):= by
    intro a ha l hl he
    obtain ⟨d,h,rfl⟩:= mem_image.mp ha
    obtain ⟨d',h',rfl⟩:= mem_image.mp hl
    exact Prod.ext (hh d h d' h') he
  rw [← card_image_iff.mpr hi,image_image]
  apply (delta_count (T:=B) (k:=10) (fun d=> d.1.1.2) (fun d=> d.2.1.2) ht.tiny ?_).trans
    (by norm_num)
  intro d h d' h'
  norm_num
  exact H.group_diam (hd (hb h)) (hd (hb h')) (hh _ h _ h')
def turnClass (i j:Bool) (g:Motion) (v:ℝ) (d:Fork):= hue i j g v d.1
theorem Scene.fork_inj (H:Scene P n Z F m i j g A)
    (hd:T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ∀ d' ∈ T, ends (Z^100)⁻¹ d = ends (Z^100)⁻¹ d') :
    Set.InjOn (Prod.fst:Fork → Comparison) T:= by
  intro d h d' h' hh
  obtain ⟨_,h₂,h₃,_⟩:= fork_in (hd h)
  obtain ⟨_,h₂',h₃',_⟩:= fork_in (hd h')
  exact Prod.ext hh (H.id_eq h₂ h₂'
    (h₃.symm.trans ((congrArg (idAt (Z^100)⁻¹ false) hh).trans h₃'))
    (congrArg Prod.snd (he d h d' h')))
theorem Scene.pair_bound (H:Scene P n Z F m i j g A)
    (hd:T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ∀ d' ∈ T, ends (Z^100)⁻¹ d = ends (Z^100)⁻¹ d')
    (hh : ∀ d ∈ T, ∀ d' ∈ T, turnClass i j g (Z^100)⁻¹ d = turnClass i j g (Z^100)⁻¹ d') :
    (T.card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m*F^450:= by
  rw [← card_image_iff.mpr (H.fork_inj hd he)]
  apply H.degree (e:=true)
  · rintro z hz
    obtain ⟨d,h,rfl⟩:= mem_image.mp hz
    exact (fork_in (hd h)).1
  · intro x hx y hy
    obtain ⟨d,h,rfl⟩:= mem_image.mp hx
    obtain ⟨d',h',rfl⟩:= mem_image.mp hy
    exact hh d h d' h'
  intro x hx y hy
  obtain ⟨d,h,rfl⟩:= mem_image.mp hx
  obtain ⟨d',h',rfl⟩:= mem_image.mp hy
  exact congrArg Prod.fst (he d h d' h')
theorem Scene.repeat_bound (H:Scene P n Z F m i j g A)
    (hd:T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ∀ d' ∈ T, ends (Z^100)⁻¹ d = ends (Z^100)⁻¹ d')
    (hh : ∀ d ∈ T, ∀ d' ∈ T, key i j g (Z^100)⁻¹ d = key i j g (Z^100)⁻¹ d') :
    (T.card:ℝ)≤169:= by
  rw [← card_image_iff.mpr (H.fork_inj hd he)]
  apply H.single (e:=true)
  · rintro z hz
    obtain ⟨d,h,rfl⟩:= mem_image.mp hz
    exact (fork_in (hd h)).1
  · intro x hx y hy
    obtain ⟨d,h,rfl⟩:= mem_image.mp hx
    obtain ⟨d',h',rfl⟩:= mem_image.mp hy
    exact congrArg (fun p=> p.1.1) (hh d h d' h')
  intro x hx y hy
  obtain ⟨d,h,rfl⟩:= mem_image.mp hx
  obtain ⟨d',h',rfl⟩:= mem_image.mp hy
  exact congrArg Prod.fst (he d h d' h')
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
variable {T:Finset Fork} {d d' : Fork}
set_option maxHeartbeats 1600000 in
theorem Scene.span_error (H:Scene P n Z F m i j g A)
    (hd:d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ‖residual (i ^^ j) (switcher i j g d.1).u (spanY d)‖ ≤ 6*(Z^100)⁻¹:= by
  let v:= (Z^100)⁻¹
  let f:= switcher i j g
  let t:= i ^^ j
  have ht:= H.cluster
  obtain ⟨h₁,h₂,h₃,h₄⟩:= fork_in hd
  have ha:= H.swap h₁
  have hb:= H.swap h₂
  have hp : ‖vec d.2.1‖ ≤ 2:= by
    rw [norm_vec]
    exact seg_short ht.unit (mem_product.mpr
      ⟨endpt_mem (e:=false) (H.good h₂),endpt_mem (e:=true) (H.good h₂)⟩)
  have hh : ‖residual t (f d.1).u (vec d.2.1)‖ ≤ 2*v:= by
    have h:= res_change (t:=i ^^ j) (arc_diam ht.tiny ha.unit hb.unit h₄) hp ht.tiny
    rwa [hb.res,norm_zero,zero_add] at h
  have hc : ‖spanY d - (vec d.1.1 - vec d.2.1)‖ ≤ 2*v:= by
    rw [show spanY d - (vec d.1.1 - vec d.2.1) = d.1.1.1 - d.2.1.1 by unfold spanY vec; ring]
    exact label_diam ht.tiny h₃
  apply (residual_lip ha.unit (i ^^ j) (spanY d) (vec d.1.1 - vec d.2.1)).trans
  rw [residual_add,ha.res,zero_sub,norm_neg]
  change ‖residual t (f d.1).u (vec d.2.1)‖ + _≤6*v
  linarith
theorem ends_near (hv:0 < v) (he:ends v d = bothLabels v (x,y)) :
    ‖x-y-spanY d‖ ≤ 4*v:= by
  have h₁ : ‖d.1.1.2-x‖ ≤ 2*v:= label_diam hv (congrArg Prod.fst he)
  have h₂ : ‖d.2.1.2-y‖ ≤ 2*v:= label_diam hv (congrArg Prod.snd he)
  rw [norm_sub_rev,show spanY d - (x-y)=(d.1.1.2-x)-(d.2.1.2-y) by unfold spanY; ring]
  exact (norm_sub_le ..).trans (by linarith)
set_option maxHeartbeats 1600000 in
theorem Scene.fork_radius (H:Scene P n Z F m i j g A)
    (hd:T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (he : ∀ d ∈ T, ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ (x,y))
    (hxy : ‖x-y‖ ≤ 2) :
    (T.card:ℝ)≤(500/(max (Z^100)⁻¹ ‖x-y‖)) *
      (factor (Z^100)⁻¹ (i ^^ j)*m*F^450):= by
  let v:= (Z^100)⁻¹
  let f (d:Fork):= (switcher i j g d.1).u
  let t:= i ^^ j
  let r:= max v ‖x-y‖
  have ht:= H.cluster
  have hv:0 < v:= ht.tiny
  have hr:0 < r:= hv.trans_le (le_max_left ..)
  have hh (d) (h:d ∈ T) : ‖f d‖ = 1:= (H.swap (fork_in (hd h)).1).unit
  have hb (d) (h:d ∈ T) : ‖residual t (f d) (x-y)‖ ≤ 14*v:= by
    apply (residual_lip (hh d h) t (x-y) (spanY d)).trans
    have h₁ : ‖residual t (f d) (spanY d)‖ ≤ 6*v:= H.span_error (hd h)
    have h₂ : ‖x-y-spanY d‖ ≤ 4*v:= ends_near hv (he d h)
    linarith
  have ha:((T.image (turnClass i j g v)).card:ℝ)≤500/r:= by
    apply (arc_size (T:=T) f hv (by positivity:0≤28/r) ?_).trans
    · have hr' : r≤2:= max_le (ht.disk.trans (by norm_num)) hxy
      field_simp
      linarith
    intro d h d' h'
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    unfold r
    rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
    apply max_le
    · have hle : ‖f d-f d'‖ ≤ 2 :=
        (norm_sub_le ..).trans (by rw [hh d h,hh d' h']; norm_num)
      exact mul_le_mul_of_nonneg_right (hle.trans (by norm_num)) hv.le
    exact (residual_gap t _).trans (by linarith [hb d h,hb d' h'])
  have:= factor_pos hv t
  have:= ht.Fpos
  have:= one_pos.trans_le ht.min
  apply count_by (f:=turnClass i j g v) (fun _ h=> mem_image_of_mem _ h) ha
    (by change 0 ≤ factor v t*m*F^450; positivity)
  exact fun _ hs hh=> H.pair_bound (hs.trans hd)
    (fun _ h _ h'=> (he _ (hs h)).trans (he _ (hs h')).symm) hh
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
variable {T:Finset Fork} {d d' : Fork}
-- PopularDiff
def apart (F:ℝ):= (F^4000)⁻¹
def rent (v F d:ℝ):= if d ≤ apart F + 4*v then 1 / max v d else 0
theorem apart_pos (hf:0 < F):0 < apart F:= by unfold apart; positivity
theorem Traffic.apart_big (ht:Traffic P n Z F) (hz:F^400 ≤ Z) :
    8*(Z^100)⁻¹ ≤ apart F:= by
  have hf:= ht.Fpos
  have h₀:= ht.pos
  have h₁:1 ≤ F:= by linarith [ht.wide]
  unfold apart
  field_simp
  calc
    _ ≤ F*F^4000:= by
      have h₂:8 ≤ F:= by linarith [ht.wide]
      gcongr
    _≤(F^400)^100:= by rw [← pow_succ',← pow_mul]; exact pow_le_pow_right₀ h₁ (by decide)
    _ ≤ _:= by gcongr
theorem rent_nonneg (hv:0 < v) (F d:ℝ):0 ≤ rent v F d:= by
  unfold rent; split <;> positivity
theorem rent_decay (hf:0 < F) (hv:0 < v) (h:8*v ≤ apart F) (d:ℝ) :
    rent v F d * (max v d)^(1.75:ℝ)≤2*(F^3000)⁻¹:= by
  unfold rent
  split
  case isFalse=> rw [zero_mul]; positivity
  rename_i he
  have ht:0 < max v d:= by positivity
  have hm:max v d≤2*apart F:= max_le (by linarith) (by linarith)
  rw [show (1.75:ℝ)=1+0.75 by norm_num,rpow_add ht,rpow_one,
    ← mul_assoc,one_div,inv_mul_cancel₀ ht.ne',one_mul]
  apply (rpow_le_rpow ht.le hm (by norm_num:(0:ℝ)≤0.75)).trans
  rw [mul_rpow (by norm_num) (apart_pos hf).le,apart,inv_rpow (by positivity),
    ← rpow_natCast_mul hf.le,show (↑(4000:ℕ):ℝ)*0.75 = ↑(3000:ℕ) by norm_num,rpow_natCast]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le (by norm_num)
    (by norm_num:(0.75:ℝ)≤1)).trans (rpow_one _).le) (by positivity)
set_option maxHeartbeats 1600000 in
theorem Traffic.rent_sum (ht:Traffic P n Z F) (hz:F^400 ≤ Z) :
    ∑ p ∈ P ×ˢ P, rent (Z^100)⁻¹ F ‖p.1-p.2‖ ≤ 64*n^2*F^2*(F^3000)⁻¹:= by
  let v:= (Z^100)⁻¹
  have hf:= ht.Fpos
  have hv:0 < v:= ht.tiny
  have h₀:= ht.apart_big hz
  have hn:= ht.npos
  have hr:= ht.pos
  have hl:= log_scale_nonneg n
  have hh (x:ℂ) (hx:x ∈ P) :
      ∑ y ∈ P, rent v F ‖x-y‖ ≤ 32*L n*(n*F)*(2*(F^3000)⁻¹):= by
    simp_rw [norm_sub_rev x]
    have hv' : 1 ≤ v*n :=
      (le_inv_mul_iff₀ (by positivity)).mpr (by simpa using ht.powN (j:=100) (by decide))
    exact decay_sum (f:=fun y=> ‖y-x‖) (Nat.cast_pos.mp hn) hv hv'
      (by positivity) (by positivity) (by norm_num:(0:ℝ)≤1.75) (by norm_num)
      (fun y hy=> (norm_sub_le ..).trans (by linarith [ht.unit _ hx,ht.unit _ hy]))
      (fun _ _=> rent_nonneg hv _ _) (fun _ _=> rent_decay hf hv h₀ _) (ht.spread x)
  rw [sum_product]
  apply (sum_le_card_nsmul P _ _ hh).trans
  rw [nsmul_eq_mul]
  calc
    _≤(n:ℝ)*(32*F*(n*F)*(2*(F^3000)⁻¹)):= by
      have:= ht.card
      have:= ht.logs
      gcongr
    _ = _:= by ring
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
variable {T:Finset Fork} {d d' : Fork}
namespace Scene
variable (H:Scene P n Z F m i j g A)
include H
theorem lift_ends (hd:d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ((n:ℝ)/(m*F^48))^2≤(((P ×ˢ P).filter (fun p =>
      ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p)).card:ℝ):= by
  let v:= (Z^100)⁻¹
  have ht:= H.cluster
  have hf:= ht.Fpos
  have hm:= one_pos.trans_le ht.min
  have he:zone P v (ends v d)⊆(P ×ˢ P).filter (fun p=> ends v d = bothLabels v p):= by
    intro p hp
    obtain ⟨hx,hy⟩:= mem_product.mp hp
    obtain ⟨hx,h₁⟩:= mem_filter.mp hx
    obtain ⟨hy,h₂⟩:= mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,Prod.ext h₁.symm h₂.symm⟩
  apply le_trans _ (Nat.cast_le.mpr (card_le_card he))
  rw [zone_area,sq]
  exact mul_le_mul (ht.bounds _ (H.id_mem true (fork_in hd).1)).1
    (ht.bounds _ (H.id_mem true (fork_in hd).2.1)).1 (by positivity) (people_nn ..)
set_option maxHeartbeats 1600000 in
theorem rent_fiber (hd:T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (hs : ∀ d ∈ T, ‖spanY d‖ ≤ apart F) (hp:p ∈ P ×ˢ P) :
    ((T.filter (fun d=> ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p)).card:ℝ) ≤
      rent (Z^100)⁻¹ F ‖p.1-p.2‖ * (500*(factor (Z^100)⁻¹ (i ^^ j)*m*F^450)):= by
  let v:= (Z^100)⁻¹
  let U:= T.filter (fun d=> ends v d = bothLabels v p)
  have ht:= H.cluster
  have hf:= ht.Fpos
  have hm:= one_pos.trans_le ht.min
  have hv:= factor_pos ht.tiny (i ^^ j)
  obtain he|⟨d,h⟩:= U.eq_empty_or_nonempty
  · change (U.card:ℝ) ≤ _
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (rent_nonneg ht.tiny _ _) (by positivity)
  have hh : ‖p.1-p.2‖ ≤ apart F + 4*(Z^100)⁻¹:= by
    have ha:= ends_near (x:=p.1) (y:=p.2) ht.tiny (mem_filter.mp h).2
    have hb:= (abs_norm_sub_norm_le ..).trans ha
    linarith [abs_le.mp hb,hs d (mem_filter.mp h).1]
  rw [rent,if_pos hh]
  have hx:= seg_short ht.unit hp
  rw [lengthOf,dist_eq_norm] at hx
  apply (H.fork_radius (T:=U) ((filter_subset ..).trans hd)
    (fun _ h=> (mem_filter.mp h).2) hx).trans_eq
  ring
set_option maxHeartbeats 1600000 in
theorem near_sum (hd:T ⊆ forks i j g (Z^100)⁻¹ F m A)
    (hs : ∀ d ∈ T, ‖spanY d‖ ≤ apart F) :
    (T.card:ℝ) ≤ factor (Z^100)⁻¹ (i ^^ j)*m^3/F^303:= by
  let v:= (Z^100)⁻¹
  let c:= factor v (i ^^ j)
  have ht:= H.cluster
  have hf:= ht.Fpos
  have hn:= ht.npos
  have hm:= one_pos.trans_le ht.min
  have hc:0 < c:= factor_pos ht.tiny _
  have hh:= sum_le_sum (s:=T) (fun d h=> H.lift_ends (hd h))
  have heq :
      (∑ d ∈ T, (((P ×ˢ P).filter fun p=> ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p).card:ℝ)) =
        ∑ p ∈ P ×ˢ P, ((T.filter fun d=> ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ p).card:ℝ):= by
    simp only [card_filter,Nat.cast_sum]; rw [sum_comm]
  rw [sum_const,nsmul_eq_mul,heq] at hh
  have he:= hh.trans (sum_le_sum fun _ h=> H.rent_fiber hd hs h)
  rw [← sum_mul] at he
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)/(m*F^48))^2 by positivity)
  apply he.trans
  change _ * (500*(c*m*F^450)) ≤ c*m^3/F^303 * _
  apply (mul_le_mul_of_nonneg_right (ht.rent_sum H.scale) (by positivity)).trans
  field_simp
  have h₁:100^3 ≤ F^2149 :=
    (pow_le_pow_left₀ (by norm_num) ht.wide 3).trans
      (pow_le_pow_right₀ (by linarith [ht.wide]) (by decide))
  linarith
end Scene
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
variable {T:Finset Fork} {d d' : Fork}
def longForks (i j:Bool) (g:Motion) (v F m:ℝ) (A:Finset Comparison) :=
  (forks i j g v F m A).filter (fun d=> apart F < ‖spanY d‖)
def kept (i j:Bool) (g:Motion) (v F m:ℝ) (A:Finset Comparison) :=
  frequent (longForks i j g v F m A) (key i j g v) (m/F^3000)
theorem kept_in (h:d ∈ kept i j g v F m A) :
    d ∈ forks i j g v F m A ∧ apart F < ‖spanY d‖ :=
  mem_filter.mp (mem_filter.mp h).1
namespace Scene
variable (H:Scene P n Z F m i j g A)
include H
set_option maxHeartbeats 1600000 in
theorem kept_card :
    factor (Z^100)⁻¹ (i ^^ j)*m^3/F^303≤((kept i j g (Z^100)⁻¹ F m A).card:ℝ):= by
  let v:= (Z^100)⁻¹
  let c:= factor v (i ^^ j)
  let U:= forks i j g v F m A
  let B:= longForks i j g v F m A
  let R:= U.filter fun d=> ¬ apart F < ‖spanY d‖
  let K:= kept i j g v F m A
  have ht:= H.cluster
  have hf:= ht.Fpos
  have hm:= one_pos.trans_le ht.min
  have hc:0 < c:= factor_pos ht.tiny _
  have he:(B.card:ℝ)+R.card = U.card:= by
    exact_mod_cast card_filter_add_card_filter_not (s:=U) (fun d=> apart F < ‖spanY d‖)
  have hh:c*m^3/F^301 ≤ U.card:= H.fork_lower
  have h₁:(R.card:ℝ) ≤ c*m^3/F^303:= H.near_sum (filter_subset ..)
    (fun _ hd=> le_of_not_gt (mem_filter.mp hd).2)
  have hk:((B.image (key i j g v)).card:ℝ) ≤ c*m^2*F^2302:= H.key_bound (filter_subset ..)
  have h₂:(B.card:ℝ) ≤ K.card + c*m^3/F^303:= by
    apply (frequent_card B (key i j g v) (by positivity:0 ≤ m/F^3000)).trans
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans
    field_simp
    exact one_le_pow₀ (by linarith [ht.wide])
  have h₃:3*(c*m^3/F^303) ≤ c*m^3/F^301:= by field_simp; nlinarith [ht.wide]
  change c*m^3/F^303≤(K.card:ℝ)
  linarith
theorem kept_overlap (hd:d ∈ kept i j g (Z^100)⁻¹ F m A)
    (he:ends (Z^100)⁻¹ d = bothLabels (Z^100)⁻¹ (x,y)) :
    apart F/2 ≤ ‖x-y‖:= by
  have hh:= H.cluster.apart_big H.scale
  have hs:= (kept_in hd).2
  have hx:= (abs_norm_sub_norm_le ..).trans (ends_near H.cluster.tiny he)
  linarith [abs_le.mp hx]
set_option maxHeartbeats 1600000 in
theorem kept_pairs :
    m^2/F^5000≤(((kept i j g (Z^100)⁻¹ F m A).image (ends (Z^100)⁻¹)).card:ℝ):= by
  let v:= (Z^100)⁻¹
  let c:= factor v (i ^^ j)
  let K:= kept i j g v F m A
  have ht:= H.cluster
  have hf:= ht.Fpos
  have hm:= one_pos.trans_le ht.min
  have hc:0 < c:= factor_pos ht.tiny _
  have hv:0 < v:= ht.tiny
  have hu:(K.card:ℝ)≤(K.image (ends v)).card*(c*m*F^4452):= by
    apply occupancy le_rfl (by positivity)
    intro d h
    let x:= d.1.1.2
    let y:= d.2.1.2
    let T:= K.filter fun b=> ends v b = ends v d
    have he : ∀ b ∈ T, ends v b = bothLabels v (x,y):= fun _ h=> (mem_filter.mp h).2
    obtain ⟨h₁,h₂,-⟩:= fork_in (kept_in h).1
    have hx : ‖x‖ ≤ 1:= ht.unit _ (endpt_mem (e:=true) (H.good h₁))
    have hy : ‖y‖ ≤ 1:= ht.unit _ (endpt_mem (e:=true) (H.good h₂))
    have hh:apart F/2 ≤ max v ‖x-y‖ :=
      (H.kept_overlap (x:=x) (y:=y) h rfl).trans (le_max_right ..)
    apply (H.fork_radius (T:=T) (fun _ h=> (kept_in (mem_filter.mp h).1).1) he
      ((norm_sub_le ..).trans (by linarith))).trans
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by norm_num:(0:ℝ)≤500) (half_pos (apart_pos hf)) hh) (by
        change 0 ≤ c*m*F^450; positivity)).trans
    change 500/(apart F/2)*(c*m*F^450) ≤ c*m*F^4452
    unfold apart
    field_simp
    nlinarith [ht.wide]
  apply le_of_mul_le_mul_right _ (show 0 < c*m*F^4452 by positivity)
  apply le_trans _ (H.kept_card.trans hu)
  change _ ≤ c*m^3/F^303
  field_simp
  exact one_le_pow₀ (by linarith [ht.wide])
end Scene
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {j t:Bool} {w:ℂ} {D:Finset Comparison} {z' : Comparison}
variable {e:Bool}
variable {T:Finset Fork} {d d' : Fork}
def deltaOf {G:Type*} [Sub G] (p:G × G):= p.1 - p.2
theorem Scene.end_mem (H:Scene P n Z F m i j g A)
    (hd:d ∈ forks i j g (Z^100)⁻¹ F m A) :
    ends (Z^100)⁻¹ d ∈ labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹ :=
  mem_product.mpr ⟨H.id_mem _ (fork_in hd).1,H.id_mem _ (fork_in hd).2.1⟩
set_option maxHeartbeats 1600000 in
theorem Scene.diff_pop (H:Scene P n Z F m i j g A)
    (hd:d ∈ kept i j g (Z^100)⁻¹ F m A) :
    m/F^3002≤((atKey (labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹)
      deltaOf (diff (Z^100)⁻¹ d)).card:ℝ):= by
  let v:= (Z^100)⁻¹
  let f:= key i j g v
  let T:= atKey (longForks i j g v F m A) f (f d)
  let L:= labels P v
  let B:= atKey (L ×ˢ L) deltaOf (diff v d)
  have ht:T ⊆ forks i j g v F m A:= (filter_subset ..).trans (filter_subset ..)
  have hk (a) (ha:a ∈ T):f a = f d:= (mem_filter.mp ha).2
  have hs : ∀ a ∈ T, ends v a ∈ B:= fun a ha =>
    mem_filter.mpr ⟨H.end_mem (ht ha),congrArg Prod.snd (hk _ ha)⟩
  have he:(T.card:ℝ) ≤ B.card*(169:ℝ):= by
    apply count_by hs le_rfl (by norm_num)
    exact fun U hu hh=> H.repeat_bound (hu.trans ht) hh
      (fun _ h _ h'=> (hk _ (hu h)).trans (hk _ (hu h')).symm)
  have hm:= one_pos.trans_le H.cluster.min
  have hf:= H.cluster.Fpos
  have h₁:m/F^3000≤(T.card:ℝ):= (mem_filter.mp hd).2
  apply le_of_mul_le_mul_right _ (by norm_num:(0:ℝ) < 169)
  apply le_trans _ (h₁.trans he)
  field_simp
  nlinarith [H.cluster.wide]
set_option maxHeartbeats 1600000 in
theorem Scene.diff_graph (H:Scene P n Z F m i j g A) :
    ∃ R ⊆ labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹,
      m^2/F^5000≤(R.card:ℝ)∧((R.image deltaOf).card:ℝ) ≤ m*F^3100:= by
  let v:= (Z^100)⁻¹
  let R:= (kept i j g v F m A).image (ends v)
  let L:= labels P v
  refine ⟨R,?_,H.kept_pairs,?_⟩
  · intro a ha
    obtain ⟨d,h,rfl⟩:= mem_image.mp ha
    exact H.end_mem (kept_in h).1
  have hx:(R.image deltaOf).card*(m/F^3002)≤((L ×ˢ L).card:ℝ):= by
    apply count_popular (f:=deltaOf)
    intro a ha
    obtain ⟨r,hr,rfl⟩:= mem_image.mp ha
    obtain ⟨d,h,rfl⟩:= mem_image.mp hr
    exact H.diff_pop h
  have hm:= one_pos.trans_le H.cluster.min
  have hf:= H.cluster.Fpos
  have hl:(L.card:ℝ) ≤ m*F^48:= H.cluster.label_cap
  apply le_of_mul_le_mul_right _ (show 0 < m/F^3002 by positivity)
  apply hx.trans
  rw [card_product,Nat.cast_mul]
  apply le_trans (b:=m*F^48*(m*F^48)) (by gcongr)
  field_simp
  exact one_le_pow₀ (by linarith [H.cluster.wide])
theorem Cluster.diff_graph (ht:Cluster P n Z F m) (q:Quota n b F) (hz:F^400 ≤ Z)
    (hf:Few P n b) (hs:Dense P n b 16) :
    ∃ R ⊆ labels P (Z^100)⁻¹ ×ˢ labels P (Z^100)⁻¹,
      m^2/F^5000≤(R.card:ℝ)∧((R.image deltaOf).card:ℝ) ≤ m*F^3100:= by
  obtain ⟨i,j,g,A,h,ha⟩:= ht.free_sample q hz hf hs
  exact (Scene.mk h ht hz ha).diff_graph
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Spatial
namespace BSG
variable {α β:Type*} [DecidableEq α] [DecidableEq β]
variable {X:Finset α} {Y:Finset β} {R:Finset (α × β)} {K M:ℝ}
-- LumpCover
def left (R:Finset (α × β)) (X:Finset α) (y:β) :=
  X.filter fun x=> (x,y) ∈ R
def common (R:Finset (α × β)) (Y:Finset β) (p:α × α) :=
  Y.filter fun y=> (p.1,y) ∈ R∧(p.2,y) ∈ R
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
    ∑ y ∈ Y, ((faults R (left R X y) Y t).card:ℝ)≤(X.card:ℝ)^2*t:= by
  let S:= faults R X Y t
  have he (y:β):faults R (left R X y) Y t =
      S.filter (fun p=> (p.1,y) ∈ R∧(p.2,y) ∈ R):= by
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
    ∃ U ⊆ X, M/K^3 ≤ U.card∧((faults R U Y (M/K^10)).card:ℝ)≤(U.card:ℝ)^2/100:= by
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
        have hs:(∑ y ∈ Y, E y)≤(M*K)^2*t :=
          (fault_sum R X Y ht.le).trans (by gcongr)
        gcongr
      _ = M^2/K * (1/K+100/K^4):= by unfold d t; field_simp
      _ < M^2/K:= by
        apply mul_lt_of_lt_one_right (by positivity)
        have hh₁:= div_le_div_of_nonneg_left zero_le_one (by norm_num) hk
        have hh₂:= div_le_div_of_nonneg_left (by norm_num:(0:ℝ)≤100)
          (by norm_num) (pow_le_pow_left₀ (by norm_num) hk 4)
        norm_num at hh₁ hh₂ ⊢
        linarith
  obtain ⟨y,hy',h⟩:= exists_lt_of_sum_lt hh
  have h₁:d≤((U y).card:ℝ):= le_trans
    (le_add_of_nonneg_right (by have:= hE y; positivity)) h.le
  refine ⟨U y,filter_subset ..,h₁,?_⟩
  have h₂:100*E y/d≤((U y).card:ℝ):= by linarith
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
variable {α β:Type*} [DecidableEq α] [DecidableEq β]
variable {X:Finset α} {Y:Finset β} {R:Finset (α × β)} {K M:ℝ}
def damaged (R:Finset (α × β)) (U:Finset α) (Y:Finset β) (t:ℝ) (x:α) :=
  U.filter fun z=> bad R Y t (x,z)
theorem fault_rows (R:Finset (α × β)) (U:Finset α) (Y:Finset β) (t:ℝ) :
    ∑ x ∈ U, ((damaged R U Y t x).card:ℝ)=(faults R U Y t).card:= by
  simp only [damaged,faults,card_filter,Nat.cast_sum,sum_product]
set_option maxHeartbeats 1600000 in
theorem core {t:ℝ} (hu:((faults R X Y t).card:ℝ)≤(X.card:ℝ)^2/100)
    (hx:0 < (X.card:ℝ)) :
    ∃ A ⊆ X, (X.card:ℝ)/2 ≤ A.card ∧ ∀ x ∈ A, ∀ y ∈ A,
      ∃ Z ⊆ X, (X.card:ℝ)/2 ≤ Z.card ∧
        ∀ z ∈ Z, t≤((common R Y (x,z)).card:ℝ) ∧ t≤((common R Y (y,z)).card:ℝ):= by
  let D:= damaged R X Y t
  let A:= X.filter fun x=> ((D x).card:ℝ)≤(X.card:ℝ)/4
  have ha (x) (h:x ∈ A):((D x).card:ℝ)≤(X.card:ℝ)/4:= (mem_filter.mp h).2
  refine ⟨A,filter_subset ..,?_,?_⟩
  · have hd:((X\A).card:ℝ)*(X.card/4:ℝ)≤(X.card:ℝ)^2/100:= by
      rw [← nsmul_eq_mul,← sum_const]
      apply le_trans _ ((fault_rows R X Y t).le.trans hu)
      refine le_trans (b:= ∑ x ∈ X\A, ((D x).card:ℝ)) (sum_le_sum fun x h =>
        le_of_not_ge fun he=> (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩)) ?_
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _=> Nat.cast_nonneg _)
    have hh:(X.card:ℝ)≤((X\A).card:ℝ)+A.card :=
      by exact_mod_cast (card_le_card_sdiff_add_card (s:=X) (t:=A))
    apply le_of_mul_le_mul_left _ hx
    linarith [mul_le_mul_of_nonneg_left hh hx.le,sq_nonneg (X.card:ℝ)]
  intro x hx y hy
  let B:= D x ∪ D y
  have hh:(X.card:ℝ)≤((X\B).card:ℝ)+(D x).card+(D y).card:= by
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
noncomputable section
open Finset Real
open scoped Classical Pointwise
namespace Erdos89.Spatial
namespace BSG
variable {α β:Type*} [DecidableEq α] [DecidableEq β]
variable {X:Finset α} {Y:Finset β} {R:Finset (α × β)} {K M:ℝ}
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {D A B:Finset G}
def report (x y:G) (p:(_:G) × G × G):(G × G) × G × G :=
  ((x-p.2.1,p.1-p.2.1),(p.1-p.2.2,y-p.2.2))
def balance (p:(G × G) × G × G):G:= p.1.1 - p.1.2 + (p.2.1 - p.2.2)
def four (D:Finset G):= (D ×ˢ D) ×ˢ D ×ˢ D
omit [DecidableEq G] in
theorem report_inj (x y:G):Function.Injective (report x y):= by
  rintro ⟨z,a,b⟩ ⟨w,c,d⟩ h
  obtain ⟨e,f⟩:= Prod.mk.inj h
  obtain ⟨ha,hz⟩:= Prod.mk.inj e
  obtain ⟨_,hb⟩:= Prod.mk.inj f
  have ea:a = c:= sub_right_inj.mp ha
  have eb:b = d:= sub_right_inj.mp hb
  subst c d
  have ew:z = w:= sub_left_inj.mp hz
  subst w; rfl
set_option maxHeartbeats 1600000 in
theorem walk_count {R:Finset (G × G)} {x y:G} {t:ℝ} (ht:0 ≤ t)
    (hd:R.image deltaOf ⊆ D)
    (hc : ∀ z ∈ A, t≤((common R B (x,z)).card:ℝ) ∧ t≤((common R B (y,z)).card:ℝ)) :
    A.card*t^2≤((atKey (four D) balance (x-y)).card:ℝ):= by
  let S:= A.sigma fun z=> common R B (x,z) ×ˢ common R B (y,z)
  have hs:A.card*t^2≤(S.card:ℝ):= by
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
    ⟨hd (mem_image_of_mem deltaOf h₁),hd (mem_image_of_mem deltaOf h₂)⟩,mem_product.mpr
    ⟨hd (mem_image_of_mem deltaOf h₄),hd (mem_image_of_mem deltaOf h₃)⟩⟩,?_⟩
  simp only [balance,report]
  abel
set_option maxHeartbeats 1600000 in
theorem extract {R:Finset (G × G)} (hm:0 < M) (hk:10 ≤ K)
    (ha:(A.card:ℝ) ≤ M*K) (hb:(B.card:ℝ) ≤ M*K) (hr:R ⊆ A ×ˢ B)
    (he:M^2/K ≤ R.card) (hd:((R.image deltaOf).card:ℝ) ≤ M*K) :
    ∃ S ⊆ A, M/K^4 ≤ S.card∧((S-S).card:ℝ) ≤ M*K^28:= by
  have hk' : 0 < K:= by linarith
  obtain ⟨U,hu,hu',hc⟩:= neighborhood hm hk ha hb hr he
  obtain ⟨S,hs,h₁,h₂⟩:= core hc (lt_of_lt_of_le (by positivity) hu')
  have hh:M/K^4≤(U.card:ℝ)/2:= by
    apply le_trans _ (div_le_div_of_nonneg_right hu' (by norm_num:(0:ℝ)≤2))
    field_simp; linarith
  refine ⟨S,hs.trans hu,hh.trans h₁,?_⟩
  let D:= R.image deltaOf
  have ht:(S-S).card*(M/K^4*(M/K^10)^2)≤((four D).card:ℝ):= by
    apply count_popular (f:=balance)
    intro d h
    obtain ⟨x,hx,y,hy,rfl⟩:= mem_sub.mp h
    obtain ⟨Z,_,hz,hz'⟩:= h₂ x hx y hy
    exact (mul_le_mul_of_nonneg_right (hh.trans hz) (sq_nonneg _)).trans
      (walk_count (by positivity) Subset.rfl hz')
  apply le_of_mul_le_mul_right _ (show 0 < M/K^4*(M/K^10)^2 by positivity)
  apply ht.trans
  simp only [four,card_product,Nat.cast_mul]
  calc
    _ ≤ M*K*(M*K)*(M*K*(M*K)):= by unfold D; gcongr
    _ = _:= by field_simp
end BSG
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
def Lump (F m:ℝ) (X:Finset Label) :=
  m/F^20000 ≤ X.card∧((X-X).card:ℝ) ≤ m*F^140000
theorem Cluster.lump (ht:Cluster P n Z F m) (q:Quota n b F) (hz:F^400 ≤ Z)
    (hf:Few P n b) (hs:Dense P n b 16) :
    ∃ X ⊆ labels P (Z^100)⁻¹, Lump F m X:= by
  have hm:= one_pos.trans_le ht.min
  have hh:1 ≤ F:= by linarith [ht.wide]
  have hk:10 ≤ F^5000:= (show 10 ≤ F by linarith [ht.wide]).trans
    (le_self_pow₀ hh (by decide))
  have hl:= ht.label_cap.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh (by decide:48≤5000)) hm.le)
  obtain ⟨R,hr,he,h⟩:= ht.diff_graph q hz hf hs
  obtain ⟨S,hs,ha,hd⟩:= BSG.extract hm hk hl hl hr he
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide)) hm.le))
  rw [← pow_mul] at ha hd
  exact ⟨S,hs,ha,hd⟩
def Pieces (P:Finset ℂ) (v F m:ℝ) (I:Finset (Finset Label)) :=
  (∀ X ∈ I, X ⊆ labels P v ∧ Lump F m X) ∧ Set.PairwiseDisjoint (I:Set (Finset Label)) id
theorem maximal_pieces (P:Finset ℂ) (v F m:ℝ) :
    ∃ I, Pieces P v F m I ∧ ∀ J, Pieces P v F m J → J.card ≤ I.card:= by
  let T:= ((labels P v).powerset.powerset).filter (Pieces P v F m)
  have hn:T.Nonempty:= by
    refine ⟨∅,mem_filter.mpr ⟨by simp,?_⟩⟩
    simp [Pieces]
  obtain ⟨I,hI,h⟩:= exists_max_image T Finset.card hn
  exact ⟨I,(mem_filter.mp hI).2,fun J hJ =>
    h J (mem_filter.mpr ⟨mem_powerset.mpr fun _ hx =>
      mem_powerset.mpr (hJ.1 _ hx).1,hJ⟩)⟩
theorem Pieces.small (h:Pieces P (Z^100)⁻¹ F m I) (ht:Cluster P n Z F m) :
    (I.card:ℝ) ≤ F^20048:= by
  have hm:= one_pos.trans_le ht.min
  have hf:= ht.Fpos
  have hs:I.biUnion id ⊆ labels P (Z^100)⁻¹:= by
    intro a ha
    obtain ⟨X,hx,ha⟩:= mem_biUnion.mp ha
    exact (h.1 X hx).1 ha
  have he:= (Nat.cast_le.mpr (card_le_card hs)).trans ht.label_cap
  rw [card_biUnion h.2,Nat.cast_sum] at he
  have hb:= (sum_le_sum fun _ hx=> (h.1 _ hx).2.1).trans he
  rw [sum_const,nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_right _ (show 0 < m/F^20000 by positivity)
  exact hb.trans_eq (by field_simp)
theorem Pieces.insert (h:Pieces P v F m I) (hx:X ⊆ labels P v)
    (hl:Lump F m X) (hd:Disjoint X (I.biUnion id)):Pieces P v F m (insert X I):= by
  constructor
  · intro Y hy
    rcases mem_insert.mp hy with rfl|h'
    · exact ⟨hx,hl⟩
    exact h.1 _ h'
  rw [coe_insert,Set.pairwiseDisjoint_insert]
  exact ⟨h.2,fun Y hy _=> disjoint_left.mpr fun _ hx' hy' =>
    disjoint_left.mp hd hx' (mem_biUnion.mpr ⟨Y,hy,hy'⟩)⟩
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
structure Covered (P:Finset ℂ) (n b:ℕ) (Z F m:ℝ) (I:Finset (Finset Label)):Prop where
  cluster:Cluster P n Z F m
  few:Few P n b
  dense:Dense P n b 16
  cover:labels P (Z^100)⁻¹ ⊆ I.biUnion id
  lumps : ∀ X ∈ I, Lump F m X∧(X.card:ℝ) ≤ m*F^48
  number:(I.card:ℝ) ≤ F^20048
set_option maxHeartbeats 1600000 in
theorem Cluster.cover (ht:Cluster P n Z F m) (q:Quota n b F) (hz:F^400 ≤ Z)
    (hf:Few P n b) (hs:Dense P n b 64) :
    ∃ E ⊆ P, ∃ I, Covered E n b Z F m I:= by
  let v:= (Z^100)⁻¹
  obtain ⟨I,hI,hi⟩:= maximal_pieces P v F m
  let D:= I.biUnion id
  let T:= P.filter fun x=> label v x ∉ D
  let E:= P.filter fun x=> label v x ∈ D
  have hT:Whole v T P:= by
    convert Whole.choose P v (· ∉ D) using 1
    ext; simp [T]
  have he:Whole v E P:= by
    convert Whole.choose P v (· ∈ D) using 1
    ext; simp [E]
  have hh : ¬Dense T n b 16:= by
    intro h
    obtain ⟨X,hx,hl⟩:= (ht.subset hT).lump q hz (hf.sub hT.sub) h
    have hd:Disjoint X D:= by
      apply disjoint_left.mpr
      intro a ha had
      obtain ⟨x,hx,rfl⟩:= mem_image.mp (hx ha)
      exact (mem_filter.mp hx).2 had
    have h₀:X ∉ I:= by
      intro hx'
      have hm:= one_pos.trans_le ht.min
      have hf:= ht.Fpos
      have hp:0 < (X.card:ℝ):= lt_of_lt_of_le (by positivity) hl.1
      obtain ⟨a,ha⟩:= card_pos.mp (Nat.cast_pos.mp hp)
      exact disjoint_left.mp hd ha (mem_biUnion.mpr ⟨X,hx',ha⟩)
    have h₁:= hi _ (hI.insert (hx.trans (image_mono _ hT.sub)) hl hd)
    rw [card_insert_of_notMem h₀] at h₁
    omega
  refine ⟨E,he.sub,I,ht.subset he,hf.sub he.sub,?_,?_,?_,hI.small ht⟩
  · have hc:(E.card:ℝ)+(T.card:ℝ) = P.card:= by
      exact_mod_cast card_filter_add_card_filter_not (s:=P) (fun x=> label v x ∈ D)
    unfold Dense at hh hs ⊢
    push Not at hh
    have he' : (T.card:ℝ) ≤ E.card:= by
      by_contra! hn
      have hw:(P.card:ℝ)≤2*T.card:= by linarith
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) q.pos.le]
    have hw:(P.card:ℝ)≤2*E.card:= by linarith
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) q.pos.le]
  · intro a ha
    obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
    exact (mem_filter.mp hx).2
  · exact fun X hx=> ⟨(hI.1 X hx).2,(Nat.cast_le.mpr (card_le_card
      (hI.1 X hx).1)).trans ht.label_cap⟩
theorem Traffic.cover (ht:Traffic P n Z F) (q:Quota n b F) (hz:F^400 ≤ Z)
    (hf:Few P n b) (hs:Dense P n b 256) :
    ∃ E ⊆ P, ∃ m I, Covered E n b Z F m I:= by
  obtain ⟨m,E,hE,he,hd⟩:= ht.get_cluster hf q hz hs
  obtain ⟨A,ha,I,hI⟩:= he.cover q hz (hf.sub hE) hd
  exact ⟨A,ha.trans hE,m,I,hI⟩
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
-- TwoAngles
set_option maxHeartbeats 1600000 in
theorem Traffic.reach_size (ht:Traffic P n Z F) (hu:F ≤ u) (hZ:u ≤ Z)
    (i:Bool) (g:Motion) :
    Real.sqrt (reach i P (u^10)⁻¹ g).card ≤ n/u^4:= by
  have hf:= ht.Fpos
  have hu₀:= ht.Fpos.trans_le hu
  have hu₁:= (show (1:ℝ)≤100 by norm_num).trans (ht.wide.trans hu)
  have hh:8*F ≤ u^2:= by nlinarith [ht.wide]
  have hh' : 8 ≤ u^10:= by
    apply le_trans _ (pow_le_pow_right₀ hu₁ (show 1≤10 by decide))
    rw [pow_one]; linarith [ht.wide]
  let r:= 8*(u^10)⁻¹
  have hr:0 < r:= by unfold r; positivity
  have hr' : r≤1:= by unfold r; rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]; simpa
  have h₀:(Z^100)⁻¹ ≤ r:= by
    apply le_trans (b:=(u^10)⁻¹)
    · exact one_div_le_one_div_of_le (by positivity) (by
        apply le_trans _ (ht.powbig (show 10≤100 by decide)); gcongr)
        |>.trans_eq (one_div _) |>.trans' (le_of_eq (one_div _).symm)
    · unfold r; linarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ n * ((n:ℝ)*F*r):= by
      apply count_by (f:=Prod.fst) (I:=P) (fun _ hp =>
        (mem_product.mp (mem_filter.mp hp).1).1) (Nat.cast_le.mpr ht.card) (by positivity)
      intro B hB he
      obtain h|⟨p,hp⟩:= B.eq_empty_or_nonempty
      · rw [h,card_empty,Nat.cast_zero]; positivity
      have hi:Set.InjOn Prod.snd (B:Set Segment):= fun _ hx _ hy e =>
        Prod.ext (he _ hx _ hy) e
      have hs:B.image Prod.snd ⊆ disk P (send i g p.1) r:= by
        intro y hy
        obtain ⟨a,ha,rfl⟩:= mem_image.mp hy
        obtain ⟨ha',hf⟩:= mem_filter.mp (hB ha)
        rw [he _ ha _ hp] at hf
        exact mem_filter.mpr ⟨(mem_product.mp ha').2,by rw [norm_sub_rev]; exact hf⟩
      rw [← card_image_iff.mpr hi]
      refine (Nat.cast_le.mpr (card_le_card hs)).trans ((ht.spread _ r h₀).trans ?_)
      apply mul_le_mul_of_nonneg_left _ (by have:= ht.Fpos; positivity)
      simpa using Real.rpow_le_rpow_of_exponent_ge hr hr' (show (1:ℝ)≤1.75 by norm_num)
    _ ≤ _:= by
      unfold r
      calc
        _=((n:ℝ)^2/u^10)*(8*F):= by ring
        _≤((n:ℝ)^2/u^10)*u^2:= by gcongr
        _ = _:= by field_simp
set_option maxHeartbeats 1600000 in
theorem Separated.reach_sum (hG:Separated v G) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hn:P.card ≤ n) (i:Bool)
    (ha:((G.image fun g=> arc v g.u).card:ℝ) ≤ u^2) :
    ∑ g ∈ G, ((reach i P v g).card:ℝ)≤1369*u^2*n^2:= by
  unfold reach
  rw [swap_counts]
  apply le_trans (b:=∑ _ ∈ P ×ˢ P, u^2 * 1369)
  · apply sum_le_sum
    intro p h
    refine count_by (f:=fun g=> arc v g.u)
      (fun g hg=> mem_image_of_mem (fun g:Motion=> arc v g.u) (mem_filter.mp hg).1) ha (by norm_num) ?_
    intro B hB he
    have hs:= hG.mono (hB.trans (filter_subset ..))
    have hi:Set.InjOn (fun g:Motion=> label v g.v) B:= fun _ hx _ hy e =>
      hs.sep hx hy (Prod.ext (he _ hx _ hy) e)
    rw [← card_image_iff.mpr hi]
    exact hs.translations (hp _ (mem_product.mp h).1) he (fun _ hx=> (mem_filter.mp (hB hx)).2)
  · rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
    have hh:(P.card:ℝ) ≤ n:= by exact_mod_cast hn
    calc
      _≤(n:ℝ)*n*(u^2*1369):= by gcongr
      _ = _:= by ring
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
theorem ScaleOK.angle_product (ht:ScaleOK n Z F) (hZ:u ≤ Z) (hu:0 < u) :
    2*(n:ℝ)/((n:ℝ)/Z^96)≤2*(n/u^4):= by
  have hn:= ht.npos
  have hz:= ht.pos
  calc
    _=2*Z^96:= by field_simp
    _ ≤ _:= by
      rw [mul_le_mul_iff_right₀ (by norm_num:(0:ℝ) < 2),le_div_iff₀ (by positivity)]
      exact le_trans (by gcongr:Z^96*u^4 ≤ Z^96*Z^4) (by
        rw [← pow_add]; exact ht.powN (by decide))
theorem ScaleOK.angle_logs (ht:ScaleOK n Z F) (hu:F ≤ u) :
    1 + log (n/u^4) - log (n/Z^96)≤4*L n:= by
  have hz:= ht.pos
  have hn:= ht.npos
  have hu₀:= ht.Fpos.trans_le hu
  have h₁:1 ≤ u:= by linarith [ht.wide]
  have hl:n/u^4 ≤ n:= div_le_self (Nat.cast_nonneg _) (one_le_pow₀ h₁)
  have hm:1≤(n:ℝ)/Z^96:= le_trans (by linarith [ht.min_mass]) ht.good_mass
  have hk:1/2 ≤ L n:= log_scale (by
    simpa using ht.powN (j:=0) (by decide))
  have hl' : log n ≤ L n:= Real.log_le_log hn (show (n:ℝ)≤2*n by linarith)
  linarith [Real.log_le_log (by positivity) hl,Real.log_nonneg hm]
set_option maxHeartbeats 1600000 in
theorem Traffic.angle_band (ht:Traffic P n Z F) (hc:SparseCount C) (hc' : 0 ≤ C)
    (hu:F ≤ u) (hZ:u ≤ Z)
    (hs : ∀ g ∈ G, ‖g.u‖ = 1 ∧ n/Z^96 ≤ mass i P g ∧ mass i P g ≤ n/u^4)
    (hh:h ∈ G) (he : ∀ g ∈ G, tag (u^10)⁻¹ g = tag (u^10)⁻¹ h) :
    ∑ g ∈ G, mass i P g ^ 2 ≤
      128*C*L n*(n/u^4) * ((reach i P (u^10)⁻¹ h).card:ℝ):= by
  have hu₀:= ht.Fpos.trans_le hu
  have hv:0 < (u^10)⁻¹:= by positivity
  let E:= reach i P (u^10)⁻¹ h
  let Q:= E.image (flipX i)
  have hQ:Q ⊆ pool i P ×ˢ pool i P:= cluster_sub i (filter_subset ..)
  have hs' (g) (hg:g ∈ G):pop Q g = mass i P g:= by
    apply cluster_pop (filter_subset ..)
    intro x hx
    have hm:= mem_filter.mp hx
    exact reach_exact hv (hs g hg).1 (hs h hh).1 ht.unit (he g hg) hm.1 hm.2 rfl rfl
  have h₁:= (hs h hh).2.1.trans (hs h hh).2.2
  have hb:= (hc.band hc' hQ (fun g hg=> (hs g hg).1) (ht.min_mass.trans ht.good_mass)
    h₁ (fun g hg=> by rw [hs' g hg]; exact (hs g hg).2)).1
  rw [sum_congr rfl (g:=fun g=> mass i P g ^ 2) (fun g hg=> by rw [hs' g hg])] at hb
  have hq:Q.card = E.card:= card_image_of_injective _ (flip_inj i)
  rw [hq] at hb
  apply hb.trans
  have hl:= log_scale_nonneg n
  have hp:((pool i P).card:ℝ)≤2*n:= by
    exact_mod_cast (pool_size i P).trans (Nat.mul_le_mul_left 2 ht.card)
  have hz:= ht.pos
  have hn:= ht.npos
  have hw:0≤1 + log (n/u^4) - log (n/Z^96):= by
    linarith [Real.log_le_log (by positivity) h₁]
  calc
    _≤8*(C*(n/u^4 + 2*(n/u^4) + n/u^4)*E.card)*(4*L n):= by
      apply mul_le_mul _ (ht.angle_logs hu) hw (by positivity)
      have hsq:Real.sqrt E.card ≤ n/u^4:= ht.reach_size hu hZ i h
      have hh':= ht.angle_product hZ hu₀
      gcongr
      exact le_trans (by gcongr) hh'
    _ = _:= by change _ = _ * (E.card:ℝ); ring
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
set_option maxHeartbeats 1600000 in
theorem Traffic.high_angle (ht:Traffic P n Z F) (q:Quota n b F)
    (hc:SparseCount C) (hc' : 0 ≤ C) (hcb:C ≤ b)
    (hu:F ≤ u) (hZ:u ≤ Z) (hl:log u ≤ b)
    (hs : ∀ g ∈ G, ‖g.u‖ = 1 ∧ n/u^4 ≤ mass i P g) :
    ∑ g ∈ G, mass i P g ^ 2≤160*b^2*n^3:= by
  let E:= P ×ˢ P
  let Q:= E.image (flipX i)
  have hQ:Q ⊆ pool i P ×ˢ pool i P:= cluster_sub i Subset.rfl
  have hs' (g):pop Q g = mass i P g:= cluster_pop Subset.rfl
    (fun _ hx=> mem_product.mpr (mem_filter.mp hx))
  have hu₀:= ht.Fpos.trans_le hu
  have hu₁:1 ≤ u:= by linarith [ht.wide]
  have hn:= ht.npos
  have hz:= ht.pos
  have h₁:n/u^4 ≤ n:= div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hu₁)
  have h₂:2 ≤ n/u^4:= by
    apply (ht.min_mass.trans ht.good_mass).trans
    apply div_le_div_of_nonneg_left hn.le (by positivity)
    exact le_trans (by gcongr) (ht.powbig (show 4≤96 by decide))
  have hp:(P.card:ℝ) ≤ n:= by exact_mod_cast ht.card
  have hb:= (hc.band hc' hQ (fun g hg=> (hs g hg).1) h₂ h₁
    (fun g hg=> by rw [hs']; exact ⟨(hs g hg).2,(mass_ub ..).trans hp⟩)).1
  rw [sum_congr rfl (g:=fun g=> mass i P g ^ 2) (fun g _=> by rw [hs'])] at hb
  apply hb.trans
  have hp' : ((pool i P).card:ℝ)≤2*n:= by
    exact_mod_cast (pool_size i P).trans (Nat.mul_le_mul_left 2 ht.card)
  have hw:0≤1 + log n - log (n/u^4):= by
    linarith [Real.log_le_log (by positivity) h₁]
  have hw' : 1 + log n - log (n/u^4)≤5*b:= by
    rw [log_div hn.ne' (by positivity),log_pow]
    norm_num
    linarith [q.one]
  have hq:(Q.card:ℝ)≤(n:ℝ)^2:= by
    rw [show Q.card = E.card from card_image_of_injective _ (flip_inj i),card_product,Nat.cast_mul,← sq]
    gcongr
  have hsqrt:= Real.sqrt_le_iff.mpr ⟨hn.le,hq⟩
  have hlow:((pool i P).card:ℝ)/(n/u^4)≤2*n:= by
    apply le_trans _ hp'
    exact div_le_self (by positivity) (by linarith)
  calc
    _≤8*((b:ℝ)*(n+2*n+(n:ℝ))*(n:ℝ)^2)*(5*b):= by
      apply mul_le_mul _ hw' hw (by positivity)
      gcongr
    _ = _:= by ring
set_option maxHeartbeats 1600000 in
theorem Traffic.few_angles (ht:Traffic P n Z F) (q:Quota n b F)
    (hu:F ≤ u) (hZ:u ≤ Z) (hl:log u ≤ b)
    (hs : ∀ g ∈ G, ‖g.u‖ = 1 ∧ n/Z^96 ≤ mass i P g)
    (ha:((G.image fun g=> arc (u^10)⁻¹ g.u).card:ℝ) ≤ u^2) :
    ∑ g ∈ G, mass i P g ^ 2≤200000*b^2*n^3:= by
  obtain ⟨C,h₁,hc,hcb,_⟩:= q.sparse
  have hc' : 0 ≤ C:= by linarith
  have hu₀:= ht.Fpos.trans_le hu
  have hn:= ht.npos
  have hb:= q.pos
  rw [← sum_filter_add_sum_filter_not G (fun g=> n/u^4 ≤ mass i P g)]
  apply le_trans (b:=160*b^2*(n:ℝ)^3 + 180000*b^2*(n:ℝ)^3)
  case a =>
    apply add_le_add
    · exact ht.high_angle q hc hc' hcb hu hZ hl
        (fun g hg=> ⟨(hs g (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩)
    let T:= G.filter fun g=> ¬n/u^4 ≤ mass i P g
    let v:= (u^10)⁻¹
    obtain ⟨R,hr,hi,he⟩:= sum_reps T (tag v) (fun g=> mass i P g^2)
    have hR:= hr.trans (filter_subset ..)
    have hsep:Separated v R:= ⟨by unfold v; positivity,fun g h=> (hs g (hR h)).1,hi⟩
    have hm:((R.image fun g=> arc v g.u).card:ℝ) ≤ u^2 :=
      (Nat.cast_le.mpr (card_le_card (image_mono _ hR))).trans ha
    have hl':= log_scale_nonneg n
    rw [he]
    calc
      _ ≤ ∑ h ∈ R, 128*C*L n*(n/u^4)*((reach i P v h).card:ℝ):= by
        apply sum_le_sum
        intro h hh
        refine ht.angle_band hc hc' hu hZ ?_ (mem_filter.mpr ⟨hr hh,rfl⟩) ?_
        · intro g hg
          obtain ⟨hg',hlt⟩:= mem_filter.mp (mem_filter.mp hg).1
          exact ⟨(hs g hg').1,(hs g hg').2,le_of_not_ge hlt⟩
        · exact fun _ hg=> (mem_filter.mp hg).2
      _≤128*C*L n*(n/u^4)*(1369*u^2*n^2):= by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hsep.reach_sum ht.unit ht.card i hm) (by positivity)
      _=175232*C*(L n/u^2)*n^3:= by field_simp; ring
      _≤180000*(b:ℝ)*(b:ℝ)*n^3:= by
        have h₀:1 ≤ u:= by linarith [ht.wide]
        have hw:L n/u^2 ≤ b:= by
          apply le_trans _ q.one
          rw [div_le_iff₀ (by positivity),one_mul]
          exact ht.logs.trans (hu.trans (by nlinarith))
        gcongr; norm_num
      _ = _:= by ring
  linarith only [show 0≤(b:ℝ)^2*n^3 by positivity]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
def matched (P:Finset ℂ) (v:ℝ) (i:Bool) (g:Motion) (X Y:Finset Label) :=
  X.filter fun a=> ∃ x ∈ P, label v x = a ∧ label v (send i g x) ∈ Y
theorem Covered.number_sq (hc:Covered P n b Z F m I) :
    ((I ×ˢ I).card:ℝ) ≤ F^40096:= by
  rw [card_product,Nat.cast_mul,show 40096=20048+20048 by decide,pow_add]
  exact mul_self_le_mul_self (by positivity) hc.number
set_option maxHeartbeats 1600000 in
theorem Covered.assign (hc:Covered P n b Z F m I)
    (hg : ‖g.u‖ = 1) (hb:Big i P n Z F g) :
    ∃ p ∈ I ×ˢ I, m/F^50000≤(matched P (Z^100)⁻¹ i g p.1 p.2).card:= by
  let v:= (Z^100)⁻¹
  let D:= labels (dom i P g) v
  let f:= fun p:Finset Label × Finset Label=> matched P v i g p.1 p.2
  have hf:= hc.cluster.Fpos
  have hm:= one_pos.trans_le hc.cluster.min
  have hd:D⊆(I ×ˢ I).biUnion f:= by
    intro a ha
    obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
    obtain ⟨hx,hy⟩:= mem_filter.mp hx
    obtain ⟨X,hX,ha⟩:= mem_biUnion.mp (hc.cover (mem_image_of_mem _ hx))
    obtain ⟨Y,hY,hb⟩:= mem_biUnion.mp (hc.cover (mem_image_of_mem _ hy))
    exact mem_biUnion.mpr ⟨(X,Y),mem_product.mpr ⟨hX,hY⟩,
      mem_filter.mpr ⟨ha,x,hx,rfl,hb⟩⟩
  have hl:m/F^62≤(D.card:ℝ):= hc.cluster.sites hg hb
  have hd' : D.Nonempty:= card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl))
  obtain ⟨a,ha⟩:= hd'
  obtain ⟨p,hp,-⟩:= mem_biUnion.mp (hd ha)
  refine exists_le_of_sum_le (f:=fun _=> m/F^50000) (g:=fun p=> ((f p).card:ℝ))
    ⟨p,hp⟩ ?_
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum]
  apply le_trans _ (Nat.cast_le.mpr ((card_le_card hd).trans card_biUnion_le))
  apply le_trans _ hl
  apply le_trans (mul_le_mul_of_nonneg_right hc.number_sq (by positivity))
  have h₁:1 ≤ F:= by linarith [hc.cluster.wide]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = m * F^(40096+62):= by rw [pow_add]; ring
    _ ≤ _:= mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) hm.le
set_option maxHeartbeats 1600000 in
theorem Covered.many_angles (hc:Covered P n b Z F m I) (q:Quota n b F) (hz:F^400 ≤ Z)
    (hu:F ≤ u) (hZ:u ≤ Z) (hl:log u ≤ b) :
    ∃ i, ∃ G:Finset Motion, u^2 < ((G.image fun g:Motion=> arc (u^10)⁻¹ g.u).card:ℝ) ∧
      ∀ g ∈ G, ‖g.u‖ = 1 ∧ ∃ p ∈ I ×ˢ I,
        m/F^50000≤(matched P (Z^100)⁻¹ i g p.1 p.2).card:= by
  have hd:(n:ℝ)^2 / b≤((P ×ˢ P).card:ℝ):= by
    rw [card_product,Nat.cast_mul,← sq,div_le_iff₀ q.pos]
    have hs:= hc.dense
    unfold Dense at hs
    nlinarith
  obtain ⟨A,-,ha,hp,hs⟩:= q.both hc.cluster.toTraffic hz hc.few Subset.rfl hd
  obtain ⟨i,B,hb,he,ht⟩:= some_way (fun i z=> Big i P n Z F (move i z))
    (D:=A) (fun z h=> (hp z h).1)
  let G:= B.image (move i)
  have hg (g) (h:g ∈ G) : ‖g.u‖ = 1 ∧ Big i P n Z F g:= by
    obtain ⟨z,hz,rfl⟩:= mem_image.mp h
    exact ⟨unit_move i (ha (hb hz)),he _ hz⟩
  refine ⟨i,G,?_,fun g h=> ⟨(hg g h).1,hc.assign (hg g h).1 (hg g h).2⟩⟩
  by_contra! h
  have hm:= (compare_sum (hb.trans ha) i).trans
    (hc.cluster.few_angles q hu hZ hl (fun g h'=> ⟨(hg g h').1,(hg g h').2.1.le⟩) h)
  have hx:(1000:ℝ)^3≤(b:ℝ)^3:= pow_le_pow_left₀ (by norm_num) q.big _
  have hn:= q.npos
  have hbp:= q.pos
  have h₁:(9000:ℝ) < (b:ℝ)^3:= by linarith
  linarith only [hs,ht,hm,mul_lt_mul_of_pos_right h₁ (by positivity:0 < (b:ℝ)^2*n^3)]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
structure AnglePair (P:Finset ℂ) (Z F m u:ℝ) (X Y:Finset Label) (i:Bool)
    (g h:Motion):Prop where
  left:Lump F m X
  right:Lump F m Y
  first : ‖g.u‖ = 1
  second : ‖h.u‖ = 1
  gaps:(u^10)⁻¹ ≤ ‖g.u-h.u‖ ∧ ‖g.u-h.u‖ ≤ u⁻¹
  hit:m/F^50000≤(matched P (Z^100)⁻¹ i g X Y).card
  hit' : m/F^50000≤(matched P (Z^100)⁻¹ i h X Y).card
set_option maxHeartbeats 1600000 in
theorem Covered.two_angles (hc:Covered P n b Z F m I) (q:Quota n b F)
    (hu:F^50000 ≤ u) (hZ:u ≤ Z) (hl:log u ≤ b) :
    ∃ X Y i g h, AnglePair P Z F m u X Y i g h:= by
  have h₁:= q.oneF
  have hpow {j k:ℕ} (h:j ≤ k):= pow_le_pow_right₀ h₁ h
  have hf:F ≤ u:= by simpa using (hpow (show 1≤50000 by decide)).trans hu
  obtain ⟨i,G,hg,hs⟩:= hc.many_angles q ((hpow (show 400≤50000 by decide)).trans
    (hu.trans hZ)) hf hZ hl
  have hu₀:= q.posF.trans_le hf
  have hunit:= fun g h=> (hs g h).1
  choose! p hp hx using fun g h=> (hs g h).2
  let f:= fun g:Motion=> arc u⁻¹ g.u
  let k:= fun g:Motion=> arc (u^10)⁻¹ g.u
  have ha:((G.image f).card:ℝ)≤16*(2*u)+12:= by
    refine arc_size Motion.u (by positivity) (by positivity) ?_
    intro g hg h hh
    apply (norm_sub_le ..).trans
    rw [hunit _ hg,hunit _ hh,mul_assoc,mul_inv_cancel₀ hu₀.ne']
    norm_num
  by_contra! he
  apply not_le_of_gt hg
  have ht:((G.image k).card:ℝ)≤(16*(2*u)+12) * (F^40096 * (16*1+12)):= by
    apply image_by k ha (by positivity)
    intro B hB h₁
    have hB' : ((B.image p).card:ℝ) ≤ F^40096:= (Nat.cast_le.mpr (card_le_card
      (image_subset_iff.mpr fun g h=> hp g (hB h)))).trans hc.number_sq
    apply image_by k hB' (by norm_num)
    intro D hD h₂
    apply arc_size Motion.u (by positivity) (by norm_num)
    intro g hg' h hh'
    have h₃:= hB (hD hg')
    have h₄:= hB (hD hh')
    have hd:= arc_diam (inv_pos.mpr hu₀) (hunit g h₃) (hunit h h₄)
      (h₁ _ (hD hg') _ (hD hh'))
    rw [one_mul]
    by_contra! h₅
    have h₆:= mem_product.mp (hp g h₃)
    refine he (p g).1 (p g).2 i g h
      ⟨(hc.lumps _ h₆.1).1,(hc.lumps _ h₆.2).1,hunit g h₃,hunit h h₄,
        ⟨h₅.le,hd⟩,hx g h₃,?_⟩
    rw [h₂ _ hg' _ hh']
    exact hx h h₄
  apply ht.trans
  have hF:= hc.cluster.wide
  have hh:1232 * F^40096 ≤ u:= by
    calc
      _ ≤ F^2 * F^40096:= mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _:= by rw [← pow_add]; exact (hpow (by decide)).trans hu
  calc
    _≤(44*u) * (F^40096 * (16*1+12)):= mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = u*(1232*F^40096):= by ring
    _ ≤ _:= by rw [sq]; gcongr
end Erdos89.Spatial
end
end
section
noncomputable section
open Real
namespace Erdos89
-- Cap
structure Cap (x a:ℝ):Prop where
  nonneg:0 ≤ x
  le:x ≤ exp a
namespace Cap
variable {x y a b c:ℝ}
theorem mono (h:Cap x a) (ha:a ≤ b):Cap x b:= ⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
abbrev _root_.pCa:= @Erdos89.Cap.mono
theorem lt (h:Cap x a) (ha:a < b):x < exp b:= h.le.trans_lt (exp_lt_exp.mpr ha)
abbrev _root_.pCc:= @Erdos89.Cap.lt
theorem out (h:Cap x a) (ha:a ≤ b):x ≤ exp b:= (h.mono ha).le
abbrev _root_.pCb:= @Erdos89.Cap.out
theorem unit (x:ℝ):Cap (exp x) x:= ⟨(exp_pos x).le,le_rfl⟩
abbrev _root_.pCe:= @Erdos89.Cap.unit
theorem one:Cap 1 0:= ⟨zero_le_one,by simp⟩
abbrev _root_.pCd:= @Erdos89.Cap.one
theorem small (hx:0 ≤ x) (hx' : x≤10^24):Cap x 100:= by
  refine ⟨hx,hx'.trans ?_⟩
  calc
    (10:ℝ)^24≤2^100:= by norm_num
    _ ≤ exp 1 ^ 100:= pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9]) _
    _ = exp 100:= by rw [← Real.exp_nat_mul];norm_num
abbrev _root_.pCm:= @Erdos89.Cap.small
theorem mul (hx:Cap x a) (hy:Cap y b):Cap (x*y) (a+b) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg, (mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
    (exp_add _ _).symm⟩
abbrev _root_.pCj:= @Erdos89.Cap.mul
theorem pow (hx:Cap x a) (n:ℕ):Cap (x^n) (n*a) :=
  ⟨pow_nonneg hx.nonneg _, (pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
abbrev _root_.pCi:= @Erdos89.Cap.pow
theorem neg (a:ℝ):Cap (exp a)⁻¹ (-a):= by rw [← exp_neg];exact unit _
abbrev _root_.pCf:= @Erdos89.Cap.neg
theorem div (hx:Cap x a) (b:ℝ):Cap (x / exp b) (a-b):= by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul (neg b)
abbrev _root_.pCg:= @Erdos89.Cap.div
theorem div_pow (hx:Cap x a) (b:ℝ) (n:ℕ):Cap (x / exp b ^ n) (a-n*b):= by
  rw [← Real.exp_nat_mul]
  exact hx.div _
abbrev _root_.pCh:= @Erdos89.Cap.div_pow
theorem sqrt (hx:Cap x a):Cap (√x) (a/2) :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
abbrev _root_.pCk:= @Erdos89.Cap.sqrt
theorem add (hx:Cap x a) (hy:Cap y b):Cap (x+y) (max a b+1):= by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  apply (add_le_add (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
  rw [← mul_two,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
abbrev _root_.pCl:= @Erdos89.Cap.add
theorem ceil (hx:Cap x a) (ha:0 ≤ a):Cap (⌈x⌉₊:ℝ) (a+1):= by
  have h:= hx.add one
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
variable {α V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S:Finset α} {f:α → V} {R r:ℝ}
-- Volumetric
set_option maxHeartbeats 1600000 in
theorem packing (hr:0 < r) (hrR:r ≤ R)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ R)
    (hs:(↑S:Set α).Pairwise (fun i j=> r ≤ dist (f i) (f j))) :
    (S.card:ℝ)≤(6*R/r)^finrank ℝ V:= by
  let:= FiniteDimensional.proper ℝ V
  let:MeasurableSpace V:= borel V
  let:BorelSpace V:= ⟨rfl⟩
  let μ:Measure V:= Measure.addHaar
  let B:= fun i=> closedBall (f i) (r/3)
  have hd:(↑S:Set α).PairwiseDisjoint B:= by
    intro i hi j hj hn
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have h₃:= mem_closedBall.mp h₁
    have h₄:= mem_closedBall.mp h₂
    linarith [dist_triangle_left (f i) (f j) x,dist_comm x (f i),dist_comm x (f j),
      hs hi hj hn]
  have hc:(⋃ i ∈ S, B i) ⊆ closedBall 0 (2*R):= by
    apply Set.iUnion₂_subset
    intro i hi
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    linarith [hf i hi]
  have h:= measureReal_mono (μ:=μ) hc (isCompact_closedBall _ _).measure_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _=> measurableSet_closedBall)
      (fun _ _=> (isCompact_closedBall _ _).measure_lt_top.ne)] at h
  have hR:= hr.trans_le hrR
  simp only [B, Measure.addHaar_real_closedBall μ _ (show 0 ≤ r/3 by positivity),
    Measure.addHaar_real_closedBall μ _ (show 0≤2*R by positivity),sum_const,nsmul_eq_mul] at h
  have hp:0 < μ.real (ball 0 1):= by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne'
      ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  rw [← mul_assoc] at h
  have ht:= le_of_mul_le_mul_right h hp
  rw [show 6*R/r=2*R/(r/3) by ring,div_pow,le_div_iff₀ (by positivity)]
  exact ht
set_option maxHeartbeats 1600000 in
theorem finite_net [DecidableEq α] {X:Type*} [PseudoMetricSpace X] (S:Finset α)
    (f:α → X) (hr:0 < r) :
    ∃ B ⊆ S, (↑B:Set α).Pairwise (fun i j=> r ≤ dist (f i) (f j)) ∧
      ∀ i ∈ S, ∃ j ∈ B, dist (f i) (f j) < r:= by
  let D:= fun i j=> r ≤ dist (f i) (f j)
  let E:= S.powerset.filter fun B:Finset α=> (↑B:Set α).Pairwise D
  have h₀:E.Nonempty:= ⟨∅,by simp [E]⟩
  obtain ⟨B,hB,hmax⟩:= exists_max_image E card h₀
  obtain ⟨hB,hD⟩:= mem_filter.mp hB
  have hb:= mem_powerset.mp hB
  refine ⟨B,hb,hD,?_⟩
  intro i hi
  by_contra! hn
  have he:i ∉ B:= fun h=> hr.not_ge ((hn i h).trans_eq (dist_self _))
  have hi' : insert i B ∈ E:= by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hi hb),?_⟩
    have:Std.Symm D:= ⟨fun a b ha=> by unfold D at ha ⊢; rwa [dist_comm]⟩
    rw [coe_insert,Set.pairwise_insert_of_symm]
    exact ⟨hD,fun j hj _=> hn j hj⟩
  have hlt:= hmax _ hi'
  rw [card_insert_of_notMem he] at hlt
  omega
theorem volume_bound [DecidableEq α] (S:Finset α) (f:α → V) {m:ℕ}
    (hr:0 < r) (hrR:r ≤ R) (hf : ∀ i ∈ S, ‖f i‖ ≤ R)
    (hm : ∀ j ∈ S, (S.filter fun i=> dist (f i) (f j) < r).card ≤ m) :
    (S.card:ℝ)≤(6*R/r)^finrank ℝ V * m:= by
  obtain ⟨B,hb,hsep,hcov⟩:= finite_net S f hr
  let F:= fun j=> S.filter fun i=> dist (f i) (f j) < r
  have hs:S ⊆ B.biUnion F:= by
    intro i hi
    obtain ⟨j,hj,h⟩:= hcov i hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,h⟩⟩
  have h₀:= (card_le_card hs).trans (card_biUnion_le_card_mul B F m (fun j h=> hm j (hb h)))
  have h₁:= Nat.cast_le (α:=ℝ) |>.mpr h₀
  rw [Nat.cast_mul] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right
    (packing hr hrR (fun i h=> hf i (hb h)) hsep) (Nat.cast_nonneg _))
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
open Module
variable {G V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A:Finset G} {f:G → V}
-- ShortBasis
def space (f:G → V) (A:Finset G) :=
  Submodule.span ℝ (f '' (↑A:Set G))
omit [FiniteDimensional ℝ V] in
theorem mem_space (f:G → V) {a:G} (ha:a ∈ A):f a ∈ space f A :=
  Submodule.subset_span ⟨a,ha,rfl⟩
omit [FiniteDimensional ℝ V] in
theorem space_mono (f:G → V) {B:Finset G} (h:A ⊆ B) :
    space f A ≤ space f B :=
  Submodule.span_mono (Set.image_mono h)
omit [FiniteDimensional ℝ V] in
theorem space_le {W:Submodule ℝ V} (h : ∀ a ∈ A, f a ∈ W):space f A ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨a,ha,rfl⟩; exact h _ ha)
variable [DecidableEq G]
omit [FiniteDimensional ℝ V] in
theorem space_insert (f:G → V) (A:Finset G) (a:G) :
    space f (insert a A) = space f A ⊔ ℝ ∙ f a:= by
  unfold space
  rw [coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]
set_option maxHeartbeats 1600000 in
theorem step_basis (h:0 < finrank ℝ (space f A)) :
    ∃ v ∈ A, ∃ B ⊆ A, f v ∉ space f B ∧
      finrank ℝ (space f B) + 1 = finrank ℝ (space f A) ∧
      (∀ a ∈ B, ‖f a‖ ≤ ‖f v‖) ∧
      ∀ x ∈ A, ‖f x‖ < ‖f v‖ → f x ∈ space f B:= by
  let E:= A.powerset.filter fun B=> space f B = space f A
  let g:= fun x=> 1 + ‖f x‖
  obtain ⟨S,hS,hmin⟩:= exists_min_image E (fun B=> ∑ a ∈ B, g a)
    (show E.Nonempty from ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),rfl⟩⟩)
  obtain ⟨hs,he⟩:= mem_filter.mp hS
  have hs':= mem_powerset.mp hs
  have hn:S.Nonempty:= by
    by_contra! h'
    rw [← he,h'] at h
    rw [space, Finset.coe_empty,Set.image_empty,Submodule.span_empty,finrank_bot] at h
    omega
  obtain ⟨v,hv,hmax⟩:= exists_max_image S (fun a=> ‖f a‖) hn
  let B:= S.erase v
  have hb:B ⊆ A:= (erase_subset _ _).trans hs'
  have hS:space f B ⊔ ℝ ∙ f v = space f A:= by
    rw [← space_insert, show insert v B = S from insert_erase hv,he]
  have hsum : ∑ i ∈ S, g i = g v + ∑ i ∈ B, g i:= (add_sum_erase _ _ hv).symm
  have hv' : f v ∉ space f B:= by
    intro ht
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)] at hS
    have e:= hmin B (mem_filter.mpr ⟨mem_powerset.mpr hb,hS⟩)
    rw [hsum] at e
    have hg:0 < g v:= by unfold g; positivity
    linarith
  have hr:finrank ℝ (space f B)+1 = finrank ℝ (space f A):= by
    rw [← hS,Submodule.finrank_sup_span_singleton hv']
  refine ⟨v,hs' hv,B,hb,hv',hr,fun a ha=> hmax _ (mem_erase.mp ha).2,?_⟩
  intro x hx hlt
  by_contra ht
  have hxb:x ∉ B:= fun hx=> ht (mem_space f hx)
  have hx' : insert x B ⊆ A:= insert_subset hx hb
  have he' : space f (insert x B) = space f A:= by
    apply Submodule.eq_of_le_of_finrank_le (space_mono f hx')
    rw [space_insert,Submodule.finrank_sup_span_singleton ht,hr]
  have hcmp:= hmin (insert x B) (mem_filter.mpr ⟨mem_powerset.mpr hx',he'⟩)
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
variable {G V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A:Finset G} {f:G → V}
variable [AddCommGroup G] [DecidableEq G] {R r:ℝ}
-- Phase
structure Phase (f:G → V):Prop where
  zero:f 0=0
  norm : ∀ x, ‖f x‖ ≤ 4
  add : ∀ a b, ‖f a + f b‖ ≤ 1 → f (a+b) = f a + f b
  sub : ∀ a b, ‖f a - f b‖ ≤ 1 → f (a-b) = f a - f b
theorem cluster (hr:0 < r) (hrR:r ≤ R)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R) {B:Finset G}
    (hB : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < r → a-b ∈ B) :
    (A.card:ℝ)≤(6*R/r)^finrank ℝ (space f A) * B.card:= by
  let F:G → space f A:= fun a=> if h:a ∈ A then ⟨f a,mem_space f h⟩ else 0
  have he (a) (h:a ∈ A):(F a:V) = f a:= by simp [F,h]
  apply volume_bound A F hr hrR
  · intro a ha
    change ‖(F a:V)‖ ≤ R
    rw [he a ha]
    exact hA a ha
  intro b hb
  apply card_le_card_of_injOn (fun a=> a-b)
  · intro a ha
    obtain ⟨ha',hd⟩:= mem_filter.mp ha
    have heq : ‖f a - f b‖ < r:= by
      rw [← he a ha',← he b hb,← dist_eq_norm]
      exact hd
    exact hB a b ha' hb heq
  exact fun _ _ _ _ e=> sub_left_inj.mp e
variable [Fintype G]
def smallBall (f:G → V) (r:ℝ):Finset G:= univ.filter fun x=> ‖f x‖ ≤ r
theorem Phase.first (hf:Phase f) :
    (Fintype.card G:ℝ)≤24^finrank ℝ V * (smallBall f 1).card:= by
  have h:(Fintype.card G:ℝ)≤(6*4/1:ℝ)^finrank ℝ V * (smallBall f 1).card:= by
    rw [← card_univ]
    apply volume_bound univ f (by norm_num) (by norm_num) (fun a _=> hf.norm a)
    intro b _
    apply card_le_card_of_injOn (fun a=> a-b)
    · intro a ha
      have he:= (mem_filter.mp ha).2
      rw [dist_eq_norm] at he
      exact mem_filter.mpr ⟨mem_univ _,by rw [hf.sub a b he.le]; exact he.le⟩
    exact fun _ _ _ _ e=> sub_left_inj.mp e
  norm_num at h
  exact h
omit [Fintype G] in
set_option maxHeartbeats 1600000 in
theorem Phase.step (hf:Phase f) (h:0 < finrank ℝ (space f A)) (hR:R≤1)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R)
    (hc : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < R → a-b ∈ A) :
    ∃ v ∈ A, ∃ B ⊆ A, 0 < ‖f v‖ ∧ f v ∉ space f B ∧
      finrank ℝ (space f B) + 1 = finrank ℝ (space f A) ∧
      (∀ a ∈ B, ‖f a‖ ≤ ‖f v‖) ∧
      (∀ a b, a ∈ B → b ∈ B → ‖f a - f b‖ < ‖f v‖ → a-b ∈ B) ∧
      (A.card:ℝ)≤(6*R/‖f v‖)^finrank ℝ (space f A) * B.card:= by
  obtain ⟨v,hv,S,hs,hn,he,hm,hh⟩:= step_basis h
  have hp:= norm_pos_iff.mpr (show f v≠0 from fun h=> hn (h.symm ▸ (space f S).zero_mem))
  have hr:= hA v hv
  let B:= A.filter fun i=> ‖f i‖ ≤ ‖f v‖ ∧ f i ∈ space f S
  have hb:B ⊆ A:= filter_subset _ _
  have hsp:space f B = space f S:= by
    apply le_antisymm
    · exact space_le (fun a ha=> (mem_filter.mp ha).2.2)
    apply space_mono
    exact fun i hi=> mem_filter.mpr ⟨hs hi,hm _ hi,mem_space f hi⟩
  have hmem (a b) (ha:a ∈ A) (hd:b ∈ A) (hab : ‖f a - f b‖ < ‖f v‖) :
      a-b ∈ B:= by
    have hx:= hc a b ha hd (hab.trans_le hr)
    have hy : ‖f (a-b)‖ < ‖f v‖:= by
      rw [hf.sub _ _ (hab.le.trans (hr.trans hR))]
      exact hab
    exact mem_filter.mpr ⟨hx,hy.le,hh _ hx hy⟩
  refine ⟨v,hv,B,hb,hp,by rw [hsp]; exact hn,by rw [hsp]; exact he,
    fun _ ha=> (mem_filter.mp ha).2.1,fun a b ha hb'=> hmem a b (hb ha) (hb hb'),?_⟩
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
variable {G V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A:Finset G} {f:G → V}
variable [AddCommGroup G] [DecidableEq G]
-- Progression
def interval (m:ℕ):= Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem interval_card (m:ℕ):(interval m).card=2*m+1:= by
  rw [interval,Int.card_Icc]
  omega
theorem interval_abs {m:ℕ} {i:ℤ} (hi:i ∈ interval m) : |(i:ℝ)| ≤ m:= by
  have h:= mem_Icc.mp hi
  exact_mod_cast (abs_le.mpr h : |i| ≤ (m:ℤ))
def extend (B:Finset G) (v:G) (m:ℕ) :=
  (interval m ×ˢ B).image fun p=> p.1 • v + p.2
theorem mem_extend {B:Finset G} {v x:G} {m:ℕ} :
    x ∈ extend B v m ↔ ∃ i ∈ interval m, ∃ b ∈ B, i • v + b = x:= by
  simp only [extend,mem_image,Prod.exists,mem_product]
  grind
inductive Boxed:ℕ → Finset G → Prop where
  | base {B:Finset G} (h₀:0 ∈ B) (hB : ∀ a ∈ B, ∀ b ∈ B, a-b ∈ B):Boxed 0 B
  | step {k:ℕ} {B:Finset G} (v:G) (m:ℕ) (h:Boxed k B)
      (he:(extend B v m).card=(2*m+1)*B.card):Boxed (k+1) (extend B v m)
theorem Boxed.zero_mem {B:Finset G} {k:ℕ} (h:Boxed k B):0 ∈ B:= by
  induction h with
  | base h _=> exact h
  | step v m _ _ ih=> exact mem_extend.mpr ⟨0,by simp [interval],0,ih,by simp⟩
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.nat (hf:Phase f) (v:G) (n:ℕ) (h:(n:ℝ)*‖f v‖ ≤ 1) :
    f (n • v) = n • f v:= by
  induction n with
  | zero=> simp [hf.zero]
  | succ n ih =>
    have h' : (n:ℝ) * ‖f v‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (norm_nonneg _)).trans h
    rw [succ_nsmul, hf.add, ih h',succ_nsmul]
    rw [ih h',← succ_nsmul]
    exact norm_nsmul_le.trans h
omit [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.int (hf:Phase f) (v:G) (n:ℤ) (h : |(n:ℝ)| *‖f v‖ ≤ 1) :
    f (n • v)=(n:ℝ) • f v:= by
  rw [Int.cast_smul_eq_zsmul]
  obtain ⟨k,rfl|rfl⟩:= Int.eq_nat_or_neg n
  · rw [natCast_zsmul,natCast_zsmul]
    exact hf.nat v _ (by simpa using h)
  have h' : (k:ℝ)*‖f v‖ ≤ 1:= by simpa using h
  rw [neg_smul,natCast_zsmul,neg_smul,natCast_zsmul,← zero_sub,hf.sub]
  · rw [hf.zero,hf.nat v _ h',zero_sub]
  rw [hf.zero,hf.nat v _ h',zero_sub,norm_neg]
  exact norm_nsmul_le.trans h'
omit [FiniteDimensional ℝ V] [DecidableEq G] in
theorem Phase.inject {v:G} {W:Submodule ℝ V} (hn:f v ∉ W)
    {a b:G} (ha:f a ∈ W) (hb:f b ∈ W)
    {i j:ℤ} (h:i • v + a = j • v + b)
    (he:(i:ℝ) • f v + f a=(j:ℝ) • f v + f b):(i,a)=(j,b):= by
  have he' : (i:ℝ) = j:= by
    by_contra hi
    have hu:((i:ℝ) - (j:ℝ)) • f v = f b - f a:= by
      rw [sub_smul,sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm] using he
    exact hn ((W.smul_mem_iff (sub_ne_zero.mpr hi)).mp (hu.symm ▸ W.sub_mem hb ha))
  have hi:i = j:= by exact_mod_cast he'
  subst i
  rw [add_left_cancel h]
omit [FiniteDimensional ℝ V] in
set_option maxHeartbeats 1600000 in
theorem Phase.extend_card (hf:Phase f) {B:Finset G} {W:Submodule ℝ V}
    {v:G} {δ:ℝ} {m k:ℕ} (hn:f v ∉ W)
    (hp:(k+1:ℝ)*δ≤1) (hδ:0 ≤ δ) (hm:m*‖f v‖ ≤ δ)
    (hb : ∀ b ∈ B, f b ∈ W ∧ ‖f b‖ ≤ k*δ) :
    (extend B v m).card=(2*m+1)*B.card ∧
      ∀ z ∈ extend B v m, ‖f z‖ ≤ (k+1:ℝ)*δ ∧ f z ∈ W ⊔ ℝ ∙ f v:= by
  have he {i:ℤ} {b:G} (hi:i ∈ interval m) (hx:b ∈ B) :
      f (i • v+b)=(i:ℝ) • f v + f b ∧ ‖(i:ℝ) • f v + f b‖ ≤ (k+1:ℝ)*δ:= by
    have h₁:= (mul_le_mul_of_nonneg_right (interval_abs hi) (norm_nonneg _)).trans hm
    have h₂ : ‖(i:ℝ) • f v + f b‖ ≤ (k+1:ℝ)*δ:= by
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      linarith [(hb b hx).2]
    have h₃:= hf.int v i (h₁.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k]))
    exact ⟨(hf.add _ _ (by rw [h₃]; exact h₂.trans hp)).trans (by rw [h₃]),h₂⟩
  constructor
  · unfold extend
    rw [← interval_card,← card_product,card_image_iff]
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb' e
    obtain ⟨hi,hx⟩:= mem_product.mp ha
    obtain ⟨hj,hy⟩:= mem_product.mp hb'
    exact Phase.inject hn (hb a hx).1 (hb b hy).1 e
      ((he hi hx).1.symm.trans ((congrArg f e).trans (he hj hy).1))
  intro z hz
  obtain ⟨i,hi,b,hx,rfl⟩:= mem_extend.mp hz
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
variable {G V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A:Finset G} {f:G → V}
variable [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {δ R:ℝ}
-- Successive
theorem radius_product {s q:ℝ} (hs:0 < s) (hR:0 < R) (hd:0 < δ)
    (hq:δ/s ≤ q) (k:ℕ) :
    (6*R/s)^(k+1) * (6^(k^2)*(s/δ)^k) ≤
      (6:ℝ)^((k+1)^2)*(R/δ)^(k+1)*q:= by
  have hh:(6:ℝ)^(k+1+k^2)≤6^((k+1)^2) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith)
  calc
    _=6^(k+1+k^2)*(R/δ)^(k+1)*(δ/s):= by
      rw [pow_add _ (k+1),div_pow,mul_pow,div_pow,div_pow]
      simp only [pow_succ]
      field_simp
    _ ≤ _:= by gcongr
set_option maxHeartbeats 1600000 in
theorem Phase.box_aux (hf:Phase f) (hd:0 < δ)
    (hR:0 < R) (hu:R≤1)
    (hA : ∀ i ∈ A, ‖f i‖ ≤ R)
    (hc : ∀ a b, a ∈ A → b ∈ A → ‖f a - f b‖ < R → a-b ∈ A)
    (k:ℕ) (hr:finrank ℝ (space f A) = k) (hk:(k:ℝ)*δ≤1) :
    ∃ B:Finset G, Boxed k B ∧
      (∀ b ∈ B, f b ∈ space f A ∧ ‖f b‖ ≤ (k:ℝ)*δ) ∧
      (A.card:ℝ)≤6^(k^2)*(R/δ)^k * B.card:= by
  induction k generalizing A R with
  | zero =>
    let B:= univ.filter fun x=> f x=0
    have hb:Boxed 0 B:= by
      refine .base (mem_filter.mpr ⟨mem_univ _,hf.zero⟩) ?_
      intro x hx y hy
      have h₀:= (mem_filter.mp hx).2
      have h₁:= (mem_filter.mp hy).2
      apply mem_filter.mpr
      exact ⟨mem_univ _,by rw [hf.sub,h₀,h₁,sub_zero]; simp [h₀,h₁]⟩
    have hs:A ⊆ B:= by
      intro a ha
      have h:= mem_space f ha
      rw [Submodule.finrank_eq_zero.mp hr,Submodule.mem_bot] at h
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    refine ⟨B,hb,?_,?_⟩
    · intro b hb
      simp [(mem_filter.mp hb).2]
    simpa using (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs))
  | succ k ih =>
    obtain ⟨v,hv,S,hs,hp,hn,he,hs',hc',hm⟩ :=
      hf.step (by rw [hr]; omega) hu hA hc
    have hs'' : finrank ℝ (space f S) = k:= by omega
    rw [Nat.cast_succ] at hk
    obtain ⟨B,hB,hb,hl⟩:= ih hp ((hA v hv).trans hu) hs' hc' hs'' (by linarith)
    let m:= ⌊δ / ‖f v‖⌋₊
    have hm' : (m:ℝ) * ‖f v‖ ≤ δ:= (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
    obtain ⟨he',hx⟩:= hf.extend_card hn hk hd.le hm' hb
    refine ⟨extend B v m,.step v m hB he',?_,?_⟩
    · intro z hz
      rw [Nat.cast_succ]
      refine ⟨?_,(hx _ hz).1⟩
      have hh:space f S ⊔ ℝ ∙ f v ≤ space f A :=
        sup_le (space_mono f hs) ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_space f hv))
      exact hh (hx z hz).2
    rw [hr] at hm
    apply hm.trans
    rw [he',Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    apply (mul_le_mul_of_nonneg_left hl (by positivity:0≤(6*R/‖f v‖)^(k+1))).trans
    have hh:δ/‖f v‖ ≤ 2*(m:ℝ)+1:= by
      have hi:δ/‖f v‖ < m+1:= Nat.lt_floor_add_one _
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
variable {α:Type*} [Fintype α] {f:α → ℝ} {t:ℝ}
-- Sampling
theorem word_product {R:Type*} [CommSemiring R] (p:α → R) (k:ℕ) :
    ∑ w:Fin k → α, ∏ i, p (w i)=(∑ a, p a)^k:= by
  simpa using (Fintype.prod_sum (κ:= fun _:Fin k=> α) (fun _ x=> p x)).symm
theorem exp_moment (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a=0)
    (ht:0 ≤ t) (hu:t≤1) :
    ∑ a, Real.exp (t * f a) ≤ Fintype.card α * Real.exp (t^2):= by
  have h (a:α):Real.exp (t * f a) ≤ Real.exp (t^2) + t*f a:= by
    have ha : |t*f a| ≤ t:= by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht (hf a)
    have hh:= le_abs_self (Real.exp (t*f a) - 1 - t*f a)
    have he:= Real.abs_exp_sub_one_sub_id_le (ha.trans hu)
    have h₂:= pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at h₂
    linarith [Real.add_one_le_exp (t^2)]
  apply (sum_le_sum (s:=univ) (fun a _=> h a)).trans_eq
  simp [sum_add_distrib,← mul_sum,hs]
def highWords (f:α → ℝ) (k:ℕ) (t:ℝ) :=
  univ.filter fun w:Fin k → α=> (k:ℝ) * t ≤ ∑ i, f (w i)
set_option maxHeartbeats 1600000 in
theorem highWords_bound (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a=0)
    (ht:0 ≤ t) (hu:t≤1) (k:ℕ) :
    ((highWords f k t).card:ℝ)≤(Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4):= by
  let u:= t / 2
  have h₀:0 ≤ u:= by unfold u; positivity
  have hm:= exp_moment hf hs h₀ (by unfold u; linarith)
  have h₁ (w:Fin k → α) (hw:w ∈ highWords f k t) :
      Real.exp (u*(k*t)) ≤ ∏ i, Real.exp (u*f (w i)):= by
    rw [← Real.exp_sum,← mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2 h₀)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (u*(k*t)))
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum h₁).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _=> prod_nonneg
    (fun _ _=> (Real.exp_pos _).le))).trans
  rw [word_product (fun a=> Real.exp (u*f a))]
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _=> (Real.exp_pos _).le) hm k).trans_eq
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  unfold u
  ring_nf
def outliers (f:α → ℝ) (k:ℕ) (t:ℝ) :=
  univ.filter fun w:Fin k → α=> (k:ℝ) * t < |∑ i, f (w i)|
theorem outliers_bound (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a=0)
    (ht:0 ≤ t) (hu:t≤1) (k:ℕ) :
    ((outliers f k t).card:ℝ)≤2 * ((Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4)):= by
  have h:outliers f k t ⊆ highWords f k t ∪ highWords (-f) k t:= by
    intro w hw
    have hh:= (mem_filter.mp hw).2
    simp only [mem_union,highWords,mem_filter,mem_univ,true_and,Pi.neg_apply,sum_neg_distrib]
    rcases lt_abs.mp hh with h|h
    · exact Or.inl h.le
    exact Or.inr (by linarith)
  have he:= Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h).trans (card_union_le _ _))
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
variable {α β:Type*} [Fintype α] [Fintype β] {t m:ℝ} {k:ℕ}
-- Empirical
def err (f:β → α → ℝ) (w:Fin k → α) (x:β):ℝ:= ∑ i, f x (w i)
def badArgs (f:β → α → ℝ) (t:ℝ) (w:Fin k → α):Finset β :=
  univ.filter fun x=> k*t < |err f w x|
def accurate (f:β → α → ℝ) (k:ℕ) (t m:ℝ):Finset (Fin k → α) :=
  univ.filter fun w=> ((badArgs f t w).card:ℝ) ≤ t*m
variable {f:β → α → ℝ}
theorem badArgs_sum (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a=0)
    (ht:0 ≤ t) (hu:t≤1) (k:ℕ) :
    ∑ w:Fin k → α, ((badArgs f t w).card:ℝ) ≤
      Fintype.card β * (2 * ((Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4))):= by
  unfold badArgs
  simp_rw [← sum_boole]
  rw [sum_comm]
  conv_rhs=> rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  exact outliers_bound (hf x) (hs x) ht hu k
set_option maxHeartbeats 1600000 in
theorem accurate_card (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a=0)
    (ht:0 < t) (hu:t≤1) (hm:0 < m)
    (h:4 * Fintype.card β * Real.exp (-(k:ℝ)*t^2/4) ≤ t*m) :
    Fintype.card α ^ k≤2 * (accurate f k t m).card:= by
  let S:= univ \ accurate f k t m
  have h₁:(S.card:ℝ) * (t*m) ≤ ∑ w:Fin k → α, ((badArgs f t w).card:ℝ):= by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=> Nat.cast_nonneg _))
    apply sum_le_sum
    intro w hw
    exact le_of_not_ge fun h'=> (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have he:= h₁.trans (badArgs_sum hf hs ht.le hu k)
  have hp:= mul_le_mul_of_nonneg_right h (show 0≤(Fintype.card α:ℝ)^k by positivity)
  have h₂:2*S.card ≤ Fintype.card α ^ k:= by
    suffices (2:ℝ)*S.card≤(Fintype.card α:ℝ)^k by exact_mod_cast this
    apply le_of_mul_le_mul_left _ (show 0 < t*m by positivity)
    linarith
  have h₃:S.card + (accurate f k t m).card = Fintype.card α ^ k:= by
    rw [show S = univ \ accurate f k t m by rfl,
      card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_fin]
  omega
set_option maxHeartbeats 1600000 in
theorem accurate_error (hf : ∀ x a, |f x a| ≤ 1) (ht:0 ≤ t)
    {w:Fin k → α} (hw:w ∈ accurate f k t m)
    {S:Finset β} (hS:(S.card:ℝ) = m) :
    |∑ x ∈ S, err f w x| ≤ 2*k*t*m:= by
  have hba:= (mem_filter.mp hw).2
  have he (x:β) : |err f w x| ≤ (k:ℝ)*t + (if x ∈ badArgs f t w then (k:ℝ) else 0):= by
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_card_nsmul univ (fun i=> |f x (w i)|) 1 (fun _ _=> hf _ _)
    · rename_i h
      rw [add_zero]
      exact le_of_not_gt fun hx=> h (mem_filter.mpr ⟨mem_univ _,hx⟩)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _=> he x)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hS,← sum_filter,sum_const,nsmul_eq_mul]
  have hle:S.filter (fun x=> x ∈ badArgs f t w) ⊆ badArgs f t w:= fun _ h=> (mem_filter.mp h).2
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
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
-- WordShifts
theorem large_fiber {α β:Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (S:Finset α) (f:α → β) :
    ∃ y, S.card≤(S.filter (fun x=> f x = y)).card * Fintype.card β:= by
  obtain ⟨y,_,hy⟩:= exists_max_image univ (fun y=> (S.filter fun x=> f x = y).card) univ_nonempty
  refine ⟨y,?_⟩
  rw [← card_univ]
  exact card_le_mul_card_image_of_maps_to (f:=f) (fun _ _=> mem_univ _) _ hy
set_option maxHeartbeats 1600000 in
theorem shifts_of_words (W:Finset (Fin k → A)) (hW:W.Nonempty) :
    ∃ (v:Fin k → A) (_:v ∈ W) (T:Finset G),
      W.card * Fintype.card G ≤ T.card * Fintype.card G ^ k ∧
      ∀ u ∈ T, ∃ w ∈ W, ∀ i, (w i:G)=(v i:G) + u:= by
  let f:= fun z:(Fin k → A) × G=> fun i=> (z.1 i:G) + z.2
  let S:= W ×ˢ (univ:Finset G)
  obtain ⟨y,hy⟩:= large_fiber S f
  let B:= S.filter fun z=> f z = y
  have he:W.card * Fintype.card G ≤ B.card * Fintype.card G ^ k:= by
    simpa only [B,S,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hy
  have hp:= card_pos.mpr hW
  obtain ⟨⟨v,t⟩,hv⟩:= card_pos.mp
    (Nat.pos_of_mul_pos_right ((show 0 < W.card * Fintype.card G by positivity).trans_le he))
  obtain ⟨hv,ht⟩:= mem_filter.mp hv
  let d:= fun z:(Fin k → A) × G=> t - z.2
  have hinj:Set.InjOn d (↑B:Set ((Fin k → A) × G)):= by
    rintro ⟨w,u⟩ hw ⟨w',u'⟩ hw' h
    have heq:u = u':= sub_right_inj.mp h
    subst u'
    refine Prod.ext ?_ rfl
    change w = w'
    funext i
    apply Subtype.ext
    have e:= (mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm
    exact add_right_cancel (congrFun e i)
  refine ⟨v,(mem_product.mp hv).1,B.image d,by rw [card_image_iff.mpr hinj]; exact he,?_⟩
  intro u hu
  obtain ⟨⟨w,s⟩,hw,rfl⟩:= mem_image.mp hu
  obtain ⟨hw,hs⟩:= mem_filter.mp hw
  refine ⟨w,(mem_product.mp hw).1,?_⟩
  intro i
  have h:(w i:G) + s=(v i:G) + t:= congrFun (hs.trans ht.symm) i
  change (w i:G)=(v i:G) + (t-s)
  rw [← add_sub_assoc,← h, add_sub_cancel_right]
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
variable {h:G → ℝ}
-- AlmostPeriods
def correlate (A:Finset G) (h:G → ℝ) (x:G) :=
  ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)
def centered (A:Finset G) (h:G → ℝ) (x:G) (a:A) :=
  h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card
omit [DecidableEq G] [Fintype G] in
theorem centered_sum (ha:A.Nonempty) (h:G → ℝ) (x:G) :
    ∑ a, centered A h x a=0:= by
  have hp:(A.card:ℝ)≠0:= (Nat.cast_pos.mpr (card_pos.mpr ha)).ne'
  simp only [centered,sum_sub_distrib,sum_coe_sort A (fun a=> h (x-a)),sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀ _ hp,sub_self]
omit [DecidableEq G] [Fintype G] in
theorem centered_abs (ha:A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x≤1) (x:G) (a:A) :
    |centered A h x a| ≤ 1:= by
  have hp:= Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have h₀:(0:ℝ) ≤ ∑ b ∈ A, h (x-b):= sum_nonneg (fun _ _=> (hh _).1)
  have h₁:(∑ b ∈ A, h (x-b)) / A.card≤1:= by
    rw [div_le_iff₀ hp,one_mul]
    simpa using sum_le_card_nsmul A (fun b=> h (x-b)) 1 (fun _ _=> (hh _).2)
  rw [centered,abs_le]
  constructor <;> linarith [(hh (x-(a:G))).1,(hh (x-(a:G))).2,div_nonneg h₀ hp.le]
def probeSum (h:G → ℝ) (w:Fin k → A) (x:G) :=
  ∑ a ∈ A, ∑ i, h (x+a-(w i:G))
omit [DecidableEq G] [Fintype G] in
theorem sum_err (A:Finset G) (w:Fin k → A) (h:G → ℝ) (x:G) :
    (∑ a ∈ A, err (centered A h) w (x+a)) =
      probeSum h w x - k * correlate A h x / A.card:= by
  simp only [err,centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    probeSum,correlate,← mul_sum,← sum_div,mul_div_assoc]
theorem probe_approx (ha:A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x≤1) (ht:0 < t)
    {w:Fin k → A} (hw:w ∈ accurate (centered A h) k t A.card) (x:G) :
    |probeSum h w x - k * correlate A h x / A.card| ≤ 2*k*t*A.card:= by
  let f:= fun a=> x+a
  have hi:Function.Injective f:= fun _ _ e=> add_left_cancel e
  have hc:((A.image f).card:ℝ) = A.card:= by rw [card_image_of_injective _ hi]
  have h':= accurate_error (centered_abs ha hh) ht.le hw hc
  rw [sum_image hi.injOn] at h'
  rw [← sum_err]
  exact h'
set_option maxHeartbeats 1600000 in
theorem shift_estimate (ha:A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x≤1)
    (hk:0 < k) (ht:0 < t) {v w:Fin k → A}
    (hv:v ∈ accurate (centered A h) k t A.card)
    (hw:w ∈ accurate (centered A h) k t A.card)
    {u:G} (hu : ∀ i, (w i:G)=(v i:G)+u) (x:G) :
    correlate A h x ≤ correlate A h (x+u) + 4*t*A.card^2:= by
  have h₀:= probe_approx ha hh ht hv x
  have h₁:= probe_approx ha hh ht hw (x+u)
  have h₂:probeSum h w (x+u) = probeSum h v x:= by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    rw [hu,add_right_comm x u a,add_sub_add_right_eq_sub]
  rw [h₂] at h₁
  have hp:= Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have hk':= Nat.cast_pos (α:=ℝ) |>.mpr hk
  have he:(k:ℝ) * correlate A h x / A.card - k * correlate A h (x+u) / A.card ≤
      4*k*t*A.card:= by linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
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
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
-- Shifts
def Dense (A:Finset G) (l:ℕ):Prop :=
  (Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card
omit [DecidableEq G] in
theorem Dense.nonempty (h:Dense A l):A.Nonempty:= by
  by_contra! e
  have ha:A.card=0:= card_eq_zero.mpr e
  unfold Dense at h
  rw [ha,Nat.cast_zero,mul_zero] at h
  exact (Nat.cast_pos (α:=ℝ) |>.mpr Fintype.card_pos).not_ge h
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem Dense.parameters (h:Dense A l) (hl:64 ≤ l) :
    4 * Fintype.card G * Real.exp (-((↑(1024*l^3:ℕ)):ℝ)*(1/(8*(l:ℝ)))^2/4) ≤
      1/(8*(l:ℝ)) * A.card:= by
  have hl' : (64:ℝ) ≤ l:= by exact_mod_cast hl
  have hp:0 < (l:ℝ):= by linarith
  push_cast
  rw [show -(1024*(l:ℝ)^3)*(1/(8*(l:ℝ)))^2/4 = -(4*(l:ℝ)) by field_simp; ring,
    Real.exp_neg,← div_eq_mul_inv,one_div,inv_mul_eq_div, div_le_div_iff₀
      (Real.exp_pos _) (by positivity)]
  have hq:32 * l ≤ Real.exp (3 * (l:ℝ)):= by
    have hh:Real.exp (3 * (l:ℝ)) = Real.exp (l:ℝ) ^ 3:= by
      simpa using Real.exp_nat_mul (l:ℝ) 3
    rw [hh]
    have hu:(l:ℝ) ≤ Real.exp l:= by linarith [Real.add_one_le_exp (l:ℝ)]
    apply le_trans _ (pow_le_pow_left₀ hp.le hu 3)
    have hx:(32:ℝ)≤(l:ℝ)^2:= by nlinarith
    linarith [mul_le_mul_of_nonneg_right hx hp.le]
  calc
    _=(32*(l:ℝ)) * Fintype.card G:= by ring
    _ ≤ Real.exp (3*(l:ℝ)) * (Real.exp ((l:ℝ)/8) * A.card) :=
      mul_le_mul hq h (by positivity) (Real.exp_pos _).le
    _ ≤ _:= by
      rw [← mul_assoc, ← Real.exp_add,mul_comm]
      gcongr
      linarith
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem Dense.transfer (h:Dense A l) (hl:64 ≤ l) {w:ℕ} {T:Finset G}
    (hw:A.card ^ (1024*l^3)≤2*w)
    (ht:w * Fintype.card G ≤ T.card * Fintype.card G ^ (1024*l^3)) :
    (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card:= by
  let k:= 1024*l^3
  have hc:(A.card:ℝ)^k≤2*(w:ℝ):= by unfold k; exact_mod_cast hw
  have ht' : (w:ℝ)*Fintype.card G ≤ T.card*(Fintype.card G:ℝ)^k:= by
    unfold k
    exact_mod_cast ht
  have ha:= Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr h.nonempty)
  have hl' : (64:ℝ) ≤ l:= by exact_mod_cast hl
  have hl₄:(l:ℝ)≤(l:ℝ)^4:= by
    exact le_self_pow₀ (by linarith) (by decide)
  have he:2 * Real.exp ((l:ℝ) / 8)^k ≤ Real.exp (1024 * (l:ℝ)^4):= by
    rw [← Real.exp_nat_mul]
    have he₀:(2:ℝ) ≤ Real.exp 1:= by linarith [Real.exp_one_gt_d9]
    apply (mul_le_mul_of_nonneg_right he₀ (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold k
    push_cast
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℝ)^k by positivity)
  calc
    _ ≤ Fintype.card G * (2*(w:ℝ)):= mul_le_mul_of_nonneg_left hc (by positivity)
    _=2 * ((w:ℝ)*Fintype.card G):= by ring
    _≤2 * (T.card * (Real.exp ((l:ℝ)/8)*A.card)^k):= by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h k)
        (by positivity))
    _=2 * Real.exp ((l:ℝ) / 8)^k * T.card * (A.card:ℝ)^k:= by rw [mul_pow]; ring
    _ ≤ _:= by gcongr
set_option maxHeartbeats 1600000 in
theorem Dense.walk (h:Dense A l) (hl:64 ≤ l) {p:G → ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x≤1) :
    ∃ T:Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ w:Fin l → T, correlate A p 0 ≤ correlate A p (∑ i, (w i:G)) + (A.card:ℝ)^2/2:= by
  let t:ℝ:= 1/(8*(l:ℝ))
  let k:= 1024*l^3
  let W:= accurate (centered A p) k t A.card
  have hl' : (64:ℝ) ≤ l:= by exact_mod_cast hl
  have hl₀:0 < l:= by omega
  have ht:0 < t:= by unfold t; positivity
  have hu:t≤1:= by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have hk:0 < k:= by unfold k; positivity
  have ha:= card_pos.mpr h.nonempty
  have hw:A.card^k≤2 * W.card:= by
    rw [← Fintype.card_coe]
    exact accurate_card (centered_abs h.nonempty hp) (centered_sum h.nonempty p)
      ht hu (by positivity) (h.parameters hl)
  have hw' : 0 < W.card:= Nat.pos_of_mul_pos_left ((by positivity:0 < A.card^k).trans_le hw)
  obtain ⟨v,hv,T,hT,hsh⟩:= shifts_of_words W (card_pos.mp hw')
  refine ⟨T, h.transfer hl hw hT,?_⟩
  intro w
  have he (s:Finset (Fin l)):correlate A p 0 ≤
      correlate A p (∑ i ∈ s, (w i:G)) + s.card * (4*t*A.card^2):= by
    induction s using Finset.induction_on with
    | empty=> simp
    | @insert i s hi ih =>
      obtain ⟨u,hu',he⟩:= hsh (w i) (w i).property
      have hh:= shift_estimate h.nonempty hp hk ht hv hu' he (∑ j ∈ s, (w j:G))
      rw [sum_insert hi,add_comm (w i:G),card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith
  have e:= he univ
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
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
open scoped ComplexConjugate
variable {T D:Finset G}
-- Frequencies
def charSum (A:Finset G) (χ:AddChar G ℂ):= ∑ a ∈ A, χ a
omit [DecidableEq G] in
theorem charSum_le (A:Finset G) (χ:AddChar G ℂ) : ‖charSum A χ‖ ≤ A.card:= by
  apply (norm_sum_le _ _).trans
  simp [AddChar.norm_apply]
omit [DecidableEq G] in
theorem charSum_sq (A:Finset G) (χ:AddChar G ℂ) :
    (↑(‖charSum A χ‖ ^ 2):ℂ) = ∑ a ∈ A, ∑ b ∈ A, χ (a-b):= by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [charSum,map_sum,sum_mul,mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]
  rw [sum_comm]
theorem charSum_energy (A:Finset G) :
    ∑ χ:AddChar G ℂ, ‖charSum A χ‖ ^ 2 = Fintype.card G * (A.card:ℝ):= by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [charSum_sq]
  rw [sum_comm]
  have h (a:G) (ha:a ∈ A) :
      (∑ χ:AddChar G ℂ, ∑ b ∈ A, χ (a-b))=(Fintype.card G:ℂ):= by
    rw [sum_comm]
    simp [AddChar.sum_apply_eq_ite,sub_eq_zero,ha]
  rw [sum_congr rfl h]
  simp [mul_comm]
def test (D:Finset G) (x:G):ℝ:= if x ∈ D then 1 else 0
omit [Fintype G] in
theorem test_zero (A:Finset G):correlate A (test (A-A)) 0=(A.card:ℝ)^2:= by
  unfold correlate
  have h (a:G) (ha:a ∈ A):(∑ b ∈ A, test (A-A) (0+a-b)) = A.card:= by
    have he (b:G) (hb:b ∈ A):test (A-A) (0+a-b)=1:= by
      rw [test,zero_add,if_pos (mem_sub.mpr ⟨a,ha,b,hb,rfl⟩)]
    rw [sum_congr rfl he]
    simp
  rw [sum_congr rfl h]
  simp [sq]
theorem test_expand (D:Finset G) (x:G) :
    (Fintype.card G:ℂ) * test D x =
      ∑ χ:AddChar G ℂ, χ x * conj (charSum D χ):= by
  simp only [charSum,map_sum,mul_sum,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg]
  rw [sum_comm]
  by_cases hx:x ∈ D <;> simp [AddChar.sum_apply_eq_ite,sub_eq_zero,test,hx]
def coeff (A D:Finset G) (χ:AddChar G ℂ):ℂ :=
  (‖charSum A χ‖ ^ 2:ℝ) * conj (charSum D χ)
theorem correlate_expand (A D:Finset G) (x:G) :
    (Fintype.card G:ℂ) * correlate A (test D) x =
      ∑ χ:AddChar G ℂ, χ x * coeff A D χ:= by
  simp only [correlate,Complex.ofReal_sum,mul_sum,test_expand,coeff,charSum_sq,sum_mul]
  conv_rhs=> rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs=> rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro χ _
  rw [add_sub_assoc,AddChar.map_add_eq_mul,mul_assoc]
theorem coeff_sum (A D:Finset G) :
    ∑ χ:AddChar G ℂ, ‖coeff A D χ‖ ≤
      (Fintype.card G:ℝ) * A.card * Fintype.card G:= by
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
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
open scoped ComplexConjugate
variable {T D:Finset G}
-- Spectrum
def walkSum (w:Fin l → T):G:= ∑ i, (w i:G)
omit [Fintype G] [DecidableEq G] in
theorem apply_sum {ι:Type*} (s:Finset ι) (w:ι → G) (χ:AddChar G ℂ) :
    χ (∑ i ∈ s, w i) = ∏ i ∈ s, χ (w i):= by
  induction s using Finset.induction_on with
  | empty=> simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
omit [Fintype G] [DecidableEq G] in
theorem walk_char (T:Finset G) (l:ℕ) (χ:AddChar G ℂ) :
    (∑ w:Fin l → T, χ (walkSum w)) = charSum T χ ^ l:= by
  simp only [walkSum,apply_sum]
  rw [word_product (fun a:T=> χ (a:G)),sum_coe_sort]
  rfl
def spec (T:Finset G):Finset (AddChar G ℂ) :=
  univ.filter fun χ=> (T.card:ℝ)≤2 * ‖charSum T χ‖
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem walk_factor (hl:64 ≤ l) {x:G}
    (hx : ∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4))
    (χ:AddChar G ℂ) :
    ‖(χ x - 1) * charSum T χ ^ l‖ ≤ Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l:= by
  rw [norm_mul,norm_pow]
  by_cases h:χ ∈ spec T
  · exact mul_le_mul (hx χ h) (pow_le_pow_left₀ (norm_nonneg _) (charSum_le T χ) _)
      (by positivity) (by positivity)
  have hh : ‖charSum T χ‖ ≤ (T.card:ℝ)/2:= by
    simp only [spec,mem_filter,mem_univ,true_and,not_le] at h
    linarith
  have h₂ : ‖χ x - 1‖ ≤ 2:= (norm_sub_le _ _).trans (by simp [AddChar.norm_apply]; norm_num)
  apply (mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hh l)
    (by positivity) (by positivity)).trans
  rw [div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹),mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h' : (2:ℝ)⁻¹ ≤ Real.exp (-(1/2:ℝ)):= by
    rw [Real.exp_neg,← one_div,← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos (1/2)) (b:= (2:ℝ))
    ·
      apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide:(2:ℕ)≠0)).mp
      rw [sq,← Real.exp_add,show (1:ℝ)/2+1/2=1 by norm_num]
      linarith [Real.exp_one_lt_d9]
  have h₁:(2:ℝ) ≤ Real.exp 1:= by linarith [Real.exp_one_gt_d9]
  apply (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h' l)
    (by positivity) (by positivity)).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith [show (64:ℝ) ≤ l by exact_mod_cast hl]
def walkDiff (A D T:Finset G) (l:ℕ) (x:G):ℝ :=
  ∑ w:Fin l → T, (correlate A (test D) (x+walkSum w) - correlate A (test D) (walkSum w))
theorem walk_expand (A D T:Finset G) (l:ℕ) (x:G) :
    (Fintype.card G:ℂ) * walkDiff A D T l x =
    ∑ χ:AddChar G ℂ, (χ x-1) * charSum T χ ^ l * coeff A D χ:= by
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
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
open scoped ComplexConjugate
variable {T D:Finset G}
-- SpectrumControl
set_option maxHeartbeats 1600000 in
theorem walk_bound (h:Dense A l) (hl:64 ≤ l) {x:G}
    (hx : ∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) (D:Finset G) :
    |walkDiff A D T l x| ≤ (T.card:ℝ)^l * ((A.card:ℝ)^2 / 4):= by
  have h₀ : ‖(Fintype.card G:ℂ) * walkDiff A D T l x‖ ≤
      Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l * ((Fintype.card G:ℝ) * A.card * Fintype.card G):= by
    rw [walk_expand]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (coeff_sum A D) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro χ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (walk_factor hl hx χ) (norm_nonneg _)
  have h₁:Real.exp (-(l:ℝ)/4) * Fintype.card G≤(A.card:ℝ)/4:= by
    apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
    rw [← mul_assoc, ← Real.exp_add,show -(l:ℝ)/4+l/8 = -((l:ℝ)/8) by ring, Real.exp_neg,
      inv_mul_eq_div]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith [Real.add_one_le_exp ((l:ℝ)/8),show (64:ℝ) ≤ l by exact_mod_cast hl]
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at h₀
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  linarith [mul_le_mul_of_nonneg_left h₁
    (show 0≤(Fintype.card G:ℝ)*A.card*(T.card:ℝ)^l by positivity)]
theorem pos_summand {ι:Type*} {S:Finset ι} {f:ι → ℝ}
    (h:0 < ∑ i ∈ S, f i) : ∃ i ∈ S, 0 < f i:= by
  by_contra! h'
  exact h.not_ge (sum_nonpos h')
omit [Fintype G] in
theorem correlate_support {x:G} (h:0 < correlate A (test (A-A)) x) :
    x∈2 • A - 2 • A:= by
  obtain ⟨a,ha,h⟩:= pos_summand h
  obtain ⟨b,hb,h⟩:= pos_summand h
  have hx:x + a - b ∈ A-A:= by
    by_contra hn
    simp [test,hn] at h
  obtain ⟨c,hc,d,hd,e⟩:= mem_sub.mp hx
  rw [two_nsmul]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a)=(c-d)+b-a by abel,e]; abel⟩
omit [Fintype G] in
theorem cancel_walk {x u:G} (h:0 < correlate A (test (A-A)) u)
    (h' : 0 < correlate A (test (A-A)) (x+u)) :
    x∈4 • A - 4 • A:= by
  obtain ⟨a,ha,b,hb,he⟩:= mem_sub.mp (correlate_support h)
  obtain ⟨c,hc,d,hd,hf⟩:= mem_sub.mp (correlate_support h')
  rw [show 4 • A=2 • A + 2 • A by rw [← add_nsmul]]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a)=(c-d)-(a-b) by abel,hf,he]; abel⟩
set_option maxHeartbeats 1600000 in
theorem Dense.spectrum (h:Dense A l) (hl:64 ≤ l) :
    ∃ T:Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ x, (∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) → x∈4 • A - 4 • A:= by
  have ha:(0:ℝ) < A.card:= Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
  obtain ⟨T,hT,hw⟩:= h.walk hl (p:= test (A-A)) (by intro x; unfold test; split <;> norm_num)
  have ht:(0:ℝ) < T.card:= pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  refine ⟨T,hT,?_⟩
  intro x hx
  by_contra he
  have h₀:= (abs_le.mp (walk_bound h hl hx (A-A))).1
  have h₁ (w:Fin l → T) :
      correlate A (test (A-A)) (x+walkSum w) - correlate A (test (A-A)) (walkSum w) ≤
        -((A.card:ℝ)^2/2):= by
    have hu:= hw w
    rw [test_zero] at hu
    have hp:(A.card:ℝ)^2 ≤ correlate A (test (A-A)) (walkSum w) + (A.card:ℝ)^2/2:= hu
    have hq:correlate A (test (A-A)) (x+walkSum w)≤0 :=
      le_of_not_gt fun hz=> he (cancel_walk (by nlinarith) hz)
    linarith
  have h₂:= sum_le_sum (s:=univ) (fun w _=> h₁ w)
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
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
open scoped ComplexConjugate
variable {T D:Finset G}
omit [DecidableEq G] in
-- Riesz
set_option maxHeartbeats 1600000 in
theorem eval_orth {ι:Type*} (s:Finset ι) (f:ι → AddChar G ℂ) (z:ι → ℂ)
    (hf:Set.InjOn f (↑s:Set ι)) :
    (∑ x, ‖∑ i ∈ s, z i * f i x‖^2)=(Fintype.card G:ℝ) * ∑ i ∈ s, ‖z i‖^2:= by
  have hh (i:ι) (hi:i ∈ s) :
      (∑ j ∈ s, ∑ x, z i * f i x * conj (z j * f j x)) =
        (Fintype.card G:ℂ) * (‖z i‖^2:ℝ):= by
    rw [sum_eq_single_of_mem i hi]
    · have he (x:G):z i * f i x * conj (z i * f i x)=(↑(‖z i‖^2):ℂ):= by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,AddChar.norm_apply,mul_one]
      rw [sum_congr rfl (fun x _=> he x),sum_const,card_univ,nsmul_eq_mul]
    · intro j hj hji
      have hz:f i / f j≠1:= div_ne_one.mpr fun e=> hji (hf hj hi e.symm)
      have he (x:G) :
          z i * f i x * conj (z j * f j x)=(z i * conj (z j)) * (f i / f j) x:= by
        rw [map_mul,AddChar.div_apply,AddChar.map_neg_eq_conj]
        ring
      rw [sum_congr rfl (fun x _=> he x),← mul_sum,AddChar.sum_eq_zero_of_ne_one hz,mul_zero]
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
def riesz (S:Finset (AddChar G ℂ)) (z:AddChar G ℂ → ℂ) (x:G) :=
  ∏ χ ∈ S, (1 + z χ * χ x)
omit [DecidableEq G] in
theorem riesz_energy {S:Finset (AddChar G ℂ)} (z:AddChar G ℂ → ℂ)
    (hs:MulDissociated (↑S:Set (AddChar G ℂ))) :
    ∑ x, ‖riesz S z x‖^2=(Fintype.card G:ℝ) * ∏ χ ∈ S, (1+‖z χ‖^2):= by
  have h:Set.InjOn (fun t:Finset (AddChar G ℂ)=> ∏ χ ∈ t, χ) (↑S.powerset):= by
    intro x hx y hy he
    exact hs (show (↑x:Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hx)
      (show (↑y:Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hy) he
  have e:= eval_orth S.powerset _ (fun t=> ∏ χ ∈ t, z χ) h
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
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
open scoped ComplexConjugate
variable {T D:Finset G}
-- Tilt
def tilt (T:Finset G) (χ:AddChar G ℂ) :=
  conj (charSum T χ) / (32 * (T.card:ℂ))
omit [DecidableEq G] in
theorem tilt_norm (hT:T.Nonempty) (χ:AddChar G ℂ) : ‖tilt T χ‖ ≤ 1/32:= by
  have ht:= Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  rw [tilt,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith [charSum_le T χ]
def slope (T:Finset G) (χ:AddChar G ℂ) (x:G) :=
  2 * (tilt T χ * χ x).re - 1/128
omit [DecidableEq G] in
theorem tilt_sum (hT:T.Nonempty) {χ:AddChar G ℂ} (hχ:χ ∈ spec T) :
    (T.card:ℝ)/128 ≤ ∑ x ∈ T, slope T χ x:= by
  have ht:= Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  have h₁:(T.card:ℝ)≤2 * ‖charSum T χ‖:= (mem_filter.mp hχ).2
  have h₂:= pow_le_pow_left₀ ht.le h₁ 2
  have h₃:(T.card:ℝ)/128≤(tilt T χ * charSum T χ).re:= by
    rw [tilt,div_mul_eq_mul_div,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have h₀:(32:ℂ)*T.card = ↑((32:ℝ)*T.card):= by push_cast; rfl
    rw [h₀,← Complex.ofReal_div,Complex.ofReal_re,le_div_iff₀ (by positivity)]
    linarith
  unfold slope
  rw [sum_sub_distrib,← mul_sum,← Complex.re_sum,← mul_sum,sum_const,nsmul_eq_mul]
  unfold charSum at h₃
  linarith
theorem tilt_exp {z:ℂ} (h : ‖z‖ ≤ 1/32) :
    Real.exp (2*z.re-1/128) ≤ ‖1+z‖^2:= by
  have hh:= (Complex.abs_re_le_norm z).trans h
  let x:= 2*z.re-1/128
  have h' : |x| ≤ 9/128:= by
    unfold x
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  have hs:= pow_le_pow_left₀ (abs_nonneg x) h' 2
  rw [sq_abs] at hs
  have he:= (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h'.trans (by norm_num)))).2
  change Real.exp x ≤ _
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,
    Complex.one_im]
  unfold x at *
  nlinarith [sq_nonneg z.im]
theorem exp_sum_lower {ι:Type*} (S:Finset ι) (f:ι → ℝ) (c:ℝ)
    (h:S.card * c ≤ ∑ i ∈ S, f i) :
    S.card * Real.exp c ≤ ∑ i ∈ S, Real.exp (f i):= by
  have h₀ (i:ι):Real.exp c * ((f i - c) + 1) ≤ Real.exp (f i):= by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos c).le).trans_eq
    rw [← Real.exp_add,add_sub_cancel]
  apply le_trans _ (sum_le_sum fun i _=> h₀ i)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos c).le]
omit [DecidableEq G] in
theorem riesz_lower (hT:T.Nonempty) {S:Finset (AddChar G ℂ)} (hs:S ⊆ spec T) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤ ∑ x ∈ T, ‖riesz S (tilt T) x‖^2:= by
  apply le_trans (b:= ∑ x ∈ T, Real.exp (∑ χ ∈ S, slope T χ x))
  · apply exp_sum_lower
    rw [sum_comm]
    apply le_trans _ (sum_le_sum (s:=S) (fun χ h=> tilt_sum hT (hs h)))
    rw [sum_const,nsmul_eq_mul]
    ring_nf
    exact le_rfl
  apply sum_le_sum
  intro x _
  rw [Real.exp_sum,riesz,norm_prod,← prod_pow]
  apply prod_le_prod (fun _ _=> (Real.exp_pos _).le)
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
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
open scoped ComplexConjugate
variable {T D:Finset G}
omit [DecidableEq G] in
-- Chang
theorem dissociated_bound {S:Finset (AddChar G ℂ)} (hT:T.Nonempty) (hs:S ⊆ spec T)
    (h:MulDissociated (↑S:Set (AddChar G ℂ))) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤
      Fintype.card G * Real.exp ((S.card:ℝ)/1024):= by
  apply (riesz_lower hT hs).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=> sq_nonneg _)).trans
  rw [riesz_energy _ h]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (Real.prod_one_add_le_exp_sum S (fun _=> sq_nonneg _)).trans
  apply Real.exp_le_exp.mpr
  apply le_trans (b:= ∑ _ ∈ S, (1:ℝ)/1024)
  · exact sum_le_sum fun χ _=> (pow_le_pow_left₀ (norm_nonneg _) (tilt_norm hT χ) 2).trans_eq
      (by norm_num)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem chang (hT:(Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card) :
    ∃ S:Finset (AddChar G ℂ), S.card≤262144 * l^4 ∧ spec T ⊆ S.mulSpan:= by
  have ht:(0:ℝ) < T.card:= pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  have h (S:Finset (AddChar G ℂ)) (hS:S ⊆ spec T) (hs:MulDissociated (↑S:Set (AddChar G ℂ))) :
      S.card≤262144 * l^4:= by
    have ha:= dissociated_bound (card_pos.mp (Nat.cast_pos.mp ht)) hS hs
    have hb:= ha.trans (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le)
    rw [mul_comm _ (T.card:ℝ),mul_assoc,← Real.exp_add] at hb
    have he:= Real.exp_le_exp.mp (le_of_mul_le_mul_left hb ht)
    have hh:(S.card:ℝ)≤262144 * (l:ℝ)^4:= by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
    exact_mod_cast hh
  obtain ⟨S,_,hs,hh⟩:= exists_subset_mulSpan_card_le_of_forall_mulDissociated h
  exact ⟨S,hs,hh⟩
omit [DecidableEq G] in
theorem prod_close {ι:Type*} (s:Finset ι) (f:ι → AddChar G ℂ) (x:G) :
    ‖(∏ i ∈ s, f i) x - 1‖ ≤ ∑ i ∈ s, ‖f i x - 1‖:= by
  induction s using Finset.induction_on with
  | empty=> simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,AddChar.mul_apply]
    let y:= (∏ j ∈ s, f j) x
    have he:f i x * y - 1=(f i x-1)*y+(y-1):= by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,show ‖y‖ = 1 from AddChar.norm_apply ..,mul_one]
    exact add_le_add le_rfl ih
omit [DecidableEq G] in
theorem span_close {S:Finset (AddChar G ℂ)} {χ:AddChar G ℂ} (h:χ ∈ S.mulSpan) (x:G) :
    ‖χ x - 1‖ ≤ ∑ γ ∈ S, ‖γ x - 1‖:= by
  obtain ⟨ε,hε,rfl⟩:= mem_mulSpan.mp h
  apply (prod_close S (fun i=> i ^ ε i) x).trans
  apply sum_le_sum
  intro i _
  rw [AddChar.zpow_apply]
  rcases hε i with hh | hh | hh
  · rw [hh,zpow_neg_one,AddChar.inv_apply_eq_conj,← Complex.norm_conj (i x-1),map_sub,map_one]
  · rw [hh,zpow_zero,sub_self,norm_zero]
    exact norm_nonneg _
  rw [hh,zpow_one]
theorem Dense.bohr (h:Dense A l) (hl:64 ≤ l) :
    ∃ S:Finset (AddChar G ℂ), S.card≤262144 * l^4 ∧
      ∀ x, (∑ χ ∈ S, ‖χ x-1‖) ≤ Real.exp (-(l:ℝ)/4) → x∈4 • A - 4 • A:= by
  obtain ⟨T,hT,hx⟩:= h.spectrum hl
  obtain ⟨S,hs,he⟩:= chang hT
  exact ⟨S,hs,fun x h=> hx x (fun _ hχ=> (span_close (he hχ) x).trans h)⟩
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
open scoped ComplexConjugate
variable {T D:Finset G}
open Module
-- CharacterPhase
def args (S:Finset (AddChar G ℂ)) (x:G):S → ℝ :=
  fun χ=> Complex.arg (χ.val x)
omit [DecidableEq G] in
theorem exp_arg (χ:AddChar G ℂ) (x:G) :
    Complex.exp (↑(Complex.arg (χ x)) * Complex.I) = χ x:= by
  simpa only [AddChar.norm_apply,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (χ x)
theorem arg_small {x:ℝ} (h : ‖x‖ ≤ 1) :
    (Complex.exp (x*Complex.I)).arg = x:= by
  rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
  rw [Real.norm_eq_abs,abs_le] at h
  constructor <;> linarith [Real.pi_gt_three]
omit [DecidableEq G] in
theorem args_phase (S:Finset (AddChar G ℂ)):Phase (args S):= by
  constructor
  · funext χ
    simp [args]
  · intro x
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    exact fun χ=> (Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le
  · intro a b h
    funext χ
    have h':= arg_small ((norm_le_pi_norm _ χ).trans h)
    simp only [Pi.add_apply,args,Complex.ofReal_add,add_mul,Complex.exp_add,exp_arg] at h'
    simp only [Pi.add_apply,args,AddChar.map_add_eq_mul]
    exact h'
  · intro a b h
    funext χ
    have h':= arg_small ((norm_le_pi_norm _ χ).trans h)
    simp only [Pi.sub_apply,args,Complex.ofReal_sub,sub_mul,Complex.exp_sub,exp_arg] at h'
    simp only [Pi.sub_apply,args,AddChar.map_sub_eq_div]
    exact h'
omit [DecidableEq G] in
theorem args_close (S:Finset (AddChar G ℂ)) (x:G) :
    (∑ χ ∈ S, ‖χ x-1‖) ≤ S.card * ‖args S x‖:= by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro χ hχ
  apply le_trans _ (norm_le_pi_norm (args S x) (⟨χ,hχ⟩:S))
  have he:= Complex.norm_exp_I_mul_ofReal_sub_one (Complex.arg (χ x))
  rw [mul_comm Complex.I, exp_arg] at he
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
  change _ ≤ |Complex.arg (χ x)|
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num:(0:ℝ)≤2)).trans_eq
    (by rw [abs_div,abs_of_pos (by norm_num:(0:ℝ) < 2)]; ring)
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k l:ℕ} {t K:ℝ}
open scoped ComplexConjugate
variable {T D:Finset G}
open Module
-- DenseBox
private theorem costs {d L:ℝ} (hd:1 ≤ d) (hL:L ≤ d) :
    d^2 * Real.exp (-(3*d)) ≤ Real.exp (-L/4) ∧ d * Real.exp (-(3*d))≤1:= by
  have h₀:0 < d:= by linarith
  have h₁:d ≤ Real.exp d:= by linarith [Real.add_one_le_exp d]
  constructor
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le h₁ 2) (Real.exp_pos _).le).trans
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith
set_option maxHeartbeats 1600000 in
private theorem volume_cost {r m d:ℕ} (hd:1 ≤ d) (hr:r ≤ m) (hm:m ≤ d) :
    24^m * ((6:ℝ)^(r^2)*(1 / Real.exp (-(3*(d:ℝ))))^r) ≤ Real.exp (32 * (d:ℝ)^2):= by
  have h₁:(24:ℝ) ≤ Real.exp 24:= by linarith [Real.add_one_le_exp 24]
  have h₂:(6:ℝ) ≤ Real.exp 5:= by linarith [Real.add_one_le_exp 5]
  rw [Real.exp_neg,one_div,inv_inv]
  have h₃:(1:ℝ) ≤ d:= by exact_mod_cast hd
  apply le_trans (b:= Real.exp 24 ^ d * (Real.exp 5 ^ (d^2) * Real.exp (3*d)^d))
  · have h₄:1 ≤ Real.exp (3*(d:ℝ)):= Real.one_le_exp_iff.mpr (by positivity)
    have hr':= hr.trans hm
    have ha:= (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤24) hm).trans
      (pow_le_pow_left₀ (by norm_num) h₁ d)
    have hb:= (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤6) (Nat.pow_le_pow_left hr' 2)).trans
      (pow_le_pow_left₀ (by norm_num) h₂ (d^2))
    have he:= pow_le_pow_right₀ h₄ hr'
    exact mul_le_mul ha (mul_le_mul hb he (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,Nat.cast_pow]
  nlinarith
set_option maxHeartbeats 1600000 in
theorem box_of_chars {d:ℕ} (hd:1 ≤ d) (hl:l ≤ d) {S:Finset (AddChar G ℂ)}
    (hs:S.card ≤ d) (h : ∀ x, (∑ χ ∈ S, ‖χ x-1‖) ≤ Real.exp (-(l:ℝ)/4) → x ∈ A) :
    ∃ r ≤ d, ∃ B ⊆ A, Boxed r B ∧
      (Fintype.card G:ℝ) ≤ Real.exp (32 * (d:ℝ)^2) * B.card:= by
  let f:= args S
  let δ:= Real.exp (-(3*(d:ℝ)))
  let X:= smallBall f 1
  let r:= finrank ℝ (space f X)
  have hf:Phase f:= args_phase S
  have hfr:finrank ℝ (S → ℝ) = S.card:= by rw [finrank_pi,Fintype.card_coe]
  have hr:r ≤ S.card:= (Submodule.finrank_le (space f X)).trans_eq hfr
  have hc:= costs (by exact_mod_cast hd:(1:ℝ) ≤ d) (by exact_mod_cast hl:(l:ℝ) ≤ d)
  have hp:0 < δ:= Real.exp_pos _
  have hδ:(r:ℝ)*δ≤1:= (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hr.trans hs)) hp.le).trans hc.2
  have hX : ∀ a b, a ∈ X → b ∈ X → ‖f a - f b‖ < 1 → a-b ∈ X:= by
    intro a b _ _ hab
    exact mem_filter.mpr ⟨mem_univ _, (hf.sub _ _ hab.le).symm ▸ hab.le⟩
  obtain ⟨B,hb,hB,he⟩:= hf.box_aux hp zero_lt_one le_rfl
    (fun _ hx=> (mem_filter.mp hx).2) hX r rfl hδ
  refine ⟨r,hr.trans hs,B,?_,hb,?_⟩
  · intro b hbb
    apply h
    apply (args_close S b).trans
    apply le_trans _ hc.1
    rw [sq,mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hs) ((hB b hbb).2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr.trans hs)) hp.le))
      (norm_nonneg _) (Nat.cast_nonneg _)
  have h₀:= hf.first
  rw [hfr] at h₀
  apply h₀.trans
  apply (mul_le_mul_of_nonneg_left he (by positivity:0≤(24:ℝ)^S.card)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (volume_cost hd hr hs) (Nat.cast_nonneg _)
theorem Dense.progression (h:Dense A l) (hl:64 ≤ l) :
    ∃ r≤262144 * l^4, ∃ B⊆4 • A - 4 • A, Boxed r B ∧
      (Fintype.card G:ℝ) ≤ Real.exp (32 * (262144 * (l:ℝ)^4)^2) * B.card:= by
  obtain ⟨S,hs,he⟩:= h.bohr hl
  have hd:l≤262144*l^4 :=
    (Nat.le_self_pow (by decide:(4:ℕ)≠0) l).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hp:1≤262144*l^4:= by omega
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using box_of_chars hp hd hs he
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A:Finset G} {M m n:ℕ}
-- Avoid
set_option maxHeartbeats 1600000 in
theorem avoid_one_choice {ι:Type*} [DecidableEq ι] [Fintype ι]
    (hm:Fintype.card ι < m)
    (P:ι → (ι → Fin m) → Prop)
    (h : ∀ i v w, P i v → P i w → (∀ j, j ≠ i → v j = w j) → v i = w i) :
    ∃ w, ∀ i, ¬P i w:= by
  have hm' : 0 < m:= by omega
  have:NeZero m:= ⟨hm'.ne'⟩
  let W:= (univ:Finset (ι → Fin m))
  let E:= fun i=> W.filter (P i)
  have he (i):(E i).card * m ≤ W.card:= by
    have hh:(E i).card * (univ:Finset (Fin m)).card ≤ W.card:= by
      rw [← card_product]
      apply card_le_card_of_injOn (fun p=> Function.update p.1 i p.2)
      · exact fun _ _=> mem_univ _
      rintro ⟨v,a⟩ hv ⟨w,b⟩ hw e
      have hx : ∀ j, j ≠ i → v j = w j:= by
        intro j hj
        simpa only [Function.update_of_ne hj] using congrFun e j
      refine Prod.ext (funext fun j=> ?_) ?_
      · by_cases hj:j = i
        · subst j
          exact h i v w (mem_filter.mp (mem_product.mp hv).1).2
            (mem_filter.mp (mem_product.mp hw).1).2 hx
        exact hx j hj
      simpa using congrFun e i
    simpa using hh
  by_contra! hh
  have hS:W ⊆ univ.biUnion E:= by
    intro w hw
    obtain ⟨i,hi⟩:= hh w
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,hi⟩⟩
  have h₁:= Nat.mul_le_mul_right m ((card_le_card hS).trans card_biUnion_le)
  rw [sum_mul] at h₁
  have h₂:= h₁.trans (sum_le_sum (fun i _=> he i))
  rw [sum_const,smul_eq_mul,card_univ,mul_comm] at h₂
  exact (Nat.mul_lt_mul_of_pos_right hm (card_pos.mpr (show W.Nonempty from univ_nonempty))).not_ge h₂
theorem avoid_scalar {x:ℝ} {i j:Fin m} {a b:ℤ} (hm:3*m ≤ M)
    (ha : |x + (i.val:ℝ)*3 - (M:ℝ)*a| ≤ 1)
    (hb : |x + (j.val:ℝ)*3 - (M:ℝ)*b| ≤ 1):i = j:= by
  have h₁:(i.val:ℤ)*3 - j.val*3 - (M:ℤ)*(a-b)≤2:= by
    suffices (i.val:ℝ)*3 - j.val*3 - (M:ℝ)*((a:ℝ)-(b:ℝ))≤2 by exact_mod_cast this
    linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
  have h₂:(j.val:ℤ)*3 - i.val*3 + (M:ℤ)*(a-b)≤2:= by
    suffices (j.val:ℝ)*3 - i.val*3 + (M:ℝ)*((a:ℝ)-(b:ℝ))≤2 by exact_mod_cast this
    linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
  apply Fin.ext
  rcases lt_trichotomy a b with h|rfl|h
  · have h':= mul_le_mul_of_nonneg_left (show a-b ≤ -1 by omega) (Int.ofNat_nonneg M)
    omega
  · simp only [sub_self,mul_zero] at h₁ h₂
    omega
  · have h':= mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega) (Int.ofNat_nonneg M)
    omega
def Detects (G:Type*) [AddCommGroup G]:Prop :=
  ∀ x:G, x≠0 → ∃ f:G →+ ℝ, f x=3
omit [DecidableEq G] in
set_option maxHeartbeats 1600000 in
theorem Detects.avoid (hg:Detects G) (D:Finset G)
    (hm:3*(D.card+1) ≤ M) :
    ∃ u:G →+ ℝ, ∀ x ∈ D, x≠0 → ∀ a:ℤ, 1 < |u x - M * (a:ℝ)|:= by
  choose! F hF using hg
  let U:= fun w:D → Fin (D.card+1)=> fun x=> ∑ i:D, ((w i).val:ℝ) * F i x
  let P:= fun i:D=> fun w=> (i:G)≠0 ∧ ∃ a:ℤ, |U w i - M * (a:ℝ)| ≤ 1
  have h : ∀ i v w, P i v → P i w → (∀ j, j ≠ i → v j = w j) → v i = w i:= by
    intro i v w hv hw he
    obtain ⟨hn,a,ha⟩:= hv
    obtain ⟨_,b,hb⟩:= hw
    unfold U at ha hb
    rw [← sum_erase_add _ _ (mem_univ i), hF _ hn] at ha hb
    have hs:(∑ j ∈ univ.erase i, ((v j).val:ℝ) * F j i) =
        ∑ j ∈ univ.erase i, ((w j).val:ℝ) * F j i :=
      sum_congr rfl fun j hj=> by rw [he j (mem_erase.mp hj).1]
    rw [hs] at ha
    exact avoid_scalar hm ha hb
  obtain ⟨w,hw⟩:= avoid_one_choice (by simp:Fintype.card D < D.card+1) P h
  have hadd : ∀ a b, U w (a+b) = U w a + U w b:= by
    intro a b
    simp only [U,map_add,mul_add,sum_add_distrib]
  refine ⟨AddMonoidHom.mk' _ hadd,?_⟩
  intro x hx hn a
  exact lt_of_not_ge fun h=> hw ⟨x,hx⟩ ⟨hn,a,h⟩
end Erdos89.Additive
end
end
section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A:Finset G} {M m n:ℕ}
-- Rounding
def bucket (x:ℝ):Fin 64 :=
  ⟨⌊64*Int.fract x⌋₊,(Nat.floor_lt (by positivity)).mpr
    (by have:= Int.fract_lt_one x; push_cast; linarith)⟩
theorem bucket_error {x:ℝ} {i:Fin 64} (hi:bucket x = i) :
    |64*(x-⌊x⌋) - i.val| ≤ 1:= by
  subst i
  change |64 * Int.fract x - (⌊64*Int.fract x⌋₊:ℝ)| ≤ 1
  have ht:0≤64 * Int.fract x:= by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
  linarith [Nat.lt_floor_add_one (64*Int.fract x)]
theorem round_fiber (A:Finset G) (u:G →+ ℝ) (M:ℕ) :
    ∃ C:Finset (G × ZMod M), C.image Prod.fst ⊆ A ∧
      A.card≤(C.image Prod.fst).card * 64 ∧
      ∃ y:ℝ, ∀ z ∈ C, ∃ k:ℤ, (k:ZMod M) = z.2 ∧
        |64*(u z.1-k)-y| ≤ 1:= by
  classical
  obtain ⟨i,hi⟩:= large_fiber A (fun x=> bucket (u x))
  let B:= A.filter (fun x=> bucket (u x) = i)
  let C:= B.image (fun x=> (x,(⌊u x⌋:ZMod M)))
  have he:C.image Prod.fst = B:= by simp [C,image_image,Function.comp_def]
  refine ⟨C,he ▸ ?_,?_,i.val,?_⟩
  · exact filter_subset _ _
  · rw [he]
    simpa [B] using hi
  intro z hz
  obtain ⟨x,hx,rfl⟩:= mem_image.mp hz
  exact ⟨⌊u x⌋,rfl,bucket_error (mem_filter.mp hx).2⟩
theorem round_sum {C:Finset (G × ZMod M)} {u:G →+ ℝ} {y:ℝ}
    (h : ∀ z ∈ C, ∃ k:ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
    (n:ℕ) (z:G × ZMod M) (hz:z ∈ n • C) :
    ∃ k:ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-n*y| ≤ n:= by
  induction n generalizing z with
  | zero =>
    rw [zero_smul,Finset.mem_zero] at hz
    subst z
    exact ⟨0, by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hz
    obtain ⟨a,ha,b,hb,rfl⟩:= mem_add.mp hz
    obtain ⟨k,hk,he⟩:= ih _ ha
    obtain ⟨l,hl,hf⟩:= h _ hb
    refine ⟨k+l,by simp [hk,hl],?_⟩
    rw [Prod.fst_add,map_add,Int.cast_add,Nat.cast_succ,abs_le]
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]
theorem round_test {C:Finset (G × ZMod M)} {u:G →+ ℝ} {y:ℝ}
    (h : ∀ z ∈ C, ∃ k:ℤ, (k:ZMod M) = z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
    (z:G × ZMod M) (hz:z∈12 • C - 12 • C) :
    ∃ k:ℤ, (k:ZMod M) = z.2 ∧ |u z.1-k| < 1:= by
  obtain ⟨a,ha,b,hb,rfl⟩:= mem_sub.mp hz
  obtain ⟨k,hk,he⟩:= round_sum h 12 _ ha
  obtain ⟨l,hl,hf⟩:= round_sum h 12 _ hb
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
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A:Finset G} {M m n:ℕ}
-- Graph
theorem diff_sum (A B:Finset G) (n:ℕ):n • (A-B) = n • A - n • B:= by
  induction n with
  | zero=> simp
  | succ n ih =>
    rw [succ_nsmul,ih,succ_nsmul,succ_nsmul]
    ext x
    constructor
    · intro hx
      obtain ⟨_,ha₀,_,hb₀,rfl⟩:= mem_add.mp hx
      obtain ⟨a,ha,b,hb',rfl⟩:= mem_sub.mp ha₀
      obtain ⟨c,hc,d,hd,rfl⟩:= mem_sub.mp hb₀
      exact mem_sub.mpr ⟨_,add_mem_add ha hc,_,add_mem_add hb' hd, by abel⟩
    intro hx
    obtain ⟨_,ha₀,_,hb₀,rfl⟩:= mem_sub.mp hx
    obtain ⟨a,ha,c,hc,rfl⟩:= mem_add.mp ha₀
    obtain ⟨b,hb,d,hd,rfl⟩:= mem_add.mp hb₀
    exact mem_add.mpr ⟨_,sub_mem_sub ha hb,_,sub_mem_sub hc hd, by abel⟩
theorem image_diff (f:G →+ H) (A:Finset G):(A-A).image f = A.image f - A.image f:= by
  ext x
  constructor
  · intro hx
    obtain ⟨_,ha₀,rfl⟩:= mem_image.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩:= mem_sub.mp ha₀
    rw [map_sub]
    exact sub_mem_sub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  intro hx
  obtain ⟨_,ha₀,_,hb₀,rfl⟩:= mem_sub.mp hx
  obtain ⟨a,ha,rfl⟩:= mem_image.mp ha₀
  obtain ⟨b,hb,rfl⟩:= mem_image.mp hb₀
  exact mem_image.mpr ⟨_,sub_mem_sub ha hb,map_sub f _ _⟩
theorem zero_diff (ha:A.Nonempty):0 ∈ A-A:= by
  obtain ⟨a,ha⟩:= ha
  simpa using sub_mem_sub ha ha
theorem diff_comb {a b c:G} (ha:a ∈ n • (A-A)) (hb:b ∈ m • (A-A))
    (hc:c ∈ M • (A-A)):a+b-c∈(n+m+M) • (A-A):= by
  rw [add_nsmul,add_nsmul,sub_eq_add_neg (a+b)]
  refine add_mem_add (add_mem_add ha hb) ?_
  rw [diff_sum] at hc ⊢
  obtain ⟨x,hx,y,hy,rfl⟩:= mem_sub.mp hc
  rw [neg_sub]
  exact sub_mem_sub hy hx
set_option maxHeartbeats 1600000 in
theorem Detects.round_graph (hg:Detects G) (A:Finset G)
    (hm:3*((12 • (A-A)).card+1) ≤ M) :
    ∃ C:Finset (G × ZMod M), C.image Prod.fst ⊆ A ∧
      A.card≤(C.image Prod.fst).card * 64 ∧
      ∀ z∈12 • (C-C), z.1=0 ↔ z.2=0:= by
  obtain ⟨u,hu⟩:= hg.avoid _ hm
  obtain ⟨C,hc,hs,y,hy⟩:= round_fiber A u M
  refine ⟨C,hc,hs,?_⟩
  intro z hz
  have hz₁:z.1∈12 • (A-A):= by
    have h₁:= mem_image_of_mem (AddMonoidHom.fst G (ZMod M)) hz
    rw [image_nsmul,image_diff] at h₁
    exact nsmul_subset_nsmul_left (sub_subset_sub hc hc) h₁
  rw [diff_sum] at hz
  obtain ⟨k,hk,he⟩:= round_test hy z hz
  constructor
  · intro e
    rw [e,map_zero,zero_sub,abs_neg] at he
    have hh : |k| < (1:ℤ):= by exact_mod_cast he
    have hk' : k=0:= by have:= abs_lt.mp hh; omega
    rw [← hk,hk',Int.cast_zero]
  intro e
  rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
  obtain ⟨a,rfl⟩:= hk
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
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A:Finset G} {M m n:ℕ}
-- Model
structure PartialAdd (f:G → H) (A:Finset G):Prop where
  zero:f 0=0
  inj:Set.InjOn f A
  add : ∀ a ∈ A, ∀ b ∈ A, a+b ∈ A → f (a+b) = f a + f b
theorem PartialAdd.mono {f:G → H} {B:Finset G} (h:PartialAdd f A)
    (hb:B ⊆ A):PartialAdd f B :=
  ⟨h.zero,h.inj.mono (show (B:Set G) ⊆ A from hb),
    fun a ha b hb' hab=> h.add a (hb ha) b (hb hb') (hb hab)⟩
theorem graph_projection {R:Finset (G × H)} (h₀:0 ∈ R)
    (h : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 + b.1 = c.1 ↔ a.2 + b.2 = c.2) :
    ∃ f:H → G, PartialAdd f (R.image Prod.snd)∧(R.image Prod.snd).image f ⊆ R.image Prod.fst:= by
  have hs : ∀ y ∈ R.image Prod.snd, ∃ x, (x,y) ∈ R:= by
    intro y hy
    obtain ⟨⟨x,z⟩,hx,rfl⟩:= mem_image.mp hy
    exact ⟨x,hx⟩
  choose! f hf using hs
  have hz:(0:H) ∈ R.image Prod.snd:= mem_image_of_mem _ h₀
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · have he:f 0 + 0=0:= (h _ (hf _ hz) _ h₀ _ h₀).mpr (add_zero _)
    simpa using he
  · intro x hx y hy e
    have he:x+0 = y:= (h _ (hf _ hx) _ h₀ _ (hf _ hy)).mp ((add_zero _).trans e)
    simpa using he
  · intro a ha b hb hab
    exact ((h _ (hf _ ha) _ (hf _ hb) _ (hf _ hab)).mpr rfl).symm
  intro z hz
  obtain ⟨x,hx,rfl⟩:= mem_image.mp hz
  exact mem_image_of_mem _ (hf _ hx)
set_option maxHeartbeats 1600000 in
theorem Detects.model (hg:Detects G) (ha:A.Nonempty)
    (hm:3*((12 • (A-A)).card+1) ≤ M) :
    ∃ B:Finset (ZMod M), A.card ≤ B.card * 64 ∧
      ∃ f:ZMod M → G, PartialAdd f (4 • B - 4 • B) ∧
        (4 • B - 4 • B).image f⊆4 • A - 4 • A:= by
  obtain ⟨C,hc,hs,hk⟩:= hg.round_graph A hm
  have hn:C.Nonempty:= by
    apply nonempty_iff_ne_empty.mpr
    intro e
    rw [e] at hs
    simp at hs
    exact ha.ne_empty hs
  let R:= 4 • (C-C)
  have hz:(0:G × ZMod M) ∈ R:= by simpa [R] using nsmul_mem_nsmul (n:=4) (zero_diff hn)
  have hr : ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, a.1 + b.1 = c.1 ↔ a.2 + b.2 = c.2:= by
    intro a ha b hb c hc
    simpa only [Prod.fst_sub,Prod.fst_add,Prod.snd_sub,Prod.snd_add,sub_eq_zero] using
      hk _ (diff_comb ha hb hc)
  obtain ⟨f,hf,he⟩:= graph_projection hz hr
  let B:= C.image Prod.snd
  have hb:R.image Prod.snd=4 • B - 4 • B:= by
    change R.image (AddMonoidHom.snd G (ZMod M)) = _
    unfold R
    rw [image_nsmul,image_diff,diff_sum]
    rfl
  have ha' : R.image Prod.fst⊆4 • A - 4 • A:= by
    change (4 • (C-C)).image (AddMonoidHom.fst G (ZMod M)) ⊆ _
    rw [image_nsmul,image_diff,diff_sum]
    exact sub_subset_sub (nsmul_subset_nsmul_left hc) (nsmul_subset_nsmul_left hc)
  rw [hb] at hf he
  refine ⟨B,?_,f,hf,he.trans ha'⟩
  have hinj:Set.InjOn Prod.snd (C:Set (G × ZMod M)):= by
    intro x hx y hy e
    have hv:x-y∈12 • (C-C):= by
      apply nsmul_subset_nsmul_right (zero_diff hn) (show 1≤12 by decide)
      rw [one_smul]
      exact sub_mem_sub hx hy
    have hv':= (hk _ hv).mpr (sub_eq_zero.mpr e)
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
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A:Finset G} {M m n:ℕ}
variable {f:G → H} {v:G}
-- Transfer
theorem subset_extend (A:Finset G) (v:G) (m:ℕ):A ⊆ extend A v m :=
  fun b hb=> mem_extend.mpr ⟨0,by simp [interval],b,hb,by simp⟩
theorem PartialAdd.nat (h:PartialAdd f A) (hn : ∀ i:ℕ, i ≤ n → i • v ∈ A) :
    f (n • v) = n • f v:= by
  induction n with
  | zero=> simp [h.zero]
  | succ n ih =>
    have hv:v ∈ A:= by simpa using hn 1 (by omega)
    rw [succ_nsmul,h.add _ (hn _ (by omega)) _ hv,ih (fun i hi=> hn _ (by omega)),succ_nsmul]
    simpa [← succ_nsmul] using hn (n+1) le_rfl
theorem PartialAdd.int (h:PartialAdd f A) {i:ℤ} (hi:i ∈ interval m)
    (hv : ∀ j ∈ interval m, j • v ∈ A):f (i • v) = i • f v:= by
  obtain ⟨n,rfl|rfl⟩:= Int.eq_nat_or_neg i
  · rw [natCast_zsmul,natCast_zsmul]
    apply h.nat
    intro j hj
    rw [← natCast_zsmul]
    apply hv
    simp only [interval,mem_Icc] at hi ⊢
    omega
  have hz:(0:G) ∈ A:= by simpa using hv 0 (by simp [interval])
  have hi' : ∀ j:ℕ, j ≤ n → j • v ∈ A:= by
    intro j hj
    rw [← natCast_zsmul]
    apply hv
    simp only [interval,mem_Icc] at hi ⊢
    omega
  have hm:= hv _ hi
  rw [neg_smul,natCast_zsmul] at hm
  rw [neg_smul,neg_smul,natCast_zsmul,natCast_zsmul,← h.nat hi']
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add _ hm _ (hi' _ le_rfl) (by simpa),neg_add_cancel,h.zero]
theorem PartialAdd.extend_image (h:PartialAdd f (extend A v m)) (ha:0 ∈ A) :
    (extend A v m).image f = extend (A.image f) (f v) m:= by
  have hv : ∀ j ∈ interval m, j • v ∈ extend A v m :=
    fun j hj=> mem_extend.mpr ⟨j,hj,0,ha,add_zero _⟩
  have he (i) (hi:i ∈ interval m) (a) (hx:a ∈ A) :
      f (i • v + a) = i • f v + f a:= by
    rw [h.add _ (hv _ hi) _ (subset_extend _ _ _ hx)
      (mem_extend.mpr ⟨i,hi,a,hx,rfl⟩),h.int hi hv]
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩:= mem_image.mp hx
    obtain ⟨i,hi,a,ha,rfl⟩:= mem_extend.mp hz
    exact mem_extend.mpr ⟨i,hi,f a,mem_image_of_mem _ ha,(he i hi a ha).symm⟩
  intro hx
  obtain ⟨i,hi,b,hb,rfl⟩:= mem_extend.mp hx
  obtain ⟨a,ha,rfl⟩:= mem_image.mp hb
  exact mem_image.mpr ⟨_,mem_extend.mpr ⟨i,hi,a,ha,rfl⟩,he i hi a ha⟩
theorem Boxed.transport (hb:Boxed n A) (hf:PartialAdd f A) :
    Boxed n (A.image f):= by
  induction hb with
  | @base B hz h =>
    refine .base (by simpa [hf.zero] using mem_image_of_mem f hz) ?_
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:= mem_image.mp hb
    refine mem_image.mpr ⟨x-y,h x hx y hy,eq_sub_iff_add_eq.mpr ?_⟩
    rw [← hf.add _ (h x hx y hy) _ hy (by simpa),sub_add_cancel]
  | @step k B v m h he ih =>
    have hm:= hf.mono (subset_extend _ _ _)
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
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A:Finset G} {M m n:ℕ}
open Real
-- Sanders
structure Small (A:Finset G) (k:ℕ):Prop where
  pos:0 < k
  nonempty:A.Nonempty
  diff:((A-A).card:ℝ) ≤ exp k * A.card
variable {k:ℕ}
theorem Small.growth (h:Small A k) (m n:ℕ) :
    ((m • A - n • A).card:ℝ) ≤ exp (((m:ℝ)+n)*k) * A.card:= by
  have ha:(0:ℝ) < A.card:= by exact_mod_cast card_pos.mpr h.nonempty
  have hh:= (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A m n)
  push_cast at hh
  apply hh.trans
  rw [← Nat.cast_add,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ ha).mpr h.diff) _) ha.le
set_option maxHeartbeats 1600000 in
theorem Small.model (h:Small A k) (hg:Detects G) :
    ∃ M:ℕ, ∃ _:NeZero M, ∃ B:Finset (ZMod M), Dense B (512*k) ∧
      A.card ≤ B.card * 64 ∧ ∃ f:ZMod M → G, PartialAdd f (4 • B - 4 • B) ∧
        (4 • B - 4 • B).image f⊆4 • A - 4 • A:= by
  let D:= 12 • (A-A)
  let M:= 3*(D.card+1)
  have hM:NeZero M:= ⟨by unfold M; omega⟩
  obtain ⟨B,hb,hf⟩:= hg.model h.nonempty (le_refl M)
  refine ⟨M,hM,B,?_,hb,hf⟩
  have hd:(D.card:ℝ) ≤ exp (24*k) * A.card:= by
    simpa only [D,diff_sum,Nat.cast_ofNat,show (12:ℝ)+12=24 by norm_num]
      using h.growth 12 12
  have hh:(1:ℝ) ≤ D.card:= by
    exact_mod_cast card_pos.mpr (show D.Nonempty from (h.nonempty.sub h.nonempty).nsmul)
  have hk:(1:ℝ) ≤ k:= by exact_mod_cast h.pos
  have hc:(384:ℝ) ≤ exp (40*k):= by
    have he:(41:ℝ) ≤ exp (20*k) * 2:= by linarith [add_one_le_exp (20*k)]
    rw [show 40*(k:ℝ)=20*k + 20*k by ring,Real.exp_add]
    nlinarith
  unfold Dense
  rw [ZMod.card]
  calc
    (M:ℝ)≤6 * D.card:= by unfold M; push_cast; linarith
    _≤6 * (exp (24*k) * (B.card*64)):= by
      gcongr
      exact hd.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (exp_pos _).le)
    _=384 * exp (24*k) * B.card:= by ring
    _ ≤ exp (40*k) * exp (24*k) * B.card:= by gcongr
    _ = exp (((512*k:ℕ):ℝ)/8) * B.card:= by
      rw [← Real.exp_add]
      push_cast
      ring_nf
def rankBound (k:ℕ):ℕ:= 262144 * (512*k)^4
def loss (k:ℕ):ℝ:= 64 * (rankBound k:ℝ)^2
theorem rankBound_ge (k:ℕ):k ≤ rankBound k:= by
  unfold rankBound
  exact (Nat.le_mul_of_pos_left _ (by decide:0 < 512)).trans
    ((Nat.le_self_pow (by decide:(4:ℕ)≠0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))
set_option maxHeartbeats 1600000 in
theorem Small.progression (h:Small A k) (hg:Detects G) :
    ∃ r ≤ rankBound k, ∃ U⊆4 • A - 4 • A, Boxed r U ∧
      (A.card:ℝ) ≤ exp (loss k) * U.card:= by
  obtain ⟨M,i,B,hd,hb,f,hf,he⟩:= h.model hg
  have hp:= h.pos
  obtain ⟨r,hr,T,ht,hT,hc⟩:= hd.progression (by omega)
  have h₁:= hf.mono ht
  refine ⟨r,hr,T.image f,(image_mono f ht).trans he,hT.transport h₁,?_⟩
  rw [card_image_iff.mpr h₁.inj]
  have h₂:(A.card:ℝ)≤(Fintype.card (ZMod M):ℝ)*64:= by
    exact_mod_cast hb.trans (Nat.mul_le_mul_right _ (card_le_univ B))
  have h₃:(64:ℝ) ≤ exp (32 * (rankBound k:ℝ)^2):= by
    have ht:(1:ℝ) ≤ rankBound k:= by exact_mod_cast hp.trans_le (rankBound_ge k)
    rw [show 32*(rankBound k:ℝ)^2=16*(rankBound k:ℝ)^2 + 16*(rankBound k:ℝ)^2 by ring,
      Real.exp_add]
    have hu:= add_one_le_exp (16 * (rankBound k:ℝ)^2)
    have:8 ≤ exp (16 * (rankBound k:ℝ)^2):= by nlinarith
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
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    {A:Finset G} {M m n:ℕ}
open Real
variable {k:ℕ}
omit [DecidableEq G] in
-- LongSide
theorem Detects.of_hom (h : ∀ x:G, x≠0 → ∃ f:G →+ ℝ, f x≠0) :
    Detects G:= by
  intro x hx
  obtain ⟨f,hf⟩:= h x hx
  refine ⟨(3 / f x) • f,?_⟩
  rw [AddMonoidHom.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hf]
theorem detects_grid (ι:Type*):Detects (ι → ℤ):= by
  apply Detects.of_hom
  intro x hx
  obtain ⟨i,hi⟩:= Function.ne_iff.mp hx
  refine ⟨AddMonoidHom.mk' (fun a=> (a i:ℝ)) (by simp),?_⟩
  simpa using hi
theorem Detects.singleton (hg:Detects G) (hz:0 ∈ A)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a-b ∈ A):A = {0}:= by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hz)
  intro x hx
  apply mem_singleton.mpr
  by_contra he
  obtain ⟨f,hf⟩:= hg _ he
  obtain ⟨y,hy,hm⟩:= exists_max_image A f ⟨0,hz⟩
  have hl:= hm _ (hs _ hy _ (hs _ hz _ hx))
  rw [map_sub,map_sub,map_zero,hf] at hl
  linarith
theorem Small.cover (hg:Detects G) (h:Small A k) :
    ∃ r ≤ rankBound k, ∃ U⊆4 • A - 4 • A, Boxed r U ∧
      (A.card:ℝ) ≤ exp (loss k) * U.card ∧
      ∃ F ⊆ A, (F.card:ℝ) ≤ exp (9*k + loss k) ∧ A ⊆ F + (U-U):= by
  obtain ⟨r,hr,U,hu,hU,hc⟩:= h.progression hg
  refine ⟨r,hr,U,hu,hU,hc,ruzsa_covering_add ⟨0,hU.zero_mem⟩ ?_⟩
  have hs:A + U⊆5 • A - 4 • A:= by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩:= mem_add.mp hx
    obtain ⟨c,hc',d,hd,rfl⟩:= mem_sub.mp (hu hb)
    rw [← add_sub_assoc]
    apply sub_mem_sub _ hd
    rw [show 5=4+1 by decide, succ_nsmul,add_comm]
    exact add_mem_add ha hc'
  have hv:((5 • A - 4 • A).card:ℝ) ≤ exp (9*k) * A.card:= by
    simpa only [Nat.cast_ofNat,show (5:ℝ)+4=9 by norm_num] using h.growth 5 4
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
variable {P:Finset ℂ} {z:ℂ → ℂ} {ρ C H δ:ℝ}
open scoped Pointwise
variable {R T s v:ℝ}
-- GridExtraction
theorem loss_card {E:Finset ℂ} (h:E ⊆ P) :
    ((P \ E).card:ℝ) + E.card = P.card:= by exact_mod_cast card_sdiff_add_card_eq_card h
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P:Finset ℂ} {z:ℂ → ℂ} {ρ C H δ:ℝ}
open Erdos89.Additive
variable {q p y:ℝ} {N d:ℕ}
-- LargeScale
structure Large (N:ℕ) (q:ℝ) (C:ℝ):Prop where
  pos:0 < N
  size:10^15 ≤ q
  log:L N = exp (100*q)
  scale:exp (8*q) < Real.log N
  const:Cap C q
open Filter
set_option maxHeartbeats 1600000 in
theorem eventually_large (C:ℝ) (hc:0 ≤ C) :
    ∀ᶠ N:ℕ in atTop, Large N (W N / 100) C:= by
  have ht:= tendsto_W.atTop_div_const (by norm_num:(0:ℝ) < 100)
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (10^15)),
    (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop C)] with N hn hq hc'
  let q:= W N/100
  have he:L N = exp (100*q):= by
    rw [show 100*q = W N by unfold q;ring,W,exp_log (L_pos (by omega))]
  refine ⟨by omega,hq,he,?_,hc,hc'⟩
  have h₁:= L_le_log hn
  rw [he] at h₁
  have h₂:2 * exp (8*q) < exp (100*q):= by
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    change 10^15 ≤ q at hq
    linarith
  change exp (8*q) < _
  linarith
theorem Large.ge (h:Large N q C):1 ≤ q:= by linarith [h.size]
theorem Large.posq (h:Large N q C):0 < q:= by linarith [h.ge]
theorem Large.num (h:Large N q C):Cap N (Real.log N) :=
  ⟨Nat.cast_nonneg _,(exp_log (Nat.cast_pos.mpr h.pos)).symm.le⟩
theorem Large.card (h:Large N q C):(N:ℝ) = exp (Real.log N):= h.num.le.antisymm
    (exp_log (Nat.cast_pos.mpr h.pos)).le
theorem Large.distances (h:Large P.card q C) (hp:ratio P≤1) :
    Cap (distinctDistances P) (Real.log P.card - 50*q):= by
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [exp_sub,← h.card]
  have ht:= (ratio_le_iff h.pos 1).mp hp
  rw [one_mul,h.log,← Real.exp_half,show 100*q/2=50*q by ring] at ht
  exact ht
theorem Large.q_cap (h:Large N q C):Cap q (q/128):= by
  refine ⟨h.posq.le,?_⟩
  rw [show q/128 = q/256 + q/256 by ring,Real.exp_add]
  have ht:= Real.add_one_le_exp (q/256)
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
variable {P:Finset ℂ} {z:ℂ → ℂ} {ρ C H δ:ℝ}
open Erdos89.Additive
variable {q p y:ℝ} {N d:ℕ}
-- BudgetScale
theorem Large.poly (h:Large N q C):10^7*q ≤ exp q:= by
  have:= h.q_cap
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size]
theorem Large.big (h:Large N q C):10^7*q < Real.log N :=
  h.poly.trans_lt ((exp_le_exp.mpr (by linarith [h.ge]:q≤8*q)).trans_lt h.scale)
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P:Finset ℂ} {z:ℂ → ℂ} {ρ C H δ:ℝ}
open Erdos89.Additive
variable {q p y:ℝ} {N d:ℕ}
variable {S U:Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}
variable {R:Finset Comparison} {g:Motion} {T M b:ℝ}
-- Pruning
structure Regime (P:Finset ℂ) (q C:ℝ):Prop extends Large P.card q C where
  ratio_le:ratio P≤1
  incidences:SparseCount C
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P:Finset ℂ} {z:ℂ → ℂ} {ρ C H δ:ℝ}
open Erdos89.Additive
variable {q p y:ℝ} {N d:ℕ}
variable {S U:Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}
variable {R:Finset Comparison} {g:Motion} {T M b:ℝ}
-- Heights
def level (q j:ℝ):= exp (j*q/10000)
theorem level_pos (q j:ℝ):0 < level q j:= exp_pos _
variable {j k:ℝ}
theorem Large.very_small (h:Large N q C):Cap q (q/1000000):= by
  refine ⟨h.posq.le,?_⟩
  rw [show q/1000000 = q/2000000 + q/2000000 by ring,Real.exp_add]
  have ht:= Real.add_one_le_exp (q/2000000)
  nlinarith [h.size]
theorem Large.next (h:Large N q C) (j:ℝ) :
    10^12 * level q j ≤ level q (j+1):= by
  unfold level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size]
theorem Large.level_mono (h:Large N q C) (hj:j ≤ k):level q j ≤ level q k :=
  Real.exp_le_exp.mpr (by gcongr; exact h.posq.le)
theorem Large.level_ge (h:Large N q C) (hj:1 ≤ j):10^12 * q ≤ level q j:= by
  apply le_trans _ (h.level_mono hj)
  have:= h.very_small
  unfold level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast);linarith [h.size]
theorem Large.step (h:Large N q C) (hj:j+1 ≤ k) :
    10^12*level q j ≤ level q k:= (h.next j).trans (h.level_mono hj)
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Scale
open Motion Real
variable {P:Finset ℂ} {z:ℂ → ℂ} {ρ C H δ:ℝ}
open Erdos89.Additive
variable {q p y:ℝ} {N d:ℕ}
variable {S U:Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}
variable {ι:Type*} [Fintype ι] {f b:ι → ℂ}
    {I:Finset ι} {i:ι} {g:Motion} {x y' : ℂ}
variable {w:ι → ι → ℂ} {D B:ℝ}
variable {m:ℕ}
-- FrameSize
def Size (q:ℝ) (ι:Type*) [Fintype ι]:= Cap (Fintype.card ι) (q/10000)
set_option maxHeartbeats 1600000 in
theorem Size.sub (h:Size q ι) (I:Finset ι):Cap I.card (q/10000) :=
  ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (card_le_univ I)).trans (Cap.le h)⟩
end Erdos89.Scale
end
end
section
noncomputable section
open Finset
open scoped Classical
namespace Erdos89.Digits
open Erdos89.Additive
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D:Module.End ℝ V} {m N:ℕ} {A B:ℝ} {w s:ℕ → ℝ} {u:V}
-- DigitVolume
structure Relation (D:Module.End ℝ V) (m:ℕ) (w:ℕ → ℝ) (A:ℝ):Prop where
  pos:0 < m
  nonneg:0 ≤ A
  coeff : ∀ j < m, |w j| ≤ A
  identity : ∀ x, x = ∑ j ∈ range m, w j • ((D ^ (j+1)) x)
def Allowed (m N:ℕ) (A:ℝ) (s:ℕ → ℝ) :=
  |s 0| ≤ N ∧ ∀ j:ℕ, 0 < j → |s j| ≤ ((m-j:ℕ):ℝ)*A
def next (w s:ℕ → ℝ) (m j:ℕ) :=
  if j < m then s (j+1) + (s 0 - (⌊s 0⌋:ℝ))*w j else 0
theorem floor_mem {t:ℝ} (ht : |t| ≤ N) : ⌊t⌋ ∈ interval N:= by
  rw [interval,mem_Icc]
  obtain ⟨h₁,h₂⟩:= abs_le.mp ht
  constructor
  · exact Int.le_floor.mpr (by push_cast;exact h₁)
  have hh:= Int.floor_le_floor h₂
  simpa using hh
theorem Allowed.bound (hs:Allowed m N A s) (hA:0 ≤ A) (hN:(m:ℝ)*A ≤ N) (j:ℕ) :
    |s j| ≤ N:= by
  by_cases hj:j=0
  · exact hj.symm ▸ hs.1
  exact (hs.2 j (by omega)).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m j) hA).trans hN)
theorem Allowed.carry (hs:Allowed m N A s) (h:Relation D m w A) (j:ℕ) :
    |next w s m j| ≤ ((m-j:ℕ):ℝ)*A:= by
  unfold next
  split_ifs with hj
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hr : |s 0 - (⌊s 0⌋:ℝ)| ≤ 1:= by
      rw [abs_le]; constructor <;> linarith [Int.floor_le (s 0),Int.lt_floor_add_one (s 0)]
    have he:m-j = m-(j+1)+1:= by omega
    rw [he,Nat.cast_add,Nat.cast_one,add_mul]
    exact add_le_add (hs.2 _ (by omega))
      (mul_le_mul hr (h.coeff _ hj) (abs_nonneg _) zero_le_one)
  rw [abs_zero]
  exact mul_nonneg (Nat.cast_nonneg _) h.nonneg
theorem Allowed.step (hs:Allowed m N A s) (h:Relation D m w A) (hN:(m:ℝ)*A ≤ N) :
    Allowed m N A (next w s m) :=
  ⟨(hs.carry h 0).trans (by simpa using hN),fun j _=> hs.carry h j⟩
def value (D:Module.End ℝ V) (u:V) (m:ℕ) (s:ℕ → ℝ) :=
  ∑ j ∈ range m, s j • ((D ^ j) u)
theorem Allowed.zero_end (hs:Allowed m N A s) (hm:0 < m):s m=0:= by
  have he:= hs.2 m hm
  simpa using he
theorem Allowed.shift (hs:Allowed m N A s) (hm:0 < m) (D:Module.End ℝ V) (u:V) :
    (∑ j ∈ range m, s (j+1) • ((D ^ (j+1)) u)) + s 0 • u = value D u m s:= by
  have he:= sum_range_succ' (fun j=> s j • ((D ^ j) u)) m
  rw [sum_range_succ] at he
  simpa only [value,hs.zero_end hm,zero_smul,add_zero,pow_zero,Module.End.one_apply]
    using he.symm
theorem Allowed.decompose (hs:Allowed m N A s) (h:Relation D m w A) (u:V) :
    value D u m s = ⌊s 0⌋ • u + D (value D u m (next w s m)):= by
  have hh :
      D (value D u m (next w s m)) =
        (∑ j ∈ range m, s (j+1) • ((D ^ (j+1)) u)) + (s 0 - (⌊s 0⌋:ℝ)) • u:= by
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
theorem pow_le {r:ℝ} (h : ∀ x, ‖D x‖ ≤ r * ‖x‖) (hr:0 ≤ r)
    (j:ℕ) (u:V) : ‖(D^j) u‖ ≤ r^j * ‖u‖:= by
  induction j with
  | zero=> simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hr)
theorem Allowed.size (hs:Allowed m N A s) (hA:0 ≤ A) (hN:(m:ℝ)*A ≤ N)
    (hd : ∀ x, ‖D x‖ ≤ ‖x‖) (hu:(N:ℝ)*‖u‖ ≤ B) :
    ‖value D u m s‖ ≤ m*B:= by
  unfold value
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  have he (j:ℕ) : ‖(D^j) u‖ ≤ ‖u‖:= by
    simpa using pow_le (D:=D) (r:=1) (by simpa) zero_le_one j u
  apply le_trans (sum_le_card_nsmul _ _ B ?_)
  · rw [card_range]
  intro j _
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (hs.bound hA hN j) (he j) (norm_nonneg _) (Nat.cast_nonneg _)).trans hu
def segment (u:V) (N:ℕ):Set V:= {x | ∃ t:ℝ, |t| ≤ N ∧ t • u = x}
def lineBody (D:Module.End ℝ V) (u:V) (m N:ℕ) (A:ℝ):Set V :=
  {x | ∃ s:ℕ → ℝ, Allowed m N A s ∧ value D u m s = x}
theorem Relation.segment_subset (h:Relation D m w A) :
    segment u N ⊆ lineBody D u m N A:= by
  rintro _ ⟨t,ht,rfl⟩
  let s:ℕ → ℝ:= fun j=> if j=0 then t else 0
  have hs:Allowed m N A s:= by
    refine ⟨by simpa [s] using ht,fun j hj=> ?_⟩
    simp only [s,if_neg (ne_of_gt hj),abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) h.nonneg
  refine ⟨s,hs,?_⟩
  unfold value
  rw [sum_eq_single_of_mem 0 (mem_range.mpr h.pos)]
  · simp [s]
  intro j _ hj
  simp [s,hj]
theorem Relation.line_step (h:Relation D m w A) (hN:(m:ℝ)*A ≤ N)
    {x:V} (hx:x ∈ lineBody D u m N A) :
    ∃ i ∈ interval N, ∃ y ∈ lineBody D u m N A, x = i • u + D y:= by
  obtain ⟨s,hs,rfl⟩:= hx
  exact ⟨_,floor_mem hs.1,_,⟨_,hs.step h hN,rfl⟩,hs.decompose h u⟩
end Erdos89.Digits
end
noncomputable section
open Finset Erdos89.Additive
open scoped Classical Pointwise
namespace Erdos89.Digits
variable {V G:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G] [DecidableEq G]
    {D:Module.End ℝ V} {m N k:ℕ} {A B:ℝ} {w:ℕ → ℝ} {u:V}
    {U F:Finset G} {K T:Set V} {φ:G →+ V}
theorem segment_eq (u:V) (N:ℕ) :
    segment u N=(LinearMap.toSpanSingleton ℝ V u) '' Set.Icc (-(N:ℝ)) N:= by
  ext x
  simp [segment, Set.mem_image,abs_le]
theorem segment_convex:Convex ℝ (segment u N):= by
  rw [segment_eq]
  exact (convex_Icc _ _).linear_image _
theorem segment_compact:IsCompact (segment u N):= by
  rw [segment_eq]
  exact isCompact_Icc.image (show Continuous (fun t:ℝ=> t • u) by fun_prop)
theorem segment_neg {x:V} (hx:x ∈ segment u N) : -x ∈ segment u N:= by
  obtain ⟨t,ht,rfl⟩:= hx
  exact ⟨-t,by simpa using ht,neg_smul _ _⟩
theorem segment_zero:(0:V) ∈ segment u N:= ⟨0,by simp,zero_smul ..⟩
structure Body (D:Module.End ℝ V) (φ:G →+ V) (U F:Finset G)
    (K T:Set V) (b:ℝ):Prop where
  compact:IsCompact K
  convex:Convex ℝ K
  zero:0 ∈ K
  neg : ∀ x ∈ K, -x ∈ K
  sub:K ⊆ T
  bounded : ∀ x ∈ T, ‖x‖ ≤ b
  cover : ∀ z ∈ U, ∃ f ∈ F, φ z - φ f ∈ K
  step : ∀ x ∈ T, ∃ z ∈ U, ∃ y ∈ T, x = φ z + D y
omit [DecidableEq G] in
theorem base (D:Module.End ℝ V) (φ:G →+ V) :
    Body D φ {0} {0} {0} {0} 0:= by
  exact ⟨isCompact_singleton,convex_singleton _,rfl,by simp,Set.Subset.rfl,by simp,by simp,by simp⟩
theorem Body.short (h:Body D φ U F K T B) (v:G) (n:ℕ) :
    Body D φ (extend U v n) (extend F v n) K T B:= by
  refine ⟨h.compact,h.convex,h.zero,h.neg,h.sub,h.bounded,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi,t,ht,rfl⟩:= mem_extend.mp hz
    obtain ⟨f,hf,he⟩:= h.cover _ ht
    exact ⟨_,mem_extend.mpr ⟨i,hi,f,hf,rfl⟩,by simpa only [map_add,add_sub_add_left_eq_sub] using he⟩
  intro x hx
  obtain ⟨z,hz,y,hy,he⟩:= h.step _ hx
  exact ⟨z,subset_extend _ _ _ hz,y,hy,he⟩
set_option maxHeartbeats 1600000 in
theorem Body.long (h:Body D φ U F K T B) (v:G) (n:ℕ) (hw:Relation D m w A)
    (hn:(m:ℝ)*A ≤ n) (hd : ∀ x, ‖D x‖ ≤ ‖x‖) {b:ℝ} (hb:(n:ℝ)*‖φ v‖ ≤ b) :
    Body D φ (extend U v n) F (segment (φ v) n + K) (lineBody D (φ v) m n A + T)
      (m*b+B):= by
  refine ⟨segment_compact.add h.compact,segment_convex.add h.convex,
    by simpa using Set.add_mem_add (segment_zero (u:=φ v) (N:=n)) h.zero,?_,
    Set.add_subset_add hw.segment_subset h.sub,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,c,hc,rfl⟩:= Set.mem_add.mp hx
    simpa only [neg_add] using Set.add_mem_add (segment_neg ha) (h.neg _ hc)
  · intro x hx
    obtain ⟨a,⟨s,hs,rfl⟩,c,hc,rfl⟩:= Set.mem_add.mp hx
    exact norm_add_le_of_le (hs.size hw.nonneg hn hd hb) (h.bounded _ hc)
  · intro z hz
    obtain ⟨i,hi,t,ht,rfl⟩:= mem_extend.mp hz
    obtain ⟨f,hf,he⟩:= h.cover _ ht
    refine ⟨f,hf,?_⟩
    rw [map_add,map_zsmul,add_sub_assoc]
    exact Set.add_mem_add ⟨(i:ℝ),interval_abs hi,Int.cast_smul_eq_zsmul ..⟩ he
  intro x hx
  obtain ⟨a,ha,c,hc,rfl⟩:= Set.mem_add.mp hx
  obtain ⟨i,hi,l,hl,h₁⟩:= hw.line_step hn ha
  obtain ⟨z,hz,y,hy,h₂⟩:= h.step c hc
  refine ⟨_,mem_extend.mpr ⟨i,hi,z,hz,rfl⟩,_,Set.add_mem_add hl hy,?_⟩
  rw [h₁,h₂,map_add,map_add,map_zsmul]
  abel
omit [DecidableEq G] in
theorem Body.mono (h:Body D φ U F K T B) {b:ℝ} (hb:B ≤ b) :
    Body D φ U F K T b :=
  {h with bounded:= fun _ hx=> (h.bounded _ hx).trans hb}
set_option maxHeartbeats 1600000 in
theorem Relation.body (h:Relation D m w A) (hd : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hN:(m:ℝ)*A ≤ N) (hg:Detects G) (hu:Boxed k U) (φ:G →+ V)
    (hb : ∀ z ∈ U, ‖φ z‖ ≤ B) :
    ∃ F K T, F.card≤(2*N+1)^k ∧ Body D φ U F K T (k*(m:ℝ)*B):= by
  induction hu with
  | base hz hs =>
    rw [hg.singleton hz hs]
    exact ⟨{0},{0},{0},by simp,by simpa using base D φ⟩
  | @step k U v n hu _ ih =>
    obtain ⟨F,K,T,hf,ht⟩:= ih (fun z hz=> hb z (subset_extend _ _ _ hz))
    have h₁:(n:ℝ)*‖φ v‖ ≤ B:= by
      have hn:(n:ℤ) ∈ interval n:= by simp [interval]
      have hv:= hb _ (mem_extend.mpr ⟨n,hn,0,hu.zero_mem,rfl⟩)
      simpa only [add_zero,map_zsmul,norm_zsmul ℝ,Int.cast_natCast,Real.norm_natCast] using hv
    have h₂:0 ≤ B:= (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans h₁
    by_cases hn:N ≤ n
    · refine ⟨F,segment (φ v) n + K,lineBody D (φ v) m n A + T,hf.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)),?_⟩
      have ht':= ht.long v n h (hN.trans (Nat.cast_le.mpr hn)) hd h₁
      convert ht' using 1
      push_cast
      ring
    refine ⟨extend F v n,K,T,?_,(ht.short v n).mono ?_⟩
    · have he:(extend F v n).card≤(2*n+1)*F.card :=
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
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι:Type*}
    {D:Module.End ℝ V} {A B:ℝ} {m:ℕ}
def factor (m:ℕ) (w:ℕ → ℂ) (a:ℂ) (j:ℕ) :=
  (if j ≤ m then w j else 0) - (if j=0 then 0 else w (j-1) * a)
theorem factor_bound {w:ℕ → ℂ} {a:ℂ} (hw : ∀ j, ‖w j‖ ≤ B) (ha : ‖a‖ ≤ A)
    (j:ℕ) : ‖factor m w a j‖ ≤ B*(1+A):= by
  have h₁:0 ≤ B:= (norm_nonneg _).trans (hw j)
  have h₂:0 ≤ A:= (norm_nonneg _).trans ha
  rw [mul_add,mul_one]
  apply norm_sub_le_of_le
  · split_ifs
    · exact hw _
    simpa using h₁
  split_ifs
  · simpa using mul_nonneg h₁ h₂
  rw [norm_mul]
  exact mul_le_mul (hw _) ha (norm_nonneg _) h₁
theorem factor_eval (m:ℕ) (w:ℕ → ℂ) (a z:ℂ) :
    ∑ j ∈ range (m+1+1), factor m w a j * z^j =
      (∑ j ∈ range (m+1), w j * z^j) * (1-a*z):= by
  simp only [factor,sub_mul,sum_sub_distrib,mul_sub,mul_one]
  congr 1
  · rw [sum_range_succ,if_neg (by omega : ¬m+1 ≤ m),zero_mul,add_zero]
    refine sum_congr rfl fun j hj=> ?_
    rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [sum_range_succ',if_pos rfl,zero_mul,add_zero,sum_mul]
  refine sum_congr rfl fun j _=> ?_
  rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,pow_succ]
  ring
theorem polynomial (F:Finset ℂ)
    (hf : ∀ z ∈ F, z≠0 ∧ ‖z⁻¹‖ ≤ A) :
    ∃ w:ℕ → ℂ, w 0=1∧(∀ j, ‖w j‖ ≤ (1+A)^F.card) ∧
      ∀ z ∈ F, (∑ j ∈ range (F.card+1), w j * z^j)=0:= by
  induction F using Finset.induction_on with
  | empty=> exact ⟨fun _=> 1,rfl,by simp,by simp⟩
  | @insert z F hz ih =>
    obtain ⟨w,h₀,hw,he⟩:= ih fun z hz=> hf z (mem_insert_of_mem hz)
    obtain ⟨hne,hz'⟩:= hf _ (mem_insert_self _ _)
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
theorem real_root {w:ℕ → ℂ} {z:ℂ}
    (h : ∑ j ∈ range (m+1), w j * z^j=0)
    (h' : ∑ j ∈ range (m+1), w j * (conj z)^j=0) :
    ∑ j ∈ range (m+1), ((w j).re:ℂ) * z^j=0:= by
  have hh:= congrArg (starRingEnd ℂ) h'
  simp only [map_sum,map_mul,map_pow,Complex.conj_conj,map_zero] at hh
  have he:= congrArg₂ (· + ·) h hh
  rw [← sum_add_distrib,zero_add] at he
  apply (mul_right_injective₀ (show (2:ℂ)≠0 by norm_num))
  dsimp only
  rw [mul_zero,← he,mul_sum]
  refine sum_congr rfl fun j _=> ?_
  rw [← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc]
theorem weights (F:Finset ℂ)
    (hf : ∀ z ∈ F, z≠0 ∧ ‖z⁻¹‖ ≤ A)
    (hc : ∀ z ∈ F, conj z ∈ F) :
    ∃ w:ℕ → ℝ, (∀ j, |w j| ≤ (1+A)^F.card) ∧
      ∀ z ∈ F, (∑ j ∈ range F.card, (w j:ℂ) * z^(j+1))=1:= by
  obtain ⟨v,hv,hb,he⟩:= polynomial F hf
  refine ⟨fun j=> -(v (j+1)).re,fun j=> ?_,fun z hz=> ?_⟩
  · rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (hb _)
  have hr:= real_root (he z hz) (he _ (hc z hz))
  rw [sum_range_succ',hv] at hr
  simp only [Complex.one_re,Complex.ofReal_one,pow_zero,mul_one] at hr
  simp only [Complex.ofReal_neg,neg_mul,sum_neg_distrib]
  exact (neg_eq_iff_add_eq_zero.mpr hr)
structure Spectrum (D:Module.End ℝ V) (f:ι → V →ₗ[ℝ] ℂ) (e:ι → ℂ):Prop where
  separates : ∀ x y, (∀ i, f i x = f i y) → x = y
  intertwine : ∀ i x, f i (D x) = e i * f i x
variable {f:ι → V →ₗ[ℝ] ℂ} {e:ι → ℂ}
theorem Spectrum.power (h:Spectrum D f e) (i:ι) (j:ℕ) (x:V) :
    f i ((D^j) x) = e i ^ j * f i x:= by
  induction j with
  | zero=> simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,h.intertwine,ih,pow_succ',mul_assoc]
set_option maxHeartbeats 1600000 in
theorem Spectrum.relation (h:Spectrum D f e) [Fintype ι] [Nonempty ι]
    (ha:0 ≤ A) (he : ∀ i, (e i)≠0 ∧ ‖(e i)⁻¹‖ ≤ A) :
    ∃ m≤2*Fintype.card ι, ∃ w, Relation D m w ((1+A)^m):= by
  let S:= univ.image e
  let F:= S ∪ S.image (starRingEnd ℂ)
  have hn:S.Nonempty:= univ_nonempty.image e
  have hm:F.card≤2*Fintype.card ι:= by
    have h₁:S.card ≤ Fintype.card ι:= card_image_le.trans_eq card_univ
    have h₂:(S.image (starRingEnd ℂ)).card ≤ S.card:= card_image_le
    exact (card_union_le _ _).trans (by omega)
  have hs : ∀ z ∈ S, z≠0 ∧ ‖z⁻¹‖ ≤ A:= by
    intro z hz
    obtain ⟨i,_,rfl⟩:= mem_image.mp hz
    exact he i
  have ht : ∀ z ∈ F, z≠0 ∧ ‖z⁻¹‖ ≤ A:= by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact hs z hz
    obtain ⟨v,hv,rfl⟩:= mem_image.mp hz
    simpa [norm_inv] using hs v hv
  have hc : ∀ z ∈ F, conj z ∈ F:= by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact mem_union_right _ (mem_image_of_mem _ hz)
    obtain ⟨v,hv,rfl⟩:= mem_image.mp hz
    rw [Complex.conj_conj]
    exact mem_union_left _ hv
  obtain ⟨w,hw,hr⟩:= weights F ht hc
  refine ⟨F.card,hm,w,card_pos.mpr (hn.mono subset_union_left),by positivity,
    fun j _=> hw j,fun x=> ?_⟩
  apply h.separates
  intro i
  have hi:= hr (e i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  rw [map_sum]
  simp only [map_smul,Complex.real_smul,h.power,← mul_assoc,← sum_mul,hi,one_mul]
end Erdos89.Digits
end
noncomputable section
open Finset Erdos89.Additive
open scoped Classical Pointwise
namespace Erdos89.Digits
variable {V G:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G]
    {D:Module.End ℝ V} {m N k:ℕ} {A B r L:ℝ} {w:ℕ → ℝ}
    {X U F H:Finset G} {K T:Set V} {φ:G →+ V}
def Wide (X:Finset G) (φ:G →+ V) (L r:ℝ) :=
  ∀ f:V →L[ℝ] ℝ, ‖f‖ = 1 → ∀ C:Finset ℝ, (C.card:ℝ) ≤ L →
    ∃ x ∈ X, ∀ c ∈ C, r < |f (φ x) - c|
theorem separate {x:V} (hk:IsCompact K) (hc:Convex ℝ K)
    (hz:0 ∈ K) (hn : ∀ y ∈ K, -y ∈ K) (hx:x ∉ K) :
    ∃ f:V →L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ y ∈ K, |f y| ≤ ‖x‖:= by
  obtain ⟨g,a,hg,ha⟩:= geometric_hahn_banach_closed_point hc hk.isClosed hx
  have he:g≠0:= by
    intro he
    have:= (hg 0 hz).trans ha
    simp [he] at this
  have hp:= norm_pos_iff.mpr he
  let f:V →L[ℝ] ℝ:= ‖g‖⁻¹ • g
  have hf : ‖f‖ = 1:= by
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have ht (y) (hy:y ∈ K):f y ≤ ‖x‖:= by
    have hl:f y ≤ f x :=
      mul_le_mul_of_nonneg_left ((hg _ hy).trans ha).le (inv_nonneg.mpr hp.le)
    apply hl.trans
    simpa only [hf,one_mul] using (le_abs_self (f x)).trans (f.le_opNorm x)
  refine ⟨f,hf,fun y hy=> abs_le.mpr ⟨?_,ht _ hy⟩⟩
  simpa using neg_le_neg (ht _ (hn _ hy))
variable [DecidableEq G]
set_option maxHeartbeats 1600000 in
theorem Body.ball (h:Body D φ U F K T B) (hw:Wide X φ L (2*r))
    (hx:X ⊆ H + (U-U)) (hc:(H.card:ℝ) * F.card ^ 2 ≤ L) :
    Metric.closedBall 0 r ⊆ T:= by
  intro x hxr
  have hx' : ‖x‖ ≤ r:= by simpa using hxr
  apply h.sub
  by_contra he
  obtain ⟨f,hf,hk⟩:= separate h.compact h.convex h.zero h.neg he
  let C:= (H + (F-F)).image (fun b=> f (φ b))
  have hC:(C.card:ℝ) ≤ L:= by
    have ht:C.card ≤ H.card * (F.card * F.card):= card_image_le.trans
      (card_add_le.trans (Nat.mul_le_mul_left _ card_sub_le))
    exact (Nat.cast_le.mpr ht).trans (by push_cast;simpa only [sq] using hc)
  obtain ⟨z,hz,hh⟩:= hw f hf C hC
  obtain ⟨a,ha,b,hb,rfl⟩:= mem_add.mp (hx hz)
  obtain ⟨u,hu,v,hv,rfl⟩:= mem_sub.mp hb
  obtain ⟨i,hi,he₁⟩:= h.cover u hu
  obtain ⟨j,hj,he₂⟩:= h.cover v hv
  have ht:= hh _ (mem_image_of_mem (fun b=> f (φ b)) (add_mem_add ha (sub_mem_sub hi hj)))
  have h₁:= (hk _ he₁).trans hx'
  have h₂:= (hk _ he₂).trans hx'
  simp only [map_add,map_sub,add_sub_add_left_eq_sub] at ht h₁ h₂
  rw [show f (φ u) - f (φ v) - (f (φ i) - f (φ j)) =
    (f (φ u)-f (φ i)) - (f (φ v)-f (φ j)) by ring] at ht
  exact ht.not_ge ((abs_sub _ _).trans (by linarith))
theorem Relation.from_small (h:Relation D m w A) (hd : ∀ x, ‖D x‖ ≤ ‖x‖)
    (hN:(m:ℝ)*A ≤ N) (hg:Detects G)
    (hs:Small X k) (hw:Wide X φ L (2*r))
    (hc:Real.exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z∈4 • X - 4 • X, ‖φ z‖ ≤ B) (hB:0 ≤ B) :
    ∃ T:Set V, Metric.closedBall 0 r ⊆ T ∧
      (∀ x ∈ T, ‖x‖ ≤ (rankBound k:ℝ)*m*B) ∧
      ∀ x ∈ T, ∃ z∈4 • X - 4 • X, ∃ y ∈ T, x = φ z + D y:= by
  obtain ⟨j,hj,U,hu,hU,_,H,_,hh,hx⟩:= hs.cover hg
  obtain ⟨F,K,T,hf,ht⟩:= h.body hd hN hg hU φ (fun z hz=> hb z (hu hz))
  have hf' : (F.card:ℝ)≤(2*(N:ℝ)+1)^(rankBound k):= by
    exact_mod_cast hf.trans (Nat.pow_le_pow_right (by omega) hj)
  refine ⟨T,ht.ball hw hx (le_trans ?_ hc),fun x hxt=> (ht.bounded _ hxt).trans ?_,?_⟩
  · gcongr
  · gcongr
  intro x hxt
  obtain ⟨z,hz,y,hy,he⟩:= ht.step _ hxt
  exact ⟨z,hu hz,y,hy,he⟩
end Erdos89.Digits
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical Pointwise
namespace Erdos89.Digits
variable {V G:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup G] [DecidableEq G]
    {D M M' : Module.End ℝ V} {k:ℕ} {r a b B δ:ℝ}
    {X Y:Finset G} {T:Set V} {φ:G →+ V}
def Matched (X:Finset G) (φ:G →+ V) (M:Module.End ℝ V) (a δ:ℝ) :=
  ∃ Y ⊆ X, (X.card:ℝ) ≤ exp a * Y.card ∧
    ∀ u ∈ Y, ∀ v ∈ Y, ∃ d ∈ X-X, ‖M (φ (u-v)) - φ d‖ ≤ δ
set_option maxHeartbeats 1600000 in
theorem Matched.cover (h:Matched X φ M a δ) (hs:Small X k) :
    ∃ F:Finset G, (F.card:ℝ) ≤ exp (3*k+a) ∧
      ∀ x ∈ X-X, ∃ f ∈ F, ∃ d ∈ X-X, ‖M (φ x) - (M (φ f) + φ d)‖ ≤ δ:= by
  obtain ⟨Y,hy,hc,ht⟩:= h
  have hn:Y.Nonempty:= by
    have h₀:0 < (X.card:ℝ):= Nat.cast_pos.mpr (card_pos.mpr hs.nonempty)
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero,mul_zero] at hc
    exact h₀.not_ge hc
  have he:((X-X+Y).card:ℝ) ≤ exp (3*k+a) * Y.card:= by
    have hi:X-X+Y⊆2 • X - 1 • X:= by
      intro x hx
      obtain ⟨y,hy',z,hz,rfl⟩:= mem_add.mp hx
      obtain ⟨u,hu,v,hv,rfl⟩:= mem_sub.mp hy'
      rw [sub_add_eq_add_sub,two_nsmul,one_nsmul]
      exact sub_mem_sub (add_mem_add hu (hy hz)) hv
    apply (Nat.cast_le.mpr (card_le_card hi)).trans
    apply (hs.growth 2 1).trans
    rw [exp_add,mul_assoc]
    have hh:(↑(2:ℕ) + ↑(1:ℕ):ℝ)=3:= by norm_num
    rw [hh]
    exact mul_le_mul_of_nonneg_left hc (exp_pos _).le
  obtain ⟨F,_,hf,hu⟩:= ruzsa_covering_add hn he
  refine ⟨F,hf,fun x hx=> ?_⟩
  obtain ⟨f,hf',y,hy',rfl⟩:= mem_add.mp (hu hx)
  obtain ⟨u,h₁,v,h₂,rfl⟩:= mem_sub.mp hy'
  obtain ⟨d,hd,hh⟩:= ht u h₁ v h₂
  exact ⟨f,hf',d,hd,by rw [map_add,map_add,add_sub_add_left_eq_sub];exact hh⟩
theorem sum_cover (hs:Small X k) :
    ∃ F:Finset G, (F.card:ℝ) ≤ exp (13*k)∧6 • X - 6 • X ⊆ F + (X-X):= by
  have he:((6 • X - 6 • X + X).card:ℝ) ≤ exp (13*k) * X.card:= by
    have hh:6 • X - 6 • X + X=7 • X - 6 • X:= by
      rw [sub_add_eq_add_sub,show (7:ℕ)=6 + 1 by rfl,succ_nsmul X 6]
    rw [hh]
    convert hs.growth 7 6 using 2
    norm_num
  obtain ⟨F,_,hf,hc⟩:= ruzsa_covering_add hs.nonempty he
  exact ⟨F,hf,hc⟩
theorem sum_mem {z d e:G} (hz:z∈4 • X - 4 • X) (hd:d ∈ X-X) (he:e ∈ X-X) :
    z + (d-e)∈6 • X - 6 • X:= by
  obtain ⟨p,hp,q,hq,rfl⟩:= mem_sub.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩:= mem_sub.mp hd
  obtain ⟨s,hs,t,ht,rfl⟩:= mem_sub.mp he
  rw [show (6:ℕ)=4+2 by rfl,add_nsmul,two_nsmul,
    show p-q+(u-v-(s-t)) = p+(u+t) - (q+(v+s)) by abel]
  exact sub_mem_sub (add_mem_add hp (add_mem_add hu ht)) (add_mem_add hq (add_mem_add hv hs))
def Transition (X:Finset G) (φ:G →+ V) (D:Module.End ℝ V) (b δ:ℝ) :=
  ∃ F:Finset V, (F.card:ℝ) ≤ exp b ∧
    ∀ z∈4 • X - 4 • X, ∀ x ∈ X-X, ∃ f ∈ F, ∃ y ∈ X-X,
      ‖φ z + D (φ x) - (f + φ y)‖ ≤ δ
set_option maxHeartbeats 1600000 in
theorem transition (hs:Small X k) (h₁:Matched X φ M a δ) (h₂:Matched X φ M' a δ) :
    Transition X φ (M-M') (19*k+2*a) (2*δ):= by
  obtain ⟨F,hf,hu⟩:= h₁.cover hs
  obtain ⟨H,hh,hv⟩:= h₂.cover hs
  obtain ⟨I,hi,hw⟩:= sum_cover hs
  let p:= fun s:(G × G) × G=> M (φ s.1.1) - M' (φ s.1.2) + φ s.2
  refine ⟨((F ×ˢ H) ×ˢ I).image p,?_,?_⟩
  · apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
    have h:= mul_le_mul (mul_le_mul hf hh (Nat.cast_nonneg _) (exp_pos _).le)
      hi (Nat.cast_nonneg _) (by positivity)
    rw [← exp_add,← exp_add] at h
    exact h.trans_eq (congrArg exp (by ring))
  intro z hz x hx
  obtain ⟨f,hf',d,hd,h₁'⟩:= hu _ hx
  obtain ⟨g,hg',e,he,h₂'⟩:= hv _ hx
  obtain ⟨i,hi',y,hy,hj⟩:= mem_add.mp (hw (sum_mem hz hd he))
  refine ⟨_,mem_image_of_mem p (a:=((f,g),i)) (mem_product.mpr ⟨mem_product.mpr ⟨hf',hg'⟩,hi'⟩),y,hy,?_⟩
  have hj':= congrArg φ hj
  simp only [map_add,map_sub] at hj'
  change ‖φ z + (M (φ x) - M' (φ x)) -
    (M (φ f) - M' (φ g) + φ i + φ y)‖ ≤ _
  rw [show φ z + (M (φ x) - M' (φ x)) - (M (φ f) - M' (φ g) + φ i + φ y) =
      (M (φ x) - (M (φ f) + φ d)) - (M' (φ x) - (M' (φ g) + φ e)) by
    rw [add_assoc (M (φ f) - M' (φ g)),hj']
    abel,two_mul]
  exact norm_sub_le_of_le h₁' h₂'
set_option maxHeartbeats 1600000 in
theorem Transition.iterate (h:Transition X φ D b δ)
    (hn:X.Nonempty) (hd : ∀ x, ‖D x‖ ≤ r*‖x‖) (hr:0 ≤ r) (hr' : r≤1/2)
    (hδ:0 ≤ δ) (hb : ∀ x ∈ T, ‖x‖ ≤ B)
    (ht : ∀ x ∈ T, ∃ z∈4 • X - 4 • X, ∃ y ∈ T, x = φ z + D y) (n:ℕ) :
    ∃ E:Finset V, (E.card:ℝ) ≤ exp (n*b) ∧
      ∀ x ∈ T, ∃ f ∈ E, ∃ u ∈ X-X, ‖x - (f + φ u)‖ ≤ 2*δ + r^n*B:= by
  obtain ⟨F,hf,hu⟩:= h
  induction n with
  | zero =>
    obtain ⟨z,hz⟩:= hn
    refine ⟨{0},by simp,fun x hx=> ⟨0,mem_singleton_self _,_,sub_mem_sub hz hz,?_⟩⟩
    simp only [sub_self,map_zero,add_zero,sub_zero,pow_zero,one_mul]
    linarith [hb x hx]
  | succ n ih =>
    obtain ⟨E,he,hh⟩:= ih
    let p:= fun s:V × V=> s.1 + D s.2
    refine ⟨(F ×ˢ E).image p,?_,?_⟩
    · apply (Nat.cast_le.mpr card_image_le).trans
      rw [card_product,Nat.cast_mul]
      apply (mul_le_mul hf he (Nat.cast_nonneg _) (exp_pos _).le).trans_eq
      rw [← exp_add,Nat.cast_succ]
      congr 1
      ring
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩:= ht _ hx
    obtain ⟨e,he',u,h₁,h₂⟩:= hh _ hy
    obtain ⟨f,hf',v,h₃,h₄⟩:= hu _ hz _ h₁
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
variable {G ι κ:Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι]
    {X:Finset G} {φ:G →+ (ι → ℝ)}
    {D M M' : Module.End ℝ (ι → ℝ)} {k n m N:ℕ} {w:ℕ → ℝ}
    {r a t b B A R L δ:ℝ}
set_option maxHeartbeats 1600000 in
theorem volume_bound (C:Finset (ι → ℝ)) (hR:0 ≤ R) (hδ:0 ≤ δ)
    (hc : ∀ x ∈ closedBall (0:ι → ℝ) R, ∃ y ∈ C, ‖x-y‖ ≤ δ) :
    R^(Fintype.card ι) ≤ C.card * δ^(Fintype.card ι):= by
  have hs:closedBall (0:ι → ℝ) R ⊆ ⋃ y ∈ C, closedBall y δ:= by
    intro x hx
    obtain ⟨y,hy,hh⟩:= hc _ hx
    exact Set.mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (by rw [dist_eq_norm];exact hh)⟩
  have hh:= (measure_mono (μ:=volume) hs).trans
    (measure_biUnion_finset_le C fun y=> closedBall y δ)
  simp only [Real.volume_pi_closedBall _ hR,Real.volume_pi_closedBall _ hδ,sum_const,
    nsmul_eq_mul] at hh
  have he:(2*R)^(Fintype.card ι)≤(C.card:ℝ)*(2*δ)^(Fintype.card ι):= by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity:0≤(C.card:ℝ)*(2*δ)^(Fintype.card ι)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact hh
  rw [mul_pow,mul_pow,mul_left_comm] at he
  exact le_of_mul_le_mul_left he (by positivity)
set_option maxHeartbeats 1600000 in
theorem Relation.volume (h:Relation (M-M') m w A)
    (hd : ∀ x, ‖(M-M') x‖ ≤ r*‖x‖) (hr:0 ≤ r) (hr' : r≤1/2)
    (hN:(m:ℝ)*A ≤ N) (hg:Detects G) (hs:Small X k)
    (h₁:Matched X φ M a δ) (h₂:Matched X φ M' a δ)
    (hw:Wide X φ L (2*R)) (hR:0 ≤ R)
    (hc:exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z∈4 • X - 4 • X, ‖φ z‖ ≤ B) (hB:0 ≤ B)
    (hδ:0 ≤ δ) (hn:r^n * ((rankBound k:ℝ)*m*B) ≤ δ) :
    R^(Fintype.card ι) ≤ exp (n*(19*k+2*a)+k) * X.card * (5*δ)^(Fintype.card ι):= by
  obtain ⟨T,ht,hb',he⟩:= h.from_small (fun x =>
    (hd x).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))) hN hg hs hw hc hb hB
  obtain ⟨E,hE,hh⟩:= (transition hs h₁ h₂).iterate hs.nonempty hd hr hr'
    (by positivity) hb' he n
  let p:= fun u:(ι → ℝ) × G=> u.1 + φ u.2
  let C:= (E ×ˢ (X-X)).image p
  have hc' : (C.card:ℝ) ≤ exp (n*(19*k+2*a)+k)*X.card:= by
    apply (Nat.cast_le.mpr card_image_le).trans
    rw [card_product,Nat.cast_mul,exp_add,mul_assoc]
    exact mul_le_mul hE hs.diff (Nat.cast_nonneg _) (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right hc' (by positivity))
  apply volume_bound C hR (by positivity)
  intro x hx
  obtain ⟨f,hf,u,hu,hx'⟩:= hh _ (ht hx)
  exact ⟨_,mem_image_of_mem p (a:=(f,u)) (mem_product.mpr ⟨hf,hu⟩),hx'.trans (by linarith)⟩
set_option maxHeartbeats 1600000 in
theorem Spectrum.density [Fintype κ] [Nonempty κ] {f:κ → (ι → ℝ) →ₗ[ℝ] ℂ}
    {e:κ → ℂ} (h:Spectrum (M-M') f e) (ha:0 ≤ A)
    (he : ∀ i, e i≠0 ∧ ‖(e i)⁻¹‖ ≤ A)
    (hd : ∀ x, ‖(M-M') x‖ ≤ r*‖x‖) (hr:0 ≤ r) (hr' : r≤1/2)
    (hN:(2*(Fintype.card κ:ℝ))*(1+A)^(2*Fintype.card κ) ≤ N)
    (hg:Detects G) (hs:Small X k)
    (h₁:Matched X φ M a δ) (h₂:Matched X φ M' a δ)
    (hw:Wide X φ L (2*R)) (hR:0 ≤ R)
    (hc:exp (9*k + loss k) * ((2*(N:ℝ)+1)^(rankBound k))^2 ≤ L)
    (hb : ∀ z∈4 • X - 4 • X, ‖φ z‖ ≤ B) (hB:0 ≤ B)
    (hδ:0 ≤ δ) (hn:r^n * ((rankBound k:ℝ)*(2*Fintype.card κ)*B) ≤ δ)
    (ht:exp t*(5*δ) ≤ R) (hpos:0 < δ) :
    Fintype.card ι * t ≤ log X.card + (n*(19*k+2*a)+k):= by
  obtain ⟨m,hm,w,hw'⟩:= h.relation ha he
  have hm' : (m:ℝ)≤2*Fintype.card κ:= by exact_mod_cast hm
  have h₃:(m:ℝ)*(1+A)^m ≤ N:= by
    apply le_trans _ hN
    exact mul_le_mul hm' (pow_le_pow_right₀ (by linarith:1≤1+A) hm)
      (by positivity) (by positivity)
  have h₄:r^n * ((rankBound k:ℝ)*m*B) ≤ δ:= by
    apply le_trans _ hn
    gcongr
  have hh:= hw'.volume hd hr hr' h₃ hg hs h₁ h₂ hw hR hc hb hB hδ h₄
  have hl:= (pow_le_pow_left₀ (by positivity) ht (Fintype.card ι)).trans hh
  rw [mul_pow] at hl
  have hx:0 < (X.card:ℝ):= Nat.cast_pos.mpr (card_pos.mpr hs.nonempty)
  rw [add_comm,← exp_le_exp,exp_add,exp_nat_mul,exp_log hx]
  exact le_of_mul_le_mul_right hl (by positivity)
end Erdos89.Digits
end
end
section
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U:Finset ℂ} {G H:Motion → Prop} {q C T v:ℝ}
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    {I:Finset ι} {f b:ι → ℂ}
    {A:Finset Motion} {g:Motion}
    {z:ℂ → κ → ℝ} {M:Motion → Module.End ℝ (κ → ℝ)}
    {e:ι → (κ → ℝ) →ₗ[ℝ] ℂ}
-- TerminalGrid
def dilate (z:ℂ → κ → ℝ) (T:ℝ) (x:ℂ):= exp T • z x
def stamps (z:ℂ → κ → ℝ) (T:ℝ):= (Axes.realAxes κ).cell ∘ dilate z T
end Erdos89.Scale
end
end
section
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U:Finset ℂ} {G H:Motion → Prop} {q C T v:ℝ}
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    {I:Finset ι} {f b:ι → ℂ}
    {A:Finset Motion} {g:Motion}
    {z:ℂ → κ → ℝ} {M:Motion → Module.End ℝ (κ → ℝ)}
    {e:ι → (κ → ℝ) →ₗ[ℝ] ℂ}
-- ChartDensity
def corner (κ:Type*):(κ → ℤ) →+ (κ → ℝ) :=
  AddMonoidHom.mk' (fun x i=> (x i:ℝ)) (by simp [funext_iff])
theorem corner_bound (z:ℂ → κ → ℝ) (T:ℝ) (x:ℂ) :
    ‖dilate z T x - corner κ (stamps z T x)‖ ≤ 1:= by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  change ‖dilate z T x i - (⌊dilate z T x i⌋:ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Int.floor_le (dilate z T x i),Int.lt_floor_add_one (dilate z T x i)]
theorem corner_diff (z:ℂ → κ → ℝ) (T:ℝ) (x y:ℂ) :
    ‖dilate z T x - dilate z T y - corner κ (stamps z T x - stamps z T y)‖ ≤ 2:= by
  rw [map_sub,sub_sub_sub_comm]
  exact (norm_sub_le_of_le (corner_bound z T x) (corner_bound z T y)).trans (by norm_num)
end Erdos89.Scale
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U:Finset ℂ} {G H:Motion → Prop} {q C T v:ℝ}
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    {I:Finset ι} {f b:ι → ℂ}
    {A:Finset Motion} {g:Motion}
    {z:ℂ → κ → ℝ} {M:Motion → Module.End ℝ (κ → ℝ)}
    {e:ι → (κ → ℝ) →ₗ[ℝ] ℂ}
open scoped Pointwise
theorem diff_bound {V W:Type*} [AddCommGroup V] [DecidableEq V] [NormedAddCommGroup W]
    (φ:V →+ W) {X:Finset V} {B:ℝ} (h : ∀ x ∈ X, ∀ y ∈ X, ‖φ (x-y)‖ ≤ B)
    (n:ℕ) : ∀ x ∈ n • X - n • X, ‖φ x‖ ≤ n*B:= by
  induction n with
  | zero=> simp
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨p,hp,q,hq,rfl⟩:= mem_sub.mp hx
    obtain ⟨u,hu,a,ha,rfl⟩:= mem_add.mp hp
    obtain ⟨v,hv,b,hb,rfl⟩:= mem_add.mp hq
    rw [add_sub_add_comm,map_add,Nat.cast_succ,add_mul,one_mul]
    exact norm_add_le_of_le (ih _ (sub_mem_sub hu hv)) (h a ha b hb)
end Erdos89.Scale
end
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
open Motion
variable {P S E U:Finset ℂ} {G H:Motion → Prop} {q C T v:ℝ}
    {ι κ:Type*} [Fintype ι] [Fintype κ]
    {I:Finset ι} {f b:ι → ℂ}
    {A:Finset Motion} {g:Motion}
    {z:ℂ → κ → ℝ} {M:Motion → Module.End ℝ (κ → ℝ)}
    {e:ι → (κ → ℝ) →ₗ[ℝ] ℂ}
variable {N:ℕ}
theorem Large.tall (h:Large N q C) {j:ℝ} (hj:1 ≤ j):10^20 ≤ level q j:= by
  linarith [h.level_ge hj,h.size]
end Erdos89.Scale
end
end
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
-- WidePlane
abbrev Board:= Bool → ℝ
def pack:ℂ →ₗ[ℝ] Board where
  toFun x j:= if j then x.re else x.im
  map_add' x y:= by ext i; cases i <;> simp
  map_smul' r x:= by ext i; cases i <;> simp
def unpack:Board →ₗ[ℝ] ℂ where
  toFun x:= x true + x false * Complex.I
  map_add' x y:= by simp; ring
  map_smul' r x:= by simp [Complex.real_smul]; ring
@[simp] theorem unpack_pack (x:ℂ):unpack (pack x) = x:= by
  simp [pack,unpack]
@[simp] theorem pack_unpack (x:Board):pack (unpack x) = x:= by
  ext i; cases i <;> simp [pack,unpack]
theorem pack_le (x:ℂ) : ‖pack x‖ ≤ ‖x‖:= by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  cases i
  · exact Complex.abs_im_le_norm x
  · exact Complex.abs_re_le_norm x
theorem unpack_le (x:Board) : ‖unpack x‖ ≤ 2*‖x‖:= by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [two_mul]
  simpa [unpack] using add_le_add (norm_le_pi_norm x true) (norm_le_pi_norm x false)
theorem via_unpack (x:Board) : ‖x‖ ≤ ‖unpack x‖:= by
  simpa using pack_le (unpack x)
def turn (c:ℂ):Module.End ℝ Board where
  toFun x:= pack (c * unpack x)
  map_add' x y:= by rw [map_add,mul_add,map_add]
  map_smul' r x:= by rw [map_smul,mul_smul_comm,map_smul]; rfl
@[simp] theorem unpack_turn (c:ℂ) (x:Board):unpack (turn c x) = c * unpack x :=
  unpack_pack _
theorem turn_le (c:ℂ) (x:Board) : ‖turn c x‖ ≤ 2*‖c‖*‖x‖:= by
  apply (via_unpack _).trans
  rw [unpack_turn,norm_mul]
  linarith only [mul_le_mul_of_nonneg_left (unpack_le x) (norm_nonneg c)]
theorem turn_sub (c d:ℂ):turn c - turn d = turn (c-d):= by
  apply LinearMap.ext
  intro x
  change pack (c*unpack x) - pack (d*unpack x) = pack ((c-d)*unpack x)
  rw [sub_mul,map_sub]
theorem turn_spectrum (c d:ℂ) :
    Spectrum (turn c - turn d) (fun _:Unit=> unpack) (fun _=> c-d) where
  separates x y h:= by simpa using congrArg pack (h ())
  intertwine _ x:= by rw [turn_sub,unpack_turn]
def point:Label →+ ℂ:= unpack.toAddMonoidHom.comp (corner Bool)
theorem stamp_plane (T:ℝ) (x:ℂ) :
    stamps pack T x = label (exp T)⁻¹ x:= by
  ext i
  cases i <;> simp [stamps,dilate,label,Axes.plane,Axes.cell,Axes.realAxes,pack,-Complex.ofReal_exp]
theorem point_error (hv:0 < v) (x:ℂ) :
    ‖v⁻¹ • x - point (label v x)‖ ≤ 2:= by
  have h:= unpack_le (dilate pack (log v⁻¹) x -
    corner Bool (stamps pack (log v⁻¹) x))
  apply le_trans _ (h.trans (show 2 * ‖dilate pack (log v⁻¹) x -
    corner Bool (stamps pack (log v⁻¹) x)‖ ≤ 2 by
      linarith [corner_bound pack (log v⁻¹) x]))
  rw [stamp_plane,dilate,exp_log (by positivity),inv_inv,map_sub,map_smul,unpack_pack]
  exact le_rfl
theorem point_delta (hv:0 < v) (x y:ℂ) :
    ‖point (label v x - label v y) - v⁻¹ • (x-y)‖ ≤ 4:= by
  rw [norm_sub_rev,map_sub,smul_sub,sub_sub_sub_comm]
  exact (norm_sub_le ..).trans (by linarith [point_error hv x,point_error hv y])
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
def relative (i:Bool) (g h:Motion):= twist i (g.u/h.u)
theorem relative_gap (i:Bool) (g:Motion) (hh : ‖h.u‖ = 1) :
    ‖1-relative i g h‖ = ‖g.u-h.u‖:= by
  have hh' : h.u≠0:= norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  rw [norm_sub_rev,relative,show (1:ℂ) = twist i 1 by cases i <;> simp [twist],
    ← twist_sub,twist_norm,div_sub_one hh',norm_div,hh,div_one]
theorem linear_error (hv:0 < v) (hg : ‖g.u‖ = 1) (i:Bool) (x y:ℂ) :
    ‖g.u * twist i (point (label v x - label v y)) -
      point (label v (send i g x) - label v (send i g y))‖ ≤ 8:= by
  have he:v⁻¹ • (send i g x - send i g y) = g.u * twist i (v⁻¹ • (x-y)):= by
    rw [send_sub,← mul_smul_comm]
    cases i <;> simp [twist]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (v⁻¹ • (send i g x - send i g y)) _).trans
  rw [show (8:ℝ)=4+4 by norm_num]
  apply add_le_add
  · rw [he,← mul_sub,norm_mul,hg,one_mul,← twist_sub,twist_norm]
    exact point_delta hv x y
  · rw [norm_sub_rev]; exact point_delta hv _ _
set_option maxHeartbeats 1600000 in
theorem aligned (hv:0 < v) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1) {x' y' : ℂ}
    (he:label v (send i g x) - label v (send i h x') =
      label v (send i g y) - label v (send i h y')) :
    ‖turn (relative i g h) (corner Bool (label v x - label v y)) -
      corner Bool (label v x' - label v y')‖ ≤ 16:= by
  have hh' : h.u≠0:= norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  apply (via_unpack _).trans
  rw [map_sub,unpack_turn]
  let A:= point (label v x - label v y)
  let B:= point (label v x' - label v y')
  change ‖relative i g h * A - B‖ ≤ 16
  have htw:relative i g h * A = twist i ((g.u/h.u) * twist i A):= by
    cases i <;> simp [relative,twist]
  rw [htw,← twist_twice i B,← twist_sub,twist_norm,div_mul_eq_mul_div,div_sub' hh',
    norm_div,hh,div_one]
  have he' : label v (send i g x) - label v (send i g y) =
      label v (send i h x') - label v (send i h y'):= by
    apply sub_eq_zero.mp
    rw [sub_sub_sub_comm,he,sub_self]
  have h₁:= linear_error hv hg i x y
  have h₂:= linear_error hv hh i x' y'
  rw [he'] at h₁
  apply (norm_sub_le_norm_sub_add_norm_sub _ (point (label v (send i h x') -
    label v (send i h y'))) _).trans
  rw [norm_sub_rev (point _)]
  exact le_trans (add_le_add h₁ h₂) (by norm_num)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
theorem popular_fiber {α β:Type*} [DecidableEq β] {D:Finset α}
    {J:Finset β} {f:α → β} {r d:ℝ} (hf : ∀ a ∈ D, f a ∈ J)
    (hd:0 < d) (hj:(J.card:ℝ) ≤ d) (hr:0 ≤ r) (hs:r*d ≤ D.card) :
    ∃ E ⊆ D, r ≤ E.card ∧ ∀ x ∈ E, ∀ y ∈ E, f x = f y:= by
  obtain h|⟨j,hj'⟩:= J.eq_empty_or_nonempty
  · have he:D = ∅:= eq_empty_of_forall_notMem fun a ha=> by simpa [h] using hf a ha
    refine ⟨D,Subset.rfl,?_,?_⟩
    · rw [he,card_empty,Nat.cast_zero] at hs ⊢
      exact nonpos_of_mul_nonpos_left hs hd
    · simp [he]
  have he : ∑ _ ∈ J, r ≤ ∑ j ∈ J, ((D.filter fun x=> f x = j).card:ℝ):= by
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,← card_eq_sum_card_fiberwise hf,mul_comm]
    exact le_trans (by gcongr) hs
  obtain ⟨j,hj,h⟩:= exists_le_of_sum_le ⟨j,hj'⟩ he
  exact ⟨_,filter_subset ..,h,fun _ hx _ hy=> (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩
set_option maxHeartbeats 1600000 in
theorem AnglePair.self_hit (H:AnglePair P Z F m u X Y i g h)
    (hv:0 < (Z^100)⁻¹) (hf:100 ≤ F) (hm:0 < m) :
    ∃ B ⊆ X ∩ labels P (Z^100)⁻¹, m/F^250000 ≤ B.card ∧
      ∀ a ∈ B, ∀ b ∈ B, ∃ d∈(X ∩ labels P (Z^100)⁻¹) - (X ∩ labels P (Z^100)⁻¹),
        ‖turn (relative i g h) (corner Bool (a-b)) - corner Bool d‖ ≤ 16:= by
  let v:= (Z^100)⁻¹
  let U:= matched P v i g X Y
  let V:= matched P v i h X Y
  choose! f hf' hf₁ hf₂ using fun a (ha:a ∈ U)=> (mem_filter.mp ha).2
  choose! k hk' hk₁ hk₂ using fun a (ha:a ∈ V)=> (mem_filter.mp ha).2
  let code (p:Label × Label):= label v (send i g (f p.1)) - label v (send i h (k p.2))
  have hf₀:0 < F:= by linarith
  have ha (p) (hp:p ∈ U ×ˢ V):code p ∈ Y-Y :=
    sub_mem_sub (hf₂ _ (mem_product.mp hp).1) (hk₂ _ (mem_product.mp hp).2)
  have hs:m/F^240000*(m*F^140000)≤((U ×ˢ V).card:ℝ):= by
    rw [card_product,Nat.cast_mul]
    apply le_trans _ (mul_le_mul H.hit H.hit' (by positivity) (by positivity))
    exact le_of_eq (by field_simp)
  obtain ⟨E,he,hE,hi⟩:= popular_fiber ha (by positivity) H.right.2 (by positivity) hs
  let W:= X ∩ labels P v
  have hw (p) (hp:p ∈ E):p.1 ∈ W ∧ p.2 ∈ W:= by
    obtain ⟨hu,hv⟩:= mem_product.mp (he hp)
    exact ⟨mem_inter.mpr ⟨(mem_filter.mp hu).1,mem_image.mpr ⟨_,hf' _ hu,hf₁ _ hu⟩⟩,
      mem_inter.mpr ⟨(mem_filter.mp hv).1,mem_image.mpr ⟨_,hk' _ hv,hk₁ _ hv⟩⟩⟩
  refine ⟨E.image Prod.fst, image_subset_iff.mpr (fun p hp=> (hw p hp).1),?_,?_⟩
  · have hb:(E.card:ℝ)≤((E.image Prod.fst).card:ℝ)*49:= by
      apply count_by (f:=Prod.fst) (fun _ h=> mem_image_of_mem _ h) le_rfl (by norm_num)
      intro B hB hconst
      have h₁ (p) (hp:p ∈ B):= (mem_product.mp (he (hB hp))).2
      have hd:((B.image (fun p=> label v (k p.2))).card:ℝ)≤49:= by
        have h₀:= cells_few (T:=B) (m:=2) (fun p=> k p.2) hv
        apply le_trans (h₀ ?_) (by norm_num)
        intro p hp t ht
        have e:= hi p (hB hp) t (hB ht)
        unfold code at e
        rw [hconst _ hp _ ht,sub_right_inj] at e
        have hl:= label_diam hv e
        rwa [← dist_eq_norm,send_dist i H.second,dist_eq_norm] at hl
      have hj:Set.InjOn (fun p:Label × Label=> label v (k p.2)) B:= by
        intro p hp t ht ht'
        dsimp only at ht'
        rw [hk₁ _ (h₁ p hp),hk₁ _ (h₁ t ht)] at ht'
        exact Prod.ext (hconst _ hp _ ht) ht'
      rwa [card_image_iff.mpr hj] at hd
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 49 by norm_num)
    refine le_trans ?_ (hE.trans hb)
    have hF:49 ≤ F^10000:= by
      apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ F by linarith) (show 1≤10000 by decide))
      rw [pow_one]; linarith
    apply le_trans (mul_le_mul_of_nonneg_left hF (show 0 ≤ m/F^250000 by positivity))
    exact le_of_eq (by field_simp)
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩:= mem_image.mp ha
    obtain ⟨t,ht,rfl⟩:= mem_image.mp hb
    refine ⟨p.2-t.2,sub_mem_sub (hw p hp).2 (hw t ht).2,?_⟩
    have hp':= mem_product.mp (he hp)
    have ht':= mem_product.mp (he ht)
    have hz:= aligned (i:=i) (x:=f p.1) (y:=f t.1) (x':=k p.2) (y':=k t.2)
      hv H.first H.second (hi p hp t ht)
    rwa [hf₁ _ hp'.1,hf₁ _ ht'.1,hk₁ _ hp'.2,hk₁ _ ht'.2] at hz
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
theorem rect_decomp (x:ℂ):pack x = x.re • pack 1 + x.im • pack Complex.I:= by
  rw [← map_smul,← map_smul,← map_add]
  simp [Complex.real_smul]
set_option maxHeartbeats 1600000 in
theorem extract_axis (f:Board →L[ℝ] ℝ) (hf : ‖f‖ = 1) :
    ∃ l:ℂ → ℝ, (∀ x, |l x| ≤ ‖x‖) ∧
      ∀ x y, ‖x-y‖ ≤ 2*|f (pack x) - f (pack y)| + 3*|l x-l y|:= by
  let a:= f (pack 1)
  let b:= f (pack Complex.I)
  have h (x:ℂ):f (pack x) = x.re*a + x.im*b:= by
    rw [rect_decomp,map_add,map_smul,map_smul]; rfl
  have hb : |b| ≤ 1:= by
    apply (f.le_opNorm _).trans
    rw [hf,one_mul]; exact (pack_le _).trans Complex.norm_I.le
  have ha : |a| ≤ 1:= by
    apply (f.le_opNorm _).trans
    rw [hf,one_mul]; exact (pack_le _).trans (norm_one ..).le
  have hn:1 ≤ |a| + |b|:= by
    rw [← hf]
    apply f.opNorm_le_bound (by positivity)
    intro x
    have he:= h (unpack x)
    rw [pack_unpack] at he
    rw [Real.norm_eq_abs,he]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,add_mul,mul_comm |a|,mul_comm |b|]
    have h₁ : |(unpack x).re| ≤ ‖x‖:= by simpa [unpack] using norm_le_pi_norm x true
    have h₂ : |(unpack x).im| ≤ ‖x‖:= by simpa [unpack] using norm_le_pi_norm x false
    gcongr
  by_cases h₁:1/2 ≤ |a|
  · refine ⟨Complex.im, Complex.abs_im_le_norm, fun x y=> ?_⟩
    rw [← map_sub,← map_sub,← Complex.sub_im,h]
    set z:= x-y
    have hh:= abs_sub (z.re*a+z.im*b) (z.im*b)
    rw [add_sub_cancel_right,abs_mul,abs_mul] at hh
    nlinarith [Complex.norm_le_abs_re_add_abs_im z,abs_nonneg z.re,abs_nonneg z.im]
  · refine ⟨Complex.re, Complex.abs_re_le_norm, fun x y=> ?_⟩
    rw [← map_sub,← map_sub,← Complex.sub_re,h]
    set z:= x-y
    have hh:= abs_sub (z.re*a+z.im*b) (z.re*a)
    rw [add_sub_cancel_left,abs_mul,abs_mul] at hh
    have h₂:1/2 ≤ |b|:= by linarith
    nlinarith [Complex.norm_le_abs_re_add_abs_im z,abs_nonneg z.re,abs_nonneg z.im]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
set_option maxHeartbeats 1600000 in
theorem strip_count (hu:0 < u) (hu' : u≤1) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hd : ∀ x, ((disk P x (20*u)).card:ℝ) ≤ M) (hm:0 ≤ M)
    {T:Finset ℂ} (hT:T ⊆ P) {l:Board →L[ℝ] ℝ} (hl : ‖l‖ = 1)
    (hsmall : ∀ x ∈ T, ∀ y ∈ T, |l (pack x) - l (pack y)| ≤ 8*u) :
    (T.card:ℝ)≤7/u*M:= by
  obtain ⟨f,hf,he⟩:= extract_axis l hl
  let idx (x):= ⌊f x/u⌋
  have hh (x) (hx:x ∈ T) : -1/u-1≤(idx x:ℝ)∧(idx x:ℝ)≤1/u:= by
    have ht:= abs_le.mp ((hf x).trans (hp _ (hT hx)))
    have h₁:= div_le_div_of_nonneg_right ht.1 hu.le
    have h₂:= div_le_div_of_nonneg_right ht.2 hu.le
    unfold idx
    constructor <;> linarith [Int.floor_le (f x/u),Int.lt_floor_add_one (f x/u)]
  have hn:1≤1/u:= (one_le_div hu).mpr hu'
  have ht:((T.image idx).card:ℝ)≤7/u:= by
    apply le_trans (b:=2*(2/u+1)+1)
    · apply index_card (by positivity)
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩:= mem_image.mp ha
      obtain ⟨y,hy,rfl⟩:= mem_image.mp hb
      rw [Int.cast_sub,abs_le]
      have hh' : 2/u=1/u+1/u:= by ring
      have hx':= hh x hx
      have hy':= hh y hy
      rw [neg_div] at hx' hy'
      rw [hh']
      constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
    field_simp; linarith
  apply occupancy ht hm
  intro x hx
  apply le_trans _ (hd x)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,hi⟩:= mem_filter.mp hy
  refine mem_filter.mpr ⟨hT hy,(he y x).trans ?_⟩
  have hgap : |f y - f x| ≤ u:= by
    have h₁:= Int.floor_le (f y/u)
    have h₂:= Int.lt_floor_add_one (f y/u)
    unfold idx at hi
    rw [hi] at h₁ h₂
    rw [abs_le]
    have h₃:= Int.floor_le (f x/u)
    have h₄:= Int.lt_floor_add_one (f x/u)
    constructor <;> linarith [(le_div_iff₀ hu).mp h₁,(div_lt_iff₀ hu).mp h₂,
      (le_div_iff₀ hu).mp h₃,(div_lt_iff₀ hu).mp h₄]
  linarith [hsmall y hy x hx]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
set_option maxHeartbeats 1600000 in
theorem strip_gap {f:Board →L[ℝ] ℝ} (hf : ‖f‖ = 1)
    (he:exp (-T) ≤ u)
    (ha:label (exp T)⁻¹ x = a') (hb:label (exp T)⁻¹ y = b')
    (hd : |f (corner Bool a') - f (corner Bool b')| ≤ 4 * exp T * u) :
    |f (pack x) - f (pack y)| ≤ 8*u:= by
  have hx:= corner_bound pack T x
  have hy:= corner_bound pack T y
  rw [stamp_plane,ha] at hx
  rw [stamp_plane,hb] at hy
  have h₁:= (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h₂:= (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  rw [hf,one_mul,Real.norm_eq_abs,dilate,map_sub,map_smul,smul_eq_mul] at h₁ h₂
  have h₃:1 ≤ exp T * u:= by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)] at he
    rwa [mul_comm]
  obtain ⟨h₄,h₅⟩:= abs_le.mp h₁
  obtain ⟨h₆,h₇⟩:= abs_le.mp h₂
  obtain ⟨h₈,h₉⟩:= abs_le.mp hd
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [← abs_of_pos (exp_pos T),← abs_mul,abs_of_pos (exp_pos T),abs_le]
  constructor <;> linarith
set_option maxHeartbeats 1600000 in
theorem Cluster.strips (ht:Cluster P n Z F m) (he:exp T = Z^100)
    (hu:exp (-T) ≤ u) (hu' : u≤1)
    (hX:X ⊆ labels P (Z^100)⁻¹) {f:Board →L[ℝ] ℝ} (hf : ‖f‖ = 1)
    (hd : ∀ a ∈ X, ∀ b ∈ X, |f (corner Bool a) - f (corner Bool b)| ≤ 4 * exp T * u) :
    (X.card:ℝ)≤2800 * m * F^49 * u^(0.75:ℝ):= by
  let E:= P.filter fun x=> label (Z^100)⁻¹ x ∈ X
  have hu₀:= (exp_pos _).trans_le hu
  have hv:(Z^100)⁻¹ ≤ u:= by rwa [exp_neg,he] at hu
  have h₁:= ht.lift_labels (E:=E) hX (fun x hx hl=> mem_filter.mpr ⟨hx,hl⟩)
  have h₂ (x):((disk P x (20*u)).card:ℝ) ≤ n*F*(400*u^(1.75:ℝ)):= by
    apply (ht.spread _ _ (by linarith:(Z^100)⁻¹≤20*u)).trans
    rw [Real.mul_rpow (by norm_num) hu₀.le]
    have hh:(20:ℝ)^(1.75:ℝ)≤400 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num:(1.75:ℝ)≤2)).trans
        (by norm_num)
    have:= ht.Fpos
    gcongr
  have h₃:E ⊆ P:= filter_subset ..
  have h₄:= ht.Fpos
  have h₅:= strip_count hu₀ hu' ht.unit h₂ (by positivity) h₃ hf
    (fun x hx y hy=> strip_gap hf hu (by rw [he]) (by rw [he])
      (hd _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2))
  have hn:= ht.npos
  have hm:= one_pos.trans_le ht.min
  apply le_of_mul_le_mul_right _ (show 0 < n/(m*F^48) by positivity)
  apply (h₁.trans h₅).trans_eq
  rw [show (1.75:ℝ)=0.75+1 by norm_num,Real.rpow_add_one hu₀.ne']
  field_simp; norm_num
theorem Cluster.broad (ht:Cluster P n Z F m) (he:exp T = Z^100)
    (hu:exp (-T) ≤ u) (hu' : u≤1) (hX:X ⊆ labels P (Z^100)⁻¹)
    (h:w*(2800*m*F^49*u^(0.75:ℝ)) < X.card) :
    Wide X (corner Bool) w (2*(exp T*u)):= by
  intro f hf B hB
  by_contra! h₀
  choose! k hk hk' using h₀
  have hu₀:= (exp_pos _).trans_le hu
  have hm:= one_pos.trans_le ht.min
  have hp:= ht.Fpos
  apply h.not_ge
  apply count_by hk hB (by positivity)
  intro A ha hh
  refine ht.strips he hu hu' (ha.trans hX) hf ?_
  intro x hx y hy
  have h₁:= hk' x (ha hx)
  have h₂:= hk' y (ha hy)
  rw [hh _ hx _ hy] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Erdos89.Additive Real
open scoped Classical
namespace Erdos89.Scale
variable {q T C:ℝ} {N:ℕ} {ι κ:Type*} [Fintype ι] [Fintype κ]
-- PlaneBlocked
def spreadDoubling (q:ℝ):= ⌈level q 500⌉₊
def spreadCut (q:ℝ):= ⌈exp (level q 3010)⌉₊
def spreadRepeats (q T:ℝ):= ⌈4*T/level q 2999⌉₊
set_option maxHeartbeats 1600000 in
theorem Large.spread_k (h:Large N q C):Cap (spreadDoubling q) (501*q/10000):= by
  exact ((Cap.unit _).ceil (show 0≤500*q/10000 by linarith [h.size])).mono
    (by linarith [h.size])
theorem Large.spread_rank (h:Large N q C) :
    Cap (rankBound (spreadDoubling q)) (2020*q/10000):= by
  have:= h.spread_k
  unfold rankBound
  push_cast
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.size]
theorem Large.spread_loss (h:Large N q C) :
    9*(spreadDoubling q:ℝ) + loss (spreadDoubling q) ≤ level q 4050:= by
  have:= h.spread_k
  have:= h.spread_rank
  unfold loss level
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]
set_option maxHeartbeats 1600000 in
theorem Large.spread_side_budget (h:Large N q C) :
    exp (9*(spreadDoubling q:ℝ) + loss (spreadDoubling q)) *
    ((2*(spreadCut q:ℝ)+1)^rankBound (spreadDoubling q))^2 ≤ exp (level q 5100):= by
  have he:2*(spreadCut q:ℝ)+1 ≤ exp (level q 3011):= by
    have hh:Cap (spreadCut q:ℝ) (level q 3010+1):= (Cap.unit _).ceil (level_pos ..).le
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.tall (show (1:ℝ)≤3010 by norm_num),h.step (show (3010:ℝ)+1≤3011 by norm_num)]
  have hr:Cap ((2*(spreadCut q:ℝ)+1)^rankBound (spreadDoubling q)) (level q 5040):= by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp]
    have:= h.spread_rank
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.spread_loss,h.level_mono (show (4050:ℝ)≤5040 by norm_num),
    h.step (show (5040:ℝ)+1≤5100 by norm_num), level_pos q 5040]
set_option maxHeartbeats 1600000 in
theorem Size.spread_side_cut (hs:Size q ι) (h:Large N q C) (I:Finset ι) :
    2*(I.card:ℝ) * (1+exp (level q 3004))^(2*I.card) ≤ spreadCut q:= by
  have he:1+exp (level q 3004) ≤ exp (level q 3005):= by
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_eq_right (level_pos ..).le]
    linarith [h.tall (show (1:ℝ)≤3004 by norm_num),h.step (show (3004:ℝ)+1≤3005 by norm_num)]
  have hi:= hs.sub I
  have hr:Cap ((1+exp (level q 3004))^(2*I.card)) (level q 3007):= by
    refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) he _).trans ?_⟩
    rw [← Real.exp_nat_mul,exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
  apply le_trans _ (Nat.le_ceil _)
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.level_ge (show (1:ℝ)≤3007 by norm_num),h.size,
    h.step (show (3007:ℝ)+1≤3010 by norm_num)]
theorem Large.spread_rate_half (h:Large N q C):exp (-level q 2999)≤1/2:= by
  rw [le_div_iff₀ (by norm_num:(0:ℝ) < 2),← exp_zero]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.tall (show (1:ℝ)≤2999 by norm_num)]
theorem Size.spread_final_error (hs:Size q ι) (h:Large N q C) (I:Finset ι)
    (ht:level q 7000 ≤ T) :
    exp (-level q 2999)^spreadRepeats q T *
      ((rankBound (spreadDoubling q):ℝ)*(2*I.card)*exp (3*T)) ≤ exp (level q 2):= by
  have he:4*T≤(spreadRepeats q T:ℝ)*level q 2999 :=
    (div_le_iff₀ (level_pos _ _)).mp (Nat.le_ceil _)
  have:= h.spread_rank
  have:= hs.sub I
  rw [← Real.exp_nat_mul]
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.level_ge (show (1:ℝ)≤7000 by norm_num),h.size,level_pos q 2]
theorem Large.spread_resolution (h:Large N q C) (T:ℝ) :
    exp (T-level q 6001)*(5*exp (level q 2)) ≤ exp (T-level q 6000):= by
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  linarith [h.tall (show (1:ℝ)≤6000 by norm_num),
    h.level_mono (show (2:ℝ)≤6000 by norm_num),h.step (show (6000:ℝ)+1≤6001 by norm_num)]
theorem Large.spreadRepeats_bound (h:Large N q C) (ht:level q 7000 ≤ T) :
    (spreadRepeats q T:ℝ)*level q 2999≤5*T:= by
  have hp:= (level_pos q 7000).trans_le ht
  have hh:= Nat.ceil_lt_add_one (show 0≤4*T/level q 2999 from
    div_nonneg (by positivity) (level_pos ..).le)
  have he:= mul_lt_mul_of_pos_right hh (level_pos q 2999)
  rw [add_mul,div_mul_cancel₀ _ (level_pos q 2999).ne'] at he
  unfold spreadRepeats
  linarith [h.level_mono (show (2999:ℝ)≤7000 by norm_num)]
set_option maxHeartbeats 1600000 in
theorem Size.spread_deficit (hs:Size q κ) (h:Large N q C) (ht:level q 7000 ≤ T) :
    Fintype.card κ * level q 6001 + ((spreadRepeats q T:ℝ) *
      (19*spreadDoubling q + 2*level q 500) + spreadDoubling q) ≤ T / level q 60:= by
  have hc:Fintype.card κ * level q 6001 * level q 60 ≤ level q 6062:= by
    unfold Size at hs
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
  have hu:(19*(spreadDoubling q:ℝ) + 2*level q 500)*level q 60 ≤ level q 570:= by
    have:= h.spread_k
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.size]
  have hb:(spreadDoubling q:ℝ)*level q 60 ≤ level q 570:= by
    have:= h.spread_k
    unfold level
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
  have hd:100*level q 570 ≤ level q 2999:= by
    linarith [h.step (show (570:ℝ)+1≤2999 by norm_num),level_pos q 570]
  rw [le_div_iff₀ (level_pos _ _),add_mul,add_mul,mul_assoc (spreadRepeats q T:ℝ)]
  apply le_trans (add_le_add hc (add_le_add
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hb))
  have hh:= mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (spreadRepeats q T):(0:ℝ) ≤ _)
  linarith [h.spreadRepeats_bound ht,h.step (show (6062:ℝ)+1≤7000 by norm_num),
    h.level_mono (show (570:ℝ)≤6062 by norm_num),level_pos q 6062]
end Erdos89.Scale
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
def spreadF (q:ℝ):= exp (level q 450)
def arcU (q:ℝ):= exp (level q 3000)
theorem spread_room (h:Large n q C) :
    spreadF q ^ 400000 ≤ exp (level q 500):= by
  unfold spreadF
  rw [← Real.exp_nat_mul,exp_le_exp]
  norm_num
  linarith [h.step (show (450:ℝ)+1≤500 by norm_num),level_pos q 450]
theorem spread_width (h:Large n q C) :
    exp (level q 5100)*(2800*(spreadF q)^49*exp (-level q 6000)^(0.75:ℝ)) <
      1 / spreadF q^250000:= by
  unfold spreadF
  rw [one_div,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_mul,
    ← exp_neg,← mul_assoc,← mul_assoc,mul_right_comm (exp (level q 5100)) (2800:ℝ),← exp_add]
  have he:(2800:ℝ) ≤ exp (level q 450):= by
    linarith [h.tall (show (1:ℝ)≤450 by norm_num),Real.add_one_le_exp (level q 450)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_lt_exp]
  norm_num
  linarith [h.step (show (5100:ℝ)+1≤6000 by norm_num),
    h.level_mono (show (450:ℝ)≤5100 by norm_num),level_pos q 5100]
theorem max_occupancy (h:Large n q C) (ht:level q 7000 ≤ T)
    (he:exp T = Z^100) (hZ:0 < Z) (hx:(X.card:ℝ) ≤ Z^177*(spreadF q)^48)
    (hx' : 0 < (X.card:ℝ)) :
    log X.card < 2*T - T/level q 60:= by
  have h₁:T=(100:ℝ)*log Z:= by
    rw [← log_exp T,he,log_pow]; norm_num
  have h₂:= log_le_log hx' hx
  rw [log_mul (by positivity) (by unfold spreadF; positivity),log_pow,log_pow,spreadF,log_exp] at h₂
  norm_num at h₂
  have h₃:T/level q 60 ≤ T/10:= by
    exact div_le_div_of_nonneg_left ((level_pos ..).le.trans ht) (by norm_num)
      (by linarith [h.tall (show (1:ℝ)≤60 by norm_num)])
  linarith [h.step (show (450:ℝ)+1≤7000 by norm_num),level_pos q 450]
set_option maxHeartbeats 1600000 in
theorem plane_digits (h:Large n q C) (ht:level q 7000 ≤ T)
    (he:exp T = Z^100) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hX:X ⊆ labels P (Z^100)⁻¹)
    (d:Label) (hd:d∈4 • X - 4 • X) : ‖corner Bool d‖ ≤ exp (3*T):= by
  have hb:= h.tall (show (1:ℝ)≤7000 by norm_num)
  have hw:32 ≤ exp T:= by linarith [Real.add_one_le_exp T]
  apply le_trans (b:=(↑(4:ℕ):ℝ)*(4*exp T))
  · refine diff_bound (corner Bool) ?_ 4 d hd
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩:= mem_image.mp (hX ha)
    obtain ⟨y,hy,rfl⟩:= mem_image.mp (hX hb)
    rw [← he,← stamp_plane,← stamp_plane]
    have h₁:= corner_diff pack T x y
    rw [norm_sub_rev,dilate,dilate] at h₁
    apply (norm_le_norm_sub_add _ (exp T • pack x - exp T • pack y)).trans
    apply (add_le_add h₁ (norm_sub_le ..)).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    linarith [mul_le_mul_of_nonneg_left ((pack_le x).trans (hp x hx)) (exp_pos T).le,
      mul_le_mul_of_nonneg_left ((pack_le y).trans (hp y hy)) (exp_pos T).le]
  · norm_num
    rw [show 3*T = T+(T+T) by ring,exp_add]
    have h₁:(16:ℝ) ≤ exp (T+T):= by linarith [Real.add_one_le_exp (T+T)]
    linarith [mul_le_mul_of_nonneg_left h₁ (exp_pos T).le]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
set_option maxHeartbeats 1600000 in
theorem plane_full (hn:Large n q C) (ht:level q 7000 ≤ T)
    (he:exp T = Z^100) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hX:X ⊆ labels P (Z^100)⁻¹)
    {c:ℂ} (hg:(arcU q ^ 10)⁻¹ ≤ ‖1-c‖ ∧ ‖1-c‖ ≤ (arcU q)⁻¹)
    (hB:Matched X (corner Bool) (turn c) (level q 500) (exp (level q 2)))
    (hs:Additive.Small X (spreadDoubling q))
    (hw:Wide X (corner Bool) (exp (level q 5100)) (2*exp (T-level q 6000))) :
    2*T - T / level q 60 ≤ log X.card:= by
  have h₀:Size q Unit:= by
    unfold Size
    simp only [Fintype.card_unit,Nat.cast_one]
    exact ⟨by norm_num,Real.one_le_exp_iff.mpr (by linarith [hn.size])⟩
  have h₁:Size q Bool:= by
    unfold Size
    simp only [Fintype.card_bool,Nat.cast_ofNat]
    exact ⟨by norm_num,by linarith [Real.add_one_le_exp (q/10000),hn.size]⟩
  have hspec:= turn_spectrum 1 c
  have hf (_:Unit):1-c≠0 ∧ ‖(1-c)⁻¹‖ ≤ exp (level q 3004):= by
    have hu:0 < arcU q:= exp_pos _
    have h' : 0 < ‖1-c‖:= lt_of_lt_of_le (by positivity) hg.1
    refine ⟨norm_pos_iff.mp h',?_⟩
    rw [norm_inv]
    apply le_trans (inv_anti₀ (by positivity) hg.1)
    rw [inv_inv,arcU,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith [hn.step (show (3000:ℝ)+1≤3004 by norm_num),level_pos q 3000]
  have hx (x:Board) : ‖(turn 1 - turn c) x‖ ≤ exp (-level q 2999)*‖x‖:= by
    rw [turn_sub]
    apply (turn_le _ _).trans
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hg.2
      (by norm_num:(0:ℝ)≤2)).trans ?_) (norm_nonneg _)
    rw [arcU,← Real.exp_neg]
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [hn.step (show (2999:ℝ)+1≤3000 by norm_num),
      hn.size,hn.level_ge (show (1:ℝ)≤2999 by norm_num)]
  have hM:Matched X (corner Bool) (turn 1) (level q 500) (exp (level q 2)):= by
    refine ⟨X,Subset.rfl,le_mul_of_one_le_left (by positivity)
      (Real.one_le_exp_iff.mpr (level_pos ..).le),?_⟩
    intro x hx y hy
    refine ⟨_,sub_mem_sub hx hy,?_⟩
    change ‖pack (1*unpack (corner Bool (x-y))) - corner Bool (x-y)‖ ≤ _
    rw [one_mul,pack_unpack,sub_self,norm_zero]
    positivity
  have hc:= h₀.spread_side_cut hn univ
  have hN:= h₀.spread_final_error hn univ ht
  rw [card_univ] at hc hN
  have hD:= hspec.density (exp_pos _).le hf hx (exp_pos _).le hn.spread_rate_half hc
    (Additive.detects_grid _) hs hM hB hw (exp_pos _).le hn.spread_side_budget
    (plane_digits hn ht he hp hX) (exp_pos _).le (exp_pos _).le hN
    (hn.spread_resolution _) (exp_pos _)
  have hdef:= h₁.spread_deficit hn ht
  rw [Fintype.card_bool,Nat.cast_ofNat] at hD hdef
  linarith only [hD,hdef]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
set_option maxHeartbeats 1600000 in
theorem Cluster.block_pair (hc:Cluster P n Z (spreadF q) m)
    (hn:Large n q C) (ht:level q 7000 ≤ T) (he:exp T = Z^100)
    (H:AnglePair P Z (spreadF q) m (arcU q) X Y i g h):False:= by
  let W:= X ∩ labels P (Z^100)⁻¹
  have hf:= hc.Fpos
  have hf' : 1 ≤ spreadF q:= le_trans (by norm_num) hc.wide
  have hm:= one_pos.trans_le hc.min
  obtain ⟨A,ha,hl,hd⟩:= H.self_hit hc.tiny hc.wide hm
  have hW:W ⊆ labels P (Z^100)⁻¹:= inter_subset_right
  have h₀:= (Nat.cast_le.mpr (card_le_card hW)).trans hc.label_cap
  have h₁:m/(spreadF q)^250000≤(W.card:ℝ):= hl.trans (Nat.cast_le.mpr (card_le_card ha))
  have h₂:0 < (W.card:ℝ):= lt_of_lt_of_le (by positivity) h₁
  have h₃:= max_occupancy hn ht he hc.pos
    (h₀.trans (mul_le_mul_of_nonneg_right hc.max (by positivity))) h₂
  apply h₃.not_ge
  have hroom (j:ℕ) (hj:j≤150000) :
      m*(spreadF q)^j ≤ exp (level q 500)*(m/(spreadF q)^250000):= by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,← pow_add,mul_comm _ m]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hf' (by omega :
      j+250000≤400000)).trans (spread_room hn)) hm.le
  have hg:(arcU q ^ 10)⁻¹ ≤ ‖1-relative i g h‖ ∧ ‖1-relative i g h‖ ≤ (arcU q)⁻¹:= by
    rw [relative_gap i g H.second]
    exact H.gaps
  apply plane_full hn ht he hc.unit hW hg
  · refine ⟨A,ha,h₀.trans ((hroom 48 (by decide)).trans
      (mul_le_mul_of_nonneg_left hl (exp_pos _).le)),?_⟩
    intro x hx y hy
    obtain ⟨d,hd,hb⟩:= hd x hx y hy
    exact ⟨d,hd,hb.trans (by linarith [Real.add_one_le_exp (level q 2),hn.tall (show (1:ℝ)≤2 by norm_num)])⟩
  · refine ⟨Nat.ceil_pos.mpr (level_pos ..),card_pos.mp (Nat.cast_pos.mp h₂),?_⟩
    have hs:W-W ⊆ X-X:= sub_subset_sub inter_subset_left inter_subset_left
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (H.left.2.trans
      ((hroom 140000 (by decide)).trans (mul_le_mul
        (exp_le_exp.mpr (Nat.le_ceil _)) h₁ (by positivity) (exp_pos _).le)))
  · rw [sub_eq_add_neg,exp_add]
    apply hc.broad he (exp_le_exp.mpr (by
      linarith [hn.level_mono (show (6000:ℝ)≤7000 by norm_num)]))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (level_pos ..).le)) hW
    apply lt_of_lt_of_le _ h₁
    have hr:= mul_lt_mul_of_pos_right (spread_width hn) hm
    convert hr using 1 <;> ring
theorem ScaleOK.arc_bounds (sc:ScaleOK n Z (spreadF q)) (hn:Large n q C)
    (ht:level q 7000 ≤ T) (he:exp T = Z^100) :
    (spreadF q)^50000 ≤ arcU q ∧ arcU q ≤ Z:= by
  constructor
  · unfold spreadF arcU
    rw [← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith [hn.step (show (450:ℝ)+1≤3000 by norm_num),level_pos q 450]
  · rw [arcU,← Real.le_log_iff_exp_le sc.pos]
    have h₁:T=(100:ℝ)*log Z:= by
      rw [← log_exp T,he,log_pow]; norm_num
    linarith [hn.step (show (3000:ℝ)+1≤7000 by norm_num),level_pos q 3000]
theorem Traffic.impossible (hc:Traffic P n Z (spreadF q)) (hn:Large n q C)
    (hq:Quota n b (spreadF q)) (hlog:level q 3000 ≤ b)
    (ht:level q 7000 ≤ T) (he:exp T = Z^100)
    (hf:Few P n b) (hd:Dense P n b 256):False:= by
  obtain ⟨hu,hZ⟩:= hc.arc_bounds hn ht he
  have hz:= (pow_le_pow_right₀ hq.oneF (show 400≤50000 by decide)).trans (hu.trans hZ)
  obtain ⟨E,-,m,I,hI⟩:= hc.cover hq hz hf hd
  obtain ⟨X,Y,i,g,h,hp⟩:= hI.two_angles hq hu hZ (by rwa [arcU,log_exp])
  exact hI.cluster.block_pair hn ht he hp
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
theorem direct_injective {u:ℂ} (hu:u≠0) (v:ℂ) :
    Function.Injective (direct u v) :=
  fun _ _ e=> mul_left_cancel₀ hu (add_right_cancel e)
theorem dist_direct (u v x y:ℂ) :
    dist (direct u v x) (direct u v y) = ‖u‖ * dist x y:= by
  rw [dist_eq_norm,dist_eq_norm,direct,direct,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
theorem distanceSet_direct {u:ℂ} (hu:u≠0) (v:ℂ) (P:Finset ℂ) :
    distanceSet (P.image (direct u v))=(distanceSet P).image (‖u‖ * ·):= by
  ext d
  constructor
  · intro h
    obtain ⟨z,hz,w,hw,hne,rfl⟩:= mem_distanceSet.mp h
    obtain ⟨x,hx,rfl⟩:= mem_image.mp hz
    obtain ⟨y,hy,rfl⟩:= mem_image.mp hw
    exact mem_image.mpr ⟨dist x y,
      mem_distanceSet.mpr ⟨x,hx,y,hy,fun e=> hne (congrArg _ e),rfl⟩,
      (dist_direct u v x y).symm⟩
  · intro h
    obtain ⟨r,hr,rfl⟩:= mem_image.mp h
    obtain ⟨x,hx,y,hy,hne,rfl⟩:= mem_distanceSet.mp hr
    exact mem_distanceSet.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,
      (direct_injective hu v).ne hne,dist_direct u v x y⟩
theorem distinctDistances_direct {u:ℂ} (hu:u≠0) (v:ℂ) (P:Finset ℂ) :
    distinctDistances (P.image (direct u v)) = distinctDistances P:= by
  unfold distinctDistances
  rw [distanceSet_direct hu]
  exact card_image_of_injective _ (fun _ _ h=> mul_left_cancel₀ (norm_ne_zero_iff.mpr hu) h)
end Erdos89
end
end
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
-- LastScale
theorem thin_enough (hn:Large n q C) (hb:exp (3*q) ≤ b) (hd : ¬Dense E n b 256) :
    (E.card:ℝ) ≤ exp (-q)*n:= by
  have h₀:256 ≤ exp q:= by linarith [hn.size,Real.add_one_le_exp q]
  by_contra! hh
  apply hd
  unfold Dense
  calc
    _ ≤ exp q*(n:ℝ)^2:= by gcongr
    _ = exp (3*q) * (exp (-q)*n)^2:= by
      rw [mul_pow,← mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
      norm_num
      ring_nf; simp
    _ ≤ _:= by gcongr
set_option maxHeartbeats 1600000 in
theorem Spread.extend (hs:Spread P (n*F) (Z^100)⁻¹ 1.75)
    (sc:ScaleOK n Z F) (ht:exp T = Z^100)
    (hZ:exp (T/100) = Z)
    (he:E ⊆ P) (hf : ∀ x ∈ E, people P (Z^100)⁻¹ (label (Z^100)⁻¹ x) ≤ n/Z^177) :
    Spread E (n*F) (exp (-(1.01*T))) 1.75:= by
  intro x r hr
  have hn:= sc.npos
  have hz:= sc.pos
  have hf':= sc.Fpos
  have ht' : 0 ≤ T:= one_le_exp_iff.mp (ht.symm ▸ one_le_pow₀ sc.one)
  rcases le_total (Z^100)⁻¹ r with hu|hu
  · exact hs.mono he x r hu
  let D:= disk E x r
  let v:= (Z^100)⁻¹
  have hm:((D.image (label v)).card:ℝ)≤49:= by
    refine le_trans (cells_few id (m:=2) (T:=D) sc.tiny ?_) (by norm_num)
    intro y hy z hz'
    apply (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
    have hy':= (mem_filter.mp hy).2
    have hz'':= (mem_filter.mp hz').2
    simp only [id_eq,Nat.cast_ofNat]
    linarith [norm_sub_rev x z]
  have hd:D ⊆ P:= (filter_subset ..).trans he
  have h₁:(D.card:ℝ)≤49*(n/Z^177):= by
    exact occupancy hm (by positivity) (fun y hy =>
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hd))).trans
        (hf y (mem_filter.mp hy).1))
  apply h₁.trans
  rw [div_eq_mul_inv,mul_comm _ (_ * _),mul_right_comm]
  apply mul_le_mul (by have:= sc.wide; gcongr; linarith) _ (by positivity) (by positivity)
  refine le_trans ?_ (rpow_le_rpow (exp_pos _).le hr (by norm_num:(0:ℝ)≤1.75))
  rw [← hZ,← Real.exp_nat_mul,← exp_neg,← Real.exp_mul,exp_le_exp]
  norm_num
  linarith
set_option maxHeartbeats 1600000 in
theorem extend_one (hn:Large n q C) (hq:Quota n b (spreadF q))
    (hb:exp (3*q) ≤ b) (ht:level q 7000 ≤ T) (hu:3.3*T ≤ log n)
    (hp:P.card ≤ n) (hd : ∀ x ∈ P, ‖x‖ ≤ 1) (hf:Few P n b)
    (hs:Spread P (n*spreadF q) (exp (-T)) 1.75) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-q)*n ∧
      Spread E (n*spreadF q) (exp (-(1.01*T))) 1.75:= by
  let Z:= exp (T/100)
  let v:= (Z^100)⁻¹
  have hz:exp T = Z^100:= by
    unfold Z
    rw [← exp_nat_mul]; congr 1; norm_num; ring
  rw [exp_neg,hz] at hs
  have sc:ScaleOK n Z (spreadF q):= by
    refine ⟨by linarith [hq.big,hq.ratio],?_,?_,?_⟩
    · unfold spreadF Z
      rw [exp_le_exp]
      linarith [hn.step (show (450:ℝ)+1≤7000 by norm_num),level_pos q 450]
    · rw [hn.log,spreadF,exp_le_exp]
      linarith [hn.level_ge (show (1:ℝ)≤450 by norm_num),hn.size]
    · unfold Z
      rw [← exp_nat_mul,← le_log_iff_exp_le hq.npos]
      norm_num
      linarith
  let B:= P.filter fun x=> (n:ℝ)/Z^177 ≤ people P v (label v x)
  have hB:Whole v B P:= Whole.choose P v (fun t=> n/Z^177 ≤ people P v t)
  have hT:Traffic B n Z (spreadF q):= by
    refine ⟨sc,fun _ h=> hd _ (hB.sub h),(card_le_card hB.sub).trans hp,hs.mono hB.sub,?_⟩
    intro t ht'
    rw [hB.exact ht']
    obtain ⟨x,hx,rfl⟩:= mem_image.mp ht'
    exact (mem_filter.mp hx).2
  have hlog:level q 3000 ≤ b:= by
    apply le_trans _ hb; unfold level; rw [exp_le_exp]; linarith [hn.size]
  have hl:= thin_enough hn hb (hT.impossible hn hq hlog ht hz (hf.sub hB.sub))
  refine ⟨P \ B,sdiff_subset,?_,hs.extend sc hz rfl sdiff_subset ?_⟩
  · apply le_trans _ hl
    exact Nat.cast_le.mpr (card_le_card fun x hx=> by
      obtain ⟨hx,hh⟩:= mem_sdiff.mp hx
      exact Classical.byContradiction fun h=> hh (mem_sdiff.mpr ⟨hx,h⟩))
  · intro x hx
    obtain ⟨hx,hb⟩:= mem_sdiff.mp hx
    exact le_of_not_ge fun h=> hb (mem_filter.mpr ⟨hx,h⟩)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
set_option maxHeartbeats 1600000 in
theorem iterate_spread (hn:Large n q C) (hq:Quota n b (spreadF q))
    (hb:exp (3*q) ≤ b) (hp:P.card ≤ n) (hd : ∀ x ∈ P, ‖x‖ ≤ 1) (hf:Few P n b)
    (hs:Spread P (n*spreadF q) (exp (-level q 8000)) 1.75)
    (j:ℕ) (hu:3.3*T ≤ log n) (ht:T ≤ level q 8000*(1.01:ℝ)^j) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ j*exp (-q)*n ∧
      Spread E (n*spreadF q) (exp (-T)) 1.75:= by
  induction j generalizing T with
  | zero =>
    simp only [pow_zero,mul_one] at ht
    refine ⟨P,Subset.rfl,by simp,fun x r hr=> hs x r ?_⟩
    exact (exp_le_exp.mpr (neg_le_neg ht)).trans hr
  | succ j ih =>
    by_cases hw:T ≤ level q 8000
    · refine ⟨P,Subset.rfl,by simp; positivity,fun x r hr=> hs x r ?_⟩
      exact (exp_le_exp.mpr (neg_le_neg hw)).trans hr
    have h₀:level q 7000 ≤ T/1.01:= by
      rw [le_div_iff₀ (by norm_num:(0:ℝ) < 1.01)]
      linarith [lt_of_not_ge hw,hn.step (show (7000:ℝ)+1≤8000 by norm_num),level_pos q 7000]
    have h₁:3.3*(T/1.01) ≤ log n:= by
      rw [← mul_div_assoc,div_le_iff₀ (by norm_num:(0:ℝ) < 1.01)]
      linarith [lt_of_not_ge hw,level_pos q 8000]
    have h₂:T/1.01 ≤ level q 8000*(1.01:ℝ)^j:= by
      rw [pow_succ,← mul_assoc] at ht
      rwa [div_le_iff₀ (by norm_num:(0:ℝ) < 1.01)]
    obtain ⟨E,he,hl,hs⟩:= ih h₁ h₂
    obtain ⟨B,hB,hb',hs'⟩:= extend_one hn hq hb h₀ h₁
      ((card_le_card he).trans hp) (fun _ h=> hd _ (he h)) (hf.sub he) hs
    rw [mul_div_cancel₀ _ (by norm_num:(1.01:ℝ)≠0)] at hs'
    refine ⟨B,hB.trans he,?_,hs'⟩
    push_cast
    linarith [loss_card he,loss_card hB,loss_card (hB.trans he)]
def manySteps (q:ℝ):= ⌈20000*q⌉₊
theorem manySteps_enough (hn:Large n q C) :
    log n / 3.3 ≤ level q 8000 * (1.01:ℝ)^(manySteps q):= by
  have hp:0 < (n:ℝ):= Nat.cast_pos.mpr hn.pos
  have hl:log n ≤ exp (100*q):= by
    rw [← hn.log]; exact Real.log_le_log hp (show (n:ℝ)≤2*n by linarith)
  have h₁:1 ≤ level q 8000:= by linarith [hn.tall (show (1:ℝ)≤8000 by norm_num)]
  apply le_trans (b:=exp (100*q)) (by rw [div_le_iff₀ (by norm_num:(0:ℝ) < 3.3)]; linarith [exp_pos (100*q)])
  apply le_trans _ (le_mul_of_one_le_left (by positivity) h₁)
  conv_rhs=> lhs; rw [← exp_log (by norm_num:(0:ℝ) < 1.01)]
  rw [← exp_nat_mul,exp_le_exp]
  have h₂:1/200 ≤ Real.log (1.01:ℝ):= by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ) < 1.01)]
  have h₃:20000*q≤(manySteps q:ℝ):= Nat.le_ceil _
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (manySteps q))]
theorem manySteps_loss (hn:Large n q C) :
    ((manySteps q:ℝ)+2)*exp (-q) ≤ exp (-q/2):= by
  have h:= hn.very_small
  have hq:= hn.posq
  have he:Cap (manySteps q:ℝ) (q/4):= by
    have h₀:Cap (20000*q) (q/8):= by ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast); linarith [hn.size]
    exact (h₀.ceil (by positivity)).mono (by linarith [hn.size])
  ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [hn.size]
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
set_option maxHeartbeats 1600000 in
theorem Regime_quota (h:Regime P q C) (hc:1 ≤ C)
    (hr:Cap (1024*credit+64) q) (hm:LowCost M) (hm' : 1 ≤ M) (hM:M ≤ exp q) :
    ∃ b, Quota P.card b (spreadF q) ∧ exp (3*q) ≤ b ∧ Few P P.card b:= by
  let b:= ⌈exp (3*q)⌉₊
  have hb:exp (3*q) ≤ b:= Nat.le_ceil _
  have hb' : Cap (b:ℝ) (4*q):= ((Cap.unit _).ceil
    (show 0≤3*q by linarith [h.size])).mono (by linarith [h.size])
  have hbp:Cap ((b:ℝ)^10) (40*q):= by ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast); linarith [h.size]
  have hq:exp q ≤ b:= (exp_le_exp.mpr (by linarith [h.size])).trans hb
  refine ⟨b,⟨?_,?_,?_,?_,⟨C,hc,h.incidences,h.const.le.trans hq,?_⟩,
    ⟨M,hm',hm,hM.trans hq⟩⟩,hb,?_⟩
  · linarith [h.size,Real.add_one_le_exp q]
  · rw [h.card]; exact hbp.le.trans (exp_le_exp.mpr (by linarith [h.big,h.size]))
  · exact hb'.le.trans (exp_le_exp.mpr (by
      linarith [h.level_ge (show (1:ℝ)≤450 by norm_num),h.size]))
  · rw [spreadF,log_exp,level]
    exact (exp_le_exp.mpr (by linarith [h.size])).trans hq
  · have:= h.const
    apply le_trans _ hb
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
  · have hv:= h.distances h.ratio_le
    unfold Few
    conv_rhs=> rw [h.card]
    ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast)
    linarith [h.size]
theorem to_root (hn:Large n q C) (hF:1 ≤ F)
    (hp:P.card ≤ n)
    (hs:Spread P (n*F) (exp (-(log n / 3.3))) 1.75) :
    Spread P (n*F) (√n)⁻¹ 1.05:= by
  let Z:= exp (log n / 330)
  have hz:1 ≤ Z:= one_le_exp (by linarith [hn.big,hn.size])
  have he:exp (-(log n / 3.3))=(Z^100)⁻¹:= by
    rw [exp_neg]
    unfold Z
    rw [← exp_nat_mul]
    norm_num
    ring_nf
  have hg : √(n:ℝ) = Z^165:= by
    have hn' : 0 < (n:ℝ):= Nat.cast_pos.mpr hn.pos
    unfold Z
    rw [← exp_nat_mul]
    conv_lhs=> rw [← exp_log hn',← Real.exp_half]
    norm_num; ring_nf
  rw [he] at hs
  rw [hg]
  exact scale_spread hz hF hp hs
set_option maxHeartbeats 1600000 in
theorem extended (h:Regime P q C)
    (hi : ∃ U ⊆ P, ((P \ U).card:ℝ)≤2*exp (-q)*P.card ∧
      ∃ d c:ℂ, d≠0∧(∀ x ∈ U.image (direct d c), ‖x‖ ≤ 1) ∧
        Spread (U.image (direct d c)) (P.card*spreadF q) (exp (-level q 8000)) 1.75) (hc:1 ≤ C)
    (hr:Cap (1024*credit+64) q) (hm:LowCost M) (hm' : 1 ≤ M) (hM:M ≤ exp q) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-q/2)*P.card ∧
      ∃ d c:ℂ, d≠0∧(∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spread (E.image (direct d c)) (P.card*spreadF q) (√P.card)⁻¹ 1.05:= by
  obtain ⟨b,hq,hb,hf⟩:= Regime_quota h hc hr hm hm' hM
  obtain ⟨U,hu,hl,d,c,hd,hp,hs⟩:= hi
  let F:= direct d c
  have hk:(U.image F).card = U.card:= card_image_of_injective _ (direct_injective hd c)
  have h₁:Few (U.image F) P.card b:= by
    unfold Few
    rw [show distinctDistances (U.image F) = _ from distinctDistances_direct hd c U]
    exact hf.sub hu
  have h₂:(U.image F).card ≤ P.card:= hk.trans_le (card_le_card hu)
  have h₃:3.3*(log P.card / 3.3) ≤ log P.card:= by
    rw [mul_div_cancel₀ _ (by norm_num:(3.3:ℝ)≠0)]
  obtain ⟨B,hB,hL,hS⟩:= iterate_spread h.toLarge hq hb h₂ hp h₁ hs (manySteps q)
    h₃ (manySteps_enough h.toLarge)
  let E:= U.filter fun x=> F x ∈ B
  have he:E ⊆ U:= filter_subset ..
  have he' : E.image F = B:= by
    refine Subset.antisymm (image_subset_iff.mpr fun x hx=> (mem_filter.mp hx).2) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩:= mem_image.mp (hB hy)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
  have he'' : (B.card:ℝ) = E.card:= by
    rw [← he',card_image_of_injective _ (direct_injective hd c)]
  refine ⟨E,he.trans hu,?_,d,c,hd,?_⟩
  · have hv:= mul_le_mul_of_nonneg_right (manySteps_loss h.toLarge)
      (Nat.cast_nonneg (α:=ℝ) P.card)
    have hv':= loss_card hB
    rw [hk] at hv'
    linarith [loss_card hu,loss_card (he.trans hu)]
  · change (∀ x ∈ E.image F, ‖x‖ ≤ 1) ∧ Spread (E.image F) _ _ _
    rw [he']
    exact ⟨fun _ h'=> hp _ (hB h'),to_root h.toLarge hq.oneF ((card_le_card hB).trans h₂) hS⟩
end Erdos89.Spatial
end
end
section
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
-- SpreadResult
def push (d c:ℂ):Segment → Segment:= Prod.map (direct d c) (direct d c)
def carry (d c:ℂ):Comparison → Comparison:= Prod.map (push d c) (push d c)
variable {d c:ℂ}
theorem push_inj (hd:d≠0) (c:ℂ):Function.Injective (push d c) :=
  (direct_injective hd c).prodMap (direct_injective hd c)
theorem push_mem (hd:d≠0) (c:ℂ) (hp:p ∈ P.offDiag) :
    push d c p∈(P.image (direct d c)).offDiag:= by
  obtain ⟨h₁,h₂,h₃⟩:= mem_offDiag.mp hp
  exact mem_offDiag.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂,
    (direct_injective hd c).ne h₃⟩
theorem push_vec (d c:ℂ) (p:Segment):vec (push d c p) = d*vec p:= by
  simp [push,direct,vec,mul_sub]
theorem carry_mem (hd:d≠0) (c:ℂ) (hz:z ∈ All P) :
    carry d c z ∈ All (P.image (direct d c)):= by
  obtain ⟨h₁,h₂,h₃⟩:= mem_comparisons.mp hz
  refine mem_comparisons.mpr ⟨push_mem hd c h₁,push_mem hd c h₂,?_⟩
  simpa [lengthOf,carry,push,dist_direct] using congrArg (fun x=> ‖d‖ * x) h₃
theorem push_cap (hd:d≠0) (c:ℂ) (hp:LineCap P b p) :
    LineCap (P.image (direct d c)) b (push d c p):= by
  unfold LineCap
  apply le_trans _ hp
  apply le_trans _ (card_image_le (f:=direct d c) (s:=P.filter (Spin.Joined p)))
  apply card_le_card
  intro x hx
  obtain ⟨hx,t,he⟩:= mem_filter.mp hx
  obtain ⟨x,hx',rfl⟩:= mem_image.mp hx
  apply mem_image_of_mem
  refine mem_filter.mpr ⟨hx',t,mul_left_cancel₀ hd ?_⟩
  rw [push_vec] at he
  simp only [push,Prod.map_fst,direct] at he
  linear_combination he
theorem twist_prod (i:Bool) (x y:ℂ):twist i (x*y) = twist i x * twist i y:= by
  cases i <;> simp [twist]
theorem carry_slope (hd:d≠0) (c:ℂ) (hz:z ∈ All P) (i:Bool) :
    (move i (carry d c z)).u * twist i d = d*(move i z).u:= by
  have hh:twist i (vec z.1)≠0:= by
    have hv:vec z.1≠0:= sub_ne_zero.mpr (mem_offDiag.mp (mem_comparisons.mp hz).1).2.2.symm
    exact norm_ne_zero_iff.mp (by rw [twist_norm]; exact norm_ne_zero_iff.mpr hv)
  apply mul_right_cancel₀ hh
  have he:= send_vec i (carry_mem hd c hz)
  change vec (push d c z.2) = _ * twist i (vec (push d c z.1)) at he
  rw [push_vec,push_vec,twist_prod,send_vec i hz] at he
  rw [mul_assoc,mul_assoc]
  exact he.symm
theorem carry_send (hd:d≠0) (c:ℂ) (hz:z ∈ All P) (i:Bool) (x:ℂ) :
    send i (move i (carry d c z)) (direct d c x) = direct d c (send i (move i z) x):= by
  have he:= send_sub i (move i (carry d c z)) (direct d c x) (carry d c z).1.1
  rw [send_fst] at he
  change _ - direct d c z.2.1 = _ * twist i (direct d c x - direct d c z.1.1) at he
  have he':= send_sub i (move i z) x z.1.1
  rw [send_fst] at he'
  rw [show direct d c x - direct d c z.1.1 = d*(x-z.1.1) by simp [direct,mul_sub],
    twist_prod,← mul_assoc,carry_slope hd c hz,mul_assoc,← he'] at he
  rw [sub_eq_iff_eq_add.mp he]
  unfold direct
  ring
theorem carry_freq (hd:d≠0) (c:ℂ) (hz:z ∈ All P) (i:Bool) :
    Spin.freq i (P.image (direct d c)) (move i (carry d c z)) ≤ Spin.freq i P (move i z):= by
  apply le_trans _ (card_image_le (f:=direct d c) (s:=dom i P (move i z)))
  apply card_le_card
  intro y hy
  obtain ⟨hy,h⟩:= mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩:= mem_image.mp hy
  rw [carry_send hd c hz] at h
  obtain ⟨t,ht,he⟩:= mem_image.mp h
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,(direct_injective hd c he) ▸ ht⟩)
end Erdos89.Spatial
end
noncomputable section
open Finset Real
open scoped Pointwise Classical ComplexConjugate
namespace Erdos89.Spatial
open Motion Spin
variable {P E:Finset ℂ} {u r s F w a v C H:ℝ} {x y:ℂ} {n:ℕ}
variable {i:Bool} {G:Finset Motion} {g h:Motion} {Z:ℝ} {p:Segment}
  {z:Comparison} {A:Finset Comparison}
variable {b:ℕ} {S:Finset Segment} {M:ℝ}
variable {m:ℝ} {l:Label}
variable {I:Finset (Finset Label)} {X Y:Finset Label}
open Scale Digits
variable {T q:ℝ} {a' b' c' d' : Label}
def LowOn (E:Finset ℂ) (n:ℕ) (F M:ℝ) :=
  ∀ U ⊆ E, ∀ (A:Finset Comparison) (B:ℕ), A ⊆ All U →
    (∀ r ∈ A, LineCap U B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i U (move i r):ℝ) ≤ √n * F^50) →
    (A.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3
theorem LowCost.original (hm:LowCost M) (h:LowScale (√n) F n)
    {d c:ℂ} (hd:d≠0) (he:E.card ≤ n) (hp : ∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1)
    (hs:Spread (E.image (direct d c)) (n*F) (√n)⁻¹ 1.05) :
    LowOn E n F M:= by
  intro U hu A B ha hl hf
  have hi:Function.Injective (carry d c) :=
    (push_inj hd c).prodMap (push_inj hd c)
  have h₁:= image_mono (direct d c) hu
  rw [← card_image_of_injective A hi]
  apply hm h (card_image_le.trans ((card_le_card hu).trans he))
    (fun _ hx=> hp _ (h₁ hx)) (hs.mono h₁)
  · exact image_subset_iff.mpr (fun z hz=> carry_mem hd c (ha hz))
  · intro z hz'
    obtain ⟨z,hz,rfl⟩:= mem_image.mp hz'
    exact push_cap hd c (hl z hz)
  · intro z hz' i
    obtain ⟨z,hz,rfl⟩:= mem_image.mp hz'
    exact (Nat.cast_le.mpr (carry_freq hd c (ha hz) i)).trans (hf z hz i)
theorem root_scale (h:Large n q C):LowScale (√n) (spreadF q) n:= by
  have h₀:100 ≤ spreadF q:= by
    unfold spreadF
    linarith [Real.add_one_le_exp (level q 450),h.tall (show (1:ℝ)≤450 by norm_num)]
  refine ⟨h₀,Real.le_sqrt_of_sq_le ?_,(Real.sq_sqrt (Nat.cast_nonneg _)).le,?_⟩
  · conv_rhs=> rw [h.card]
    unfold spreadF
    rw [← pow_mul,← exp_nat_mul,exp_le_exp]
    norm_num
    apply le_trans _ h.scale.le
    unfold level; ((first | apply pCa | apply pCb | apply pCc); (focus (repeat' first | assumption | exact pCd | apply pCe | apply pCf | apply pCg | apply pCh | apply pCi | apply pCj | apply pCk | apply pCl | solve | apply pCm <;> norm_num)); try push_cast); linarith [h.size]
  · rw [h.log,spreadF,exp_le_exp]
    linarith [h.level_ge (show (1:ℝ)≤450 by norm_num),h.size]
open Filter
def fieldSpread (n:ℕ):= spreadF (W n / 100)
end Erdos89.Spatial
end
end

open Finset Filter Real Erdos89 Erdos89.Motion Erdos89.Spatial Erdos89.Scale
open scoped Classical
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H2_R1_H1_R1.H3:= by
  intro hsp hlo hi
  obtain ⟨M,hM,hlo⟩:= hlo
  have hm:LowCost M:= by
    intro P A B n k b h
    exact hlo P A B n k b h.big h.wide h.small h.logs
  obtain ⟨C,hC,hc⟩:= Motion.sparse_of_pairs hsp
  have ht:= Real.tendsto_exp_atTop.comp
    (tendsto_W.atTop_div_const (show (0:ℝ)<100 by norm_num))
  refine ⟨M,hM,?_⟩
  filter_upwards [Scale.eventually_large C (by linarith),
    ht.eventually_ge_atTop M,ht.eventually_ge_atTop (1024*credit+64),hi] with n hn h₁ h₂ hi
  rintro P rfl hp
  have hr:Regime P (W P.card/100) C:= ⟨hn,hp,hc⟩
  obtain ⟨E,he,hl,d,c,hd,hE,hs⟩:= extended hr (hi P rfl hp) hC ⟨by have:= credit_pos; positivity,h₂⟩ hm hM h₁
  refine ⟨E,he,?_,hm.original (root_scale hn) hd (card_le_card he) hE hs⟩
  change _ ≤ exp (-W P.card/200)*P.card
  convert hl using 2
  ring_nf
